use anyhow::{Context, Result};
use object::{Object, ObjectSection, ObjectSymbol, SectionKind};
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone)]
pub struct SymbolInfo {
    pub name: String,
    pub addr: u64,
    pub size: u64,
}

#[derive(Debug, Clone)]
pub struct SectionInfo {
    pub name: String,
    pub start: u64,
    pub end: u64,
    pub kind: SectionKind,
}

#[derive(Debug, Clone)]
pub struct MemoryMap {
    pub start: u64,
    pub end: u64,
    pub perms: String,
    pub offset: u64,
    pub pathname: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegionKind {
    Stack,
    Heap,
    MainText,
    MainData,
    MainRoData,
    MainOther,
    OtherModule { pathname: String },
    Anonymous,
}

pub struct ElfContext {
    symbols: Vec<SymbolInfo>,
    sections: Vec<SectionInfo>,
    maps: Vec<MemoryMap>,
    main_binary_path: PathBuf,
    load_base: u64,
    is_pie: bool,
}

impl ElfContext {
    pub fn new(path: &Path, pid: nix::unistd::Pid) -> Result<Self> {
        let bin_data = fs::read(path)?;
        let obj_file = object::File::parse(&*bin_data)?;

        let is_pie = obj_file.kind() == object::ObjectKind::Dynamic;

        let mut symbols = Vec::new();
        for sym in obj_file.symbols() {
            if let Ok(name) = sym.name() {
                if !name.is_empty() {
                    symbols.push(SymbolInfo {
                        name: name.to_string(),
                        addr: sym.address(),
                        size: sym.size(),
                    });
                }
            }
        }
        for sym in obj_file.dynamic_symbols() {
            if let Ok(name) = sym.name() {
                if !name.is_empty() {
                    symbols.push(SymbolInfo {
                        name: name.to_string(),
                        addr: sym.address(),
                        size: sym.size(),
                    });
                }
            }
        }

        symbols.sort_by_key(|s| s.addr);
        symbols.dedup_by(|a, b| a.addr == b.addr && a.name == b.name);

        let mut sections = Vec::new();
        for section in obj_file.sections() {
            if let Ok(name) = section.name() {
                sections.push(SectionInfo {
                    name: name.to_string(),
                    start: section.address(),
                    end: section.address() + section.size(),
                    kind: section.kind(),
                });
            }
        }

        let canonical_path = fs::canonicalize(path).unwrap_or(path.to_path_buf());
        let maps = Self::parse_maps(pid)?;
        let load_base = Self::find_load_base(&maps, &canonical_path)?;

        Ok(Self {
            symbols,
            sections,
            maps,
            main_binary_path: canonical_path,
            load_base,
            is_pie,
        })
    }

    fn parse_maps(pid: nix::unistd::Pid) -> Result<Vec<MemoryMap>> {
        let maps_path = format!("/proc/{}/maps", pid);
        let content = fs::read_to_string(&maps_path)
            .context(format!("Failed to read {}", maps_path))?;

        let mut maps = Vec::new();
        for line in content.lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.len() < 6 {
                continue;
            }

            let range_parts: Vec<&str> = parts[0].split('-').collect();
            if range_parts.len() != 2 {
                continue;
            }

            let start = u64::from_str_radix(range_parts[0], 16)?;
            let end = u64::from_str_radix(range_parts[1], 16)?;
            let perms = parts[1].to_string();
            let offset = u64::from_str_radix(parts[2], 16)?;
            let pathname = parts[5..].join(" ");

            maps.push(MemoryMap {
                start,
                end,
                perms,
                offset,
                pathname,
            });
        }
        Ok(maps)
    }

    fn find_load_base(maps: &[MemoryMap], binary_path: &Path) -> Result<u64> {
        let binary_name = binary_path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("");

        for map in maps {
            if map.pathname.contains(binary_name) && map.perms.contains('x') {
                return Ok(map.start.wrapping_sub(map.offset));
            }
        }
        for map in maps {
            if map.pathname.contains(binary_name) {
                return Ok(map.start);
            }
        }
        Ok(0)
    }

    pub fn to_static_addr(&self, runtime_addr: u64) -> u64 {
        if self.is_pie {
            runtime_addr.wrapping_sub(self.load_base)
        } else {
            runtime_addr
        }
    }

    pub fn is_in_main_binary(&self, runtime_addr: u64) -> bool {
        for map in &self.maps {
            if runtime_addr >= map.start && runtime_addr < map.end {
                if let Some(name) = self.main_binary_path.file_name().and_then(|s| s.to_str()) {
                    if map.pathname.contains(name) {
                        return true;
                    }
                }
            }
        }
        false
    }

    pub fn resolve_module(&self, runtime_addr: u64) -> Option<(&str, u64)> {
        for map in &self.maps {
            if runtime_addr >= map.start && runtime_addr < map.end {
                let path = Path::new(&map.pathname);
                let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("unknown");
                let offset = runtime_addr - map.start + map.offset;
                return Some((name, offset));
            }
        }
        None
    }

    pub fn resolve_symbol(&self, runtime_addr: u64) -> Option<&SymbolInfo> {
        let static_addr = self.to_static_addr(runtime_addr);
        let idx = self.symbols.partition_point(|s| s.addr <= static_addr);
        if idx > 0 {
            let sym = &self.symbols[idx - 1];
            if static_addr >= sym.addr && static_addr < sym.addr + std::cmp::max(sym.size, 1) {
                return Some(sym);
            }
        }
        None
    }

    pub fn resolve_section(&self, runtime_addr: u64) -> Option<&SectionInfo> {
        let static_addr = self.to_static_addr(runtime_addr);
        for sec in &self.sections {
            if static_addr >= sec.start && static_addr < sec.end {
                return Some(sec);
            }
        }
        None
    }

    pub fn main_binary_name(&self) -> &str {
        self.main_binary_path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("")
    }

    pub fn classify_addr(&self, runtime_addr: u64) -> Option<RegionKind> {
        let map = self
            .maps
            .iter()
            .find(|m| runtime_addr >= m.start && runtime_addr < m.end)?;

        let path = map.pathname.as_str();

        if path.contains("[stack]") {
            return Some(RegionKind::Stack);
        }
        if path.contains("[heap]") {
            return Some(RegionKind::Heap);
        }

        if path.is_empty() || path.starts_with('[') {
            return Some(RegionKind::Anonymous);
        }

        if let Some(name) = self
            .main_binary_path
            .file_name()
            .and_then(|s| s.to_str())
        {
            if !name.is_empty() && path.contains(name) {
                if let Some(sec) = self.resolve_section(runtime_addr) {
                    if sec.name == ".text" {
                        return Some(RegionKind::MainText);
                    }
                    if sec.name.contains("rodata") {
                        return Some(RegionKind::MainRoData);
                    }
                    return Some(RegionKind::MainData);
                }
                return Some(RegionKind::MainOther);
            }
        }

        Some(RegionKind::OtherModule {
            pathname: path.to_string(),
        })
    }
}
