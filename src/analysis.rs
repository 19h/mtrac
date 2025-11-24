use crate::elf::{ElfContext, RegionKind};
use crate::mem::RemoteMem;
use anyhow::Result;
use cpp_demangle::Symbol as CppSymbol;
use iced_x86::{Instruction, Mnemonic, OpKind, Register};
use nix::libc::user_regs_struct;
use rustc_demangle::try_demangle;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

const INFRA_SYMBOL_PREFIXES: [&str; 6] = [
    "__cxa_",
    "__libc_",
    "__gmon_",
    "_ITM_",
    "__frame_dummy",
    "__do_global_dtors_aux",
];

const INFRA_SYMBOL_EXACT: [&str; 3] = ["__dso_handle", "_DYNAMIC", "_GLOBAL_OFFSET_TABLE_"];

const INFRA_CALLEE_MATCH: [&str; 3] = ["deregister_tm_clones", "register_tm_clones", "__libc_start_main"];

struct CallSignature {
    is_method: bool,
    class_name: Option<String>,
    param_types: Vec<String>,
}

impl CallSignature {
    fn parse(demangled: &str) -> Option<Self> {
        let open = demangled.rfind('(')?;
        let close = demangled.rfind(')')?;
        if close <= open {
            return None;
        }

        let head = demangled[..open].trim();
        let params_str = demangled[open + 1..close].trim();

        let is_method = head.contains("::");
        let class_name = if is_method {
            if let Some(idx) = head.rfind("::") {
                let owner = &head[..idx];
                let cname = owner.split("::").last().unwrap_or(owner).trim();
                if cname.is_empty() {
                    None
                } else {
                    Some(cname.to_string())
                }
            } else {
                None
            }
        } else {
            None
        };

        let mut param_types = Vec::new();
        if !params_str.is_empty() && params_str != "void" {
            let mut depth_angle = 0i32;
            let mut start = 0usize;
            for (i, ch) in params_str.char_indices() {
                match ch {
                    '<' => depth_angle += 1,
                    '>' => {
                        if depth_angle > 0 {
                            depth_angle -= 1;
                        }
                    }
                    ',' if depth_angle == 0 => {
                        let piece = params_str[start..i].trim();
                        if !piece.is_empty() {
                            param_types.push(piece.to_string());
                        }
                        start = i + 1;
                    }
                    _ => {}
                }
            }
            let tail = params_str[start..].trim();
            if !tail.is_empty() {
                param_types.push(tail.to_string());
            }
        }

        Some(Self {
            is_method,
            class_name,
            param_types,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct FnKey {
    module: String,
    addr: u64,
}

#[derive(Debug)]
struct FunctionStats {
    id: u32,
    display_name: String,
    raw_name: String,
    synthetic: bool,
    calls: u64,
    max_depth: usize,
    callers: HashSet<u32>,
    callees: HashSet<u32>,
}

#[derive(Debug, Clone)]
struct ObjectInfo {
    id: u32,
    class_name: Option<String>,
}

#[derive(Debug, Clone)]
struct StackFrame {
    saved_rsp: u64,
    fn_id: Option<u32>,
}

enum CallKind {
    Direct,
    Indirect,
    Virtual,
    External,
}

struct ResolvedFunction {
    key: FnKey,
    raw_name: String,
    demangled: String,
    module: String,
    is_external_plt: bool,
    in_main_binary: bool,
    offset_in_fn: u64,
}

pub struct Analyzer<'a> {
    elf: &'a ElfContext,
    mem: &'a RemoteMem,
    call_stack: RefCell<Vec<StackFrame>>,
    next_fn_id: RefCell<u32>,
    fn_index: RefCell<HashMap<FnKey, u32>>,
    fn_stats: RefCell<HashMap<u32, FunctionStats>>,
    next_obj_id: RefCell<u32>,
    objects: RefCell<HashMap<u64, ObjectInfo>>,
    seq_counter: RefCell<u64>,
}

impl<'a> Analyzer<'a> {
    pub fn new(elf: &'a ElfContext, mem: &'a RemoteMem) -> Self {
        Self {
            elf,
            mem,
            call_stack: RefCell::new(Vec::new()),
            next_fn_id: RefCell::new(1),
            fn_index: RefCell::new(HashMap::new()),
            fn_stats: RefCell::new(HashMap::new()),
            next_obj_id: RefCell::new(1),
            objects: RefCell::new(HashMap::new()),
            seq_counter: RefCell::new(0),
        }
    }

    pub fn should_trace(&self, rip: u64) -> bool {
        self.elf.is_in_main_binary(rip)
    }

    pub fn flush(&self) {
        let stats_map = self.fn_stats.borrow();
        if stats_map.is_empty() {
            return;
        }

        println!("--------------------------------------------------------------------------------");
        println!("Dynamic call graph (functions with at least 1 call):");

        let mut stats: Vec<&FunctionStats> = stats_map.values().collect();
        stats.sort_by_key(|s| s.id);

        for s in stats {
            println!(
                "  F{}: {} (calls: {}, max_depth: {})",
                s.id, s.display_name, s.calls, s.max_depth
            );

            if !s.callees.is_empty() {
                let mut callees: Vec<u32> = s.callees.iter().copied().collect();
                callees.sort_unstable();
                print!("    calls -> ");
                for (i, id) in callees.iter().enumerate() {
                    if i > 0 {
                        print!(", ");
                    }
                    print!("F{}", id);
                }
                println!();
            }

            if !s.callers.is_empty() {
                let mut callers: Vec<u32> = s.callers.iter().copied().collect();
                callers.sort_unstable();
                print!("    called by <- ");
                for (i, id) in callers.iter().enumerate() {
                    if i > 0 {
                        print!(", ");
                    }
                    print!("F{}", id);
                }
                println!();
            }
        }
    }

    fn next_seq(&self) -> u64 {
        let mut counter = self.seq_counter.borrow_mut();
        *counter += 1;
        *counter
    }

    fn update_stack_depth(&self, current_rsp: u64) {
        let mut stack = self.call_stack.borrow_mut();
        while let Some(frame) = stack.last() {
            if current_rsp > frame.saved_rsp {
                stack.pop();
            } else {
                break;
            }
        }
    }

    fn resolve_function(&self, runtime_addr: u64) -> ResolvedFunction {
        if let Some(sym) = self.elf.resolve_symbol(runtime_addr) {
            let static_addr = self.elf.to_static_addr(runtime_addr);
            let offset_in_fn = static_addr.saturating_sub(sym.addr);
            let raw_name = sym.name.clone();
            let demangled = self.format_symbol(&raw_name);
            let module = self.elf.main_binary_name().to_string();
            let key = FnKey {
                module: module.clone(),
                addr: sym.addr,
            };
            return ResolvedFunction {
                key,
                raw_name,
                demangled,
                module,
                is_external_plt: false,
                in_main_binary: true,
                offset_in_fn,
            };
        }

        if let Some((module, offset)) = self.elf.resolve_module(runtime_addr) {
            let raw_name = format!("{}+{:#x}", module, offset);
            let demangled = self.format_symbol(&raw_name);
            let module_string = module.to_string();
            let key = FnKey {
                module: module_string.clone(),
                addr: offset,
            };
            let in_main = module == self.elf.main_binary_name();
            return ResolvedFunction {
                key,
                raw_name,
                demangled,
                module: module_string,
                is_external_plt: !in_main,
                in_main_binary: in_main,
                offset_in_fn: 0,
            };
        }

        if let Some(sec) = self.elf.resolve_section(runtime_addr) {
            let module = self.elf.main_binary_name().to_string();
            let static_addr = self.elf.to_static_addr(runtime_addr);
            let is_external_plt = sec.name == ".plt" || sec.name == ".plt.got";
            let raw_name = if is_external_plt {
                "<external@plt>".to_string()
            } else {
                format!("{}+{:#x}", module, static_addr)
            };
            let demangled = self.format_symbol(&raw_name);
            let key = FnKey {
                module: module.clone(),
                addr: static_addr,
            };
            return ResolvedFunction {
                key,
                raw_name,
                demangled,
                module,
                is_external_plt,
                in_main_binary: true,
                offset_in_fn: 0,
            };
        }

        let module = "<unknown>".to_string();
        let raw_name = "<unknown>".to_string();
        ResolvedFunction {
            key: FnKey {
                module: module.clone(),
                addr: runtime_addr,
            },
            raw_name: raw_name.clone(),
            demangled: raw_name,
            module,
            is_external_plt: false,
            in_main_binary: false,
            offset_in_fn: 0,
        }
    }

    fn intern_function(&self, key: FnKey, raw_name: &str, demangled: &str) -> u32 {
        let id = {
            let mut index = self.fn_index.borrow_mut();
            if let Some(&id) = index.get(&key) {
                id
            } else {
                let mut next = self.next_fn_id.borrow_mut();
                let id = *next;
                *next += 1;
                index.insert(key, id);
                id
            }
        };

        let mut stats_map = self.fn_stats.borrow_mut();
        let entry = stats_map.entry(id).or_insert_with(|| {
            let synthetic = raw_name.starts_with('<') || raw_name.contains("+0x");
            let display_name = if !demangled.is_empty() {
                demangled.to_string()
            } else {
                raw_name.to_string()
            };
            FunctionStats {
                id,
                display_name,
                raw_name: raw_name.to_string(),
                synthetic,
                calls: 0,
                max_depth: 0,
                callers: HashSet::new(),
                callees: HashSet::new(),
            }
        });

        if entry.synthetic && !raw_name.starts_with('<') && !demangled.is_empty() {
            entry.display_name = demangled.to_string();
            entry.raw_name = raw_name.to_string();
            entry.synthetic = false;
        }

        id
    }

    fn record_call_stats(&self, caller_id: Option<u32>, callee_id: u32, depth_after_call: usize) {
        let mut stats_map = self.fn_stats.borrow_mut();

        if let Some(callee_stats) = stats_map.get_mut(&callee_id) {
            callee_stats.calls += 1;
            if depth_after_call > callee_stats.max_depth {
                callee_stats.max_depth = depth_after_call;
            }
        }

        if let Some(caller_id) = caller_id {
            if let Some(caller_stats) = stats_map.get_mut(&caller_id) {
                caller_stats.callees.insert(callee_id);
            }
            if let Some(callee_stats) = stats_map.get_mut(&callee_id) {
                callee_stats.callers.insert(caller_id);
            }
        }
    }

    fn get_or_create_object(&self, addr: u64, class_hint: Option<&str>) -> Option<ObjectInfo> {
        if addr == 0 {
            return None;
        }

        let region = self.elf.classify_addr(addr)?;
        match region {
            RegionKind::MainText | RegionKind::MainRoData | RegionKind::Anonymous => {
                return None;
            }
            RegionKind::Stack
            | RegionKind::Heap
            | RegionKind::MainData
            | RegionKind::MainOther
            | RegionKind::OtherModule { .. } => {}
        }

        let mut objects = self.objects.borrow_mut();
        if let Some(info) = objects.get_mut(&addr) {
            if info.class_name.is_none() {
                if let Some(hint) = class_hint {
                    let trimmed = hint.trim();
                    if !trimmed.is_empty() {
                        info.class_name = Some(trimmed.to_string());
                    }
                }
            }
            return Some(info.clone());
        }

        let mut next = self.next_obj_id.borrow_mut();
        let id = *next;
        *next += 1;

        let class_name = class_hint.and_then(|h| {
            let trimmed = h.trim();
            if trimmed.is_empty() {
                None
            } else {
                Some(trimmed.to_string())
            }
        });

        let info = ObjectInfo { id, class_name };
        objects.insert(addr, info.clone());
        Some(info)
    }

    fn object_label(info: &ObjectInfo) -> String {
        if let Some(ref class_name) = info.class_name {
            format!("{}#{}", class_name, info.id)
        } else {
            format!("obj#{}", info.id)
        }
    }

    fn format_object_with_location(info: &ObjectInfo, addr: u64, regs: &user_regs_struct) -> String {
        let loc = Self::format_stack_location(addr, regs);
        format!("{}{}", Self::object_label(info), loc)
    }

    fn base_type_from_decl(ty: &str) -> Option<String> {
        let mut s = ty.trim();
        if s.is_empty() {
            return None;
        }

        if let Some(stripped) = s.strip_prefix("const ") {
            s = stripped.trim();
        }
        if let Some(stripped) = s.strip_prefix("volatile ") {
            s = stripped.trim();
        }

        let mut end = s.len();
        while end > 0 {
            let c = s.as_bytes()[end - 1] as char;
            if c == '*' || c == '&' || c.is_whitespace() {
                end -= 1;
            } else {
                break;
            }
        }
        if end == 0 {
            return None;
        }
        let core = &s[..end];

        let after_ns = core.rsplit("::").next().unwrap_or(core);
        let base = after_ns.split_whitespace().last().unwrap_or(after_ns);
        if base.is_empty() {
            None
        } else {
            Some(base.to_string())
        }
    }

    fn format_symbol(&self, name: &str) -> String {
        if let Ok(d) = try_demangle(name) {
            return format!("{:#}", d);
        }
        if name.starts_with("_Z") {
            if let Ok(sym) = CppSymbol::new(name) {
                return format!("{}", sym);
            }
        }
        name.to_string()
    }

    fn is_infra_callee(raw_name: &str, demangled: &str) -> bool {
        for pat in INFRA_CALLEE_MATCH.iter() {
            if raw_name.contains(pat) || demangled.contains(pat) {
                return true;
            }
        }
        false
    }

    fn is_infra_caller(raw_name: &str, demangled: &str) -> bool {
        raw_name == "_start" || demangled == "_start"
    }

    fn is_infra_symbol(sym_name: &str) -> bool {
        for prefix in INFRA_SYMBOL_PREFIXES.iter() {
            if sym_name.starts_with(prefix) {
                return true;
            }
        }
        for exact in INFRA_SYMBOL_EXACT.iter() {
            if sym_name == *exact {
                return true;
            }
        }
        false
    }

    pub fn analyze(&self, regs: &user_regs_struct, instr: &Instruction) -> Result<()> {
        self.update_stack_depth(regs.rsp);

        if instr.mnemonic() == Mnemonic::Call {
            self.handle_call(regs, instr)?;
        }

        Ok(())
    }

    fn handle_call(&self, regs: &user_regs_struct, instr: &Instruction) -> Result<()> {
        let mut target_addr = 0u64;
        let mut is_indirect = false;

        match instr.op0_kind() {
            OpKind::NearBranch64 => {
                target_addr = instr.near_branch_target();
            }
            OpKind::Register => {
                is_indirect = true;
                target_addr = self.get_register_value(regs, instr.op0_register());
            }
            OpKind::Memory => {
                is_indirect = true;
                let mem_addr = self.resolve_memory_operand_address(regs, instr);
                if let Ok(val) = self.mem.read_u64(mem_addr) {
                    target_addr = val;
                }
            }
            _ => {}
        }

        if target_addr == 0 {
            return Ok(());
        }

        let seq = self.next_seq();
        let depth = {
            let stack = self.call_stack.borrow();
            stack.len()
        };

        let caller_fn = self.resolve_function(regs.rip);
        if Self::is_infra_caller(&caller_fn.raw_name, &caller_fn.demangled) {
            return Ok(());
        }

        let callee_fn = self.resolve_function(target_addr);
        if Self::is_infra_callee(&callee_fn.raw_name, &callee_fn.demangled) {
            return Ok(());
        }

        let call_kind = if callee_fn.is_external_plt || (!callee_fn.in_main_binary) {
            CallKind::External
        } else if is_indirect {
            if callee_fn.demangled.contains("::") && !callee_fn.raw_name.contains("unknown") {
                CallKind::Virtual
            } else {
                CallKind::Indirect
            }
        } else {
            CallKind::Direct
        };

        let caller_id = Some(self.intern_function(
            FnKey {
                module: caller_fn.key.module.clone(),
                addr: caller_fn.key.addr,
            },
            &caller_fn.raw_name,
            &caller_fn.demangled,
        ));
        let callee_id = self.intern_function(
            FnKey {
                module: callee_fn.key.module.clone(),
                addr: callee_fn.key.addr,
            },
            &callee_fn.raw_name,
            &callee_fn.demangled,
        );

        self.record_call_stats(caller_id, callee_id, depth + 1);

        let args_fmt = self.format_args(regs, &callee_fn.demangled);

        let mut call_site_suffix = String::new();
        if !caller_fn.raw_name.starts_with('<') && !caller_fn.demangled.is_empty() {
            if caller_fn.offset_in_fn > 0 {
                call_site_suffix =
                    format!(" @ {}+{:#x}", caller_fn.demangled, caller_fn.offset_in_fn);
            } else {
                call_site_suffix = format!(" @ {}", caller_fn.demangled);
            }
        } else if caller_fn.raw_name.starts_with('<') && !caller_fn.demangled.is_empty() {
            call_site_suffix = format!(" @ {}", caller_fn.demangled);
        } else if !caller_fn.raw_name.is_empty() && caller_fn.raw_name != "<unknown>" {
            call_site_suffix = format!(" @ {}", caller_fn.raw_name);
        }

        let kind_str = match call_kind {
            CallKind::Direct => "DIR",
            CallKind::Indirect => "IND",
            CallKind::Virtual => "VIR",
            CallKind::External => "EXT",
        };

        let callee_label = {
            let stats_map = self.fn_stats.borrow();
            if let Some(stats) = stats_map.get(&callee_id) {
                format!("F{}: {}", stats.id, stats.display_name)
            } else {
                callee_fn.demangled.clone()
            }
        };

        let indent = "    ".repeat(depth);

        if args_fmt.is_empty() {
            println!(
                "[{seq:04}] {:>2} {:<3} {}{}{}",
                depth, kind_str, indent, callee_label, call_site_suffix
            );
        } else {
            println!(
                "[{seq:04}] {:>2} {:<3} {}{}({}){}",
                depth, kind_str, indent, callee_label, args_fmt, call_site_suffix
            );
        }

        {
            let mut stack = self.call_stack.borrow_mut();
            stack.push(StackFrame {
                saved_rsp: regs.rsp.saturating_sub(8),
                fn_id: Some(callee_id),
            });
        }

        Ok(())
    }

    fn format_args(&self, regs: &user_regs_struct, callee_demangled: &str) -> String {
        if let Some(sig) = CallSignature::parse(callee_demangled) {
            self.format_args_typed(regs, &sig)
        } else {
            self.format_args_untyped(regs)
        }
    }

    fn format_args_typed(&self, regs: &user_regs_struct, sig: &CallSignature) -> String {
        let arg_regs = [regs.rdi, regs.rsi, regs.rdx, regs.rcx, regs.r8, regs.r9];
        let mut parts: Vec<String> = Vec::new();

        if sig.is_method {
            let this_val = arg_regs[0];
            let class_hint = sig.class_name.as_deref();
            if let Some(info) = self.get_or_create_object(this_val, class_hint) {
                let formatted = Self::format_object_with_location(&info, this_val, regs);
                parts.push(format!("this={}", formatted));
            } else {
                let class_name = sig.class_name.as_deref().unwrap_or("this");
                let loc = Self::format_stack_location(this_val, regs);
                parts.push(format!("this={}{}", class_name, loc));
            }
        }

        let mut reg_index = if sig.is_method { 1usize } else { 0usize };
        for (i, ty) in sig.param_types.iter().enumerate() {
            if reg_index >= arg_regs.len() {
                break;
            }
            let val = arg_regs[reg_index];
            let label = format!("arg{}", i);
            let formatted = self.format_typed_param(&label, ty, val, regs);
            parts.push(formatted);
            reg_index += 1;
        }

        parts.join(", ")
    }

    fn format_typed_param(
        &self,
        label: &str,
        ty: &str,
        val: u64,
        regs: &user_regs_struct,
    ) -> String {
        let ty_trim = ty.trim();
        let is_pointer_like = ty_trim.contains('*') || ty_trim.contains('&');

        if is_pointer_like && ty_trim.contains("char") {
            if let Some(s) = self.read_cstring(val, 128) {
                if Self::is_printable_ascii(&s) {
                    let truncated = Self::truncate_string(&s, 60);
                    return format!(r#"{}="{}""#, label, truncated);
                }
            }
        }

        if is_pointer_like {
            if let Some(sym) = self.elf.resolve_symbol(val) {
                if sym.name.starts_with("_ZTV") {
                    let dem = self.format_symbol(&sym.name);
                    let ty_name = Self::extract_vtable_type(&dem);
                    return format!("{}={{vtable({})}}", label, ty_name);
                }
                if !Self::is_infra_symbol(&sym.name) {
                    let dem = self.format_symbol(&sym.name);
                    return format!("{}=&{}", label, dem);
                }
            }

            let class_hint = Self::base_type_from_decl(ty_trim);
            if let Some(info) = self.get_or_create_object(val, class_hint.as_deref()) {
                let formatted = Self::format_object_with_location(&info, val, regs);
                return format!("{}={}", label, formatted);
            }

            let loc = Self::format_stack_location(val, regs);
            return format!("{}={}{}", label, ty_trim, loc);
        }

        if ty_trim.contains("int")
            || ty_trim.contains("long")
            || ty_trim.contains("short")
            || ty_trim.contains("size_t")
            || ty_trim.contains("unsigned")
        {
            return format!("{}={}", label, val as i64);
        }

        if let Some(sec) = self.elf.resolve_section(val) {
            if sec.name == ".rodata" {
                if let Some(s) = self.read_cstring(val, 128) {
                    if Self::is_printable_ascii(&s) {
                        let truncated = Self::truncate_string(&s, 60);
                        return format!(r#"{}="{}""#, label, truncated);
                    }
                }
            }
        }

        if val == 0 {
            return format!("{}=0", label);
        }

        if val < 1000 {
            return format!("{}={}", label, val);
        }

        format!("{}={:#x}", label, val)
    }

    fn format_args_untyped(&self, regs: &user_regs_struct) -> String {
        let arg_regs = [regs.rdi, regs.rsi, regs.rdx, regs.rcx, regs.r8, regs.r9];
        let mut parts: Vec<String> = Vec::new();
        let mut selected = [false; 6];

        for (i, &val) in arg_regs.iter().enumerate() {
            if val == 0 {
                continue;
            }
            if let Some(sec) = self.elf.resolve_section(val) {
                if sec.name == ".rodata" {
                    if let Some(s) = self.read_cstring(val, 128) {
                        if Self::is_printable_ascii(&s) {
                            let truncated = Self::truncate_string(&s, 60);
                            parts.push(format!(r#"arg{}="{}""#, i, truncated));
                            selected[i] = true;
                            if parts.len() >= 2 {
                                return parts.join(", ");
                            }
                        }
                    }
                }
            }
        }

        for (i, &val) in arg_regs.iter().enumerate() {
            if selected[i] || val == 0 {
                continue;
            }
            if val > 10 && val <= 0xffff {
                parts.push(format!("arg{}={}", i, val));
                selected[i] = true;
                if parts.len() >= 2 {
                    return parts.join(", ");
                }
            }
        }

        for (i, &val) in arg_regs.iter().enumerate() {
            if selected[i] || val == 0 {
                continue;
            }
            if let Some(sym) = self.elf.resolve_symbol(val) {
                if sym.name.starts_with("_ZTV") || Self::is_infra_symbol(&sym.name) {
                    continue;
                }
                let dem = self.format_symbol(&sym.name);
                parts.push(format!("arg{}=&{}", i, dem));
                selected[i] = true;
                if parts.len() >= 2 {
                    break;
                }
            }
        }

        for (i, &val) in arg_regs.iter().enumerate() {
            if selected[i] || val == 0 {
                continue;
            }
            if let Some(info) = self.get_or_create_object(val, None) {
                let label = Self::object_label(&info);
                parts.push(format!("arg{}={}", i, label));
                selected[i] = true;
                if parts.len() >= 2 {
                    break;
                }
            }
        }

        parts.join(", ")
    }

    fn extract_vtable_type(demangled: &str) -> String {
        let mut t = demangled.trim();
        if let Some(rest) = t.strip_prefix("vtable for ") {
            t = rest.trim();
        }
        if t.starts_with("{vtable(") && t.ends_with(")}") {
            let inner = &t["{vtable(".len()..t.len() - 2];
            inner.trim().to_string()
        } else {
            t.to_string()
        }
    }

    fn read_cstring(&self, addr: u64, max_len: usize) -> Option<String> {
        let buf = self.mem.read(addr, max_len).ok()?;
        let end = match buf.iter().position(|&b| b == 0) {
            Some(idx) => idx,
            None => buf.len(),
        };
        if end == 0 {
            return None;
        }
        let slice = &buf[..end];
        Some(String::from_utf8_lossy(slice).into_owned())
    }

    fn truncate_string(s: &str, max_chars: usize) -> String {
        let mut out = String::new();
        for (i, ch) in s.chars().enumerate() {
            if i >= max_chars.saturating_sub(3) {
                out.push_str("...");
                break;
            }
            out.push(ch);
        }
        out
    }

    fn is_printable_ascii(s: &str) -> bool {
        s.chars()
            .all(|c| c.is_ascii_graphic() || c == ' ' || c == '\t')
    }

    fn format_stack_location(val: u64, regs: &user_regs_struct) -> String {
        let rsp = regs.rsp;
        let delta = val as i64 - rsp as i64;
        if delta == 0 {
            "[rsp]".to_string()
        } else if delta > 0 && (delta as u64) <= 0x1000 {
            format!("[rsp+0x{:x}]", delta)
        } else if delta < 0 && (-delta as u64) <= 0x1000 {
            format!("[rsp-0x{:x}]", (-delta) as u64)
        } else {
            format!("[{:#x}]", val)
        }
    }

    fn resolve_memory_operand_address(&self, regs: &user_regs_struct, instr: &Instruction) -> u64 {
        if instr.is_ip_rel_memory_operand() {
            return instr.ip_rel_memory_address();
        }
        let base_reg = instr.memory_base();
        let index_reg = instr.memory_index();
        let scale = instr.memory_index_scale();
               let displ = instr.memory_displacement64();
        let base_val = if base_reg == Register::None {
            0
        } else {
            self.get_register_value(regs, base_reg)
        };
        let index_val = if index_reg == Register::None {
            0
        } else {
            self.get_register_value(regs, index_reg)
        };
        base_val
            .wrapping_add(index_val.wrapping_mul(scale as u64))
            .wrapping_add(displ)
    }

    fn get_register_value(&self, regs: &user_regs_struct, reg: Register) -> u64 {
        match reg {
            Register::RAX => regs.rax,
            Register::RBX => regs.rbx,
            Register::RCX => regs.rcx,
            Register::RDX => regs.rdx,
            Register::RSI => regs.rsi,
            Register::RDI => regs.rdi,
            Register::RBP => regs.rbp,
            Register::RSP => regs.rsp,
            Register::R8 => regs.r8,
            Register::R9 => regs.r9,
            Register::R10 => regs.r10,
            Register::R11 => regs.r11,
            Register::R12 => regs.r12,
            Register::R13 => regs.r13,
            Register::R14 => regs.r14,
            Register::R15 => regs.r15,
            Register::RIP => regs.rip,
            Register::EAX => regs.rax & 0xFFFF_FFFF,
            Register::EBX => regs.rbx & 0xFFFF_FFFF,
            Register::ECX => regs.rcx & 0xFFFF_FFFF,
            Register::EDX => regs.rdx & 0xFFFF_FFFF,
            Register::ESI => regs.rsi & 0xFFFF_FFFF,
            Register::EDI => regs.rdi & 0xFFFF_FFFF,
            Register::EBP => regs.rbp & 0xFFFF_FFFF,
            Register::ESP => regs.rsp & 0xFFFF_FFFF,
            _ => 0,
        }
    }
}
