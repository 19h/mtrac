use crate::elf::ElfContext;
use crate::mem::RemoteMem;
use anyhow::Result;
use iced_x86::{Instruction, Mnemonic, OpKind, Register};
use nix::libc::user_regs_struct;
use rustc_demangle::try_demangle;
use cpp_demangle::Symbol as CppSymbol;
use std::cell::RefCell;

const INFRA_SYMBOL_PREFIXES: [&str; 6] = [
    "__cxa_",
    "__libc_",
    "__gmon_",
    "_ITM_",
    "__frame_dummy",
    "__do_global_dtors_aux",
];

const INFRA_SYMBOL_EXACT: [&str; 3] = [
    "__dso_handle",
    "_DYNAMIC",
    "_GLOBAL_OFFSET_TABLE_",
];

const INFRA_CALLEE_MATCH: [&str; 3] = [
    "deregister_tm_clones",
    "register_tm_clones",
    "__libc_start_main",
];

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

pub struct Analyzer<'a> {
    elf: &'a ElfContext,
    mem: &'a RemoteMem,
    call_stack: RefCell<Vec<u64>>,
}

impl<'a> Analyzer<'a> {
    pub fn new(elf: &'a ElfContext, mem: &'a RemoteMem) -> Self {
        Self {
            elf,
            mem,
            call_stack: RefCell::new(Vec::new()),
        }
    }

    pub fn should_trace(&self, rip: u64) -> bool {
        self.elf.is_in_main_binary(rip)
    }

    pub fn flush(&self) {}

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

    fn update_stack_depth(&self, current_rsp: u64) {
        let mut stack = self.call_stack.borrow_mut();
        while let Some(&saved_rsp) = stack.last() {
            if current_rsp > saved_rsp {
                stack.pop();
            } else {
                break;
            }
        }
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

        let caller_sym_opt = self.elf.resolve_symbol(regs.rip);
        let mut call_site_suffix = String::new();

        if let Some(caller_sym) = caller_sym_opt {
            let caller_name = self.format_symbol(&caller_sym.name);
            if Self::is_infra_caller(&caller_sym.name, &caller_name) {
                return Ok(());
            }
            let static_rip = self.elf.to_static_addr(regs.rip);
            let offset = static_rip.saturating_sub(caller_sym.addr);
            call_site_suffix = if offset > 0 {
                format!(" @ {}+{:#x}", caller_name, offset)
            } else {
                format!(" @ {}", caller_name)
            };
        }

        let (raw_name, is_external_plt) = if let Some(sym) = self.elf.resolve_symbol(target_addr) {
            (sym.name.clone(), false)
        } else if let Some((module, offset)) = self.elf.resolve_module(target_addr) {
            (format!("{} + {:#x}", module, offset), false)
        } else if let Some(sec) = self.elf.resolve_section(target_addr) {
            if sec.name == ".plt" || sec.name == ".plt.got" {
                ("<external@plt>".to_string(), true)
            } else {
                ("<unknown>".to_string(), false)
            }
        } else {
            ("<unknown>".to_string(), false)
        };

        let demangled = self.format_symbol(&raw_name);

        if Self::is_infra_callee(&raw_name, &demangled) {
            return Ok(());
        }

        enum CallKind {
            Direct,
            Indirect,
            Virtual,
        }

        let call_kind = if is_indirect {
            if !is_external_plt && demangled.contains("::") && !raw_name.contains("unknown") {
                CallKind::Virtual
            } else {
                CallKind::Indirect
            }
        } else {
            CallKind::Direct
        };

        let prefix = match call_kind {
            CallKind::Direct => "",
            CallKind::Indirect => "[INDIRECT] ",
            CallKind::Virtual => "[VIRTUAL] ",
        };

        let args_fmt = self.format_args(regs, &demangled);

        let mut stack = self.call_stack.borrow_mut();
        let depth = stack.len();

        let indent = if depth > 0 {
            format!("{}|-> ", "    ".repeat(depth - 1))
        } else {
            "[+] ".to_string()
        };

        if args_fmt.is_empty() {
            println!("{}{}{}{}", indent, prefix, demangled, call_site_suffix);
        } else {
            println!(
                "{}{}{}({}){}",
                indent, prefix, demangled, args_fmt, call_site_suffix
            );
        }

        stack.push(regs.rsp.saturating_sub(8));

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
            let class_name = sig.class_name.as_deref().unwrap_or("this");
            let loc = Self::format_stack_location(this_val, regs);
            parts.push(format!("this={}*{}", class_name, loc));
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

            let loc = Self::format_stack_location(val, regs);
            return format!("{}={}*{}", label, ty_trim, loc);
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

    fn resolve_memory_operand_address(
        &self,
        regs: &user_regs_struct,
        instr: &Instruction,
    ) -> u64 {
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
