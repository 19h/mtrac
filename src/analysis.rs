use crate::elf::ElfContext;
use crate::mem::RemoteMem;
use anyhow::Result;
use iced_x86::{Instruction, Mnemonic, OpKind, Register};
use nix::libc::user_regs_struct;
use rustc_demangle::demangle;
use std::cell::RefCell;

#[derive(Debug, Clone)]
struct CallEvent {
    rip: u64,
    target: u64,
    target_name: String,
    is_indirect: bool,
    args: [u64; 6], // RDI, RSI, RDX, RCX, R8, R9
}

pub struct Analyzer<'a> {
    elf: &'a ElfContext,
    mem: &'a RemoteMem,
    // We keep a history to detect patterns like (Global Access -> Call)
    pending_global: RefCell<Option<(String, String, u64)>>,
    call_depth: RefCell<usize>,
}

impl<'a> Analyzer<'a> {
    pub fn new(elf: &'a ElfContext, mem: &'a RemoteMem) -> Self {
        Self {
            elf,
            mem,
            pending_global: RefCell::new(None),
            call_depth: RefCell::new(0),
        }
    }

    pub fn should_trace(&self, rip: u64) -> bool {
        self.elf.is_in_main_binary(rip)
    }

    pub fn flush(&self) {
        // No-op for now, but good for future buffering
    }

    fn format_symbol(&self, name: &str) -> String {
        format!("{:#}", demangle(name))
    }

    pub fn analyze(
        &self,
        regs: &user_regs_struct,
        instr: &Instruction,
    ) -> Result<()> {
        let rip = regs.rip;

        // Handle Returns for Indentation (Heuristic)
        if instr.mnemonic() == Mnemonic::Ret {
            let mut depth = self.call_depth.borrow_mut();
            if *depth > 0 {
                *depth -= 1;
            }
            return Ok(());
        }

        // 1. Identify Globals
        // We buffer the last global access to see if it feeds into a call (VTable lookup)
        for i in 0..instr.op_count() {
            if instr.op_kind(i) == OpKind::Memory {
                let addr = self.resolve_memory_operand_address(regs, instr);
                if let Some(section) = self.elf.resolve_section(addr) {
                    match section.name.as_str() {
                        ".data" | ".bss" | ".rodata" | ".got" | ".got.plt" => {
                            let sym_name = self.elf.resolve_symbol(addr)
                                .map(|s| s.name.clone())
                                .unwrap_or_else(|| format!("offset +{:#x}", self.elf.to_static_addr(addr) - section.start));

                            // Store for context, but don't print yet if it's GOT/PLT (noise)
                            // If it's .rodata (strings), we might want to print it if it's an arg.
                            *self.pending_global.borrow_mut() = Some((section.name.clone(), sym_name, addr));
                        }
                        _ => {}
                    }
                }
            }
        }

        // 2. Identify Calls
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
                let reg = instr.op0_register();
                target_addr = self.get_register_value(regs, reg);
            }
            OpKind::Memory => {
                is_indirect = true;
                let mem_addr = self.resolve_memory_operand_address(regs, instr);
                match self.mem.read_u64(mem_addr) {
                    Ok(val) => target_addr = val,
                    Err(_) => target_addr = 0,
                }
            }
            _ => {}
        }

        if target_addr != 0 {
            let mut depth = self.call_depth.borrow_mut();
            let indent = "  ".repeat(*depth);

            // Resolve Target Name
            let raw_name = if let Some(sym) = self.elf.resolve_symbol(target_addr) {
                sym.name.clone()
            } else if let Some((module, offset)) = self.elf.resolve_module(target_addr) {
                format!("{} + {:#x}", module, offset)
            } else {
                "unknown".to_string()
            };

            let demangled_name = self.format_symbol(&raw_name);

            // Heuristic: Is this a Virtual Call?
            // Indirect call + Target is a symbol in .text
            let is_virtual = is_indirect && !raw_name.contains("unknown") && !raw_name.contains(".plt");

            let prefix = if is_virtual {
                "[VIRTUAL]"
            } else if is_indirect {
                "[INDIRECT]"
            } else {
                "[DIRECT]"
            };

            // Check if we had a relevant global access (e.g. loading a string arg)
            let mut context_note = String::new();
            if let Some((sec, sym, addr)) = self.pending_global.borrow().as_ref() {
                // If the global access was recent and looks like a string (rodata) and is in RDI/RSI...
                // For now, just print it if it's rodata
                if sec == ".rodata" {
                    context_note = format!(" (Ref: \"{}\")", sym);
                }
            }

            println!("{}{:<10} {} {}{}", indent, prefix, demangled_name, target_addr, context_note);

            // Print Args compactly
            // If arg is a pointer to rodata, print the string/symbol
            let args = [regs.rdi, regs.rsi, regs.rdx, regs.rcx, regs.r8, regs.r9];
            let arg_names = ["RDI", "RSI", "RDX", "RCX", "R8", "R9"];
            let mut arg_str = String::new();

            for (i, &val) in args.iter().enumerate() {
                if val == 0 { continue; }

                let val_desc = if let Some(sym) = self.elf.resolve_symbol(val) {
                    format!("&{}", self.format_symbol(&sym.name))
                } else if let Some(sec) = self.elf.resolve_section(val) {
                    if sec.name == ".rodata" {
                        // It's a string literal usually
                        "\"...\"".to_string()
                    } else {
                        format!("{:#x}", val)
                    }
                } else {
                    format!("{:#x}", val)
                };

                if !arg_str.is_empty() { arg_str.push_str(", "); }
                arg_str.push_str(&format!("{}={}", arg_names[i], val_desc));
            }

            if !arg_str.is_empty() {
                println!("{}           Args: {}", indent, arg_str);
            }

            // Increment depth for next calls
            *depth += 1;
        }

        // Clear pending global
        *self.pending_global.borrow_mut() = None;

        Ok(())
    }

    fn resolve_memory_operand_address(&self, regs: &user_regs_struct, instr: &Instruction) -> u64 {
        if instr.is_ip_rel_memory_operand() {
            return instr.ip_rel_memory_address();
        }

        let base_reg = instr.memory_base();
        let index_reg = instr.memory_index();
        let scale = instr.memory_index_scale();
        let displ = instr.memory_displacement64();

        let base_val = if base_reg == Register::None { 0 } else { self.get_register_value(regs, base_reg) };
        let index_val = if index_reg == Register::None { 0 } else { self.get_register_value(regs, index_reg) };

        base_val.wrapping_add(index_val.wrapping_mul(scale as u64)).wrapping_add(displ)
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
            Register::R8  => regs.r8,
            Register::R9  => regs.r9,
            Register::R10 => regs.r10,
            Register::R11 => regs.r11,
            Register::R12 => regs.r12,
            Register::R13 => regs.r13,
            Register::R14 => regs.r14,
            Register::R15 => regs.r15,
            Register::RIP => regs.rip,
            Register::EAX => regs.rax & 0xFFFFFFFF,
            Register::EBX => regs.rbx & 0xFFFFFFFF,
            Register::ECX => regs.rcx & 0xFFFFFFFF,
            Register::EDX => regs.rdx & 0xFFFFFFFF,
            Register::ESI => regs.rsi & 0xFFFFFFFF,
            Register::EDI => regs.rdi & 0xFFFFFFFF,
            Register::EBP => regs.rbp & 0xFFFFFFFF,
            Register::ESP => regs.rsp & 0xFFFFFFFF,
            _ => 0,
        }
    }
}
