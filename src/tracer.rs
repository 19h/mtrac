use crate::analysis::Analyzer;
use crate::elf::ElfContext;
use crate::mem::RemoteMem;
use anyhow::{Context, Result};
use iced_x86::{Decoder, DecoderOptions};
use nix::sys::ptrace;
use nix::sys::wait::{waitpid, WaitStatus};
use nix::unistd::{execv, fork, ForkResult};
use std::ffi::CString;
use std::path::Path;

pub fn trace_command(path: &Path, args: &[String]) -> Result<()> {
    match unsafe { fork() }? {
        ForkResult::Parent { child } => {
            // Parent process: Tracer

            match waitpid(child, None)? {
                WaitStatus::Stopped(_, nix::sys::signal::Signal::SIGTRAP) => {}
                status => return Err(anyhow::anyhow!("Unexpected wait status: {:?}", status)),
            }

            let elf_ctx = ElfContext::new(path, child)
                .context("Failed to initialize ELF context")?;
            let mem = RemoteMem::new(child);
            let analyzer = Analyzer::new(&elf_ctx, &mem);

            println!("Attached to process {}. Load Base: {:#x}", child, elf_ctx.to_static_addr(0));
            println!("--------------------------------------------------------------------------------");

            loop {
                let regs = ptrace::getregs(child).context("Failed to get regs")?;

                // Optimization: Only decode and analyze if we are in the main binary
                if analyzer.should_trace(regs.rip) {
                    let code_bytes = match mem.read(regs.rip, 15) {
                        Ok(b) => b,
                        Err(_) => break,
                    };

                    let mut decoder = Decoder::with_ip(64, &code_bytes, regs.rip, DecoderOptions::NONE);
                    let instr = decoder.decode();

                    if let Err(e) = analyzer.analyze(&regs, &instr) {
                        eprintln!("Analysis error at {:#x}: {}", regs.rip, e);
                    }
                }

                ptrace::step(child, None).context("Failed to single step")?;

                match waitpid(child, None)? {
                    WaitStatus::Exited(_, code) => {
                        println!("--------------------------------------------------------------------------------");
                        println!("Process exited with code {}", code);
                        break;
                    }
                    WaitStatus::Signaled(_, sig, _) => {
                        println!("Process killed by signal {:?}", sig);
                        break;
                    }
                    WaitStatus::Stopped(_, sig) => {
                        if sig == nix::sys::signal::Signal::SIGTRAP {
                            continue;
                        } else {
                            // Pass signals? For now, just break/log
                            println!("Process received signal {:?}", sig);
                            break;
                        }
                    }
                    _ => break,
                }
            }

            analyzer.flush();
        }
        ForkResult::Child => {
            ptrace::traceme().expect("ptrace::traceme failed");

            let c_path = CString::new(path.to_str().unwrap()).unwrap();
            let mut c_args: Vec<CString> = vec![c_path.clone()];
            for arg in args {
                c_args.push(CString::new(arg.as_str()).unwrap());
            }

            execv(&c_path, &c_args).expect("execv failed");
            panic!("execv failed");
        }
    }

    Ok(())
}
