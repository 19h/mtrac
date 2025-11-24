use anyhow::Result;
use clap::Parser;
use std::path::PathBuf;

mod analysis;
mod elf;
mod mem;
mod tracer;

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    /// Path to the executable to trace
    #[arg(required = true)]
    program: PathBuf,

    /// Arguments for the target program
    #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
    args: Vec<String>,
}

fn main() -> Result<()> {
    let args = Args::parse();

    if !args.program.exists() {
        eprintln!("Error: Program '{:?}' not found.", args.program);
        std::process::exit(1);
    }

    println!("Starting tracer for: {:?}", args.program);
    tracer::trace_command(&args.program, &args.args)?;

    Ok(())
}
