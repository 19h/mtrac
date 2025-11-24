use anyhow::{anyhow, Result};
use nix::sys::uio::{process_vm_readv, RemoteIoVec};
use nix::unistd::Pid;
use std::io::IoSliceMut;

pub struct RemoteMem {
    pid: Pid,
}

impl RemoteMem {
    pub fn new(pid: Pid) -> Self {
        Self { pid }
    }

    /// Reads a specific number of bytes from the remote process at the given address.
    pub fn read(&self, addr: u64, len: usize) -> Result<Vec<u8>> {
        let mut buf = vec![0u8; len];
        let local_iov = IoSliceMut::new(&mut buf);
        let remote_iov = RemoteIoVec {
            base: addr as usize,
            len,
        };

        let bytes_read = process_vm_readv(self.pid, &mut [local_iov], &[remote_iov])?;
        
        if bytes_read != len {
            // It's possible to read fewer bytes if we hit a page boundary or unmapped memory.
            // For instruction decoding, we usually need the full buffer or at least enough for the instruction.
            // We truncate to what we got.
            buf.truncate(bytes_read);
        }

        if buf.is_empty() {
            return Err(anyhow!("Failed to read memory at {:#x}", addr));
        }

        Ok(buf)
    }

    /// Reads a u64 (little endian) from the remote process.
    pub fn read_u64(&self, addr: u64) -> Result<u64> {
        let data = self.read(addr, 8)?;
        if data.len() != 8 {
            return Err(anyhow!("Failed to read 8 bytes at {:#x}", addr));
        }
        let val = u64::from_le_bytes(data.try_into().unwrap());
        Ok(val)
    }
}
