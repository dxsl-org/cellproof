// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure Safe-Rust `CPW1` Remote Verification & Cross-Build Client (TCP & VirtIO `--watch-dir`).
//!
//! Enables lightweight hosts and bare-metal/userspace **CellOS** nodes to offload formal
//! verification (`VerifyJobRequest`) and cross-platform compilation + binary verification
//! (`BuildJobRequest` targeting Windows/Linux/macOS) to a `cellproof daemon`.

use std::io::{Read, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use cellproof_core::wire::{
    BuildJobReply, BuildJobRequest, VerifyJobReply, VerifyJobRequest, MAX_ARTIFACT_WIRE_BYTES,
};

const MAX_REPLY_BYTES: usize = MAX_ARTIFACT_WIRE_BYTES + 65_536;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DaemonTransport {
    Tcp(String),
    WatchDir(PathBuf),
}

#[derive(Clone, Debug)]
pub struct Cpw1Client {
    pub transport: DaemonTransport,
    pub timeout_ms: u32,
}

impl Cpw1Client {
    pub fn tcp(addr: impl Into<String>) -> Self {
        Self {
            transport: DaemonTransport::Tcp(addr.into()),
            timeout_ms: 60_000,
        }
    }

    pub fn watch_dir(dir: PathBuf) -> Self {
        Self {
            transport: DaemonTransport::WatchDir(dir),
            timeout_ms: 60_000,
        }
    }

    pub fn with_timeout_ms(mut self, timeout_ms: u32) -> Self {
        self.timeout_ms = timeout_ms;
        self
    }

    fn exchange_raw(&self, job_id: u64, frame: &[u8]) -> Result<Vec<u8>, String> {
        match &self.transport {
            DaemonTransport::Tcp(addr) => {
                let mut stream = TcpStream::connect(addr)
                    .map_err(|e| format!("CPW1 TCP connect to {addr} failed: {e}"))?;
                let dur = Duration::from_millis(u64::from(self.timeout_ms.max(1000)));
                let _ = stream.set_read_timeout(Some(dur));
                let _ = stream.set_write_timeout(Some(dur));
                stream
                    .write_all(&(frame.len() as u32).to_le_bytes())
                    .and_then(|_| stream.write_all(frame))
                    .and_then(|_| stream.flush())
                    .map_err(|e| format!("CPW1 TCP write failed: {e}"))?;

                let mut len_buf = [0u8; 4];
                stream
                    .read_exact(&mut len_buf)
                    .map_err(|e| format!("CPW1 TCP reply header read failed: {e}"))?;
                let reply_len = u32::from_le_bytes(len_buf) as usize;
                if reply_len > MAX_REPLY_BYTES {
                    return Err(format!(
                        "CPW1 TCP reply exceeds ceiling ({reply_len} bytes)"
                    ));
                }
                let mut reply = vec![0u8; reply_len];
                stream
                    .read_exact(&mut reply)
                    .map_err(|e| format!("CPW1 TCP reply body read failed: {e}"))?;
                Ok(reply)
            }
            DaemonTransport::WatchDir(dir) => {
                exchange_watch_dir(dir, job_id, frame, self.timeout_ms)
            }
        }
    }

    pub fn submit_verify(&self, req: &VerifyJobRequest) -> Result<VerifyJobReply, String> {
        let frame = req
            .encode()
            .map_err(|e| format!("encode VerifyJobRequest: {e:?}"))?;
        let raw = self.exchange_raw(req.job_id, &frame)?;
        VerifyJobReply::decode(&raw).map_err(|e| format!("decode VerifyJobReply: {e:?}"))
    }

    pub fn submit_build(&self, req: &BuildJobRequest) -> Result<BuildJobReply, String> {
        let frame = req
            .encode()
            .map_err(|e| format!("encode BuildJobRequest: {e:?}"))?;
        let raw = self.exchange_raw(req.job_id, &frame)?;
        BuildJobReply::decode(&raw).map_err(|e| format!("decode BuildJobReply: {e:?}"))
    }
}

fn exchange_watch_dir(
    dir: &Path,
    job_id: u64,
    frame: &[u8],
    timeout_ms: u32,
) -> Result<Vec<u8>, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("watch_dir mkdir: {e}"))?;
    let stem = format!("job_{job_id}");
    let tmp_req = dir.join(format!("{stem}.req.cpw1.tmp"));
    let req_path = dir.join(format!("{stem}.req.cpw1"));
    let rep_path = dir.join(format!("{stem}.rep.cpw1"));
    let _ = std::fs::remove_file(&rep_path);
    std::fs::write(&tmp_req, frame).map_err(|e| format!("write req tmp: {e}"))?;
    std::fs::rename(&tmp_req, &req_path).map_err(|e| format!("rename req: {e}"))?;

    let start = Instant::now();
    let deadline = Duration::from_millis(u64::from(timeout_ms.max(500)));
    while start.elapsed() < deadline {
        if rep_path.is_file() {
            return std::fs::read(&rep_path).map_err(|e| format!("read rep: {e}"));
        }
        std::thread::sleep(Duration::from_millis(25));
    }
    Err(format!(
        "CPW1 watch-dir timeout waiting for {}",
        rep_path.display()
    ))
}
