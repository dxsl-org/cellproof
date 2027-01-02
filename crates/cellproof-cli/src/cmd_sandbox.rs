// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof sandbox`: OS-level Spec-Guard process sandbox (`bwrap` on Linux,
//! `sandbox-exec` on macOS, temporary read-only fallback with `--strict` fail-closed mode)
//! plus mandatory pre/post SHA-256 protected-path attestation and `spec.lock` verification.

use std::collections::BTreeMap;
use std::fs::Permissions;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

use cellproof_core::receipt::sha256_hex;
use serde::Serialize;

use crate::cmd_lock::enforce_workspace_lock_policy;

const SANDBOX_PROTECTED_REL_PATHS: &[&str] = &[
    ".agents/specs",
    ".agents/hooks",
    ".cellproof",
    "cellproof.toml",
    ".git/hooks",
    ".git/config",
    ".claude",
    ".cursor",
    ".omy",
    ".opencode",
];

pub struct SandboxCliOpts {
    pub root: PathBuf,
    pub strict: bool,
    pub json: bool,
    pub command: Vec<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct SandboxReport {
    pub ok: bool,
    pub backend: String,
    pub child_exit_code: i32,
    pub protected_files_checked: usize,
    pub violation: Option<String>,
}

fn collect_manifest_entries(
    root: &Path,
    path: &Path,
    out: &mut BTreeMap<String, String>,
    depth: usize,
) {
    if depth > 12 {
        return;
    }
    let Ok(meta) = std::fs::symlink_metadata(path) else {
        return;
    };
    let rel = path
        .strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/");
    if meta.file_type().is_symlink() {
        let tgt = std::fs::read_link(path)
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .unwrap_or_else(|_| String::from("<unreadable>"));
        out.insert(rel, format!("symlink:{tgt}"));
    } else if meta.is_file() {
        let digest = std::fs::read(path)
            .map(|b| sha256_hex(&b))
            .unwrap_or_else(|_| String::from("<unreadable>"));
        out.insert(rel, digest);
    } else if meta.is_dir() {
        out.insert(format!("{rel}/"), String::from("dir"));
        if let Ok(rd) = std::fs::read_dir(path) {
            let mut children: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
            children.sort();
            for ch in children {
                collect_manifest_entries(root, &ch, out, depth + 1);
            }
        }
    }
}

pub fn snapshot_protected_manifest(root: &Path) -> BTreeMap<String, String> {
    let mut manifest = BTreeMap::new();
    for rel in SANDBOX_PROTECTED_REL_PATHS {
        let p = root.join(rel);
        if std::fs::symlink_metadata(&p).is_ok() {
            collect_manifest_entries(root, &p, &mut manifest, 0);
        }
    }
    manifest
}

fn existing_protected_abs_paths(abs_root: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for rel in SANDBOX_PROTECTED_REL_PATHS {
        let p = abs_root.join(rel);
        if std::fs::symlink_metadata(&p).is_ok() {
            out.push(p.clone());
            if let Ok(canon) = std::fs::canonicalize(&p) {
                if canon != p && !out.contains(&canon) {
                    out.push(canon);
                }
            }
        }
    }
    out
}

fn probe_bwrap() -> bool {
    if !cfg!(target_os = "linux") {
        return false;
    }
    Command::new("bwrap")
        .args(["--ro-bind", "/", "/", "true"])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

fn probe_sandbox_exec() -> bool {
    if !cfg!(target_os = "macos") {
        return false;
    }
    let bin = Path::new("/usr/bin/sandbox-exec");
    if !bin.is_file() {
        return false;
    }
    Command::new(bin)
        .args(["-p", "(version 1)(allow default)", "/usr/bin/true"])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

fn escape_sbpl(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

struct ReadonlyGuard {
    saved: Vec<(PathBuf, Permissions)>,
}

impl ReadonlyGuard {
    fn lock_paths(paths: &[PathBuf]) -> Self {
        let mut saved = Vec::new();
        let mut stack: Vec<PathBuf> = paths.to_vec();
        while let Some(cur) = stack.pop() {
            let Ok(meta) = std::fs::symlink_metadata(&cur) else {
                continue;
            };
            if meta.file_type().is_symlink() {
                continue;
            }
            if meta.is_dir() {
                if let Ok(rd) = std::fs::read_dir(&cur) {
                    for e in rd.flatten() {
                        stack.push(e.path());
                    }
                }
            } else if meta.is_file() {
                let orig = meta.permissions();
                if !orig.readonly() {
                    let mut ro = orig.clone();
                    ro.set_readonly(true);
                    if std::fs::set_permissions(&cur, ro).is_ok() {
                        saved.push((cur, orig));
                    }
                }
            }
        }
        Self { saved }
    }
}

impl Drop for ReadonlyGuard {
    fn drop(&mut self) {
        for (p, perms) in &self.saved {
            let _ = std::fs::set_permissions(p, perms.clone());
        }
    }
}

pub fn execute_sandbox(opts: &SandboxCliOpts) -> Result<SandboxReport, String> {
    let Some((prog, prog_args)) = opts.command.split_first() else {
        return Err(String::from("sandbox requires a command after `--`"));
    };
    let abs_root = std::fs::canonicalize(&opts.root).unwrap_or_else(|_| opts.root.clone());
    let pre_manifest = snapshot_protected_manifest(&abs_root);
    let protected_abs = existing_protected_abs_paths(&abs_root);

    let (backend, status) = if probe_bwrap() {
        let mut cmd = Command::new("bwrap");
        cmd.args(["--bind", "/", "/", "--dev", "/dev", "--proc", "/proc"]);
        for p in &protected_abs {
            cmd.arg("--ro-bind").arg(p).arg(p);
        }
        cmd.arg("--chdir")
            .arg(&abs_root)
            .arg("--")
            .arg(prog)
            .args(prog_args);
        let st = cmd
            .status()
            .map_err(|e| format!("failed to launch bwrap: {e}"))?;
        (String::from("linux-bwrap"), st)
    } else if probe_sandbox_exec() {
        let mut profile = String::from("(version 1)\n(allow default)\n");
        for p in &protected_abs {
            let esc = escape_sbpl(&p.to_string_lossy());
            profile.push_str(&format!(
                "(deny file-write* (subpath \"{esc}\") (literal \"{esc}\"))\n"
            ));
        }
        let st = Command::new("/usr/bin/sandbox-exec")
            .arg("-p")
            .arg(&profile)
            .arg("--")
            .arg(prog)
            .args(prog_args)
            .current_dir(&abs_root)
            .status()
            .map_err(|e| format!("failed to launch sandbox-exec: {e}"))?;
        (String::from("macos-sandbox-exec"), st)
    } else if opts.strict {
        return Ok(SandboxReport {
            ok: false,
            backend: String::from("unavailable"),
            child_exit_code: 2,
            protected_files_checked: pre_manifest.len(),
            violation: Some(String::from(
                "SandboxUnavailable: neither Linux `bwrap` nor macOS `sandbox-exec` is available under --strict",
            )),
        });
    } else {
        let _guard = ReadonlyGuard::lock_paths(&protected_abs);
        let st = Command::new(prog)
            .args(prog_args)
            .current_dir(&abs_root)
            .status()
            .map_err(|e| format!("failed to launch `{prog}`: {e}"))?;
        (String::from("readonly-fallback"), st)
    };

    // Mandatory post-run cryptographic attestation over all protected paths
    let post_manifest = snapshot_protected_manifest(&abs_root);
    if post_manifest != pre_manifest {
        let mut changed = Vec::new();
        for (k, v) in &post_manifest {
            if pre_manifest.get(k) != Some(v) {
                changed.push(k.clone());
            }
        }
        for k in pre_manifest.keys() {
            if !post_manifest.contains_key(k) {
                changed.push(format!("{k} (deleted)"));
            }
        }
        return Ok(SandboxReport {
            ok: false,
            backend,
            child_exit_code: 2,
            protected_files_checked: pre_manifest.len().max(post_manifest.len()),
            violation: Some(format!(
                "ProtectedPathMutated: protected trust-root files changed during sandboxed run: {}",
                changed.join(", ")
            )),
        });
    }

    let lock_path = abs_root.join(".agents/specs/spec.lock");
    if lock_path.is_file() {
        if let Err(e) =
            enforce_workspace_lock_policy(&abs_root, Some(&lock_path), None, None, None, &[])
        {
            return Ok(SandboxReport {
                ok: false,
                backend,
                child_exit_code: 2,
                protected_files_checked: pre_manifest.len(),
                violation: Some(format!("LockVerificationFailed: {e}")),
            });
        }
    }

    let code = status.code().unwrap_or(1);
    Ok(SandboxReport {
        ok: status.success(),
        backend,
        child_exit_code: code,
        protected_files_checked: pre_manifest.len(),
        violation: None,
    })
}

pub fn run_sandbox(opts: SandboxCliOpts) -> ExitCode {
    match execute_sandbox(&opts) {
        Ok(rep) => {
            if opts.json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            } else if let Some(v) = &rep.violation {
                eprintln!("cellproof sandbox [{}]: BLOCKED — {v}", rep.backend);
            }
            if rep.violation.is_some() {
                ExitCode::from(2)
            } else {
                ExitCode::from(rep.child_exit_code.clamp(0, 255) as u8)
            }
        }
        Err(e) => {
            if opts.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({ "ok": false, "error": e }))
                        .unwrap()
                );
            } else {
                eprintln!("cellproof sandbox: {e}");
            }
            ExitCode::from(2)
        }
    }
}
