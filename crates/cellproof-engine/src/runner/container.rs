// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Containerized (`docker` / `podman`) `--network=none` `CommandRunner`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex, OnceLock};

use super::local::LocalSandboxedRunner;
use super::{CommandRunner, CommandSpec, RunOutcome, RunStatus, RunnerLimits};

fn host_unix_uid_gid() -> Option<&'static str> {
    if !cfg!(unix) {
        return None;
    }
    static UID_GID: OnceLock<Option<String>> = OnceLock::new();
    UID_GID
        .get_or_init(|| {
            let uid_out = Command::new("id").arg("-u").output().ok()?;
            let gid_out = Command::new("id").arg("-g").output().ok()?;
            if !uid_out.status.success() || !gid_out.status.success() {
                return None;
            }
            let uid = String::from_utf8(uid_out.stdout).ok()?.trim().to_string();
            let gid = String::from_utf8(gid_out.stdout).ok()?.trim().to_string();
            if uid.is_empty()
                || gid.is_empty()
                || !uid.bytes().all(|b| b.is_ascii_digit())
                || !gid.bytes().all(|b| b.is_ascii_digit())
            {
                return None;
            }
            Some(format!("{uid}:{gid}"))
        })
        .as_deref()
}

#[derive(Clone, Debug)]
pub struct ContainerRunner {
    pub runtime: String,
    pub image: String,
    inner: LocalSandboxedRunner,
    probe_cache: Arc<Mutex<BTreeMap<String, bool>>>,
}

impl ContainerRunner {
    pub fn new(runtime: impl Into<String>, image: impl Into<String>) -> Self {
        Self {
            runtime: runtime.into(),
            image: image.into(),
            inner: LocalSandboxedRunner::new(),
            probe_cache: Arc::new(Mutex::new(BTreeMap::new())),
        }
    }

    /// Rewrite a host argument path located inside `mount_root` into `/work/<rel>`.
    pub fn map_arg_to_container(arg: &str, mount_root: &Path) -> String {
        if let Some((prefix, val)) = arg.split_once('=') {
            let mapped = Self::map_arg_to_container(val, mount_root);
            if mapped != val {
                return format!("{prefix}={mapped}");
            }
        }
        let candidate = Path::new(arg);
        if let Ok(rel) = candidate.strip_prefix(mount_root) {
            return format!("/work/{}", rel.to_string_lossy().replace('\\', "/"));
        }
        if let (Ok(canon_arg), Ok(canon_root)) =
            (candidate.canonicalize(), mount_root.canonicalize())
        {
            if let Ok(rel) = canon_arg.strip_prefix(&canon_root) {
                return format!("/work/{}", rel.to_string_lossy().replace('\\', "/"));
            }
        }
        String::from(arg)
    }
}

impl CommandRunner for ContainerRunner {
    fn run(&self, spec: &CommandSpec, limits: &RunnerLimits) -> RunOutcome {
        let mut args = vec![
            String::from("run"),
            String::from("--rm"),
            String::from("--network=none"),
            format!("--memory={}m", limits.max_memory_mb.max(256)),
        ];
        if let Some(ug) = host_unix_uid_gid() {
            args.push(String::from("--user"));
            args.push(String::from(ug));
        }
        if spec.stdin_bytes.is_some() {
            args.push(String::from("-i"));
        }
        let mount_root: Option<PathBuf> = spec.cwd.clone().or_else(|| std::env::current_dir().ok());
        if let Some(root) = &mount_root {
            args.push(String::from("-v"));
            args.push(format!("{}:/work", root.display()));
            args.push(String::from("-w"));
            args.push(String::from("/work"));
        }
        for (k, v) in &spec.extra_env {
            let mapped_v = if let Some(root) = &mount_root {
                Self::map_arg_to_container(v, root)
            } else {
                v.clone()
            };
            args.push(String::from("-e"));
            args.push(format!("{k}={mapped_v}"));
        }
        args.push(self.image.clone());
        args.push(spec.program.clone());
        if let Some(root) = &mount_root {
            args.extend(
                spec.args
                    .iter()
                    .map(|a| Self::map_arg_to_container(a, root)),
            );
        } else {
            args.extend(spec.args.iter().cloned());
        }

        let wrapped = CommandSpec {
            program: self.runtime.clone(),
            args,
            cwd: None,
            stdin_bytes: spec.stdin_bytes.clone(),
            extra_env: Default::default(),
        };
        let mut out = self.inner.run(&wrapped, limits);
        if out.status == RunStatus::NonZero(127) {
            out.status = RunStatus::ToolUnavailable;
        }
        out
    }

    fn tool_available(&self, tool: &str) -> bool {
        if !self.inner.tool_available(&self.runtime) {
            return false;
        }
        if let Ok(guard) = self.probe_cache.lock() {
            if let Some(&cached) = guard.get(tool) {
                return cached;
            }
        }
        let probe = CommandSpec::new(
            &self.runtime,
            [
                "run",
                "--rm",
                "--network=none",
                "--entrypoint",
                "sh",
                &self.image,
                "-c",
                "command -v \"$1\" >/dev/null 2>&1",
                "--",
                tool,
            ],
        );
        let probe_limits = RunnerLimits {
            timeout_ms: 10_000,
            ..RunnerLimits::default()
        };
        let available = self.inner.run(&probe, &probe_limits).status == RunStatus::Success;
        if let Ok(mut guard) = self.probe_cache.lock() {
            guard.insert(String::from(tool), available);
        }
        available
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn map_arg_to_container_rewrites_workspace_paths_and_key_value_flags() {
        let root = Path::new("/host/workspace");
        assert_eq!(
            ContainerRunner::map_arg_to_container(
                "/host/workspace/dist/linux-x64/.cp-scratch-abc/cargo-target",
                root
            ),
            "/work/dist/linux-x64/.cp-scratch-abc/cargo-target"
        );
        assert_eq!(
            ContainerRunner::map_arg_to_container(
                "linker=/host/workspace/dist/linux-x64/.cp-scratch-abc/cellproof-zig-ld.sh",
                root
            ),
            "linker=/work/dist/linux-x64/.cp-scratch-abc/cellproof-zig-ld.sh"
        );
        assert_eq!(
            ContainerRunner::map_arg_to_container("/outside/path", root),
            "/outside/path"
        );
    }
}
