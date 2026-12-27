// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Containerized (`docker` / `podman`) `--network=none` `CommandRunner`.

use std::path::{Path, PathBuf};

use super::local::LocalSandboxedRunner;
use super::{CommandRunner, CommandSpec, RunOutcome, RunnerLimits};

#[derive(Clone, Debug)]
pub struct ContainerRunner {
    pub runtime: String,
    pub image: String,
    inner: LocalSandboxedRunner,
}

impl ContainerRunner {
    pub fn new(runtime: impl Into<String>, image: impl Into<String>) -> Self {
        Self {
            runtime: runtime.into(),
            image: image.into(),
            inner: LocalSandboxedRunner::new(),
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
            args.push(String::from("-e"));
            args.push(format!("{k}={v}"));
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
        self.inner.run(&wrapped, limits)
    }

    fn tool_available(&self, _tool: &str) -> bool {
        self.inner.tool_available(&self.runtime)
    }
}
