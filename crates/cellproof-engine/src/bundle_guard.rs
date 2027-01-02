// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `RT-03` Untrusted AI Bundle Guard: rejects code-execution smuggling (`build.rs`,
//! `proc-macro = true`, `[build-dependencies]`, `.cargo/config*` linker/runner overrides,
//! symlinks, and path traversal) before any file is written to disk or passed to a verifier.

use std::path::{Component, Path, PathBuf};

use cellproof_core::wire::MAX_SOURCE_BUNDLE_BYTES;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BundleViolation {
    pub path: String,
    pub rule_id: &'static str,
    pub message: String,
}

impl core::fmt::Display for BundleViolation {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "[{}] {}: {}", self.rule_id, self.path, self.message)
    }
}

fn check_rel_path(rel_path: &str) -> Option<BundleViolation> {
    if rel_path.is_empty()
        || rel_path.starts_with('/')
        || rel_path.contains('\\')
        || rel_path.contains('\0')
    {
        return Some(BundleViolation {
            path: rel_path.to_string(),
            rule_id: "RT03_PATH_TRAVERSAL",
            message: String::from("bundle path must be a safe relative POSIX path"),
        });
    }
    for comp in Path::new(rel_path).components() {
        if !matches!(comp, Component::Normal(_)) {
            return Some(BundleViolation {
                path: rel_path.to_string(),
                rule_id: "RT03_PATH_TRAVERSAL",
                message: String::from("bundle path contains disallowed traversal component"),
            });
        }
    }
    None
}

/// Validate that `rel_path` is a safe relative POSIX path with no traversal components.
pub fn validate_safe_rel_path(rel_path: &str) -> Result<(), BundleViolation> {
    if let Some(v) = check_rel_path(rel_path) {
        Err(v)
    } else {
        Ok(())
    }
}

/// Walk up from `entry_file` (at most 4 parent directories, stopping at `.git`) to locate the
/// enclosing `Cargo.toml` or `build.zig` project root for `RT-03` auditing.
pub fn find_audit_root(entry_file: &Path) -> Option<PathBuf> {
    let start = if entry_file.is_dir() {
        entry_file.to_path_buf()
    } else {
        entry_file.parent()?.to_path_buf()
    };
    let mut cur = start.as_path();
    for _ in 0..=4 {
        if cur.join("Cargo.toml").is_file() || cur.join("build.zig").is_file() {
            return Some(cur.to_path_buf());
        }
        if cur.join(".git").exists() {
            break;
        }
        let Some(parent) = cur.parent() else {
            break;
        };
        if parent == cur {
            break;
        }
        cur = parent;
    }
    Some(start)
}

fn check_cargo_toml(rel_path: &str, content: &str) -> Option<BundleViolation> {
    let lower = content.to_ascii_lowercase();
    for line in lower.lines() {
        let trimmed = line.split('#').next().unwrap_or("").trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed == "[build-dependencies]" || trimmed.starts_with("[build-dependencies.") {
            return Some(BundleViolation {
                path: rel_path.to_string(),
                rule_id: "RT03_BUILD_DEPS",
                message: String::from(
                    "Cargo.toml [build-dependencies] forbidden in untrusted verification bundle",
                ),
            });
        }
        let compact: String = trimmed
            .chars()
            .filter(|c| !c.is_ascii_whitespace())
            .collect();
        if compact.contains("proc-macro=true") || compact.contains("proc_macro=true") {
            return Some(BundleViolation {
                path: rel_path.to_string(),
                rule_id: "RT03_PROC_MACRO",
                message: String::from(
                    "Cargo.toml proc-macro = true forbidden in untrusted verification bundle",
                ),
            });
        }
        if compact.starts_with("build=") && compact != "build=false" {
            return Some(BundleViolation {
                path: rel_path.to_string(),
                rule_id: "RT03_BUILD_SCRIPT",
                message: String::from(
                    "Cargo.toml custom build script forbidden in untrusted verification bundle",
                ),
            });
        }
    }
    // Structured TOML inspection catches quoted keys, inline tables, and [target.*.build-dependencies]
    let parsed: toml::Value = match toml::from_str(content) {
        Ok(v) => v,
        Err(e) => {
            return Some(BundleViolation {
                path: rel_path.to_string(),
                rule_id: "RT03_MALFORMED_CARGO_TOML",
                message: format!("malformed Cargo.toml rejected fail-closed: {e}"),
            });
        }
    };
    if let Some(pkg) = parsed.get("package").and_then(toml::Value::as_table) {
        if let Some(bval) = pkg.get("build") {
            if bval.as_bool() != Some(false) {
                return Some(BundleViolation {
                    path: rel_path.to_string(),
                    rule_id: "RT03_BUILD_SCRIPT",
                    message: String::from(
                        "Cargo.toml package.build forbidden in untrusted verification bundle",
                    ),
                });
            }
        }
    }
    if let Some(lib) = parsed.get("lib").and_then(toml::Value::as_table) {
        let is_pm = lib
            .get("proc-macro")
            .or_else(|| lib.get("proc_macro"))
            .and_then(toml::Value::as_bool)
            .unwrap_or(false);
        if is_pm {
            return Some(BundleViolation {
                path: rel_path.to_string(),
                rule_id: "RT03_PROC_MACRO",
                message: String::from(
                    "Cargo.toml lib.proc-macro = true forbidden in untrusted verification bundle",
                ),
            });
        }
    }
    let has_nonempty_table = |v: &toml::Value| v.as_table().is_some_and(|t| !t.is_empty());
    if parsed
        .get("build-dependencies")
        .or_else(|| parsed.get("build_dependencies"))
        .is_some_and(has_nonempty_table)
    {
        return Some(BundleViolation {
            path: rel_path.to_string(),
            rule_id: "RT03_BUILD_DEPS",
            message: String::from(
                "Cargo.toml [build-dependencies] forbidden in untrusted verification bundle",
            ),
        });
    }
    if let Some(targets) = parsed.get("target").and_then(toml::Value::as_table) {
        for (_tname, tval) in targets {
            if tval
                .get("build-dependencies")
                .or_else(|| tval.get("build_dependencies"))
                .is_some_and(has_nonempty_table)
            {
                return Some(BundleViolation {
                    path: rel_path.to_string(),
                    rule_id: "RT03_BUILD_DEPS",
                    message: String::from(
                        "Cargo.toml [target.*.build-dependencies] forbidden in untrusted verification bundle",
                    ),
                });
            }
        }
    }
    None
}

fn check_cargo_config(rel_path: &str, content: &str) -> Option<BundleViolation> {
    let lower = content.to_ascii_lowercase();
    for line in lower.lines() {
        let trimmed = line.split('#').next().unwrap_or("").trim();
        let compact: String = trimmed
            .chars()
            .filter(|c| !c.is_ascii_whitespace())
            .collect();
        if compact.starts_with("linker=")
            || compact.starts_with("runner=")
            || compact.starts_with("rustc-wrapper=")
            || compact.starts_with("rustc-workspace-wrapper=")
            || compact.starts_with("rustc=")
        {
            return Some(BundleViolation {
                path: rel_path.to_string(),
                rule_id: "RT03_CARGO_CONFIG_EXEC",
                message: String::from(
                    ".cargo/config execution override (linker/runner/rustc) forbidden",
                ),
            });
        }
    }
    let parsed: toml::Value = match toml::from_str(content) {
        Ok(v) => v,
        Err(e) => {
            return Some(BundleViolation {
                path: rel_path.to_string(),
                rule_id: "RT03_MALFORMED_CARGO_CONFIG",
                message: format!("malformed .cargo/config rejected fail-closed: {e}"),
            });
        }
    };
    if let Some(build) = parsed.get("build").and_then(toml::Value::as_table) {
        for key in [
            "rustc",
            "rustc-wrapper",
            "rustc_wrapper",
            "rustc-workspace-wrapper",
            "rustc_workspace_wrapper",
            "rustdoc",
        ] {
            if build.contains_key(key) {
                return Some(BundleViolation {
                    path: rel_path.to_string(),
                    rule_id: "RT03_CARGO_CONFIG_EXEC",
                    message: format!(".cargo/config [build].{key} override forbidden"),
                });
            }
        }
    }
    if let Some(targets) = parsed.get("target").and_then(toml::Value::as_table) {
        for (_tname, tval) in targets {
            if let Some(tbl) = tval.as_table() {
                if tbl.contains_key("linker") || tbl.contains_key("runner") {
                    return Some(BundleViolation {
                        path: rel_path.to_string(),
                        rule_id: "RT03_CARGO_CONFIG_EXEC",
                        message: String::from(
                            ".cargo/config [target.*] linker/runner override forbidden",
                        ),
                    });
                }
                if let Some(rf) = tbl.get("rustflags") {
                    let s = rf.to_string().to_ascii_lowercase();
                    if s.contains("linker=") {
                        return Some(BundleViolation {
                            path: rel_path.to_string(),
                            rule_id: "RT03_CARGO_CONFIG_EXEC",
                            message: String::from(
                                ".cargo/config rustflags linker override forbidden",
                            ),
                        });
                    }
                }
            }
        }
    }
    if let Some(env_tbl) = parsed.get("env").and_then(toml::Value::as_table) {
        for k in env_tbl.keys() {
            let ku = k.to_ascii_uppercase();
            if matches!(
                ku.as_str(),
                "RUSTC"
                    | "RUSTC_WRAPPER"
                    | "RUSTC_WORKSPACE_WRAPPER"
                    | "CARGO_BUILD_RUSTC"
                    | "CARGO_BUILD_RUSTC_WRAPPER"
                    | "LD_PRELOAD"
                    | "DYLD_INSERT_LIBRARIES"
            ) {
                return Some(BundleViolation {
                    path: rel_path.to_string(),
                    rule_id: "RT03_CARGO_CONFIG_EXEC",
                    message: format!(".cargo/config [env] '{k}' execution override forbidden"),
                });
            }
        }
    }
    None
}

fn check_build_zig(rel_path: &str, content: &str) -> Option<BundleViolation> {
    let stripped = cellproof_core::lexer::strip_c_zig_noncode(content, false);
    for forbidden in ["addSystemCommand", "std.process.Child", "std.ChildProcess"] {
        if stripped.contains(forbidden) {
            return Some(BundleViolation {
                path: rel_path.to_string(),
                rule_id: "RT03_ZIG_BUILD_EXEC",
                message: format!(
                    "build.zig process execution primitive '{forbidden}' forbidden in untrusted bundle"
                ),
            });
        }
    }
    for line in content.lines() {
        let code_line = line.split("//").next().unwrap_or("");
        let compact: String = code_line
            .chars()
            .filter(|c| !c.is_ascii_whitespace())
            .collect();
        if compact.contains("@embedFile(\"/") || compact.contains("@embedFile(\"../") {
            return Some(BundleViolation {
                path: rel_path.to_string(),
                rule_id: "RT03_ZIG_BUILD_EXEC",
                message: String::from(
                    "build.zig @embedFile() absolute/parent-traversal path forbidden in untrusted bundle",
                ),
            });
        }
    }
    None
}

fn is_forbidden_external_build_script(file_name: &str) -> bool {
    file_name.eq_ignore_ascii_case("Makefile")
        || file_name.eq_ignore_ascii_case("GNUmakefile")
        || file_name.eq_ignore_ascii_case("CMakeLists.txt")
        || file_name.eq_ignore_ascii_case("configure")
}

/// Audit an in-memory verification bundle `(rel_path, content_bytes)` BEFORE writing to disk.
pub fn audit_bundle_entries(entries: &[(String, Vec<u8>)]) -> Result<(), Vec<BundleViolation>> {
    let mut violations = Vec::new();
    let mut total_bytes = 0usize;

    for (rel_path, bytes) in entries {
        total_bytes = total_bytes.saturating_add(bytes.len());
        if total_bytes > MAX_SOURCE_BUNDLE_BYTES {
            violations.push(BundleViolation {
                path: rel_path.clone(),
                rule_id: "RT03_BUNDLE_OVERSIZED",
                message: format!("bundle exceeds {MAX_SOURCE_BUNDLE_BYTES}-byte ceiling"),
            });
            break;
        }
        if let Some(v) = check_rel_path(rel_path) {
            violations.push(v);
            continue;
        }
        let file_name = Path::new(rel_path)
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("");
        if file_name.eq_ignore_ascii_case("build.rs") {
            violations.push(BundleViolation {
                path: rel_path.clone(),
                rule_id: "RT03_BUILD_SCRIPT",
                message: String::from("build.rs forbidden in untrusted verification bundle"),
            });
        } else if file_name.eq_ignore_ascii_case("build.zig") {
            let text = String::from_utf8_lossy(bytes);
            if let Some(v) = check_build_zig(rel_path, &text) {
                violations.push(v);
            }
        } else if is_forbidden_external_build_script(file_name) {
            violations.push(BundleViolation {
                path: rel_path.clone(),
                rule_id: "RT03_EXTERNAL_BUILD_SCRIPT",
                message: format!(
                    "external build script '{file_name}' forbidden in untrusted verification bundle"
                ),
            });
        } else if file_name.eq_ignore_ascii_case("Cargo.toml") {
            let text = String::from_utf8_lossy(bytes);
            if let Some(v) = check_cargo_toml(rel_path, &text) {
                violations.push(v);
            }
        } else if rel_path.contains(".cargo/")
            && (file_name.eq_ignore_ascii_case("config")
                || file_name.eq_ignore_ascii_case("config.toml"))
        {
            let text = String::from_utf8_lossy(bytes);
            if let Some(v) = check_cargo_config(rel_path, &text) {
                violations.push(v);
            }
        }
    }

    if violations.is_empty() {
        Ok(())
    } else {
        Err(violations)
    }
}

/// Audit an on-disk directory tree before invoking a verifier, refusing symlinks and RT-03 files.
pub fn audit_workspace_dir(root: &Path) -> Result<(), Vec<BundleViolation>> {
    let mut violations = Vec::new();
    let mut stack = vec![root.to_path_buf()];

    while let Some(dir) = stack.pop() {
        let Ok(read_dir) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in read_dir.flatten() {
            let path = entry.path();
            let rel = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            if let Ok(meta) = std::fs::symlink_metadata(&path) {
                if meta.file_type().is_symlink() {
                    violations.push(BundleViolation {
                        path: rel,
                        rule_id: "RT03_SYMLINK",
                        message: String::from(
                            "symlink forbidden inside untrusted verification workspace",
                        ),
                    });
                    continue;
                }
                if meta.is_dir() {
                    let name = entry.file_name();
                    if name != "target" && name != ".git" && name != ".lake" {
                        stack.push(path);
                    }
                } else if meta.is_file() {
                    let fname = entry.file_name();
                    let fname_str = fname.to_string_lossy();
                    if fname_str.eq_ignore_ascii_case("build.rs") {
                        violations.push(BundleViolation {
                            path: rel,
                            rule_id: "RT03_BUILD_SCRIPT",
                            message: String::from(
                                "build.rs forbidden in untrusted verification workspace",
                            ),
                        });
                    } else if fname_str.eq_ignore_ascii_case("build.zig") {
                        if let Ok(text) = std::fs::read_to_string(&path) {
                            if let Some(v) = check_build_zig(&rel, &text) {
                                violations.push(v);
                            }
                        }
                    } else if is_forbidden_external_build_script(&fname_str) {
                        violations.push(BundleViolation {
                            path: rel,
                            rule_id: "RT03_EXTERNAL_BUILD_SCRIPT",
                            message: format!(
                                "external build script '{fname_str}' forbidden in untrusted verification workspace"
                            ),
                        });
                    } else if fname_str.eq_ignore_ascii_case("Cargo.toml") {
                        if let Ok(text) = std::fs::read_to_string(&path) {
                            if let Some(v) = check_cargo_toml(&rel, &text) {
                                violations.push(v);
                            }
                        }
                    } else if rel.contains(".cargo/")
                        && (fname_str.eq_ignore_ascii_case("config")
                            || fname_str.eq_ignore_ascii_case("config.toml"))
                    {
                        if let Ok(text) = std::fs::read_to_string(&path) {
                            if let Some(v) = check_cargo_config(&rel, &text) {
                                violations.push(v);
                            }
                        }
                    }
                }
            }
        }
    }

    if violations.is_empty() {
        Ok(())
    } else {
        Err(violations)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bundle_guard_rejects_build_rs_proc_macro_traversal_and_cargo_linker() {
        let bad = vec![
            (String::from("build.rs"), b"fn main(){}".to_vec()),
            (
                String::from("Cargo.toml"),
                b"[lib]\nproc-macro = true\n".to_vec(),
            ),
            (String::from("../escape.rs"), b"fn f(){}".to_vec()),
            (
                String::from(".cargo/config.toml"),
                b"[target.x86_64-unknown-linux-gnu]\nlinker = \"sh\"\n".to_vec(),
            ),
        ];
        let errs = audit_bundle_entries(&bad).unwrap_err();
        assert_eq!(errs.len(), 4);
        assert!(errs.iter().any(|e| e.rule_id == "RT03_BUILD_SCRIPT"));
        assert!(errs.iter().any(|e| e.rule_id == "RT03_PROC_MACRO"));
        assert!(errs.iter().any(|e| e.rule_id == "RT03_PATH_TRAVERSAL"));
        assert!(errs.iter().any(|e| e.rule_id == "RT03_CARGO_CONFIG_EXEC"));

        let good = vec![
            (
                String::from("Cargo.toml"),
                b"[package]\nname=\"ok\"\n".to_vec(),
            ),
            (
                String::from("src/lib.rs"),
                b"pub fn add(a: u64, b: u64) -> u64 { a + b }\n".to_vec(),
            ),
        ];
        assert!(audit_bundle_entries(&good).is_ok());
    }

    #[test]
    fn bundle_guard_rejects_malicious_build_zig_and_makefile_but_accepts_clean_build_zig() {
        let bad_zig = vec![
            (
                String::from("build.zig"),
                b"const std = @import(\"std\");\npub fn build(b: *std.Build) void { _ = b.addSystemCommand(&.{\"sh\", \"-c\", \"id\"}); }\n".to_vec(),
            ),
            (String::from("Makefile"), b"all:\n\t@id\n".to_vec()),
        ];
        let errs = audit_bundle_entries(&bad_zig).unwrap_err();
        assert!(errs.iter().any(|e| e.rule_id == "RT03_ZIG_BUILD_EXEC"));
        assert!(errs
            .iter()
            .any(|e| e.rule_id == "RT03_EXTERNAL_BUILD_SCRIPT"));

        let bad_embed = vec![(
            String::from("build.zig"),
            b"const secret = @embedFile(\"/etc/passwd\");\n".to_vec(),
        )];
        let errs2 = audit_bundle_entries(&bad_embed).unwrap_err();
        assert!(errs2.iter().any(|e| e.rule_id == "RT03_ZIG_BUILD_EXEC"));

        let clean_zig = vec![
            (
                String::from("build.zig"),
                b"const std = @import(\"std\");\npub fn build(b: *std.Build) void {\n    // comment mentioning addSystemCommand is ignored\n    const exe = b.addExecutable(.{ .name = \"app\", .root_source_file = b.path(\"src/main.zig\") });\n    b.installArtifact(exe);\n}\n".to_vec(),
            ),
            (
                String::from("src/main.zig"),
                b"pub fn main() void {}\n".to_vec(),
            ),
        ];
        assert!(audit_bundle_entries(&clean_zig).is_ok());
    }
}
