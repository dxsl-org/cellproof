// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Portable Zero-LLVM Toolchain Pack Manager (`cellproof toolchain install [--zero-llvm]`
//! and `cellproof toolchain pack`).
//!
//! Designed for air-gapped **CellOS Tier-2 VMs** (`/system/toolchains`) and desktop hosts
//! (`~/.cellproof/toolchains`): verifies SHA-256 digests before extraction, enforces `RT-03`
//! Tar-Slip / symlink refusal, and generates `toolchain-pack.toml` + `env.sh` + `env.ps1`.

use std::path::{Component, Path, PathBuf};

use cellproof_core::binary::TargetTriple;
use cellproof_core::receipt::sha256_hex;
use serde::{Deserialize, Serialize};

use crate::runner::{CommandRunner, CommandSpec, RunStatus, RunnerLimits};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ToolchainProfile {
    ZeroLlvm,
    Verifiers,
    All,
}

impl ToolchainProfile {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "zero-llvm" | "zerollvm" | "fast-native" => Ok(Self::ZeroLlvm),
            "verifiers" | "provers" => Ok(Self::Verifiers),
            "all" | "full" => Ok(Self::All),
            other => Err(format!(
                "unknown toolchain profile '{other}' (expected zero-llvm|verifiers|all)"
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ZeroLlvm => "zero-llvm",
            Self::Verifiers => "verifiers",
            Self::All => "all",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackComponentSpec {
    pub name: String,
    pub role: String,
    pub zero_llvm: bool,
    pub builtin: bool,
    pub status: String,
    pub installed_path: Option<String>,
    pub sha256: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolchainPackManifest {
    pub schema_version: u32,
    pub profile: String,
    pub host_target: String,
    pub install_root: String,
    pub bundle_sha256: Option<String>,
    pub tools: Vec<PackComponentSpec>,
}

#[derive(Clone, Debug)]
pub struct ToolchainInstallOpts {
    pub profile: ToolchainProfile,
    pub explicit_dir: Option<PathBuf>,
    pub cellos_system: bool,
    pub bundle: Option<PathBuf>,
    pub url: Option<String>,
    pub expected_sha256: Option<String>,
    pub dry_run: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ToolchainInstallReport {
    pub ok: bool,
    pub dry_run: bool,
    pub profile: String,
    pub host_target: String,
    pub install_root: String,
    pub bin_dir: String,
    pub manifest_path: String,
    pub env_sh_path: String,
    pub env_ps1_path: String,
    pub bundle_sha256: Option<String>,
    pub components: Vec<PackComponentSpec>,
    pub notes: Vec<String>,
}

/// Resolve installation directory priority:
/// `--dir` > `/system/toolchains` (`--cellos-system`) > `$CELLPROOF_TOOLCHAIN_DIR` > `~/.cellproof/toolchains`.
pub fn resolve_toolchain_dir(explicit: Option<&Path>, cellos_system: bool) -> PathBuf {
    if let Some(p) = explicit {
        return p.to_path_buf();
    }
    if cellos_system {
        return PathBuf::from("/system/toolchains");
    }
    if let Some(env_dir) = std::env::var_os("CELLPROOF_TOOLCHAIN_DIR") {
        let p = PathBuf::from(env_dir);
        if !p.as_os_str().is_empty() {
            return p;
        }
    }
    if let Some(home) = std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE")) {
        return PathBuf::from(home).join(".cellproof").join("toolchains");
    }
    PathBuf::from(".cellproof/toolchains")
}

/// Audit a `tar -tzf` listing BEFORE extraction to prevent Tar-Slip (`..`, absolute paths,
/// backslashes, or NUL bytes).
pub fn audit_tar_listing(listing: &str) -> Result<Vec<String>, String> {
    let mut entries = Vec::new();
    for raw in listing.lines() {
        let line = raw.trim();
        if line.is_empty() || line == "." || line == "./" {
            continue;
        }
        let norm = line.strip_prefix("./").unwrap_or(line);
        if norm.is_empty() {
            continue;
        }
        if norm.starts_with('/') || norm.contains('\\') || norm.contains('\0') {
            return Err(format!(
                "RT03_PATH_TRAVERSAL: unsafe archive entry '{line}'"
            ));
        }
        for comp in Path::new(norm).components() {
            match comp {
                Component::Normal(_) | Component::CurDir => {}
                _ => {
                    return Err(format!(
                        "RT03_PATH_TRAVERSAL: disallowed path component in archive entry '{line}'"
                    ));
                }
            }
        }
        entries.push(norm.to_string());
    }
    Ok(entries)
}

fn check_no_symlinks_recursive(root: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let rd = std::fs::read_dir(&dir).map_err(|e| format!("read_dir {}: {e}", dir.display()))?;
        for entry in rd.flatten() {
            let p = entry.path();
            let meta = std::fs::symlink_metadata(&p)
                .map_err(|e| format!("metadata {}: {e}", p.display()))?;
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "RT03_SYMLINK: symlink forbidden inside toolchain bundle: {}",
                    p.display()
                ));
            }
            if meta.is_dir() {
                stack.push(p);
            } else if meta.is_file() {
                files.push(p);
            }
        }
    }
    files.sort();
    Ok(files)
}

/// Package a directory of portable Zero-LLVM toolchain binaries into a verified `.tar.gz`
/// archive (for air-gapped CellOS Tier-2 / offline distribution), returning `(sha256_hex, file_count)`.
pub fn pack_toolchain_bundle(
    source_dir: &Path,
    out_archive: &Path,
    runner: &dyn CommandRunner,
) -> Result<(String, usize), String> {
    if !source_dir.is_dir() {
        return Err(format!(
            "toolchain source directory not found: {}",
            source_dir.display()
        ));
    }
    let files = check_no_symlinks_recursive(source_dir)?;
    if files.is_empty() {
        return Err(format!(
            "no files found in toolchain source directory {}",
            source_dir.display()
        ));
    }
    if let Some(parent) = out_archive.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
        }
    }
    let out_s = out_archive.to_string_lossy().into_owned();
    let src_s = source_dir.to_string_lossy().into_owned();
    let outcome = runner.run(
        &CommandSpec::new("tar", ["-czf", &out_s, "-C", &src_s, "."]),
        &RunnerLimits {
            timeout_ms: 60_000,
            ..RunnerLimits::default()
        },
    );
    if outcome.status != RunStatus::Success {
        return Err(format!(
            "tar pack failed ({:?}): {}",
            outcome.status,
            outcome.stderr.trim()
        ));
    }
    let archive_bytes = std::fs::read(out_archive)
        .map_err(|e| format!("read packed archive {}: {e}", out_archive.display()))?;
    let digest = sha256_hex(&archive_bytes);
    Ok((digest, files.len()))
}

fn planned_components(profile: ToolchainProfile) -> Vec<(&'static str, &'static str, bool, bool)> {
    // (name, role, zero_llvm, builtin)
    let mut list = vec![(
        "cellproof-qfbv-cdcl",
        "Built-in Pure-Rust QF_BV + CDCL V3 binary & spec solver",
        true,
        true,
    )];
    if matches!(profile, ToolchainProfile::ZeroLlvm | ToolchainProfile::All) {
        list.extend([
            (
                "zig",
                "Zero-LLVM Zig native backend (`zig -fno-llvm` + self-hosted ELF/Mach-O linker)",
                true,
                false,
            ),
            (
                "tcc",
                "Tiny C Compiler (instant x86_64/arm64/riscv64 C build)",
                true,
                false,
            ),
            (
                "x86_64-win32-tcc",
                "Tiny C Compiler PE32+ Windows cross-compiler",
                true,
                false,
            ),
            ("cproc", "C11 frontend for QBE", true, false),
            (
                "qbe",
                "QBE lightweight SSA backend (x86_64/arm64/riscv64)",
                true,
                false,
            ),
            (
                "rustc-clif",
                "Rust Cranelift codegen backend (Zero-LLVM)",
                true,
                false,
            ),
            (
                "cargo-clif",
                "Cargo Cranelift wrapper (Zero-LLVM)",
                true,
                false,
            ),
            ("wild", "Pure-Rust ultra-fast ELF linker", true, false),
        ]);
    }
    if matches!(profile, ToolchainProfile::Verifiers | ToolchainProfile::All) {
        list.extend([
            (
                "z3",
                "Optional external SMT solver (QF_NIA / unbounded Int)",
                false,
                false,
            ),
            (
                "lean",
                "Lean 4 foundational proof checker (V4 / Zean)",
                false,
                false,
            ),
            (
                "leanchecker",
                "Lean 4 clean-kernel replay checker",
                false,
                false,
            ),
            ("verus", "Rust deductive verifier (V2)", false, false),
            ("kani", "Rust CBMC bounded model checker (V2)", false, false),
            ("esbmc", "C/C++17 bounded model checker (V2)", false, false),
            (
                "crosshair",
                "Python Monty symbolic verifier (V2)",
                false,
                false,
            ),
        ]);
    }
    list
}

fn find_in_host_path(tool: &str) -> Option<PathBuf> {
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let cand = dir.join(tool);
        if cand.is_file() {
            return Some(cand);
        }
        #[cfg(windows)]
        {
            let exe = dir.join(format!("{tool}.exe"));
            if exe.is_file() {
                return Some(exe);
            }
        }
    }
    None
}

fn write_env_scripts(install_root: &Path, bin_dir: &Path) -> Result<(PathBuf, PathBuf), String> {
    let root_s = install_root.to_string_lossy().replace('\\', "/");
    let bin_s = bin_dir.to_string_lossy().replace('\\', "/");
    let env_sh = install_root.join("env.sh");
    let env_ps1 = install_root.join("env.ps1");

    let sh_body = format!(
        "# Generated by cellproof toolchain install\nexport CELLPROOF_TOOLCHAIN_DIR=\"{root_s}\"\nexport PATH=\"{bin_s}:$PATH\"\n"
    );
    let ps1_body = format!(
        "# Generated by cellproof toolchain install\n$env:CELLPROOF_TOOLCHAIN_DIR = \"{root_s}\"\n$env:PATH = \"{bin_s};$env:PATH\"\n"
    );
    std::fs::write(&env_sh, sh_body).map_err(|e| format!("write {}: {e}", env_sh.display()))?;
    std::fs::write(&env_ps1, ps1_body).map_err(|e| format!("write {}: {e}", env_ps1.display()))?;
    Ok((env_sh, env_ps1))
}

/// Install or plan a portable Zero-LLVM / Verifiers toolchain pack into `install_root`
/// (`~/.cellproof/toolchains` or CellOS `/system/toolchains`).
pub fn install_toolchain_pack(
    opts: &ToolchainInstallOpts,
    runner: &dyn CommandRunner,
) -> Result<ToolchainInstallReport, String> {
    let host = TargetTriple::host_default();
    let install_root = resolve_toolchain_dir(opts.explicit_dir.as_deref(), opts.cellos_system);
    let bin_dir = install_root.join("bin");
    let manifest_path = install_root.join("toolchain-pack.toml");
    let env_sh_path = install_root.join("env.sh");
    let env_ps1_path = install_root.join("env.ps1");
    let specs = planned_components(opts.profile);

    if opts.dry_run {
        let components = specs
            .into_iter()
            .map(|(name, role, zero_llvm, builtin)| {
                let found = if builtin {
                    Some(String::from("<built-in>"))
                } else {
                    find_in_host_path(name).map(|p| p.to_string_lossy().replace('\\', "/"))
                };
                let status = if builtin {
                    "builtin-ready"
                } else if found.is_some() {
                    "host-available"
                } else {
                    "planned"
                };
                PackComponentSpec {
                    name: String::from(name),
                    role: String::from(role),
                    zero_llvm,
                    builtin,
                    status: String::from(status),
                    installed_path: found,
                    sha256: None,
                }
            })
            .collect();
        return Ok(ToolchainInstallReport {
            ok: true,
            dry_run: true,
            profile: String::from(opts.profile.as_str()),
            host_target: String::from(host.canonical_slug()),
            install_root: install_root.to_string_lossy().replace('\\', "/"),
            bin_dir: bin_dir.to_string_lossy().replace('\\', "/"),
            manifest_path: manifest_path.to_string_lossy().replace('\\', "/"),
            env_sh_path: env_sh_path.to_string_lossy().replace('\\', "/"),
            env_ps1_path: env_ps1_path.to_string_lossy().replace('\\', "/"),
            bundle_sha256: opts.expected_sha256.clone(),
            components,
            notes: vec![
                String::from("Dry-run only: no files were written."),
                String::from(
                    "For air-gapped CellOS Tier-2 installs, pack binaries on a build host with `cellproof toolchain pack <dir> --out pack.tar.gz` and install with `--bundle pack.tar.gz --sha256 <digest>`.",
                ),
            ],
        });
    }

    std::fs::create_dir_all(&bin_dir).map_err(|e| format!("mkdir {}: {e}", bin_dir.display()))?;

    let _tmp_download;
    let bundle_path_opt: Option<PathBuf> = if let Some(b) = &opts.bundle {
        _tmp_download = None;
        Some(b.clone())
    } else if let Some(url) = &opts.url {
        if !url.starts_with("https://") {
            return Err(String::from(
                "SecurityRefused: --url must use https:// (TLS 1.2+) for toolchain downloads",
            ));
        }
        if opts.expected_sha256.as_deref().unwrap_or("").is_empty() {
            return Err(String::from(
                "SecurityRefused: --sha256 <hex> is mandatory when downloading from --url",
            ));
        }
        let tmp = tempfile::tempdir().map_err(|e| format!("tempdir: {e}"))?;
        let dl_path = tmp.path().join("toolchain-bundle.tar.gz");
        let dl_s = dl_path.to_string_lossy().into_owned();
        let out = runner.run(
            &CommandSpec::new(
                "curl",
                ["-fsSL", "--proto", "=https", "--tlsv1.2", "-o", &dl_s, url],
            ),
            &RunnerLimits {
                timeout_ms: 120_000,
                ..RunnerLimits::default()
            },
        );
        if out.status != RunStatus::Success {
            return Err(format!(
                "download failed ({:?}): {}",
                out.status,
                out.stderr.trim()
            ));
        }
        _tmp_download = Some(tmp);
        Some(dl_path)
    } else {
        _tmp_download = None;
        None
    };

    let mut actual_bundle_sha = None;
    let mut notes = Vec::new();

    if let Some(bundle_p) = bundle_path_opt {
        if bundle_p.is_dir() {
            let files = check_no_symlinks_recursive(&bundle_p)?;
            for f in files {
                let rel = f.strip_prefix(&bundle_p).unwrap_or(&f);
                let dest = if rel.starts_with("bin") {
                    install_root.join(rel)
                } else {
                    bin_dir.join(rel)
                };
                if let Some(p) = dest.parent() {
                    let _ = std::fs::create_dir_all(p);
                }
                std::fs::copy(&f, &dest)
                    .map_err(|e| format!("copy {} -> {}: {e}", f.display(), dest.display()))?;
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let _ = std::fs::set_permissions(&dest, std::fs::Permissions::from_mode(0o755));
                }
            }
            notes.push(format!(
                "Installed local toolchain directory {}",
                bundle_p.display()
            ));
        } else {
            let raw = std::fs::read(&bundle_p)
                .map_err(|e| format!("cannot read bundle {}: {e}", bundle_p.display()))?;
            let got_sha = sha256_hex(&raw);
            if let Some(expected) = &opts.expected_sha256 {
                let norm_exp = expected.trim().to_ascii_lowercase();
                if got_sha != norm_exp {
                    return Err(format!(
                        "BundleDigestMismatch: expected sha256 {norm_exp}, got {got_sha}"
                    ));
                }
            }
            actual_bundle_sha = Some(got_sha);

            let bundle_s = bundle_p.to_string_lossy().into_owned();
            // 1. Audit archive listing BEFORE extracting (Tar-Slip protection!)
            let list_out = runner.run(
                &CommandSpec::new("tar", ["-tzf", &bundle_s]),
                &RunnerLimits {
                    timeout_ms: 30_000,
                    ..RunnerLimits::default()
                },
            );
            if list_out.status != RunStatus::Success {
                return Err(format!(
                    "failed to list archive {}: {}",
                    bundle_p.display(),
                    list_out.stderr.trim()
                ));
            }
            let listed = audit_tar_listing(&list_out.stdout)?;
            let has_bin_prefix = listed.iter().any(|e| e == "bin" || e.starts_with("bin/"));
            let extract_target = if has_bin_prefix {
                install_root.clone()
            } else {
                bin_dir.clone()
            };
            let target_s = extract_target.to_string_lossy().into_owned();
            let ext_out = runner.run(
                &CommandSpec::new("tar", ["-xzf", &bundle_s, "-C", &target_s]),
                &RunnerLimits {
                    timeout_ms: 60_000,
                    ..RunnerLimits::default()
                },
            );
            if ext_out.status != RunStatus::Success {
                return Err(format!(
                    "tar extract failed ({:?}): {}",
                    ext_out.status,
                    ext_out.stderr.trim()
                ));
            }
            // 2. Post-extract symlink audit + executable permissions
            let extracted_files = check_no_symlinks_recursive(&extract_target)?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                for f in &extracted_files {
                    if f.starts_with(&bin_dir) {
                        let _ = std::fs::set_permissions(f, std::fs::Permissions::from_mode(0o755));
                    }
                }
            }
            notes.push(format!(
                "Verified SHA-256 and unpacked {} file(s) from {}",
                extracted_files.len(),
                bundle_p.display()
            ));
        }
    } else {
        notes.push(String::from(
            "Registered available host Zero-LLVM / verifier tools into portable toolchain manifest.",
        ));
    }

    let mut components = Vec::new();
    for (name, role, zero_llvm, builtin) in specs {
        if builtin {
            components.push(PackComponentSpec {
                name: String::from(name),
                role: String::from(role),
                zero_llvm,
                builtin: true,
                status: String::from("builtin-ready"),
                installed_path: Some(String::from("<built-in>")),
                sha256: None,
            });
            continue;
        }
        let local_bin = bin_dir.join(name);
        if local_bin.is_file() {
            let dig = std::fs::read(&local_bin).ok().map(|b| sha256_hex(&b));
            components.push(PackComponentSpec {
                name: String::from(name),
                role: String::from(role),
                zero_llvm,
                builtin: false,
                status: String::from("installed"),
                installed_path: Some(local_bin.to_string_lossy().replace('\\', "/")),
                sha256: dig,
            });
        } else if let Some(host_p) = find_in_host_path(name) {
            components.push(PackComponentSpec {
                name: String::from(name),
                role: String::from(role),
                zero_llvm,
                builtin: false,
                status: String::from("host-available"),
                installed_path: Some(host_p.to_string_lossy().replace('\\', "/")),
                sha256: None,
            });
        } else {
            components.push(PackComponentSpec {
                name: String::from(name),
                role: String::from(role),
                zero_llvm,
                builtin: false,
                status: String::from("missing"),
                installed_path: None,
                sha256: None,
            });
        }
    }

    let manifest = ToolchainPackManifest {
        schema_version: 1,
        profile: String::from(opts.profile.as_str()),
        host_target: String::from(host.canonical_slug()),
        install_root: install_root.to_string_lossy().replace('\\', "/"),
        bundle_sha256: actual_bundle_sha.clone(),
        tools: components.clone(),
    };
    let manifest_toml =
        toml::to_string_pretty(&manifest).map_err(|e| format!("serialize manifest: {e}"))?;
    std::fs::write(&manifest_path, manifest_toml)
        .map_err(|e| format!("write {}: {e}", manifest_path.display()))?;
    let (sh_p, ps1_p) = write_env_scripts(&install_root, &bin_dir)?;

    Ok(ToolchainInstallReport {
        ok: true,
        dry_run: false,
        profile: String::from(opts.profile.as_str()),
        host_target: String::from(host.canonical_slug()),
        install_root: install_root.to_string_lossy().replace('\\', "/"),
        bin_dir: bin_dir.to_string_lossy().replace('\\', "/"),
        manifest_path: manifest_path.to_string_lossy().replace('\\', "/"),
        env_sh_path: sh_p.to_string_lossy().replace('\\', "/"),
        env_ps1_path: ps1_p.to_string_lossy().replace('\\', "/"),
        bundle_sha256: actual_bundle_sha,
        components,
        notes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runner::local::LocalSandboxedRunner;

    #[test]
    fn audit_tar_listing_blocks_tar_slip_traversal_and_absolute_paths() {
        assert!(audit_tar_listing("./tcc\n./qbe\nbin/zig\n").is_ok());
        assert!(audit_tar_listing("../etc/passwd\n")
            .unwrap_err()
            .contains("RT03_PATH_TRAVERSAL"));
        assert!(audit_tar_listing("/usr/bin/evil\n")
            .unwrap_err()
            .contains("RT03_PATH_TRAVERSAL"));
        assert!(audit_tar_listing("bin\\evil.exe\n")
            .unwrap_err()
            .contains("RT03_PATH_TRAVERSAL"));
    }

    #[test]
    fn pack_and_install_zero_llvm_bundle_enforces_sha256_and_writes_manifest() {
        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("tar") {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src-pack");
        std::fs::create_dir_all(&src_dir).unwrap();
        std::fs::write(src_dir.join("tcc"), "#!/bin/sh\necho tcc 0.9.27\n").unwrap();
        std::fs::write(src_dir.join("qbe"), "#!/bin/sh\necho qbe 1.2\n").unwrap();

        let archive = tmp.path().join("zero-llvm-pack.tar.gz");
        let (sha, count) = pack_toolchain_bundle(&src_dir, &archive, &runner).unwrap();
        assert_eq!(count, 2);
        assert_eq!(sha.len(), 64);

        let install_dir = tmp.path().join("installed-tc");
        // Wrong SHA-256 MUST fail closed with BundleDigestMismatch!
        let bad = install_toolchain_pack(
            &ToolchainInstallOpts {
                profile: ToolchainProfile::ZeroLlvm,
                explicit_dir: Some(install_dir.clone()),
                cellos_system: false,
                bundle: Some(archive.clone()),
                url: None,
                expected_sha256: Some("0".repeat(64)),
                dry_run: false,
            },
            &runner,
        )
        .unwrap_err();
        assert!(bad.contains("BundleDigestMismatch"), "got: {bad}");

        // Valid SHA-256 installs cleanly and writes toolchain-pack.toml + env.sh + env.ps1
        let rep = install_toolchain_pack(
            &ToolchainInstallOpts {
                profile: ToolchainProfile::ZeroLlvm,
                explicit_dir: Some(install_dir.clone()),
                cellos_system: false,
                bundle: Some(archive),
                url: None,
                expected_sha256: Some(sha.clone()),
                dry_run: false,
            },
            &runner,
        )
        .unwrap();
        assert!(rep.ok);
        assert_eq!(rep.bundle_sha256.as_deref(), Some(sha.as_str()));
        assert!(install_dir.join("bin/tcc").is_file());
        assert!(install_dir.join("bin/qbe").is_file());
        assert!(install_dir.join("toolchain-pack.toml").is_file());
        assert!(install_dir.join("env.sh").is_file());
        assert!(install_dir.join("env.ps1").is_file());
        assert!(rep
            .components
            .iter()
            .any(|c| c.name == "tcc" && c.status == "installed"));
        assert!(rep
            .components
            .iter()
            .any(|c| c.name == "cellproof-qfbv-cdcl" && c.status == "builtin-ready"));
    }
}
