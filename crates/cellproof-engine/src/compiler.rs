// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Dual-Mode Cross-Platform Compiler & Binary Attestation Engine for Rust, Zig, C, and C++.
//!
//! Supports two complementary build profiles verified by CellProof's `B1 + B2` translation
//! validation:
//! - **`FastNative` (Zero-LLVM, CellOS Tier-2 Native Ready):** Prioritizes LLVM-free backends
//!   (`zig -fno-llvm` + self-hosted linkers, `rustc-clif`/`cargo-clif` Cranelift + `wild`/`zig-ld`,
//!   `tcc`, and `cproc`+`qbe`) for sub-second native compilation without a 250 MB LLVM/C++ VM.
//! - **`MaxOpt` (Max-Optimization Release, Local LLVM or Tier-3 `CPW1` Offload):** Uses
//!   full optimizing pipelines (`-OReleaseSafe`, `-O2`/`-O3`, full C++17) locally or offloaded
//!   over `CPW1` to a `cellproof daemon`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use cellproof_core::binary::{
    embed_binary_proof_note, inspect_binary, is_compiled_binary_language, BinaryArch, BinaryFormat,
    TargetAbiEnv, TargetOs, TargetTriple,
};
use cellproof_core::receipt::{sha256_hex, ObligationRecord, ProofReceipt};
use cellproof_core::vacuity_ast::ContractSpec;
use serde::{Deserialize, Serialize};

use crate::adapters::{
    AdapterRegistry, AdapterStatus, CalleeContractSummary, VerifyRequestContext,
};
use crate::binary_verify::{
    inspection_to_dto, verify_binary_b1, verify_binary_b2_smt_with_callees, BinaryCheckOptions,
    BinaryInspectDto,
};
use crate::freshness::{compute_closure_digest, sha256_file};
use crate::runner::{CommandRunner, CommandSpec, RunStatus, RunnerLimits};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ArtifactKind {
    Auto,
    Executable,
    SharedLib,
}

impl ArtifactKind {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "bin" | "exe" | "executable" => Ok(Self::Executable),
            "lib" | "cdylib" | "shared" | "sharedlib" => Ok(Self::SharedLib),
            other => Err(format!(
                "unknown artifact kind '{other}' (expected auto|bin|lib)"
            )),
        }
    }
}

/// Dual-mode compilation strategy:
/// - `FastNative`: Zero-LLVM Tier-2 native profile (`zig -fno-llvm`, `cranelift`, `tcc`, `qbe`).
/// - `MaxOpt`: Full optimizing LLVM/GCC release profile (local or `CPW1` Tier-3 daemon).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum BuildMode {
    #[default]
    Auto,
    FastNative,
    MaxOpt,
}

impl BuildMode {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "fast-native" | "fast" | "native" | "zero-llvm" | "tier2" => Ok(Self::FastNative),
            "max-opt" | "max" | "opt" | "llvm" | "tier3" => Ok(Self::MaxOpt),
            other => Err(format!(
                "unknown build mode '{other}' (expected auto|fast-native|max-opt)"
            )),
        }
    }

    pub const fn resolve(self, release_flag: bool) -> Self {
        match self {
            Self::Auto => {
                if release_flag {
                    Self::MaxOpt
                } else {
                    Self::FastNative
                }
            }
            explicit => explicit,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::FastNative => "fast-native",
            Self::MaxOpt => "max-opt",
        }
    }
}

/// Concrete compiler backend override (`--backend`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum CompilerBackend {
    #[default]
    Auto,
    ZigNative,
    Cranelift,
    Tcc,
    Qbe,
    ZigLlvm,
    Llvm,
}

impl CompilerBackend {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "zig-native" | "zig-no-llvm" => Ok(Self::ZigNative),
            "cranelift" | "clif" => Ok(Self::Cranelift),
            "tcc" | "tinycc" => Ok(Self::Tcc),
            "qbe" | "cproc" => Ok(Self::Qbe),
            "zig-llvm" => Ok(Self::ZigLlvm),
            "llvm" | "clang" => Ok(Self::Llvm),
            other => Err(format!(
                "unknown compiler backend '{other}' (expected auto|zig-native|cranelift|tcc|qbe|zig-llvm|llvm)"
            )),
        }
    }

    pub const fn is_zero_llvm(self) -> bool {
        matches!(
            self,
            Self::ZigNative | Self::Cranelift | Self::Tcc | Self::Qbe
        )
    }
}

#[derive(Clone, Debug)]
pub struct BuildRequest {
    pub language: String,
    pub entry_path: PathBuf,
    pub targets: Vec<TargetTriple>,
    pub kind: ArtifactKind,
    pub mode: BuildMode,
    pub backend: CompilerBackend,
    pub strict_zero_llvm: bool,
    pub release: bool,
    pub out_dir: PathBuf,
    pub limits: RunnerLimits,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CompiledTargetArtifact {
    pub target_slug: String,
    pub target_rust_triple: String,
    pub target_zig_triple: String,
    pub artifact_path: String,
    pub artifact_sha256: String,
    pub compiler_used: String,
    pub build_mode: String,
    pub zero_llvm_active: bool,
    pub elapsed_ms: u64,
    pub inspection: BinaryInspectDto,
    pub binary_assurance: String,
    pub cprf_embedded: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BuildAndVerifyReport {
    pub ok: bool,
    pub language: String,
    pub build_mode: String,
    pub source_status: String,
    pub artifacts: Vec<CompiledTargetArtifact>,
    pub obligations: Vec<ObligationRecord>,
    pub errors: Vec<String>,
}

pub fn detect_is_shared_lib(entry_path: &Path, language: &str, kind: ArtifactKind) -> bool {
    match kind {
        ArtifactKind::Executable => false,
        ArtifactKind::SharedLib => true,
        ArtifactKind::Auto => {
            if entry_path.is_dir() || entry_path.file_name().is_some_and(|n| n == "Cargo.toml") {
                let dir = if entry_path.is_dir() {
                    entry_path
                } else {
                    entry_path.parent().unwrap_or(Path::new("."))
                };
                return !dir.join("src/main.rs").is_file();
            }
            let Ok(text) = std::fs::read_to_string(entry_path) else {
                return false;
            };
            match language.to_ascii_lowercase().as_str() {
                "rust" | "rs" => !text.contains("fn main(") && !text.contains("fn main ("),
                "zig" => !text.contains("pub fn main(") && !text.contains("fn main("),
                "c" | "cpp" | "c++" => {
                    !text.contains("int main(")
                        && !text.contains("int main (")
                        && !text.contains("void main(")
                }
                _ => false,
            }
        }
    }
}

/// Pure Safe-Rust linker argument filter for `cellproof zig-ld` (modeled on `cargo-zigbuild`).
///
/// Translates or strips incompatible Apple `ld64` / ELF linker flags when `rustc` cross-links
/// via `zig cc`, and enables Zig's self-hosted linker (`-fno-llvm -fno-lld`) in Zero-LLVM mode.
pub fn filter_zig_linker_args(
    zig_triple: &str,
    zero_llvm: bool,
    raw_args: &[String],
) -> Vec<String> {
    let is_macos = zig_triple.contains("macos");
    let is_windows = zig_triple.contains("windows");
    let has_sdkroot = std::env::var_os("SDKROOT").is_some();

    let mut out = vec![
        String::from("cc"),
        String::from("-target"),
        String::from(zig_triple),
    ];
    if zero_llvm {
        out.push(String::from("-fno-llvm"));
        if !is_windows {
            out.push(String::from("-fno-lld"));
        }
    }

    let mut i = 0usize;
    while i < raw_args.len() {
        let arg = &raw_args[i];
        if is_macos && arg == "-arch" {
            // `-target` already encodes architecture; skip `-arch <arch>` pair
            i += 2;
            continue;
        }
        if is_macos && arg == "-liconv" && !has_sdkroot {
            i += 1;
            continue;
        }
        if is_macos {
            if let Some(wl_rest) = arg.strip_prefix("-Wl,") {
                let kept: Vec<&str> = wl_rest
                    .split(',')
                    .filter(|tok| !matches!(*tok, "--as-needed" | "--no-as-needed"))
                    .collect();
                if !kept.is_empty() {
                    out.push(format!("-Wl,{}", kept.join(",")));
                }
                i += 1;
                continue;
            }
        }
        out.push(arg.clone());
        i += 1;
    }
    out
}

fn resolve_cellproof_self_exe() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("CELLPROOF_BIN") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        let stem = exe
            .file_stem()
            .and_then(|s| s.to_str())
            .map(str::to_ascii_lowercase);
        if stem.as_deref() == Some("cellproof") {
            return Some(exe);
        }
    }
    None
}

fn create_zig_linker_wrapper(
    dir: &Path,
    zig_triple: &str,
    zero_llvm: bool,
) -> Result<PathBuf, String> {
    let no_llvm_flag = if zero_llvm { " --no-llvm" } else { "" };
    let self_bin = resolve_cellproof_self_exe();

    #[cfg(windows)]
    {
        let script = dir.join("cellproof-zig-ld.cmd");
        let body = if let Some(bin) = self_bin {
            format!(
                "@\"{}\" zig-ld --target {zig_triple}{no_llvm_flag} -- %*\r\n",
                bin.display()
            )
        } else if zero_llvm && !zig_triple.contains("windows") {
            format!("@zig cc -target {zig_triple} -fno-llvm -fno-lld %*\r\n")
        } else {
            format!("@zig cc -target {zig_triple} %*\r\n")
        };
        std::fs::write(&script, body).map_err(|e| format!("write zig linker script: {e}"))?;
        Ok(script)
    }
    #[cfg(not(windows))]
    {
        use std::os::unix::fs::PermissionsExt;
        let script = dir.join("cellproof-zig-ld.sh");
        let body = if let Some(bin) = self_bin {
            format!(
                "#!/bin/sh\nexec \"{}\" zig-ld --target {zig_triple}{no_llvm_flag} -- \"$@\"\n",
                bin.display()
            )
        } else if zero_llvm && !zig_triple.contains("windows") {
            format!("#!/bin/sh\nexec zig cc -target {zig_triple} -fno-llvm -fno-lld \"$@\"\n")
        } else if zero_llvm {
            format!("#!/bin/sh\nexec zig cc -target {zig_triple} -fno-llvm \"$@\"\n")
        } else {
            format!("#!/bin/sh\nexec zig cc -target {zig_triple} \"$@\"\n")
        };
        std::fs::write(&script, body).map_err(|e| format!("write zig linker script: {e}"))?;
        let mut perms = std::fs::metadata(&script)
            .map_err(|e| format!("stat linker script: {e}"))?
            .permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&script, perms)
            .map_err(|e| format!("chmod linker script: {e}"))?;
        Ok(script)
    }
}

fn parse_cargo_package_name(manifest_path: &Path) -> Option<String> {
    let text = std::fs::read_to_string(manifest_path).ok()?;
    let val: toml::Value = toml::from_str(&text).ok()?;
    val.get("package")
        .and_then(|p| p.get("name"))
        .and_then(|n| n.as_str())
        .map(String::from)
}

fn collect_c_cpp_sources(dir: &Path, is_cpp: bool) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let Ok(entries) = std::fs::read_dir(dir) else {
        return files;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if !p.is_file() {
            continue;
        }
        let Some(ext) = p
            .extension()
            .and_then(|e| e.to_str())
            .map(str::to_ascii_lowercase)
        else {
            continue;
        };
        let keep = if is_cpp {
            matches!(ext.as_str(), "cpp" | "cc" | "cxx" | "c")
        } else {
            ext == "c"
        };
        if keep {
            files.push(p);
        }
    }
    files.sort();
    files
}

fn find_first_compiled_binary(dir: &Path) -> Option<PathBuf> {
    let entries = std::fs::read_dir(dir).ok()?;
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for p in paths {
        if p.is_file() {
            if let Ok(bytes) = std::fs::read(&p) {
                if cellproof_core::binary::looks_like_binary(&bytes) {
                    return Some(p);
                }
            }
        }
    }
    None
}

fn cargo_linker_env_var(rust_triple: &str) -> String {
    let upper: String = rust_triple
        .chars()
        .map(|c| {
            if c == '-' || c == '.' {
                '_'
            } else {
                c.to_ascii_uppercase()
            }
        })
        .collect();
    format!("CARGO_TARGET_{upper}_LINKER")
}

fn resolve_tcc_for_target(
    runner: &dyn CommandRunner,
    target: TargetTriple,
    is_host: bool,
) -> Option<&'static str> {
    if is_host && target.os != TargetOs::MacOs && runner.tool_available("tcc") {
        return Some("tcc");
    }
    match (target.os, target.arch) {
        (TargetOs::Windows, BinaryArch::X86_64) if runner.tool_available("x86_64-win32-tcc") => {
            Some("x86_64-win32-tcc")
        }
        (TargetOs::Linux | TargetOs::CellOs, BinaryArch::X86_64)
            if runner.tool_available("x86_64-tcc") =>
        {
            Some("x86_64-tcc")
        }
        (TargetOs::Linux | TargetOs::CellOs, BinaryArch::Aarch64)
            if runner.tool_available("aarch64-tcc") =>
        {
            Some("aarch64-tcc")
        }
        (_, BinaryArch::Riscv64) if runner.tool_available("riscv64-tcc") => Some("riscv64-tcc"),
        _ => None,
    }
}

fn resolve_qbe_cproc_target(target: TargetTriple) -> Option<&'static str> {
    match (target.arch, target.os) {
        (BinaryArch::X86_64, TargetOs::Linux | TargetOs::CellOs) => Some("x86_64-linux-musl"),
        (BinaryArch::Aarch64, TargetOs::Linux | TargetOs::CellOs) => Some("aarch64-linux-musl"),
        (BinaryArch::X86_64, TargetOs::MacOs) => Some("x86_64-macos"),
        (BinaryArch::Aarch64, TargetOs::MacOs) => Some("aarch64-macos"),
        (BinaryArch::Riscv64, TargetOs::Linux | TargetOs::CellOs) => Some("riscv64-linux-musl"),
        _ => None,
    }
}

/// Build the compiler `CommandSpec` for a single target under the requested `BuildMode` &
/// `CompilerBackend`. Returns `(CommandSpec, compiler_label, zero_llvm_active)`.
#[allow(clippy::too_many_arguments)]
pub fn plan_compile_command(
    runner: &dyn CommandRunner,
    language: &str,
    entry_path: &Path,
    target: TargetTriple,
    is_shared_lib: bool,
    mode: BuildMode,
    backend: CompilerBackend,
    strict_zero_llvm: bool,
    release: bool,
    out_file: &Path,
    scratch_dir: &Path,
) -> Result<(CommandSpec, String, bool), String> {
    let lang = language.trim().to_ascii_lowercase();
    if !is_compiled_binary_language(&lang) {
        return Err(format!(
            "SourceOnlyLanguage: '{language}' is not a compiled native binary language (supported: rust, zig, c, cpp)"
        ));
    }
    let host = TargetTriple::host_default();
    let is_host = target.os == host.os && target.arch == host.arch;
    let effective_mode = mode.resolve(release);
    let want_zero_llvm = strict_zero_llvm
        || backend.is_zero_llvm()
        || (effective_mode == BuildMode::FastNative
            && !matches!(backend, CompilerBackend::ZigLlvm | CompilerBackend::Llvm));

    // Guard proprietary Windows MSVC ABI when cross-compiling via Zig/Cranelift/TCC/QBE
    if target.env == TargetAbiEnv::Msvc && !(is_host && host.os == TargetOs::Windows) {
        return Err(String::from(
            "MsvcSdkUnavailable: target uses proprietary MSVC ABI; use 'windows-x64' (x86_64-pc-windows-gnu) or 'windows-arm64' for cross-compilation",
        ));
    }

    if strict_zero_llvm && matches!(backend, CompilerBackend::ZigLlvm | CompilerBackend::Llvm) {
        return Err(String::from(
            "ZeroLlvmConflict: --strict-zero-llvm cannot be combined with --backend llvm/zig-llvm",
        ));
    }

    let entry_s = entry_path.to_string_lossy().into_owned();
    let out_s = out_file.to_string_lossy().into_owned();
    let cache_s = scratch_dir.to_string_lossy().into_owned();

    match lang.as_str() {
        "zig" => {
            if !runner.tool_available("zig") {
                return Err(format!(
                    "ToolchainUnavailable: 'zig' is required to compile Zig for {}",
                    target.canonical_slug()
                ));
            }
            let use_no_llvm = want_zero_llvm;
            let build_zig_dir = if entry_path.is_dir() && entry_path.join("build.zig").is_file() {
                Some(entry_path.to_path_buf())
            } else if entry_path.file_name().is_some_and(|n| n == "build.zig") {
                Some(entry_path.parent().unwrap_or(Path::new(".")).to_path_buf())
            } else {
                None
            };
            if let Some(proj_dir) = build_zig_dir {
                let opt = if use_no_llvm || !release {
                    "Debug"
                } else {
                    "ReleaseSafe"
                };
                let prefix = scratch_dir.join("zig-out");
                let mut args = vec![
                    String::from("build"),
                    format!("-Dtarget={}", target.to_zig_triple()),
                    format!("-Doptimize={opt}"),
                    String::from("--prefix"),
                    prefix.to_string_lossy().into_owned(),
                    String::from("--cache-dir"),
                    cache_s.clone(),
                    String::from("--global-cache-dir"),
                    cache_s,
                ];
                if use_no_llvm {
                    args.push(String::from("-fno-llvm"));
                    if target.os != TargetOs::Windows {
                        args.push(String::from("-fno-lld"));
                    }
                }
                return Ok((
                    CommandSpec::new("zig", args).with_cwd(proj_dir),
                    String::from(if use_no_llvm {
                        "zig-build(no-llvm)"
                    } else {
                        "zig build"
                    }),
                    use_no_llvm,
                ));
            }
            let subcmd = if is_shared_lib {
                "build-lib"
            } else {
                "build-exe"
            };
            let opt = if use_no_llvm {
                "-ODebug"
            } else if release || effective_mode == BuildMode::MaxOpt {
                "-OReleaseSafe"
            } else {
                "-ODebug"
            };
            let mut args = vec![
                String::from(subcmd),
                entry_s,
                String::from("-target"),
                String::from(target.to_zig_triple()),
                String::from(opt),
                String::from("-fno-strip"),
                format!("-femit-bin={out_s}"),
                String::from("--cache-dir"),
                cache_s.clone(),
                String::from("--global-cache-dir"),
                cache_s,
            ];
            if use_no_llvm {
                args.push(String::from("-fno-llvm"));
                if target.os != TargetOs::Windows {
                    args.push(String::from("-fno-lld"));
                }
            }
            if is_shared_lib {
                args.push(String::from("-dynamic"));
            }
            Ok((
                CommandSpec::new("zig", args),
                String::from(if use_no_llvm {
                    "zig-native(no-llvm)"
                } else {
                    "zig-llvm"
                }),
                use_no_llvm,
            ))
        }
        "c" => {
            let sources: Vec<String> = if entry_path.is_dir() {
                let found = collect_c_cpp_sources(entry_path, false);
                if found.is_empty() {
                    return Err(format!(
                        "no C source files found in directory {}",
                        entry_path.display()
                    ));
                }
                found
                    .into_iter()
                    .map(|p| p.to_string_lossy().into_owned())
                    .collect()
            } else {
                vec![entry_s]
            };

            // FastNative / Zero-LLVM C priority ladder: TCC -> cproc+QBE -> Zig Aro (-fno-llvm) -> gcc (non-LLVM)
            if want_zero_llvm {
                if matches!(backend, CompilerBackend::Auto | CompilerBackend::Tcc) {
                    if let Some(tcc_bin) = resolve_tcc_for_target(runner, target, is_host) {
                        let mut args = Vec::new();
                        if is_shared_lib {
                            args.push(String::from("-shared"));
                        }
                        args.extend(sources.clone());
                        args.push(String::from("-o"));
                        args.push(out_s.clone());
                        return Ok((
                            CommandSpec::new(tcc_bin, args),
                            format!("{tcc_bin}(zero-llvm)"),
                            true,
                        ));
                    }
                }
                if matches!(backend, CompilerBackend::Auto | CompilerBackend::Qbe)
                    && runner.tool_available("cproc")
                    && runner.tool_available("qbe")
                {
                    if let Some(cproc_t) = resolve_qbe_cproc_target(target) {
                        let mut args = vec![String::from("-t"), String::from(cproc_t)];
                        if is_shared_lib {
                            args.push(String::from("-shared"));
                        }
                        args.extend(sources.clone());
                        args.push(String::from("-o"));
                        args.push(out_s.clone());
                        return Ok((
                            CommandSpec::new("cproc", args),
                            String::from("cproc+qbe(zero-llvm)"),
                            true,
                        ));
                    }
                }
                if is_host && backend == CompilerBackend::Auto && runner.tool_available("gcc") {
                    let mut args = vec![String::from("-std=c11"), String::from("-O1")];
                    if is_shared_lib {
                        args.push(String::from("-shared"));
                        if target.expected_format() == BinaryFormat::Elf64 {
                            args.push(String::from("-fPIC"));
                        }
                        if target.os == TargetOs::Windows {
                            args.push(String::from("-Wl,--export-all-symbols"));
                        }
                    }
                    args.extend(sources.clone());
                    args.push(String::from("-o"));
                    args.push(out_s.clone());
                    return Ok((
                        CommandSpec::new("gcc", args),
                        String::from("gcc(non-llvm)"),
                        true,
                    ));
                }
                if matches!(backend, CompilerBackend::Auto | CompilerBackend::ZigNative)
                    && runner.tool_available("zig")
                {
                    let mut args = vec![
                        String::from("cc"),
                        String::from("-fno-llvm"),
                        String::from("-target"),
                        String::from(target.to_zig_triple()),
                        String::from("-std=c11"),
                        String::from("-O0"),
                    ];
                    if target.os != TargetOs::Windows {
                        args.push(String::from("-fno-lld"));
                    }
                    if is_shared_lib {
                        args.push(String::from("-shared"));
                        if target.expected_format() == BinaryFormat::Elf64 {
                            args.push(String::from("-fPIC"));
                        }
                        if target.os == TargetOs::Windows {
                            args.push(String::from("-Wl,--export-all-symbols"));
                        }
                    }
                    args.extend(sources.clone());
                    args.push(String::from("-o"));
                    args.push(out_s.clone());
                    let spec = CommandSpec::new("zig", args)
                        .with_env("ZIG_LOCAL_CACHE_DIR", cache_s.clone())
                        .with_env("ZIG_GLOBAL_CACHE_DIR", cache_s);
                    return Ok((spec, String::from("zig-aro(no-llvm)"), true));
                }
                if strict_zero_llvm || backend.is_zero_llvm() {
                    return Err(format!(
                        "ZeroLlvmUnavailable: install tcc, cproc+qbe, or zig (-Denable-llvm=false) for zero-LLVM C build targeting {}",
                        target.canonical_slug()
                    ));
                }
            }

            // MaxOpt (or ergonomic fallback when no zero-LLVM C compiler is installed on host)
            let opt_flag = if release || effective_mode == BuildMode::MaxOpt {
                "-O2"
            } else {
                "-O1"
            };
            if runner.tool_available("zig") && backend != CompilerBackend::Llvm {
                let mut args = vec![
                    String::from("cc"),
                    String::from("-target"),
                    String::from(target.to_zig_triple()),
                    String::from("-std=c11"),
                    String::from(opt_flag),
                ];
                if is_shared_lib {
                    args.push(String::from("-shared"));
                    if target.expected_format() == BinaryFormat::Elf64 {
                        args.push(String::from("-fPIC"));
                    }
                    if target.os == TargetOs::Windows {
                        args.push(String::from("-Wl,--export-all-symbols"));
                    }
                }
                args.extend(sources);
                args.push(String::from("-o"));
                args.push(out_s);
                let spec = CommandSpec::new("zig", args)
                    .with_env("ZIG_LOCAL_CACHE_DIR", cache_s.clone())
                    .with_env("ZIG_GLOBAL_CACHE_DIR", cache_s);
                return Ok((spec, String::from("zig cc"), false));
            }
            if is_host {
                let (cc, is_zero_llvm) = if runner.tool_available("clang") {
                    ("clang", false)
                } else if runner.tool_available("gcc") {
                    ("gcc", true)
                } else {
                    ("", false)
                };
                if !cc.is_empty() {
                    let mut args = vec![String::from("-std=c11"), String::from(opt_flag)];
                    if is_shared_lib {
                        args.push(String::from("-shared"));
                        if target.expected_format() == BinaryFormat::Elf64 {
                            args.push(String::from("-fPIC"));
                        }
                    }
                    args.extend(sources);
                    args.push(String::from("-o"));
                    args.push(out_s);
                    return Ok((CommandSpec::new(cc, args), String::from(cc), is_zero_llvm));
                }
            }
            Err(format!(
                "ToolchainUnavailable: install 'zig' (>=0.13) or use '--runner docker' / '--runner daemon' to cross-compile c for {}",
                target.canonical_slug()
            ))
        }
        "cpp" | "c++" => {
            let sources: Vec<String> = if entry_path.is_dir() {
                let found = collect_c_cpp_sources(entry_path, true);
                if found.is_empty() {
                    return Err(format!(
                        "no C++ source files found in directory {}",
                        entry_path.display()
                    ));
                }
                found
                    .into_iter()
                    .map(|p| p.to_string_lossy().into_owned())
                    .collect()
            } else {
                vec![entry_s]
            };

            if strict_zero_llvm {
                if is_host && runner.tool_available("g++") {
                    let mut args = vec![String::from("-std=c++17"), String::from("-O0")];
                    if is_shared_lib {
                        args.push(String::from("-shared"));
                        if target.expected_format() == BinaryFormat::Elf64 {
                            args.push(String::from("-fPIC"));
                        }
                        if target.os == TargetOs::Windows {
                            args.push(String::from("-Wl,--export-all-symbols"));
                        }
                    }
                    args.extend(sources);
                    args.push(String::from("-o"));
                    args.push(out_s);
                    return Ok((
                        CommandSpec::new("g++", args),
                        String::from("g++(non-llvm)"),
                        true,
                    ));
                }
                return Err(format!(
                    "ZeroLlvmUnavailable: full C++17 has no lightweight zero-LLVM cross-frontend for {}; offload via '--mode max-opt --runner daemon' (CPW1 Tier-3) or expose a C/Zig/Rust FFI boundary",
                    target.canonical_slug()
                ));
            }

            let opt_flag = if release || effective_mode == BuildMode::MaxOpt {
                "-O2"
            } else {
                "-O0"
            };
            if runner.tool_available("zig") && backend != CompilerBackend::Llvm {
                let mut args = vec![
                    String::from("c++"),
                    String::from("-target"),
                    String::from(target.to_zig_triple()),
                    String::from("-std=c++17"),
                    String::from(opt_flag),
                ];
                if is_shared_lib {
                    args.push(String::from("-shared"));
                    if target.expected_format() == BinaryFormat::Elf64 {
                        args.push(String::from("-fPIC"));
                    }
                    if target.os == TargetOs::Windows {
                        args.push(String::from("-Wl,--export-all-symbols"));
                    }
                }
                args.extend(sources);
                args.push(String::from("-o"));
                args.push(out_s);
                let spec = CommandSpec::new("zig", args)
                    .with_env("ZIG_LOCAL_CACHE_DIR", cache_s.clone())
                    .with_env("ZIG_GLOBAL_CACHE_DIR", cache_s);
                return Ok((spec, String::from("zig c++"), false));
            }
            if is_host {
                let (cc, is_zero_llvm) = if want_zero_llvm && runner.tool_available("g++") {
                    ("g++", true)
                } else if runner.tool_available("clang++") {
                    ("clang++", false)
                } else if runner.tool_available("g++") {
                    ("g++", true)
                } else {
                    ("", false)
                };
                if !cc.is_empty() {
                    let mut args = vec![String::from("-std=c++17"), String::from(opt_flag)];
                    if is_shared_lib {
                        args.push(String::from("-shared"));
                        if target.expected_format() == BinaryFormat::Elf64 {
                            args.push(String::from("-fPIC"));
                        }
                    }
                    args.extend(sources);
                    args.push(String::from("-o"));
                    args.push(out_s);
                    return Ok((CommandSpec::new(cc, args), String::from(cc), is_zero_llvm));
                }
            }
            Err(format!(
                "ToolchainUnavailable: install 'zig' (>=0.13) or use '--runner docker' / '--runner daemon' to cross-compile cpp for {}",
                target.canonical_slug()
            ))
        }
        "rust" | "rs" => {
            let manifest_opt = if entry_path.is_dir() && entry_path.join("Cargo.toml").is_file() {
                Some(entry_path.join("Cargo.toml"))
            } else if entry_path.file_name().is_some_and(|n| n == "Cargo.toml") {
                Some(entry_path.to_path_buf())
            } else {
                None
            };

            // Determine whether Cranelift (Zero-LLVM) Rust backend is available/requested
            let has_cargo_clif = runner.tool_available("cargo-clif");
            let has_rustc_clif = runner.tool_available("rustc-clif");
            let use_clif_wrapper = want_zero_llvm
                && matches!(backend, CompilerBackend::Auto | CompilerBackend::Cranelift)
                && ((manifest_opt.is_some() && has_cargo_clif)
                    || (manifest_opt.is_none() && has_rustc_clif));
            let use_nightly_clif = backend == CompilerBackend::Cranelift && !use_clif_wrapper;

            if strict_zero_llvm && !use_clif_wrapper && !use_nightly_clif {
                return Err(format!(
                    "ZeroLlvmUnavailable: install rustc-clif / cargo-clif (rustc_codegen_cranelift) or pass '--backend cranelift' for zero-LLVM Rust build targeting {}",
                    target.canonical_slug()
                ));
            }

            let zero_llvm_rust = use_clif_wrapper || use_nightly_clif;
            let use_wild = zero_llvm_rust
                && is_host
                && target.expected_format() == BinaryFormat::Elf64
                && runner.tool_available("wild");

            if let Some(manifest) = manifest_opt {
                let cargo_prog = if use_clif_wrapper {
                    "cargo-clif"
                } else {
                    if !runner.tool_available("cargo") {
                        return Err(format!(
                            "ToolchainUnavailable: 'cargo' not found to build {}",
                            manifest.display()
                        ));
                    }
                    "cargo"
                };
                let target_dir = scratch_dir.join("cargo-target");
                let mut args = vec![
                    String::from("build"),
                    String::from("--manifest-path"),
                    manifest.to_string_lossy().into_owned(),
                    String::from("--target-dir"),
                    target_dir.to_string_lossy().into_owned(),
                ];
                if use_nightly_clif {
                    args.push(String::from("-Zcodegen-backend"));
                }
                if release || effective_mode == BuildMode::MaxOpt {
                    args.push(String::from("--release"));
                }
                if is_shared_lib {
                    args.push(String::from("--lib"));
                }
                let mut rustflags = String::from("-C strip=none");
                if use_wild {
                    rustflags.push_str(" -C link-arg=--ld-path=wild");
                }
                let mut spec = CommandSpec::new(cargo_prog, args)
                    .with_env("RUSTFLAGS", rustflags)
                    .with_env("ZIG_LOCAL_CACHE_DIR", cache_s.clone())
                    .with_env("ZIG_GLOBAL_CACHE_DIR", cache_s);
                if use_nightly_clif {
                    spec = spec.with_env("CARGO_PROFILE_DEV_CODEGEN_BACKEND", "cranelift");
                }
                let label = if !is_host {
                    if !runner.tool_available("zig") {
                        return Err(format!(
                            "ToolchainUnavailable: cross-compiling Cargo project to {} requires 'zig' as cross-linker (or '--runner docker'/'daemon')",
                            target.canonical_slug()
                        ));
                    }
                    let linker = create_zig_linker_wrapper(
                        scratch_dir,
                        target.to_zig_triple(),
                        zero_llvm_rust,
                    )?;
                    let rt = target.to_rust_triple();
                    spec.args.push(String::from("--target"));
                    spec.args.push(String::from(rt));
                    spec = spec.with_env(
                        cargo_linker_env_var(rt),
                        linker.to_string_lossy().into_owned(),
                    );
                    if zero_llvm_rust {
                        String::from("cargo-clif+zig-ld(no-llvm)")
                    } else {
                        String::from("cargo+zig-linker")
                    }
                } else if use_clif_wrapper {
                    if use_wild {
                        String::from("cargo-clif+wild(zero-llvm)")
                    } else {
                        String::from("cargo-clif(cranelift)")
                    }
                } else if use_nightly_clif {
                    String::from("cargo+cranelift")
                } else {
                    String::from("cargo")
                };
                return Ok((spec, label, zero_llvm_rust));
            }

            let rustc_prog = if use_clif_wrapper {
                "rustc-clif"
            } else {
                if !runner.tool_available("rustc") {
                    return Err(format!(
                        "ToolchainUnavailable: 'rustc' not found to compile Rust for {}",
                        target.canonical_slug()
                    ));
                }
                "rustc"
            };
            let crate_type = if is_shared_lib { "cdylib" } else { "bin" };
            let mut args = vec![
                String::from("--edition=2021"),
                format!("--crate-type={crate_type}"),
                String::from("-C"),
                String::from("strip=none"),
            ];
            if use_nightly_clif {
                args.push(String::from("-Zcodegen-backend=cranelift"));
            }
            if effective_mode == BuildMode::MaxOpt || release {
                args.push(String::from("-C"));
                args.push(String::from(if release {
                    "opt-level=3"
                } else {
                    "opt-level=2"
                }));
            } else {
                args.push(String::from("-C"));
                args.push(String::from("opt-level=1"));
            }
            if use_wild {
                args.push(String::from("-C"));
                args.push(String::from("link-arg=--ld-path=wild"));
            }
            let compiler_label;
            if !is_host {
                args.push(String::from("--target"));
                args.push(String::from(target.to_rust_triple()));
                if runner.tool_available("zig") {
                    let linker = create_zig_linker_wrapper(
                        scratch_dir,
                        target.to_zig_triple(),
                        zero_llvm_rust,
                    )?;
                    args.push(String::from("-C"));
                    args.push(format!("linker={}", linker.display()));
                    compiler_label = if zero_llvm_rust {
                        String::from("rustc-clif+zig-ld(no-llvm)")
                    } else {
                        String::from("rustc+zig-linker")
                    };
                } else {
                    return Err(format!(
                        "ToolchainUnavailable: cross-compiling Rust to {} requires 'zig' as cross-linker (or use '--runner docker' / '--runner daemon')",
                        target.canonical_slug()
                    ));
                }
            } else if use_clif_wrapper {
                compiler_label = if use_wild {
                    String::from("rustc-clif+wild(zero-llvm)")
                } else {
                    String::from("rustc-clif(cranelift)")
                };
            } else if use_nightly_clif {
                compiler_label = String::from("rustc+cranelift");
            } else {
                compiler_label = String::from("rustc");
            }
            args.push(entry_s);
            args.push(String::from("-o"));
            args.push(out_s);
            let spec = CommandSpec::new(rustc_prog, args)
                .with_env("ZIG_LOCAL_CACHE_DIR", cache_s.clone())
                .with_env("ZIG_GLOBAL_CACHE_DIR", cache_s);
            Ok((spec, compiler_label, zero_llvm_rust))
        }
        _ => Err(format!("unsupported language: {language}")),
    }
}

/// Compile a single target and run B1 binary inspection on the emitted artifact.
#[allow(clippy::too_many_arguments)]
pub fn compile_single_target(
    runner: &dyn CommandRunner,
    language: &str,
    entry_path: &Path,
    target: TargetTriple,
    kind: ArtifactKind,
    mode: BuildMode,
    backend: CompilerBackend,
    strict_zero_llvm: bool,
    release: bool,
    out_dir: &Path,
    limits: &RunnerLimits,
) -> Result<(PathBuf, String, bool, u64, BinaryInspectDto), String> {
    if !is_compiled_binary_language(language) {
        return Err(format!(
            "SourceOnlyLanguage: '{language}' is source-verified only and cannot be compiled into a native binary"
        ));
    }
    if let Some(audit_root) = crate::bundle_guard::find_audit_root(entry_path) {
        if let Err(vios) = crate::bundle_guard::audit_workspace_dir(&audit_root) {
            return Err(format!(
                "SecurityRefused (bundle-guard): {}",
                vios.iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join("; ")
            ));
        }
    }
    let is_shared = detect_is_shared_lib(entry_path, language, kind);
    let stem = entry_path
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .unwrap_or("cellproof_app");
    let target_dir = out_dir.join(target.canonical_slug());
    std::fs::create_dir_all(&target_dir)
        .map_err(|e| format!("mkdir {}: {e}", target_dir.display()))?;
    let out_file = target_dir.join(target.artifact_filename(stem, is_shared));

    let scratch = tempfile::Builder::new()
        .prefix(".cp-scratch-")
        .tempdir_in(&target_dir)
        .or_else(|_| tempfile::tempdir())
        .map_err(|e| format!("tempdir: {e}"))?;
    let (cmd, compiler_used, zero_llvm_active) = plan_compile_command(
        runner,
        language,
        entry_path,
        target,
        is_shared,
        mode,
        backend,
        strict_zero_llvm,
        release,
        &out_file,
        scratch.path(),
    )?;

    let outcome = runner.run(&cmd, limits);
    match outcome.status {
        RunStatus::Success => {}
        RunStatus::ToolUnavailable => {
            return Err(format!(
                "ToolchainUnavailable ({compiler_used}): {}",
                outcome.stderr.trim()
            ));
        }
        RunStatus::Timeout => {
            return Err(format!(
                "CompileTimeout ({compiler_used}): exceeded {} ms",
                limits.timeout_ms
            ));
        }
        _ => {
            return Err(format!(
                "CompileFailed ({compiler_used}): {}\n{}",
                outcome.stdout.trim(),
                outcome.stderr.trim()
            ));
        }
    }

    // For `cargo` and `zig build` multi-file projects, copy the produced binary from scratch to `out_file`.
    if !out_file.is_file() {
        let host = TargetTriple::host_default();
        let is_host = target.os == host.os && target.arch == host.arch;
        let profile = if release || mode.resolve(release) == BuildMode::MaxOpt {
            "release"
        } else {
            "debug"
        };
        if compiler_used.starts_with("cargo") {
            let manifest = if entry_path.is_dir() {
                entry_path.join("Cargo.toml")
            } else {
                entry_path.to_path_buf()
            };
            let pkg_name =
                parse_cargo_package_name(&manifest).unwrap_or_else(|| String::from(stem));
            let base = if is_host {
                scratch.path().join("cargo-target").join(profile)
            } else {
                scratch
                    .path()
                    .join("cargo-target")
                    .join(target.to_rust_triple())
                    .join(profile)
            };
            let snake = pkg_name.replace('-', "_");
            let candidates = [
                base.join(target.artifact_filename(&snake, is_shared)),
                base.join(target.artifact_filename(&pkg_name, is_shared)),
            ];
            let found = candidates
                .into_iter()
                .find(|p| p.is_file())
                .or_else(|| find_first_compiled_binary(&base));
            if let Some(src_bin) = found {
                std::fs::copy(&src_bin, &out_file)
                    .map_err(|e| format!("copy cargo artifact {}: {e}", src_bin.display()))?;
            }
        } else if compiler_used.starts_with("zig-build") || compiler_used == "zig build" {
            let zig_out = scratch.path().join("zig-out");
            let found = find_first_compiled_binary(&zig_out.join("bin"))
                .or_else(|| find_first_compiled_binary(&zig_out.join("lib")));
            if let Some(src_bin) = found {
                std::fs::copy(&src_bin, &out_file)
                    .map_err(|e| format!("copy zig artifact {}: {e}", src_bin.display()))?;
            }
        }
    }

    let raw_bytes = std::fs::read(&out_file)
        .map_err(|e| format!("compiled artifact missing at {}: {e}", out_file.display()))?;
    let sha = sha256_hex(&raw_bytes);
    let info = inspect_binary(&raw_bytes).map_err(|e| format!("binary parse failed: {e}"))?;
    let dto = inspection_to_dto(
        &out_file,
        sha,
        &info,
        &BinaryCheckOptions {
            expected_target: Some(target),
            function_name: None,
            require_hardening: false,
        },
    );
    Ok((
        out_file,
        compiler_used,
        zero_llvm_active,
        outcome.elapsed_ms,
        dto,
    ))
}

#[derive(Clone, Debug)]
pub struct FunctionVerifyTarget {
    pub contract: ContractSpec,
    pub param_order: Vec<String>,
    pub return_type: String,
}

#[derive(Clone, Debug)]
pub struct BuildAndVerifyOpts {
    pub build: BuildRequest,
    pub contract: Option<ContractSpec>,
    pub param_order: Vec<String>,
    pub return_type: String,
    pub extra_contracts: Vec<FunctionVerifyTarget>,
    pub spec_path: Option<PathBuf>,
    pub strict_spec: bool,
    pub verify_source: bool,
    pub source_optional: bool,
    pub verify_binary: bool,
    pub embed_cprf: bool,
    pub project_root: PathBuf,
}

fn try_resign_macho_adhoc(runner: &dyn CommandRunner, out_file: &Path, limits: &RunnerLimits) {
    let out_s = out_file.to_string_lossy().into_owned();
    if runner.tool_available("codesign") {
        let _ = runner.run(
            &CommandSpec::new("codesign", ["-f", "-s", "-", &out_s]),
            limits,
        );
    } else if runner.tool_available("ldid") {
        let _ = runner.run(&CommandSpec::new("ldid", ["-S", &out_s]), limits);
    }
}

/// Full end-to-end dual-mode pipeline:
/// 1. Optional source verification (Verus/Kani/ESBMC/CN/Zean),
/// 2. Cross-compilation (`FastNative` Zero-LLVM or `MaxOpt` LLVM) for every `TargetTriple`,
/// 3. Multi-layer binary verification (`B1` + `B2` SMT `QF_BV` translation validation),
/// 4. 64-byte `CPRF` proof note embedding (+ Mach-O ad-hoc re-signing when available) + `ProofReceipt`.
pub fn build_and_verify(
    runner: &dyn CommandRunner,
    opts: &BuildAndVerifyOpts,
) -> (BuildAndVerifyReport, Option<ProofReceipt>) {
    let effective_mode = opts.build.mode.resolve(opts.build.release);
    let mut report = BuildAndVerifyReport {
        ok: false,
        language: opts.build.language.clone(),
        build_mode: String::from(effective_mode.as_str()),
        source_status: String::from("Skipped"),
        artifacts: Vec::new(),
        obligations: Vec::new(),
        errors: Vec::new(),
    };

    if !is_compiled_binary_language(&opts.build.language) {
        report.errors.push(format!(
            "SourceOnlyLanguage: '{}' is source-verified only; binary compilation/verification applies only to rust, zig, c, cpp",
            opts.build.language
        ));
        return (report, None);
    }

    let mut all_contracts: Vec<FunctionVerifyTarget> = Vec::new();
    if let Some(contract) = &opts.contract {
        all_contracts.push(FunctionVerifyTarget {
            contract: contract.clone(),
            param_order: opts.param_order.clone(),
            return_type: opts.return_type.clone(),
        });
    }
    all_contracts.extend(opts.extra_contracts.clone());

    let all_callee_summaries: BTreeMap<String, CalleeContractSummary> = all_contracts
        .iter()
        .map(|ft| {
            (
                ft.contract.function.clone(),
                CalleeContractSummary {
                    contract: ft.contract.clone(),
                    param_order: ft.param_order.clone(),
                    return_type: ft.return_type.clone(),
                },
            )
        })
        .collect();

    // 1. Optional Source Verification (covers all specified functions)
    let mut best_assurance = String::from("V1");
    if opts.verify_source && !all_contracts.is_empty() {
        let mut any_proved = false;
        let mut min_rank = u8::MAX;
        for ftarget in &all_contracts {
            let mut sibs = all_callee_summaries.clone();
            sibs.remove(&ftarget.contract.function);
            let ctx = VerifyRequestContext {
                language: opts.build.language.clone(),
                entry_file: opts.build.entry_path.clone(),
                function_name: ftarget.contract.function.clone(),
                contract: ftarget.contract.clone(),
                param_order: ftarget.param_order.clone(),
                return_type: ftarget.return_type.clone(),
                strict_spec: opts.strict_spec,
                unwind: 16,
                lean_model_path: None,
                theorem_name: None,
                v4_spec_path: None,
                v4_spec_sha256: None,
                v4_proof_path: None,
                v4_auto: false,
                x86_lean_pkg_dir: None,
                binary_artifact: None,
                callee_contracts: sibs,
                limits: opts.build.limits.clone(),
            };
            let src_res = AdapterRegistry::verify(runner, &ctx);
            report.source_status = format!("{:?}", src_res.status);
            match src_res.status {
                AdapterStatus::Proved => {
                    any_proved = true;
                    let r = cellproof_core::receipt::assurance_code(&src_res.assurance_level)
                        .unwrap_or(2);
                    min_rank = min_rank.min(r);
                    report.obligations.extend(src_res.obligations);
                }
                AdapterStatus::ToolUnavailable if opts.source_optional => {
                    report.source_status =
                        String::from("ToolUnavailable(ProceedingToBinaryVerify)");
                }
                _ => {
                    report.errors.push(format!(
                        "Source verification blocked for '{}' ({:?}): {}",
                        ftarget.contract.function, src_res.status, src_res.raw_output
                    ));
                    return (report, None);
                }
            }
        }
        if any_proved {
            best_assurance = String::from(
                cellproof_core::receipt::assurance_from_code(min_rank).unwrap_or("V2"),
            );
        }
    }

    // 2. Cross-compile & verify every target
    let targets = if opts.build.targets.is_empty() {
        vec![TargetTriple::host_default()]
    } else {
        opts.build.targets.clone()
    };

    let mut last_receipt: Option<ProofReceipt> = None;

    for &target in &targets {
        let (out_file, compiler_used, zero_llvm_active, elapsed_ms, mut dto) =
            match compile_single_target(
                runner,
                &opts.build.language,
                &opts.build.entry_path,
                target,
                opts.build.kind,
                effective_mode,
                opts.build.backend,
                opts.build.strict_zero_llvm,
                opts.build.release,
                &opts.build.out_dir,
                &opts.build.limits,
            ) {
                Ok(v) => v,
                Err(e) => {
                    report
                        .errors
                        .push(format!("[{}] {e}", target.canonical_slug()));
                    continue;
                }
            };

        let mut target_obligations: Vec<ObligationRecord> = Vec::new();
        let mut target_assurance = best_assurance.clone();

        if opts.verify_binary {
            if !all_contracts.is_empty() {
                let mut bin_min_rank = u8::MAX;
                let mut bin_failed = false;
                for ftarget in &all_contracts {
                    let mut sibs = all_callee_summaries.clone();
                    sibs.remove(&ftarget.contract.function);
                    let bin_res = verify_binary_b2_smt_with_callees(
                        runner,
                        &out_file,
                        &ftarget.contract,
                        &ftarget.param_order,
                        &ftarget.return_type,
                        opts.strict_spec,
                        Some(target),
                        &opts.build.limits,
                        &sibs,
                    );
                    if bin_res.status != AdapterStatus::Proved {
                        report.errors.push(format!(
                            "[{}] binary verification failed for '{}' ({:?}): {}",
                            target.canonical_slug(),
                            ftarget.contract.function,
                            bin_res.status,
                            bin_res.raw_output
                        ));
                        bin_failed = true;
                        break;
                    }
                    let r = cellproof_core::receipt::assurance_code(&bin_res.assurance_level)
                        .unwrap_or(2);
                    bin_min_rank = bin_min_rank.min(r);
                    for ob in bin_res.obligations {
                        if !target_obligations
                            .iter()
                            .any(|e| e.obligation_id == ob.obligation_id)
                        {
                            target_obligations.push(ob);
                        }
                    }
                }
                if bin_failed {
                    continue;
                }
                let bin_level =
                    cellproof_core::receipt::assurance_from_code(bin_min_rank).unwrap_or("V2");
                target_assurance = String::from(bin_level);
            } else {
                target_assurance = String::from("V1");
                match verify_binary_b1(
                    &out_file,
                    &BinaryCheckOptions {
                        expected_target: Some(target),
                        function_name: None,
                        require_hardening: false,
                    },
                ) {
                    Ok((b1_dto, b1_ob)) => {
                        dto = b1_dto;
                        target_obligations.push(b1_ob);
                    }
                    Err(e) => {
                        report
                            .errors
                            .push(format!("[{}] B1 failed: {e}", target.canonical_slug()));
                        continue;
                    }
                }
            }
        }

        let mut all_obs = report.obligations.clone();
        all_obs.extend(target_obligations.clone());
        let proved_count = all_obs.iter().filter(|o| o.status == "Proved").count();
        let total_count = all_obs.len();

        let mut cprf_embedded = false;
        let mut final_sha = dto.sha256.clone();

        if opts.embed_cprf && total_count > 0 && proved_count == total_count {
            let root = &opts.project_root;
            let closure_files = crate::freshness::discover_source_closure(&opts.build.entry_path)
                .unwrap_or_else(|_| vec![opts.build.entry_path.clone()]);
            let (file_map, closure) =
                compute_closure_digest(root, &closure_files).unwrap_or_else(|_| {
                    let digest =
                        sha256_file(&opts.build.entry_path).unwrap_or_else(|_| "0".repeat(64));
                    let mut m = std::collections::BTreeMap::new();
                    m.insert(
                        opts.build.entry_path.to_string_lossy().replace('\\', "/"),
                        digest.clone(),
                    );
                    (m, digest)
                });
            let (spec_path_str, spec_sha) = match &opts.spec_path {
                Some(sp) => (
                    sp.to_string_lossy().replace('\\', "/"),
                    sha256_file(sp).unwrap_or_else(|_| closure.clone()),
                ),
                None => (String::from("<build-b1>"), closure.clone()),
            };
            let receipt = ProofReceipt {
                anticheat_passed: true,
                artifact_path: Some(out_file.to_string_lossy().replace('\\', "/")),
                artifact_sha256: Some(final_sha.clone()),
                assurance_level: target_assurance.clone(),
                language: opts.build.language.to_ascii_lowercase(),
                obligations: all_obs.clone(),
                proved_count,
                residual_assumptions: Vec::new(),
                schema_version: 1,
                smt_seed: opts.build.limits.smt_seed,
                source_closure_sha256: closure,
                source_files: file_map,
                spec_path: spec_path_str,
                spec_sha256: spec_sha,
                target_name: opts
                    .contract
                    .as_ref()
                    .map(|c| c.function.clone())
                    .unwrap_or_else(|| String::from(target.canonical_slug())),
                total_count,
                vacuity_passed: true,
                verified_ratio: 1.0,
                verifier_tool: format!("cellproof-build+{compiler_used}"),
                verifier_version: String::from(env!("CARGO_PKG_VERSION")),
            };
            if let Ok(note) = receipt.pack_elf_note() {
                if let Ok(raw) = std::fs::read(&out_file) {
                    if let Ok(embedded) = embed_binary_proof_note(&raw, &note) {
                        if std::fs::write(&out_file, &embedded).is_ok() {
                            if target.os == TargetOs::MacOs {
                                try_resign_macho_adhoc(runner, &out_file, &opts.build.limits);
                            }
                            let final_bytes = std::fs::read(&out_file).unwrap_or(embedded);
                            final_sha = sha256_hex(&final_bytes);
                            cprf_embedded = true;
                            if let Ok(re_info) = inspect_binary(&final_bytes) {
                                dto = inspection_to_dto(
                                    &out_file,
                                    final_sha.clone(),
                                    &re_info,
                                    &BinaryCheckOptions {
                                        expected_target: Some(target),
                                        function_name: opts
                                            .contract
                                            .as_ref()
                                            .map(|c| c.function.clone()),
                                        require_hardening: false,
                                    },
                                );
                            }
                            let mut updated = receipt;
                            updated.artifact_sha256 = Some(final_sha.clone());
                            last_receipt = Some(updated);
                        }
                    }
                }
            }
        }

        report.obligations.extend(target_obligations);
        report.artifacts.push(CompiledTargetArtifact {
            target_slug: String::from(target.canonical_slug()),
            target_rust_triple: String::from(target.to_rust_triple()),
            target_zig_triple: String::from(target.to_zig_triple()),
            artifact_path: out_file.to_string_lossy().replace('\\', "/"),
            artifact_sha256: final_sha,
            compiler_used,
            build_mode: String::from(effective_mode.as_str()),
            zero_llvm_active,
            elapsed_ms,
            inspection: dto,
            binary_assurance: target_assurance,
            cprf_embedded,
        });
    }

    report.ok = report.errors.is_empty() && !report.artifacts.is_empty();
    (report, last_receipt)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runner::local::LocalSandboxedRunner;
    use crate::runner::MockRunner;
    use cellproof_core::binary::extract_binary_proof_note;
    use std::collections::BTreeMap;

    #[test]
    fn filter_zig_linker_args_sanitizes_apple_ld64_and_enables_zero_llvm() {
        let raw: Vec<String> = vec![
            "-arch",
            "arm64",
            "-liconv",
            "-Wl,--as-needed,-dead_strip",
            "foo.o",
            "-o",
            "app",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        let filtered = filter_zig_linker_args("aarch64-macos-none", true, &raw);
        assert_eq!(
            filtered,
            vec![
                "cc",
                "-target",
                "aarch64-macos-none",
                "-fno-llvm",
                "-fno-lld",
                "-Wl,-dead_strip",
                "foo.o",
                "-o",
                "app",
            ]
        );
    }

    #[test]
    fn fast_native_selects_zero_llvm_backends_and_max_opt_selects_llvm_backends() {
        let tmp = tempfile::tempdir().unwrap();
        let win = TargetTriple::parse("windows-x64").unwrap();
        let mac = TargetTriple::parse("macos-arm64").unwrap();
        let host = TargetTriple::host_default();

        // 1. Zig FastNative uses -fno-llvm -fno-lld -ODebug (zero_llvm_active = true)
        let zig_mock = MockRunner::new(["zig"], vec![]);
        let zig_file = tmp.path().join("app.zig");
        std::fs::write(&zig_file, "pub fn main() void {}\n").unwrap();
        let (z_fast, z_label, z_zero) = plan_compile_command(
            &zig_mock,
            "zig",
            &zig_file,
            mac,
            false,
            BuildMode::FastNative,
            CompilerBackend::Auto,
            true,
            false,
            &tmp.path().join("app"),
            tmp.path(),
        )
        .unwrap();
        assert!(z_zero);
        assert_eq!(z_label, "zig-native(no-llvm)");
        assert!(z_fast.args.contains(&String::from("-fno-llvm")));
        assert!(z_fast.args.contains(&String::from("-fno-lld")));

        // 2. Zig MaxOpt uses -OReleaseSafe without -fno-llvm
        let (z_opt, z_opt_label, z_opt_zero) = plan_compile_command(
            &zig_mock,
            "zig",
            &zig_file,
            mac,
            false,
            BuildMode::MaxOpt,
            CompilerBackend::Auto,
            false,
            true,
            &tmp.path().join("app"),
            tmp.path(),
        )
        .unwrap();
        assert!(!z_opt_zero);
        assert_eq!(z_opt_label, "zig-llvm");
        assert!(z_opt.args.contains(&String::from("-OReleaseSafe")));
        assert!(!z_opt.args.contains(&String::from("-fno-llvm")));

        // 3. C FastNative selects TinyCC (`x86_64-win32-tcc`) for Windows PE with 0 LLVM
        let c_file = tmp.path().join("math.c");
        std::fs::write(
            &c_file,
            "unsigned long add_one(unsigned long x){return x+1;}\n",
        )
        .unwrap();
        let tcc_mock = MockRunner::new(["x86_64-win32-tcc"], vec![]);
        let (tcc_cmd, tcc_label, tcc_zero) = plan_compile_command(
            &tcc_mock,
            "c",
            &c_file,
            win,
            true,
            BuildMode::FastNative,
            CompilerBackend::Auto,
            true,
            false,
            &tmp.path().join("math.dll"),
            tmp.path(),
        )
        .unwrap();
        assert!(tcc_zero);
        assert_eq!(tcc_cmd.program, "x86_64-win32-tcc");
        assert!(tcc_label.contains("zero-llvm"));

        // 4. C FastNative selects `cproc` + `qbe` for macOS ARM64 with 0 LLVM
        let qbe_mock = MockRunner::new(["cproc", "qbe"], vec![]);
        let (qbe_cmd, qbe_label, qbe_zero) = plan_compile_command(
            &qbe_mock,
            "c",
            &c_file,
            mac,
            true,
            BuildMode::FastNative,
            CompilerBackend::Auto,
            true,
            false,
            &tmp.path().join("libmath.dylib"),
            tmp.path(),
        )
        .unwrap();
        assert!(qbe_zero);
        assert_eq!(qbe_cmd.program, "cproc");
        assert_eq!(qbe_label, "cproc+qbe(zero-llvm)");
        assert!(qbe_cmd.args.contains(&String::from("aarch64-macos")));

        // 5. Rust FastNative selects `rustc-clif` + `wild` linker on host ELF with 0 LLVM
        let rs_file = tmp.path().join("lib.rs");
        std::fs::write(&rs_file, "pub extern \"C\" fn f(x: u64) -> u64 { x + 1 }\n").unwrap();
        let clif_mock = MockRunner::new(["rustc-clif", "wild"], vec![]);
        let (clif_cmd, clif_label, clif_zero) = plan_compile_command(
            &clif_mock,
            "rust",
            &rs_file,
            host,
            true,
            BuildMode::FastNative,
            CompilerBackend::Auto,
            true,
            false,
            &tmp.path().join("libdemo.so"),
            tmp.path(),
        )
        .unwrap();
        assert!(clif_zero);
        assert_eq!(clif_cmd.program, "rustc-clif");
        assert!(clif_label.contains("cranelift") || clif_label.contains("zero-llvm"));

        // 6. C++ with `strict_zero_llvm` refuses cross-compile cleanly and suggests CPW1 offload
        let cpp_file = tmp.path().join("app.cpp");
        std::fs::write(
            &cpp_file,
            "extern \"C\" int f(int x) noexcept { return x; }\n",
        )
        .unwrap();
        let cpp_err = plan_compile_command(
            &zig_mock,
            "cpp",
            &cpp_file,
            win,
            true,
            BuildMode::FastNative,
            CompilerBackend::Auto,
            true,
            false,
            &tmp.path().join("app.dll"),
            tmp.path(),
        )
        .unwrap_err();
        assert!(cpp_err.contains("ZeroLlvmUnavailable"));
        assert!(cpp_err.contains("CPW1"));

        // 7. Proprietary MSVC target fails fast with guidance to use `windows-x64` (`windows-gnu`)
        let msvc_triple = if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
            "aarch64-pc-windows-msvc"
        } else {
            "x86_64-pc-windows-msvc"
        };
        let msvc = TargetTriple::parse(msvc_triple).unwrap();
        let msvc_err = plan_compile_command(
            &zig_mock,
            "c",
            &c_file,
            msvc,
            false,
            BuildMode::MaxOpt,
            CompilerBackend::Auto,
            false,
            true,
            &tmp.path().join("app.exe"),
            tmp.path(),
        )
        .unwrap_err();
        assert!(msvc_err.contains("MsvcSdkUnavailable"));

        // 8. Python MUST be refused for compilation
        let py_file = tmp.path().join("a.py");
        let py_err = plan_compile_command(
            &zig_mock,
            "python",
            &py_file,
            win,
            false,
            BuildMode::FastNative,
            CompilerBackend::Auto,
            false,
            false,
            &tmp.path().join("a.exe"),
            tmp.path(),
        )
        .unwrap_err();
        assert!(py_err.contains("SourceOnlyLanguage"));
    }

    #[test]
    fn real_host_compile_verify_and_embed_cprf_for_c_and_rust() {
        let runner = LocalSandboxedRunner::new();
        let tmp = tempfile::tempdir().unwrap();
        let host = TargetTriple::host_default();

        let contract = ContractSpec {
            function: String::from("add_one"),
            params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
            requires_expr: String::from("x <= 1000"),
            ensures_expr: String::from("result == x + 1"),
        };

        if runner.tool_available("clang") || runner.tool_available("gcc") {
            let c_src = tmp.path().join("add_one.c");
            std::fs::write(
                &c_src,
                "#include <stdint.h>\n#ifdef _WIN32\n__declspec(dllexport)\n#endif\nuint64_t add_one(uint64_t x) { return x + 1; }\n",
            )
            .unwrap();
            let (rep, receipt) = build_and_verify(
                &runner,
                &BuildAndVerifyOpts {
                    build: BuildRequest {
                        language: String::from("c"),
                        entry_path: c_src,
                        targets: vec![host],
                        kind: ArtifactKind::SharedLib,
                        mode: BuildMode::FastNative,
                        backend: CompilerBackend::Auto,
                        strict_zero_llvm: false,
                        release: false,
                        out_dir: tmp.path().join("dist-c"),
                        limits: RunnerLimits::default(),
                    },
                    contract: Some(contract.clone()),
                    param_order: vec![String::from("x")],
                    return_type: String::from("u64"),
                    extra_contracts: Vec::new(),
                    spec_path: None,
                    strict_spec: false,
                    verify_source: false,
                    source_optional: true,
                    verify_binary: true,
                    embed_cprf: true,
                    project_root: tmp.path().to_path_buf(),
                },
            );
            assert!(rep.ok, "C build_and_verify failed: {:?}", rep.errors);
            assert_eq!(rep.build_mode, "fast-native");
            assert!(rep.artifacts[0].cprf_embedded);
            assert!(receipt.is_some());
            let bin_bytes = std::fs::read(&rep.artifacts[0].artifact_path).unwrap();
            assert!(extract_binary_proof_note(&bin_bytes).is_some());
        }

        if runner.tool_available("rustc") {
            let rs_src = tmp.path().join("add_one.rs");
            std::fs::write(
                &rs_src,
                "#[no_mangle]\npub extern \"C\" fn add_one(x: u64) -> u64 { x.wrapping_add(1) }\n",
            )
            .unwrap();
            let (rep, receipt) = build_and_verify(
                &runner,
                &BuildAndVerifyOpts {
                    build: BuildRequest {
                        language: String::from("rust"),
                        entry_path: rs_src,
                        targets: vec![host],
                        kind: ArtifactKind::SharedLib,
                        mode: BuildMode::MaxOpt,
                        backend: CompilerBackend::Auto,
                        strict_zero_llvm: false,
                        release: true,
                        out_dir: tmp.path().join("dist-rs"),
                        limits: RunnerLimits::default(),
                    },
                    contract: Some(contract),
                    param_order: vec![String::from("x")],
                    return_type: String::from("u64"),
                    extra_contracts: Vec::new(),
                    spec_path: None,
                    strict_spec: false,
                    verify_source: false,
                    source_optional: true,
                    verify_binary: true,
                    embed_cprf: true,
                    project_root: tmp.path().to_path_buf(),
                },
            );
            assert!(rep.ok, "Rust build_and_verify failed: {:?}", rep.errors);
            assert_eq!(rep.build_mode, "max-opt");
            assert!(rep.artifacts[0].cprf_embedded);
            assert!(receipt.is_some());
            let bin_bytes = std::fs::read(&rep.artifacts[0].artifact_path).unwrap();
            assert!(extract_binary_proof_note(&bin_bytes).is_some());
            #[cfg(target_os = "linux")]
            assert!(
                cellproof_core::receipt::extract_elf64_proof_note(&bin_bytes).is_some(),
                "expected native .note.cellproof ELF64 section"
            );
        }
    }

    #[test]
    fn real_multifile_cargo_project_build_verify_and_embed_elf_note() {
        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("cargo") {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let proj = tmp.path().join("demo_crate");
        std::fs::create_dir_all(proj.join("src")).unwrap();
        std::fs::write(
            proj.join("Cargo.toml"),
            "[package]\nname = \"demo_crate\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\ncrate-type = [\"cdylib\"]\n",
        )
        .unwrap();
        std::fs::write(
            proj.join("src/helper.rs"),
            "#[inline(always)]\npub fn inc(v: u64) -> u64 { v.wrapping_add(1) }\n",
        )
        .unwrap();
        std::fs::write(
            proj.join("src/lib.rs"),
            "mod helper;\n#[no_mangle]\npub extern \"C\" fn add_one(x: u64) -> u64 { helper::inc(x) }\n",
        )
        .unwrap();

        let contract = ContractSpec {
            function: String::from("add_one"),
            params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
            requires_expr: String::from("x <= 1000"),
            ensures_expr: String::from("result == x + 1"),
        };
        let (rep, receipt) = build_and_verify(
            &runner,
            &BuildAndVerifyOpts {
                build: BuildRequest {
                    language: String::from("rust"),
                    entry_path: proj.clone(),
                    targets: vec![TargetTriple::host_default()],
                    kind: ArtifactKind::Auto,
                    mode: BuildMode::MaxOpt,
                    backend: CompilerBackend::Auto,
                    strict_zero_llvm: false,
                    release: true,
                    out_dir: tmp.path().join("dist"),
                    limits: RunnerLimits::default(),
                },
                contract: Some(contract),
                param_order: vec![String::from("x")],
                return_type: String::from("u64"),
                extra_contracts: Vec::new(),
                spec_path: None,
                strict_spec: false,
                verify_source: false,
                source_optional: true,
                verify_binary: true,
                embed_cprf: true,
                project_root: proj,
            },
        );
        assert!(rep.ok, "Cargo project build failed: {:?}", rep.errors);
        assert_eq!(rep.artifacts[0].compiler_used, "cargo");
        assert!(rep.artifacts[0].cprf_embedded);
        assert!(receipt.is_some());
        let bytes = std::fs::read(&rep.artifacts[0].artifact_path).unwrap();
        assert!(extract_binary_proof_note(&bytes).is_some());
        #[cfg(target_os = "linux")]
        assert!(cellproof_core::receipt::extract_elf64_proof_note(&bytes).is_some());
    }
}
