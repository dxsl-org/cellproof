// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof toolchain`: Inspect installed cross-compilers, formal verifiers, and target matrix
//! readiness across CellOS, Linux, macOS, and Windows.

use std::path::PathBuf;
use std::process::ExitCode;

use cellproof_core::binary::TargetTriple;
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::{CommandRunner, CommandSpec, RunStatus, RunnerLimits};
use cellproof_engine::toolchain_pack::{
    install_toolchain_pack, pack_toolchain_bundle, ToolchainInstallOpts, ToolchainProfile,
};
use serde::Serialize;

#[derive(Serialize)]
pub struct ToolProbeDto {
    pub name: &'static str,
    pub category: &'static str,
    pub available: bool,
    pub version: Option<String>,
}

#[derive(Serialize)]
pub struct ToolchainStatusDto {
    pub host_target: String,
    pub fast_native_ready: bool,
    pub max_opt_ready: bool,
    pub zig_cross_ready: bool,
    pub zero_llvm_tools: Vec<ToolProbeDto>,
    pub compilers: Vec<ToolProbeDto>,
    pub verifiers: Vec<ToolProbeDto>,
}

#[derive(Serialize)]
pub struct TargetMatrixEntryDto {
    pub slug: &'static str,
    pub rust_triple: &'static str,
    pub zig_triple: &'static str,
    pub format: &'static str,
    pub abi: &'static str,
    pub local_mode: &'static str,
}

const CANONICAL_SLUGS: &[&str] = &[
    "windows-x64",
    "windows-arm64",
    "linux-x64",
    "linux-gnu-x64",
    "linux-arm64",
    "macos-x64",
    "macos-arm64",
    "cellos-x64",
    "cellos-arm64",
    "cellos-riscv64",
];

fn probe_tool(
    runner: &dyn CommandRunner,
    name: &'static str,
    category: &'static str,
    ver_arg: &str,
) -> ToolProbeDto {
    if !runner.tool_available(name) {
        return ToolProbeDto {
            name,
            category,
            available: false,
            version: None,
        };
    }
    let limits = RunnerLimits {
        timeout_ms: 4_000,
        ..RunnerLimits::default()
    };
    let out = runner.run(&CommandSpec::new(name, [ver_arg]), &limits);
    let first_line = if out.status == RunStatus::Success {
        out.stdout
            .lines()
            .chain(out.stderr.lines())
            .map(str::trim)
            .find(|l| !l.is_empty())
            .map(String::from)
    } else {
        None
    };
    ToolProbeDto {
        name,
        category,
        available: true,
        version: first_line,
    }
}

pub fn collect_toolchain_status() -> ToolchainStatusDto {
    let runner = LocalSandboxedRunner::new();
    let host = TargetTriple::host_default();

    let zero_llvm_tools = vec![
        probe_tool(&runner, "tcc", "zero-llvm", "-v"),
        probe_tool(&runner, "x86_64-win32-tcc", "zero-llvm", "-v"),
        probe_tool(&runner, "cproc", "zero-llvm", "-v"),
        probe_tool(&runner, "qbe", "zero-llvm", "-h"),
        probe_tool(&runner, "rustc-clif", "zero-llvm", "--version"),
        probe_tool(&runner, "cargo-clif", "zero-llvm", "--version"),
        probe_tool(&runner, "wild", "zero-llvm", "--version"),
        probe_tool(&runner, "ldid", "zero-llvm", "-h"),
    ];
    let compilers = vec![
        probe_tool(&runner, "zig", "compiler", "version"),
        probe_tool(&runner, "rustc", "compiler", "--version"),
        probe_tool(&runner, "cargo", "compiler", "--version"),
        probe_tool(&runner, "clang", "compiler", "--version"),
        probe_tool(&runner, "clang++", "compiler", "--version"),
        probe_tool(&runner, "gcc", "compiler", "--version"),
        probe_tool(&runner, "g++", "compiler", "--version"),
    ];
    let verifiers = vec![
        ToolProbeDto {
            name: "cellproof-qfbv-cdcl",
            category: "verifier",
            available: true,
            version: Some(format!(
                "built-in {} (Zero-Z3 QF_BV + CDCL V3)",
                env!("CARGO_PKG_VERSION")
            )),
        },
        probe_tool(&runner, "z3", "verifier", "--version"),
        probe_tool(&runner, "lean", "verifier", "--version"),
        probe_tool(&runner, "leanchecker", "verifier", "--help"),
        probe_tool(&runner, "verus", "verifier", "--version"),
        probe_tool(&runner, "kani", "verifier", "--version"),
        probe_tool(&runner, "esbmc", "verifier", "--version"),
        probe_tool(&runner, "cn", "verifier", "--version"),
        probe_tool(&runner, "python3", "verifier", "--version"),
        probe_tool(&runner, "crosshair", "verifier", "--version"),
    ];
    let zig_cross_ready = compilers.iter().any(|t| t.name == "zig" && t.available);
    let fast_native_ready = zig_cross_ready
        || zero_llvm_tools.iter().any(|t| t.available)
        || compilers.iter().any(|t| t.name == "gcc" && t.available);
    let max_opt_ready = compilers.iter().any(|t| t.available);
    ToolchainStatusDto {
        host_target: String::from(host.canonical_slug()),
        fast_native_ready,
        max_opt_ready,
        zig_cross_ready,
        zero_llvm_tools,
        compilers,
        verifiers,
    }
}

pub fn collect_target_matrix() -> Vec<TargetMatrixEntryDto> {
    let runner = LocalSandboxedRunner::new();
    let host = TargetTriple::host_default();
    let has_zig = runner.tool_available("zig");
    let has_host_cc = runner.tool_available("rustc")
        || runner.tool_available("clang")
        || runner.tool_available("gcc");

    CANONICAL_SLUGS
        .iter()
        .filter_map(|slug| TargetTriple::parse(slug).ok())
        .map(|t| {
            let is_host = t.os == host.os && t.arch == host.arch;
            let local_mode = if has_zig {
                "local-zig-cross"
            } else if is_host && has_host_cc {
                "local-host-only"
            } else {
                "docker-or-cpw1-daemon"
            };
            TargetMatrixEntryDto {
                slug: t.canonical_slug(),
                rust_triple: t.to_rust_triple(),
                zig_triple: t.to_zig_triple(),
                format: t.expected_format().as_str(),
                abi: t.calling_abi().as_str(),
                local_mode,
            }
        })
        .collect()
}

pub fn run_toolchain_status(as_json: bool) -> ExitCode {
    let status = collect_toolchain_status();
    if as_json {
        println!("{}", serde_json::to_string_pretty(&status).unwrap());
    } else {
        println!(
            "CellProof Toolchain Status (host={}, fast_native_ready={}, max_opt_ready={}, zig_cross_ready={}):",
            status.host_target, status.fast_native_ready, status.max_opt_ready, status.zig_cross_ready
        );
        println!("  Zero-LLVM Tier-2 Backends & Linkers:");
        for t in &status.zero_llvm_tools {
            println!(
                "    {:<18} {:<10} {}",
                t.name,
                if t.available { "OK" } else { "missing" },
                t.version.as_deref().unwrap_or("-")
            );
        }
        println!("  Compilers:");
        for t in &status.compilers {
            println!(
                "    {:<12} {:<10} {}",
                t.name,
                if t.available { "OK" } else { "missing" },
                t.version.as_deref().unwrap_or("-")
            );
        }
        println!("  Verifiers:");
        for t in &status.verifiers {
            println!(
                "    {:<12} {:<10} {}",
                t.name,
                if t.available { "OK" } else { "missing" },
                t.version.as_deref().unwrap_or("-")
            );
        }
    }
    ExitCode::SUCCESS
}

pub fn run_toolchain_targets(as_json: bool) -> ExitCode {
    let targets = collect_target_matrix();
    if as_json {
        println!("{}", serde_json::to_string_pretty(&targets).unwrap());
    } else {
        println!(
            "{:<16} {:<28} {:<22} {:<8} {:<12} MODE",
            "TARGET", "RUST_TRIPLE", "ZIG_TRIPLE", "FORMAT", "ABI"
        );
        for t in &targets {
            println!(
                "{:<16} {:<28} {:<22} {:<8} {:<12} {}",
                t.slug, t.rust_triple, t.zig_triple, t.format, t.abi, t.local_mode
            );
        }
    }
    ExitCode::SUCCESS
}

#[allow(clippy::too_many_arguments)]
pub fn run_toolchain_install(
    profile: String,
    zero_llvm_flag: bool,
    dir: Option<PathBuf>,
    cellos_system: bool,
    bundle: Option<PathBuf>,
    url: Option<String>,
    sha256: Option<String>,
    dry_run: bool,
    as_json: bool,
) -> ExitCode {
    let parsed_profile = if zero_llvm_flag {
        ToolchainProfile::ZeroLlvm
    } else {
        match ToolchainProfile::parse(&profile) {
            Ok(p) => p,
            Err(e) => {
                eprintln!("cellproof toolchain install: {e}");
                return ExitCode::from(2);
            }
        }
    };
    let runner = LocalSandboxedRunner::new();
    let opts = ToolchainInstallOpts {
        profile: parsed_profile,
        explicit_dir: dir,
        cellos_system,
        bundle,
        url,
        expected_sha256: sha256,
        dry_run,
    };
    match install_toolchain_pack(&opts, &runner) {
        Ok(rep) => {
            if as_json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            } else {
                println!(
                    "cellproof toolchain install: OK (profile={}, dry_run={}, root={})",
                    rep.profile, rep.dry_run, rep.install_root
                );
                for c in &rep.components {
                    println!(
                        "  {:<18} {:<16} {}",
                        c.name,
                        c.status,
                        c.installed_path.as_deref().unwrap_or("-")
                    );
                }
                if !rep.dry_run {
                    println!("  manifest : {}", rep.manifest_path);
                    println!("  env (sh) : source {}", rep.env_sh_path);
                }
                for note in &rep.notes {
                    println!("  note     : {note}");
                }
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({ "ok": false, "error": err }))
                        .unwrap()
                );
            } else {
                eprintln!("cellproof toolchain install: {err}");
            }
            ExitCode::from(1)
        }
    }
}

pub fn run_toolchain_pack(source_dir: PathBuf, out: PathBuf, as_json: bool) -> ExitCode {
    let runner = LocalSandboxedRunner::new();
    match pack_toolchain_bundle(&source_dir, &out, &runner) {
        Ok((sha, count)) => {
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "ok": true,
                        "archive": out.to_string_lossy().replace('\\', "/"),
                        "sha256": sha,
                        "file_count": count,
                    }))
                    .unwrap()
                );
            } else {
                println!(
                    "cellproof toolchain pack: OK ({count} file(s)) -> {}\n  sha256: {sha}",
                    out.display()
                );
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({ "ok": false, "error": err }))
                        .unwrap()
                );
            } else {
                eprintln!("cellproof toolchain pack: {err}");
            }
            ExitCode::from(1)
        }
    }
}
