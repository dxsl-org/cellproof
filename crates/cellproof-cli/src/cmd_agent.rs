// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof agent`: Universal OS & AI Coding Agent Integration Installer
//! (CellOS, Haily, Omy, OpenCode, Claude Code, Codex, Cursor, Antigravity, Git).

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde::Serialize;

const UNIVERSAL_SKILL_MD: &str = r#"---
name: cellproof
description: CLI-first formal verification, multi-format binary inspection (PE/ELF/Mach-O), and hybrid cross-platform compilation for Rust, Zig, C, C++, and Python (plus optional TypeScript).
---

# CellProof v0.13 — Universal OS & AI Coding Agent Skill

Use the single `cellproof` binary across Linux, macOS, Windows, and CellOS (with built-in Zero-Prover offline `V2` source symbolic verifier across all 6 languages, independent `#![no_std]` RUP UNSAT proof checking `cellproof-qfbv-cdcl+rup`, unified 68-bit signed contract semantics + `wrap64`/`wrapping_*` builtins, Fat Mach-O all-slice hardening/hashing, Key Revocation Lists + `M-of-N` quorum co-signing, `cellproof doctor`, Zero-Z3 `V3` binary verifier with `.rodata` PC-relative lookup tables, Zero-Manual-Proof `--v4-auto` across `CellProofRiscv64`/`Arm64`/`X86`, `CPRF` v2 Ed25519 PCE signing, Zero-LLVM Toolchain Pack Manager, Auto-CEGIS, and parallel/watch `cellproof check`).

## Hard Rules (Non-Negotiable)
1. **Spec-Guard:** NEVER edit `.agents/specs/**`, `.cellproof/**`, `.git/hooks/**`, `.claude/**`, `.omy/**`, `.opencode/**`, or `.cursor/**`. Specs are signed by a human via `cellproof lock-spec --sign`.
2. **Zero Cheating:** NEVER insert `sorry`, `admit`, `axiom`, `verifier::admit`, `verifier::external_body`, `kani::assume(false)`, `__ESBMC_assume(0)`, `# crosshair: off`, or `@setRuntimeSafety(false)`.
3. **Source + Binary Scope:**
   - **Rust, Zig, C, C++:** Verify source AND compiled binaries (`B1` PE/ELF/Mach-O + `B2` Zero-Z3 SMT `QF_BV + CDCL` V3 + `V4` Lean 4 / `--v4-auto`) + embedded `CPRF` v1/v2 proof notes.
   - **Python (and optional TypeScript):** Source-verified only (no native binary compilation/inspection).

## Core Commands
- Workspace health check: `cellproof doctor [--root .] [--json]`
- Fast preflight (`< 1 ms`): `cellproof scan --json <files...>`
- Parallel / watch workspace check (`cellproof.toml` / `.agents/specs/*.spec.toml`): `cellproof check [-j 4] [--format text|json|sarif|junit] [--watch --poll-ms 500] [--sign] [--force]`
- Draft contract inference for human review: `cellproof infer-spec <entry> --json` (human signs via `cellproof lock-spec --sign`)
- Structured Auto-CEGIS repair packet: `cellproof cegis diagnose <entry> --spec <spec.toml> [--binary <bin>] --json`
- Autonomous CEGIS repair loop: `cellproof cegis run <entry> --spec <spec.toml> --agent-cmd "<cmd>" --max-iters 5 --json`
- Verify source (+ optional binary / `--v4-auto`): `cellproof verify <entry> --spec <spec.toml> [--binary <bin>] [--v4-auto] --strict-spec --json`
- Cross-compile, verify & Ed25519-sign PCE: `cellproof build <entry> --all-platforms --spec <spec.toml> [--sign] --json`
- Sign / verify `CPRF` v2 Proof-Carrying Executable (CellOS Loader gate): `cellproof sign-bin <bin>` / `cellproof verify-bin <bin> --pubkey .cellproof/maintainer.pub --require V3`
- Portable Zero-LLVM toolchain pack: `cellproof toolchain install --zero-llvm [--dry-run | --bundle <tar.gz> --sha256 <hex>]`
- Inspect/verify any ELF64 / PE32+ / Mach-O 64 binary: `cellproof inspect-bin <binary> [--spec <spec.toml>] --json`
- Verify receipt or embedded binary `CPRF` v1/v2 note: `cellproof receipt <receipt_or_binary> [--pubkey .cellproof/maintainer.pub] --require V2`
- Cross-platform Rust-native gates: `cellproof gate pre-tool`, `cellproof gate stop`, `cellproof gate pre-commit`
"#;

const HAILY_HOOKS_JSON: &str = r#"{
  "hooks": {
    "PreToolUse": [
      {
        "matcher": "fs_write|fs_edit|fs_edit_lines|fs_patch|fs_delete|code_run_apply|shell_exec|run_command",
        "command": "cellproof gate pre-tool",
        "description": "Cross-platform Spec-Guard blocking AI mutations to protected specs, keys, and hooks"
      }
    ],
    "Stop": [
      {
        "command": "cellproof gate stop",
        "description": "Enforce signed spec.lock + fresh V2+ ProofReceipt before task completion"
      }
    ]
  }
}
"#;

const OMY_HOOKS_JSON: &str = r#"{
  "agent": "omy",
  "version": "0.12",
  "hooks": {
    "pre_tool_use": {
      "command": ["cellproof", "gate", "pre-tool"],
      "description": "Block mutations to .agents/specs/**, .cellproof/**, .omy/**, and git hooks"
    },
    "stop": {
      "command": ["cellproof", "gate", "stop"],
      "description": "Verify signed spec.lock and fresh V2+ ProofReceipts before completing"
    }
  },
  "commands": {
    "scan": "cellproof scan --json",
    "check": "cellproof check --json",
    "infer_spec": "cellproof infer-spec --json",
    "cegis_diagnose": "cellproof cegis diagnose --strict-spec --json",
    "verify": "cellproof verify --strict-spec --json",
    "build_all": "cellproof build --all-platforms --json",
    "inspect_bin": "cellproof inspect-bin --json",
    "verify_bin": "cellproof verify-bin --json"
  }
}
"#;

const OPENCODE_HOOKS_JSON: &str = r#"{
  "name": "cellproof",
  "hooks": {
    "preToolUse": "cellproof gate pre-tool",
    "stop": "cellproof gate stop"
  }
}
"#;

const CLAUDE_SETTINGS_JSON: &str = r#"{
  "hooks": {
    "PreToolUse": [
      {
        "matcher": "Write|Edit|MultiEdit|NotebookEdit|Bash",
        "hooks": [
          {
            "type": "command",
            "command": "cellproof gate pre-tool"
          }
        ]
      }
    ],
    "Stop": [
      {
        "hooks": [
          {
            "type": "command",
            "command": "cellproof gate stop"
          }
        ]
      }
    ]
  }
}
"#;

const CURSOR_RULE_MDC: &str = r#"---
description: Enforce CellProof formal verification, cross-platform binary checks, and Spec-Guard
globs: ["**/*.rs", "**/*.zig", "**/*.c", "**/*.h", "**/*.cpp", "**/*.hpp", "**/*.py"]
alwaysApply: true
---

- Never edit `.agents/specs/**`, `.cellproof/**`, or `.git/hooks/**`.
- Run `cellproof scan --json` on modified files before claiming completion.
- For Rust, Zig, C, and C++ targets, use `cellproof build --all-platforms` or `cellproof verify --binary` to verify both source and compiled binaries (PE32+ / ELF64 / Mach-O 64).
- For Python targets, verify source contracts with `cellproof verify` (source-only).
"#;

const CELLOS_CPW1_TOML: &str = r#"# CellOS CPW1 Integration Manifest (generated by `cellproof agent install --target cellos`)
protocol = "CPW1"
spec_root = "/data/hypha/specs"
transport = "virtio-dir"
watch_dir = "/var/run/cellproof"
tcp_fallback = "127.0.0.1:9477"
cross_targets = ["windows-x64", "linux-x64", "macos-arm64", "cellos-riscv64"]
compiled_languages = ["rust", "zig", "c", "cpp"]
source_only_languages = ["python"]
embed_cprf_note = true
"#;

#[derive(Serialize)]
pub struct AgentTargetInfo {
    pub name: &'static str,
    pub description: &'static str,
    pub primary_path: &'static str,
}

#[derive(Serialize)]
pub struct AgentInstallReport {
    pub ok: bool,
    pub targets: Vec<String>,
    pub files_written: Vec<String>,
}

pub fn supported_agent_targets() -> Vec<AgentTargetInfo> {
    vec![
        AgentTargetInfo {
            name: "cellos",
            description: "CellOS bare-metal/userspace CPW1 wire & cross-compilation manifest",
            primary_path: ".cellproof/cellos.toml",
        },
        AgentTargetInfo {
            name: "haily",
            description: "Haily Desktop skill + Rust-native PreToolUse/Stop hooks",
            primary_path: ".agents/hooks/haily-hooks.json",
        },
        AgentTargetInfo {
            name: "omy",
            description: "Omy agent skill + Rust-native PreToolUse/Stop hook manifest",
            primary_path: ".omy/hooks/cellproof.json",
        },
        AgentTargetInfo {
            name: "opencode",
            description: "OpenCode skill + Rust-native hook config",
            primary_path: ".opencode/hooks/cellproof.json",
        },
        AgentTargetInfo {
            name: "claude",
            description: "Claude Code skill + Rust-native settings hooks",
            primary_path: ".claude/hooks/cellproof-settings.json",
        },
        AgentTargetInfo {
            name: "codex",
            description: "Codex universal .agents/skills/cellproof/SKILL.md",
            primary_path: ".agents/skills/cellproof/SKILL.md",
        },
        AgentTargetInfo {
            name: "antigravity",
            description: "Antigravity universal .agents/skills/cellproof/SKILL.md",
            primary_path: ".agents/skills/cellproof/SKILL.md",
        },
        AgentTargetInfo {
            name: "cursor",
            description: "Cursor .cursor/rules/cellproof.mdc rule",
            primary_path: ".cursor/rules/cellproof.mdc",
        },
        AgentTargetInfo {
            name: "git",
            description: "Git pre-commit hook delegating to `cellproof gate pre-commit`",
            primary_path: ".git/hooks/pre-commit",
        },
    ]
}

fn write_artifact(
    root: &Path,
    rel: &str,
    content: &str,
    written: &mut Vec<String>,
) -> Result<(), String> {
    let dest = root.join(rel);
    if let Some(p) = dest.parent() {
        std::fs::create_dir_all(p).map_err(|e| format!("mkdir {}: {e}", p.display()))?;
    }
    std::fs::write(&dest, content).map_err(|e| format!("write {}: {e}", dest.display()))?;
    if !written.iter().any(|x| x == rel) {
        written.push(String::from(rel));
    }
    Ok(())
}

fn merge_json_hooks_artifact(
    root: &Path,
    rel: &str,
    content: &str,
    written: &mut Vec<String>,
) -> Result<(), String> {
    let dest = root.join(rel);
    if dest.is_file() {
        if let (Ok(existing_txt), Ok(incoming_val)) = (
            std::fs::read_to_string(&dest),
            serde_json::from_str::<serde_json::Value>(content),
        ) {
            if let Ok(mut existing_val) = serde_json::from_str::<serde_json::Value>(&existing_txt) {
                if let (Some(ex_obj), Some(inc_obj)) =
                    (existing_val.as_object_mut(), incoming_val.as_object())
                {
                    for (k, v) in inc_obj {
                        ex_obj.insert(k.clone(), v.clone());
                    }
                    let merged = serde_json::to_string_pretty(&existing_val)
                        .map_err(|e| format!("serialize merged {rel}: {e}"))?;
                    return write_artifact(root, rel, &merged, written);
                }
            }
        }
    }
    write_artifact(root, rel, content, written)
}

fn resolve_git_hooks_dir(dir: &Path) -> Option<PathBuf> {
    let dot_git = dir.join(".git");
    if dot_git.is_dir() {
        return Some(dot_git.join("hooks"));
    }
    if dot_git.is_file() {
        let raw = std::fs::read_to_string(&dot_git).ok()?;
        let gitdir = raw.trim().strip_prefix("gitdir:")?.trim();
        let p = Path::new(gitdir);
        let resolved = if p.is_absolute() {
            p.to_path_buf()
        } else {
            dir.join(p)
        };
        return Some(resolved.join("hooks"));
    }
    None
}

pub fn install_agents(target_arg: &str, dir: &Path) -> Result<AgentInstallReport, String> {
    let requested: Vec<String> = if target_arg.trim().eq_ignore_ascii_case("all") {
        vec![
            String::from("cellos"),
            String::from("haily"),
            String::from("omy"),
            String::from("opencode"),
            String::from("claude"),
            String::from("codex"),
            String::from("antigravity"),
            String::from("cursor"),
            String::from("git"),
        ]
    } else {
        target_arg
            .split(',')
            .map(|s| s.trim().to_ascii_lowercase())
            .filter(|s| !s.is_empty())
            .collect()
    };

    let mut written = Vec::new();
    for t in &requested {
        match t.as_str() {
            "cellos" => {
                write_artifact(
                    dir,
                    ".cellproof/cellos.toml",
                    CELLOS_CPW1_TOML,
                    &mut written,
                )?;
            }
            "haily" => {
                write_artifact(
                    dir,
                    ".agents/skills/cellproof/SKILL.md",
                    UNIVERSAL_SKILL_MD,
                    &mut written,
                )?;
                write_artifact(
                    dir,
                    ".agents/hooks/haily-hooks.json",
                    HAILY_HOOKS_JSON,
                    &mut written,
                )?;
            }
            "omy" => {
                write_artifact(
                    dir,
                    ".omy/skills/cellproof/SKILL.md",
                    UNIVERSAL_SKILL_MD,
                    &mut written,
                )?;
                write_artifact(
                    dir,
                    ".omy/hooks/cellproof.json",
                    OMY_HOOKS_JSON,
                    &mut written,
                )?;
            }
            "opencode" => {
                write_artifact(
                    dir,
                    ".opencode/skills/cellproof/SKILL.md",
                    UNIVERSAL_SKILL_MD,
                    &mut written,
                )?;
                write_artifact(
                    dir,
                    ".opencode/hooks/cellproof.json",
                    OPENCODE_HOOKS_JSON,
                    &mut written,
                )?;
            }
            "claude" => {
                write_artifact(
                    dir,
                    ".claude/skills/cellproof/SKILL.md",
                    UNIVERSAL_SKILL_MD,
                    &mut written,
                )?;
                merge_json_hooks_artifact(
                    dir,
                    ".claude/hooks/cellproof-settings.json",
                    CLAUDE_SETTINGS_JSON,
                    &mut written,
                )?;
                merge_json_hooks_artifact(
                    dir,
                    ".claude/settings.json",
                    CLAUDE_SETTINGS_JSON,
                    &mut written,
                )?;
            }
            "codex" | "antigravity" | "generic" => {
                write_artifact(
                    dir,
                    ".agents/skills/cellproof/SKILL.md",
                    UNIVERSAL_SKILL_MD,
                    &mut written,
                )?;
            }
            "cursor" => {
                write_artifact(
                    dir,
                    ".cursor/rules/cellproof.mdc",
                    CURSOR_RULE_MDC,
                    &mut written,
                )?;
            }
            "git" => {
                if let Some(hooks_dir) = resolve_git_hooks_dir(dir) {
                    std::fs::create_dir_all(&hooks_dir)
                        .map_err(|e| format!("mkdir {}: {e}", hooks_dir.display()))?;
                    let hook_path = hooks_dir.join("pre-commit");
                    std::fs::write(&hook_path, "#!/bin/sh\nexec cellproof gate pre-commit\n")
                        .map_err(|e| format!("write {}: {e}", hook_path.display()))?;
                    let rel_label = hook_path
                        .strip_prefix(dir)
                        .map(|p| p.to_string_lossy().replace('\\', "/"))
                        .unwrap_or_else(|_| String::from(".git/hooks/pre-commit"));
                    if !written.iter().any(|x| x == &rel_label) {
                        written.push(rel_label);
                    }
                    #[cfg(unix)]
                    {
                        use std::os::unix::fs::PermissionsExt;
                        if let Ok(meta) = std::fs::metadata(&hook_path) {
                            let mut perms = meta.permissions();
                            perms.set_mode(0o755);
                            let _ = std::fs::set_permissions(&hook_path, perms);
                        }
                    }
                }
            }
            other => {
                return Err(format!(
                    "unknown agent target '{other}' (supported: cellos, haily, omy, opencode, claude, codex, antigravity, cursor, git, all)"
                ));
            }
        }
    }

    Ok(AgentInstallReport {
        ok: true,
        targets: requested,
        files_written: written,
    })
}

pub fn run_agent_list(as_json: bool) -> ExitCode {
    let list = supported_agent_targets();
    if as_json {
        println!("{}", serde_json::to_string_pretty(&list).unwrap());
    } else {
        for item in &list {
            println!(
                "{:<12} {} ({})",
                item.name, item.description, item.primary_path
            );
        }
    }
    ExitCode::SUCCESS
}

pub fn run_agent_install(target: String, dir: PathBuf, as_json: bool) -> ExitCode {
    match install_agents(&target, &dir) {
        Ok(rep) => {
            if as_json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            } else {
                println!(
                    "cellproof agent install: OK ({} file(s) written for targets: {})",
                    rep.files_written.len(),
                    rep.targets.join(", ")
                );
                for f in &rep.files_written {
                    println!("  + {f}");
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
                eprintln!("cellproof agent install: {err}");
            }
            ExitCode::from(1)
        }
    }
}
