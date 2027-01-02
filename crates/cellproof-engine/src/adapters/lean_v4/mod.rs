// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure Safe-Rust Multi-Architecture Lean 4 `V4` Binary Verification Adapter
//! (`CellProofX86`, `CellProofArm64`, `CellProofRiscv64` + `lean --trust=0` + `leanchecker`).

pub mod auto_driver;
pub mod lifters;

pub use auto_driver::{expr_to_lean_bv64, synthesize_auto_v4_lean_driver};
pub use lifters::{
    extract_elf64_x86_symbol, lift_aarch64_bytes_to_lean, lift_riscv64_bytes_to_lean,
    lift_riscv64_bytes_to_lean_at, lift_x86_64_bytes_to_lean, ExtractedSymbol,
};

use cellproof_core::anticheat::{
    audit_lean_axioms, scan_source, ScanOptions, DEFAULT_ALLOWED_LEAN_AXIOMS,
};
use cellproof_core::binary::{extract_binary_function, BinaryArch};
use cellproof_core::receipt::{sha256_hex, ObligationRecord};

use crate::adapters::{AdapterStatus, AdapterVerifyResult, VerifierAdapter, VerifyRequestContext};
use crate::lean_replay::replay_module;
use crate::mutation_sanity::{check_weak_spec, WeakSpecVerdict};
use crate::runner::{CommandRunner, CommandSpec, RunStatus};
use crate::vacuity_smt::check_non_vacuous_smt;

fn extract_lean_theorem_header<'a>(stripped: &'a str, theorem_name: &str) -> Option<&'a str> {
    for kw in ["theorem", "lemma"] {
        let mut pos = 0usize;
        while let Some(rel) = stripped[pos..].find(kw) {
            let start = pos + rel;
            let bytes = stripped.as_bytes();
            let left_ok = start == 0
                || !(bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_');
            let after_kw = start + kw.len();
            if left_ok && after_kw < bytes.len() && bytes[after_kw].is_ascii_whitespace() {
                let rest = stripped[after_kw..].trim_start();
                if let Some(after_name) = rest.strip_prefix(theorem_name) {
                    let boundary = after_name.is_empty()
                        || !after_name
                            .as_bytes()
                            .first()
                            .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
                    if boundary {
                        let end = after_name.find(":=").unwrap_or(after_name.len());
                        return Some(after_name[..end].trim());
                    }
                }
            }
            pos = after_kw;
        }
    }
    None
}

fn collect_lean_spec_idents(stripped_spec: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in stripped_spec.lines() {
        let t = line.trim();
        for kw in ["def ", "abbrev ", "theorem ", "structure ", "inductive "] {
            if let Some(rest) = t.strip_prefix(kw) {
                let id: String = rest
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                    .collect();
                if !id.is_empty() && !out.contains(&id) {
                    out.push(id);
                }
            }
        }
    }
    out
}

pub struct X86ElfLeanV4Adapter;

impl VerifierAdapter for X86ElfLeanV4Adapter {
    fn name(&self) -> &'static str {
        "x86-elf-lean4-v4"
    }

    fn supports_language(&self, lang: &str) -> bool {
        matches!(
            lang.to_ascii_lowercase().as_str(),
            "x86-elf-v4" | "arm64-v4" | "riscv64-elf-v4" | "v4" | "elf64"
        )
    }

    fn verify(
        &self,
        runner: &dyn CommandRunner,
        ctx: &VerifyRequestContext,
    ) -> AdapterVerifyResult {
        let Ok(elf_bytes) = std::fs::read(&ctx.entry_file) else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "x86-elf-v4",
                "cannot read binary artifact",
            );
        };
        let elf_sha = sha256_hex(&elf_bytes);

        // Mode A: Zero-Manual-Proof Automated V4 (`--v4-auto`, Lean 4 `bv_decide` + `leanchecker`)
        if ctx.v4_auto && ctx.v4_spec_path.is_none() && ctx.v4_proof_path.is_none() {
            let vac = match check_non_vacuous_smt(runner, &ctx.contract, &ctx.limits) {
                Ok(v) if v.satisfiable => v,
                Ok(v) => {
                    return AdapterVerifyResult::blocked(
                        AdapterStatus::VacuousSpec,
                        &v.engine,
                        v.reason,
                    );
                }
                Err(e) => {
                    return AdapterVerifyResult::blocked(AdapterStatus::VacuousSpec, "vacuity", e);
                }
            };
            let mut weak_warning = vac.weak_spec_warning.clone();
            if let Ok(wv) = check_weak_spec(
                runner,
                &ctx.contract,
                &ctx.return_type,
                ctx.strict_spec,
                &ctx.limits,
            ) {
                match wv {
                    WeakSpecVerdict::WeakSpecRefused { detail, .. } => {
                        return AdapterVerifyResult::blocked(
                            AdapterStatus::WeakSpecRefused,
                            "mutation-sanity",
                            detail,
                        );
                    }
                    WeakSpecVerdict::WeakSpecWarning { detail, .. } => weak_warning = Some(detail),
                    WeakSpecVerdict::Strong => {}
                }
            }
            let (driver_src, theorem_name, arch_label, instr_count) =
                match synthesize_auto_v4_lean_driver(&elf_bytes, ctx) {
                    Ok(v) => v,
                    Err(e) => {
                        return AdapterVerifyResult::blocked(
                            AdapterStatus::SubsetRefused,
                            "x86-elf-v4-auto",
                            e,
                        );
                    }
                };
            let Ok(tmp) = tempfile::tempdir() else {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::Failed,
                    "x86-elf-v4-auto",
                    "tempdir failed",
                );
            };
            let driver = tmp.path().join("v4_auto_driver.lean");
            if std::fs::write(&driver, &driver_src).is_err() {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::Failed,
                    "x86-elf-v4-auto",
                    "write v4_auto_driver.lean failed",
                );
            }
            let lean_cmd = if let Some(pkg) = &ctx.x86_lean_pkg_dir {
                CommandSpec::new(
                    "lake",
                    ["env", "lean", "--trust=0", &driver.to_string_lossy()],
                )
                .with_cwd(pkg.clone())
            } else {
                CommandSpec::new("lean", ["--trust=0", &driver.to_string_lossy()])
            };
            let lean_out = runner.run(&lean_cmd, &ctx.limits);
            let combined = format!("{}\n{}", lean_out.stdout, lean_out.stderr)
                .trim()
                .to_string();
            match lean_out.status {
                RunStatus::ToolUnavailable => {
                    return AdapterVerifyResult::blocked(
                        AdapterStatus::ToolUnavailable,
                        "lean4",
                        combined,
                    );
                }
                RunStatus::Timeout => {
                    return AdapterVerifyResult::blocked(
                        AdapterStatus::Timeout,
                        "x86-elf-v4-auto",
                        combined,
                    );
                }
                RunStatus::Success => {}
                _ => {
                    return AdapterVerifyResult::blocked(
                        AdapterStatus::Failed,
                        "x86-elf-v4-auto",
                        combined,
                    );
                }
            }
            let ax = audit_lean_axioms(
                &lean_out.stdout,
                &[theorem_name.as_str()],
                DEFAULT_ALLOWED_LEAN_AXIOMS,
                "<lean-v4-auto>",
            );
            if !ax.passed {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::AntiCheatBlocked,
                    "lean4-axiom-auditor",
                    ax.violations
                        .iter()
                        .map(|v| format!("[{}] {}", v.rule_id, v.message))
                        .collect::<Vec<_>>()
                        .join("\n"),
                );
            }
            let replay = replay_module(
                runner,
                &driver,
                &ctx.limits,
                ctx.x86_lean_pkg_dir.as_deref(),
            );
            if !replay.ok {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::AntiCheatBlocked,
                    "leanchecker",
                    format!(
                        "leanchecker replay failed ({:?}): {}",
                        replay.status, replay.message
                    ),
                );
            }
            return AdapterVerifyResult {
                status: AdapterStatus::Proved,
                assurance_level: String::from("V4"),
                obligations: vec![
                    ObligationRecord {
                        detail: format!("witness={:?}", vac.witness),
                        elapsed_ms: 1,
                        function: ctx.function_name.clone(),
                        kind: String::from("vacuity_sat"),
                        obligation_id: format!("{}::vacuity_sat", ctx.function_name),
                        solver: vac.engine,
                        status: String::from("Proved"),
                    },
                    ObligationRecord {
                        detail: format!(
                            "auto-synthesized V4 bv_decide over {instr_count} {arch_label} instructions"
                        ),
                        elapsed_ms: lean_out.elapsed_ms + replay.elapsed_ms,
                        function: ctx.function_name.clone(),
                        kind: String::from("binary_equiv"),
                        obligation_id: format!("{}::{theorem_name}", ctx.function_name),
                        solver: String::from("lean4-bv_decide+leanchecker"),
                        status: String::from("Proved"),
                    },
                ],
                counterexamples: Vec::new(),
                subset_findings: Vec::new(),
                verifier_tool: format!("cellproof-{arch_label}-lean4-auto"),
                verifier_version: String::from("lean4-trust0"),
                artifact_path: Some(ctx.entry_file.to_string_lossy().replace('\\', "/")),
                artifact_sha256: Some(elf_sha),
                raw_output: combined,
                weak_spec_warning: weak_warning,
            };
        }

        // Mode B: Split human-pinned v4_spec_file vs untrusted AI v4_proof_file
        let (Some(spec_path), Some(expected_spec_sha), Some(proof_path), Some(theorem_name)) = (
            &ctx.v4_spec_path,
            &ctx.v4_spec_sha256,
            &ctx.v4_proof_path,
            &ctx.theorem_name,
        ) else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::SecurityRefused,
                "x86-elf-v4",
                "V4 requires split v4_spec_file + pinned v4_spec_sha256 + v4_proof_file + theorem_name",
            );
        };
        if spec_path == proof_path {
            return AdapterVerifyResult::blocked(
                AdapterStatus::SecurityRefused,
                "x86-elf-v4",
                "v4_spec_file and v4_proof_file must be strictly distinct files",
            );
        }
        let Ok(spec_bytes) = std::fs::read(spec_path) else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::SecurityRefused,
                "x86-elf-v4",
                "missing v4_spec_file",
            );
        };
        if sha256_hex(&spec_bytes) != expected_spec_sha.to_ascii_lowercase() {
            return AdapterVerifyResult::blocked(
                AdapterStatus::SecurityRefused,
                "x86-elf-v4",
                "v4_spec_file SHA-256 does not match pinned v4_spec_sha256",
            );
        }
        let spec_text = String::from_utf8_lossy(&spec_bytes);
        let Ok(proof_text) = std::fs::read_to_string(proof_path) else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "x86-elf-v4",
                "missing v4_proof_file",
            );
        };

        let ac_spec = scan_source(
            &spec_text,
            "lean4",
            &spec_path.to_string_lossy(),
            ScanOptions::default(),
        )
        .unwrap();
        let ac_proof = scan_source(
            &proof_text,
            "lean4",
            &proof_path.to_string_lossy(),
            ScanOptions::default(),
        )
        .unwrap();
        if !ac_spec.passed || !ac_proof.passed {
            let msg = ac_spec
                .violations
                .iter()
                .chain(ac_proof.violations.iter())
                .map(|v| format!("[{}] {}", v.rule_id, v.message))
                .collect::<Vec<_>>()
                .join("\n");
            return AdapterVerifyResult::blocked(
                AdapterStatus::AntiCheatBlocked,
                "x86-elf-v4",
                msg,
            );
        }

        let vac = match check_non_vacuous_smt(runner, &ctx.contract, &ctx.limits) {
            Ok(v) if v.satisfiable => v,
            Ok(v) => {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::VacuousSpec,
                    &v.engine,
                    v.reason,
                );
            }
            Err(e) => {
                return AdapterVerifyResult::blocked(AdapterStatus::VacuousSpec, "vacuity", e);
            }
        };
        let mut weak_warning = vac.weak_spec_warning.clone();
        if let Ok(wv) = check_weak_spec(
            runner,
            &ctx.contract,
            &ctx.return_type,
            ctx.strict_spec,
            &ctx.limits,
        ) {
            match wv {
                WeakSpecVerdict::WeakSpecRefused { detail, .. } => {
                    return AdapterVerifyResult::blocked(
                        AdapterStatus::WeakSpecRefused,
                        "mutation-sanity",
                        detail,
                    );
                }
                WeakSpecVerdict::WeakSpecWarning { detail, .. } => weak_warning = Some(detail),
                WeakSpecVerdict::Strong => {}
            }
        }

        // Verify theorem statement in untrusted v4_proof_file binds to extractedProg / v4_spec_file
        let stripped_spec = cellproof_core::lexer::strip_lean_noncode(&spec_text);
        let stripped_proof = cellproof_core::lexer::strip_lean_noncode(&proof_text);
        let spec_idents = collect_lean_spec_idents(&stripped_spec);
        let Some(thm_hdr) = extract_lean_theorem_header(&stripped_proof, theorem_name) else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::AntiCheatBlocked,
                "x86-elf-v4",
                format!("v4_proof_file does not declare theorem '{theorem_name}'"),
            );
        };
        let compact_hdr: String = thm_hdr.chars().filter(|c| !c.is_whitespace()).collect();
        let trivial_true = compact_hdr == ":True" || compact_hdr.ends_with(":True");
        let binds_spec_or_prog = thm_hdr.contains("extractedProg")
            || spec_idents.iter().any(|id| thm_hdr.contains(id.as_str()));
        if trivial_true || !binds_spec_or_prog {
            return AdapterVerifyResult::blocked(
                AdapterStatus::AntiCheatBlocked,
                "x86-elf-v4",
                format!(
                    "v4_proof_file theorem '{theorem_name}' statement does not reference extractedProg or any specification definition from v4_spec_file"
                ),
            );
        }
        let expected_type_check = if spec_idents.iter().any(|id| id == "ExpectedTheoremType") {
            format!("example : ExpectedTheoremType := @{theorem_name}\n")
        } else {
            String::new()
        };

        let (sym_raw_name, sym_arch, sym_vaddr, sym_bytes): (String, BinaryArch, u64, &[u8]) =
            match extract_elf64_x86_symbol(&elf_bytes, &ctx.function_name) {
                Ok(s) => (s.raw_name, BinaryArch::X86_64, s.vaddr, s.bytes),
                Err(_) => match extract_binary_function(&elf_bytes, &ctx.function_name) {
                    Ok(f)
                        if matches!(
                            f.arch,
                            BinaryArch::X86_64 | BinaryArch::Aarch64 | BinaryArch::Riscv64
                        ) =>
                    {
                        (f.raw_name, f.arch, f.addr, f.bytes)
                    }
                    Ok(f) => {
                        return AdapterVerifyResult::blocked(
                            AdapterStatus::SubsetRefused,
                            "x86-elf-v4",
                            format!(
                                "V4 Lean requires x86_64, aarch64, or riscv64 binary (got {} {})",
                                f.format.as_str(),
                                f.arch.as_str()
                            ),
                        );
                    }
                    Err(e) => {
                        return AdapterVerifyResult::blocked(
                            AdapterStatus::Failed,
                            "x86-elf-v4",
                            e.to_string(),
                        );
                    }
                },
            };
        let (lean_pkg, instr_ty, arch_label, lifted) = match sym_arch {
            BinaryArch::X86_64 => (
                "CellProofX86",
                "CellProofX86.Instr",
                "x86-64",
                lift_x86_64_bytes_to_lean(sym_bytes),
            ),
            BinaryArch::Aarch64 => (
                "CellProofArm64",
                "CellProofArm64.Instr",
                "aarch64",
                lift_aarch64_bytes_to_lean(sym_bytes),
            ),
            BinaryArch::Riscv64 => (
                "CellProofRiscv64",
                "CellProofRiscv64.Instr",
                "riscv64",
                lift_riscv64_bytes_to_lean_at(sym_bytes, sym_vaddr),
            ),
            _ => unreachable!(),
        };
        if lifted.is_empty() {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "x86-elf-v4",
                "lifted instruction list is empty",
            );
        }

        let Ok(tmp) = tempfile::tempdir() else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "x86-elf-v4",
                "tempdir failed",
            );
        };
        let prog_def = format!(
            "def extractedProg : List {instr_ty} := [\n  {}\n]\n",
            lifted.join(",\n  ")
        );
        let driver = tmp.path().join("v4_driver.lean");
        let driver_src = format!(
            "import {lean_pkg}\n{prog_def}\n{spec_text}\n{proof_text}\n{expected_type_check}#print axioms {theorem_name}\n"
        );
        if std::fs::write(&driver, driver_src).is_err() {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "x86-elf-v4",
                "write driver failed",
            );
        }

        let lean_cmd = if let Some(pkg) = &ctx.x86_lean_pkg_dir {
            CommandSpec::new(
                "lake",
                ["env", "lean", "--trust=0", &driver.to_string_lossy()],
            )
            .with_cwd(pkg.clone())
        } else {
            CommandSpec::new("lean", ["--trust=0", &driver.to_string_lossy()])
        };
        let lean_out = runner.run(&lean_cmd, &ctx.limits);
        let combined = format!("{}\n{}", lean_out.stdout, lean_out.stderr)
            .trim()
            .to_string();
        match lean_out.status {
            RunStatus::ToolUnavailable => {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::ToolUnavailable,
                    "lean4",
                    combined,
                );
            }
            RunStatus::Timeout => {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::Timeout,
                    "x86-elf-v4",
                    combined,
                );
            }
            RunStatus::Success => {}
            _ => {
                return AdapterVerifyResult::blocked(AdapterStatus::Failed, "x86-elf-v4", combined);
            }
        }

        let ax = audit_lean_axioms(
            &lean_out.stdout,
            &[theorem_name.as_str()],
            DEFAULT_ALLOWED_LEAN_AXIOMS,
            "<lean-v4>",
        );
        if !ax.passed {
            return AdapterVerifyResult::blocked(
                AdapterStatus::AntiCheatBlocked,
                "lean4-axiom-auditor",
                ax.violations
                    .iter()
                    .map(|v| format!("[{}] {}", v.rule_id, v.message))
                    .collect::<Vec<_>>()
                    .join("\n"),
            );
        }

        let replay = replay_module(
            runner,
            &driver,
            &ctx.limits,
            ctx.x86_lean_pkg_dir.as_deref(),
        );
        if !replay.ok {
            return AdapterVerifyResult::blocked(
                AdapterStatus::AntiCheatBlocked,
                "leanchecker",
                format!(
                    "leanchecker replay failed ({:?}): {}",
                    replay.status, replay.message
                ),
            );
        }

        AdapterVerifyResult {
            status: AdapterStatus::Proved,
            assurance_level: String::from("V4"),
            obligations: vec![
                ObligationRecord {
                    detail: format!("witness={:?}", vac.witness),
                    elapsed_ms: 1,
                    function: ctx.function_name.clone(),
                    kind: String::from("vacuity_sat"),
                    obligation_id: format!("{}::vacuity_sat", ctx.function_name),
                    solver: vac.engine,
                    status: String::from("Proved"),
                },
                ObligationRecord {
                    detail: format!(
                        "lifted {} {arch_label} instructions from {}",
                        lifted.len(),
                        sym_raw_name
                    ),
                    elapsed_ms: lean_out.elapsed_ms + replay.elapsed_ms,
                    function: ctx.function_name.clone(),
                    kind: String::from("binary_equiv"),
                    obligation_id: format!("{}::{theorem_name}", ctx.function_name),
                    solver: String::from("lean4-trust0+leanchecker"),
                    status: String::from("Proved"),
                },
            ],
            counterexamples: Vec::new(),
            subset_findings: Vec::new(),
            verifier_tool: format!("cellproof-{arch_label}-lean4"),
            verifier_version: String::from("lean4-trust0"),
            artifact_path: Some(ctx.entry_file.to_string_lossy().replace('\\', "/")),
            artifact_sha256: Some(elf_sha),
            raw_output: combined,
            weak_spec_warning: weak_warning,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::lifters::read_u64;
    use super::*;
    use std::collections::BTreeMap;

    fn build_minimal_elf64_with_sym(sym_name: &str, machine_code: &[u8]) -> Vec<u8> {
        // Minimal 4-section ELF64 LE (NULL, .text, .symtab, .strtab)
        let mut buf = vec![0u8; 64];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2; // 64-bit
        buf[5] = 1; // little-endian
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&1u16.to_le_bytes()); // ET_REL
        buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // ehsize
        buf[58..60].copy_from_slice(&64u16.to_le_bytes()); // shentsize
        buf[60..62].copy_from_slice(&4u16.to_le_bytes()); // shnum
        buf[62..64].copy_from_slice(&3u16.to_le_bytes()); // shstrndx

        let text_off = buf.len();
        buf.extend_from_slice(machine_code);

        let strtab_off = buf.len();
        let mut strtab = vec![0u8];
        let sym_name_off = strtab.len() as u32;
        strtab.extend_from_slice(sym_name.as_bytes());
        strtab.push(0);
        buf.extend_from_slice(&strtab);

        let symtab_off = buf.len();
        // Symbol 0 (null) + Symbol 1 (target)
        let mut symtab = vec![0u8; 48];
        symtab[24..28].copy_from_slice(&sym_name_off.to_le_bytes());
        symtab[28] = 0x12; // STB_GLOBAL | STT_FUNC
        symtab[30..32].copy_from_slice(&1u16.to_le_bytes()); // .text section index 1
        symtab[32..40].copy_from_slice(&0x1000u64.to_le_bytes()); // st_value
        symtab[40..48].copy_from_slice(&(machine_code.len() as u64).to_le_bytes());
        buf.extend_from_slice(&symtab);

        let shoff = buf.len() as u64;
        buf[40..48].copy_from_slice(&shoff.to_le_bytes());

        let push_shdr =
            |b: &mut Vec<u8>, ty: u32, addr: u64, off: usize, sz: usize, link: u32, ent: u64| {
                let mut h = [0u8; 64];
                h[4..8].copy_from_slice(&ty.to_le_bytes());
                h[16..24].copy_from_slice(&addr.to_le_bytes());
                h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
                h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
                h[40..44].copy_from_slice(&link.to_le_bytes());
                h[56..64].copy_from_slice(&ent.to_le_bytes());
                b.extend_from_slice(&h);
            };
        push_shdr(&mut buf, 0, 0, 0, 0, 0, 0); // 0: NULL
        push_shdr(&mut buf, 1, 0x1000, text_off, machine_code.len(), 0, 0); // 1: .text
        push_shdr(&mut buf, 2, 0, symtab_off, symtab.len(), 3, 24); // 2: .symtab -> link .strtab (3)
        push_shdr(&mut buf, 3, 0, strtab_off, strtab.len(), 0, 0); // 3: .strtab
        buf
    }

    #[test]
    fn pure_rust_v4_lifts_attenuate_rights_mask_and_fails_closed_on_syscall() {
        // Real x86-64 machine code for `attenuate_rights_mask(rdi, rsi)`:
        //   mov rax, rsi        (48 89 F0)
        //   not rdi             (48 F7 D7)
        //   test rsi, rdi       (48 85 FE)
        //   mov ecx, 0          (B9 00 00 00 00)
        //   cmovne rax, rcx     (48 0F 45 C1)
        //   ret                 (C3)
        let bytes = [
            0x48, 0x89, 0xf0, 0x48, 0xf7, 0xd7, 0x48, 0x85, 0xfe, 0xb9, 0x00, 0x00, 0x00, 0x00,
            0x48, 0x0f, 0x45, 0xc1, 0xc3,
        ];
        let elf = build_minimal_elf64_with_sym("attenuate_rights_mask", &bytes);
        let sym = extract_elf64_x86_symbol(&elf, "attenuate_rights_mask").unwrap();
        let lifted = lift_x86_64_bytes_to_lean(sym.bytes);
        assert_eq!(
            lifted,
            vec![
                ".mov .w64 .rax (.reg .rsi)",
                ".not_ .w64 .rdi",
                ".test .w64 .rsi (.reg .rdi)",
                ".mov .w32 .rcx (.imm 0#64)",
                ".cmov .ne .w64 .rax .rcx",
                ".ret",
            ]
        );

        // Unmodeled opcode `syscall` (0F 05) must fail closed via `.unsupported`
        let bad = lift_x86_64_bytes_to_lean(&[0x0f, 0x05, 0xc3]);
        assert!(bad.iter().any(|s| s.starts_with(".unsupported")));

        // AArch64 `cmp x0, x1; b.le +8; mov x0, x1; ret` lifts cleanly with branch PC target
        let mut arm_bytes = Vec::new();
        arm_bytes.extend_from_slice(&0xeb01_001fu32.to_le_bytes()); // cmp x0, x1 (subs xzr, x0, x1)
        arm_bytes.extend_from_slice(&0x5400_004du32.to_le_bytes()); // b.le +2 insns -> pc 3
        arm_bytes.extend_from_slice(&0xaa01_03e0u32.to_le_bytes()); // mov x0, x1
        arm_bytes.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        let arm_lifted = lift_aarch64_bytes_to_lean(&arm_bytes);
        assert_eq!(
            arm_lifted,
            vec![
                ".cmpReg .w64 .x0 .x1",
                ".bcond .le 3",
                ".mov .w64 .x0 .x1",
                ".ret",
            ]
        );

        // RISC-V 64 (`RV64IM` + 16-bit `RVC`) lifts to `CellProofRiscv64.Instr` with exact branch PC
        //   bltu a0, a1, +6 (to ret at pc 2)  -> 0x00b56363 (4 bytes, off 0)
        //   c.mv a0, a1                       -> 0x852e     (2 bytes, off 4)
        //   c.jr ra (ret)                     -> 0x8082     (2 bytes, off 6)
        let mut rv_bytes = Vec::new();
        rv_bytes.extend_from_slice(&0x00b5_6363u32.to_le_bytes());
        rv_bytes.extend_from_slice(&0x852eu16.to_le_bytes());
        rv_bytes.extend_from_slice(&0x8082u16.to_le_bytes());
        let rv_lifted = lift_riscv64_bytes_to_lean(&rv_bytes);
        assert_eq!(
            rv_lifted,
            vec![".branch .ltu .x10 .x11 2", ".mv .x10 .x11", ".ret"]
        );

        // RISC-V `ecall` (0x00000073) must fail closed via `.unsupported`
        let rv_bad = lift_riscv64_bytes_to_lean(&0x0000_0073u32.to_le_bytes());
        assert!(rv_bad.iter().any(|s| s.starts_with(".unsupported")));
    }

    #[test]
    fn v4_auto_synthesizes_bv_decide_driver_and_proves_v4_with_leanchecker() {
        use crate::runner::{MockRunner, RunOutcome, RunnerLimits};
        use cellproof_core::vacuity_ast::ContractSpec;

        let tmp = tempfile::tempdir().unwrap();
        let elf_path = tmp.path().join("attenuate.elf");
        let bytes = [
            0x48, 0x89, 0xf0, 0x48, 0xf7, 0xd7, 0x48, 0x85, 0xfe, 0xb9, 0x00, 0x00, 0x00, 0x00,
            0x48, 0x0f, 0x45, 0xc1, 0xc3,
        ];
        let elf = build_minimal_elf64_with_sym("attenuate_rights_mask", &bytes);
        std::fs::write(&elf_path, &elf).unwrap();

        let ctx = VerifyRequestContext {
            language: String::from("x86-elf-v4"),
            entry_file: elf_path,
            function_name: String::from("attenuate_rights_mask"),
            contract: ContractSpec {
                function: String::from("attenuate_rights_mask"),
                params: BTreeMap::from([
                    (String::from("parent"), String::from("u64")),
                    (String::from("req"), String::from("u64")),
                ]),
                requires_expr: String::from("parent <= 255 && req <= 255"),
                ensures_expr: String::from(
                    "((req & (~parent)) != 0 ==> result == 0) && ((req & (~parent)) == 0 ==> result == req)",
                ),
            },
            param_order: vec![String::from("parent"), String::from("req")],
            return_type: String::from("u64"),
            strict_spec: true,
            unwind: 16,
            lean_model_path: None,
            theorem_name: None,
            v4_spec_path: None,
            v4_spec_sha256: None,
            v4_proof_path: None,
            v4_auto: true,
            x86_lean_pkg_dir: None,
            binary_artifact: None,
            callee_contracts: BTreeMap::new(),
            limits: RunnerLimits::default(),
        };

        // 1. Verify synthesized Lean 4 `bv_decide` driver structure
        let (driver, thm, arch, count) = synthesize_auto_v4_lean_driver(&elf, &ctx).unwrap();
        assert_eq!(thm, "attenuate_rights_mask_v4_auto");
        assert_eq!(arch, "x86-64");
        assert_eq!(count, 6);
        assert!(driver.contains("import Std.Tactic.BVDecide"));
        assert!(driver.contains("import CellProofX86"));
        assert!(driver.contains("CellProofX86.runSysV2 extractedProg"));
        assert!(driver.contains("bv_decide"));
        assert!(driver.contains("#print axioms attenuate_rights_mask_v4_auto"));

        // 2. Full V4 adapter execution with MockRunner simulating clean `lean --trust=0` + `leanchecker`
        //    (vacuity & WeakSpec resolve offline via cellproof-qfbv-cdcl without invoking z3)
        let mock = MockRunner::new(
            ["lean", "leanchecker"],
            vec![
                // z3 vacuity -> ToolUnavailable (falls back to built-in cellproof-qfbv-cdcl)
                RunOutcome {
                    status: RunStatus::ToolUnavailable,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 0,
                },
                // lean --trust=0 driver -> clean axioms
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from(
                        "'attenuate_rights_mask_v4_auto' depends on axioms: [propext, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]\n",
                    ),
                    stderr: String::new(),
                    elapsed_ms: 12,
                },
                // lean --trust=0 -o olean driver -> Success
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 4,
                },
                // lean --print-libdir
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from("/opt/lean/lib\n"),
                    stderr: String::new(),
                    elapsed_ms: 1,
                },
                // leanchecker -> Success
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 3,
                },
            ],
        );

        let res = X86ElfLeanV4Adapter.verify(&mock, &ctx);
        assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
        assert_eq!(res.assurance_level, "V4");
        assert_eq!(res.verifier_tool, "cellproof-x86-64-lean4-auto");
    }

    fn build_minimal_elf64_arch(e_machine: u16, sym_name: &str, machine_code: &[u8]) -> Vec<u8> {
        let mut buf = build_minimal_elf64_with_sym(sym_name, machine_code);
        buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
        // Mark .text section header (index 1) with SHF_ALLOC | SHF_EXECINSTR (0x6)
        let shoff = read_u64(&buf, 40).unwrap() as usize;
        let text_sh = shoff + 64;
        buf[text_sh + 8..text_sh + 16].copy_from_slice(&6u64.to_le_bytes());
        buf
    }

    #[test]
    fn v4_auto_lifts_extended_arm64_riscv64_and_synthesizes_pair_struct_and_high_arity() {
        use crate::runner::RunnerLimits;
        use cellproof_core::vacuity_ast::ContractSpec;

        // 1. Extended AArch64 ISA lifting: MOVN, MOVK, MVN, BIC, ANDS, TST, MUL, UDIV, SDIV,
        //    LSLV, LSRV, ASRV, LSL imm, LSR imm, ASR imm, CSINC, CSINV, CSNEG, CBZ, CBNZ, RET
        let arm_insns: [u32; 17] = [
            0x9280_0020, // movn x0, #1
            0xf2a0_0040, // movk x0, #2, lsl #16
            0xaa21_03e2, // mvn x2, x1
            0x8a21_0000, // bic x0, x0, x1
            0xea01_0003, // ands x3, x0, x1
            0xea01_001f, // tst x0, x1
            0x9b01_7c00, // mul x0, x0, x1
            0x9ac1_0800, // udiv x0, x0, x1
            0x9ac1_0c00, // sdiv x0, x0, x1
            0x9ac1_2000, // lsl x0, x0, x1
            0x9ac1_2400, // lsr x0, x0, x1
            0x9ac1_2800, // asr x0, x0, x1
            0xd37d_f000, // lsl x0, x0, #3 (UBFM sf=1, immr=61, imms=60)
            0xd342_fc00, // lsr x0, x0, #2 (UBFM sf=1, immr=2, imms=63)
            0x9342_fc00, // asr x0, x0, #2 (SBFM sf=1, immr=2, imms=63)
            0x9a81_0400, // csinc x0, x0, x1, eq
            0xb400_0020, // cbz x0, +1 -> pc 17 (out of bounds unless followed by ret)
        ];
        let mut arm_bytes = Vec::new();
        for w in arm_insns {
            arm_bytes.extend_from_slice(&w.to_le_bytes());
        }
        arm_bytes.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret at pc 17
        let arm_lifted = lift_aarch64_bytes_to_lean(&arm_bytes);
        assert!(
            !arm_lifted.iter().any(|s| s.contains(".unsupported")),
            "unexpected unsupported in arm_lifted={arm_lifted:?}"
        );
        assert_eq!(arm_lifted[0], ".movn .w64 .x0 1#64");
        assert_eq!(arm_lifted[1], ".movk .w64 .x0 2#64 16");
        assert_eq!(arm_lifted[2], ".mvn .w64 .x2 .x1");
        assert_eq!(arm_lifted[3], ".bicReg .w64 .x0 .x0 .x1");
        assert_eq!(arm_lifted[4], ".andsReg .w64 .x3 .x0 .x1");
        assert_eq!(arm_lifted[5], ".tstReg .w64 .x0 .x1");
        assert_eq!(arm_lifted[6], ".mulReg .w64 .x0 .x0 .x1");
        assert_eq!(arm_lifted[7], ".udivReg .w64 .x0 .x0 .x1");
        assert_eq!(arm_lifted[8], ".sdivReg .w64 .x0 .x0 .x1");
        assert_eq!(arm_lifted[12], ".lslImm .w64 .x0 .x0 3#64");
        assert_eq!(arm_lifted[13], ".lsrImm .w64 .x0 .x0 2#64");
        assert_eq!(arm_lifted[14], ".asrImm .w64 .x0 .x0 2#64");
        assert_eq!(arm_lifted[15], ".csinc .eq .w64 .x0 .x0 .x1");
        assert_eq!(arm_lifted[16], ".cbz .w64 .x0 17");

        // 2. RISC-V AUIPC lifting with base_vaddr
        let mut rv_auipc = Vec::new();
        rv_auipc.extend_from_slice(&0x0000_1517u32.to_le_bytes()); // auipc x10, 0x1000
        rv_auipc.extend_from_slice(&0x0000_8067u32.to_le_bytes()); // ret
        let rv_lifted = lift_riscv64_bytes_to_lean_at(&rv_auipc, 0x4000);
        assert_eq!(rv_lifted, vec![".auipc .x10 20480#64", ".ret"]);

        // 3. 2-register struct parameter + 2-register struct return across SysV, AAPCS64, LP64
        let cap_contract = ContractSpec {
            function: String::from("attenuate_cap"),
            params: BTreeMap::from([
                (
                    String::from("cap"),
                    String::from("{ rights: u64, badge: u64 }"),
                ),
                (String::from("mask"), String::from("u64")),
            ]),
            requires_expr: String::from("cap.rights <= 255 && mask <= 255"),
            ensures_expr: String::from(
                "result.rights == (cap.rights & mask) && result.badge == cap.badge",
            ),
        };
        let mk_ctx = |lang: &str| VerifyRequestContext {
            language: String::from(lang),
            entry_file: std::path::PathBuf::from("dummy.elf"),
            function_name: String::from("attenuate_cap"),
            contract: cap_contract.clone(),
            param_order: vec![String::from("cap"), String::from("mask")],
            return_type: String::from("{ rights: u64, badge: u64 }"),
            strict_spec: true,
            unwind: 16,
            lean_model_path: None,
            theorem_name: None,
            v4_spec_path: None,
            v4_spec_sha256: None,
            v4_proof_path: None,
            v4_auto: true,
            x86_lean_pkg_dir: None,
            binary_artifact: None,
            callee_contracts: BTreeMap::new(),
            limits: RunnerLimits::default(),
        };

        // x86_64: mov rax, rdi; and rax, rdx; mov rdx, rsi; ret
        let x86_cap = [0x48, 0x89, 0xf8, 0x48, 0x21, 0xd0, 0x48, 0x89, 0xf2, 0xc3];
        let elf_x86 = build_minimal_elf64_arch(62, "attenuate_cap", &x86_cap);
        let (drv_x86, _, _, _) =
            synthesize_auto_v4_lean_driver(&elf_x86, &mk_ctx("x86-elf-v4")).unwrap();
        assert!(drv_x86.contains("CellProofX86.runSysVPair3 extractedProg"));
        assert!(drv_x86.contains("(cap__rights cap__badge mask : BitVec 64)"));
        assert!(drv_x86.contains("__out.2.1"));
        assert!(drv_x86.contains("__out.2.2"));

        // aarch64: and x0, x0, x2; ret (badge already in x1!)
        let mut arm_cap = Vec::new();
        arm_cap.extend_from_slice(&0x8a02_0000u32.to_le_bytes()); // and x0, x0, x2
        arm_cap.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        let elf_arm = build_minimal_elf64_arch(183, "attenuate_cap", &arm_cap);
        let (drv_arm, _, _, _) =
            synthesize_auto_v4_lean_driver(&elf_arm, &mk_ctx("arm64-v4")).unwrap();
        assert!(drv_arm.contains("CellProofArm64.runAapcsPair3 extractedProg"));

        // riscv64: and a0, a0, a2; ret (badge already in a1!)
        let mut rv_cap = Vec::new();
        rv_cap.extend_from_slice(&0x00c5_7533u32.to_le_bytes()); // and x10, x10, x12
        rv_cap.extend_from_slice(&0x0000_8067u32.to_le_bytes()); // ret
        let elf_rv = build_minimal_elf64_arch(243, "attenuate_cap", &rv_cap);
        let (drv_rv, _, _, _) =
            synthesize_auto_v4_lean_driver(&elf_rv, &mk_ctx("riscv64-elf-v4")).unwrap();
        assert!(drv_rv.contains("CellProofRiscv64.runLp64Pair3 extractedProg"));

        // 4. High arity (5-arg SysV + 6-arg AAPCS6 + bool param) and fail-closed Option<u64>
        let mut ctx5 = mk_ctx("x86-elf-v4");
        ctx5.return_type = String::from("u64");
        ctx5.param_order = vec![
            String::from("a"),
            String::from("b"),
            String::from("c"),
            String::from("d"),
            String::from("flag"),
        ];
        ctx5.contract.params = BTreeMap::from([
            (String::from("a"), String::from("u64")),
            (String::from("b"), String::from("u64")),
            (String::from("c"), String::from("u64")),
            (String::from("d"), String::from("u64")),
            (String::from("flag"), String::from("bool")),
        ]);
        ctx5.contract.requires_expr = String::from("a < 100");
        ctx5.contract.ensures_expr = String::from("flag ==> result == a");
        let (drv5, _, _, _) = synthesize_auto_v4_lean_driver(&elf_x86, &ctx5).unwrap();
        assert!(drv5.contains("CellProofX86.runSysV5 extractedProg"));
        assert!(drv5.contains("((flag == 0#64) || (flag == 1#64))"));
        assert!(drv5.contains("((flag) != 0#64)"));

        let mut ctx6 = ctx5.clone();
        ctx6.language = String::from("arm64-v4");
        ctx6.param_order.push(String::from("e"));
        ctx6.contract
            .params
            .insert(String::from("e"), String::from("u64"));
        let (drv6, _, _, _) = synthesize_auto_v4_lean_driver(&elf_arm, &ctx6).unwrap();
        assert!(drv6.contains("CellProofArm64.runAapcs6 extractedProg"));

        // Option<u64> must fail closed in V4 auto
        let mut ctx_opt = ctx5;
        ctx_opt.return_type = String::from("Option<u64>");
        let opt_err = synthesize_auto_v4_lean_driver(&elf_x86, &ctx_opt).unwrap_err();
        assert!(opt_err.contains("Option/Result"));
    }
}
