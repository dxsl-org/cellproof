// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Multi-layer Pure Safe-Rust Binary Verification (`B1` structural/hardening + `B2` automated
//! machine-code `QF_BV` / `QF_ABV` contract verification) across ELF64, PE32+, and Mach-O 64
//! for `x86_64` (`SysVAmd64` & `Win64`), `aarch64` (`Aapcs64`), and `riscv64` (`RV64IMAC` /
//! `Riscv64Lp64`).
//!
//! Features:
//! - Hash-consed `SymDag` symbolic execution (linear DAG size across diamonds/loops)
//! - Bounded loop unrolling (`MAX_LOOP_UNROLL = 16`) with sound CBMC/Kani unwinding assertions
//! - Intra-binary `CALL`/`BL`/`JAL` & tail-call inlining (`MAX_CALL_DEPTH = 4`)
//! - Symbolic stack & pointer/array memory (`QF_ABV` store-load forwarding)
//! - Dual `QF_BV` backend: `z3 -in` when installed, or built-in Pure-Rust `cellproof-qfbv-cdcl`
//!   (`V3` `binary_equiv` with zero external Z3 binary required!).

use std::collections::BTreeMap;
use std::path::Path;

use cellproof_core::binary::{
    extract_binary_function_for_arch, inspect_binary_for_arch, resolve_binary_addr_line,
    BinaryArch, BinaryFormat, BinaryInspection, CallingAbi, SecurityHardeningReport, TargetTriple,
};
use cellproof_core::receipt::{hex_encode, sha256_hex, ObligationRecord};
use cellproof_core::vacuity_ast::{
    check_contract_non_vacuous, eval_expr, parse_predicate, ContractSpec, Val,
};
use serde::{Deserialize, Serialize};

use crate::adapters::{
    AdapterStatus, AdapterVerifyResult, CalleeContractSummary, CounterexampleRecord,
    VerifierAdapter, VerifyRequestContext,
};
use crate::mutation_sanity::{check_weak_spec, WeakSpecVerdict};
use crate::runner::{CommandRunner, CommandSpec, RunStatus, RunnerLimits};
use crate::vacuity_smt::{check_non_vacuous_smt, explain_spec_witnesses};

const STACK_BASE: u64 = 0x7fff_0000_0000_0000;
const ARG_MEM_BASE: u64 = 0x7ffe_0000_0000_0000;
const RET_ADDR_SENTINEL: u64 = 0xdead_beef_cafe_0000;
const MAX_LOOP_UNROLL: u32 = 16;
const MAX_CALL_DEPTH: usize = 4;
const MAX_SYM_STEPS: usize = 2048;
const MAX_SYM_BUDGET: usize = 256;

/// Internal scratch register index on `x86_64` for decoding memory-operand ALU instructions.
const X86_TMP_REG: u8 = 16;
/// Internal scratch register index on `x86_64` for materialized RIP-relative addresses.
const X86_RIP_REG: u8 = 17;
/// Dedicated stack pointer register index on `aarch64` (`31` stays `xzr = 0`).
const ARM64_SP_REG: u8 = 32;
/// Internal scratch register index on `aarch64` for `MADD`/`MSUB` and `TBZ`/`TBNZ`.
const ARM64_TMP_REG: u8 = 33;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofNoteDto {
    pub version: u8,
    pub assurance_level: String,
    pub anticheat_passed: bool,
    pub vacuity_passed: bool,
    pub has_residuals: bool,
    pub proved_count: u16,
    pub total_count: u16,
    pub receipt_sha256: String,
    pub spec_sha256_prefix: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BinaryInspectDto {
    pub path: String,
    pub sha256: String,
    pub format: String,
    pub arch: String,
    pub abi: String,
    pub entry_point: String,
    pub sections: Vec<String>,
    pub symbol_count: usize,
    pub executable_symbols: Vec<String>,
    pub hardening: SecurityHardeningReport,
    pub proof_note: Option<ProofNoteDto>,
    pub hardening_passed: bool,
    pub target_matched: bool,
    pub symbol_found: bool,
}

#[derive(Clone, Debug, Default)]
pub struct BinaryCheckOptions {
    pub expected_target: Option<TargetTriple>,
    pub function_name: Option<String>,
    pub require_hardening: bool,
}

pub fn check_not_source_only_file(path: &Path) -> Result<(), String> {
    if let Some(ext) = path.extension().and_then(|e| e.to_str()) {
        match ext.to_ascii_lowercase().as_str() {
            "py" => {
                return Err(String::from(
                    "SourceOnlyLanguage: Python is interpreted/source-verified only; binary verification applies to Rust, Zig, C, and C++ binaries",
                ));
            }
            "ts" | "mts" | "cts" | "js" => {
                return Err(String::from(
                    "SourceOnlyLanguage: TypeScript/JS is source-verified only; binary verification applies to Rust, Zig, C, and C++ binaries",
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

pub fn inspection_to_dto(
    path: &Path,
    sha256: String,
    info: &BinaryInspection,
    opts: &BinaryCheckOptions,
) -> BinaryInspectDto {
    let target_matched = opts
        .expected_target
        .is_none_or(|t| info.format == t.expected_format() && info.arch == t.arch);
    let hardening_passed = info.hardening.nx_or_dep
        && info.hardening.pie_or_aslr
        && info.hardening.banned_imports.is_empty();
    let exec_syms: Vec<String> = info
        .symbols
        .iter()
        .filter(|s| s.is_executable)
        .map(|s| s.normalized_name.clone())
        .collect();
    let symbol_found = match opts.function_name.as_deref() {
        None | Some("") | Some("@entry") => true,
        Some(q) => info
            .symbols
            .iter()
            .any(|s| s.is_executable && cellproof_core::binary::symbol_matches(s, q)),
    };
    let proof_note = info.proof_note.as_ref().map(|n| ProofNoteDto {
        version: n.version,
        assurance_level: String::from(n.assurance_level),
        anticheat_passed: n.anticheat_passed,
        vacuity_passed: n.vacuity_passed,
        has_residuals: n.has_residuals,
        proved_count: n.proved_count,
        total_count: n.total_count,
        receipt_sha256: hex_encode(&n.receipt_sha256),
        spec_sha256_prefix: hex_encode(&n.spec_sha256_prefix),
    });

    BinaryInspectDto {
        path: path.to_string_lossy().replace('\\', "/"),
        sha256,
        format: String::from(info.format.as_str()),
        arch: String::from(info.arch.as_str()),
        abi: String::from(info.abi.as_str()),
        entry_point: format!("{:#x}", info.entry_point),
        sections: info.sections.clone(),
        symbol_count: info.symbols.len(),
        executable_symbols: exec_syms,
        hardening: info.hardening.clone(),
        proof_note,
        hardening_passed,
        target_matched,
        symbol_found,
    }
}

/// Decode and concretely simulate raw machine-code bytes for `arch`/`abi` (used by the
/// differential equivalence & soundness fuzzer to cross-check decoders against `B2` symbolic execution).
pub fn simulate_raw_machine_code(
    arch: BinaryArch,
    abi: CallingAbi,
    code: &[u8],
    args: &[u64],
) -> Result<u64, String> {
    let ops = decoders::decode_arch_ops(arch, code, 0x1000)?;
    sim::simulate_micro_ops(&ops, None, arch, abi, args)
}

/// Layer B1: Multi-format structural, ABI, symbol, hardening, and `CPRF` note verification.
pub fn verify_binary_b1(
    binary_path: &Path,
    opts: &BinaryCheckOptions,
) -> Result<(BinaryInspectDto, ObligationRecord), String> {
    check_not_source_only_file(binary_path)?;
    let bytes = std::fs::read(binary_path)
        .map_err(|e| format!("cannot read binary {}: {e}", binary_path.display()))?;
    let digest = sha256_hex(&bytes);
    let info = inspect_binary_for_arch(&bytes, opts.expected_target.map(|t| t.arch))
        .map_err(|e| e.to_string())?;
    let dto = inspection_to_dto(binary_path, digest, &info, opts);

    if !dto.target_matched {
        return Err(format!(
            "TargetMismatch: binary is {} ({}), does not match expected target {:?}",
            dto.format, dto.arch, opts.expected_target
        ));
    }
    if !dto.hardening.banned_imports.is_empty() {
        return Err(format!(
            "SecurityRefused: binary imports banned unsafe symbols: {}",
            dto.hardening.banned_imports.join(", ")
        ));
    }
    if opts.require_hardening && !dto.hardening_passed {
        return Err(format!(
            "HardeningRefused: nx_or_dep={} pie_or_aslr={} relro_or_cfg={}",
            dto.hardening.nx_or_dep, dto.hardening.pie_or_aslr, dto.hardening.relro_or_cfg
        ));
    }
    if !dto.symbol_found {
        return Err(format!(
            "SymbolNotFound: executable symbol '{}' missing from {}",
            opts.function_name.as_deref().unwrap_or(""),
            binary_path.display()
        ));
    }

    let fn_label = opts
        .function_name
        .clone()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| String::from("@binary"));
    let ob = ObligationRecord {
        detail: format!(
            "format={} arch={} abi={} nx={} pie={} relro_cfg={}",
            dto.format,
            dto.arch,
            dto.abi,
            dto.hardening.nx_or_dep,
            dto.hardening.pie_or_aslr,
            dto.hardening.relro_or_cfg
        ),
        elapsed_ms: 1,
        function: fn_label.clone(),
        kind: String::from("safety"),
        obligation_id: format!("{fn_label}::binary_b1_audit"),
        solver: String::from("cellproof-binary-b1"),
        status: String::from("Proved"),
    };
    Ok((dto, ob))
}

// ---------------------------------------------------------------------------
// Section 2: Unified MicroOp IR (x86_64, AArch64, RISC-V 64)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Cond {
    Eq,
    Ne,
    Ult,
    Uge,
    Ule,
    Ugt,
    Slt,
    Sge,
    Sle,
    Sgt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum AluKind {
    Add,
    Sub,
    Mul,
    Udiv,
    Sdiv,
    Urem,
    Srem,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    Ashr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Src {
    Reg(u8),
    Imm(u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum MicroOp {
    Nop,
    Ret,
    Mov {
        dst: u8,
        src: Src,
        w64: bool,
    },
    MovLow8 {
        dst: u8,
        src: Src,
    },
    MovLow16 {
        dst: u8,
        src: Src,
    },
    Bswap {
        dst: u8,
        w64: bool,
    },
    MulHiReg {
        dst: u8,
        lhs: u8,
        rhs: u8,
        signed: bool,
        lhs_signed_rhs_unsigned: bool,
    },
    Movk {
        dst: u8,
        imm16: u16,
        shift: u8,
        w64: bool,
    },
    Movzx8 {
        dst: u8,
        src: u8,
        w64: bool,
    },
    Movzx16 {
        dst: u8,
        src: u8,
        w64: bool,
    },
    Movsx8 {
        dst: u8,
        src: u8,
        w64: bool,
    },
    Movsx16 {
        dst: u8,
        src: u8,
        w64: bool,
    },
    Movsxd {
        dst: u8,
        src: u8,
    },
    Lea {
        dst: u8,
        base: u8,
        idx: Option<u8>,
        scale: u64,
        disp: u64,
        w64: bool,
    },
    Alu {
        kind: AluKind,
        dst: u8,
        lhs: u8,
        rhs: Src,
        w64: bool,
        set_flags: bool,
    },
    MulWide {
        src: u8,
        signed: bool,
        w64: bool,
    },
    DivMod {
        src: u8,
        signed: bool,
        w64: bool,
    },
    Not {
        dst: u8,
        src: u8,
        w64: bool,
    },
    Neg {
        dst: u8,
        src: u8,
        w64: bool,
    },
    Cmp {
        lhs: u8,
        rhs: Src,
        w64: bool,
    },
    Test {
        lhs: u8,
        rhs: Src,
        w64: bool,
    },
    Cmov {
        cond: Cond,
        dst: u8,
        src: u8,
        w64: bool,
    },
    Csel {
        cond: Cond,
        dst: u8,
        rn: u8,
        rm: u8,
        w64: bool,
        inv: bool,
        inc: bool,
        neg: bool,
    },
    Setcc {
        cond: Cond,
        dst: u8,
    },
    SetCond {
        cond: Cond,
        dst: u8,
        lhs: u8,
        rhs: Src,
    },
    Push(u8),
    Pop(u8),
    MemStore {
        base: u8,
        idx: Option<u8>,
        scale: u64,
        disp: i64,
        src: Src,
        size: u8,
    },
    MemLoad {
        dst: u8,
        base: u8,
        idx: Option<u8>,
        scale: u64,
        disp: i64,
        size: u8,
        signed: bool,
        w64: bool,
    },
    Jmp(usize),
    Jcc(Cond, usize),
    Cbz {
        reg: u8,
        target: usize,
        non_zero: bool,
        w64: bool,
    },
    Call(u64),
    TailCall(u64),
    CallIndirectGot(u64),
    TailCallIndirectGot(u64),
    JmpReg(u8),
    Trap {
        offset: usize,
        kind: &'static str,
    },
    Unsupported(usize),
}

fn read_u16(buf: &[u8], off: usize) -> Option<u16> {
    let end = off.checked_add(2)?;
    Some(u16::from_le_bytes(buf.get(off..end)?.try_into().ok()?))
}
fn read_u32(buf: &[u8], off: usize) -> Option<u32> {
    let end = off.checked_add(4)?;
    Some(u32::from_le_bytes(buf.get(off..end)?.try_into().ok()?))
}
fn read_u64(buf: &[u8], off: usize) -> Option<u64> {
    let end = off.checked_add(8)?;
    Some(u64::from_le_bytes(buf.get(off..end)?.try_into().ok()?))
}
fn sext_i8(v: i8) -> u64 {
    (v as i64) as u64
}
fn sext_i32(v: i32) -> u64 {
    (v as i64) as u64
}
fn sext_bits(val: u32, bits: u32) -> i64 {
    if bits == 0 {
        return 0;
    }
    if bits >= 32 {
        return (val as i32) as i64;
    }
    let shift = 32 - bits;
    (((val << shift) as i32) >> shift) as i64
}

fn x86_cond(nibble: u8) -> Option<Cond> {
    match nibble & 0xf {
        0x2 => Some(Cond::Ult),
        0x3 => Some(Cond::Uge),
        0x4 => Some(Cond::Eq),
        0x5 => Some(Cond::Ne),
        0x6 => Some(Cond::Ule),
        0x7 => Some(Cond::Ugt),
        0xc => Some(Cond::Slt),
        0xd => Some(Cond::Sge),
        0xe => Some(Cond::Sle),
        0xf => Some(Cond::Sgt),
        _ => None,
    }
}

fn arm64_cond(code: u8) -> Option<Cond> {
    match code & 0xf {
        0x0 => Some(Cond::Eq),
        0x1 => Some(Cond::Ne),
        0x2 => Some(Cond::Uge),
        0x3 => Some(Cond::Ult),
        0x8 => Some(Cond::Ugt),
        0x9 => Some(Cond::Ule),
        0xa => Some(Cond::Sge),
        0xb => Some(Cond::Slt),
        0xc => Some(Cond::Sgt),
        0xd => Some(Cond::Sle),
        _ => None,
    }
}

mod decoders;
mod hunt;
mod sim;
mod smt;
mod sym_dag;
#[cfg(test)]
mod tests;

pub use hunt::{hunt_binary_bytes, hunt_binary_file, BinaryHuntOptions};

use decoders::*;
use sim::*;
use smt::*;
use sym_dag::SymExecEnv;

// ---------------------------------------------------------------------------
// Section 7: Public Layer B2 Entry Point & Adapter
// ---------------------------------------------------------------------------

/// Layer B1 + B2: Inspect any ELF64 / PE32+ / Mach-O 64 binary and automatically verify the
/// extracted function machine code (`x86_64` SysV/Win64, `aarch64` AAPCS64, or `riscv64`
/// `RV64IMAC`) against `contract` using `z3 -in` or the built-in Pure-Rust `cellproof-qfbv-cdcl`
/// solver (`V3` `binary_equiv` with zero external Z3 binary required).
#[allow(clippy::too_many_arguments)]
pub fn verify_binary_b2_smt(
    runner: &dyn CommandRunner,
    binary_path: &Path,
    contract: &ContractSpec,
    param_order: &[String],
    return_type: &str,
    strict_spec: bool,
    expected_target: Option<TargetTriple>,
    limits: &RunnerLimits,
) -> AdapterVerifyResult {
    verify_binary_b2_smt_with_callees(
        runner,
        binary_path,
        contract,
        param_order,
        return_type,
        strict_spec,
        expected_target,
        limits,
        &BTreeMap::new(),
    )
}

/// Layer B1 + B2 with optional inter-procedural modular callee contract summaries.
#[allow(clippy::too_many_arguments)]
pub fn verify_binary_b2_smt_with_callees(
    runner: &dyn CommandRunner,
    binary_path: &Path,
    contract: &ContractSpec,
    param_order: &[String],
    return_type: &str,
    strict_spec: bool,
    expected_target: Option<TargetTriple>,
    limits: &RunnerLimits,
    callee_contracts: &BTreeMap<String, CalleeContractSummary>,
) -> AdapterVerifyResult {
    let b1_opts = BinaryCheckOptions {
        expected_target,
        function_name: Some(contract.function.clone()),
        require_hardening: false,
    };
    let (dto, b1_ob) = match verify_binary_b1(binary_path, &b1_opts) {
        Ok(res) => res,
        Err(err) => {
            let status = if err.starts_with("SourceOnlyLanguage:") {
                AdapterStatus::SubsetRefused
            } else if err.starts_with("SecurityRefused:") || err.starts_with("HardeningRefused:") {
                AdapterStatus::SecurityRefused
            } else {
                AdapterStatus::Failed
            };
            return AdapterVerifyResult::blocked(status, "cellproof-binary-b1", err);
        }
    };

    // Non-vacuity + WeakSpec check
    let vac = match check_non_vacuous_smt(runner, contract, limits) {
        Ok(v) if v.satisfiable => v,
        Ok(v) => {
            return AdapterVerifyResult::blocked(AdapterStatus::VacuousSpec, &v.engine, v.reason);
        }
        Err(e) => {
            return AdapterVerifyResult::blocked(AdapterStatus::VacuousSpec, "vacuity", e);
        }
    };
    let mut weak_warning = vac.weak_spec_warning.clone();
    if let Ok(wv) = check_weak_spec(runner, contract, return_type, strict_spec, limits) {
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

    let Ok(bytes) = std::fs::read(binary_path) else {
        return AdapterVerifyResult::blocked(
            AdapterStatus::Failed,
            "cellproof-binary-b2",
            "cannot read binary file",
        );
    };
    let extracted = match extract_binary_function_for_arch(
        &bytes,
        &contract.function,
        expected_target.map(|t| t.arch),
    ) {
        Ok(f) => f,
        Err(e) => {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "cellproof-binary-b2",
                e.to_string(),
            );
        }
    };

    let (ops, op_offsets) =
        match decode_arch_ops_with_offsets(extracted.arch, extracted.bytes, extracted.addr) {
            Ok(o) => o,
            Err(e) => {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::SubsetRefused,
                    "cellproof-binary-b2",
                    e,
                );
            }
        };
    if ops.is_empty() {
        return AdapterVerifyResult::blocked(
            AdapterStatus::Failed,
            "cellproof-binary-b2",
            "decoded instruction stream is empty",
        );
    }

    let problem = match lift_binary_to_dag_with_callees(
        &ops,
        &op_offsets,
        Some(&bytes),
        extracted.addr,
        extracted.arch,
        extracted.abi,
        contract,
        param_order,
        return_type,
        limits.smt_seed,
        callee_contracts,
    ) {
        Ok(p) => p,
        Err(e) => {
            return AdapterVerifyResult::blocked(
                AdapterStatus::SubsetRefused,
                "cellproof-binary-b2",
                format!("B2 binary lifting refused: {e}"),
            );
        }
    };

    let (cex_file, cex_line) = resolve_binary_addr_line(&bytes, extracted.addr)
        .map(|loc| (loc.file, loc.line.max(1) as usize))
        .unwrap_or_else(|| (dto.path.clone(), 1));

    let vac_ob = ObligationRecord {
        detail: format!("witness={:?}", vac.witness),
        elapsed_ms: 1,
        function: contract.function.clone(),
        kind: String::from("vacuity_sat"),
        obligation_id: format!("{}::vacuity_sat", contract.function),
        solver: vac.engine,
        status: String::from("Proved"),
    };

    // 1. Try external Z3 when installed and scalar SMT-LIB2 script is available
    if !problem.smt_script.is_empty() {
        let z3_out = runner.run(
            &CommandSpec::new("z3", ["-in"]).with_stdin(problem.smt_script.as_bytes().to_vec()),
            limits,
        );
        let combined = format!("{}\n{}", z3_out.stdout, z3_out.stderr)
            .trim()
            .to_string();

        if z3_out.status == RunStatus::Timeout || z3_out.status == RunStatus::Cancelled {
            return AdapterVerifyResult::blocked(AdapterStatus::Timeout, "z3-qfbv", combined);
        }

        if z3_out.status != RunStatus::ToolUnavailable {
            let first = z3_out.stdout.lines().next().unwrap_or("").trim();
            if first == "unsat" {
                return AdapterVerifyResult {
                    status: AdapterStatus::Proved,
                    assurance_level: String::from("V3"),
                    obligations: vec![
                        vac_ob,
                        b1_ob,
                        ObligationRecord {
                            detail: format!(
                                "proved {} ({}, {}) over {} decoded instructions via QF_BV",
                                extracted.raw_name,
                                extracted.format.as_str(),
                                extracted.abi.as_str(),
                                ops.len()
                            ),
                            elapsed_ms: z3_out.elapsed_ms,
                            function: contract.function.clone(),
                            kind: String::from("binary_equiv"),
                            obligation_id: format!("{}::binary_qfbv", contract.function),
                            solver: String::from("z3-qfbv"),
                            status: String::from("Proved"),
                        },
                    ],
                    counterexamples: Vec::new(),
                    subset_findings: Vec::new(),
                    verifier_tool: String::from("cellproof-binary-b2"),
                    verifier_version: String::from("z3-qfbv"),
                    artifact_path: Some(dto.path),
                    artifact_sha256: Some(dto.sha256),
                    raw_output: combined,
                    weak_spec_warning: weak_warning,
                };
            }
            if first == "sat" {
                let inputs = parse_z3_bv_model(&z3_out.stdout, &problem.ordered_params);
                return AdapterVerifyResult {
                    status: AdapterStatus::Counterexample,
                    assurance_level: String::from("V0"),
                    obligations: vec![
                        vac_ob,
                        b1_ob,
                        ObligationRecord {
                            detail: format!("QF_BV refuted binary postcondition: inputs={inputs:?}"),
                            elapsed_ms: z3_out.elapsed_ms,
                            function: contract.function.clone(),
                            kind: String::from("binary_equiv"),
                            obligation_id: format!("{}::binary_qfbv", contract.function),
                            solver: String::from("z3-qfbv"),
                            status: String::from("Counterexample"),
                        },
                    ],
                    counterexamples: vec![CounterexampleRecord {
                        function: contract.function.clone(),
                        file: cex_file.clone(),
                        line: cex_line,
                        property_violated: format!(
                            "Compiled binary {} ({}) violates ensures `{}` (or loop unwinding bound)",
                            extracted.raw_name,
                            extracted.abi.as_str(),
                            contract.ensures_expr
                        ),
                        inputs,
                        trace_summary: combined.clone(),
                    }],
                    subset_findings: Vec::new(),
                    verifier_tool: String::from("cellproof-binary-b2"),
                    verifier_version: String::from("z3-qfbv"),
                    artifact_path: Some(dto.path),
                    artifact_sha256: Some(dto.sha256),
                    raw_output: combined,
                    weak_spec_warning: weak_warning,
                };
            }
        }
    }

    // 2. Built-in Pure-Rust QF_BV Bit-Blaster + CDCL SAT Solver (Zero-Z3, full V3 proof!)
    match solve_lifted_with_builtin_qfbv(&problem, contract, return_type, limits) {
        BuiltinSolveResult::Proved {
            elapsed_ms,
            rup_clauses,
            rup_derived,
        } => {
            return AdapterVerifyResult {
                status: AdapterStatus::Proved,
                assurance_level: String::from("V3"),
                obligations: vec![
                    vac_ob,
                    b1_ob,
                    ObligationRecord {
                        detail: format!(
                            "proved {} ({}, {}) over {} decoded instructions via built-in QF_BV CDCL (rup_checked=true, clauses={rup_clauses}, derived={rup_derived})",
                            extracted.raw_name,
                            extracted.format.as_str(),
                            extracted.abi.as_str(),
                            ops.len()
                        ),
                        elapsed_ms,
                        function: contract.function.clone(),
                        kind: String::from("binary_equiv"),
                        obligation_id: format!("{}::binary_qfbv", contract.function),
                        solver: String::from("cellproof-qfbv-cdcl+rup"),
                        status: String::from("Proved"),
                    },
                ],
                counterexamples: Vec::new(),
                subset_findings: Vec::new(),
                verifier_tool: String::from("cellproof-binary-b2"),
                verifier_version: String::from("cellproof-qfbv-cdcl"),
                artifact_path: Some(dto.path),
                artifact_sha256: Some(dto.sha256),
                raw_output: format!(
                    "PROVED V3 via built-in Pure-Rust QF_BV CDCL + RUP ({} ops, {} clauses, {} derived, {} ms)",
                    ops.len(),
                    rup_clauses,
                    rup_derived,
                    elapsed_ms
                ),
                weak_spec_warning: weak_warning,
            };
        }
        BuiltinSolveResult::Counterexample {
            inputs,
            elapsed_ms,
            trap_addr,
            trap_detail,
        } => {
            let (hit_file, hit_line) = trap_addr
                .and_then(|a| resolve_binary_addr_line(&bytes, a))
                .map(|loc| (loc.file, loc.line.max(1) as usize))
                .unwrap_or_else(|| (cex_file.clone(), cex_line));
            let violated_msg = if let Some(ref td) = trap_detail {
                format!(
                    "Compiled binary {} ({}) triggered {td}",
                    extracted.raw_name,
                    extracted.abi.as_str()
                )
            } else {
                format!(
                    "Compiled binary {} ({}) violates ensures `{}` (or loop unwinding bound)",
                    extracted.raw_name,
                    extracted.abi.as_str(),
                    contract.ensures_expr
                )
            };
            return AdapterVerifyResult {
                status: AdapterStatus::Counterexample,
                assurance_level: String::from("V0"),
                obligations: vec![
                    vac_ob,
                    b1_ob,
                    ObligationRecord {
                        detail: format!(
                            "built-in QF_BV CDCL refuted binary postcondition: inputs={inputs:?}"
                        ),
                        elapsed_ms,
                        function: contract.function.clone(),
                        kind: String::from("binary_equiv"),
                        obligation_id: format!("{}::binary_qfbv", contract.function),
                        solver: String::from("cellproof-qfbv-cdcl"),
                        status: String::from("Counterexample"),
                    },
                ],
                counterexamples: vec![CounterexampleRecord {
                    function: contract.function.clone(),
                    file: hit_file,
                    line: hit_line,
                    property_violated: violated_msg,
                    inputs: inputs.clone(),
                    trace_summary: format!("cellproof-qfbv-cdcl counterexample: {inputs:?}"),
                }],
                subset_findings: Vec::new(),
                verifier_tool: String::from("cellproof-binary-b2"),
                verifier_version: String::from("cellproof-qfbv-cdcl"),
                artifact_path: Some(dto.path),
                artifact_sha256: Some(dto.sha256),
                raw_output: format!("COUNTEREXAMPLE found by cellproof-qfbv-cdcl: {inputs:?}"),
                weak_spec_warning: weak_warning,
            };
        }
        BuiltinSolveResult::Unknown => {}
    }

    // 3. Final fallback only if both Z3 and built-in CDCL returned Unknown: concrete ISA simulation
    let ens_ast = match parse_predicate(&contract.ensures_expr) {
        Ok(a) => a,
        Err(e) => {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "isa-boundary-sim",
                format!("malformed ensures: {e}"),
            );
        }
    };
    let mut witnesses = explain_spec_witnesses(runner, contract, 6, limits).unwrap_or_default();
    if witnesses.is_empty() {
        if let Ok(v) = check_contract_non_vacuous(contract) {
            if let Some(w) = v.witness {
                witnesses.push(w);
            }
        }
    }
    let ret_signed = is_signed_ty(return_type);
    let ret_bool = matches!(
        return_type.trim().to_ascii_lowercase().as_str(),
        "bool" | "boolean"
    );
    let mut checked = 0usize;
    for w in &witnesses {
        let mut arg_vals = Vec::with_capacity(problem.ordered_params.len());
        let mut all_int = true;
        for p in &problem.ordered_params {
            match w.get(p) {
                Some(Val::Int(i)) => arg_vals.push(*i as i64 as u64),
                Some(Val::Bool(b)) => arg_vals.push(u64::from(*b)),
                _ => {
                    all_int = false;
                    break;
                }
            }
        }
        if !all_int {
            continue;
        }
        let sim_ret = match simulate_micro_ops(
            &ops,
            Some(&bytes),
            extracted.arch,
            extracted.abi,
            &arg_vals,
        ) {
            Ok(v) => v,
            Err(e) => {
                return AdapterVerifyResult::blocked(AdapterStatus::Failed, "isa-boundary-sim", e);
            }
        };
        let mut eval_env = w.clone();
        let ret_val = if ret_bool {
            Val::Bool((sim_ret & 0xff) != 0)
        } else if ret_signed {
            Val::Int(sim_ret as i64 as i128)
        } else {
            Val::Int(sim_ret as i128)
        };
        eval_env.insert(String::from("result"), ret_val.clone());
        match eval_expr(&ens_ast, &eval_env) {
            Ok(Val::Bool(true)) => checked += 1,
            Ok(Val::Bool(false)) => {
                let inputs: BTreeMap<String, String> = w
                    .iter()
                    .map(|(k, v)| (k.clone(), v.display_value()))
                    .collect();
                return AdapterVerifyResult {
                    status: AdapterStatus::Counterexample,
                    assurance_level: String::from("V0"),
                    obligations: vec![
                        vac_ob,
                        b1_ob,
                        ObligationRecord {
                            detail: format!(
                                "ISA boundary simulation refuted ensures: inputs={inputs:?}, actual_result={}",
                                ret_val.display_value()
                            ),
                            elapsed_ms: 1,
                            function: contract.function.clone(),
                            kind: String::from("binary_equiv"),
                            obligation_id: format!("{}::binary_isa_sim", contract.function),
                            solver: String::from("isa-boundary-sim"),
                            status: String::from("Counterexample"),
                        },
                    ],
                    counterexamples: vec![CounterexampleRecord {
                        function: contract.function.clone(),
                        file: cex_file.clone(),
                        line: cex_line,
                        property_violated: format!(
                            "Compiled binary {} returned {} violating ensures `{}`",
                            extracted.raw_name,
                            ret_val.display_value(),
                            contract.ensures_expr
                        ),
                        inputs,
                        trace_summary: format!("actual_result={}", ret_val.display_value()),
                    }],
                    subset_findings: Vec::new(),
                    verifier_tool: String::from("cellproof-binary-b2"),
                    verifier_version: String::from("isa-boundary-sim"),
                    artifact_path: Some(dto.path),
                    artifact_sha256: Some(dto.sha256),
                    raw_output: String::from("counterexample found by offline ISA simulator"),
                    weak_spec_warning: weak_warning,
                };
            }
            Err(e) => {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::Failed,
                    "isa-boundary-sim",
                    format!("ensures evaluation failed: {e}"),
                );
            }
            _ => {}
        }
    }

    AdapterVerifyResult::blocked(
        AdapterStatus::Timeout,
        "cellproof-binary-b2",
        format!(
            "QF_BV solvers returned Unknown after checking {checked} concrete witnesses on {} decoded {} ({}) instructions (refusing unsound V1 Proved fallback)",
            ops.len(),
            extracted.arch.as_str(),
            extracted.abi.as_str()
        ),
    )
}

pub struct BinarySmtAdapter;

impl VerifierAdapter for BinarySmtAdapter {
    fn name(&self) -> &'static str {
        "binary-b1-b2-smt"
    }

    fn supports_language(&self, lang: &str) -> bool {
        matches!(
            lang.to_ascii_lowercase().as_str(),
            "binary" | "bin" | "pe64" | "macho64" | "elf64-b2"
        )
    }

    fn verify(
        &self,
        runner: &dyn CommandRunner,
        ctx: &VerifyRequestContext,
    ) -> AdapterVerifyResult {
        verify_binary_b2_smt_with_callees(
            runner,
            &ctx.entry_file,
            &ctx.contract,
            &ctx.param_order,
            &ctx.return_type,
            ctx.strict_spec,
            None,
            &ctx.limits,
            &ctx.callee_contracts,
        )
    }
}

/// Detect whether `format` is supported for binary inspection.
pub fn format_label(fmt: BinaryFormat) -> &'static str {
    fmt.as_str()
}
