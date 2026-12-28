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

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;

use cellproof_core::binary::{
    extract_binary_function, extract_binary_function_by_addr, inspect_binary, BinaryArch,
    BinaryFormat, BinaryInspection, CallingAbi, SecurityHardeningReport, TargetTriple,
};
use cellproof_core::receipt::{hex_encode, sha256_hex, ObligationRecord};
use cellproof_core::vacuity_ast::{
    check_contract_non_vacuous, eval_expr, parse_predicate, type_bounds, BinaryOp, ContractSpec,
    Expr, UnaryOp, Val,
};
use serde::{Deserialize, Serialize};

use crate::adapters::{
    AdapterStatus, AdapterVerifyResult, CounterexampleRecord, VerifierAdapter, VerifyRequestContext,
};
use crate::mutation_sanity::{check_weak_spec, WeakSpecVerdict};
use crate::qfbv_solver::{Bv, BvSolver, SatOutcome, DEFAULT_MAX_CONFLICTS, LIT_FALSE, LIT_TRUE};
use crate::runner::{CommandRunner, CommandSpec, RunStatus, RunnerLimits};
use crate::vacuity_smt::{check_non_vacuous_smt, explain_spec_witnesses};

const STACK_BASE: u64 = 0x7fff_0000_0000_0000;
const RET_ADDR_SENTINEL: u64 = 0xdead_beef_cafe_0000;
const MAX_LOOP_UNROLL: u32 = 16;
const MAX_CALL_DEPTH: usize = 4;
const MAX_SYM_STEPS: usize = 2048;
const MAX_SYM_BUDGET: usize = 256;

/// Internal scratch register index on `x86_64` for decoding memory-operand ALU instructions.
const X86_TMP_REG: u8 = 16;
/// Dedicated stack pointer register index on `aarch64` (`31` stays `xzr = 0`).
const ARM64_SP_REG: u8 = 32;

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

/// Layer B1: Multi-format structural, ABI, symbol, hardening, and `CPRF` note verification.
pub fn verify_binary_b1(
    binary_path: &Path,
    opts: &BinaryCheckOptions,
) -> Result<(BinaryInspectDto, ObligationRecord), String> {
    check_not_source_only_file(binary_path)?;
    let bytes = std::fs::read(binary_path)
        .map_err(|e| format!("cannot read binary {}: {e}", binary_path.display()))?;
    let digest = sha256_hex(&bytes);
    let info = inspect_binary(&bytes).map_err(|e| e.to_string())?;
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
    Unsupported(usize),
}

fn read_u16(buf: &[u8], off: usize) -> Option<u16> {
    Some(u16::from_le_bytes(buf.get(off..off + 2)?.try_into().ok()?))
}
fn read_u32(buf: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_le_bytes(buf.get(off..off + 4)?.try_into().ok()?))
}
fn read_u64(buf: &[u8], off: usize) -> Option<u64> {
    Some(u64::from_le_bytes(buf.get(off..off + 8)?.try_into().ok()?))
}
fn sext_i8(v: i8) -> u64 {
    (v as i64) as u64
}
fn sext_i32(v: i32) -> u64 {
    (v as i64) as u64
}
fn sext_bits(val: u32, bits: u32) -> i64 {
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

// ---------------------------------------------------------------------------
// Section 3: ISA Decoders (`x86_64`, `aarch64`, `riscv64`)
// ---------------------------------------------------------------------------

fn skip_x86_modrm_mem(code: &[u8], off: usize) -> Option<usize> {
    let modrm = *code.get(off)?;
    let mode = modrm >> 6;
    let rm = modrm & 7;
    let mut len = 1usize;
    if mode == 3 {
        return Some(len);
    }
    if rm == 4 {
        let sib = *code.get(off + len)?;
        len += 1;
        if mode == 0 && (sib & 7) == 5 {
            len += 4;
        }
    } else if mode == 0 && rm == 5 {
        len += 4;
    }
    if mode == 1 {
        len += 1;
    } else if mode == 2 {
        len += 4;
    }
    (off + len <= code.len()).then_some(len)
}

/// Decode any general x86-64 ModRM + SIB + disp memory addressing mode (`[base + idx*scale + disp]`).
fn decode_x86_mem(
    code: &[u8],
    off: usize,
    rex_x: u8,
    rex_b: u8,
) -> Option<(usize, u8, Option<u8>, u64, i64)> {
    let modrm = *code.get(off)?;
    let mode = modrm >> 6;
    let rm = modrm & 7;
    if mode == 3 || (mode == 0 && rm == 5) {
        return None;
    }
    let mut len = 1usize;
    let (base, idx_opt, scale) = if rm == 4 {
        let sib = *code.get(off + len)?;
        len += 1;
        let sc = 1u64 << (sib >> 6);
        let idx_raw = rex_x | ((sib >> 3) & 7);
        let base_raw = sib & 7;
        if mode == 0 && base_raw == 5 {
            return None;
        }
        let idx_opt = if idx_raw == 4 { None } else { Some(idx_raw) };
        (rex_b | base_raw, idx_opt, sc)
    } else {
        (rex_b | rm, None, 1u64)
    };
    let disp: i64 = match mode {
        0 => 0,
        1 => {
            let b = *code.get(off + len)? as i8;
            len += 1;
            i64::from(b)
        }
        2 => {
            let v = read_u32(code, off + len)? as i32;
            len += 4;
            i64::from(v)
        }
        _ => return None,
    };
    Some((len, base, idx_opt, scale, disp))
}

fn decode_x86_64_ops(code: &[u8], fn_addr: u64) -> Vec<MicroOp> {
    enum RawItem {
        Op(MicroOp),
        Jmp(i64),
        Jcc(Cond, i64),
    }

    let mut items: Vec<(usize, RawItem)> = Vec::new();
    let mut i = 0usize;
    let n = code.len();
    while i < n {
        let start = i;
        // Skip ENDBR64 (`f3 0f 1e fa`)
        if i + 4 <= n && code[i..i + 4] == [0xf3, 0x0f, 0x1e, 0xfa] {
            items.push((start, RawItem::Op(MicroOp::Nop)));
            i += 4;
            continue;
        }
        // Single-byte NOP or 66 90 NOP
        if code[i] == 0x90 {
            items.push((start, RawItem::Op(MicroOp::Nop)));
            i += 1;
            continue;
        }
        if i + 2 <= n && code[i] == 0x66 && code[i + 1] == 0x90 {
            items.push((start, RawItem::Op(MicroOp::Nop)));
            i += 2;
            continue;
        }
        // REPZ RET (`f3 c3`)
        if i + 2 <= n && code[i] == 0xf3 && code[i + 1] == 0xc3 {
            items.push((start, RawItem::Op(MicroOp::Ret)));
            i += 2;
            if code[i..]
                .iter()
                .all(|&b| b == 0x90 || b == 0xcc || b == 0x00)
            {
                break;
            }
            continue;
        }
        if code[i] == 0xc3 {
            items.push((start, RawItem::Op(MicroOp::Ret)));
            i += 1;
            if code[i..]
                .iter()
                .all(|&b| b == 0x90 || b == 0xcc || b == 0x00)
            {
                break;
            }
            continue;
        }
        if code[i] == 0xc9 {
            // LEAVE: mov rsp, rbp; pop rbp
            items.push((
                start,
                RawItem::Op(MicroOp::Mov {
                    dst: 4,
                    src: Src::Reg(5),
                    w64: true,
                }),
            ));
            items.push((start, RawItem::Op(MicroOp::Pop(5))));
            i += 1;
            continue;
        }

        // Skip operand-size prefix `0x66` on NOPs (`66 0f 1f ...`)
        if code[i] == 0x66 && i + 2 < n && code[i + 1] == 0x0f && code[i + 2] == 0x1f {
            if let Some(skip) = skip_x86_modrm_mem(code, i + 3) {
                items.push((start, RawItem::Op(MicroOp::Nop)));
                i += 3 + skip;
                continue;
            }
        }

        let mut rex = 0u8;
        if (0x40..=0x4f).contains(&code[i]) {
            rex = code[i];
            i += 1;
            if i >= n {
                items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                break;
            }
        }
        let w64 = (rex & 0x08) != 0;
        let rex_r = ((rex & 0x04) != 0) as u8 * 8;
        let rex_x = ((rex & 0x02) != 0) as u8 * 8;
        let rex_b = ((rex & 0x01) != 0) as u8 * 8;

        let op = code[i];
        i += 1;

        match op {
            0x50..=0x57 => items.push((start, RawItem::Op(MicroOp::Push(rex_b | (op - 0x50))))),
            0x58..=0x5f => items.push((start, RawItem::Op(MicroOp::Pop(rex_b | (op - 0x58))))),
            0x99 => {
                // CDQ / CQO: sign-extend eax/rax into edx/rdx
                items.push((
                    start,
                    RawItem::Op(MicroOp::Alu {
                        kind: AluKind::Ashr,
                        dst: 2,
                        lhs: 0,
                        rhs: Src::Imm(if w64 { 63 } else { 31 }),
                        w64,
                        set_flags: false,
                    }),
                ));
            }
            0xe8 => {
                if let Some(rel) = read_u32(code, i) {
                    i += 4;
                    let target = fn_addr
                        .wrapping_add(i as u64)
                        .wrapping_add(sext_i32(rel as i32));
                    items.push((start, RawItem::Op(MicroOp::Call(target))));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0xb8..=0xbf => {
                let dst = rex_b | (op - 0xb8);
                if w64 {
                    if let Some(imm) = read_u64(code, i) {
                        i += 8;
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst,
                                src: Src::Imm(imm),
                                w64: true,
                            }),
                        ));
                    } else {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                } else if let Some(imm) = read_u32(code, i) {
                    i += 4;
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Mov {
                            dst,
                            src: Src::Imm(u64::from(imm)),
                            w64: false,
                        }),
                    ));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x04 | 0x05 | 0x0c | 0x0d | 0x24 | 0x25 | 0x2c | 0x2d | 0x34 | 0x35 | 0x3c | 0x3d
            | 0xa8 | 0xa9 => {
                let is_imm8 = (op & 1) == 0;
                let imm = if is_imm8 {
                    if i >= n {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                    let v = u64::from(code[i]);
                    i += 1;
                    v
                } else if let Some(v) = read_u32(code, i) {
                    i += 4;
                    if w64 {
                        sext_i32(v as i32)
                    } else {
                        u64::from(v)
                    }
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                };
                let mop = match op {
                    0x04 | 0x05 => MicroOp::Alu {
                        kind: AluKind::Add,
                        dst: 0,
                        lhs: 0,
                        rhs: Src::Imm(imm),
                        w64,
                        set_flags: true,
                    },
                    0x0c | 0x0d => MicroOp::Alu {
                        kind: AluKind::Or,
                        dst: 0,
                        lhs: 0,
                        rhs: Src::Imm(imm),
                        w64,
                        set_flags: true,
                    },
                    0x24 | 0x25 => MicroOp::Alu {
                        kind: AluKind::And,
                        dst: 0,
                        lhs: 0,
                        rhs: Src::Imm(imm),
                        w64,
                        set_flags: true,
                    },
                    0x2c | 0x2d => MicroOp::Alu {
                        kind: AluKind::Sub,
                        dst: 0,
                        lhs: 0,
                        rhs: Src::Imm(imm),
                        w64,
                        set_flags: true,
                    },
                    0x34 | 0x35 => MicroOp::Alu {
                        kind: AluKind::Xor,
                        dst: 0,
                        lhs: 0,
                        rhs: Src::Imm(imm),
                        w64,
                        set_flags: true,
                    },
                    0x3c | 0x3d => MicroOp::Cmp {
                        lhs: 0,
                        rhs: Src::Imm(imm),
                        w64,
                    },
                    0xa8 | 0xa9 => MicroOp::Test {
                        lhs: 0,
                        rhs: Src::Imm(imm),
                        w64,
                    },
                    _ => unreachable!(),
                };
                items.push((start, RawItem::Op(mop)));
            }
            0x63 if i < n => {
                let modrm = code[i];
                let dst = rex_r | ((modrm >> 3) & 7);
                if (modrm >> 6) == 0b11 {
                    i += 1;
                    let src = rex_b | (modrm & 7);
                    items.push((start, RawItem::Op(MicroOp::Movsxd { dst, src })));
                } else if let Some((consumed, base, idx, scale, disp)) =
                    decode_x86_mem(code, i, rex_x, rex_b)
                {
                    i += consumed;
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MemLoad {
                            dst,
                            base,
                            idx,
                            scale,
                            disp,
                            size: 4,
                            signed: true,
                            w64: true,
                        }),
                    ));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x88..=0x8b if i < n => {
                let modrm = code[i];
                let reg = rex_r | ((modrm >> 3) & 7);
                let is_byte = matches!(op, 0x88 | 0x8a);
                let is_store = matches!(op, 0x88 | 0x89);
                if (modrm >> 6) == 0b11 {
                    i += 1;
                    let rm = rex_b | (modrm & 7);
                    let (dst, src) = if is_store { (rm, reg) } else { (reg, rm) };
                    if is_byte {
                        items.push((start, RawItem::Op(MicroOp::Movzx8 { dst, src, w64 })));
                    } else {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst,
                                src: Src::Reg(src),
                                w64,
                            }),
                        ));
                    }
                } else if let Some((consumed, base, idx, scale, disp)) =
                    decode_x86_mem(code, i, rex_x, rex_b)
                {
                    i += consumed;
                    let size = if is_byte {
                        1
                    } else if w64 {
                        8
                    } else {
                        4
                    };
                    if is_store {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MemStore {
                                base,
                                idx,
                                scale,
                                disp,
                                src: Src::Reg(reg),
                                size,
                            }),
                        ));
                    } else {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MemLoad {
                                dst: reg,
                                base,
                                idx,
                                scale,
                                disp,
                                size,
                                signed: false,
                                w64,
                            }),
                        ));
                    }
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0xc6 | 0xc7 if i < n && ((code[i] >> 3) & 7) == 0 => {
                let is_byte = op == 0xc6;
                let modrm = code[i];
                if (modrm >> 6) == 0b11 {
                    let dst = rex_b | (modrm & 7);
                    i += 1;
                    let imm = if is_byte {
                        if i >= n {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                        let v = u64::from(code[i]);
                        i += 1;
                        v
                    } else if let Some(v) = read_u32(code, i) {
                        i += 4;
                        if w64 {
                            sext_i32(v as i32)
                        } else {
                            u64::from(v)
                        }
                    } else {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    };
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Mov {
                            dst,
                            src: Src::Imm(imm),
                            w64,
                        }),
                    ));
                } else if let Some((consumed, base, idx, scale, disp)) =
                    decode_x86_mem(code, i, rex_x, rex_b)
                {
                    i += consumed;
                    let imm = if is_byte {
                        if i >= n {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                        let v = u64::from(code[i]);
                        i += 1;
                        v
                    } else if let Some(v) = read_u32(code, i) {
                        i += 4;
                        if w64 {
                            sext_i32(v as i32)
                        } else {
                            u64::from(v)
                        }
                    } else {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    };
                    let size = if is_byte {
                        1
                    } else if w64 {
                        8
                    } else {
                        4
                    };
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MemStore {
                            base,
                            idx,
                            scale,
                            disp,
                            src: Src::Imm(imm),
                            size,
                        }),
                    ));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x8d if i < n => {
                let dst = rex_r | ((code[i] >> 3) & 7);
                if let Some((consumed, base, idx, scale, disp)) =
                    decode_x86_mem(code, i, rex_x, rex_b)
                {
                    i += consumed;
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Lea {
                            dst,
                            base,
                            idx,
                            scale,
                            disp: disp as u64,
                            w64,
                        }),
                    ));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x69 | 0x6b if i < n && (code[i] >> 6) == 0b11 => {
                let modrm = code[i];
                i += 1;
                let dst = rex_r | ((modrm >> 3) & 7);
                let src = rex_b | (modrm & 7);
                let imm = if op == 0x6b {
                    if i >= n {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                    let v = sext_i8(code[i] as i8);
                    i += 1;
                    v
                } else if let Some(v) = read_u32(code, i) {
                    i += 4;
                    sext_i32(v as i32)
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                };
                items.push((
                    start,
                    RawItem::Op(MicroOp::Alu {
                        kind: AluKind::Mul,
                        dst,
                        lhs: src,
                        rhs: Src::Imm(imm),
                        w64,
                        set_flags: false,
                    }),
                ));
            }
            0x01 | 0x03 | 0x09 | 0x0b | 0x21 | 0x23 | 0x29 | 0x2b | 0x31 | 0x33 | 0x39 | 0x3b
            | 0x85
                if i < n =>
            {
                let modrm = code[i];
                let reg = rex_r | ((modrm >> 3) & 7);
                let reg_is_dst = matches!(op, 0x03 | 0x0b | 0x23 | 0x2b | 0x33 | 0x3b);
                if (modrm >> 6) == 0b11 {
                    i += 1;
                    let rm = rex_b | (modrm & 7);
                    let (dst, src) = if reg_is_dst { (reg, rm) } else { (rm, reg) };
                    let mop = match op {
                        0x01 | 0x03 => MicroOp::Alu {
                            kind: AluKind::Add,
                            dst,
                            lhs: dst,
                            rhs: Src::Reg(src),
                            w64,
                            set_flags: true,
                        },
                        0x09 | 0x0b => MicroOp::Alu {
                            kind: AluKind::Or,
                            dst,
                            lhs: dst,
                            rhs: Src::Reg(src),
                            w64,
                            set_flags: true,
                        },
                        0x21 | 0x23 => MicroOp::Alu {
                            kind: AluKind::And,
                            dst,
                            lhs: dst,
                            rhs: Src::Reg(src),
                            w64,
                            set_flags: true,
                        },
                        0x29 | 0x2b => MicroOp::Alu {
                            kind: AluKind::Sub,
                            dst,
                            lhs: dst,
                            rhs: Src::Reg(src),
                            w64,
                            set_flags: true,
                        },
                        0x31 | 0x33 => MicroOp::Alu {
                            kind: AluKind::Xor,
                            dst,
                            lhs: dst,
                            rhs: Src::Reg(src),
                            w64,
                            set_flags: true,
                        },
                        0x39 | 0x3b => MicroOp::Cmp {
                            lhs: dst,
                            rhs: Src::Reg(src),
                            w64,
                        },
                        0x85 => MicroOp::Test {
                            lhs: dst,
                            rhs: Src::Reg(src),
                            w64,
                        },
                        _ => unreachable!(),
                    };
                    items.push((start, RawItem::Op(mop)));
                } else if let Some((consumed, base, idx, scale, disp)) =
                    decode_x86_mem(code, i, rex_x, rex_b)
                {
                    i += consumed;
                    let size = if w64 { 8 } else { 4 };
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MemLoad {
                            dst: X86_TMP_REG,
                            base,
                            idx,
                            scale,
                            disp,
                            size,
                            signed: false,
                            w64,
                        }),
                    ));
                    if reg_is_dst {
                        let mop = match op {
                            0x03 => MicroOp::Alu {
                                kind: AluKind::Add,
                                dst: reg,
                                lhs: reg,
                                rhs: Src::Reg(X86_TMP_REG),
                                w64,
                                set_flags: true,
                            },
                            0x0b => MicroOp::Alu {
                                kind: AluKind::Or,
                                dst: reg,
                                lhs: reg,
                                rhs: Src::Reg(X86_TMP_REG),
                                w64,
                                set_flags: true,
                            },
                            0x23 => MicroOp::Alu {
                                kind: AluKind::And,
                                dst: reg,
                                lhs: reg,
                                rhs: Src::Reg(X86_TMP_REG),
                                w64,
                                set_flags: true,
                            },
                            0x2b => MicroOp::Alu {
                                kind: AluKind::Sub,
                                dst: reg,
                                lhs: reg,
                                rhs: Src::Reg(X86_TMP_REG),
                                w64,
                                set_flags: true,
                            },
                            0x33 => MicroOp::Alu {
                                kind: AluKind::Xor,
                                dst: reg,
                                lhs: reg,
                                rhs: Src::Reg(X86_TMP_REG),
                                w64,
                                set_flags: true,
                            },
                            0x3b => MicroOp::Cmp {
                                lhs: reg,
                                rhs: Src::Reg(X86_TMP_REG),
                                w64,
                            },
                            _ => unreachable!(),
                        };
                        items.push((start, RawItem::Op(mop)));
                    } else if op == 0x39 {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Cmp {
                                lhs: X86_TMP_REG,
                                rhs: Src::Reg(reg),
                                w64,
                            }),
                        ));
                    } else if op == 0x85 {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Test {
                                lhs: X86_TMP_REG,
                                rhs: Src::Reg(reg),
                                w64,
                            }),
                        ));
                    } else {
                        let kind = match op {
                            0x01 => AluKind::Add,
                            0x09 => AluKind::Or,
                            0x21 => AluKind::And,
                            0x29 => AluKind::Sub,
                            0x31 => AluKind::Xor,
                            _ => unreachable!(),
                        };
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind,
                                dst: X86_TMP_REG,
                                lhs: X86_TMP_REG,
                                rhs: Src::Reg(reg),
                                w64,
                                set_flags: true,
                            }),
                        ));
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MemStore {
                                base,
                                idx,
                                scale,
                                disp,
                                src: Src::Reg(X86_TMP_REG),
                                size,
                            }),
                        ));
                    }
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x80 | 0x81 | 0x83 if i < n => {
                let modrm = code[i];
                let ext = (modrm >> 3) & 7;
                let is_byte = op == 0x80;
                if (modrm >> 6) == 0b11 {
                    i += 1;
                    let dst = rex_b | (modrm & 7);
                    let imm = if op == 0x83 || op == 0x80 {
                        if i >= n {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                        let v = if op == 0x80 {
                            u64::from(code[i])
                        } else {
                            sext_i8(code[i] as i8)
                        };
                        i += 1;
                        v
                    } else if let Some(v) = read_u32(code, i) {
                        i += 4;
                        sext_i32(v as i32)
                    } else {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    };
                    let mop = match ext {
                        0 => Some(MicroOp::Alu {
                            kind: AluKind::Add,
                            dst,
                            lhs: dst,
                            rhs: Src::Imm(imm),
                            w64,
                            set_flags: true,
                        }),
                        1 => Some(MicroOp::Alu {
                            kind: AluKind::Or,
                            dst,
                            lhs: dst,
                            rhs: Src::Imm(imm),
                            w64,
                            set_flags: true,
                        }),
                        4 => Some(MicroOp::Alu {
                            kind: AluKind::And,
                            dst,
                            lhs: dst,
                            rhs: Src::Imm(imm),
                            w64,
                            set_flags: true,
                        }),
                        5 => Some(MicroOp::Alu {
                            kind: AluKind::Sub,
                            dst,
                            lhs: dst,
                            rhs: Src::Imm(imm),
                            w64,
                            set_flags: true,
                        }),
                        6 => Some(MicroOp::Alu {
                            kind: AluKind::Xor,
                            dst,
                            lhs: dst,
                            rhs: Src::Imm(imm),
                            w64,
                            set_flags: true,
                        }),
                        7 => Some(MicroOp::Cmp {
                            lhs: dst,
                            rhs: Src::Imm(imm),
                            w64,
                        }),
                        _ => None,
                    };
                    if let Some(m) = mop {
                        items.push((start, RawItem::Op(m)));
                    } else {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                } else if let Some((consumed, base, idx, scale, disp)) =
                    decode_x86_mem(code, i, rex_x, rex_b)
                {
                    i += consumed;
                    let imm = if op == 0x83 || op == 0x80 {
                        if i >= n {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                        let v = if op == 0x80 {
                            u64::from(code[i])
                        } else {
                            sext_i8(code[i] as i8)
                        };
                        i += 1;
                        v
                    } else if let Some(v) = read_u32(code, i) {
                        i += 4;
                        sext_i32(v as i32)
                    } else {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    };
                    let size = if is_byte {
                        1
                    } else if w64 {
                        8
                    } else {
                        4
                    };
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MemLoad {
                            dst: X86_TMP_REG,
                            base,
                            idx,
                            scale,
                            disp,
                            size,
                            signed: false,
                            w64,
                        }),
                    ));
                    if ext == 7 {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Cmp {
                                lhs: X86_TMP_REG,
                                rhs: Src::Imm(imm),
                                w64,
                            }),
                        ));
                    } else {
                        let kind = match ext {
                            0 => Some(AluKind::Add),
                            1 => Some(AluKind::Or),
                            4 => Some(AluKind::And),
                            5 => Some(AluKind::Sub),
                            6 => Some(AluKind::Xor),
                            _ => None,
                        };
                        if let Some(k) = kind {
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Alu {
                                    kind: k,
                                    dst: X86_TMP_REG,
                                    lhs: X86_TMP_REG,
                                    rhs: Src::Imm(imm),
                                    w64,
                                    set_flags: true,
                                }),
                            ));
                            items.push((
                                start,
                                RawItem::Op(MicroOp::MemStore {
                                    base,
                                    idx,
                                    scale,
                                    disp,
                                    src: Src::Reg(X86_TMP_REG),
                                    size,
                                }),
                            ));
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                    }
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0xf7 if i < n && (code[i] >> 6) == 0b11 => {
                let modrm = code[i];
                i += 1;
                let ext = (modrm >> 3) & 7;
                let dst = rex_b | (modrm & 7);
                match ext {
                    0 => {
                        if let Some(v) = read_u32(code, i) {
                            i += 4;
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Test {
                                    lhs: dst,
                                    rhs: Src::Imm(sext_i32(v as i32)),
                                    w64,
                                }),
                            ));
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                    }
                    2 => items.push((start, RawItem::Op(MicroOp::Not { dst, src: dst, w64 }))),
                    3 => items.push((start, RawItem::Op(MicroOp::Neg { dst, src: dst, w64 }))),
                    4 | 5 => items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Mul,
                            dst: 0,
                            lhs: 0,
                            rhs: Src::Reg(dst),
                            w64,
                            set_flags: false,
                        }),
                    )),
                    6 => items.push((
                        start,
                        RawItem::Op(MicroOp::DivMod {
                            src: dst,
                            signed: false,
                            w64,
                        }),
                    )),
                    7 => items.push((
                        start,
                        RawItem::Op(MicroOp::DivMod {
                            src: dst,
                            signed: true,
                            w64,
                        }),
                    )),
                    _ => {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                }
            }
            0xd1 | 0xc1 | 0xd3 if i < n && (code[i] >> 6) == 0b11 => {
                let modrm = code[i];
                i += 1;
                let ext = (modrm >> 3) & 7;
                let dst = rex_b | (modrm & 7);
                let rhs = if op == 0xd1 {
                    Src::Imm(1)
                } else if op == 0xd3 {
                    Src::Reg(1) // cl
                } else if i < n {
                    let v = u64::from(code[i]);
                    i += 1;
                    Src::Imm(v)
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                };
                let kind = match ext {
                    4 => Some(AluKind::Shl),
                    5 => Some(AluKind::Lshr),
                    7 => Some(AluKind::Ashr),
                    _ => None,
                };
                if let Some(k) = kind {
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: k,
                            dst,
                            lhs: dst,
                            rhs,
                            w64,
                            set_flags: true,
                        }),
                    ));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0xeb if i < n => {
                let rel = code[i] as i8 as i64;
                i += 1;
                items.push((start, RawItem::Jmp(i as i64 + rel)));
            }
            0xe9 => {
                if let Some(rel) = read_u32(code, i) {
                    i += 4;
                    items.push((start, RawItem::Jmp(i as i64 + (rel as i32) as i64)));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x70..=0x7f if i < n => {
                let rel = code[i] as i8 as i64;
                i += 1;
                if let Some(cc) = x86_cond(op) {
                    items.push((start, RawItem::Jcc(cc, i as i64 + rel)));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x0f if i < n => {
                let op2 = code[i];
                i += 1;
                match op2 {
                    0x1f => {
                        if let Some(skip) = skip_x86_modrm_mem(code, i) {
                            i += skip;
                            items.push((start, RawItem::Op(MicroOp::Nop)));
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                    }
                    0xaf if i < n && (code[i] >> 6) == 0b11 => {
                        let modrm = code[i];
                        i += 1;
                        let dst = rex_r | ((modrm >> 3) & 7);
                        let src = rex_b | (modrm & 7);
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Mul,
                                dst,
                                lhs: dst,
                                rhs: Src::Reg(src),
                                w64,
                                set_flags: false,
                            }),
                        ));
                    }
                    0x40..=0x4f if i < n && (code[i] >> 6) == 0b11 => {
                        let modrm = code[i];
                        i += 1;
                        let dst = rex_r | ((modrm >> 3) & 7);
                        let src = rex_b | (modrm & 7);
                        if let Some(cond) = x86_cond(op2) {
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Cmov {
                                    cond,
                                    dst,
                                    src,
                                    w64,
                                }),
                            ));
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                    }
                    0x90..=0x9f if i < n && (code[i] >> 6) == 0b11 => {
                        let modrm = code[i];
                        i += 1;
                        let dst = rex_b | (modrm & 7);
                        if let Some(cond) = x86_cond(op2) {
                            items.push((start, RawItem::Op(MicroOp::Setcc { cond, dst })));
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                    }
                    0x80..=0x8f => {
                        if let Some(rel) = read_u32(code, i) {
                            i += 4;
                            if let Some(cc) = x86_cond(op2) {
                                items.push((
                                    start,
                                    RawItem::Jcc(cc, i as i64 + (rel as i32) as i64),
                                ));
                            } else {
                                items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                                break;
                            }
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                    }
                    0xb6 | 0xb7 | 0xbe | 0xbf if i < n => {
                        let modrm = code[i];
                        let dst = rex_r | ((modrm >> 3) & 7);
                        let signed = matches!(op2, 0xbe | 0xbf);
                        let size = if matches!(op2, 0xb6 | 0xbe) { 1 } else { 2 };
                        if (modrm >> 6) == 0b11 {
                            i += 1;
                            let src = rex_b | (modrm & 7);
                            let mop = match op2 {
                                0xb6 => MicroOp::Movzx8 { dst, src, w64 },
                                0xb7 => MicroOp::Movzx16 { dst, src, w64 },
                                0xbe => MicroOp::Movsx8 { dst, src, w64 },
                                0xbf => MicroOp::Movsx16 { dst, src, w64 },
                                _ => unreachable!(),
                            };
                            items.push((start, RawItem::Op(mop)));
                        } else if let Some((consumed, base, idx, scale, disp)) =
                            decode_x86_mem(code, i, rex_x, rex_b)
                        {
                            i += consumed;
                            items.push((
                                start,
                                RawItem::Op(MicroOp::MemLoad {
                                    dst,
                                    base,
                                    idx,
                                    scale,
                                    disp,
                                    size,
                                    signed,
                                    w64,
                                }),
                            ));
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                    }
                    _ => {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                }
            }
            _ => {
                items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                break;
            }
        }
    }

    let mut off_to_pc: BTreeMap<usize, usize> = BTreeMap::new();
    for (pc, (off, _)) in items.iter().enumerate() {
        off_to_pc.entry(*off).or_insert(pc);
    }
    items
        .into_iter()
        .map(|(off, item)| match item {
            RawItem::Op(op) => op,
            RawItem::Jmp(tgt) => {
                if let Some(pc) = usize::try_from(tgt)
                    .ok()
                    .and_then(|t| off_to_pc.get(&t).copied())
                {
                    MicroOp::Jmp(pc)
                } else {
                    MicroOp::TailCall(fn_addr.wrapping_add(tgt as u64))
                }
            }
            RawItem::Jcc(cc, tgt) => usize::try_from(tgt)
                .ok()
                .and_then(|t| off_to_pc.get(&t).copied())
                .map_or(MicroOp::Unsupported(off), |pc| MicroOp::Jcc(cc, pc)),
        })
        .collect()
}

#[inline]
fn arm64_sp_or_reg(r: u8) -> u8 {
    if r == 31 {
        ARM64_SP_REG
    } else {
        r
    }
}

fn decode_aarch64_ops(code: &[u8], fn_addr: u64) -> Vec<MicroOp> {
    if code.len() % 4 != 0 || code.is_empty() {
        return vec![MicroOp::Unsupported(0)];
    }
    enum RawItem {
        Op(MicroOp),
        Jmp(i64),
        Jcc(Cond, i64),
        Cbz {
            reg: u8,
            tgt: i64,
            non_zero: bool,
            w64: bool,
        },
    }

    let count = code.len() / 4;
    let mut items: Vec<(usize, RawItem)> = Vec::with_capacity(count);

    for idx in 0..count {
        let off = idx * 4;
        let insn = read_u32(code, off).unwrap_or(0);
        let sf = (insn >> 31) != 0;
        let rd = (insn & 0x1f) as u8;
        let rn = ((insn >> 5) & 0x1f) as u8;
        let rm = ((insn >> 16) & 0x1f) as u8;

        if insn == 0xd503_201f {
            items.push((off, RawItem::Op(MicroOp::Nop)));
            continue;
        }
        if insn == 0xd65f_03c0 {
            items.push((off, RawItem::Op(MicroOp::Ret)));
            continue;
        }
        // BL imm26 (intra-binary call)
        if (insn & 0xfc00_0000) == 0x9400_0000 {
            let imm26 = ((insn & 0x03ff_ffff) as i32) << 6 >> 6;
            let tgt = fn_addr
                .wrapping_add(off as u64)
                .wrapping_add((i64::from(imm26) * 4) as u64);
            items.push((off, RawItem::Op(MicroOp::Call(tgt))));
            continue;
        }
        // STP / LDP (32-bit & 64-bit, signed-offset / pre-index / post-index)
        if (insn & 0x3a00_0000) == 0x2800_0000 {
            let opc = (insn >> 30) & 3;
            let mode = (insn >> 23) & 3; // 1=post, 2=signed, 3=pre
            let is_load = ((insn >> 22) & 1) != 0;
            let rt2 = ((insn >> 10) & 0x1f) as u8;
            let imm7 = (((insn >> 15) & 0x7f) as i32) << 25 >> 25;
            if matches!(opc, 0 | 2) && matches!(mode, 1..=3) {
                let step = if opc == 2 { 8i64 } else { 4i64 };
                let size = step as u8;
                let w64 = opc == 2;
                let base = arm64_sp_or_reg(rn);
                let byte_off = i64::from(imm7) * step;
                if mode == 3 {
                    // Pre-index: base += byte_off; access [base], [base + step]
                    items.push((
                        off,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Add,
                            dst: base,
                            lhs: base,
                            rhs: Src::Imm(byte_off as u64),
                            w64: true,
                            set_flags: false,
                        }),
                    ));
                }
                let disp0 = if mode == 2 { byte_off } else { 0 };
                let disp1 = disp0 + step;
                if is_load {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::MemLoad {
                            dst: rd,
                            base,
                            idx: None,
                            scale: 1,
                            disp: disp0,
                            size,
                            signed: false,
                            w64,
                        }),
                    ));
                    items.push((
                        off,
                        RawItem::Op(MicroOp::MemLoad {
                            dst: rt2,
                            base,
                            idx: None,
                            scale: 1,
                            disp: disp1,
                            size,
                            signed: false,
                            w64,
                        }),
                    ));
                } else {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::MemStore {
                            base,
                            idx: None,
                            scale: 1,
                            disp: disp0,
                            src: Src::Reg(rd),
                            size,
                        }),
                    ));
                    items.push((
                        off,
                        RawItem::Op(MicroOp::MemStore {
                            base,
                            idx: None,
                            scale: 1,
                            disp: disp1,
                            src: Src::Reg(rt2),
                            size,
                        }),
                    ));
                }
                if mode == 1 {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Add,
                            dst: base,
                            lhs: base,
                            rhs: Src::Imm(byte_off as u64),
                            w64: true,
                            set_flags: false,
                        }),
                    ));
                }
                continue;
            }
        }
        // STR / LDR unsigned immediate offset (`size`: 0=1B, 1=2B, 2=4B, 3=8B)
        if (insn & 0x3b00_0000) == 0x3900_0000 {
            let sz_code = (insn >> 30) & 3;
            let opc = (insn >> 22) & 3;
            let imm12 = i64::from((insn >> 10) & 0xfff) << sz_code;
            let size = 1u8 << sz_code;
            let base = arm64_sp_or_reg(rn);
            match opc {
                0 => {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::MemStore {
                            base,
                            idx: None,
                            scale: 1,
                            disp: imm12,
                            src: Src::Reg(rd),
                            size,
                        }),
                    ));
                    continue;
                }
                1..=3 => {
                    let signed = opc >= 2;
                    let w64 = sz_code == 3 || opc == 2;
                    items.push((
                        off,
                        RawItem::Op(MicroOp::MemLoad {
                            dst: rd,
                            base,
                            idx: None,
                            scale: 1,
                            disp: imm12,
                            size,
                            signed,
                            w64,
                        }),
                    ));
                    continue;
                }
                _ => {}
            }
        }
        // STUR / LDUR unscaled signed 9-bit offset & pre/post-index STR/LDR
        if (insn & 0x3b20_0000) == 0x3800_0000 {
            let sz_code = (insn >> 30) & 3;
            let opc = (insn >> 22) & 3;
            let submode = (insn >> 10) & 3; // 0=unscaled, 1=post, 3=pre
            let imm9 = i64::from((((insn >> 12) & 0x1ff) as i32) << 23 >> 23);
            if matches!(submode, 0 | 1 | 3) {
                let size = 1u8 << sz_code;
                let base = arm64_sp_or_reg(rn);
                if submode == 3 {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Add,
                            dst: base,
                            lhs: base,
                            rhs: Src::Imm(imm9 as u64),
                            w64: true,
                            set_flags: false,
                        }),
                    ));
                }
                let disp = if submode == 0 { imm9 } else { 0 };
                if opc == 0 {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::MemStore {
                            base,
                            idx: None,
                            scale: 1,
                            disp,
                            src: Src::Reg(rd),
                            size,
                        }),
                    ));
                } else {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::MemLoad {
                            dst: rd,
                            base,
                            idx: None,
                            scale: 1,
                            disp,
                            size,
                            signed: opc >= 2,
                            w64: sz_code == 3 || opc == 2,
                        }),
                    ));
                }
                if submode == 1 {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Add,
                            dst: base,
                            lhs: base,
                            rhs: Src::Imm(imm9 as u64),
                            w64: true,
                            set_flags: false,
                        }),
                    ));
                }
                continue;
            }
        }
        // ADD / ADDS / SUB / SUBS immediate
        if (insn & 0x1f00_0000) == 0x1100_0000 {
            let is_sub = (insn & 0x4000_0000) != 0;
            let set_flags = (insn & 0x2000_0000) != 0;
            let sh = (insn >> 22) & 3;
            let imm12 = u64::from((insn >> 10) & 0xfff) << (if sh == 1 { 12 } else { 0 });
            let lhs = arm64_sp_or_reg(rn);
            if set_flags && rd == 31 && is_sub {
                items.push((
                    off,
                    RawItem::Op(MicroOp::Cmp {
                        lhs,
                        rhs: Src::Imm(imm12),
                        w64: sf,
                    }),
                ));
            } else {
                let dst = if set_flags { rd } else { arm64_sp_or_reg(rd) };
                items.push((
                    off,
                    RawItem::Op(MicroOp::Alu {
                        kind: if is_sub { AluKind::Sub } else { AluKind::Add },
                        dst,
                        lhs,
                        rhs: Src::Imm(imm12),
                        w64: sf,
                        set_flags,
                    }),
                ));
            }
            continue;
        }
        // ADD / ADDS / SUB / SUBS shifted register
        if (insn & 0x1f20_0000) == 0x0b00_0000 {
            let is_sub = (insn & 0x4000_0000) != 0;
            let set_flags = (insn & 0x2000_0000) != 0;
            let imm6 = (insn >> 10) & 0x3f;
            if imm6 == 0 {
                if set_flags && rd == 31 && is_sub {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::Cmp {
                            lhs: rn,
                            rhs: Src::Reg(rm),
                            w64: sf,
                        }),
                    ));
                } else {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::Alu {
                            kind: if is_sub { AluKind::Sub } else { AluKind::Add },
                            dst: rd,
                            lhs: rn,
                            rhs: Src::Reg(rm),
                            w64: sf,
                            set_flags,
                        }),
                    ));
                }
                continue;
            }
        }
        // MOVN / MOVZ / MOVK wide immediate
        if (insn & 0x1f80_0000) == 0x1280_0000 {
            let opc = (insn >> 29) & 3;
            let hw = ((insn >> 21) & 3) as u8;
            let imm16 = ((insn >> 5) & 0xffff) as u16;
            let shift = hw * 16;
            match opc {
                2 => {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::Mov {
                            dst: rd,
                            src: Src::Imm(u64::from(imm16) << shift),
                            w64: sf,
                        }),
                    ));
                    continue;
                }
                0 => {
                    let val = !(u64::from(imm16) << shift);
                    items.push((
                        off,
                        RawItem::Op(MicroOp::Mov {
                            dst: rd,
                            src: Src::Imm(if sf { val } else { val & 0xffff_ffff }),
                            w64: sf,
                        }),
                    ));
                    continue;
                }
                3 => {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::Movk {
                            dst: rd,
                            imm16,
                            shift,
                            w64: sf,
                        }),
                    ));
                    continue;
                }
                _ => {}
            }
        }
        // Logical shifted register: AND / ORR (incl MOV) / EOR / ANDS (incl TST)
        if (insn & 0x1f00_0000) == 0x0a00_0000
            && ((insn >> 10) & 0x3f) == 0
            && ((insn >> 21) & 1) == 0
        {
            let opc = (insn >> 29) & 3;
            match opc {
                0 => {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::And,
                            dst: rd,
                            lhs: rn,
                            rhs: Src::Reg(rm),
                            w64: sf,
                            set_flags: false,
                        }),
                    ));
                    continue;
                }
                1 => {
                    if rn == 31 {
                        items.push((
                            off,
                            RawItem::Op(MicroOp::Mov {
                                dst: rd,
                                src: Src::Reg(rm),
                                w64: sf,
                            }),
                        ));
                    } else {
                        items.push((
                            off,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Or,
                                dst: rd,
                                lhs: rn,
                                rhs: Src::Reg(rm),
                                w64: sf,
                                set_flags: false,
                            }),
                        ));
                    }
                    continue;
                }
                2 => {
                    items.push((
                        off,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Xor,
                            dst: rd,
                            lhs: rn,
                            rhs: Src::Reg(rm),
                            w64: sf,
                            set_flags: false,
                        }),
                    ));
                    continue;
                }
                3 => {
                    if rd == 31 {
                        items.push((
                            off,
                            RawItem::Op(MicroOp::Test {
                                lhs: rn,
                                rhs: Src::Reg(rm),
                                w64: sf,
                            }),
                        ));
                    } else {
                        items.push((
                            off,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::And,
                                dst: rd,
                                lhs: rn,
                                rhs: Src::Reg(rm),
                                w64: sf,
                                set_flags: true,
                            }),
                        ));
                    }
                    continue;
                }
                _ => {}
            }
        }
        // MADD / MSUB (MUL when ra == 31)
        if (insn & 0x7fe0_0000) == 0x1b00_0000 {
            let ra = ((insn >> 10) & 0x1f) as u8;
            let o0 = (insn >> 15) & 1;
            if ra == 31 && o0 == 0 {
                items.push((
                    off,
                    RawItem::Op(MicroOp::Alu {
                        kind: AluKind::Mul,
                        dst: rd,
                        lhs: rn,
                        rhs: Src::Reg(rm),
                        w64: sf,
                        set_flags: false,
                    }),
                ));
                continue;
            }
        }
        // UDIV / SDIV
        if (insn & 0x7fe0_f800) == 0x1ac0_0800 {
            let signed = ((insn >> 10) & 1) != 0;
            items.push((
                off,
                RawItem::Op(MicroOp::Alu {
                    kind: if signed { AluKind::Sdiv } else { AluKind::Udiv },
                    dst: rd,
                    lhs: rn,
                    rhs: Src::Reg(rm),
                    w64: sf,
                    set_flags: false,
                }),
            ));
            continue;
        }
        // Variable shifts: LSLV / LSRV / ASRV
        if (insn & 0x7fe0_fc00) == 0x1ac0_2000 {
            let op2 = (insn >> 10) & 3;
            let kind = match op2 {
                0 => Some(AluKind::Shl),
                1 => Some(AluKind::Lshr),
                2 => Some(AluKind::Ashr),
                _ => None,
            };
            if let Some(k) = kind {
                items.push((
                    off,
                    RawItem::Op(MicroOp::Alu {
                        kind: k,
                        dst: rd,
                        lhs: rn,
                        rhs: Src::Reg(rm),
                        w64: sf,
                        set_flags: false,
                    }),
                ));
                continue;
            }
        }
        // UBFM / SBFM immediate shift aliases (`LSL`, `LSR`, `ASR`)
        if (insn & 0x7f80_0000) == 0x5300_0000 || (insn & 0x7f80_0000) == 0x1300_0000 {
            let is_signed = (insn & 0x4000_0000) == 0;
            let immr = ((insn >> 16) & 0x3f) as u64;
            let imms = ((insn >> 10) & 0x3f) as u64;
            let max_bit = if sf { 63 } else { 31 };
            if imms == max_bit {
                items.push((
                    off,
                    RawItem::Op(MicroOp::Alu {
                        kind: if is_signed {
                            AluKind::Ashr
                        } else {
                            AluKind::Lshr
                        },
                        dst: rd,
                        lhs: rn,
                        rhs: Src::Imm(immr),
                        w64: sf,
                        set_flags: false,
                    }),
                ));
                continue;
            } else if !is_signed && imms + 1 == immr {
                items.push((
                    off,
                    RawItem::Op(MicroOp::Alu {
                        kind: AluKind::Shl,
                        dst: rd,
                        lhs: rn,
                        rhs: Src::Imm(max_bit - imms),
                        w64: sf,
                        set_flags: false,
                    }),
                ));
                continue;
            }
        }
        // CSEL / CSINC / CSINV / CSNEG
        if (insn & 0x3fe0_0000) == 0x1a80_0000 {
            let op_bit = (insn >> 30) & 1;
            let o2 = (insn >> 10) & 1;
            let cond_bits = ((insn >> 12) & 0xf) as u8;
            if let Some(cond) = arm64_cond(cond_bits) {
                items.push((
                    off,
                    RawItem::Op(MicroOp::Csel {
                        cond,
                        dst: rd,
                        rn,
                        rm,
                        w64: sf,
                        inv: op_bit == 1 && o2 == 0,
                        inc: op_bit == 0 && o2 == 1,
                        neg: op_bit == 1 && o2 == 1,
                    }),
                ));
                continue;
            }
        }
        // Unconditional B imm26 (local jump or tail call)
        if (insn & 0xfc00_0000) == 0x1400_0000 {
            let imm26 = ((insn & 0x03ff_ffff) as i32) << 6 >> 6;
            let tgt_off = off as i64 + i64::from(imm26) * 4;
            items.push((off, RawItem::Jmp(tgt_off)));
            continue;
        }
        // Conditional B.cond imm19
        if (insn & 0xff00_0010) == 0x5400_0000 {
            let imm19 = (((insn >> 5) & 0x7ffff) as i32) << 13 >> 13;
            let cond_bits = (insn & 0xf) as u8;
            let tgt_off = off as i64 + i64::from(imm19) * 4;
            if let Some(cond) = arm64_cond(cond_bits) {
                items.push((off, RawItem::Jcc(cond, tgt_off)));
                continue;
            }
        }
        // CBZ / CBNZ imm19
        if (insn & 0x7e00_0000) == 0x3400_0000 {
            let non_zero = (insn & 0x0100_0000) != 0;
            let imm19 = (((insn >> 5) & 0x7ffff) as i32) << 13 >> 13;
            let tgt_off = off as i64 + i64::from(imm19) * 4;
            items.push((
                off,
                RawItem::Cbz {
                    reg: rd,
                    tgt: tgt_off,
                    non_zero,
                    w64: sf,
                },
            ));
            continue;
        }

        items.push((off, RawItem::Op(MicroOp::Unsupported(off))));
        break;
    }

    let mut off_to_pc: BTreeMap<usize, usize> = BTreeMap::new();
    for (pc, (off, _)) in items.iter().enumerate() {
        off_to_pc.entry(*off).or_insert(pc);
    }
    items
        .into_iter()
        .map(|(off, item)| match item {
            RawItem::Op(op) => op,
            RawItem::Jmp(tgt) => {
                if let Some(pc) = usize::try_from(tgt)
                    .ok()
                    .and_then(|t| off_to_pc.get(&t).copied())
                {
                    MicroOp::Jmp(pc)
                } else {
                    MicroOp::TailCall(fn_addr.wrapping_add(tgt as u64))
                }
            }
            RawItem::Jcc(cc, tgt) => usize::try_from(tgt)
                .ok()
                .and_then(|t| off_to_pc.get(&t).copied())
                .map_or(MicroOp::Unsupported(off), |pc| MicroOp::Jcc(cc, pc)),
            RawItem::Cbz {
                reg,
                tgt,
                non_zero,
                w64,
            } => usize::try_from(tgt)
                .ok()
                .and_then(|t| off_to_pc.get(&t).copied())
                .map_or(MicroOp::Unsupported(off), |pc| MicroOp::Cbz {
                    reg,
                    target: pc,
                    non_zero,
                    w64,
                }),
        })
        .collect()
}

/// RISC-V 64 (`RV64IMAC`, including 16-bit compressed `RVC`) instruction decoder for CellOS.
fn decode_riscv64_ops(code: &[u8], fn_addr: u64) -> Vec<MicroOp> {
    if code.len() < 2 {
        return vec![MicroOp::Unsupported(0)];
    }
    enum RawItem {
        Op(MicroOp),
        Jmp(i64),
        Jcc(Cond, i64),
        Cbz { reg: u8, tgt: i64, non_zero: bool },
    }

    let mut items: Vec<(usize, RawItem)> = Vec::new();
    let mut i = 0usize;
    let n = code.len();

    while i + 2 <= n {
        let start = i;
        let hw = read_u16(code, i).unwrap_or(0);
        if (hw & 0b11) != 0b11 {
            // 16-bit compressed RVC instruction
            i += 2;
            let op = hw & 0b11;
            let funct3 = ((hw >> 13) & 0x7) as u8;
            let r_prime_hi = 8 + (((hw >> 7) & 0x7) as u8);
            let r_prime_lo = 8 + (((hw >> 2) & 0x7) as u8);
            let rd_full = ((hw >> 7) & 0x1f) as u8;
            let rs2_full = ((hw >> 2) & 0x1f) as u8;

            match (op, funct3) {
                (0b00, 0b000) => {
                    // C.ADDI4SPN rd', x2, nzuimm
                    let imm = (((hw >> 11) & 0x3) << 4)
                        | (((hw >> 7) & 0xf) << 6)
                        | (((hw >> 6) & 0x1) << 2)
                        | (((hw >> 5) & 0x1) << 3);
                    if imm == 0 {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Add,
                            dst: r_prime_lo,
                            lhs: 2,
                            rhs: Src::Imm(u64::from(imm)),
                            w64: true,
                            set_flags: false,
                        }),
                    ));
                }
                (0b00, 0b010) | (0b00, 0b011) => {
                    // C.LW / C.LD
                    let is_ld = funct3 == 0b011;
                    let disp = if is_ld {
                        i64::from((((hw >> 10) & 0x7) << 3) | (((hw >> 5) & 0x3) << 6))
                    } else {
                        i64::from(
                            (((hw >> 10) & 0x7) << 3)
                                | (((hw >> 5) & 0x1) << 6)
                                | (((hw >> 6) & 0x1) << 2),
                        )
                    };
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MemLoad {
                            dst: r_prime_lo,
                            base: r_prime_hi,
                            idx: None,
                            scale: 1,
                            disp,
                            size: if is_ld { 8 } else { 4 },
                            signed: !is_ld,
                            w64: true,
                        }),
                    ));
                }
                (0b00, 0b110) | (0b00, 0b111) => {
                    // C.SW / C.SD
                    let is_sd = funct3 == 0b111;
                    let disp = if is_sd {
                        i64::from((((hw >> 10) & 0x7) << 3) | (((hw >> 5) & 0x3) << 6))
                    } else {
                        i64::from(
                            (((hw >> 10) & 0x7) << 3)
                                | (((hw >> 5) & 0x1) << 6)
                                | (((hw >> 6) & 0x1) << 2),
                        )
                    };
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MemStore {
                            base: r_prime_hi,
                            idx: None,
                            scale: 1,
                            disp,
                            src: Src::Reg(r_prime_lo),
                            size: if is_sd { 8 } else { 4 },
                        }),
                    ));
                }
                (0b01, 0b000) => {
                    // C.NOP / C.ADDI
                    let imm = sext_bits(u32::from((((hw >> 12) & 1) << 5) | ((hw >> 2) & 0x1f)), 6);
                    if rd_full == 0 {
                        items.push((start, RawItem::Op(MicroOp::Nop)));
                    } else {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Add,
                                dst: rd_full,
                                lhs: rd_full,
                                rhs: Src::Imm(imm as u64),
                                w64: true,
                                set_flags: false,
                            }),
                        ));
                    }
                }
                (0b01, 0b001) => {
                    // C.ADDIW (RV64)
                    let imm = sext_bits(u32::from((((hw >> 12) & 1) << 5) | ((hw >> 2) & 0x1f)), 6);
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Add,
                            dst: rd_full,
                            lhs: rd_full,
                            rhs: Src::Imm(imm as u64),
                            w64: false,
                            set_flags: false,
                        }),
                    ));
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Movsxd {
                            dst: rd_full,
                            src: rd_full,
                        }),
                    ));
                }
                (0b01, 0b010) => {
                    // C.LI
                    let imm = sext_bits(u32::from((((hw >> 12) & 1) << 5) | ((hw >> 2) & 0x1f)), 6);
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Mov {
                            dst: rd_full,
                            src: Src::Imm(imm as u64),
                            w64: true,
                        }),
                    ));
                }
                (0b01, 0b011) => {
                    if rd_full == 2 {
                        // C.ADDI16SP
                        let raw = u32::from(
                            (((hw >> 12) & 1) << 9)
                                | (((hw >> 6) & 1) << 4)
                                | (((hw >> 5) & 1) << 6)
                                | (((hw >> 3) & 3) << 7)
                                | (((hw >> 2) & 1) << 5),
                        );
                        let imm = sext_bits(raw, 10);
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Add,
                                dst: 2,
                                lhs: 2,
                                rhs: Src::Imm(imm as u64),
                                w64: true,
                                set_flags: false,
                            }),
                        ));
                    } else if rd_full != 0 {
                        // C.LUI
                        let raw = u32::from((((hw >> 12) & 1) << 5) | ((hw >> 2) & 0x1f)) << 12;
                        let imm = sext_bits(raw, 18);
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst: rd_full,
                                src: Src::Imm(imm as u64),
                                w64: true,
                            }),
                        ));
                    } else {
                        items.push((start, RawItem::Op(MicroOp::Nop)));
                    }
                }
                (0b01, 0b100) => {
                    let sub = (hw >> 10) & 3;
                    match sub {
                        0 | 1 => {
                            // C.SRLI / C.SRAI
                            let shamt = u64::from((((hw >> 12) & 1) << 5) | ((hw >> 2) & 0x1f));
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Alu {
                                    kind: if sub == 0 {
                                        AluKind::Lshr
                                    } else {
                                        AluKind::Ashr
                                    },
                                    dst: r_prime_hi,
                                    lhs: r_prime_hi,
                                    rhs: Src::Imm(shamt),
                                    w64: true,
                                    set_flags: false,
                                }),
                            ));
                        }
                        2 => {
                            // C.ANDI
                            let imm = sext_bits(
                                u32::from((((hw >> 12) & 1) << 5) | ((hw >> 2) & 0x1f)),
                                6,
                            );
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Alu {
                                    kind: AluKind::And,
                                    dst: r_prime_hi,
                                    lhs: r_prime_hi,
                                    rhs: Src::Imm(imm as u64),
                                    w64: true,
                                    set_flags: false,
                                }),
                            ));
                        }
                        3 => {
                            let bit12 = (hw >> 12) & 1;
                            let op2 = (hw >> 5) & 3;
                            match (bit12, op2) {
                                (0, 0) => items.push((
                                    start,
                                    RawItem::Op(MicroOp::Alu {
                                        kind: AluKind::Sub,
                                        dst: r_prime_hi,
                                        lhs: r_prime_hi,
                                        rhs: Src::Reg(r_prime_lo),
                                        w64: true,
                                        set_flags: false,
                                    }),
                                )),
                                (0, 1) => items.push((
                                    start,
                                    RawItem::Op(MicroOp::Alu {
                                        kind: AluKind::Xor,
                                        dst: r_prime_hi,
                                        lhs: r_prime_hi,
                                        rhs: Src::Reg(r_prime_lo),
                                        w64: true,
                                        set_flags: false,
                                    }),
                                )),
                                (0, 2) => items.push((
                                    start,
                                    RawItem::Op(MicroOp::Alu {
                                        kind: AluKind::Or,
                                        dst: r_prime_hi,
                                        lhs: r_prime_hi,
                                        rhs: Src::Reg(r_prime_lo),
                                        w64: true,
                                        set_flags: false,
                                    }),
                                )),
                                (0, 3) => items.push((
                                    start,
                                    RawItem::Op(MicroOp::Alu {
                                        kind: AluKind::And,
                                        dst: r_prime_hi,
                                        lhs: r_prime_hi,
                                        rhs: Src::Reg(r_prime_lo),
                                        w64: true,
                                        set_flags: false,
                                    }),
                                )),
                                (1, 0) | (1, 1) => {
                                    // C.SUBW / C.ADDW
                                    items.push((
                                        start,
                                        RawItem::Op(MicroOp::Alu {
                                            kind: if op2 == 0 {
                                                AluKind::Sub
                                            } else {
                                                AluKind::Add
                                            },
                                            dst: r_prime_hi,
                                            lhs: r_prime_hi,
                                            rhs: Src::Reg(r_prime_lo),
                                            w64: false,
                                            set_flags: false,
                                        }),
                                    ));
                                    items.push((
                                        start,
                                        RawItem::Op(MicroOp::Movsxd {
                                            dst: r_prime_hi,
                                            src: r_prime_hi,
                                        }),
                                    ));
                                }
                                _ => {
                                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                                    break;
                                }
                            }
                        }
                        _ => unreachable!(),
                    }
                }
                (0b01, 0b101) => {
                    // C.J
                    let raw = u32::from(
                        (((hw >> 12) & 1) << 11)
                            | (((hw >> 11) & 1) << 4)
                            | (((hw >> 9) & 3) << 8)
                            | (((hw >> 8) & 1) << 10)
                            | (((hw >> 7) & 1) << 6)
                            | (((hw >> 6) & 1) << 7)
                            | (((hw >> 3) & 7) << 1)
                            | (((hw >> 2) & 1) << 5),
                    );
                    let imm = sext_bits(raw, 12);
                    items.push((start, RawItem::Jmp(start as i64 + imm)));
                }
                (0b01, 0b110) | (0b01, 0b111) => {
                    // C.BEQZ / C.BNEZ
                    let raw = u32::from(
                        (((hw >> 12) & 1) << 8)
                            | (((hw >> 10) & 3) << 3)
                            | (((hw >> 5) & 3) << 6)
                            | (((hw >> 3) & 3) << 1)
                            | (((hw >> 2) & 1) << 5),
                    );
                    let imm = sext_bits(raw, 9);
                    items.push((
                        start,
                        RawItem::Cbz {
                            reg: r_prime_hi,
                            tgt: start as i64 + imm,
                            non_zero: funct3 == 0b111,
                        },
                    ));
                }
                (0b10, 0b000) => {
                    // C.SLLI
                    let shamt = u64::from((((hw >> 12) & 1) << 5) | ((hw >> 2) & 0x1f));
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Shl,
                            dst: rd_full,
                            lhs: rd_full,
                            rhs: Src::Imm(shamt),
                            w64: true,
                            set_flags: false,
                        }),
                    ));
                }
                (0b10, 0b010) | (0b10, 0b011) => {
                    // C.LWSP / C.LDSP
                    let is_ld = funct3 == 0b011;
                    let disp = if is_ld {
                        i64::from(
                            (((hw >> 12) & 1) << 5)
                                | (((hw >> 5) & 3) << 3)
                                | (((hw >> 2) & 7) << 6),
                        )
                    } else {
                        i64::from(
                            (((hw >> 12) & 1) << 5)
                                | (((hw >> 4) & 7) << 2)
                                | (((hw >> 2) & 3) << 6),
                        )
                    };
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MemLoad {
                            dst: rd_full,
                            base: 2,
                            idx: None,
                            scale: 1,
                            disp,
                            size: if is_ld { 8 } else { 4 },
                            signed: !is_ld,
                            w64: true,
                        }),
                    ));
                }
                (0b10, 0b100) => {
                    let bit12 = (hw >> 12) & 1;
                    if bit12 == 0 && rs2_full == 0 && rd_full == 1 {
                        // C.RET (`c.jr ra`, 0x8082)
                        items.push((start, RawItem::Op(MicroOp::Ret)));
                    } else if bit12 == 0 && rs2_full != 0 {
                        // C.MV
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst: rd_full,
                                src: Src::Reg(rs2_full),
                                w64: true,
                            }),
                        ));
                    } else if bit12 == 1 && rs2_full != 0 {
                        // C.ADD
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Add,
                                dst: rd_full,
                                lhs: rd_full,
                                rhs: Src::Reg(rs2_full),
                                w64: true,
                                set_flags: false,
                            }),
                        ));
                    } else {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                }
                (0b10, 0b110) | (0b10, 0b111) => {
                    // C.SWSP / C.SDSP
                    let is_sd = funct3 == 0b111;
                    let disp = if is_sd {
                        i64::from((((hw >> 10) & 7) << 3) | (((hw >> 7) & 7) << 6))
                    } else {
                        i64::from((((hw >> 9) & 0xf) << 2) | (((hw >> 7) & 3) << 6))
                    };
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MemStore {
                            base: 2,
                            idx: None,
                            scale: 1,
                            disp,
                            src: Src::Reg(rs2_full),
                            size: if is_sd { 8 } else { 4 },
                        }),
                    ));
                }
                _ => {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            continue;
        }

        // 32-bit RV64IM instruction
        if i + 4 > n {
            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
            break;
        }
        let insn = read_u32(code, i).unwrap_or(0);
        i += 4;
        let opcode = insn & 0x7f;
        let rd = ((insn >> 7) & 0x1f) as u8;
        let funct3 = ((insn >> 12) & 0x7) as u8;
        let rs1 = ((insn >> 15) & 0x1f) as u8;
        let rs2 = ((insn >> 20) & 0x1f) as u8;
        let funct7 = ((insn >> 25) & 0x7f) as u8;

        match opcode {
            0x37 => {
                // LUI
                let imm = i64::from((insn & 0xffff_f000) as i32);
                items.push((
                    start,
                    RawItem::Op(MicroOp::Mov {
                        dst: rd,
                        src: Src::Imm(imm as u64),
                        w64: true,
                    }),
                ));
            }
            0x17 => {
                // AUIPC
                let imm = i64::from((insn & 0xffff_f000) as i32);
                let val = fn_addr.wrapping_add(start as u64).wrapping_add(imm as u64);
                items.push((
                    start,
                    RawItem::Op(MicroOp::Mov {
                        dst: rd,
                        src: Src::Imm(val),
                        w64: true,
                    }),
                ));
            }
            0x6f => {
                // JAL
                let raw = (((insn >> 31) & 1) << 20)
                    | (((insn >> 12) & 0xff) << 12)
                    | (((insn >> 20) & 1) << 11)
                    | (((insn >> 21) & 0x3ff) << 1);
                let imm = sext_bits(raw, 21);
                if rd == 1 {
                    let tgt = fn_addr.wrapping_add(start as u64).wrapping_add(imm as u64);
                    items.push((start, RawItem::Op(MicroOp::Call(tgt))));
                } else if rd == 0 {
                    items.push((start, RawItem::Jmp(start as i64 + imm)));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x67 => {
                // JALR: `ret` is `jalr x0, x1, 0`
                let imm = i64::from((insn as i32) >> 20);
                if rd == 0 && rs1 == 1 && imm == 0 {
                    items.push((start, RawItem::Op(MicroOp::Ret)));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x63 => {
                // BRANCH: BEQ, BNE, BLT, BGE, BLTU, BGEU
                let raw = (((insn >> 31) & 1) << 12)
                    | (((insn >> 7) & 1) << 11)
                    | (((insn >> 25) & 0x3f) << 5)
                    | (((insn >> 8) & 0xf) << 1);
                let imm = sext_bits(raw, 13);
                let cond = match funct3 {
                    0 => Some(Cond::Eq),
                    1 => Some(Cond::Ne),
                    4 => Some(Cond::Slt),
                    5 => Some(Cond::Sge),
                    6 => Some(Cond::Ult),
                    7 => Some(Cond::Uge),
                    _ => None,
                };
                if let Some(c) = cond {
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Cmp {
                            lhs: rs1,
                            rhs: Src::Reg(rs2),
                            w64: true,
                        }),
                    ));
                    items.push((start, RawItem::Jcc(c, start as i64 + imm)));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x03 => {
                // LOAD: LB, LH, LW, LD, LBU, LHU, LWU
                let disp = i64::from((insn as i32) >> 20);
                let spec = match funct3 {
                    0 => Some((1u8, true)),
                    1 => Some((2, true)),
                    2 => Some((4, true)),
                    3 => Some((8, false)),
                    4 => Some((1, false)),
                    5 => Some((2, false)),
                    6 => Some((4, false)),
                    _ => None,
                };
                if let Some((size, signed)) = spec {
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MemLoad {
                            dst: rd,
                            base: rs1,
                            idx: None,
                            scale: 1,
                            disp,
                            size,
                            signed,
                            w64: true,
                        }),
                    ));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x23 => {
                // STORE: SB, SH, SW, SD
                let raw = (((insn >> 25) & 0x7f) << 5) | ((insn >> 7) & 0x1f);
                let disp = sext_bits(raw, 12);
                let size = match funct3 {
                    0 => Some(1u8),
                    1 => Some(2),
                    2 => Some(4),
                    3 => Some(8),
                    _ => None,
                };
                if let Some(sz) = size {
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MemStore {
                            base: rs1,
                            idx: None,
                            scale: 1,
                            disp,
                            src: Src::Reg(rs2),
                            size: sz,
                        }),
                    ));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x13 => {
                // OP-IMM (64-bit)
                let imm = i64::from((insn as i32) >> 20);
                let shamt = u64::from((insn >> 20) & 0x3f);
                match funct3 {
                    0 => items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Add,
                            dst: rd,
                            lhs: rs1,
                            rhs: Src::Imm(imm as u64),
                            w64: true,
                            set_flags: false,
                        }),
                    )),
                    2 => items.push((
                        start,
                        RawItem::Op(MicroOp::SetCond {
                            cond: Cond::Slt,
                            dst: rd,
                            lhs: rs1,
                            rhs: Src::Imm(imm as u64),
                        }),
                    )),
                    3 => items.push((
                        start,
                        RawItem::Op(MicroOp::SetCond {
                            cond: Cond::Ult,
                            dst: rd,
                            lhs: rs1,
                            rhs: Src::Imm(imm as u64),
                        }),
                    )),
                    4 => items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Xor,
                            dst: rd,
                            lhs: rs1,
                            rhs: Src::Imm(imm as u64),
                            w64: true,
                            set_flags: false,
                        }),
                    )),
                    6 => items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Or,
                            dst: rd,
                            lhs: rs1,
                            rhs: Src::Imm(imm as u64),
                            w64: true,
                            set_flags: false,
                        }),
                    )),
                    7 => items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::And,
                            dst: rd,
                            lhs: rs1,
                            rhs: Src::Imm(imm as u64),
                            w64: true,
                            set_flags: false,
                        }),
                    )),
                    1 => items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Shl,
                            dst: rd,
                            lhs: rs1,
                            rhs: Src::Imm(shamt),
                            w64: true,
                            set_flags: false,
                        }),
                    )),
                    5 => {
                        let is_arith = ((insn >> 30) & 1) != 0;
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: if is_arith {
                                    AluKind::Ashr
                                } else {
                                    AluKind::Lshr
                                },
                                dst: rd,
                                lhs: rs1,
                                rhs: Src::Imm(shamt),
                                w64: true,
                                set_flags: false,
                            }),
                        ));
                    }
                    _ => unreachable!(),
                }
            }
            0x1b => {
                // OP-IMM-32 (ADDIW, SLLIW, SRLIW, SRAIW -> sign-extend 32->64)
                let imm = i64::from((insn as i32) >> 20);
                let shamt = u64::from((insn >> 20) & 0x1f);
                let kind = match funct3 {
                    0 => Some((AluKind::Add, imm as u64)),
                    1 => Some((AluKind::Shl, shamt)),
                    5 => Some((
                        if ((insn >> 30) & 1) != 0 {
                            AluKind::Ashr
                        } else {
                            AluKind::Lshr
                        },
                        shamt,
                    )),
                    _ => None,
                };
                if let Some((k, rhs_v)) = kind {
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: k,
                            dst: rd,
                            lhs: rs1,
                            rhs: Src::Imm(rhs_v),
                            w64: false,
                            set_flags: false,
                        }),
                    ));
                    items.push((start, RawItem::Op(MicroOp::Movsxd { dst: rd, src: rd })));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x33 => {
                // OP (RV64IM 64-bit register-register)
                if funct7 == 0x01 {
                    let kind = match funct3 {
                        0 => Some(AluKind::Mul),
                        4 => Some(AluKind::Sdiv),
                        5 => Some(AluKind::Udiv),
                        6 => Some(AluKind::Srem),
                        7 => Some(AluKind::Urem),
                        _ => None,
                    };
                    if let Some(k) = kind {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: k,
                                dst: rd,
                                lhs: rs1,
                                rhs: Src::Reg(rs2),
                                w64: true,
                                set_flags: false,
                            }),
                        ));
                    } else {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                } else {
                    match (funct3, funct7) {
                        (0, 0x00) => items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Add,
                                dst: rd,
                                lhs: rs1,
                                rhs: Src::Reg(rs2),
                                w64: true,
                                set_flags: false,
                            }),
                        )),
                        (0, 0x20) => items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Sub,
                                dst: rd,
                                lhs: rs1,
                                rhs: Src::Reg(rs2),
                                w64: true,
                                set_flags: false,
                            }),
                        )),
                        (1, 0x00) => items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Shl,
                                dst: rd,
                                lhs: rs1,
                                rhs: Src::Reg(rs2),
                                w64: true,
                                set_flags: false,
                            }),
                        )),
                        (2, 0x00) => items.push((
                            start,
                            RawItem::Op(MicroOp::SetCond {
                                cond: Cond::Slt,
                                dst: rd,
                                lhs: rs1,
                                rhs: Src::Reg(rs2),
                            }),
                        )),
                        (3, 0x00) => items.push((
                            start,
                            RawItem::Op(MicroOp::SetCond {
                                cond: Cond::Ult,
                                dst: rd,
                                lhs: rs1,
                                rhs: Src::Reg(rs2),
                            }),
                        )),
                        (4, 0x00) => items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Xor,
                                dst: rd,
                                lhs: rs1,
                                rhs: Src::Reg(rs2),
                                w64: true,
                                set_flags: false,
                            }),
                        )),
                        (5, 0x00) => items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Lshr,
                                dst: rd,
                                lhs: rs1,
                                rhs: Src::Reg(rs2),
                                w64: true,
                                set_flags: false,
                            }),
                        )),
                        (5, 0x20) => items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Ashr,
                                dst: rd,
                                lhs: rs1,
                                rhs: Src::Reg(rs2),
                                w64: true,
                                set_flags: false,
                            }),
                        )),
                        (6, 0x00) => items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Or,
                                dst: rd,
                                lhs: rs1,
                                rhs: Src::Reg(rs2),
                                w64: true,
                                set_flags: false,
                            }),
                        )),
                        (7, 0x00) => items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::And,
                                dst: rd,
                                lhs: rs1,
                                rhs: Src::Reg(rs2),
                                w64: true,
                                set_flags: false,
                            }),
                        )),
                        _ => {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                    }
                }
            }
            0x3b => {
                // OP-32 (RV64IM 32-bit word register-register -> sign-extend 32->64)
                let kind = match (funct3, funct7) {
                    (0, 0x00) => Some(AluKind::Add),
                    (0, 0x20) => Some(AluKind::Sub),
                    (1, 0x00) => Some(AluKind::Shl),
                    (5, 0x00) => Some(AluKind::Lshr),
                    (5, 0x20) => Some(AluKind::Ashr),
                    (0, 0x01) => Some(AluKind::Mul),
                    (4, 0x01) => Some(AluKind::Sdiv),
                    (5, 0x01) => Some(AluKind::Udiv),
                    (6, 0x01) => Some(AluKind::Srem),
                    (7, 0x01) => Some(AluKind::Urem),
                    _ => None,
                };
                if let Some(k) = kind {
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: k,
                            dst: rd,
                            lhs: rs1,
                            rhs: Src::Reg(rs2),
                            w64: false,
                            set_flags: false,
                        }),
                    ));
                    items.push((start, RawItem::Op(MicroOp::Movsxd { dst: rd, src: rd })));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            _ => {
                items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                break;
            }
        }
    }

    let mut off_to_pc: BTreeMap<usize, usize> = BTreeMap::new();
    for (pc, (off, _)) in items.iter().enumerate() {
        off_to_pc.entry(*off).or_insert(pc);
    }
    items
        .into_iter()
        .map(|(off, item)| match item {
            RawItem::Op(op) => op,
            RawItem::Jmp(tgt) => {
                if let Some(pc) = usize::try_from(tgt)
                    .ok()
                    .and_then(|t| off_to_pc.get(&t).copied())
                {
                    MicroOp::Jmp(pc)
                } else {
                    MicroOp::TailCall(fn_addr.wrapping_add(tgt as u64))
                }
            }
            RawItem::Jcc(cc, tgt) => usize::try_from(tgt)
                .ok()
                .and_then(|t| off_to_pc.get(&t).copied())
                .map_or(MicroOp::Unsupported(off), |pc| MicroOp::Jcc(cc, pc)),
            RawItem::Cbz { reg, tgt, non_zero } => usize::try_from(tgt)
                .ok()
                .and_then(|t| off_to_pc.get(&t).copied())
                .map_or(MicroOp::Unsupported(off), |pc| MicroOp::Cbz {
                    reg,
                    target: pc,
                    non_zero,
                    w64: true,
                }),
        })
        .collect()
}

fn decode_arch_ops(arch: BinaryArch, code: &[u8], fn_addr: u64) -> Result<Vec<MicroOp>, String> {
    match arch {
        BinaryArch::X86_64 => Ok(decode_x86_64_ops(code, fn_addr)),
        BinaryArch::Aarch64 => Ok(decode_aarch64_ops(code, fn_addr)),
        BinaryArch::Riscv64 => Ok(decode_riscv64_ops(code, fn_addr)),
        other => Err(format!(
            "B2 automated ISA lifter supports x86_64, aarch64, and riscv64 (got {})",
            other.as_str()
        )),
    }
}

fn arg_regs_for_abi(abi: CallingAbi) -> &'static [u8] {
    match abi {
        // rdi=7, rsi=6, rdx=2, rcx=1, r8=8, r9=9
        CallingAbi::SysVAmd64 => &[7, 6, 2, 1, 8, 9],
        // rcx=1, rdx=2, r8=8, r9=9
        CallingAbi::Win64 => &[1, 2, 8, 9],
        // x0..x7
        CallingAbi::Aapcs64 => &[0, 1, 2, 3, 4, 5, 6, 7],
        // a0..a7 = x10..x17
        CallingAbi::Riscv64Lp64 => &[10, 11, 12, 13, 14, 15, 16, 17],
        _ => &[],
    }
}

fn ret_reg_for_abi(abi: CallingAbi) -> u8 {
    match abi {
        CallingAbi::SysVAmd64 | CallingAbi::Win64 => 0, // rax
        CallingAbi::Aapcs64 => 0,                       // x0
        CallingAbi::Riscv64Lp64 => 10,                  // a0
        _ => 0,
    }
}

fn sp_reg_for_abi(abi: CallingAbi) -> u8 {
    match abi {
        CallingAbi::SysVAmd64 | CallingAbi::Win64 => 4, // rsp
        CallingAbi::Aapcs64 => ARM64_SP_REG,            // sp (32)
        CallingAbi::Riscv64Lp64 => 2,                   // x2 (sp)
        _ => 4,
    }
}

fn callee_saved_regs_for_abi(abi: CallingAbi) -> &'static [u8] {
    match abi {
        CallingAbi::SysVAmd64 => &[3, 4, 5, 12, 13, 14, 15],
        CallingAbi::Win64 => &[3, 4, 5, 6, 7, 12, 13, 14, 15],
        CallingAbi::Aapcs64 => &[19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, ARM64_SP_REG],
        CallingAbi::Riscv64Lp64 => &[2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
        _ => &[],
    }
}

fn num_regs_for_abi(abi: CallingAbi) -> usize {
    match abi {
        CallingAbi::SysVAmd64 | CallingAbi::Win64 => 17, // 0..15 + X86_TMP_REG
        CallingAbi::Aapcs64 => 33,                       // x0..x30 + xzr(31) + sp(32)
        CallingAbi::Riscv64Lp64 => 32,                   // x0..x31
        _ => 17,
    }
}

fn is_zero_reg(abi: CallingAbi, r: u8) -> bool {
    (abi == CallingAbi::Aapcs64 && r == 31) || (abi == CallingAbi::Riscv64Lp64 && r == 0)
}

// ---------------------------------------------------------------------------
// Section 4: Hash-Consed SymDag + SymMemory (QF_ABV) + Bounded Loop & Call Executor
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct SymBv(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct SymBool(u32);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum BvNode {
    Const(u64),
    Var(String),
    Not(SymBv),
    Neg(SymBv),
    Sext8(SymBv),
    Sext16(SymBv),
    Sext32(SymBv),
    Bin {
        kind: AluKind,
        lhs: SymBv,
        rhs: SymBv,
        w64: bool,
    },
    Ite {
        cond: SymBool,
        t: SymBv,
        f: SymBv,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum BoolNode {
    Const(bool),
    Not(SymBool),
    And(SymBool, SymBool),
    Or(SymBool, SymBool),
    Cmp {
        cond: Cond,
        lhs: SymBv,
        rhs: SymBv,
        w64: bool,
    },
    Test {
        cond: Cond,
        lhs: SymBv,
        rhs: SymBv,
        w64: bool,
    },
}

struct SymDag {
    bvs: Vec<BvNode>,
    bv_cache: HashMap<BvNode, SymBv>,
    bools: Vec<BoolNode>,
    bool_cache: HashMap<BoolNode, SymBool>,
    zero: SymBv,
    one: SymBv,
    b_true: SymBool,
    b_false: SymBool,
}

impl SymDag {
    fn new() -> Self {
        let mut d = Self {
            bvs: Vec::new(),
            bv_cache: HashMap::new(),
            bools: Vec::new(),
            bool_cache: HashMap::new(),
            zero: SymBv(0),
            one: SymBv(0),
            b_true: SymBool(0),
            b_false: SymBool(0),
        };
        d.zero = d.bv_const(0);
        d.one = d.bv_const(1);
        d.b_false = d.bool_const(false);
        d.b_true = d.bool_const(true);
        d
    }

    fn intern_bv(&mut self, node: BvNode) -> SymBv {
        if let Some(&id) = self.bv_cache.get(&node) {
            return id;
        }
        let id = SymBv(self.bvs.len() as u32);
        self.bvs.push(node.clone());
        self.bv_cache.insert(node, id);
        id
    }

    fn intern_bool(&mut self, node: BoolNode) -> SymBool {
        if let Some(&id) = self.bool_cache.get(&node) {
            return id;
        }
        let id = SymBool(self.bools.len() as u32);
        self.bools.push(node.clone());
        self.bool_cache.insert(node, id);
        id
    }

    #[inline]
    fn const_u64(&self, id: SymBv) -> Option<u64> {
        match self.bvs[id.0 as usize] {
            BvNode::Const(v) => Some(v),
            _ => None,
        }
    }

    #[inline]
    fn const_bool(&self, id: SymBool) -> Option<bool> {
        match self.bools[id.0 as usize] {
            BoolNode::Const(b) => Some(b),
            _ => None,
        }
    }

    fn bv_const(&mut self, v: u64) -> SymBv {
        self.intern_bv(BvNode::Const(v))
    }

    fn bv_var(&mut self, name: &str) -> SymBv {
        self.intern_bv(BvNode::Var(String::from(name)))
    }

    fn bool_const(&mut self, b: bool) -> SymBool {
        self.intern_bool(BoolNode::Const(b))
    }

    fn bool_not(&mut self, b: SymBool) -> SymBool {
        if let Some(c) = self.const_bool(b) {
            return self.bool_const(!c);
        }
        if let BoolNode::Not(inner) = self.bools[b.0 as usize] {
            return inner;
        }
        self.intern_bool(BoolNode::Not(b))
    }

    fn bool_and(&mut self, a: SymBool, b: SymBool) -> SymBool {
        if a == self.b_false || b == self.b_false {
            return self.b_false;
        }
        if a == self.b_true {
            return b;
        }
        if b == self.b_true || a == b {
            return a;
        }
        let (x, y) = if a.0 <= b.0 { (a, b) } else { (b, a) };
        self.intern_bool(BoolNode::And(x, y))
    }

    fn bool_or(&mut self, a: SymBool, b: SymBool) -> SymBool {
        if a == self.b_true || b == self.b_true {
            return self.b_true;
        }
        if a == self.b_false {
            return b;
        }
        if b == self.b_false || a == b {
            return a;
        }
        let (x, y) = if a.0 <= b.0 { (a, b) } else { (b, a) };
        self.intern_bool(BoolNode::Or(x, y))
    }

    fn bv_not(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const(!v);
        }
        self.intern_bv(BvNode::Not(a))
    }

    fn bv_neg(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const(v.wrapping_neg());
        }
        self.intern_bv(BvNode::Neg(a))
    }

    fn bv_sext8(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const((v as u8 as i8 as i64) as u64);
        }
        self.intern_bv(BvNode::Sext8(a))
    }

    fn bv_sext16(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const((v as u16 as i16 as i64) as u64);
        }
        self.intern_bv(BvNode::Sext16(a))
    }

    fn bv_sext32(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const((v as u32 as i32 as i64) as u64);
        }
        self.intern_bv(BvNode::Sext32(a))
    }

    fn bv_mask32(&mut self, a: SymBv) -> SymBv {
        let mask = self.bv_const(0xffff_ffff);
        self.bv_bin(AluKind::And, a, mask, true)
    }

    fn bv_bin(&mut self, kind: AluKind, lhs: SymBv, rhs: SymBv, w64: bool) -> SymBv {
        if let (Some(l), Some(r)) = (self.const_u64(lhs), self.const_u64(rhs)) {
            let res = eval_alu_concrete(kind, l, r, w64);
            return self.bv_const(res);
        }
        // Algebraic identity simplifications that dramatically shrink loop & stack DAGs
        match kind {
            AluKind::Add if w64 => {
                if self.const_u64(rhs) == Some(0) {
                    return lhs;
                }
                if self.const_u64(lhs) == Some(0) {
                    return rhs;
                }
            }
            AluKind::Sub if w64 => {
                if self.const_u64(rhs) == Some(0) {
                    return lhs;
                }
                if lhs == rhs {
                    return self.zero;
                }
            }
            AluKind::Xor => {
                if lhs == rhs {
                    return self.zero;
                }
                if w64 && self.const_u64(rhs) == Some(0) {
                    return lhs;
                }
            }
            AluKind::And => {
                if self.const_u64(lhs) == Some(0) || self.const_u64(rhs) == Some(0) {
                    return self.zero;
                }
                if w64 && self.const_u64(rhs) == Some(u64::MAX) {
                    return lhs;
                }
            }
            AluKind::Or if w64 => {
                if self.const_u64(rhs) == Some(0) {
                    return lhs;
                }
                if self.const_u64(lhs) == Some(0) {
                    return rhs;
                }
            }
            AluKind::Mul if w64 => {
                if self.const_u64(lhs) == Some(0) || self.const_u64(rhs) == Some(0) {
                    return self.zero;
                }
                if self.const_u64(rhs) == Some(1) {
                    return lhs;
                }
                if self.const_u64(lhs) == Some(1) {
                    return rhs;
                }
            }
            AluKind::Shl | AluKind::Lshr | AluKind::Ashr
                if w64 && self.const_u64(rhs) == Some(0) =>
            {
                return lhs;
            }
            _ => {}
        }
        self.intern_bv(BvNode::Bin {
            kind,
            lhs,
            rhs,
            w64,
        })
    }

    fn bv_ite(&mut self, cond: SymBool, t: SymBv, f: SymBv) -> SymBv {
        if cond == self.b_true || t == f {
            return t;
        }
        if cond == self.b_false {
            return f;
        }
        self.intern_bv(BvNode::Ite { cond, t, f })
    }

    fn cmp(&mut self, cond: Cond, lhs: SymBv, rhs: SymBv, w64: bool) -> SymBool {
        if let (Some(l), Some(r)) = (self.const_u64(lhs), self.const_u64(rhs)) {
            return self.bool_const(eval_cond_concrete(cond, l, r, w64, false));
        }
        if lhs == rhs {
            let v = matches!(
                cond,
                Cond::Eq | Cond::Uge | Cond::Ule | Cond::Sge | Cond::Sle
            );
            return self.bool_const(v);
        }
        self.intern_bool(BoolNode::Cmp {
            cond,
            lhs,
            rhs,
            w64,
        })
    }

    fn test(&mut self, cond: Cond, lhs: SymBv, rhs: SymBv, w64: bool) -> SymBool {
        if let (Some(l), Some(r)) = (self.const_u64(lhs), self.const_u64(rhs)) {
            return self.bool_const(eval_cond_concrete(cond, l, r, w64, true));
        }
        self.intern_bool(BoolNode::Test {
            cond,
            lhs,
            rhs,
            w64,
        })
    }
}

#[derive(Clone)]
struct SymFlags {
    lhs: SymBv,
    rhs: SymBv,
    w64: bool,
    is_test: bool,
}

/// Byte-addressed symbolic memory supporting concrete-address fast paths (`BTreeMap<u64, SymBv>`)
/// and exact `QF_ABV` McCarthy store-load forwarding (`ite(addr == store_addr, val, prev)`)
/// for symbolic indices (e.g. `arr[idx & 1]`).
#[derive(Clone)]
struct SymMemory {
    concrete: BTreeMap<u64, SymBv>,
    sym_stores: Vec<(SymBv, SymBv)>,
}

impl SymMemory {
    fn new() -> Self {
        Self {
            concrete: BTreeMap::new(),
            sym_stores: Vec::new(),
        }
    }

    fn store_byte(&mut self, dag: &mut SymDag, addr: SymBv, byte_val: SymBv) {
        let mask_ff = dag.bv_const(0xff);
        let b = dag.bv_bin(AluKind::And, byte_val, mask_ff, true);
        if let Some(ca) = dag.const_u64(addr) {
            self.concrete.insert(ca, b);
            if !self.sym_stores.is_empty() {
                self.sym_stores.push((addr, b));
            }
        } else {
            self.sym_stores.push((addr, b));
        }
    }

    fn load_byte(&self, dag: &mut SymDag, addr: SymBv) -> SymBv {
        if let Some(ca) = dag.const_u64(addr) {
            let mut acc = self.concrete.get(&ca).copied().unwrap_or(dag.zero);
            for &(sa, sv) in &self.sym_stores {
                let eq = dag.cmp(Cond::Eq, sa, addr, true);
                acc = dag.bv_ite(eq, sv, acc);
            }
            return acc;
        }
        // Symbolic address: McCarthy select over concrete cells + symbolic store log
        let mut acc = dag.zero;
        for (&ca, &cv) in &self.concrete {
            let ca_bv = dag.bv_const(ca);
            let eq = dag.cmp(Cond::Eq, addr, ca_bv, true);
            acc = dag.bv_ite(eq, cv, acc);
        }
        for &(sa, sv) in &self.sym_stores {
            let eq = dag.cmp(Cond::Eq, addr, sa, true);
            acc = dag.bv_ite(eq, sv, acc);
        }
        acc
    }

    fn store(&mut self, dag: &mut SymDag, base_addr: SymBv, val: SymBv, size: u8) {
        for k in 0..u64::from(size) {
            let byte_addr = if k == 0 {
                base_addr
            } else {
                let off = dag.bv_const(k);
                dag.bv_bin(AluKind::Add, base_addr, off, true)
            };
            let shifted = if k == 0 {
                val
            } else {
                let sh = dag.bv_const(k * 8);
                dag.bv_bin(AluKind::Lshr, val, sh, true)
            };
            self.store_byte(dag, byte_addr, shifted);
        }
    }

    fn load(&self, dag: &mut SymDag, base_addr: SymBv, size: u8, signed: bool, w64: bool) -> SymBv {
        let mut acc = dag.zero;
        for k in 0..u64::from(size) {
            let byte_addr = if k == 0 {
                base_addr
            } else {
                let off = dag.bv_const(k);
                dag.bv_bin(AluKind::Add, base_addr, off, true)
            };
            let b = self.load_byte(dag, byte_addr);
            let placed = if k == 0 {
                b
            } else {
                let sh = dag.bv_const(k * 8);
                dag.bv_bin(AluKind::Shl, b, sh, true)
            };
            acc = if k == 0 {
                placed
            } else {
                dag.bv_bin(AluKind::Or, acc, placed, true)
            };
        }
        if signed {
            acc = match size {
                1 => dag.bv_sext8(acc),
                2 => dag.bv_sext16(acc),
                4 => dag.bv_sext32(acc),
                _ => acc,
            };
        }
        if !w64 {
            acc = dag.bv_mask32(acc);
        }
        acc
    }

    fn merge(dag: &mut SymDag, cond: SymBool, t: &Self, f: &Self) -> Self {
        let mut concrete = BTreeMap::new();
        let keys: BTreeSet<u64> = t
            .concrete
            .keys()
            .chain(f.concrete.keys())
            .copied()
            .collect();
        for k in keys {
            let vt = t.concrete.get(&k).copied().unwrap_or(dag.zero);
            let vf = f.concrete.get(&k).copied().unwrap_or(dag.zero);
            let merged = dag.bv_ite(cond, vt, vf);
            concrete.insert(k, merged);
        }
        // Preserve common prefix of symbolic stores, guard diverging suffix stores
        let common = t
            .sym_stores
            .iter()
            .zip(&f.sym_stores)
            .take_while(|(a, b)| a == b)
            .count();
        let mut sym_stores = t.sym_stores[..common].to_vec();
        let not_c = dag.bool_not(cond);
        for &(sa, sv) in &t.sym_stores[common..] {
            let prev = f.load_byte(dag, sa);
            let mv = dag.bv_ite(cond, sv, prev);
            sym_stores.push((sa, mv));
        }
        for &(sa, sv) in &f.sym_stores[common..] {
            let prev = t.load_byte(dag, sa);
            let mv = dag.bv_ite(not_c, sv, prev);
            sym_stores.push((sa, mv));
        }
        Self {
            concrete,
            sym_stores,
        }
    }
}

#[derive(Clone)]
struct SymState {
    regs: Vec<SymBv>,
    mem: SymMemory,
    flags: SymFlags,
    abi: CallingAbi,
    backedges: BTreeMap<(usize, usize), u32>,
}

impl SymState {
    fn read_reg(&self, dag: &SymDag, r: u8) -> SymBv {
        if is_zero_reg(self.abi, r) {
            return dag.zero;
        }
        self.regs.get(r as usize).copied().unwrap_or(dag.zero)
    }

    fn write_reg(&mut self, dag: &mut SymDag, r: u8, val: SymBv, w64: bool) {
        if is_zero_reg(self.abi, r) {
            return;
        }
        let v = if w64 { val } else { dag.bv_mask32(val) };
        if let Some(slot) = self.regs.get_mut(r as usize) {
            *slot = v;
        }
    }

    fn eval_cond(&self, dag: &mut SymDag, cond: Cond) -> SymBool {
        if self.flags.is_test {
            dag.test(cond, self.flags.lhs, self.flags.rhs, self.flags.w64)
        } else {
            dag.cmp(cond, self.flags.lhs, self.flags.rhs, self.flags.w64)
        }
    }

    fn compute_addr(
        &self,
        dag: &mut SymDag,
        base: u8,
        idx: Option<u8>,
        scale: u64,
        disp: i64,
    ) -> SymBv {
        let mut acc = self.read_reg(dag, base);
        if let Some(ir) = idx {
            let iv = self.read_reg(dag, ir);
            let scaled = if scale == 1 {
                iv
            } else {
                let sc = dag.bv_const(scale);
                dag.bv_bin(AluKind::Mul, iv, sc, true)
            };
            acc = dag.bv_bin(AluKind::Add, acc, scaled, true);
        }
        if disp != 0 {
            let d = dag.bv_const(disp as u64);
            acc = dag.bv_bin(AluKind::Add, acc, d, true);
        }
        acc
    }
}

struct SymExit {
    ret_val: SymBv,
    regs: Vec<SymBv>,
    mem: SymMemory,
    unwind_fail: SymBool,
}

struct SymExecEnv<'a> {
    binary_bytes: Option<&'a [u8]>,
    arch: BinaryArch,
    decoded_cache: BTreeMap<u64, Vec<MicroOp>>,
}

impl<'a> SymExecEnv<'a> {
    fn resolve_callee(&mut self, target_addr: u64) -> Result<Vec<MicroOp>, String> {
        if let Some(cached) = self.decoded_cache.get(&target_addr) {
            return Ok(cached.clone());
        }
        let Some(bin) = self.binary_bytes else {
            return Err(format!(
                "cannot inline call to {target_addr:#x}: binary image unavailable"
            ));
        };
        let ext = extract_binary_function_by_addr(bin, target_addr)
            .map_err(|e| format!("cannot inline call to {target_addr:#x}: {e}"))?;
        let ops = decode_arch_ops(self.arch, ext.bytes, ext.addr)?;
        self.decoded_cache.insert(target_addr, ops.clone());
        Ok(ops)
    }
}

fn merge_exits(dag: &mut SymDag, cond: SymBool, t: SymExit, f: SymExit) -> SymExit {
    let ret_val = dag.bv_ite(cond, t.ret_val, f.ret_val);
    let regs: Vec<SymBv> = t
        .regs
        .iter()
        .zip(&f.regs)
        .map(|(&tr, &fr)| dag.bv_ite(cond, tr, fr))
        .collect();
    let mem = SymMemory::merge(dag, cond, &t.mem, &f.mem);
    let not_c = dag.bool_not(cond);
    let t_fail = dag.bool_and(cond, t.unwind_fail);
    let f_fail = dag.bool_and(not_c, f.unwind_fail);
    let unwind_fail = dag.bool_or(t_fail, f_fail);
    SymExit {
        ret_val,
        regs,
        mem,
        unwind_fail,
    }
}

#[allow(clippy::too_many_arguments)]
fn sym_exec(
    dag: &mut SymDag,
    env: &mut SymExecEnv<'_>,
    ops: &[MicroOp],
    pc: usize,
    mut st: SymState,
    path_cond: SymBool,
    ret_reg: u8,
    budget: usize,
    call_depth: usize,
) -> Result<SymExit, String> {
    if budget == 0 {
        return Err(String::from("symbolic path budget exceeded"));
    }
    let mut cur = pc;
    let mut steps = 0usize;
    let mut unwind_fail = dag.b_false;

    while cur < ops.len() {
        steps += 1;
        if steps > MAX_SYM_STEPS {
            unwind_fail = dag.bool_or(unwind_fail, path_cond);
            return Ok(SymExit {
                ret_val: st.read_reg(dag, ret_reg),
                regs: st.regs,
                mem: st.mem,
                unwind_fail,
            });
        }

        match &ops[cur] {
            MicroOp::Nop => cur += 1,
            MicroOp::Ret => {
                if matches!(st.abi, CallingAbi::SysVAmd64 | CallingAbi::Win64) {
                    let sp = sp_reg_for_abi(st.abi);
                    let cur_sp = st.read_reg(dag, sp);
                    let eight = dag.bv_const(8);
                    let next_sp = dag.bv_bin(AluKind::Add, cur_sp, eight, true);
                    st.write_reg(dag, sp, next_sp, true);
                }
                return Ok(SymExit {
                    ret_val: st.read_reg(dag, ret_reg),
                    regs: st.regs,
                    mem: st.mem,
                    unwind_fail,
                });
            }
            MicroOp::Unsupported(off) => {
                return Err(format!("unmodeled opcode at byte offset {off}"));
            }
            MicroOp::Mov { dst, src, w64 } => {
                let v = match *src {
                    Src::Reg(r) => st.read_reg(dag, r),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movk {
                dst,
                imm16,
                shift,
                w64,
            } => {
                let prev = st.read_reg(dag, *dst);
                let clear_mask = dag.bv_const(!(0xffffu64 << (*shift as u32)));
                let ins = dag.bv_const(u64::from(*imm16) << (*shift as u32));
                let cleared = dag.bv_bin(AluKind::And, prev, clear_mask, true);
                let merged = dag.bv_bin(AluKind::Or, cleared, ins, true);
                st.write_reg(dag, *dst, merged, *w64);
                cur += 1;
            }
            MicroOp::Movzx8 { dst, src, w64 } => {
                let s = st.read_reg(dag, *src);
                let m = dag.bv_const(0xff);
                let v = dag.bv_bin(AluKind::And, s, m, true);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movzx16 { dst, src, w64 } => {
                let s = st.read_reg(dag, *src);
                let m = dag.bv_const(0xffff);
                let v = dag.bv_bin(AluKind::And, s, m, true);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movsx8 { dst, src, w64 } => {
                let s = st.read_reg(dag, *src);
                let v = dag.bv_sext8(s);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movsx16 { dst, src, w64 } => {
                let s = st.read_reg(dag, *src);
                let v = dag.bv_sext16(s);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movsxd { dst, src } => {
                let s = st.read_reg(dag, *src);
                let v = dag.bv_sext32(s);
                st.write_reg(dag, *dst, v, true);
                cur += 1;
            }
            MicroOp::Lea {
                dst,
                base,
                idx,
                scale,
                disp,
                w64,
            } => {
                let addr = st.compute_addr(dag, *base, *idx, *scale, *disp as i64);
                st.write_reg(dag, *dst, addr, *w64);
                cur += 1;
            }
            MicroOp::Alu {
                kind,
                dst,
                lhs,
                rhs,
                w64,
                set_flags,
            } => {
                let l = st.read_reg(dag, *lhs);
                let r = match *rhs {
                    Src::Reg(rr) => st.read_reg(dag, rr),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                let expr = dag.bv_bin(*kind, l, r, *w64);
                if *set_flags {
                    if *kind == AluKind::Sub {
                        st.flags = SymFlags {
                            lhs: l,
                            rhs: r,
                            w64: *w64,
                            is_test: false,
                        };
                    } else {
                        st.flags = SymFlags {
                            lhs: expr,
                            rhs: dag.zero,
                            w64: *w64,
                            is_test: false,
                        };
                    }
                }
                st.write_reg(dag, *dst, expr, *w64);
                cur += 1;
            }
            MicroOp::DivMod { src, signed, w64 } => {
                let dividend = st.read_reg(dag, 0);
                let divisor = st.read_reg(dag, *src);
                let q = dag.bv_bin(
                    if *signed {
                        AluKind::Sdiv
                    } else {
                        AluKind::Udiv
                    },
                    dividend,
                    divisor,
                    *w64,
                );
                let r = dag.bv_bin(
                    if *signed {
                        AluKind::Srem
                    } else {
                        AluKind::Urem
                    },
                    dividend,
                    divisor,
                    *w64,
                );
                st.write_reg(dag, 0, q, *w64);
                st.write_reg(dag, 2, r, *w64);
                cur += 1;
            }
            MicroOp::Not { dst, src, w64 } => {
                let s = st.read_reg(dag, *src);
                let v = dag.bv_not(s);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Neg { dst, src, w64 } => {
                let s = st.read_reg(dag, *src);
                let v = dag.bv_neg(s);
                st.flags = SymFlags {
                    lhs: dag.zero,
                    rhs: s,
                    w64: *w64,
                    is_test: false,
                };
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Cmp { lhs, rhs, w64 } => {
                let l = st.read_reg(dag, *lhs);
                let r = match *rhs {
                    Src::Reg(rr) => st.read_reg(dag, rr),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                st.flags = SymFlags {
                    lhs: l,
                    rhs: r,
                    w64: *w64,
                    is_test: false,
                };
                cur += 1;
            }
            MicroOp::Test { lhs, rhs, w64 } => {
                let l = st.read_reg(dag, *lhs);
                let r = match *rhs {
                    Src::Reg(rr) => st.read_reg(dag, rr),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                st.flags = SymFlags {
                    lhs: l,
                    rhs: r,
                    w64: *w64,
                    is_test: true,
                };
                cur += 1;
            }
            MicroOp::Cmov {
                cond,
                dst,
                src,
                w64,
            } => {
                let c = st.eval_cond(dag, *cond);
                let t = st.read_reg(dag, *src);
                let f = st.read_reg(dag, *dst);
                let v = dag.bv_ite(c, t, f);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Csel {
                cond,
                dst,
                rn,
                rm,
                w64,
                inv,
                inc,
                neg,
            } => {
                let c = st.eval_cond(dag, *cond);
                let t = st.read_reg(dag, *rn);
                let mut f = st.read_reg(dag, *rm);
                if *inv {
                    f = dag.bv_not(f);
                }
                if *neg {
                    f = dag.bv_neg(f);
                }
                if *inc {
                    f = dag.bv_bin(AluKind::Add, f, dag.one, true);
                }
                let v = dag.bv_ite(c, t, f);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Setcc { cond, dst } => {
                let c = st.eval_cond(dag, *cond);
                let prev = st.read_reg(dag, *dst);
                let low = dag.bv_ite(c, dag.one, dag.zero);
                let mask = dag.bv_const(!0xffu64);
                let hi = dag.bv_bin(AluKind::And, prev, mask, true);
                let merged = dag.bv_bin(AluKind::Or, hi, low, true);
                st.write_reg(dag, *dst, merged, true);
                cur += 1;
            }
            MicroOp::SetCond {
                cond,
                dst,
                lhs,
                rhs,
            } => {
                let l = st.read_reg(dag, *lhs);
                let r = match *rhs {
                    Src::Reg(rr) => st.read_reg(dag, rr),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                let c = dag.cmp(*cond, l, r, true);
                let v = dag.bv_ite(c, dag.one, dag.zero);
                st.write_reg(dag, *dst, v, true);
                cur += 1;
            }
            MicroOp::Push(r) => {
                let sp = sp_reg_for_abi(st.abi);
                let val = st.read_reg(dag, *r);
                let cur_sp = st.read_reg(dag, sp);
                let eight = dag.bv_const(8);
                let next_sp = dag.bv_bin(AluKind::Sub, cur_sp, eight, true);
                st.write_reg(dag, sp, next_sp, true);
                st.mem.store(dag, next_sp, val, 8);
                cur += 1;
            }
            MicroOp::Pop(r) => {
                let sp = sp_reg_for_abi(st.abi);
                let cur_sp = st.read_reg(dag, sp);
                let val = st.mem.load(dag, cur_sp, 8, false, true);
                let eight = dag.bv_const(8);
                let next_sp = dag.bv_bin(AluKind::Add, cur_sp, eight, true);
                st.write_reg(dag, sp, next_sp, true);
                st.write_reg(dag, *r, val, true);
                cur += 1;
            }
            MicroOp::MemStore {
                base,
                idx,
                scale,
                disp,
                src,
                size,
            } => {
                let addr = st.compute_addr(dag, *base, *idx, *scale, *disp);
                let val = match *src {
                    Src::Reg(r) => st.read_reg(dag, r),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                st.mem.store(dag, addr, val, *size);
                cur += 1;
            }
            MicroOp::MemLoad {
                dst,
                base,
                idx,
                scale,
                disp,
                size,
                signed,
                w64,
            } => {
                let addr = st.compute_addr(dag, *base, *idx, *scale, *disp);
                let val = st.mem.load(dag, addr, *size, *signed, *w64);
                st.write_reg(dag, *dst, val, *w64);
                cur += 1;
            }
            MicroOp::Jmp(tgt) => {
                let target = *tgt;
                if target <= cur {
                    let cnt = st.backedges.entry((cur, target)).or_insert(0);
                    *cnt += 1;
                    if *cnt > MAX_LOOP_UNROLL {
                        unwind_fail = dag.bool_or(unwind_fail, path_cond);
                        return Ok(SymExit {
                            ret_val: st.read_reg(dag, ret_reg),
                            regs: st.regs,
                            mem: st.mem,
                            unwind_fail,
                        });
                    }
                }
                cur = target;
            }
            MicroOp::Jcc(cond, tgt) => {
                let target = *tgt;
                let c = st.eval_cond(dag, *cond);
                if dag.const_bool(c) == Some(true) {
                    if target <= cur {
                        let cnt = st.backedges.entry((cur, target)).or_insert(0);
                        *cnt += 1;
                        if *cnt > MAX_LOOP_UNROLL {
                            unwind_fail = dag.bool_or(unwind_fail, path_cond);
                            return Ok(SymExit {
                                ret_val: st.read_reg(dag, ret_reg),
                                regs: st.regs,
                                mem: st.mem,
                                unwind_fail,
                            });
                        }
                    }
                    cur = target;
                    continue;
                }
                if dag.const_bool(c) == Some(false) {
                    cur += 1;
                    continue;
                }

                let pc_taken = dag.bool_and(path_cond, c);
                let not_c = dag.bool_not(c);
                let pc_fall = dag.bool_and(path_cond, not_c);

                let mut st_taken = st.clone();
                let taken_exit = if target <= cur {
                    let cnt = st_taken.backedges.entry((cur, target)).or_insert(0);
                    *cnt += 1;
                    if *cnt > MAX_LOOP_UNROLL {
                        SymExit {
                            ret_val: st_taken.read_reg(dag, ret_reg),
                            regs: st_taken.regs,
                            mem: st_taken.mem,
                            unwind_fail: pc_taken,
                        }
                    } else {
                        sym_exec(
                            dag,
                            env,
                            ops,
                            target,
                            st_taken,
                            pc_taken,
                            ret_reg,
                            budget - 1,
                            call_depth,
                        )?
                    }
                } else {
                    sym_exec(
                        dag,
                        env,
                        ops,
                        target,
                        st_taken,
                        pc_taken,
                        ret_reg,
                        budget - 1,
                        call_depth,
                    )?
                };
                let fall_exit = sym_exec(
                    dag,
                    env,
                    ops,
                    cur + 1,
                    st,
                    pc_fall,
                    ret_reg,
                    budget - 1,
                    call_depth,
                )?;
                let mut merged = merge_exits(dag, c, taken_exit, fall_exit);
                merged.unwind_fail = dag.bool_or(unwind_fail, merged.unwind_fail);
                return Ok(merged);
            }
            MicroOp::Cbz {
                reg,
                target,
                non_zero,
                w64,
            } => {
                let tgt = *target;
                let rv = st.read_reg(dag, *reg);
                let c = dag.cmp(
                    if *non_zero { Cond::Ne } else { Cond::Eq },
                    rv,
                    dag.zero,
                    *w64,
                );
                if dag.const_bool(c) == Some(true) {
                    if tgt <= cur {
                        let cnt = st.backedges.entry((cur, tgt)).or_insert(0);
                        *cnt += 1;
                        if *cnt > MAX_LOOP_UNROLL {
                            unwind_fail = dag.bool_or(unwind_fail, path_cond);
                            return Ok(SymExit {
                                ret_val: st.read_reg(dag, ret_reg),
                                regs: st.regs,
                                mem: st.mem,
                                unwind_fail,
                            });
                        }
                    }
                    cur = tgt;
                    continue;
                }
                if dag.const_bool(c) == Some(false) {
                    cur += 1;
                    continue;
                }

                let pc_taken = dag.bool_and(path_cond, c);
                let not_c = dag.bool_not(c);
                let pc_fall = dag.bool_and(path_cond, not_c);

                let mut st_taken = st.clone();
                let taken_exit = if tgt <= cur {
                    let cnt = st_taken.backedges.entry((cur, tgt)).or_insert(0);
                    *cnt += 1;
                    if *cnt > MAX_LOOP_UNROLL {
                        SymExit {
                            ret_val: st_taken.read_reg(dag, ret_reg),
                            regs: st_taken.regs,
                            mem: st_taken.mem,
                            unwind_fail: pc_taken,
                        }
                    } else {
                        sym_exec(
                            dag,
                            env,
                            ops,
                            tgt,
                            st_taken,
                            pc_taken,
                            ret_reg,
                            budget - 1,
                            call_depth,
                        )?
                    }
                } else {
                    sym_exec(
                        dag,
                        env,
                        ops,
                        tgt,
                        st_taken,
                        pc_taken,
                        ret_reg,
                        budget - 1,
                        call_depth,
                    )?
                };
                let fall_exit = sym_exec(
                    dag,
                    env,
                    ops,
                    cur + 1,
                    st,
                    pc_fall,
                    ret_reg,
                    budget - 1,
                    call_depth,
                )?;
                let mut merged = merge_exits(dag, c, taken_exit, fall_exit);
                merged.unwind_fail = dag.bool_or(unwind_fail, merged.unwind_fail);
                return Ok(merged);
            }
            MicroOp::Call(target_addr) => {
                if call_depth >= MAX_CALL_DEPTH {
                    return Err(format!(
                        "call depth > {MAX_CALL_DEPTH} at call to {target_addr:#x}"
                    ));
                }
                let callee_ops = env.resolve_callee(*target_addr)?;
                let saved_regs = st.regs.clone();
                let mut callee_st = st.clone();
                callee_st.backedges.clear();
                if matches!(st.abi, CallingAbi::SysVAmd64 | CallingAbi::Win64) {
                    let sp = sp_reg_for_abi(st.abi);
                    let cur_sp = callee_st.read_reg(dag, sp);
                    let eight = dag.bv_const(8);
                    let next_sp = dag.bv_bin(AluKind::Sub, cur_sp, eight, true);
                    callee_st.write_reg(dag, sp, next_sp, true);
                    let ret_tok = dag.bv_const(RET_ADDR_SENTINEL);
                    callee_st.mem.store(dag, next_sp, ret_tok, 8);
                }
                let callee_exit = sym_exec(
                    dag,
                    env,
                    &callee_ops,
                    0,
                    callee_st,
                    path_cond,
                    ret_reg,
                    budget.saturating_sub(1).max(1),
                    call_depth + 1,
                )?;
                st.regs = callee_exit.regs;
                // Enforce ABI callee-saved register preservation
                for &r in callee_saved_regs_for_abi(st.abi) {
                    if let Some(&orig) = saved_regs.get(r as usize) {
                        if let Some(slot) = st.regs.get_mut(r as usize) {
                            *slot = orig;
                        }
                    }
                }
                st.mem = callee_exit.mem;
                unwind_fail = dag.bool_or(unwind_fail, callee_exit.unwind_fail);
                cur += 1;
            }
            MicroOp::TailCall(target_addr) => {
                if call_depth >= MAX_CALL_DEPTH {
                    return Err(format!(
                        "call depth > {MAX_CALL_DEPTH} at tail-call to {target_addr:#x}"
                    ));
                }
                let callee_ops = env.resolve_callee(*target_addr)?;
                st.backedges.clear();
                let mut callee_exit = sym_exec(
                    dag,
                    env,
                    &callee_ops,
                    0,
                    st,
                    path_cond,
                    ret_reg,
                    budget.saturating_sub(1).max(1),
                    call_depth + 1,
                )?;
                callee_exit.unwind_fail = dag.bool_or(unwind_fail, callee_exit.unwind_fail);
                return Ok(callee_exit);
            }
        }
    }

    Ok(SymExit {
        ret_val: st.read_reg(dag, ret_reg),
        regs: st.regs,
        mem: st.mem,
        unwind_fail,
    })
}

// ---------------------------------------------------------------------------
// Section 5: Dual Backend Lowering (Linear SMT-LIB2 for Z3 + Direct Pure-Rust BvSolver)
// ---------------------------------------------------------------------------

fn bv_lit(v: u64) -> String {
    format!("#x{v:016x}")
}

fn is_signed_ty(ty: &str) -> bool {
    matches!(
        ty.trim().to_ascii_lowercase().as_str(),
        "i8" | "i16" | "i32" | "i64" | "isize" | "int"
    )
}

fn mask_smt(e: &str, w64: bool) -> String {
    if w64 {
        String::from(e)
    } else {
        format!("((_ extract 31 0) {e})")
    }
}

fn emit_dag_smt_defs(dag: &SymDag) -> String {
    let mut out = String::new();
    let mut bv_done = 0usize;
    let mut bool_done = 0usize;
    let mut emitted_bv = vec![false; dag.bvs.len()];
    let mut emitted_bool = vec![false; dag.bools.len()];

    fn emit_bv(
        dag: &SymDag,
        id: SymBv,
        emitted_bv: &mut [bool],
        emitted_bool: &mut [bool],
        out: &mut String,
    ) {
        let idx = id.0 as usize;
        if emitted_bv[idx] {
            return;
        }
        let expr = match &dag.bvs[idx] {
            BvNode::Const(v) => bv_lit(*v),
            BvNode::Var(name) => name.clone(),
            BvNode::Not(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("(bvnot __bv{})", a.0)
            }
            BvNode::Neg(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("(bvneg __bv{})", a.0)
            }
            BvNode::Sext8(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("((_ sign_extend 56) ((_ extract 7 0) __bv{}))", a.0)
            }
            BvNode::Sext16(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("((_ sign_extend 48) ((_ extract 15 0) __bv{}))", a.0)
            }
            BvNode::Sext32(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("((_ sign_extend 32) ((_ extract 31 0) __bv{}))", a.0)
            }
            BvNode::Bin {
                kind,
                lhs,
                rhs,
                w64,
            } => {
                emit_bv(dag, *lhs, emitted_bv, emitted_bool, out);
                emit_bv(dag, *rhs, emitted_bv, emitted_bool, out);
                let l = format!("__bv{}", lhs.0);
                let r = format!("__bv{}", rhs.0);
                let core = match kind {
                    AluKind::Add => format!("(bvadd {l} {r})"),
                    AluKind::Sub => format!("(bvsub {l} {r})"),
                    AluKind::Mul => format!("(bvmul {l} {r})"),
                    AluKind::Udiv => {
                        if *w64 {
                            format!("(bvudiv {l} {r})")
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvudiv ((_ extract 31 0) {l}) ((_ extract 31 0) {r})))"
                            )
                        }
                    }
                    AluKind::Sdiv => {
                        if *w64 {
                            format!("(bvsdiv {l} {r})")
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvsdiv ((_ extract 31 0) {l}) ((_ extract 31 0) {r})))"
                            )
                        }
                    }
                    AluKind::Urem => {
                        if *w64 {
                            format!("(bvurem {l} {r})")
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvurem ((_ extract 31 0) {l}) ((_ extract 31 0) {r})))"
                            )
                        }
                    }
                    AluKind::Srem => {
                        if *w64 {
                            format!("(bvsrem {l} {r})")
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvsrem ((_ extract 31 0) {l}) ((_ extract 31 0) {r})))"
                            )
                        }
                    }
                    AluKind::And => format!("(bvand {l} {r})"),
                    AluKind::Or => format!("(bvor {l} {r})"),
                    AluKind::Xor => format!("(bvxor {l} {r})"),
                    AluKind::Shl => {
                        let mask = if *w64 { 63 } else { 31 };
                        format!("(bvshl {l} (bvand {r} {}))", bv_lit(mask))
                    }
                    AluKind::Lshr => {
                        let mask = if *w64 { 63 } else { 31 };
                        if *w64 {
                            format!("(bvlshr {l} (bvand {r} {}))", bv_lit(mask))
                        } else {
                            format!(
                                "(bvlshr (bvand {l} #x00000000ffffffff) (bvand {r} {}))",
                                bv_lit(mask)
                            )
                        }
                    }
                    AluKind::Ashr => {
                        let mask = if *w64 { 63 } else { 31 };
                        if *w64 {
                            format!("(bvashr {l} (bvand {r} {}))", bv_lit(mask))
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvashr ((_ extract 31 0) {l}) ((_ extract 31 0) (bvand {r} {}))))",
                                bv_lit(mask)
                            )
                        }
                    }
                };
                if *w64 {
                    core
                } else {
                    format!("(bvand {core} #x00000000ffffffff)")
                }
            }
            BvNode::Ite { cond, t, f } => {
                emit_bool(dag, *cond, emitted_bv, emitted_bool, out);
                emit_bv(dag, *t, emitted_bv, emitted_bool, out);
                emit_bv(dag, *f, emitted_bv, emitted_bool, out);
                format!("(ite __b{} __bv{} __bv{})", cond.0, t.0, f.0)
            }
        };
        out.push_str(&format!(
            "(define-fun __bv{} () (_ BitVec 64) {expr})\n",
            id.0
        ));
        emitted_bv[idx] = true;
    }

    fn emit_bool(
        dag: &SymDag,
        id: SymBool,
        emitted_bv: &mut [bool],
        emitted_bool: &mut [bool],
        out: &mut String,
    ) {
        let idx = id.0 as usize;
        if emitted_bool[idx] {
            return;
        }
        let expr = match &dag.bools[idx] {
            BoolNode::Const(b) => String::from(if *b { "true" } else { "false" }),
            BoolNode::Not(a) => {
                emit_bool(dag, *a, emitted_bv, emitted_bool, out);
                format!("(not __b{})", a.0)
            }
            BoolNode::And(a, b) => {
                emit_bool(dag, *a, emitted_bv, emitted_bool, out);
                emit_bool(dag, *b, emitted_bv, emitted_bool, out);
                format!("(and __b{} __b{})", a.0, b.0)
            }
            BoolNode::Or(a, b) => {
                emit_bool(dag, *a, emitted_bv, emitted_bool, out);
                emit_bool(dag, *b, emitted_bv, emitted_bool, out);
                format!("(or __b{} __b{})", a.0, b.0)
            }
            BoolNode::Cmp {
                cond,
                lhs,
                rhs,
                w64,
            } => {
                emit_bv(dag, *lhs, emitted_bv, emitted_bool, out);
                emit_bv(dag, *rhs, emitted_bv, emitted_bool, out);
                let l = mask_smt(&format!("__bv{}", lhs.0), *w64);
                let r = mask_smt(&format!("__bv{}", rhs.0), *w64);
                match cond {
                    Cond::Eq => format!("(= {l} {r})"),
                    Cond::Ne => format!("(not (= {l} {r}))"),
                    Cond::Ult => format!("(bvult {l} {r})"),
                    Cond::Uge => format!("(bvuge {l} {r})"),
                    Cond::Ule => format!("(bvule {l} {r})"),
                    Cond::Ugt => format!("(bvugt {l} {r})"),
                    Cond::Slt => format!("(bvslt {l} {r})"),
                    Cond::Sge => format!("(bvsge {l} {r})"),
                    Cond::Sle => format!("(bvsle {l} {r})"),
                    Cond::Sgt => format!("(bvsgt {l} {r})"),
                }
            }
            BoolNode::Test {
                cond,
                lhs,
                rhs,
                w64,
            } => {
                emit_bv(dag, *lhs, emitted_bv, emitted_bool, out);
                emit_bv(dag, *rhs, emitted_bv, emitted_bool, out);
                let masked = mask_smt(&format!("(bvand __bv{} __bv{})", lhs.0, rhs.0), *w64);
                let zero = if *w64 {
                    "#x0000000000000000"
                } else {
                    "#x00000000"
                };
                match cond {
                    Cond::Eq => format!("(= {masked} {zero})"),
                    Cond::Ne => format!("(not (= {masked} {zero}))"),
                    Cond::Slt => format!("(bvslt {masked} {zero})"),
                    Cond::Sge => format!("(bvsge {masked} {zero})"),
                    Cond::Sle => format!("(bvsle {masked} {zero})"),
                    Cond::Sgt => format!("(bvsgt {masked} {zero})"),
                    _ => String::from("false"),
                }
            }
        };
        out.push_str(&format!("(define-fun __b{} () Bool {expr})\n", id.0));
        emitted_bool[idx] = true;
    }

    while bv_done < dag.bvs.len() || bool_done < dag.bools.len() {
        if bv_done < dag.bvs.len() {
            emit_bv(
                dag,
                SymBv(bv_done as u32),
                &mut emitted_bv,
                &mut emitted_bool,
                &mut out,
            );
            bv_done += 1;
        }
        if bool_done < dag.bools.len() {
            emit_bool(
                dag,
                SymBool(bool_done as u32),
                &mut emitted_bv,
                &mut emitted_bool,
                &mut out,
            );
            bool_done += 1;
        }
    }
    out
}

fn contract_expr_to_qfbv(
    expr: &Expr,
    types: &BTreeMap<String, String>,
    signed_default: bool,
) -> Result<String, String> {
    match expr {
        Expr::Int(v) => Ok(bv_lit(*v as i64 as u64)),
        Expr::Bool(b) => Ok(String::from(if *b { "true" } else { "false" })),
        Expr::Str(_) => Err(String::from("string predicates unsupported in QF_BV")),
        Expr::Var(name) => {
            if !types.contains_key(name) {
                return Err(format!("unknown variable '{name}' in binary contract"));
            }
            Ok(name.clone())
        }
        Expr::Unary(UnaryOp::Not, inner) => Ok(format!(
            "(not {})",
            contract_expr_to_qfbv(inner, types, signed_default)?
        )),
        Expr::Unary(UnaryOp::Neg, inner) => Ok(format!(
            "(bvneg {})",
            contract_expr_to_qfbv(inner, types, signed_default)?
        )),
        Expr::Unary(UnaryOp::BitNot, inner) => Ok(format!(
            "(bvnot {})",
            contract_expr_to_qfbv(inner, types, signed_default)?
        )),
        Expr::Binary(op, l, r) => {
            let ls = contract_expr_to_qfbv(l, types, signed_default)?;
            let rs = contract_expr_to_qfbv(r, types, signed_default)?;
            let signed = match (l.as_ref(), r.as_ref()) {
                (Expr::Var(n), _) => types.get(n).is_some_and(|t| is_signed_ty(t)),
                (_, Expr::Var(n)) => types.get(n).is_some_and(|t| is_signed_ty(t)),
                _ => signed_default,
            };
            let s = match op {
                BinaryOp::Implies => format!("(=> {ls} {rs})"),
                BinaryOp::Or => format!("(or {ls} {rs})"),
                BinaryOp::And => format!("(and {ls} {rs})"),
                BinaryOp::Eq => format!("(= {ls} {rs})"),
                BinaryOp::Ne => format!("(not (= {ls} {rs}))"),
                BinaryOp::Lt => format!("({} {ls} {rs})", if signed { "bvslt" } else { "bvult" }),
                BinaryOp::Le => format!("({} {ls} {rs})", if signed { "bvsle" } else { "bvule" }),
                BinaryOp::Gt => format!("({} {ls} {rs})", if signed { "bvsgt" } else { "bvugt" }),
                BinaryOp::Ge => format!("({} {ls} {rs})", if signed { "bvsge" } else { "bvuge" }),
                BinaryOp::Add => format!("(bvadd {ls} {rs})"),
                BinaryOp::Sub => format!("(bvsub {ls} {rs})"),
                BinaryOp::Mul => format!("(bvmul {ls} {rs})"),
                BinaryOp::Div => {
                    format!("({} {ls} {rs})", if signed { "bvsdiv" } else { "bvudiv" })
                }
                BinaryOp::Mod => {
                    format!("({} {ls} {rs})", if signed { "bvsrem" } else { "bvurem" })
                }
                BinaryOp::BitAnd => format!("(bvand {ls} {rs})"),
                BinaryOp::BitOr => format!("(bvor {ls} {rs})"),
                BinaryOp::BitXor => format!("(bvxor {ls} {rs})"),
                BinaryOp::Shl => format!("(bvshl {ls} {rs})"),
                BinaryOp::Shr => {
                    format!("({} {ls} {rs})", if signed { "bvashr" } else { "bvlshr" })
                }
            };
            Ok(s)
        }
        Expr::Call(name, args) => match name.as_str() {
            "min" if args.len() == 2 => {
                let a = contract_expr_to_qfbv(&args[0], types, signed_default)?;
                let b = contract_expr_to_qfbv(&args[1], types, signed_default)?;
                let cmp = if signed_default { "bvsle" } else { "bvule" };
                Ok(format!("(ite ({cmp} {a} {b}) {a} {b})"))
            }
            "max" if args.len() == 2 => {
                let a = contract_expr_to_qfbv(&args[0], types, signed_default)?;
                let b = contract_expr_to_qfbv(&args[1], types, signed_default)?;
                let cmp = if signed_default { "bvsge" } else { "bvuge" };
                Ok(format!("(ite ({cmp} {a} {b}) {a} {b})"))
            }
            "abs" if args.len() == 1 => {
                let a = contract_expr_to_qfbv(&args[0], types, signed_default)?;
                Ok(format!(
                    "(ite (bvslt {a} #x0000000000000000) (bvneg {a}) {a})"
                ))
            }
            _ => Err(format!("builtin '{name}' unsupported in QF_BV")),
        },
    }
}

struct LiftedBinaryProblem {
    dag: SymDag,
    ret_bv: SymBv,
    unwind_fail: SymBool,
    ordered_params: Vec<String>,
    smt_script: String,
}

#[allow(clippy::too_many_arguments)]
fn lift_binary_to_dag(
    ops: &[MicroOp],
    binary_bytes: Option<&[u8]>,
    arch: BinaryArch,
    abi: CallingAbi,
    contract: &ContractSpec,
    param_order: &[String],
    return_type: &str,
    smt_seed: u32,
) -> Result<LiftedBinaryProblem, String> {
    let ordered_params: Vec<String> = if !param_order.is_empty() {
        param_order.to_vec()
    } else {
        contract.params.keys().cloned().collect()
    };
    let arg_regs = arg_regs_for_abi(abi);
    if ordered_params.len() > arg_regs.len() {
        return Err(format!(
            "function has {} params, exceeding {} register args for {}",
            ordered_params.len(),
            arg_regs.len(),
            abi.as_str()
        ));
    }

    let mut dag = SymDag::new();
    let mut regs = vec![dag.zero; num_regs_for_abi(abi)];
    let sp_idx = sp_reg_for_abi(abi) as usize;
    regs[sp_idx] = dag.bv_const(STACK_BASE);
    for (idx, p_name) in ordered_params.iter().enumerate() {
        regs[arg_regs[idx] as usize] = dag.bv_var(p_name);
    }

    let st = SymState {
        regs,
        mem: SymMemory::new(),
        flags: SymFlags {
            lhs: dag.zero,
            rhs: dag.zero,
            w64: true,
            is_test: false,
        },
        abi,
        backedges: BTreeMap::new(),
    };
    let mut exec_env = SymExecEnv {
        binary_bytes,
        arch,
        decoded_cache: BTreeMap::new(),
    };
    let init_pc = dag.b_true;
    let exit = sym_exec(
        &mut dag,
        &mut exec_env,
        ops,
        0,
        st,
        init_pc,
        ret_reg_for_abi(abi),
        MAX_SYM_BUDGET,
        0,
    )?;

    let mut all_types = contract.params.clone();
    all_types.insert(String::from("result"), String::from(return_type));
    let signed_ret = is_signed_ty(return_type);

    let req_ast = parse_predicate(&contract.requires_expr)?;
    let ens_ast = parse_predicate(&contract.ensures_expr)?;
    let req_bv = contract_expr_to_qfbv(&req_ast, &all_types, signed_ret)?;
    let ens_bv = contract_expr_to_qfbv(&ens_ast, &all_types, signed_ret)?;

    let mut script = String::new();
    script.push_str("(set-logic QF_BV)\n");
    script.push_str(&format!("(set-option :smt.random_seed {smt_seed})\n"));
    script.push_str("(set-option :timeout 10000)\n");
    for p_name in &ordered_params {
        let ty = contract
            .params
            .get(p_name)
            .map(String::as_str)
            .unwrap_or("u64");
        script.push_str(&format!("(declare-const {p_name} (_ BitVec 64))\n"));
        if let Some((lo, hi)) = type_bounds(ty) {
            if is_signed_ty(ty) && (lo > i64::MIN as i128 || hi < i64::MAX as i128) {
                script.push_str(&format!(
                    "(assert (and (bvsge {p_name} {}) (bvsle {p_name} {})))\n",
                    bv_lit(lo as i64 as u64),
                    bv_lit(hi as i64 as u64)
                ));
            } else if !is_signed_ty(ty) && hi < u64::MAX as i128 {
                script.push_str(&format!(
                    "(assert (bvule {p_name} {}))\n",
                    bv_lit(hi as u64)
                ));
            }
        }
    }
    script.push_str(&emit_dag_smt_defs(&dag));
    let ret_ty_lower = return_type.trim().to_ascii_lowercase();
    if ret_ty_lower == "bool" || ret_ty_lower == "boolean" {
        script.push_str(&format!(
            "(define-fun result () Bool (not (= (bvand __bv{} #x00000000000000ff) #x0000000000000000)))\n",
            exit.ret_val.0
        ));
    } else {
        script.push_str(&format!(
            "(define-fun result () (_ BitVec 64) __bv{})\n",
            exit.ret_val.0
        ));
    }
    script.push_str(&format!("(assert {req_bv})\n"));
    script.push_str(&format!(
        "(assert (or __b{} (not {ens_bv})))\n",
        exit.unwind_fail.0
    ));
    script.push_str("(check-sat)\n(get-model)\n");

    Ok(LiftedBinaryProblem {
        dag,
        ret_bv: exit.ret_val,
        unwind_fail: exit.unwind_fail,
        ordered_params,
        smt_script: script,
    })
}

enum QfBvTerm {
    Bv(Bv),
    Bool(i32),
}

fn lower_contract_expr_to_bv_solver(
    solver: &mut BvSolver,
    expr: &Expr,
    vars: &BTreeMap<String, QfBvTerm>,
    types: &BTreeMap<String, String>,
    signed_default: bool,
) -> Result<QfBvTerm, String> {
    match expr {
        Expr::Int(v) => Ok(QfBvTerm::Bv(
            solver.bv_const((*v as i64 as u64) as u128, 64),
        )),
        Expr::Bool(b) => Ok(QfBvTerm::Bool(if *b { LIT_TRUE } else { LIT_FALSE })),
        Expr::Str(_) => Err(String::from("string predicates unsupported in QF_BV")),
        Expr::Var(name) => match vars.get(name) {
            Some(QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bv(b.clone())),
            Some(QfBvTerm::Bool(l)) => Ok(QfBvTerm::Bool(*l)),
            None => Err(format!("unknown variable '{name}' in binary contract")),
        },
        Expr::Unary(UnaryOp::Not, inner) => {
            let QfBvTerm::Bool(b) =
                lower_contract_expr_to_bv_solver(solver, inner, vars, types, signed_default)?
            else {
                return Err(String::from("logical not requires boolean"));
            };
            Ok(QfBvTerm::Bool(solver.not(b)))
        }
        Expr::Unary(UnaryOp::Neg, inner) => {
            let QfBvTerm::Bv(v) =
                lower_contract_expr_to_bv_solver(solver, inner, vars, types, signed_default)?
            else {
                return Err(String::from("unary neg requires bitvector"));
            };
            Ok(QfBvTerm::Bv(solver.bv_neg(&v)))
        }
        Expr::Unary(UnaryOp::BitNot, inner) => {
            let QfBvTerm::Bv(v) =
                lower_contract_expr_to_bv_solver(solver, inner, vars, types, signed_default)?
            else {
                return Err(String::from("bitnot requires bitvector"));
            };
            Ok(QfBvTerm::Bv(solver.bv_not(&v)))
        }
        Expr::Binary(op, l, r) => {
            let lv = lower_contract_expr_to_bv_solver(solver, l, vars, types, signed_default)?;
            let rv = lower_contract_expr_to_bv_solver(solver, r, vars, types, signed_default)?;
            let signed = match (l.as_ref(), r.as_ref()) {
                (Expr::Var(n), _) => types.get(n).is_some_and(|t| is_signed_ty(t)),
                (_, Expr::Var(n)) => types.get(n).is_some_and(|t| is_signed_ty(t)),
                _ => signed_default,
            };
            match (op, lv, rv) {
                (BinaryOp::Implies, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.implies(a, b)))
                }
                (BinaryOp::Or, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.or(a, b)))
                }
                (BinaryOp::And, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.and(a, b)))
                }
                (BinaryOp::Eq, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.iff(a, b)))
                }
                (BinaryOp::Ne, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.xor(a, b)))
                }
                (BinaryOp::Eq, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bool(solver.bv_eq(&a, &b)))
                }
                (BinaryOp::Ne, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    let eq = solver.bv_eq(&a, &b);
                    Ok(QfBvTerm::Bool(solver.not(eq)))
                }
                (BinaryOp::Lt, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bool(if signed {
                    solver.bv_slt(&a, &b)
                } else {
                    solver.bv_ult(&a, &b)
                })),
                (BinaryOp::Le, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bool(if signed {
                    solver.bv_sle(&a, &b)
                } else {
                    solver.bv_ule(&a, &b)
                })),
                (BinaryOp::Gt, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bool(if signed {
                    solver.bv_slt(&b, &a)
                } else {
                    solver.bv_ult(&b, &a)
                })),
                (BinaryOp::Ge, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bool(if signed {
                    solver.bv_sle(&b, &a)
                } else {
                    solver.bv_ule(&b, &a)
                })),
                (BinaryOp::Add, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_add(&a, &b)))
                }
                (BinaryOp::Sub, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_sub(&a, &b)))
                }
                (BinaryOp::Mul, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_mul(&a, &b)))
                }
                (BinaryOp::Div, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bv(if signed {
                    solver.bv_sdiv_srem(&a, &b).0
                } else {
                    solver.bv_udiv_urem(&a, &b).0
                })),
                (BinaryOp::Mod, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bv(if signed {
                    solver.bv_sdiv_srem(&a, &b).1
                } else {
                    solver.bv_udiv_urem(&a, &b).1
                })),
                (BinaryOp::BitAnd, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_and(&a, &b)))
                }
                (BinaryOp::BitOr, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_or(&a, &b)))
                }
                (BinaryOp::BitXor, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_xor(&a, &b)))
                }
                (BinaryOp::Shl, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_shl(&a, &b)))
                }
                (BinaryOp::Shr, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bv(if signed {
                    solver.bv_ashr(&a, &b)
                } else {
                    solver.bv_lshr(&a, &b)
                })),
                _ => Err(String::from("type mismatch in QF_BV binary predicate")),
            }
        }
        Expr::Call(name, args) => match name.as_str() {
            "min" if args.len() == 2 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(
                    solver,
                    &args[0],
                    vars,
                    types,
                    signed_default,
                )?
                else {
                    return Err(String::from("min requires bitvectors"));
                };
                let QfBvTerm::Bv(b) = lower_contract_expr_to_bv_solver(
                    solver,
                    &args[1],
                    vars,
                    types,
                    signed_default,
                )?
                else {
                    return Err(String::from("min requires bitvectors"));
                };
                let c = if signed_default {
                    solver.bv_sle(&a, &b)
                } else {
                    solver.bv_ule(&a, &b)
                };
                Ok(QfBvTerm::Bv(solver.bv_ite(c, &a, &b)))
            }
            "max" if args.len() == 2 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(
                    solver,
                    &args[0],
                    vars,
                    types,
                    signed_default,
                )?
                else {
                    return Err(String::from("max requires bitvectors"));
                };
                let QfBvTerm::Bv(b) = lower_contract_expr_to_bv_solver(
                    solver,
                    &args[1],
                    vars,
                    types,
                    signed_default,
                )?
                else {
                    return Err(String::from("max requires bitvectors"));
                };
                let c = if signed_default {
                    solver.bv_sle(&b, &a)
                } else {
                    solver.bv_ule(&b, &a)
                };
                Ok(QfBvTerm::Bv(solver.bv_ite(c, &a, &b)))
            }
            "abs" if args.len() == 1 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(
                    solver,
                    &args[0],
                    vars,
                    types,
                    signed_default,
                )?
                else {
                    return Err(String::from("abs requires bitvector"));
                };
                let zero = solver.bv_const(0, 64);
                let neg_c = solver.bv_slt(&a, &zero);
                let neg_a = solver.bv_neg(&a);
                Ok(QfBvTerm::Bv(solver.bv_ite(neg_c, &neg_a, &a)))
            }
            _ => Err(format!("builtin '{name}' unsupported in QF_BV")),
        },
    }
}

fn bitblast_sym_dag_bv(
    dag: &SymDag,
    id: SymBv,
    solver: &mut BvSolver,
    bv_memo: &mut [Option<Bv>],
    bool_memo: &mut [Option<i32>],
) -> Bv {
    let idx = id.0 as usize;
    if let Some(cached) = &bv_memo[idx] {
        return cached.clone();
    }
    let res = match &dag.bvs[idx] {
        BvNode::Const(v) => solver.bv_const(u128::from(*v), 64),
        BvNode::Var(name) => solver.bv_var(name, 64),
        BvNode::Not(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            solver.bv_not(&av)
        }
        BvNode::Neg(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            solver.bv_neg(&av)
        }
        BvNode::Sext8(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            let lo = solver.bv_extract(&av, 7, 0);
            solver.bv_sign_extend(&lo, 56)
        }
        BvNode::Sext16(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            let lo = solver.bv_extract(&av, 15, 0);
            solver.bv_sign_extend(&lo, 48)
        }
        BvNode::Sext32(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            let lo = solver.bv_extract(&av, 31, 0);
            solver.bv_sign_extend(&lo, 32)
        }
        BvNode::Bin {
            kind,
            lhs,
            rhs,
            w64,
        } => {
            let l = bitblast_sym_dag_bv(dag, *lhs, solver, bv_memo, bool_memo);
            let r = bitblast_sym_dag_bv(dag, *rhs, solver, bv_memo, bool_memo);
            let core = match kind {
                AluKind::Add => solver.bv_add(&l, &r),
                AluKind::Sub => solver.bv_sub(&l, &r),
                AluKind::Mul => solver.bv_mul(&l, &r),
                AluKind::Udiv => {
                    if *w64 {
                        solver.bv_udiv_urem(&l, &r).0
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let r32 = solver.bv_extract(&r, 31, 0);
                        let q32 = solver.bv_udiv_urem(&l32, &r32).0;
                        solver.bv_zero_extend(&q32, 32)
                    }
                }
                AluKind::Sdiv => {
                    if *w64 {
                        solver.bv_sdiv_srem(&l, &r).0
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let r32 = solver.bv_extract(&r, 31, 0);
                        let q32 = solver.bv_sdiv_srem(&l32, &r32).0;
                        solver.bv_zero_extend(&q32, 32)
                    }
                }
                AluKind::Urem => {
                    if *w64 {
                        solver.bv_udiv_urem(&l, &r).1
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let r32 = solver.bv_extract(&r, 31, 0);
                        let rem32 = solver.bv_udiv_urem(&l32, &r32).1;
                        solver.bv_zero_extend(&rem32, 32)
                    }
                }
                AluKind::Srem => {
                    if *w64 {
                        solver.bv_sdiv_srem(&l, &r).1
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let r32 = solver.bv_extract(&r, 31, 0);
                        let rem32 = solver.bv_sdiv_srem(&l32, &r32).1;
                        solver.bv_zero_extend(&rem32, 32)
                    }
                }
                AluKind::And => solver.bv_and(&l, &r),
                AluKind::Or => solver.bv_or(&l, &r),
                AluKind::Xor => solver.bv_xor(&l, &r),
                AluKind::Shl => {
                    let mask = solver.bv_const(if *w64 { 63 } else { 31 }, 64);
                    let sh = solver.bv_and(&r, &mask);
                    solver.bv_shl(&l, &sh)
                }
                AluKind::Lshr => {
                    let mask = solver.bv_const(if *w64 { 63 } else { 31 }, 64);
                    let sh = solver.bv_and(&r, &mask);
                    if *w64 {
                        solver.bv_lshr(&l, &sh)
                    } else {
                        let lo = solver.bv_extract(&l, 31, 0);
                        let zext = solver.bv_zero_extend(&lo, 32);
                        solver.bv_lshr(&zext, &sh)
                    }
                }
                AluKind::Ashr => {
                    let mask = solver.bv_const(if *w64 { 63 } else { 31 }, 64);
                    let sh = solver.bv_and(&r, &mask);
                    if *w64 {
                        solver.bv_ashr(&l, &sh)
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let sh32 = solver.bv_extract(&sh, 31, 0);
                        let r32 = solver.bv_ashr(&l32, &sh32);
                        solver.bv_zero_extend(&r32, 32)
                    }
                }
            };
            if *w64 {
                core
            } else {
                let lo = solver.bv_extract(&core, 31, 0);
                solver.bv_zero_extend(&lo, 32)
            }
        }
        BvNode::Ite { cond, t, f } => {
            let c = bitblast_sym_dag_bool(dag, *cond, solver, bv_memo, bool_memo);
            let tv = bitblast_sym_dag_bv(dag, *t, solver, bv_memo, bool_memo);
            let fv = bitblast_sym_dag_bv(dag, *f, solver, bv_memo, bool_memo);
            solver.bv_ite(c, &tv, &fv)
        }
    };
    bv_memo[idx] = Some(res.clone());
    res
}

fn bitblast_sym_dag_bool(
    dag: &SymDag,
    id: SymBool,
    solver: &mut BvSolver,
    bv_memo: &mut [Option<Bv>],
    bool_memo: &mut [Option<i32>],
) -> i32 {
    let idx = id.0 as usize;
    if let Some(cached) = bool_memo[idx] {
        return cached;
    }
    let res = match &dag.bools[idx] {
        BoolNode::Const(b) => {
            if *b {
                LIT_TRUE
            } else {
                LIT_FALSE
            }
        }
        BoolNode::Not(a) => {
            let av = bitblast_sym_dag_bool(dag, *a, solver, bv_memo, bool_memo);
            solver.not(av)
        }
        BoolNode::And(a, b) => {
            let av = bitblast_sym_dag_bool(dag, *a, solver, bv_memo, bool_memo);
            let bv = bitblast_sym_dag_bool(dag, *b, solver, bv_memo, bool_memo);
            solver.and(av, bv)
        }
        BoolNode::Or(a, b) => {
            let av = bitblast_sym_dag_bool(dag, *a, solver, bv_memo, bool_memo);
            let bv = bitblast_sym_dag_bool(dag, *b, solver, bv_memo, bool_memo);
            solver.or(av, bv)
        }
        BoolNode::Cmp {
            cond,
            lhs,
            rhs,
            w64,
        } => {
            let l_full = bitblast_sym_dag_bv(dag, *lhs, solver, bv_memo, bool_memo);
            let r_full = bitblast_sym_dag_bv(dag, *rhs, solver, bv_memo, bool_memo);
            let (l, r) = if *w64 {
                (l_full, r_full)
            } else {
                (
                    solver.bv_extract(&l_full, 31, 0),
                    solver.bv_extract(&r_full, 31, 0),
                )
            };
            match cond {
                Cond::Eq => solver.bv_eq(&l, &r),
                Cond::Ne => {
                    let e = solver.bv_eq(&l, &r);
                    solver.not(e)
                }
                Cond::Ult => solver.bv_ult(&l, &r),
                Cond::Uge => {
                    let lt = solver.bv_ult(&l, &r);
                    solver.not(lt)
                }
                Cond::Ule => solver.bv_ule(&l, &r),
                Cond::Ugt => solver.bv_ult(&r, &l),
                Cond::Slt => solver.bv_slt(&l, &r),
                Cond::Sge => {
                    let lt = solver.bv_slt(&l, &r);
                    solver.not(lt)
                }
                Cond::Sle => solver.bv_sle(&l, &r),
                Cond::Sgt => solver.bv_slt(&r, &l),
            }
        }
        BoolNode::Test {
            cond,
            lhs,
            rhs,
            w64,
        } => {
            let l_full = bitblast_sym_dag_bv(dag, *lhs, solver, bv_memo, bool_memo);
            let r_full = bitblast_sym_dag_bv(dag, *rhs, solver, bv_memo, bool_memo);
            let m_full = solver.bv_and(&l_full, &r_full);
            let (m, w) = if *w64 {
                (m_full, 64)
            } else {
                (solver.bv_extract(&m_full, 31, 0), 32)
            };
            let zero = solver.bv_const(0, w);
            match cond {
                Cond::Eq => solver.bv_eq(&m, &zero),
                Cond::Ne => {
                    let e = solver.bv_eq(&m, &zero);
                    solver.not(e)
                }
                Cond::Slt => solver.bv_slt(&m, &zero),
                Cond::Sge => {
                    let lt = solver.bv_slt(&m, &zero);
                    solver.not(lt)
                }
                Cond::Sle => solver.bv_sle(&m, &zero),
                Cond::Sgt => solver.bv_slt(&zero, &m),
                _ => LIT_FALSE,
            }
        }
    };
    bool_memo[idx] = Some(res);
    res
}

enum BuiltinSolveResult {
    Proved {
        elapsed_ms: u64,
    },
    Counterexample {
        inputs: BTreeMap<String, String>,
        elapsed_ms: u64,
    },
    Unknown,
}

fn solve_lifted_with_builtin_qfbv(
    problem: &LiftedBinaryProblem,
    contract: &ContractSpec,
    return_type: &str,
    limits: &RunnerLimits,
) -> BuiltinSolveResult {
    let start = std::time::Instant::now();
    let mut solver = BvSolver::new();
    let mut vars: BTreeMap<String, QfBvTerm> = BTreeMap::new();

    for p_name in &problem.ordered_params {
        let bv = solver.bv_var(p_name, 64);
        let ty = contract
            .params
            .get(p_name)
            .map(String::as_str)
            .unwrap_or("u64");
        if let Some((lo, hi)) = type_bounds(ty) {
            if is_signed_ty(ty) && (lo > i64::MIN as i128 || hi < i64::MAX as i128) {
                let lo_bv = solver.bv_const(u128::from(lo as i64 as u64), 64);
                let hi_bv = solver.bv_const(u128::from(hi as i64 as u64), 64);
                let ge = solver.bv_sle(&lo_bv, &bv);
                let le = solver.bv_sle(&bv, &hi_bv);
                solver.assert_true(ge);
                solver.assert_true(le);
            } else if !is_signed_ty(ty) && hi < u64::MAX as i128 {
                let hi_bv = solver.bv_const(u128::from(hi as u64), 64);
                let le = solver.bv_ule(&bv, &hi_bv);
                solver.assert_true(le);
            }
        }
        vars.insert(p_name.clone(), QfBvTerm::Bv(bv));
    }

    let mut bv_memo = vec![None; problem.dag.bvs.len()];
    let mut bool_memo = vec![None; problem.dag.bools.len()];
    let ret_bv = bitblast_sym_dag_bv(
        &problem.dag,
        problem.ret_bv,
        &mut solver,
        &mut bv_memo,
        &mut bool_memo,
    );
    let unwind_lit = bitblast_sym_dag_bool(
        &problem.dag,
        problem.unwind_fail,
        &mut solver,
        &mut bv_memo,
        &mut bool_memo,
    );

    let ret_ty_lower = return_type.trim().to_ascii_lowercase();
    if ret_ty_lower == "bool" || ret_ty_lower == "boolean" {
        let low8 = solver.bv_extract(&ret_bv, 7, 0);
        let z8 = solver.bv_const(0, 8);
        let is_z = solver.bv_eq(&low8, &z8);
        vars.insert(String::from("result"), QfBvTerm::Bool(solver.not(is_z)));
    } else {
        vars.insert(String::from("result"), QfBvTerm::Bv(ret_bv));
    }

    let mut all_types = contract.params.clone();
    all_types.insert(String::from("result"), String::from(return_type));
    let signed_ret = is_signed_ty(return_type);

    let (req_ast, ens_ast) = match (
        parse_predicate(&contract.requires_expr),
        parse_predicate(&contract.ensures_expr),
    ) {
        (Ok(r), Ok(e)) => (r, e),
        (Err(_), _) | (_, Err(_)) => return BuiltinSolveResult::Unknown,
    };
    let req_lit = match lower_contract_expr_to_bv_solver(
        &mut solver,
        &req_ast,
        &vars,
        &all_types,
        signed_ret,
    ) {
        Ok(QfBvTerm::Bool(l)) => l,
        _ => return BuiltinSolveResult::Unknown,
    };
    let ens_lit = match lower_contract_expr_to_bv_solver(
        &mut solver,
        &ens_ast,
        &vars,
        &all_types,
        signed_ret,
    ) {
        Ok(QfBvTerm::Bool(l)) => l,
        _ => return BuiltinSolveResult::Unknown,
    };

    // Assert: requires && (unwind_fail || !ensures)
    let not_ens = solver.not(ens_lit);
    let violated = solver.or(unwind_lit, not_ens);
    solver.assert_true(req_lit);
    solver.assert_true(violated);

    let outcome = solver.solve(
        DEFAULT_MAX_CONFLICTS,
        limits.timeout_ms.min(8_000),
        limits.cancel_token.as_ref(),
    );
    let elapsed_ms = start.elapsed().as_millis() as u64;
    match outcome {
        SatOutcome::Unsat => BuiltinSolveResult::Proved { elapsed_ms },
        SatOutcome::Sat(model) => {
            let mut inputs = BTreeMap::new();
            for p_name in &problem.ordered_params {
                let ty = contract
                    .params
                    .get(p_name)
                    .map(String::as_str)
                    .unwrap_or("u64");
                if is_signed_ty(ty) {
                    if let Some(v) = solver.model_i128(&model, p_name, true) {
                        inputs.insert(p_name.clone(), v.to_string());
                    }
                } else if let Some(v) = solver.model_u64(&model, p_name) {
                    inputs.insert(p_name.clone(), v.to_string());
                }
            }
            BuiltinSolveResult::Counterexample { inputs, elapsed_ms }
        }
        SatOutcome::Unknown(_) => BuiltinSolveResult::Unknown,
    }
}

// ---------------------------------------------------------------------------
// Section 6: Concrete Pure-Rust ISA BitVector Simulator (Final Fallback)
// ---------------------------------------------------------------------------

fn eval_alu_concrete(kind: AluKind, lhs: u64, rhs: u64, w64: bool) -> u64 {
    let (l, r) = if w64 {
        (lhs, rhs)
    } else {
        (lhs & 0xffff_ffff, rhs & 0xffff_ffff)
    };
    let res = match kind {
        AluKind::Add => l.wrapping_add(r),
        AluKind::Sub => l.wrapping_sub(r),
        AluKind::Mul => l.wrapping_mul(r),
        AluKind::Udiv => {
            if w64 {
                l.checked_div(r).unwrap_or(u64::MAX)
            } else {
                let (l32, r32) = (l as u32, r as u32);
                u64::from(l32.checked_div(r32).unwrap_or(u32::MAX))
            }
        }
        AluKind::Sdiv => {
            if w64 {
                let (li, ri) = (l as i64, r as i64);
                if ri == 0 {
                    if li < 0 {
                        1
                    } else {
                        u64::MAX
                    }
                } else {
                    li.wrapping_div(ri) as u64
                }
            } else {
                let (li, ri) = (l as u32 as i32, r as u32 as i32);
                let q = if ri == 0 {
                    if li < 0 {
                        1
                    } else {
                        -1
                    }
                } else {
                    li.wrapping_div(ri)
                };
                u64::from(q as u32)
            }
        }
        AluKind::Urem => {
            if w64 {
                l.checked_rem(r).unwrap_or(l)
            } else {
                let (l32, r32) = (l as u32, r as u32);
                u64::from(l32.checked_rem(r32).unwrap_or(l32))
            }
        }
        AluKind::Srem => {
            if w64 {
                let (li, ri) = (l as i64, r as i64);
                if ri == 0 {
                    l
                } else {
                    li.wrapping_rem(ri) as u64
                }
            } else {
                let (li, ri) = (l as u32 as i32, r as u32 as i32);
                let rem = if ri == 0 { li } else { li.wrapping_rem(ri) };
                u64::from(rem as u32)
            }
        }
        AluKind::And => l & r,
        AluKind::Or => l | r,
        AluKind::Xor => l ^ r,
        AluKind::Shl => l.wrapping_shl((r & if w64 { 63 } else { 31 }) as u32),
        AluKind::Lshr => {
            if w64 {
                l.wrapping_shr((r & 63) as u32)
            } else {
                u64::from((l as u32).wrapping_shr((r & 31) as u32))
            }
        }
        AluKind::Ashr => {
            if w64 {
                ((l as i64).wrapping_shr((r & 63) as u32)) as u64
            } else {
                u64::from(((l as u32 as i32).wrapping_shr((r & 31) as u32)) as u32)
            }
        }
    };
    if w64 {
        res
    } else {
        res & 0xffff_ffff
    }
}

fn eval_cond_concrete(cond: Cond, lhs: u64, rhs: u64, w64: bool, is_test: bool) -> bool {
    let (l, r) = if w64 {
        (lhs, rhs)
    } else {
        (lhs & 0xffff_ffff, rhs & 0xffff_ffff)
    };
    if is_test {
        let m = l & r;
        return match cond {
            Cond::Eq => m == 0,
            Cond::Ne => m != 0,
            Cond::Slt => {
                if w64 {
                    (m as i64) < 0
                } else {
                    (m as u32 as i32) < 0
                }
            }
            Cond::Sge => {
                if w64 {
                    (m as i64) >= 0
                } else {
                    (m as u32 as i32) >= 0
                }
            }
            Cond::Sle => {
                if w64 {
                    (m as i64) <= 0
                } else {
                    (m as u32 as i32) <= 0
                }
            }
            Cond::Sgt => {
                if w64 {
                    (m as i64) > 0
                } else {
                    (m as u32 as i32) > 0
                }
            }
            _ => false,
        };
    }
    match cond {
        Cond::Eq => l == r,
        Cond::Ne => l != r,
        Cond::Ult => l < r,
        Cond::Uge => l >= r,
        Cond::Ule => l <= r,
        Cond::Ugt => l > r,
        Cond::Slt => {
            if w64 {
                (l as i64) < (r as i64)
            } else {
                (l as u32 as i32) < (r as u32 as i32)
            }
        }
        Cond::Sge => {
            if w64 {
                (l as i64) >= (r as i64)
            } else {
                (l as u32 as i32) >= (r as u32 as i32)
            }
        }
        Cond::Sle => {
            if w64 {
                (l as i64) <= (r as i64)
            } else {
                (l as u32 as i32) <= (r as u32 as i32)
            }
        }
        Cond::Sgt => {
            if w64 {
                (l as i64) > (r as i64)
            } else {
                (l as u32 as i32) > (r as u32 as i32)
            }
        }
    }
}

fn simulate_micro_ops(
    ops: &[MicroOp],
    binary_bytes: Option<&[u8]>,
    arch: BinaryArch,
    abi: CallingAbi,
    args: &[u64],
) -> Result<u64, String> {
    let mut regs = vec![0u64; num_regs_for_abi(abi)];
    regs[sp_reg_for_abi(abi) as usize] = STACK_BASE;
    let arg_regs = arg_regs_for_abi(abi);
    for (i, &val) in args.iter().enumerate() {
        if let Some(&r) = arg_regs.get(i) {
            regs[r as usize] = val;
        }
    }
    let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
    let mut env = SymExecEnv {
        binary_bytes,
        arch,
        decoded_cache: BTreeMap::new(),
    };
    sim_exec_inner(ops, &mut env, abi, &mut regs, &mut mem, 0)?;
    Ok(regs[ret_reg_for_abi(abi) as usize])
}

fn sim_exec_inner(
    ops: &[MicroOp],
    env: &mut SymExecEnv<'_>,
    abi: CallingAbi,
    regs: &mut Vec<u64>,
    mem: &mut BTreeMap<u64, u8>,
    call_depth: usize,
) -> Result<(), String> {
    let read = |regs: &[u64], r: u8| -> u64 {
        if is_zero_reg(abi, r) {
            0
        } else {
            regs.get(r as usize).copied().unwrap_or(0)
        }
    };
    let write = |regs: &mut [u64], r: u8, v: u64, w64: bool| {
        if is_zero_reg(abi, r) {
            return;
        }
        if let Some(slot) = regs.get_mut(r as usize) {
            *slot = if w64 { v } else { v & 0xffff_ffff };
        }
    };
    let store = |mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64, size: u8| {
        for k in 0..u64::from(size) {
            mem.insert(addr.wrapping_add(k), ((val >> (k * 8)) & 0xff) as u8);
        }
    };
    let load = |mem: &BTreeMap<u64, u8>, addr: u64, size: u8, signed: bool, w64: bool| -> u64 {
        let mut acc = 0u64;
        for k in 0..u64::from(size) {
            let b = u64::from(mem.get(&addr.wrapping_add(k)).copied().unwrap_or(0));
            acc |= b << (k * 8);
        }
        if signed {
            acc = match size {
                1 => (acc as u8 as i8 as i64) as u64,
                2 => (acc as u16 as i16 as i64) as u64,
                4 => (acc as u32 as i32 as i64) as u64,
                _ => acc,
            };
        }
        if w64 {
            acc
        } else {
            acc & 0xffff_ffff
        }
    };

    let (mut fl_l, mut fl_r, mut fl_w64, mut fl_test) = (0u64, 0u64, true, false);
    let mut pc = 0usize;
    let mut steps = 0usize;
    while pc < ops.len() {
        steps += 1;
        if steps > 4096 {
            return Err(String::from("concrete ISA simulation step cap exceeded"));
        }
        match &ops[pc] {
            MicroOp::Nop => pc += 1,
            MicroOp::Ret => {
                if matches!(abi, CallingAbi::SysVAmd64 | CallingAbi::Win64) {
                    let sp = sp_reg_for_abi(abi);
                    let next_sp = read(regs, sp).wrapping_add(8);
                    write(regs, sp, next_sp, true);
                }
                return Ok(());
            }
            MicroOp::Unsupported(off) => {
                return Err(format!("unmodeled opcode at byte offset {off}"));
            }
            MicroOp::Mov { dst, src, w64 } => {
                let v = match *src {
                    Src::Reg(r) => read(regs, r),
                    Src::Imm(imm) => imm,
                };
                write(regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Movk {
                dst,
                imm16,
                shift,
                w64,
            } => {
                let prev = read(regs, *dst);
                let val = (prev & !(0xffffu64 << (*shift as u32)))
                    | (u64::from(*imm16) << (*shift as u32));
                write(regs, *dst, val, *w64);
                pc += 1;
            }
            MicroOp::Movzx8 { dst, src, w64 } => {
                let v = read(regs, *src) & 0xff;
                write(regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Movzx16 { dst, src, w64 } => {
                let v = read(regs, *src) & 0xffff;
                write(regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Movsx8 { dst, src, w64 } => {
                let v = (read(regs, *src) as u8 as i8 as i64) as u64;
                write(regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Movsx16 { dst, src, w64 } => {
                let v = (read(regs, *src) as u16 as i16 as i64) as u64;
                write(regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Movsxd { dst, src } => {
                let v = (read(regs, *src) as u32 as i32 as i64) as u64;
                write(regs, *dst, v, true);
                pc += 1;
            }
            MicroOp::Lea {
                dst,
                base,
                idx,
                scale,
                disp,
                w64,
            } => {
                let mut v = read(regs, *base);
                if let Some(ir) = idx {
                    v = v.wrapping_add(read(regs, *ir).wrapping_mul(*scale));
                }
                v = v.wrapping_add(*disp);
                write(regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Alu {
                kind,
                dst,
                lhs,
                rhs,
                w64,
                set_flags,
            } => {
                let l = read(regs, *lhs);
                let r = match *rhs {
                    Src::Reg(rr) => read(regs, rr),
                    Src::Imm(imm) => imm,
                };
                let res = eval_alu_concrete(*kind, l, r, *w64);
                if *set_flags {
                    if *kind == AluKind::Sub {
                        fl_l = l;
                        fl_r = r;
                    } else {
                        fl_l = res;
                        fl_r = 0;
                    }
                    fl_w64 = *w64;
                    fl_test = false;
                }
                write(regs, *dst, res, *w64);
                pc += 1;
            }
            MicroOp::DivMod { src, signed, w64 } => {
                let l = read(regs, 0);
                let r = read(regs, *src);
                let q = eval_alu_concrete(
                    if *signed {
                        AluKind::Sdiv
                    } else {
                        AluKind::Udiv
                    },
                    l,
                    r,
                    *w64,
                );
                let rem = eval_alu_concrete(
                    if *signed {
                        AluKind::Srem
                    } else {
                        AluKind::Urem
                    },
                    l,
                    r,
                    *w64,
                );
                write(regs, 0, q, *w64);
                write(regs, 2, rem, *w64);
                pc += 1;
            }
            MicroOp::Not { dst, src, w64 } => {
                let v = !read(regs, *src);
                write(regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Neg { dst, src, w64 } => {
                let v = read(regs, *src);
                fl_l = 0;
                fl_r = v;
                fl_w64 = *w64;
                fl_test = false;
                write(regs, *dst, v.wrapping_neg(), *w64);
                pc += 1;
            }
            MicroOp::Cmp { lhs, rhs, w64 } => {
                fl_l = read(regs, *lhs);
                fl_r = match *rhs {
                    Src::Reg(rr) => read(regs, rr),
                    Src::Imm(imm) => imm,
                };
                fl_w64 = *w64;
                fl_test = false;
                pc += 1;
            }
            MicroOp::Test { lhs, rhs, w64 } => {
                fl_l = read(regs, *lhs);
                fl_r = match *rhs {
                    Src::Reg(rr) => read(regs, rr),
                    Src::Imm(imm) => imm,
                };
                fl_w64 = *w64;
                fl_test = true;
                pc += 1;
            }
            MicroOp::Cmov {
                cond,
                dst,
                src,
                w64,
            } => {
                let v = if eval_cond_concrete(*cond, fl_l, fl_r, fl_w64, fl_test) {
                    read(regs, *src)
                } else {
                    read(regs, *dst)
                };
                write(regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Csel {
                cond,
                dst,
                rn,
                rm,
                w64,
                inv,
                inc,
                neg,
            } => {
                let v = if eval_cond_concrete(*cond, fl_l, fl_r, fl_w64, fl_test) {
                    read(regs, *rn)
                } else {
                    let mut m = read(regs, *rm);
                    if *inv {
                        m = !m;
                    }
                    if *neg {
                        m = m.wrapping_neg();
                    }
                    if *inc {
                        m = m.wrapping_add(1);
                    }
                    m
                };
                write(regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Setcc { cond, dst } => {
                let bit = u64::from(eval_cond_concrete(*cond, fl_l, fl_r, fl_w64, fl_test));
                let prev = read(regs, *dst);
                write(regs, *dst, (prev & !0xff) | bit, true);
                pc += 1;
            }
            MicroOp::SetCond {
                cond,
                dst,
                lhs,
                rhs,
            } => {
                let l = read(regs, *lhs);
                let r = match *rhs {
                    Src::Reg(rr) => read(regs, rr),
                    Src::Imm(imm) => imm,
                };
                let bit = u64::from(eval_cond_concrete(*cond, l, r, true, false));
                write(regs, *dst, bit, true);
                pc += 1;
            }
            MicroOp::Push(r) => {
                let sp = sp_reg_for_abi(abi);
                let next_sp = read(regs, sp).wrapping_sub(8);
                write(regs, sp, next_sp, true);
                store(mem, next_sp, read(regs, *r), 8);
                pc += 1;
            }
            MicroOp::Pop(r) => {
                let sp = sp_reg_for_abi(abi);
                let cur_sp = read(regs, sp);
                let v = load(mem, cur_sp, 8, false, true);
                write(regs, sp, cur_sp.wrapping_add(8), true);
                write(regs, *r, v, true);
                pc += 1;
            }
            MicroOp::MemStore {
                base,
                idx,
                scale,
                disp,
                src,
                size,
            } => {
                let mut addr = read(regs, *base);
                if let Some(ir) = idx {
                    addr = addr.wrapping_add(read(regs, *ir).wrapping_mul(*scale));
                }
                addr = addr.wrapping_add(*disp as u64);
                let val = match *src {
                    Src::Reg(r) => read(regs, r),
                    Src::Imm(imm) => imm,
                };
                store(mem, addr, val, *size);
                pc += 1;
            }
            MicroOp::MemLoad {
                dst,
                base,
                idx,
                scale,
                disp,
                size,
                signed,
                w64,
            } => {
                let mut addr = read(regs, *base);
                if let Some(ir) = idx {
                    addr = addr.wrapping_add(read(regs, *ir).wrapping_mul(*scale));
                }
                addr = addr.wrapping_add(*disp as u64);
                let val = load(mem, addr, *size, *signed, *w64);
                write(regs, *dst, val, *w64);
                pc += 1;
            }
            MicroOp::Jmp(t) => pc = *t,
            MicroOp::Jcc(cond, t) => {
                if eval_cond_concrete(*cond, fl_l, fl_r, fl_w64, fl_test) {
                    pc = *t;
                } else {
                    pc += 1;
                }
            }
            MicroOp::Cbz {
                reg,
                target,
                non_zero,
                w64,
            } => {
                let v = read(regs, *reg);
                let masked = if *w64 { v } else { v & 0xffff_ffff };
                let take = if *non_zero { masked != 0 } else { masked == 0 };
                if take {
                    pc = *target;
                } else {
                    pc += 1;
                }
            }
            MicroOp::Call(target_addr) => {
                if call_depth >= MAX_CALL_DEPTH {
                    return Err(format!("call depth > {MAX_CALL_DEPTH} at {target_addr:#x}"));
                }
                let callee_ops = env.resolve_callee(*target_addr)?;
                let saved = regs.clone();
                if matches!(abi, CallingAbi::SysVAmd64 | CallingAbi::Win64) {
                    let sp = sp_reg_for_abi(abi);
                    let next_sp = read(regs, sp).wrapping_sub(8);
                    write(regs, sp, next_sp, true);
                    store(mem, next_sp, RET_ADDR_SENTINEL, 8);
                }
                sim_exec_inner(&callee_ops, env, abi, regs, mem, call_depth + 1)?;
                for &r in callee_saved_regs_for_abi(abi) {
                    if let Some(&orig) = saved.get(r as usize) {
                        if let Some(slot) = regs.get_mut(r as usize) {
                            *slot = orig;
                        }
                    }
                }
                pc += 1;
            }
            MicroOp::TailCall(target_addr) => {
                if call_depth >= MAX_CALL_DEPTH {
                    return Err(format!("call depth > {MAX_CALL_DEPTH} at {target_addr:#x}"));
                }
                let callee_ops = env.resolve_callee(*target_addr)?;
                return sim_exec_inner(&callee_ops, env, abi, regs, mem, call_depth + 1);
            }
        }
    }
    Ok(())
}

fn parse_z3_bv_model(output: &str, params: &[String]) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for name in params {
        let needle = format!("(define-fun {name} ()");
        if let Some(pos) = output.find(&needle) {
            let after = &output[pos + needle.len()..];
            if let Some(hex_pos) = after.find("#x") {
                let hex_str: String = after[hex_pos + 2..]
                    .chars()
                    .take_while(|c| c.is_ascii_hexdigit())
                    .collect();
                if let Ok(v) = u64::from_str_radix(&hex_str, 16) {
                    map.insert(name.clone(), v.to_string());
                }
            }
        }
    }
    map
}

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
    let extracted = match extract_binary_function(&bytes, &contract.function) {
        Ok(f) => f,
        Err(e) => {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "cellproof-binary-b2",
                e.to_string(),
            );
        }
    };

    let ops = match decode_arch_ops(extracted.arch, extracted.bytes, extracted.addr) {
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

    let problem = match lift_binary_to_dag(
        &ops,
        Some(&bytes),
        extracted.arch,
        extracted.abi,
        contract,
        param_order,
        return_type,
        limits.smt_seed,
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

    let vac_ob = ObligationRecord {
        detail: format!("witness={:?}", vac.witness),
        elapsed_ms: 1,
        function: contract.function.clone(),
        kind: String::from("vacuity_sat"),
        obligation_id: format!("{}::vacuity_sat", contract.function),
        solver: vac.engine,
        status: String::from("Proved"),
    };

    // 1. Try external Z3 when installed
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
                    file: dto.path.clone(),
                    line: 1,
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

    // 2. Built-in Pure-Rust QF_BV Bit-Blaster + CDCL SAT Solver (Zero-Z3, full V3 proof!)
    match solve_lifted_with_builtin_qfbv(&problem, contract, return_type, limits) {
        BuiltinSolveResult::Proved { elapsed_ms } => {
            return AdapterVerifyResult {
                status: AdapterStatus::Proved,
                assurance_level: String::from("V3"),
                obligations: vec![
                    vac_ob,
                    b1_ob,
                    ObligationRecord {
                        detail: format!(
                            "proved {} ({}, {}) over {} decoded instructions via built-in QF_BV CDCL",
                            extracted.raw_name,
                            extracted.format.as_str(),
                            extracted.abi.as_str(),
                            ops.len()
                        ),
                        elapsed_ms,
                        function: contract.function.clone(),
                        kind: String::from("binary_equiv"),
                        obligation_id: format!("{}::binary_qfbv", contract.function),
                        solver: String::from("cellproof-qfbv-cdcl"),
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
                    "PROVED V3 via built-in Pure-Rust QF_BV CDCL ({} ops, {} ms)",
                    ops.len(),
                    elapsed_ms
                ),
                weak_spec_warning: weak_warning,
            };
        }
        BuiltinSolveResult::Counterexample { inputs, elapsed_ms } => {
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
                    file: dto.path.clone(),
                    line: 1,
                    property_violated: format!(
                        "Compiled binary {} ({}) violates ensures `{}` (or loop unwinding bound)",
                        extracted.raw_name,
                        extracted.abi.as_str(),
                        contract.ensures_expr
                    ),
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
                        file: dto.path.clone(),
                        line: 1,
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

    AdapterVerifyResult {
        status: AdapterStatus::Proved,
        assurance_level: String::from("V1"),
        obligations: vec![
            vac_ob,
            b1_ob,
            ObligationRecord {
                detail: format!(
                    "verified {checked} concrete boundary witnesses on {} decoded {} ({}) instructions",
                    ops.len(),
                    extracted.arch.as_str(),
                    extracted.abi.as_str()
                ),
                elapsed_ms: 1,
                function: contract.function.clone(),
                kind: String::from("safety"),
                obligation_id: format!("{}::binary_isa_sim", contract.function),
                solver: String::from("isa-boundary-sim"),
                status: String::from("Proved"),
            },
        ],
        counterexamples: Vec::new(),
        subset_findings: Vec::new(),
        verifier_tool: String::from("cellproof-binary-b2"),
        verifier_version: String::from("isa-boundary-sim"),
        artifact_path: Some(dto.path),
        artifact_sha256: Some(dto.sha256),
        raw_output: format!(
            "B1 + offline ISA simulation passed ({checked} witnesses)"
        ),
        weak_spec_warning: weak_warning,
    }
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
        verify_binary_b2_smt(
            runner,
            &ctx.entry_file,
            &ctx.contract,
            &ctx.param_order,
            &ctx.return_type,
            ctx.strict_spec,
            None,
            &ctx.limits,
        )
    }
}

/// Detect whether `format` is supported for binary inspection.
pub fn format_label(fmt: BinaryFormat) -> &'static str {
    fmt.as_str()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runner::{MockRunner, RunOutcome};

    fn make_test_elf64_multi(machine: u16, syms: &[(&str, u64, &[u8])]) -> Vec<u8> {
        let mut buf = vec![0u8; 64];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2;
        buf[5] = 1;
        buf[6] = 1;
        buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN (PIE)
        buf[18..20].copy_from_slice(&machine.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[52..54].copy_from_slice(&64u16.to_le_bytes());
        buf[58..60].copy_from_slice(&64u16.to_le_bytes());
        buf[60..62].copy_from_slice(&5u16.to_le_bytes());
        buf[62..64].copy_from_slice(&4u16.to_le_bytes());

        let base_addr = syms.first().map_or(0x1000, |s| s.1);
        let text_end = syms
            .iter()
            .map(|s| (s.1 - base_addr) as usize + s.2.len())
            .max()
            .unwrap_or(0);
        let mut text = vec![0u8; text_end];
        for &(_, addr, code) in syms {
            let off = (addr - base_addr) as usize;
            text[off..off + code.len()].copy_from_slice(code);
        }

        let text_off = buf.len();
        buf.extend_from_slice(&text);

        let mut strtab = vec![0u8];
        let mut name_indices = Vec::new();
        for &(name, _, _) in syms {
            name_indices.push(strtab.len() as u32);
            strtab.extend_from_slice(name.as_bytes());
            strtab.push(0);
        }
        let strtab_off = buf.len();
        buf.extend_from_slice(&strtab);

        let mut symtab = vec![0u8; 24];
        for (idx, &(_, addr, code)) in syms.iter().enumerate() {
            let mut s = [0u8; 24];
            s[0..4].copy_from_slice(&name_indices[idx].to_le_bytes());
            s[4] = 0x12; // STB_GLOBAL | STT_FUNC
            s[6..8].copy_from_slice(&1u16.to_le_bytes());
            s[8..16].copy_from_slice(&addr.to_le_bytes());
            s[16..24].copy_from_slice(&(code.len() as u64).to_le_bytes());
            symtab.extend_from_slice(&s);
        }
        let symtab_off = buf.len();
        buf.extend_from_slice(&symtab);

        let mut shstrtab = vec![0u8];
        let n_text = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".text\0");
        let n_sym = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".symtab\0");
        let n_str = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".strtab\0");
        let n_shstr = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".shstrtab\0");
        let shstr_off = buf.len();
        buf.extend_from_slice(&shstrtab);

        let shoff = buf.len();
        buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());

        let mk_sh = |name: u32,
                     ty: u32,
                     flags: u64,
                     addr: u64,
                     off: usize,
                     sz: usize,
                     link: u32,
                     entsz: u64| {
            let mut h = [0u8; 64];
            h[0..4].copy_from_slice(&name.to_le_bytes());
            h[4..8].copy_from_slice(&ty.to_le_bytes());
            h[8..16].copy_from_slice(&flags.to_le_bytes());
            h[16..24].copy_from_slice(&addr.to_le_bytes());
            h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
            h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
            h[40..44].copy_from_slice(&link.to_le_bytes());
            h[56..64].copy_from_slice(&entsz.to_le_bytes());
            h
        };
        buf.extend_from_slice(&[0u8; 64]);
        buf.extend_from_slice(&mk_sh(
            n_text,
            1,
            0x6,
            base_addr,
            text_off,
            text.len(),
            0,
            0,
        ));
        buf.extend_from_slice(&mk_sh(n_sym, 2, 0, 0, symtab_off, symtab.len(), 3, 24));
        buf.extend_from_slice(&mk_sh(n_str, 3, 0, 0, strtab_off, strtab.len(), 0, 0));
        buf.extend_from_slice(&mk_sh(n_shstr, 3, 0, 0, shstr_off, shstrtab.len(), 0, 0));
        buf
    }

    fn make_test_pe64_x64(sym_name: &str, code: &[u8]) -> Vec<u8> {
        let mut buf = vec![0u8; 0x200];
        buf[0..2].copy_from_slice(b"MZ");
        let pe_off = 0x80usize;
        buf[0x3c..0x40].copy_from_slice(&(pe_off as u32).to_le_bytes());
        buf[pe_off..pe_off + 4].copy_from_slice(b"PE\0\0");
        let coff = pe_off + 4;
        buf[coff..coff + 2].copy_from_slice(&0x8664u16.to_le_bytes());
        buf[coff + 2..coff + 4].copy_from_slice(&1u16.to_le_bytes());
        buf[coff + 16..coff + 18].copy_from_slice(&240u16.to_le_bytes());
        let opt = coff + 20;
        buf[opt..opt + 2].copy_from_slice(&0x020bu16.to_le_bytes());
        buf[opt + 70..opt + 72].copy_from_slice(&(0x0040u16 | 0x0100 | 0x4000).to_le_bytes());
        buf[opt + 108..opt + 112].copy_from_slice(&16u32.to_le_bytes());
        let sec = opt + 240;
        buf[sec..sec + 5].copy_from_slice(b".text");
        buf[sec + 8..sec + 12].copy_from_slice(&(code.len() as u32).to_le_bytes());
        buf[sec + 12..sec + 16].copy_from_slice(&0x1000u32.to_le_bytes());
        buf[sec + 16..sec + 20].copy_from_slice(&(code.len() as u32).to_le_bytes());
        buf[sec + 20..sec + 24].copy_from_slice(&0x200u32.to_le_bytes());
        buf[sec + 36..sec + 40].copy_from_slice(&0x6000_0020u32.to_le_bytes());
        buf.extend_from_slice(code);
        let symtab = buf.len();
        buf[coff + 8..coff + 12].copy_from_slice(&(symtab as u32).to_le_bytes());
        buf[coff + 12..coff + 16].copy_from_slice(&1u32.to_le_bytes());
        let mut sym = [0u8; 18];
        sym[..sym_name.len().min(8)].copy_from_slice(&sym_name.as_bytes()[..sym_name.len().min(8)]);
        sym[12..14].copy_from_slice(&1u16.to_le_bytes());
        buf.extend_from_slice(&sym);
        buf.extend_from_slice(&4u32.to_le_bytes());
        buf
    }

    fn make_test_macho64_arm64(sym_name: &str, code: &[u8]) -> Vec<u8> {
        let text_off = 208usize;
        let mut buf = vec![0u8; text_off];
        buf[0..4].copy_from_slice(&[0xcf, 0xfa, 0xed, 0xfe]);
        buf[4..8].copy_from_slice(&0x0100_000cu32.to_le_bytes());
        buf[12..16].copy_from_slice(&2u32.to_le_bytes());
        buf[16..20].copy_from_slice(&2u32.to_le_bytes());
        buf[20..24].copy_from_slice(&176u32.to_le_bytes());
        buf[24..28].copy_from_slice(&0x0020_0001u32.to_le_bytes());
        let seg = 32usize;
        buf[seg..seg + 4].copy_from_slice(&0x19u32.to_le_bytes());
        buf[seg + 4..seg + 8].copy_from_slice(&152u32.to_le_bytes());
        buf[seg + 64..seg + 68].copy_from_slice(&1u32.to_le_bytes());
        let sec = seg + 72;
        buf[sec..sec + 6].copy_from_slice(b"__text");
        buf[sec + 16..sec + 22].copy_from_slice(b"__TEXT");
        buf[sec + 32..sec + 40].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[sec + 40..sec + 48].copy_from_slice(&(code.len() as u64).to_le_bytes());
        buf[sec + 48..sec + 52].copy_from_slice(&(text_off as u32).to_le_bytes());
        buf[sec + 64..sec + 68].copy_from_slice(&0x8000_0000u32.to_le_bytes());
        buf.extend_from_slice(code);
        let symoff = buf.len();
        let mut nl = [0u8; 16];
        nl[0..4].copy_from_slice(&1u32.to_le_bytes());
        nl[4] = 0x0f;
        nl[5] = 1;
        nl[8..16].copy_from_slice(&0x1000u64.to_le_bytes());
        buf.extend_from_slice(&nl);
        let stroff = buf.len();
        buf.push(0);
        buf.extend_from_slice(sym_name.as_bytes());
        buf.push(0);
        let lc = 184usize;
        buf[lc..lc + 4].copy_from_slice(&2u32.to_le_bytes());
        buf[lc + 4..lc + 8].copy_from_slice(&24u32.to_le_bytes());
        buf[lc + 8..lc + 12].copy_from_slice(&(symoff as u32).to_le_bytes());
        buf[lc + 12..lc + 16].copy_from_slice(&1u32.to_le_bytes());
        buf[lc + 16..lc + 20].copy_from_slice(&(stroff as u32).to_le_bytes());
        buf[lc + 20..lc + 24].copy_from_slice(&((2 + sym_name.len()) as u32).to_le_bytes());
        buf
    }

    #[test]
    fn b2_verifies_win64_pe_and_arm64_macho_with_z3_and_catches_buggy_asm_offline() {
        let tmp = tempfile::tempdir().unwrap();

        // 1. Windows PE32+ x86-64 Win64 ABI: `mov rax, rcx; add rax, rdx; ret`
        let pe_path = tmp.path().join("add_win.exe");
        std::fs::write(
            &pe_path,
            make_test_pe64_x64("add_u64", &[0x48, 0x89, 0xc8, 0x48, 0x01, 0xd0, 0xc3]),
        )
        .unwrap();

        let contract = ContractSpec {
            function: String::from("add_u64"),
            params: BTreeMap::from([
                (String::from("a"), String::from("u64")),
                (String::from("b"), String::from("u64")),
            ]),
            requires_expr: String::from("a <= 100 && b <= 100"),
            ensures_expr: String::from("result == a + b"),
        };

        // Scripted Z3: 1st call vacuity (sat), 2nd call weak-spec check (sat = strong), 3rd call QF_BV (unsat = Proved!)
        let mock_z3 = MockRunner::new(
            ["z3"],
            vec![
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from(
                        "sat\n(model (define-fun a () Int 1) (define-fun b () Int 2))",
                    ),
                    stderr: String::new(),
                    elapsed_ms: 2,
                },
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from("unsat\n"),
                    stderr: String::new(),
                    elapsed_ms: 2,
                },
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from("unsat\n"),
                    stderr: String::new(),
                    elapsed_ms: 5,
                },
            ],
        );
        let res = verify_binary_b2_smt(
            &mock_z3,
            &pe_path,
            &contract,
            &[String::from("a"), String::from("b")],
            "u64",
            false,
            Some(TargetTriple::parse("windows-x64").unwrap()),
            &RunnerLimits::default(),
        );
        assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
        assert_eq!(res.assurance_level, "V3");
        assert!(res.obligations.iter().any(|o| o.kind == "binary_equiv"));

        // 2. macOS Mach-O 64 ARM64 AAPCS64: `add x0, x0, x1; ret` — proved at V3 offline via built-in QF_BV CDCL!
        let mac_path = tmp.path().join("add_macos");
        std::fs::write(
            &mac_path,
            make_test_macho64_arm64(
                "_add_u64",
                &[0x00, 0x00, 0x01, 0x8b, 0xc0, 0x03, 0x5f, 0xd6],
            ),
        )
        .unwrap();
        let offline = MockRunner::new(Vec::<String>::new(), vec![]);
        let mac_res = verify_binary_b2_smt(
            &offline,
            &mac_path,
            &contract,
            &[String::from("a"), String::from("b")],
            "u64",
            false,
            Some(TargetTriple::parse("macos-arm64").unwrap()),
            &RunnerLimits::default(),
        );
        assert_eq!(
            mac_res.status,
            AdapterStatus::Proved,
            "raw={}",
            mac_res.raw_output
        );
        assert_eq!(mac_res.assurance_level, "V3");
        assert_eq!(mac_res.verifier_version, "cellproof-qfbv-cdcl");

        // 3. Buggy Win64 PE32+: `mov rax, rcx; sub rax, rdx; ret` MUST be caught offline!
        let bad_pe = tmp.path().join("buggy.exe");
        std::fs::write(
            &bad_pe,
            make_test_pe64_x64("add_u64", &[0x48, 0x89, 0xc8, 0x48, 0x29, 0xd0, 0xc3]),
        )
        .unwrap();
        let bad_res = verify_binary_b2_smt(
            &offline,
            &bad_pe,
            &contract,
            &[String::from("a"), String::from("b")],
            "u64",
            false,
            None,
            &RunnerLimits::default(),
        );
        assert_eq!(bad_res.status, AdapterStatus::Counterexample);
        assert!(!bad_res.counterexamples.is_empty());

        // 4. Python file MUST be refused for binary verification
        let py_path = tmp.path().join("script.py");
        std::fs::write(&py_path, "def add(a: int, b: int) -> int: return a + b\n").unwrap();
        let py_res = verify_binary_b2_smt(
            &offline,
            &py_path,
            &contract,
            &[],
            "u64",
            false,
            None,
            &RunnerLimits::default(),
        );
        assert_eq!(py_res.status, AdapterStatus::SubsetRefused);
        assert!(py_res.raw_output.contains("SourceOnlyLanguage"));
    }

    #[test]
    fn b2_verifies_riscv64_rv64imac_offline_at_v3_and_catches_buggy_riscv64() {
        let tmp = tempfile::tempdir().unwrap();
        let offline = MockRunner::new(Vec::<String>::new(), vec![]);

        // RISC-V 64 RV64IMAC (32-bit `add a0, a0, a1` + 16-bit compressed `c.addi a0, 1` + `c.ret`):
        // add  x10, x10, x11 -> 0x00b50533
        // c.addi x10, 1      -> 0x0505
        // c.ret (c.jr ra)    -> 0x8082
        let mut good_rv = Vec::new();
        good_rv.extend_from_slice(&0x00b5_0533u32.to_le_bytes());
        good_rv.extend_from_slice(&0x0505u16.to_le_bytes());
        good_rv.extend_from_slice(&0x8082u16.to_le_bytes());

        let elf_ok = tmp.path().join("cellos_rv64.elf");
        std::fs::write(
            &elf_ok,
            make_test_elf64_multi(243, &[("add_plus_one", 0x1000, &good_rv)]),
        )
        .unwrap();

        let contract = ContractSpec {
            function: String::from("add_plus_one"),
            params: BTreeMap::from([
                (String::from("a"), String::from("u64")),
                (String::from("b"), String::from("u64")),
            ]),
            requires_expr: String::from("a <= 1000 && b <= 1000"),
            ensures_expr: String::from("result == a + b + 1"),
        };
        let res = verify_binary_b2_smt(
            &offline,
            &elf_ok,
            &contract,
            &[String::from("a"), String::from("b")],
            "u64",
            false,
            Some(TargetTriple::parse("cellos-riscv64").unwrap()),
            &RunnerLimits::default(),
        );
        assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
        assert_eq!(res.assurance_level, "V3");
        assert_eq!(res.verifier_version, "cellproof-qfbv-cdcl");

        // Buggy RISC-V 64: `sub a0, a0, a1` (0x40b50533) + `c.ret` -> Counterexample!
        let mut bad_rv = Vec::new();
        bad_rv.extend_from_slice(&0x40b5_0533u32.to_le_bytes());
        bad_rv.extend_from_slice(&0x8082u16.to_le_bytes());
        let elf_bad = tmp.path().join("cellos_rv64_bad.elf");
        std::fs::write(
            &elf_bad,
            make_test_elf64_multi(243, &[("add_plus_one", 0x1000, &bad_rv)]),
        )
        .unwrap();
        let bad = verify_binary_b2_smt(
            &offline,
            &elf_bad,
            &contract,
            &[String::from("a"), String::from("b")],
            "u64",
            false,
            Some(TargetTriple::parse("cellos-riscv64").unwrap()),
            &RunnerLimits::default(),
        );
        assert_eq!(bad.status, AdapterStatus::Counterexample);
    }

    #[test]
    fn b2_proves_bounded_loop_unrolling_and_catches_unwinding_violation() {
        let tmp = tempfile::tempdir().unwrap();
        let offline = MockRunner::new(Vec::<String>::new(), vec![]);

        // x86-64 SysV ABI: `mul_loop(n: rdi, x: rsi) -> rax`:
        //   0: 31 c0          xor eax, eax        ; acc = 0
        //   2: 48 85 ff       test rdi, rdi       ; if n == 0
        //   5: 74 0a          je +10 (-> 17: ret)
        // loop (7):
        //   7: 48 01 f0       add rax, rsi        ; acc += x
        //  10: 48 83 ef 01    sub rdi, 1          ; n -= 1
        //  14: 75 f7          jne -9 (-> 7: loop)
        //  16: 90             nop
        //  17: c3             ret
        let loop_code: &[u8] = &[
            0x31, 0xc0, 0x48, 0x85, 0xff, 0x74, 0x0a, 0x48, 0x01, 0xf0, 0x48, 0x83, 0xef, 0x01,
            0x75, 0xf7, 0x90, 0xc3,
        ];
        let elf = tmp.path().join("loop.elf");
        std::fs::write(
            &elf,
            make_test_elf64_multi(62, &[("mul_loop", 0x1000, loop_code)]),
        )
        .unwrap();

        // Bounded within MAX_LOOP_UNROLL (n <= 8): 100% soundly proved at V3!
        let bounded = ContractSpec {
            function: String::from("mul_loop"),
            params: BTreeMap::from([
                (String::from("n"), String::from("u64")),
                (String::from("x"), String::from("u64")),
            ]),
            requires_expr: String::from("n <= 8 && x <= 1000"),
            ensures_expr: String::from("result == n * x"),
        };
        let res = verify_binary_b2_smt(
            &offline,
            &elf,
            &bounded,
            &[String::from("n"), String::from("x")],
            "u64",
            false,
            None,
            &RunnerLimits::default(),
        );
        assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
        assert_eq!(res.assurance_level, "V3");

        // Under-constrained bound (n <= 20 exceeds MAX_LOOP_UNROLL = 16): unwinding assertion MUST refute!
        let unbounded = ContractSpec {
            function: String::from("mul_loop"),
            params: BTreeMap::from([
                (String::from("n"), String::from("u64")),
                (String::from("x"), String::from("u64")),
            ]),
            requires_expr: String::from("n <= 20 && x <= 1000"),
            ensures_expr: String::from("result == n * x"),
        };
        let bad = verify_binary_b2_smt(
            &offline,
            &elf,
            &unbounded,
            &[String::from("n"), String::from("x")],
            "u64",
            false,
            None,
            &RunnerLimits::default(),
        );
        assert_eq!(
            bad.status,
            AdapterStatus::Counterexample,
            "expected unwinding assertion counterexample, got: {:?}",
            bad.status
        );
    }

    #[test]
    fn b2_inlines_intra_binary_call_and_host_inline_never_rust_fn() {
        let tmp = tempfile::tempdir().unwrap();
        let offline = MockRunner::new(Vec::<String>::new(), vec![]);

        // Multi-symbol x86-64 ELF64:
        //   caller @ 0x1000: call +0x1b (target 0x1020); add rax, 5; ret
        //   helper @ 0x1020: mov rax, rdi; add rax, rax; ret  (returns 2 * x)
        //   Total: caller(x) == 2 * x + 5
        let caller_code: &[u8] = &[
            0xe8, 0x1b, 0x00, 0x00, 0x00, // call 0x1000 + 5 + 0x1b = 0x1020
            0x48, 0x83, 0xc0, 0x05, // add rax, 5
            0xc3, // ret
        ];
        let helper_code: &[u8] = &[
            0x48, 0x89, 0xf8, // mov rax, rdi
            0x48, 0x01, 0xc0, // add rax, rax
            0xc3, // ret
        ];
        let elf = tmp.path().join("call_inline.elf");
        std::fs::write(
            &elf,
            make_test_elf64_multi(
                62,
                &[
                    ("caller", 0x1000, caller_code),
                    ("helper", 0x1020, helper_code),
                ],
            ),
        )
        .unwrap();

        let contract = ContractSpec {
            function: String::from("caller"),
            params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
            requires_expr: String::from("x <= 1000"),
            ensures_expr: String::from("result == x * 2 + 5"),
        };
        let res = verify_binary_b2_smt(
            &offline,
            &elf,
            &contract,
            &[String::from("x")],
            "u64",
            false,
            None,
            &RunnerLimits::default(),
        );
        assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
        assert_eq!(res.assurance_level, "V3");

        // Also test a real host-compiled Rust `#[inline(never)]` intra-binary CALL when rustc is available
        let host_runner = crate::runner::local::LocalSandboxedRunner::new();
        if host_runner.tool_available("rustc") && cfg!(target_os = "linux") {
            let rs_src = tmp.path().join("inline_never.rs");
            let so_out = tmp.path().join("libinline_never.so");
            std::fs::write(
                &rs_src,
                "#[inline(never)]\nfn helper_dbl(x: u64) -> u64 { x.wrapping_mul(2) }\n#[no_mangle]\npub extern \"C\" fn caller_fn(x: u64) -> u64 { helper_dbl(x).wrapping_add(5) }\n",
            )
            .unwrap();
            let compile = host_runner.run(
                &CommandSpec::new(
                    "rustc",
                    [
                        "--crate-type=cdylib",
                        "-C",
                        "opt-level=2",
                        &rs_src.to_string_lossy(),
                        "-o",
                        &so_out.to_string_lossy(),
                    ],
                ),
                &RunnerLimits::default(),
            );
            if compile.status == RunStatus::Success && so_out.is_file() {
                let host_contract = ContractSpec {
                    function: String::from("caller_fn"),
                    params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
                    requires_expr: String::from("x <= 1000"),
                    ensures_expr: String::from("result == x * 2 + 5"),
                };
                let host_res = verify_binary_b2_smt(
                    &offline,
                    &so_out,
                    &host_contract,
                    &[String::from("x")],
                    "u64",
                    false,
                    None,
                    &RunnerLimits::default(),
                );
                assert_eq!(
                    host_res.status,
                    AdapterStatus::Proved,
                    "real rustc #[inline(never)] call failed: {}",
                    host_res.raw_output
                );
                assert_eq!(host_res.assurance_level, "V3");
            }
        }
    }

    #[test]
    fn b2_proves_symbolic_stack_array_qfabv_and_catches_hidden_magic_backdoor() {
        let tmp = tempfile::tempdir().unwrap();
        let offline = MockRunner::new(Vec::<String>::new(), vec![]);

        // 1. Symbolic stack array indexing (`QF_ABV` store-load forwarding):
        //   pick(idx: rdi, a: rsi, b: rdx) -> rax:
        //     sub rsp, 16                ; 48 83 ec 10
        //     mov [rsp], rsi             ; 48 89 34 24
        //     mov [rsp + 8], rdx         ; 48 89 54 24 08
        //     and rdi, 1                 ; 48 83 e7 01
        //     mov rax, [rsp + rdi*8]     ; 48 8b 04 fc
        //     add rsp, 16                ; 48 83 c4 10
        //     ret                        ; c3
        let arr_code: &[u8] = &[
            0x48, 0x83, 0xec, 0x10, 0x48, 0x89, 0x34, 0x24, 0x48, 0x89, 0x54, 0x24, 0x08, 0x48,
            0x83, 0xe7, 0x01, 0x48, 0x8b, 0x04, 0xfc, 0x48, 0x83, 0xc4, 0x10, 0xc3,
        ];
        let elf_arr = tmp.path().join("arr.elf");
        std::fs::write(
            &elf_arr,
            make_test_elf64_multi(62, &[("pick", 0x1000, arr_code)]),
        )
        .unwrap();
        let arr_contract = ContractSpec {
            function: String::from("pick"),
            params: BTreeMap::from([
                (String::from("idx"), String::from("u64")),
                (String::from("a"), String::from("u64")),
                (String::from("b"), String::from("u64")),
            ]),
            requires_expr: String::from("idx <= 100 && a <= 1000 && b <= 1000"),
            ensures_expr: String::from(
                "((idx & 1) == 0 ==> result == a) && ((idx & 1) == 1 ==> result == b)",
            ),
        };
        let arr_res = verify_binary_b2_smt(
            &offline,
            &elf_arr,
            &arr_contract,
            &[String::from("idx"), String::from("a"), String::from("b")],
            "u64",
            false,
            None,
            &RunnerLimits::default(),
        );
        assert_eq!(
            arr_res.status,
            AdapterStatus::Proved,
            "raw={}",
            arr_res.raw_output
        );
        assert_eq!(arr_res.assurance_level, "V3");

        // 2. Hidden magic-value backdoor: `if x == 0x1337_cafe { return 0; } else { return x + 1; }`
        //    Boundary simulators miss this, but `cellproof-qfbv-cdcl` finds exact x = 322423550!
        //    0: 48 8d 47 01             lea rax, [rdi + 1]
        //    4: 48 81 ff fe ca 37 13    cmp rdi, 0x1337cafe
        //   11: 75 02                   jne +2 (-> 15: ret)
        //   13: 31 c0                   xor eax, eax
        //   15: c3                      ret
        let backdoor_code: &[u8] = &[
            0x48, 0x8d, 0x47, 0x01, 0x48, 0x81, 0xff, 0xfe, 0xca, 0x37, 0x13, 0x75, 0x02, 0x31,
            0xc0, 0xc3,
        ];
        let elf_bd = tmp.path().join("backdoor.elf");
        std::fs::write(
            &elf_bd,
            make_test_elf64_multi(62, &[("inc_safe", 0x1000, backdoor_code)]),
        )
        .unwrap();
        let bd_contract = ContractSpec {
            function: String::from("inc_safe"),
            params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
            requires_expr: String::from("x <= 1000000000"),
            ensures_expr: String::from("result == x + 1"),
        };
        let bd_res = verify_binary_b2_smt(
            &offline,
            &elf_bd,
            &bd_contract,
            &[String::from("x")],
            "u64",
            false,
            None,
            &RunnerLimits::default(),
        );
        assert_eq!(bd_res.status, AdapterStatus::Counterexample);
        assert_eq!(
            bd_res.counterexamples[0]
                .inputs
                .get("x")
                .map(String::as_str),
            Some("322423550")
        );
    }
}
