// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Multi-layer Pure Safe-Rust Binary Verification (`B1` structural/hardening + `B2` automated
//! machine-code to SMT-LIB2 `QF_BV` contract verification) across ELF64, PE32+, and Mach-O 64
//! for `x86_64` (`SysVAmd64` & `Win64`) and `aarch64` (`Aapcs64`).

use std::collections::BTreeMap;
use std::path::Path;

use cellproof_core::binary::{
    extract_binary_function, inspect_binary, BinaryArch, BinaryFormat, BinaryInspection,
    CallingAbi, SecurityHardeningReport, TargetTriple,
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
use crate::runner::{CommandRunner, CommandSpec, RunStatus, RunnerLimits};
use crate::vacuity_smt::{check_non_vacuous_smt, explain_spec_witnesses};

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
// Layer B2: Unified MicroOp IR, x86_64 & AArch64 Decoders, QF_BV Lowering, and Simulator
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AluKind {
    Add,
    Sub,
    Mul,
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
    Push(u8),
    Pop(u8),
    StoreSlot {
        slot: usize,
        src: u8,
        w64: bool,
    },
    LoadSlot {
        dst: u8,
        slot: usize,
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
    Unsupported(usize),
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

fn decode_x86_stack_slot(code: &[u8], off: usize, rex_b: u8) -> Option<(usize, usize)> {
    let modrm = *code.get(off)?;
    let mode = modrm >> 6;
    let rm = rex_b | (modrm & 7);
    if mode == 3 {
        return None;
    }
    let mut len = 1usize;
    let base = if (rm & 7) == 4 {
        let sib = *code.get(off + len)?;
        len += 1;
        let idx = (sib >> 3) & 7;
        let b = rex_b | (sib & 7);
        if idx != 4 {
            return None;
        }
        b
    } else {
        rm
    };
    // Only model local stack slots relative to rsp (4) or rbp (5)
    if base != 4 && base != 5 {
        return None;
    }
    let disp: i64 = match mode {
        0 => 0,
        1 => {
            let d = *code.get(off + len)? as i8 as i64;
            len += 1;
            d
        }
        2 => {
            let d = read_u32(code, off + len)? as i32 as i64;
            len += 4;
            d
        }
        _ => return None,
    };
    let slot_raw = if base == 5 {
        (-disp).unsigned_abs() / 4
    } else {
        disp.unsigned_abs() / 4
    } as usize;
    (slot_raw < 16).then_some((len, slot_raw))
}

fn decode_x86_lea(
    code: &[u8],
    off: usize,
    rex_x: u8,
    rex_b: u8,
) -> Option<(usize, u8, Option<u8>, u64, u64)> {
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
    let disp = match mode {
        0 => 0u64,
        1 => {
            let b = *code.get(off + len)? as i8;
            len += 1;
            sext_i8(b)
        }
        2 => {
            let v = read_u32(code, off + len)? as i32;
            len += 4;
            sext_i32(v)
        }
        _ => return None,
    };
    Some((len, base, idx_opt, scale, disp))
}

fn decode_x86_64_ops(code: &[u8]) -> Vec<MicroOp> {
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
        if i + 4 <= n && code[i..i + 4] == [0xf3, 0x0f, 0x1e, 0xfa] {
            items.push((start, RawItem::Op(MicroOp::Nop)));
            i += 4;
            continue;
        }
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
        if code[i] == 0xc3 {
            items.push((start, RawItem::Op(MicroOp::Ret)));
            i += 1;
            // Stop at trailing compiler padding (`0x90` / `0xCC`) after `ret` when no jump targets follow
            if code[i..]
                .iter()
                .all(|&b| b == 0x90 || b == 0xcc || b == 0x00)
            {
                break;
            }
            continue;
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
            0x63 if i < n && (code[i] >> 6) == 0b11 => {
                let modrm = code[i];
                i += 1;
                let dst = rex_r | ((modrm >> 3) & 7);
                let src = rex_b | (modrm & 7);
                items.push((start, RawItem::Op(MicroOp::Movsxd { dst, src })));
            }
            0x89 | 0x8b if i < n => {
                let modrm = code[i];
                let reg = rex_r | ((modrm >> 3) & 7);
                if (modrm >> 6) == 0b11 {
                    i += 1;
                    let rm = rex_b | (modrm & 7);
                    let (dst, src) = if op == 0x89 { (rm, reg) } else { (reg, rm) };
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Mov {
                            dst,
                            src: Src::Reg(src),
                            w64,
                        }),
                    ));
                } else if let Some((consumed, slot)) = decode_x86_stack_slot(code, i, rex_b) {
                    i += consumed;
                    if op == 0x89 {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::StoreSlot {
                                slot,
                                src: reg,
                                w64,
                            }),
                        ));
                    } else {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::LoadSlot {
                                dst: reg,
                                slot,
                                w64,
                            }),
                        ));
                    }
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0xc7 if i < n && (code[i] >> 6) == 0b11 && ((code[i] >> 3) & 7) == 0 => {
                let dst = rex_b | (code[i] & 7);
                i += 1;
                if let Some(imm) = read_u32(code, i) {
                    i += 4;
                    let val = if w64 {
                        sext_i32(imm as i32)
                    } else {
                        u64::from(imm)
                    };
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Mov {
                            dst,
                            src: Src::Imm(val),
                            w64,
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
                    decode_x86_lea(code, i, rex_x, rex_b)
                {
                    i += consumed;
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Lea {
                            dst,
                            base,
                            idx,
                            scale,
                            disp,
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
                if i < n && (code[i] >> 6) == 0b11 =>
            {
                let modrm = code[i];
                i += 1;
                let reg = rex_r | ((modrm >> 3) & 7);
                let rm = rex_b | (modrm & 7);
                let (dst, src) = if matches!(op, 0x03 | 0x0b | 0x23 | 0x2b | 0x33 | 0x3b) {
                    (reg, rm)
                } else {
                    (rm, reg)
                };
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
            }
            0x81 | 0x83 if i < n && (code[i] >> 6) == 0b11 => {
                let modrm = code[i];
                i += 1;
                let ext = (modrm >> 3) & 7;
                let dst = rex_b | (modrm & 7);
                let imm = if op == 0x83 {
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
                    _ => {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                }
            }
            0xd1 | 0xc1 if i < n && (code[i] >> 6) == 0b11 => {
                let modrm = code[i];
                i += 1;
                let ext = (modrm >> 3) & 7;
                let dst = rex_b | (modrm & 7);
                let amt = if op == 0xd1 {
                    1u64
                } else if i < n {
                    let v = u64::from(code[i]);
                    i += 1;
                    v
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
                            rhs: Src::Imm(amt),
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
                    0xb6 if i < n && (code[i] >> 6) == 0b11 => {
                        let modrm = code[i];
                        i += 1;
                        let dst = rex_r | ((modrm >> 3) & 7);
                        let src = rex_b | (modrm & 7);
                        items.push((start, RawItem::Op(MicroOp::Movzx8 { dst, src, w64 })));
                    }
                    0xb7 if i < n && (code[i] >> 6) == 0b11 => {
                        let modrm = code[i];
                        i += 1;
                        let dst = rex_r | ((modrm >> 3) & 7);
                        let src = rex_b | (modrm & 7);
                        items.push((start, RawItem::Op(MicroOp::Movzx16 { dst, src, w64 })));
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

    let off_to_pc: BTreeMap<usize, usize> = items
        .iter()
        .enumerate()
        .map(|(pc, (off, _))| (*off, pc))
        .collect();
    items
        .into_iter()
        .map(|(off, item)| match item {
            RawItem::Op(op) => op,
            RawItem::Jmp(tgt) => usize::try_from(tgt)
                .ok()
                .and_then(|t| off_to_pc.get(&t).copied())
                .map_or(MicroOp::Unsupported(off), MicroOp::Jmp),
            RawItem::Jcc(cc, tgt) => usize::try_from(tgt)
                .ok()
                .and_then(|t| off_to_pc.get(&t).copied())
                .map_or(MicroOp::Unsupported(off), |pc| MicroOp::Jcc(cc, pc)),
        })
        .collect()
}

fn decode_aarch64_ops(code: &[u8]) -> Vec<MicroOp> {
    if code.len() % 4 != 0 || code.is_empty() {
        return vec![MicroOp::Unsupported(0)];
    }
    let count = code.len() / 4;
    let mut ops = Vec::with_capacity(count);
    for idx in 0..count {
        let off = idx * 4;
        let insn = read_u32(code, off).unwrap_or(0);
        let sf = (insn >> 31) != 0;
        let rd = (insn & 0x1f) as u8;
        let rn = ((insn >> 5) & 0x1f) as u8;
        let rm = ((insn >> 16) & 0x1f) as u8;

        if insn == 0xd503_201f {
            ops.push(MicroOp::Nop);
            continue;
        }
        if insn == 0xd65f_03c0 {
            ops.push(MicroOp::Ret);
            continue;
        }
        // ADD / ADDS / SUB / SUBS immediate
        if (insn & 0x1f00_0000) == 0x1100_0000 {
            let is_sub = (insn & 0x4000_0000) != 0;
            let set_flags = (insn & 0x2000_0000) != 0;
            let sh = (insn >> 22) & 3;
            let imm12 = u64::from((insn >> 10) & 0xfff) << (if sh == 1 { 12 } else { 0 });
            if set_flags && rd == 31 && is_sub {
                ops.push(MicroOp::Cmp {
                    lhs: rn,
                    rhs: Src::Imm(imm12),
                    w64: sf,
                });
            } else {
                ops.push(MicroOp::Alu {
                    kind: if is_sub { AluKind::Sub } else { AluKind::Add },
                    dst: rd,
                    lhs: rn,
                    rhs: Src::Imm(imm12),
                    w64: sf,
                    set_flags,
                });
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
                    ops.push(MicroOp::Cmp {
                        lhs: rn,
                        rhs: Src::Reg(rm),
                        w64: sf,
                    });
                } else {
                    ops.push(MicroOp::Alu {
                        kind: if is_sub { AluKind::Sub } else { AluKind::Add },
                        dst: rd,
                        lhs: rn,
                        rhs: Src::Reg(rm),
                        w64: sf,
                        set_flags,
                    });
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
                    // MOVZ
                    ops.push(MicroOp::Mov {
                        dst: rd,
                        src: Src::Imm(u64::from(imm16) << shift),
                        w64: sf,
                    });
                    continue;
                }
                0 => {
                    // MOVN
                    let val = !(u64::from(imm16) << shift);
                    ops.push(MicroOp::Mov {
                        dst: rd,
                        src: Src::Imm(if sf { val } else { val & 0xffff_ffff }),
                        w64: sf,
                    });
                    continue;
                }
                3 => {
                    // MOVK
                    ops.push(MicroOp::Movk {
                        dst: rd,
                        imm16,
                        shift,
                        w64: sf,
                    });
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
                    ops.push(MicroOp::Alu {
                        kind: AluKind::And,
                        dst: rd,
                        lhs: rn,
                        rhs: Src::Reg(rm),
                        w64: sf,
                        set_flags: false,
                    });
                    continue;
                }
                1 => {
                    if rn == 31 {
                        ops.push(MicroOp::Mov {
                            dst: rd,
                            src: Src::Reg(rm),
                            w64: sf,
                        });
                    } else {
                        ops.push(MicroOp::Alu {
                            kind: AluKind::Or,
                            dst: rd,
                            lhs: rn,
                            rhs: Src::Reg(rm),
                            w64: sf,
                            set_flags: false,
                        });
                    }
                    continue;
                }
                2 => {
                    ops.push(MicroOp::Alu {
                        kind: AluKind::Xor,
                        dst: rd,
                        lhs: rn,
                        rhs: Src::Reg(rm),
                        w64: sf,
                        set_flags: false,
                    });
                    continue;
                }
                3 => {
                    if rd == 31 {
                        ops.push(MicroOp::Test {
                            lhs: rn,
                            rhs: Src::Reg(rm),
                            w64: sf,
                        });
                    } else {
                        ops.push(MicroOp::Alu {
                            kind: AluKind::And,
                            dst: rd,
                            lhs: rn,
                            rhs: Src::Reg(rm),
                            w64: sf,
                            set_flags: true,
                        });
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
                ops.push(MicroOp::Alu {
                    kind: AluKind::Mul,
                    dst: rd,
                    lhs: rn,
                    rhs: Src::Reg(rm),
                    w64: sf,
                    set_flags: false,
                });
                continue;
            }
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
                ops.push(MicroOp::Alu {
                    kind: k,
                    dst: rd,
                    lhs: rn,
                    rhs: Src::Reg(rm),
                    w64: sf,
                    set_flags: false,
                });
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
                ops.push(MicroOp::Alu {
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
                });
                continue;
            } else if !is_signed && imms + 1 == immr {
                ops.push(MicroOp::Alu {
                    kind: AluKind::Shl,
                    dst: rd,
                    lhs: rn,
                    rhs: Src::Imm(max_bit - imms),
                    w64: sf,
                    set_flags: false,
                });
                continue;
            }
        }
        // CSEL / CSINC / CSINV / CSNEG
        if (insn & 0x3fe0_0000) == 0x1a80_0000 {
            let op_bit = (insn >> 30) & 1;
            let o2 = (insn >> 10) & 1;
            let cond_bits = ((insn >> 12) & 0xf) as u8;
            if let Some(cond) = arm64_cond(cond_bits) {
                ops.push(MicroOp::Csel {
                    cond,
                    dst: rd,
                    rn,
                    rm,
                    w64: sf,
                    inv: op_bit == 1 && o2 == 0,
                    inc: op_bit == 0 && o2 == 1,
                    neg: op_bit == 1 && o2 == 1,
                });
                continue;
            }
        }
        // Unconditional B imm26
        if (insn & 0xfc00_0000) == 0x1400_0000 {
            let imm26 = ((insn & 0x03ff_ffff) as i32) << 6 >> 6;
            let tgt = idx as i64 + i64::from(imm26);
            if let Ok(t) = usize::try_from(tgt) {
                if t < count {
                    ops.push(MicroOp::Jmp(t));
                    continue;
                }
            }
        }
        // Conditional B.cond imm19
        if (insn & 0xff00_0010) == 0x5400_0000 {
            let imm19 = (((insn >> 5) & 0x7ffff) as i32) << 13 >> 13;
            let cond_bits = (insn & 0xf) as u8;
            let tgt = idx as i64 + i64::from(imm19);
            if let (Some(cond), Ok(t)) = (arm64_cond(cond_bits), usize::try_from(tgt)) {
                if t < count {
                    ops.push(MicroOp::Jcc(cond, t));
                    continue;
                }
            }
        }
        // CBZ / CBNZ imm19
        if (insn & 0x7e00_0000) == 0x3400_0000 {
            let non_zero = (insn & 0x0100_0000) != 0;
            let imm19 = (((insn >> 5) & 0x7ffff) as i32) << 13 >> 13;
            let tgt = idx as i64 + i64::from(imm19);
            if let Ok(t) = usize::try_from(tgt) {
                if t < count {
                    ops.push(MicroOp::Cbz {
                        reg: rd,
                        target: t,
                        non_zero,
                        w64: sf,
                    });
                    continue;
                }
            }
        }

        ops.push(MicroOp::Unsupported(off));
        break;
    }
    ops
}

fn arg_regs_for_abi(abi: CallingAbi) -> &'static [u8] {
    match abi {
        // rdi=7, rsi=6, rdx=2, rcx=1, r8=8, r9=9
        CallingAbi::SysVAmd64 => &[7, 6, 2, 1, 8, 9],
        // rcx=1, rdx=2, r8=8, r9=9
        CallingAbi::Win64 => &[1, 2, 8, 9],
        // x0..x7
        CallingAbi::Aapcs64 => &[0, 1, 2, 3, 4, 5, 6, 7],
        _ => &[],
    }
}

fn ret_reg_for_abi(abi: CallingAbi) -> u8 {
    match abi {
        CallingAbi::SysVAmd64 | CallingAbi::Win64 => 0, // rax
        CallingAbi::Aapcs64 => 0,                       // x0
        _ => 0,
    }
}

// ---------------------------------------------------------------------------
// Symbolic DAG -> SMT-LIB2 QF_BV Lowering
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct SymFlags {
    lhs: String,
    rhs: String,
    w64: bool,
    is_test: bool,
}

#[derive(Clone)]
struct SymState {
    regs: Vec<String>,
    slots: Vec<String>,
    stack: Vec<String>,
    flags: SymFlags,
    is_arm64: bool,
}

impl SymState {
    fn read_reg(&self, r: u8) -> String {
        if self.is_arm64 && r == 31 {
            return String::from("#x0000000000000000");
        }
        self.regs
            .get(r as usize)
            .cloned()
            .unwrap_or_else(|| String::from("#x0000000000000000"))
    }

    fn write_reg(&mut self, r: u8, expr: String, w64: bool) {
        if self.is_arm64 && r == 31 {
            return;
        }
        let val = if w64 {
            expr
        } else {
            format!("(bvand {expr} #x00000000ffffffff)")
        };
        if let Some(slot) = self.regs.get_mut(r as usize) {
            *slot = val;
        }
    }
}

fn bv_lit(v: u64) -> String {
    format!("#x{v:016x}")
}

fn mask_expr(e: &str, w64: bool) -> String {
    if w64 {
        String::from(e)
    } else {
        format!("((_ extract 31 0) {e})")
    }
}

fn cond_to_smt(cond: Cond, flags: &SymFlags) -> String {
    if flags.is_test {
        let masked = mask_expr(&format!("(bvand {} {})", flags.lhs, flags.rhs), flags.w64);
        let zero = if flags.w64 {
            "#x0000000000000000"
        } else {
            "#x00000000"
        };
        return match cond {
            Cond::Eq => format!("(= {masked} {zero})"),
            Cond::Ne => format!("(not (= {masked} {zero}))"),
            Cond::Slt => format!("(bvslt {masked} {zero})"),
            Cond::Sge => format!("(bvsge {masked} {zero})"),
            Cond::Sle => format!("(bvsle {masked} {zero})"),
            Cond::Sgt => format!("(bvsgt {masked} {zero})"),
            _ => String::from("false"),
        };
    }
    let l = mask_expr(&flags.lhs, flags.w64);
    let r = mask_expr(&flags.rhs, flags.w64);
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

fn sym_exec_dag(
    ops: &[MicroOp],
    pc: usize,
    mut st: SymState,
    ret_reg: u8,
    budget: usize,
) -> Result<String, String> {
    if budget == 0 {
        return Err(String::from("symbolic path budget exceeded"));
    }
    let mut cur = pc;
    let mut steps = 0usize;
    while cur < ops.len() {
        steps += 1;
        if steps > 128 {
            return Err(String::from("instruction step cap exceeded"));
        }
        match &ops[cur] {
            MicroOp::Nop => cur += 1,
            MicroOp::Ret => return Ok(st.read_reg(ret_reg)),
            MicroOp::Unsupported(off) => {
                return Err(format!("unmodeled opcode at byte offset {off}"));
            }
            MicroOp::Mov { dst, src, w64 } => {
                let v = match src {
                    Src::Reg(r) => st.read_reg(*r),
                    Src::Imm(imm) => bv_lit(*imm),
                };
                st.write_reg(*dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movk {
                dst,
                imm16,
                shift,
                w64,
            } => {
                let prev = st.read_reg(*dst);
                let clear_mask = !(0xffffu64 << (*shift as u32));
                let ins = u64::from(*imm16) << (*shift as u32);
                let expr = format!(
                    "(bvor (bvand {prev} {}) {})",
                    bv_lit(clear_mask),
                    bv_lit(ins)
                );
                st.write_reg(*dst, expr, *w64);
                cur += 1;
            }
            MicroOp::Movzx8 { dst, src, w64 } => {
                let v = format!("(bvand {} #x00000000000000ff)", st.read_reg(*src));
                st.write_reg(*dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movzx16 { dst, src, w64 } => {
                let v = format!("(bvand {} #x000000000000ffff)", st.read_reg(*src));
                st.write_reg(*dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movsxd { dst, src } => {
                let v = format!(
                    "((_ sign_extend 32) ((_ extract 31 0) {}))",
                    st.read_reg(*src)
                );
                st.write_reg(*dst, v, true);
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
                let mut acc = st.read_reg(*base);
                if let Some(ir) = idx {
                    let scaled = format!("(bvmul {} {})", st.read_reg(*ir), bv_lit(*scale));
                    acc = format!("(bvadd {acc} {scaled})");
                }
                if *disp != 0 {
                    acc = format!("(bvadd {acc} {})", bv_lit(*disp));
                }
                st.write_reg(*dst, acc, *w64);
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
                let l = st.read_reg(*lhs);
                let r = match rhs {
                    Src::Reg(rr) => st.read_reg(*rr),
                    Src::Imm(imm) => bv_lit(*imm),
                };
                let expr = match kind {
                    AluKind::Add => format!("(bvadd {l} {r})"),
                    AluKind::Sub => format!("(bvsub {l} {r})"),
                    AluKind::Mul => format!("(bvmul {l} {r})"),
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
                            lhs: expr.clone(),
                            rhs: String::from("#x0000000000000000"),
                            w64: *w64,
                            is_test: false,
                        };
                    }
                }
                st.write_reg(*dst, expr, *w64);
                cur += 1;
            }
            MicroOp::Not { dst, src, w64 } => {
                let expr = format!("(bvnot {})", st.read_reg(*src));
                st.write_reg(*dst, expr, *w64);
                cur += 1;
            }
            MicroOp::Neg { dst, src, w64 } => {
                let expr = format!("(bvneg {})", st.read_reg(*src));
                st.flags = SymFlags {
                    lhs: String::from("#x0000000000000000"),
                    rhs: st.read_reg(*src),
                    w64: *w64,
                    is_test: false,
                };
                st.write_reg(*dst, expr, *w64);
                cur += 1;
            }
            MicroOp::Cmp { lhs, rhs, w64 } => {
                let r = match rhs {
                    Src::Reg(rr) => st.read_reg(*rr),
                    Src::Imm(imm) => bv_lit(*imm),
                };
                st.flags = SymFlags {
                    lhs: st.read_reg(*lhs),
                    rhs: r,
                    w64: *w64,
                    is_test: false,
                };
                cur += 1;
            }
            MicroOp::Test { lhs, rhs, w64 } => {
                let r = match rhs {
                    Src::Reg(rr) => st.read_reg(*rr),
                    Src::Imm(imm) => bv_lit(*imm),
                };
                st.flags = SymFlags {
                    lhs: st.read_reg(*lhs),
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
                let c = cond_to_smt(*cond, &st.flags);
                let t = st.read_reg(*src);
                let f = st.read_reg(*dst);
                st.write_reg(*dst, format!("(ite {c} {t} {f})"), *w64);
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
                let c = cond_to_smt(*cond, &st.flags);
                let t = st.read_reg(*rn);
                let mut f = st.read_reg(*rm);
                if *inv {
                    f = format!("(bvnot {f})");
                }
                if *neg {
                    f = format!("(bvneg {f})");
                }
                if *inc {
                    f = format!("(bvadd {f} #x0000000000000001)");
                }
                st.write_reg(*dst, format!("(ite {c} {t} {f})"), *w64);
                cur += 1;
            }
            MicroOp::Setcc { cond, dst } => {
                let c = cond_to_smt(*cond, &st.flags);
                let prev = st.read_reg(*dst);
                let low = format!("(ite {c} #x0000000000000001 #x0000000000000000)");
                let merged = format!("(bvor (bvand {prev} #xffffffffffffff00) {low})");
                st.write_reg(*dst, merged, true);
                cur += 1;
            }
            MicroOp::Push(r) => {
                st.stack.push(st.read_reg(*r));
                cur += 1;
            }
            MicroOp::Pop(r) => {
                let v = st
                    .stack
                    .pop()
                    .unwrap_or_else(|| String::from("#x0000000000000000"));
                st.write_reg(*r, v, true);
                cur += 1;
            }
            MicroOp::StoreSlot { slot, src, w64 } => {
                let v = st.read_reg(*src);
                if let Some(s) = st.slots.get_mut(*slot) {
                    *s = if *w64 {
                        v
                    } else {
                        format!("(bvand {v} #x00000000ffffffff)")
                    };
                }
                cur += 1;
            }
            MicroOp::LoadSlot { dst, slot, w64 } => {
                let v = st
                    .slots
                    .get(*slot)
                    .cloned()
                    .unwrap_or_else(|| String::from("#x0000000000000000"));
                st.write_reg(*dst, v, *w64);
                cur += 1;
            }
            MicroOp::Jmp(tgt) => {
                if *tgt <= cur {
                    return Err(String::from(
                        "backward loop jump not supported in automated B2 DAG lifter (use V4 Lean 4)",
                    ));
                }
                cur = *tgt;
            }
            MicroOp::Jcc(cond, tgt) => {
                if *tgt <= cur {
                    return Err(String::from(
                        "backward conditional branch not supported in automated B2 DAG lifter",
                    ));
                }
                let c = cond_to_smt(*cond, &st.flags);
                let taken = sym_exec_dag(ops, *tgt, st.clone(), ret_reg, budget - 1)?;
                let fall = sym_exec_dag(ops, cur + 1, st, ret_reg, budget - 1)?;
                return Ok(format!("(ite {c} {taken} {fall})"));
            }
            MicroOp::Cbz {
                reg,
                target,
                non_zero,
                w64,
            } => {
                if *target <= cur {
                    return Err(String::from(
                        "backward cbz/cbnz branch not supported in automated B2 DAG lifter",
                    ));
                }
                let rv = mask_expr(&st.read_reg(*reg), *w64);
                let zero = if *w64 {
                    "#x0000000000000000"
                } else {
                    "#x00000000"
                };
                let c = if *non_zero {
                    format!("(not (= {rv} {zero}))")
                } else {
                    format!("(= {rv} {zero})")
                };
                let taken = sym_exec_dag(ops, *target, st.clone(), ret_reg, budget - 1)?;
                let fall = sym_exec_dag(ops, cur + 1, st, ret_reg, budget - 1)?;
                return Ok(format!("(ite {c} {taken} {fall})"));
            }
        }
    }
    Ok(st.read_reg(ret_reg))
}

fn is_signed_ty(ty: &str) -> bool {
    matches!(
        ty.trim().to_ascii_lowercase().as_str(),
        "i8" | "i16" | "i32" | "i64" | "isize" | "int"
    )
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
            _ => Err(format!("builtin '{name}' unsupported in QF_BV")),
        },
    }
}

fn build_qfbv_script(
    ops: &[MicroOp],
    abi: CallingAbi,
    contract: &ContractSpec,
    param_order: &[String],
    return_type: &str,
    smt_seed: u32,
) -> Result<String, String> {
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

    let is_arm64 = abi == CallingAbi::Aapcs64;
    let mut regs = vec![String::from("#x0000000000000000"); if is_arm64 { 32 } else { 16 }];
    for (idx, p_name) in ordered_params.iter().enumerate() {
        regs[arg_regs[idx] as usize] = p_name.clone();
    }
    let st = SymState {
        regs,
        slots: vec![String::from("#x0000000000000000"); 16],
        stack: Vec::new(),
        flags: SymFlags {
            lhs: String::from("#x0000000000000000"),
            rhs: String::from("#x0000000000000000"),
            w64: true,
            is_test: false,
        },
        is_arm64,
    };
    let ret_expr = sym_exec_dag(ops, 0, st, ret_reg_for_abi(abi), 16)?;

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
    let ret_ty_lower = return_type.trim().to_ascii_lowercase();
    if ret_ty_lower == "bool" || ret_ty_lower == "boolean" {
        script.push_str(&format!(
            "(define-fun result () Bool (not (= (bvand {ret_expr} #x00000000000000ff) #x0000000000000000)))\n"
        ));
    } else {
        script.push_str(&format!(
            "(define-fun result () (_ BitVec 64) {ret_expr})\n"
        ));
    }
    script.push_str(&format!("(assert {req_bv})\n"));
    script.push_str(&format!("(assert (not {ens_bv}))\n"));
    script.push_str("(check-sat)\n(get-model)\n");
    Ok(script)
}

// ---------------------------------------------------------------------------
// Concrete Pure-Rust ISA BitVector Simulator (offline fallback when z3 is absent)
// ---------------------------------------------------------------------------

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

fn simulate_micro_ops(ops: &[MicroOp], abi: CallingAbi, args: &[u64]) -> Result<u64, String> {
    let is_arm64 = abi == CallingAbi::Aapcs64;
    let mut regs = vec![0u64; if is_arm64 { 32 } else { 16 }];
    let mut slots = [0u64; 16];
    let mut stack = Vec::new();
    let arg_regs = arg_regs_for_abi(abi);
    for (i, &val) in args.iter().enumerate() {
        if let Some(&r) = arg_regs.get(i) {
            regs[r as usize] = val;
        }
    }
    let read = |regs: &[u64], r: u8| -> u64 {
        if is_arm64 && r == 31 {
            0
        } else {
            regs.get(r as usize).copied().unwrap_or(0)
        }
    };
    let write = |regs: &mut [u64], r: u8, v: u64, w64: bool| {
        if is_arm64 && r == 31 {
            return;
        }
        if let Some(slot) = regs.get_mut(r as usize) {
            *slot = if w64 { v } else { v & 0xffff_ffff };
        }
    };

    let (mut fl_l, mut fl_r, mut fl_w64, mut fl_test) = (0u64, 0u64, true, false);
    let mut pc = 0usize;
    let mut steps = 0usize;
    while pc < ops.len() {
        steps += 1;
        if steps > 256 {
            return Err(String::from("concrete ISA simulation step cap exceeded"));
        }
        match &ops[pc] {
            MicroOp::Nop => pc += 1,
            MicroOp::Ret => return Ok(read(&regs, ret_reg_for_abi(abi))),
            MicroOp::Unsupported(off) => {
                return Err(format!("unmodeled opcode at byte offset {off}"));
            }
            MicroOp::Mov { dst, src, w64 } => {
                let v = match src {
                    Src::Reg(r) => read(&regs, *r),
                    Src::Imm(imm) => *imm,
                };
                write(&mut regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Movk {
                dst,
                imm16,
                shift,
                w64,
            } => {
                let prev = read(&regs, *dst);
                let val = (prev & !(0xffffu64 << (*shift as u32)))
                    | (u64::from(*imm16) << (*shift as u32));
                write(&mut regs, *dst, val, *w64);
                pc += 1;
            }
            MicroOp::Movzx8 { dst, src, w64 } => {
                let v = read(&regs, *src) & 0xff;
                write(&mut regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Movzx16 { dst, src, w64 } => {
                let v = read(&regs, *src) & 0xffff;
                write(&mut regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Movsxd { dst, src } => {
                let v = (read(&regs, *src) as u32 as i32 as i64) as u64;
                write(&mut regs, *dst, v, true);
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
                let mut v = read(&regs, *base);
                if let Some(ir) = idx {
                    v = v.wrapping_add(read(&regs, *ir).wrapping_mul(*scale));
                }
                v = v.wrapping_add(*disp);
                write(&mut regs, *dst, v, *w64);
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
                let l = read(&regs, *lhs);
                let r = match rhs {
                    Src::Reg(rr) => read(&regs, *rr),
                    Src::Imm(imm) => *imm,
                };
                let res = match kind {
                    AluKind::Add => l.wrapping_add(r),
                    AluKind::Sub => l.wrapping_sub(r),
                    AluKind::Mul => l.wrapping_mul(r),
                    AluKind::And => l & r,
                    AluKind::Or => l | r,
                    AluKind::Xor => l ^ r,
                    AluKind::Shl => {
                        let sh = (r & if *w64 { 63 } else { 31 }) as u32;
                        l.wrapping_shl(sh)
                    }
                    AluKind::Lshr => {
                        let sh = (r & if *w64 { 63 } else { 31 }) as u32;
                        if *w64 {
                            l >> sh
                        } else {
                            u64::from((l as u32) >> sh)
                        }
                    }
                    AluKind::Ashr => {
                        let sh = (r & if *w64 { 63 } else { 31 }) as u32;
                        if *w64 {
                            ((l as i64) >> sh) as u64
                        } else {
                            u64::from(((l as u32 as i32) >> sh) as u32)
                        }
                    }
                };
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
                write(&mut regs, *dst, res, *w64);
                pc += 1;
            }
            MicroOp::Not { dst, src, w64 } => {
                let v = !read(&regs, *src);
                write(&mut regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Neg { dst, src, w64 } => {
                let s = read(&regs, *src);
                fl_l = 0;
                fl_r = s;
                fl_w64 = *w64;
                fl_test = false;
                write(&mut regs, *dst, s.wrapping_neg(), *w64);
                pc += 1;
            }
            MicroOp::Cmp { lhs, rhs, w64 } => {
                fl_l = read(&regs, *lhs);
                fl_r = match rhs {
                    Src::Reg(rr) => read(&regs, *rr),
                    Src::Imm(imm) => *imm,
                };
                fl_w64 = *w64;
                fl_test = false;
                pc += 1;
            }
            MicroOp::Test { lhs, rhs, w64 } => {
                fl_l = read(&regs, *lhs);
                fl_r = match rhs {
                    Src::Reg(rr) => read(&regs, *rr),
                    Src::Imm(imm) => *imm,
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
                if eval_cond_concrete(*cond, fl_l, fl_r, fl_w64, fl_test) {
                    let v = read(&regs, *src);
                    write(&mut regs, *dst, v, *w64);
                }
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
                    read(&regs, *rn)
                } else {
                    let mut m = read(&regs, *rm);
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
                write(&mut regs, *dst, v, *w64);
                pc += 1;
            }
            MicroOp::Setcc { cond, dst } => {
                let bit = u64::from(eval_cond_concrete(*cond, fl_l, fl_r, fl_w64, fl_test));
                let prev = read(&regs, *dst);
                write(&mut regs, *dst, (prev & !0xff) | bit, true);
                pc += 1;
            }
            MicroOp::Push(r) => {
                stack.push(read(&regs, *r));
                pc += 1;
            }
            MicroOp::Pop(r) => {
                let v = stack.pop().unwrap_or(0);
                write(&mut regs, *r, v, true);
                pc += 1;
            }
            MicroOp::StoreSlot { slot, src, w64 } => {
                let v = read(&regs, *src);
                slots[*slot] = if *w64 { v } else { v & 0xffff_ffff };
                pc += 1;
            }
            MicroOp::LoadSlot { dst, slot, w64 } => {
                write(&mut regs, *dst, slots[*slot], *w64);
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
                let v = read(&regs, *reg);
                let masked = if *w64 { v } else { v & 0xffff_ffff };
                let take = if *non_zero { masked != 0 } else { masked == 0 };
                if take {
                    pc = *target;
                } else {
                    pc += 1;
                }
            }
        }
    }
    Ok(read(&regs, ret_reg_for_abi(abi)))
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

/// Layer B1 + B2: Inspect any ELF64 / PE32+ / Mach-O 64 binary and automatically verify the
/// extracted function machine code (`x86_64` SysV/Win64 or `aarch64` AAPCS64) against `contract`
/// using SMT-LIB2 `QF_BV` (`z3 -in`) with an offline Pure-Rust ISA boundary simulator fallback.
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

    let ops = match extracted.arch {
        BinaryArch::X86_64 => decode_x86_64_ops(extracted.bytes),
        BinaryArch::Aarch64 => decode_aarch64_ops(extracted.bytes),
        other => {
            return AdapterVerifyResult::blocked(
                AdapterStatus::SubsetRefused,
                "cellproof-binary-b2",
                format!(
                    "B2 automated ISA lifter supports x86_64 and aarch64 (got {})",
                    other.as_str()
                ),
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

    let ordered_params: Vec<String> = if !param_order.is_empty() {
        param_order.to_vec()
    } else {
        contract.params.keys().cloned().collect()
    };

    let script = match build_qfbv_script(
        &ops,
        extracted.abi,
        contract,
        &ordered_params,
        return_type,
        limits.smt_seed,
    ) {
        Ok(s) => s,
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

    let z3_out = runner.run(
        &CommandSpec::new("z3", ["-in"]).with_stdin(script.into_bytes()),
        limits,
    );
    let combined = format!("{}\n{}", z3_out.stdout, z3_out.stderr)
        .trim()
        .to_string();

    if z3_out.status == RunStatus::Timeout {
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
            let inputs = parse_z3_bv_model(&z3_out.stdout, &ordered_params);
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
                        "Compiled binary {} ({}) violates ensures `{}`",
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

    // Offline fallback when z3 is unavailable: execute concrete boundary witnesses on lifted ISA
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
        let mut arg_vals = Vec::with_capacity(ordered_params.len());
        let mut all_int = true;
        for p in &ordered_params {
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
        let sim_ret = match simulate_micro_ops(&ops, extracted.abi, &arg_vals) {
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
                    "z3 unavailable; verified {checked} concrete boundary witnesses on {} decoded {} ({}) instructions",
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
            "B1 + offline ISA simulation passed ({checked} witnesses; install z3 for full V3 QF_BV proof)"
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

        // 2. macOS Mach-O 64 ARM64 AAPCS64: `add x0, x0, x1; ret` (offline simulator, no z3)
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
        assert_eq!(mac_res.assurance_level, "V1");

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
}
