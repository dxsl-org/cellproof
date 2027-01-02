// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure Safe-Rust ISA decoders (`x86_64`, `aarch64`, `riscv64`) and ABI register maps.

use super::*;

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

type X86MemOperand = (usize, u8, Option<u8>, u64, i64, Option<u64>);

/// Decode any general x86-64 ModRM + SIB + disp memory addressing mode, including
/// RIP-relative (`mod == 0 && rm == 5`), returning `Option<X86MemOperand>`.
fn decode_x86_mem_rip(
    code: &[u8],
    off: usize,
    rex_x: u8,
    rex_b: u8,
    fn_addr: u64,
    trailing_imm_bytes: usize,
) -> Option<X86MemOperand> {
    let modrm = *code.get(off)?;
    let mode = modrm >> 6;
    let rm = modrm & 7;
    if mode == 0 && rm == 5 {
        let disp = read_u32(code, off + 1)? as i32;
        let next_off = off + 5 + trailing_imm_bytes;
        let target = fn_addr
            .wrapping_add(next_off as u64)
            .wrapping_add(sext_i32(disp));
        return Some((5, X86_RIP_REG, None, 1, 0, Some(target)));
    }
    let (consumed, base, idx, scale, disp) = decode_x86_mem(code, off, rex_x, rex_b)?;
    Some((consumed, base, idx, scale, disp, None))
}

fn decode_x86_64_ops(code: &[u8], fn_addr: u64) -> (Vec<MicroOp>, Vec<usize>) {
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

        let mut w16 = false;
        if code[i] == 0x66 {
            w16 = true;
            i += 1;
            if i >= n {
                items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                break;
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
        let has_rex = rex != 0;
        let w64 = (rex & 0x08) != 0;
        if w64 {
            w16 = false;
        }
        let rex_r = ((rex & 0x04) != 0) as u8 * 8;
        let rex_x = ((rex & 0x02) != 0) as u8 * 8;
        let rex_b = ((rex & 0x01) != 0) as u8 * 8;

        let op = code[i];
        i += 1;

        if w16 && !matches!(op, 0x89 | 0x8b | 0xc7 | 0x98) {
            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
            break;
        }

        match op {
            0x50..=0x57 => items.push((start, RawItem::Op(MicroOp::Push(rex_b | (op - 0x50))))),
            0x58..=0x5f => items.push((start, RawItem::Op(MicroOp::Pop(rex_b | (op - 0x58))))),
            0x98 => {
                // CBW / CWDE / CDQE (CLTQ)
                if w64 {
                    items.push((start, RawItem::Op(MicroOp::Movsxd { dst: 0, src: 0 })));
                } else if w16 {
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Movsx8 {
                            dst: X86_TMP_REG,
                            src: 0,
                            w64: true,
                        }),
                    ));
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MovLow16 {
                            dst: 0,
                            src: Src::Reg(X86_TMP_REG),
                        }),
                    ));
                } else {
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Movsx16 {
                            dst: 0,
                            src: 0,
                            w64: false,
                        }),
                    ));
                }
            }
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
                } else if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                    decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, 0)
                {
                    i += consumed;
                    if let Some(target) = rip_addr {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst: X86_RIP_REG,
                                src: Src::Imm(target),
                                w64: true,
                            }),
                        ));
                    }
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
                if is_byte && !has_rex && ((modrm >> 3) & 7) >= 4 {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
                if (modrm >> 6) == 0b11 {
                    i += 1;
                    let rm = rex_b | (modrm & 7);
                    if is_byte && !has_rex && (modrm & 7) >= 4 {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                    let (dst, src) = if is_store { (rm, reg) } else { (reg, rm) };
                    if is_byte {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MovLow8 {
                                dst,
                                src: Src::Reg(src),
                            }),
                        ));
                    } else if w16 {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MovLow16 {
                                dst,
                                src: Src::Reg(src),
                            }),
                        ));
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
                } else if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                    decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, 0)
                {
                    i += consumed;
                    if let Some(target) = rip_addr {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst: X86_RIP_REG,
                                src: Src::Imm(target),
                                w64: true,
                            }),
                        ));
                    }
                    let size = if is_byte {
                        1
                    } else if w16 {
                        2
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
                    } else if is_byte {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MemLoad {
                                dst: X86_TMP_REG,
                                base,
                                idx,
                                scale,
                                disp,
                                size: 1,
                                signed: false,
                                w64: true,
                            }),
                        ));
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MovLow8 {
                                dst: reg,
                                src: Src::Reg(X86_TMP_REG),
                            }),
                        ));
                    } else if w16 {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MemLoad {
                                dst: X86_TMP_REG,
                                base,
                                idx,
                                scale,
                                disp,
                                size: 2,
                                signed: false,
                                w64: true,
                            }),
                        ));
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MovLow16 {
                                dst: reg,
                                src: Src::Reg(X86_TMP_REG),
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
                let imm_len = if is_byte {
                    1
                } else if w16 {
                    2
                } else {
                    4
                };
                let modrm = code[i];
                if (modrm >> 6) == 0b11 {
                    if is_byte && !has_rex && (modrm & 7) >= 4 {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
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
                    } else if w16 {
                        if let Some(v) = read_u16(code, i) {
                            i += 2;
                            u64::from(v)
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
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
                    if is_byte {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MovLow8 {
                                dst,
                                src: Src::Imm(imm),
                            }),
                        ));
                    } else if w16 {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MovLow16 {
                                dst,
                                src: Src::Imm(imm),
                            }),
                        ));
                    } else {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst,
                                src: Src::Imm(imm),
                                w64,
                            }),
                        ));
                    }
                } else if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                    decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, imm_len)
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
                    } else if w16 {
                        if let Some(v) = read_u16(code, i) {
                            i += 2;
                            u64::from(v)
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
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
                    if let Some(target) = rip_addr {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst: X86_RIP_REG,
                                src: Src::Imm(target),
                                w64: true,
                            }),
                        ));
                    }
                    let size = if is_byte {
                        1
                    } else if w16 {
                        2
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
                if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                    decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, 0)
                {
                    i += consumed;
                    if let Some(target) = rip_addr {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst,
                                src: Src::Imm(target),
                                w64,
                            }),
                        ));
                    } else {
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
                    }
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x38 | 0x3a | 0x84 if i < n => {
                // 8-bit CMP r/m8, r8 (`0x38`), CMP r8, r/m8 (`0x3a`), TEST r/m8, r8 (`0x84`)
                let modrm = code[i];
                let reg = rex_r | ((modrm >> 3) & 7);
                if !has_rex && ((modrm >> 3) & 7) >= 4 {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
                if (modrm >> 6) == 0b11 {
                    if !has_rex && (modrm & 7) >= 4 {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                    i += 1;
                    let rm = rex_b | (modrm & 7);
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Movzx8 {
                            dst: X86_TMP_REG,
                            src: rm,
                            w64: false,
                        }),
                    ));
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Movzx8 {
                            dst: X86_RIP_REG,
                            src: reg,
                            w64: false,
                        }),
                    ));
                    let mop = match op {
                        0x38 => MicroOp::Cmp {
                            lhs: X86_TMP_REG,
                            rhs: Src::Reg(X86_RIP_REG),
                            w64: false,
                        },
                        0x3a => MicroOp::Cmp {
                            lhs: X86_RIP_REG,
                            rhs: Src::Reg(X86_TMP_REG),
                            w64: false,
                        },
                        _ => MicroOp::Test {
                            lhs: X86_TMP_REG,
                            rhs: Src::Reg(X86_RIP_REG),
                            w64: false,
                        },
                    };
                    items.push((start, RawItem::Op(mop)));
                } else if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                    decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, 0)
                {
                    i += consumed;
                    if let Some(target) = rip_addr {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst: X86_RIP_REG,
                                src: Src::Imm(target),
                                w64: true,
                            }),
                        ));
                    }
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MemLoad {
                            dst: X86_TMP_REG,
                            base,
                            idx,
                            scale,
                            disp,
                            size: 1,
                            signed: false,
                            w64: false,
                        }),
                    ));
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Movzx8 {
                            dst: X86_RIP_REG,
                            src: reg,
                            w64: false,
                        }),
                    ));
                    let mop = match op {
                        0x38 => MicroOp::Cmp {
                            lhs: X86_TMP_REG,
                            rhs: Src::Reg(X86_RIP_REG),
                            w64: false,
                        },
                        0x3a => MicroOp::Cmp {
                            lhs: X86_RIP_REG,
                            rhs: Src::Reg(X86_TMP_REG),
                            w64: false,
                        },
                        _ => MicroOp::Test {
                            lhs: X86_TMP_REG,
                            rhs: Src::Reg(X86_RIP_REG),
                            w64: false,
                        },
                    };
                    items.push((start, RawItem::Op(mop)));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x69 | 0x6b if i < n => {
                let modrm = code[i];
                let dst = rex_r | ((modrm >> 3) & 7);
                let imm_len = if op == 0x6b { 1 } else { 4 };
                if (modrm >> 6) == 0b11 {
                    i += 1;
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
                } else if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                    decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, imm_len)
                {
                    i += consumed;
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
                    if let Some(target) = rip_addr {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst: X86_RIP_REG,
                                src: Src::Imm(target),
                                w64: true,
                            }),
                        ));
                    }
                    items.push((
                        start,
                        RawItem::Op(MicroOp::MemLoad {
                            dst: X86_TMP_REG,
                            base,
                            idx,
                            scale,
                            disp,
                            size: if w64 { 8 } else { 4 },
                            signed: false,
                            w64,
                        }),
                    ));
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Alu {
                            kind: AluKind::Mul,
                            dst,
                            lhs: X86_TMP_REG,
                            rhs: Src::Imm(imm),
                            w64,
                            set_flags: false,
                        }),
                    ));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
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
                } else if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                    decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, 0)
                {
                    i += consumed;
                    if let Some(target) = rip_addr {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst: X86_RIP_REG,
                                src: Src::Imm(target),
                                w64: true,
                            }),
                        ));
                    }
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
                    if is_byte && !has_rex && (modrm & 7) >= 4 {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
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
                } else if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                    decode_x86_mem_rip(
                        code,
                        i,
                        rex_x,
                        rex_b,
                        fn_addr,
                        if op == 0x83 || op == 0x80 { 1 } else { 4 },
                    )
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
                    if let Some(target) = rip_addr {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst: X86_RIP_REG,
                                src: Src::Imm(target),
                                w64: true,
                            }),
                        ));
                    }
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
            0xf6 if i < n => {
                let modrm = code[i];
                let ext = (modrm >> 3) & 7;
                if (modrm >> 6) == 0b11 {
                    if !has_rex && (modrm & 7) >= 4 {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                    i += 1;
                    let dst = rex_b | (modrm & 7);
                    if ext == 0 {
                        if i >= n {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                        let imm = u64::from(code[i]);
                        i += 1;
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Movzx8 {
                                dst: X86_TMP_REG,
                                src: dst,
                                w64: false,
                            }),
                        ));
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Test {
                                lhs: X86_TMP_REG,
                                rhs: Src::Imm(imm),
                                w64: false,
                            }),
                        ));
                    } else {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                } else if ext == 0 {
                    if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                        decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, 1)
                    {
                        i += consumed;
                        if i >= n {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                        let imm = u64::from(code[i]);
                        i += 1;
                        if let Some(target) = rip_addr {
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Mov {
                                    dst: X86_RIP_REG,
                                    src: Src::Imm(target),
                                    w64: true,
                                }),
                            ));
                        }
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MemLoad {
                                dst: X86_TMP_REG,
                                base,
                                idx,
                                scale,
                                disp,
                                size: 1,
                                signed: false,
                                w64: false,
                            }),
                        ));
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Test {
                                lhs: X86_TMP_REG,
                                rhs: Src::Imm(imm),
                                w64: false,
                            }),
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
            0xf7 if i < n && (code[i] >> 6) != 0b11 && ((code[i] >> 3) & 7) == 0 => {
                // `test m32/m64, imm32` (emitted by rustc for enum/Option tag checks on stack)
                if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                    decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, 4)
                {
                    i += consumed;
                    if let Some(v) = read_u32(code, i) {
                        i += 4;
                        if let Some(target) = rip_addr {
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Mov {
                                    dst: X86_RIP_REG,
                                    src: Src::Imm(target),
                                    w64: true,
                                }),
                            ));
                        }
                        items.push((
                            start,
                            RawItem::Op(MicroOp::MemLoad {
                                dst: X86_TMP_REG,
                                base,
                                idx,
                                scale,
                                disp,
                                size: if w64 { 8 } else { 4 },
                                signed: false,
                                w64,
                            }),
                        ));
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Test {
                                lhs: X86_TMP_REG,
                                rhs: Src::Imm(sext_i32(v as i32)),
                                w64,
                            }),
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
                        RawItem::Op(MicroOp::MulWide {
                            src: dst,
                            signed: ext == 5,
                            w64,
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
            0xff if i < n => {
                let modrm = code[i];
                let ext = (modrm >> 3) & 7;
                if ext == 2 && modrm == 0x15 {
                    // `call *disp32(%rip)` (ELF64 PIE GOT / PE32+ IAT call)
                    if let Some(rel) = read_u32(code, i + 1) {
                        i += 5;
                        let got = fn_addr
                            .wrapping_add(i as u64)
                            .wrapping_add(sext_i32(rel as i32));
                        items.push((start, RawItem::Op(MicroOp::CallIndirectGot(got))));
                    } else {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                } else if ext == 4 && modrm == 0x25 {
                    // `jmp *disp32(%rip)` (ELF64 PLT stub / GOT tail call / PE32+ IAT jump)
                    if let Some(rel) = read_u32(code, i + 1) {
                        i += 5;
                        let got = fn_addr
                            .wrapping_add(i as u64)
                            .wrapping_add(sext_i32(rel as i32));
                        items.push((start, RawItem::Op(MicroOp::TailCallIndirectGot(got))));
                    } else {
                        items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                        break;
                    }
                } else if ext == 4 && (modrm >> 6) == 0b11 {
                    // `jmp *%reg` (PIC relative jump-table dispatch)
                    i += 1;
                    let reg = rex_b | (modrm & 7);
                    items.push((start, RawItem::Op(MicroOp::JmpReg(reg))));
                } else if ext == 0 || ext == 1 {
                    // `inc` / `dec` r/m32 or r/m64
                    let kind = if ext == 0 { AluKind::Add } else { AluKind::Sub };
                    if (modrm >> 6) == 0b11 {
                        i += 1;
                        let dst = rex_b | (modrm & 7);
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind,
                                dst,
                                lhs: dst,
                                rhs: Src::Imm(1),
                                w64,
                                set_flags: true,
                            }),
                        ));
                    } else if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                        decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, 0)
                    {
                        i += consumed;
                        if let Some(target) = rip_addr {
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Mov {
                                    dst: X86_RIP_REG,
                                    src: Src::Imm(target),
                                    w64: true,
                                }),
                            ));
                        }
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
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind,
                                dst: X86_TMP_REG,
                                lhs: X86_TMP_REG,
                                rhs: Src::Imm(1),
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
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x0f if i < n => {
                let op2 = code[i];
                i += 1;
                match op2 {
                    0x0b => {
                        // `ud2` explicit hardware trap — keep decoding subsequent blocks!
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Trap {
                                offset: start,
                                kind: "ud2",
                            }),
                        ));
                    }
                    0x1f => {
                        if let Some(skip) = skip_x86_modrm_mem(code, i) {
                            i += skip;
                            items.push((start, RawItem::Op(MicroOp::Nop)));
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                    }
                    0xaf if i < n => {
                        let modrm = code[i];
                        let dst = rex_r | ((modrm >> 3) & 7);
                        if (modrm >> 6) == 0b11 {
                            i += 1;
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
                        } else if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                            decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, 0)
                        {
                            i += consumed;
                            if let Some(target) = rip_addr {
                                items.push((
                                    start,
                                    RawItem::Op(MicroOp::Mov {
                                        dst: X86_RIP_REG,
                                        src: Src::Imm(target),
                                        w64: true,
                                    }),
                                ));
                            }
                            items.push((
                                start,
                                RawItem::Op(MicroOp::MemLoad {
                                    dst: X86_TMP_REG,
                                    base,
                                    idx,
                                    scale,
                                    disp,
                                    size: if w64 { 8 } else { 4 },
                                    signed: false,
                                    w64,
                                }),
                            ));
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Alu {
                                    kind: AluKind::Mul,
                                    dst,
                                    lhs: dst,
                                    rhs: Src::Reg(X86_TMP_REG),
                                    w64,
                                    set_flags: false,
                                }),
                            ));
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                    }
                    0x40..=0x4f if i < n => {
                        let modrm = code[i];
                        let dst = rex_r | ((modrm >> 3) & 7);
                        let Some(cond) = x86_cond(op2) else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        };
                        if (modrm >> 6) == 0b11 {
                            i += 1;
                            let src = rex_b | (modrm & 7);
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Cmov {
                                    cond,
                                    dst,
                                    src,
                                    w64,
                                }),
                            ));
                        } else if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                            decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, 0)
                        {
                            i += consumed;
                            if let Some(target) = rip_addr {
                                items.push((
                                    start,
                                    RawItem::Op(MicroOp::Mov {
                                        dst: X86_RIP_REG,
                                        src: Src::Imm(target),
                                        w64: true,
                                    }),
                                ));
                            }
                            items.push((
                                start,
                                RawItem::Op(MicroOp::MemLoad {
                                    dst: X86_TMP_REG,
                                    base,
                                    idx,
                                    scale,
                                    disp,
                                    size: if w64 { 8 } else { 4 },
                                    signed: false,
                                    w64,
                                }),
                            ));
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Cmov {
                                    cond,
                                    dst,
                                    src: X86_TMP_REG,
                                    w64,
                                }),
                            ));
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                    }
                    0x90..=0x9f if i < n => {
                        let modrm = code[i];
                        let Some(cond) = x86_cond(op2) else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        };
                        if (modrm >> 6) == 0b11 {
                            if !has_rex && (modrm & 7) >= 4 {
                                items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                                break;
                            }
                            i += 1;
                            let dst = rex_b | (modrm & 7);
                            items.push((start, RawItem::Op(MicroOp::Setcc { cond, dst })));
                        } else if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                            decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, 0)
                        {
                            i += consumed;
                            if let Some(target) = rip_addr {
                                items.push((
                                    start,
                                    RawItem::Op(MicroOp::Mov {
                                        dst: X86_RIP_REG,
                                        src: Src::Imm(target),
                                        w64: true,
                                    }),
                                ));
                            }
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Mov {
                                    dst: X86_TMP_REG,
                                    src: Src::Imm(0),
                                    w64: true,
                                }),
                            ));
                            items.push((
                                start,
                                RawItem::Op(MicroOp::Setcc {
                                    cond,
                                    dst: X86_TMP_REG,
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
                                    size: 1,
                                }),
                            ));
                        } else {
                            items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                            break;
                        }
                    }
                    0xa3 if i < n && (code[i] >> 6) == 0b11 => {
                        // `bt r, r` -> CF = (rm >> (reg & mask)) & 1
                        let modrm = code[i];
                        i += 1;
                        let bit_reg = rex_r | ((modrm >> 3) & 7);
                        let src_reg = rex_b | (modrm & 7);
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Lshr,
                                dst: X86_TMP_REG,
                                lhs: src_reg,
                                rhs: Src::Reg(bit_reg),
                                w64,
                                set_flags: false,
                            }),
                        ));
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::And,
                                dst: X86_TMP_REG,
                                lhs: X86_TMP_REG,
                                rhs: Src::Imm(1),
                                w64: true,
                                set_flags: false,
                            }),
                        ));
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst: X86_RIP_REG,
                                src: Src::Imm(0),
                                w64: true,
                            }),
                        ));
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Cmp {
                                lhs: X86_RIP_REG,
                                rhs: Src::Reg(X86_TMP_REG),
                                w64: true,
                            }),
                        ));
                    }
                    0xba if i + 1 < n && (code[i] >> 6) == 0b11 && ((code[i] >> 3) & 7) == 4 => {
                        // `bt r, imm8` -> CF = (rm >> (imm8 & mask)) & 1
                        let modrm = code[i];
                        let bit_imm = u64::from(code[i + 1]);
                        i += 2;
                        let src_reg = rex_b | (modrm & 7);
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Lshr,
                                dst: X86_TMP_REG,
                                lhs: src_reg,
                                rhs: Src::Imm(bit_imm),
                                w64,
                                set_flags: false,
                            }),
                        ));
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::And,
                                dst: X86_TMP_REG,
                                lhs: X86_TMP_REG,
                                rhs: Src::Imm(1),
                                w64: true,
                                set_flags: false,
                            }),
                        ));
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Mov {
                                dst: X86_RIP_REG,
                                src: Src::Imm(0),
                                w64: true,
                            }),
                        ));
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Cmp {
                                lhs: X86_RIP_REG,
                                rhs: Src::Reg(X86_TMP_REG),
                                w64: true,
                            }),
                        ));
                    }
                    0xc8..=0xcf => {
                        // `bswap r32/r64`
                        let dst = rex_b | (op2 - 0xc8);
                        items.push((start, RawItem::Op(MicroOp::Bswap { dst, w64 })));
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
                            if size == 1 && !has_rex && (modrm & 7) >= 4 {
                                items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                                break;
                            }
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
                        } else if let Some((consumed, base, idx, scale, disp, rip_addr)) =
                            decode_x86_mem_rip(code, i, rex_x, rex_b, fn_addr, 0)
                        {
                            i += consumed;
                            if let Some(target) = rip_addr {
                                items.push((
                                    start,
                                    RawItem::Op(MicroOp::Mov {
                                        dst: X86_RIP_REG,
                                        src: Src::Imm(target),
                                        w64: true,
                                    }),
                                ));
                            }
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
    let mut ops = Vec::with_capacity(items.len());
    let mut offsets = Vec::with_capacity(items.len());
    for (off, item) in items {
        let op = match item {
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
        };
        ops.push(op);
        offsets.push(off);
    }
    (ops, offsets)
}

#[inline]
fn arm64_sp_or_reg(r: u8) -> u8 {
    if r == 31 {
        ARM64_SP_REG
    } else {
        r
    }
}

fn decode_aarch64_ops(code: &[u8], fn_addr: u64) -> (Vec<MicroOp>, Vec<usize>) {
    if code.len() % 4 != 0 || code.is_empty() {
        return (vec![MicroOp::Unsupported(0)], vec![0]);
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
        // BR Xn (indirect register branch for switch jump tables)
        if (insn & 0xffff_fc1f) == 0xd61f_0000 {
            items.push((off, RawItem::Op(MicroOp::JmpReg(rn))));
            continue;
        }
        // BRK #imm16 or UDF #imm16 hardware trap (continue decoding subsequent blocks)
        if (insn & 0xffe0_001f) == 0xd420_0000 {
            items.push((
                off,
                RawItem::Op(MicroOp::Trap {
                    offset: off,
                    kind: "brk",
                }),
            ));
            continue;
        }
        if (insn & 0xffff_0000) == 0x0000_0000 {
            items.push((
                off,
                RawItem::Op(MicroOp::Trap {
                    offset: off,
                    kind: "udf",
                }),
            ));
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
        // ADR / ADRP PC-relative addressing (`op == 0` -> ADR, `op == 1` -> ADRP)
        if (insn & 0x1f00_0000) == 0x1000_0000 {
            let is_adrp = (insn & 0x8000_0000) != 0;
            let immlo = (insn >> 29) & 3;
            let immhi = (insn >> 5) & 0x7_ffff;
            let imm21 = sext_bits((immhi << 2) | immlo, 21);
            let pc_addr = fn_addr.wrapping_add(off as u64);
            let target = if is_adrp {
                (pc_addr & !0xfffu64).wrapping_add((imm21 << 12) as u64)
            } else {
                pc_addr.wrapping_add(imm21 as u64)
            };
            items.push((
                off,
                RawItem::Op(MicroOp::Mov {
                    dst: rd,
                    src: Src::Imm(target),
                    w64: true,
                }),
            ));
            continue;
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
        // MADD / MSUB (`rd = ra +/- (rn * rm)`; MUL when ra == 31 && o0 == 0)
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
            items.push((
                off,
                RawItem::Op(MicroOp::Alu {
                    kind: AluKind::Mul,
                    dst: ARM64_TMP_REG,
                    lhs: rn,
                    rhs: Src::Reg(rm),
                    w64: sf,
                    set_flags: false,
                }),
            ));
            items.push((
                off,
                RawItem::Op(MicroOp::Alu {
                    kind: if o0 == 0 { AluKind::Add } else { AluKind::Sub },
                    dst: rd,
                    lhs: ra,
                    rhs: Src::Reg(ARM64_TMP_REG),
                    w64: sf,
                    set_flags: false,
                }),
            ));
            continue;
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
        if (insn & 0x7fe0_f000) == 0x1ac0_2000 {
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
            } else if imms >= immr && imms <= max_bit {
                // General bitfield extract: UBFX/UXTB/UXTH and SBFX/SXTB/SXTH/SXTW
                let width = imms - immr + 1;
                if !is_signed {
                    if immr == 0 && width == 8 {
                        items.push((
                            off,
                            RawItem::Op(MicroOp::Movzx8 {
                                dst: rd,
                                src: rn,
                                w64: sf,
                            }),
                        ));
                    } else if immr == 0 && width == 16 {
                        items.push((
                            off,
                            RawItem::Op(MicroOp::Movzx16 {
                                dst: rd,
                                src: rn,
                                w64: sf,
                            }),
                        ));
                    } else {
                        let shifted_reg = if immr > 0 {
                            items.push((
                                off,
                                RawItem::Op(MicroOp::Alu {
                                    kind: AluKind::Lshr,
                                    dst: ARM64_TMP_REG,
                                    lhs: rn,
                                    rhs: Src::Imm(immr),
                                    w64: sf,
                                    set_flags: false,
                                }),
                            ));
                            ARM64_TMP_REG
                        } else {
                            rn
                        };
                        let mask = if width >= 64 {
                            u64::MAX
                        } else {
                            (1u64 << width) - 1
                        };
                        items.push((
                            off,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::And,
                                dst: rd,
                                lhs: shifted_reg,
                                rhs: Src::Imm(mask),
                                w64: sf,
                                set_flags: false,
                            }),
                        ));
                    }
                    continue;
                } else {
                    if immr == 0 && width == 8 {
                        items.push((
                            off,
                            RawItem::Op(MicroOp::Movsx8 {
                                dst: rd,
                                src: rn,
                                w64: sf,
                            }),
                        ));
                    } else if immr == 0 && width == 16 {
                        items.push((
                            off,
                            RawItem::Op(MicroOp::Movsx16 {
                                dst: rd,
                                src: rn,
                                w64: sf,
                            }),
                        ));
                    } else if immr == 0 && width == 32 && sf {
                        items.push((off, RawItem::Op(MicroOp::Movsxd { dst: rd, src: rn })));
                    } else {
                        let total_w = if sf { 64 } else { 32 };
                        let shl_amt = total_w - (imms + 1);
                        let asr_amt = total_w - width;
                        items.push((
                            off,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Shl,
                                dst: ARM64_TMP_REG,
                                lhs: rn,
                                rhs: Src::Imm(shl_amt),
                                w64: sf,
                                set_flags: false,
                            }),
                        ));
                        items.push((
                            off,
                            RawItem::Op(MicroOp::Alu {
                                kind: AluKind::Ashr,
                                dst: rd,
                                lhs: ARM64_TMP_REG,
                                rhs: Src::Imm(asr_amt),
                                w64: sf,
                                set_flags: false,
                            }),
                        ));
                    }
                    continue;
                }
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
        // TBZ / TBNZ imm14 (test single bit b5:b40 and branch)
        if (insn & 0x7e00_0000) == 0x3600_0000 {
            let non_zero = (insn & 0x0100_0000) != 0;
            let b5 = (insn >> 31) & 1;
            let b40 = (insn >> 19) & 0x1f;
            let bit = (b5 << 5) | b40;
            let imm14 = (((insn >> 5) & 0x3fff) as i32) << 18 >> 18;
            let tgt_off = off as i64 + i64::from(imm14) * 4;
            items.push((
                off,
                RawItem::Op(MicroOp::Alu {
                    kind: AluKind::And,
                    dst: ARM64_TMP_REG,
                    lhs: rd,
                    rhs: Src::Imm(1u64 << bit),
                    w64: true,
                    set_flags: false,
                }),
            ));
            items.push((
                off,
                RawItem::Cbz {
                    reg: ARM64_TMP_REG,
                    tgt: tgt_off,
                    non_zero,
                    w64: true,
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
    let mut ops = Vec::with_capacity(items.len());
    let mut offsets = Vec::with_capacity(items.len());
    for (off, item) in items {
        let op = match item {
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
        };
        ops.push(op);
        offsets.push(off);
    }
    (ops, offsets)
}

/// RISC-V 64 (`RV64IMAC`, including 16-bit compressed `RVC`) instruction decoder for CellOS.
fn decode_riscv64_ops(code: &[u8], fn_addr: u64) -> (Vec<MicroOp>, Vec<usize>) {
    if code.len() < 2 {
        return (vec![MicroOp::Unsupported(0)], vec![0]);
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
                    // C.UNIMP (`0x0000`) or C.ADDI4SPN rd', x2, nzuimm
                    if hw == 0 {
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Trap {
                                offset: start,
                                kind: "c.unimp",
                            }),
                        ));
                    } else {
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
                    if bit12 == 1 && rd_full == 0 && rs2_full == 0 {
                        // C.EBREAK (`0x9002`)
                        items.push((
                            start,
                            RawItem::Op(MicroOp::Trap {
                                offset: start,
                                kind: "c.ebreak",
                            }),
                        ));
                    } else if bit12 == 0 && rs2_full == 0 && rd_full == 1 {
                        // C.RET (`c.jr ra`, 0x8082)
                        items.push((start, RawItem::Op(MicroOp::Ret)));
                    } else if bit12 == 0 && rs2_full == 0 && rd_full != 0 {
                        // C.JR rs1 (indirect register jump)
                        items.push((start, RawItem::Op(MicroOp::JmpReg(rd_full))));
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
                // JALR: `ret` is `jalr x0, x1, 0`; `jr rs1` is `jalr x0, rs1, 0`
                let imm = i64::from((insn as i32) >> 20);
                if rd == 0 && rs1 == 1 && imm == 0 {
                    items.push((start, RawItem::Op(MicroOp::Ret)));
                } else if rd == 0 && rs1 != 0 && imm == 0 {
                    items.push((start, RawItem::Op(MicroOp::JmpReg(rs1))));
                } else {
                    items.push((start, RawItem::Op(MicroOp::Unsupported(start))));
                    break;
                }
            }
            0x73 => {
                // SYSTEM: EBREAK (`0x0010_0073`) / UNIMP (`0xc000_1073`)
                if insn == 0x0010_0073 {
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Trap {
                            offset: start,
                            kind: "ebreak",
                        }),
                    ));
                } else if insn == 0xc000_1073 {
                    items.push((
                        start,
                        RawItem::Op(MicroOp::Trap {
                            offset: start,
                            kind: "unimp",
                        }),
                    ));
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
                    match funct3 {
                        1 => items.push((
                            start,
                            RawItem::Op(MicroOp::MulHiReg {
                                dst: rd,
                                lhs: rs1,
                                rhs: rs2,
                                signed: true,
                                lhs_signed_rhs_unsigned: false,
                            }),
                        )),
                        2 => items.push((
                            start,
                            RawItem::Op(MicroOp::MulHiReg {
                                dst: rd,
                                lhs: rs1,
                                rhs: rs2,
                                signed: true,
                                lhs_signed_rhs_unsigned: true,
                            }),
                        )),
                        3 => items.push((
                            start,
                            RawItem::Op(MicroOp::MulHiReg {
                                dst: rd,
                                lhs: rs1,
                                rhs: rs2,
                                signed: false,
                                lhs_signed_rhs_unsigned: false,
                            }),
                        )),
                        _ => {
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
                        }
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
    let mut ops = Vec::with_capacity(items.len());
    let mut offsets = Vec::with_capacity(items.len());
    for (off, item) in items {
        let op = match item {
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
        };
        ops.push(op);
        offsets.push(off);
    }
    (ops, offsets)
}

pub(super) fn decode_arch_ops_with_offsets(
    arch: BinaryArch,
    code: &[u8],
    fn_addr: u64,
) -> Result<(Vec<MicroOp>, Vec<usize>), String> {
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

pub(super) fn decode_arch_ops(
    arch: BinaryArch,
    code: &[u8],
    fn_addr: u64,
) -> Result<Vec<MicroOp>, String> {
    decode_arch_ops_with_offsets(arch, code, fn_addr).map(|(ops, _)| ops)
}

pub(super) fn arg_regs_for_abi(abi: CallingAbi) -> &'static [u8] {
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

pub(super) fn ret_reg_for_abi(abi: CallingAbi) -> u8 {
    match abi {
        CallingAbi::SysVAmd64 | CallingAbi::Win64 => 0, // rax
        CallingAbi::Aapcs64 => 0,                       // x0
        CallingAbi::Riscv64Lp64 => 10,                  // a0
        _ => 0,
    }
}

pub(super) fn secondary_ret_reg_for_abi(abi: CallingAbi) -> u8 {
    match abi {
        CallingAbi::SysVAmd64 | CallingAbi::Win64 => 2, // rdx
        CallingAbi::Aapcs64 => 1,                       // x1
        CallingAbi::Riscv64Lp64 => 11,                  // a1
        _ => 2,
    }
}

pub(super) fn sp_reg_for_abi(abi: CallingAbi) -> u8 {
    match abi {
        CallingAbi::SysVAmd64 | CallingAbi::Win64 => 4, // rsp
        CallingAbi::Aapcs64 => ARM64_SP_REG,            // sp (32)
        CallingAbi::Riscv64Lp64 => 2,                   // x2 (sp)
        _ => 4,
    }
}

pub(super) fn callee_saved_regs_for_abi(abi: CallingAbi) -> &'static [u8] {
    match abi {
        CallingAbi::SysVAmd64 => &[3, 4, 5, 12, 13, 14, 15],
        CallingAbi::Win64 => &[3, 4, 5, 6, 7, 12, 13, 14, 15],
        CallingAbi::Aapcs64 => &[19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, ARM64_SP_REG],
        CallingAbi::Riscv64Lp64 => &[2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
        _ => &[],
    }
}

pub(super) fn num_regs_for_abi(abi: CallingAbi) -> usize {
    match abi {
        CallingAbi::SysVAmd64 | CallingAbi::Win64 => 18, // 0..15 + X86_TMP_REG(16) + X86_RIP_REG(17)
        CallingAbi::Aapcs64 => 34, // x0..x30 + xzr(31) + sp(32) + ARM64_TMP_REG(33)
        CallingAbi::Riscv64Lp64 => 32, // x0..x31
        _ => 18,
    }
}

pub(super) fn is_zero_reg(abi: CallingAbi, r: u8) -> bool {
    (abi == CallingAbi::Aapcs64 && r == 31) || (abi == CallingAbi::Riscv64Lp64 && r == 0)
}
