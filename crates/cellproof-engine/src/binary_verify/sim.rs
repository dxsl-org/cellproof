// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Concrete Pure-Rust ISA bitvector simulator & Z3 model parser.

use super::sym_dag::FlagOp;
use super::*;

// ---------------------------------------------------------------------------
// Section 6: Concrete Pure-Rust ISA BitVector Simulator (Final Fallback)
// ---------------------------------------------------------------------------

pub(super) fn eval_alu_concrete(kind: AluKind, lhs: u64, rhs: u64, w64: bool) -> u64 {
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

pub(super) fn eval_cond_concrete(cond: Cond, lhs: u64, rhs: u64, w64: bool, op: FlagOp) -> bool {
    let (l, r) = if w64 {
        (lhs, rhs)
    } else {
        (lhs & 0xffff_ffff, rhs & 0xffff_ffff)
    };
    match op {
        FlagOp::Logic => {
            let m = l & r;
            match cond {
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
            }
        }
        FlagOp::AddX86 | FlagOp::AddArm64 => {
            let sum = if w64 {
                l.wrapping_add(r)
            } else {
                l.wrapping_add(r) & 0xffff_ffff
            };
            let zf = sum == 0;
            let carry = sum < l;
            let (sf, a_neg, b_neg) = if w64 {
                ((sum as i64) < 0, (l as i64) < 0, (r as i64) < 0)
            } else {
                (
                    (sum as u32 as i32) < 0,
                    (l as u32 as i32) < 0,
                    (r as u32 as i32) < 0,
                )
            };
            let vf = (a_neg == b_neg) && (sf != a_neg);
            let arm_c = op == FlagOp::AddArm64;
            match cond {
                Cond::Eq => zf,
                Cond::Ne => !zf,
                Cond::Ult => {
                    if arm_c {
                        !carry
                    } else {
                        carry
                    }
                }
                Cond::Uge => {
                    if arm_c {
                        carry
                    } else {
                        !carry
                    }
                }
                Cond::Ule => {
                    if arm_c {
                        !carry || zf
                    } else {
                        carry || zf
                    }
                }
                Cond::Ugt => {
                    if arm_c {
                        carry && !zf
                    } else {
                        !carry && !zf
                    }
                }
                Cond::Slt => sf != vf,
                Cond::Sge => sf == vf,
                Cond::Sle => zf || (sf != vf),
                Cond::Sgt => !zf && (sf == vf),
            }
        }
        FlagOp::Sub => match cond {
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
        },
    }
}

pub(super) fn simulate_micro_ops(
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
        callee_summaries: BTreeMap::new(),
        addr_to_sym_name: BTreeMap::new(),
        modular_calls: Vec::new(),
        call_counter: 0,
        active_addrs: Vec::new(),
        trap_sites: Vec::new(),
        abi_ud2_sites: Vec::new(),
        rust_mangled_ud2_is_abi_assume: false,
        refuse_unanchored_arg_ptr: false,
        max_loop_unroll: MAX_LOOP_UNROLL,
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

    let (mut fl_l, mut fl_r, mut fl_w64, mut fl_op) = (0u64, 0u64, true, FlagOp::Sub);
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
            MicroOp::MovLow8 { dst, src } => {
                let v = match *src {
                    Src::Reg(r) => read(regs, r),
                    Src::Imm(imm) => imm,
                };
                let prev = read(regs, *dst);
                write(regs, *dst, (prev & !0xff) | (v & 0xff), true);
                pc += 1;
            }
            MicroOp::MovLow16 { dst, src } => {
                let v = match *src {
                    Src::Reg(r) => read(regs, r),
                    Src::Imm(imm) => imm,
                };
                let prev = read(regs, *dst);
                write(regs, *dst, (prev & !0xffff) | (v & 0xffff), true);
                pc += 1;
            }
            MicroOp::Bswap { dst, w64 } => {
                let v = read(regs, *dst);
                let out = if *w64 {
                    v.swap_bytes()
                } else {
                    u64::from((v as u32).swap_bytes())
                };
                write(regs, *dst, out, *w64);
                pc += 1;
            }
            MicroOp::MulHiReg {
                dst,
                lhs,
                rhs,
                signed,
                lhs_signed_rhs_unsigned,
            } => {
                let l = read(regs, *lhs);
                let r = read(regs, *rhs);
                let hi = if *lhs_signed_rhs_unsigned {
                    ((i128::from(l as i64).wrapping_mul(i128::from(r))) >> 64) as u64
                } else if *signed {
                    ((i128::from(l as i64).wrapping_mul(i128::from(r as i64))) >> 64) as u64
                } else {
                    ((u128::from(l).wrapping_mul(u128::from(r))) >> 64) as u64
                };
                write(regs, *dst, hi, true);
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
                    match kind {
                        AluKind::Sub => {
                            fl_l = l;
                            fl_r = r;
                            fl_op = FlagOp::Sub;
                        }
                        AluKind::Add => {
                            fl_l = l;
                            fl_r = r;
                            fl_op = if matches!(abi, CallingAbi::Aapcs64) {
                                FlagOp::AddArm64
                            } else {
                                FlagOp::AddX86
                            };
                        }
                        AluKind::And | AluKind::Or | AluKind::Xor => {
                            fl_l = res;
                            fl_r = res;
                            fl_op = FlagOp::Logic;
                        }
                        _ => {
                            fl_l = res;
                            fl_r = 0;
                            fl_op = FlagOp::Sub;
                        }
                    }
                    fl_w64 = *w64;
                }
                write(regs, *dst, res, *w64);
                pc += 1;
            }
            MicroOp::MulWide { src, signed, w64 } => {
                let l = read(regs, 0);
                let r = read(regs, *src);
                let (lo, hi) = if *w64 {
                    if *signed {
                        let p = i128::from(l as i64).wrapping_mul(i128::from(r as i64));
                        (p as u64, (p >> 64) as u64)
                    } else {
                        let p = u128::from(l).wrapping_mul(u128::from(r));
                        (p as u64, (p >> 64) as u64)
                    }
                } else if *signed {
                    let p = i64::from(l as u32 as i32).wrapping_mul(i64::from(r as u32 as i32));
                    (u64::from(p as u32), u64::from((p >> 32) as u32))
                } else {
                    let p = u64::from(l as u32).wrapping_mul(u64::from(r as u32));
                    (u64::from(p as u32), u64::from((p >> 32) as u32))
                };
                write(regs, 0, lo, *w64);
                write(regs, 2, hi, *w64);
                pc += 1;
            }
            MicroOp::DivMod { src, signed, w64 } => {
                let l = read(regs, 0);
                let hi_div = read(regs, 2);
                let r = read(regs, *src);
                let r_eff = if *w64 { r } else { r & 0xffff_ffff };
                if r_eff == 0 {
                    return Err(String::from("division by zero trap (#DE)"));
                }
                if *signed {
                    let exp_hi =
                        eval_alu_concrete(AluKind::Ashr, l, if *w64 { 63 } else { 31 }, *w64);
                    let hi_eff = if *w64 { hi_div } else { hi_div & 0xffff_ffff };
                    if hi_eff != exp_hi {
                        return Err(String::from("128-bit signed division trap (#DE)"));
                    }
                    if (*w64 && (l as i64) == i64::MIN && (r as i64) == -1)
                        || (!*w64 && (l as u32 as i32) == i32::MIN && (r as u32 as i32) == -1)
                    {
                        return Err(String::from("signed MIN / -1 division trap (#DE)"));
                    }
                } else {
                    let hi_eff = if *w64 { hi_div } else { hi_div & 0xffff_ffff };
                    if hi_eff != 0 {
                        return Err(String::from("128-bit unsigned division trap (#DE)"));
                    }
                }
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
                fl_op = FlagOp::Sub;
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
                fl_op = FlagOp::Sub;
                pc += 1;
            }
            MicroOp::Test { lhs, rhs, w64 } => {
                fl_l = read(regs, *lhs);
                fl_r = match *rhs {
                    Src::Reg(rr) => read(regs, rr),
                    Src::Imm(imm) => imm,
                };
                fl_w64 = *w64;
                fl_op = FlagOp::Logic;
                pc += 1;
            }
            MicroOp::Cmov {
                cond,
                dst,
                src,
                w64,
            } => {
                let v = if eval_cond_concrete(*cond, fl_l, fl_r, fl_w64, fl_op) {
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
                let v = if eval_cond_concrete(*cond, fl_l, fl_r, fl_w64, fl_op) {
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
                let bit = u64::from(eval_cond_concrete(*cond, fl_l, fl_r, fl_w64, fl_op));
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
                let bit = u64::from(eval_cond_concrete(*cond, l, r, true, FlagOp::Sub));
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
                if eval_cond_concrete(*cond, fl_l, fl_r, fl_w64, fl_op) {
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
                let (callee_ops, _) = env.resolve_callee(*target_addr)?;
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
                let (callee_ops, _) = env.resolve_callee(*target_addr)?;
                return sim_exec_inner(&callee_ops, env, abi, regs, mem, call_depth + 1);
            }
            MicroOp::CallIndirectGot(got_addr) => {
                let Some(bin) = env.binary_bytes else {
                    return Err(format!(
                        "cannot resolve indirect GOT call {got_addr:#x}: binary image unavailable"
                    ));
                };
                match cellproof_core::binary::resolve_binary_got_target(
                    bin,
                    *got_addr,
                    Some(env.arch),
                ) {
                    Some(cellproof_core::binary::ResolvedIndirectTarget::InternalAddr {
                        addr,
                        name,
                    }) => {
                        if let Some(ref nm) = name {
                            if let Some(cls) =
                                cellproof_core::binary::classify_panic_or_trap_symbol(nm)
                            {
                                return Err(format!("trap call [{cls}] to {nm}"));
                            }
                        }
                        if call_depth >= MAX_CALL_DEPTH {
                            return Err(format!("call depth > {MAX_CALL_DEPTH} at {addr:#x}"));
                        }
                        let (callee_ops, _) = env.resolve_callee(addr)?;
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
                    Some(cellproof_core::binary::ResolvedIndirectTarget::ExternalSymbol {
                        name,
                    }) => {
                        return Err(format!("external GOT call to {name}"));
                    }
                    None => {
                        return Err(format!("unresolved GOT call at {got_addr:#x}"));
                    }
                }
            }
            MicroOp::TailCallIndirectGot(got_addr) => {
                let Some(bin) = env.binary_bytes else {
                    return Err(format!(
                        "cannot resolve indirect GOT tail-call {got_addr:#x}: binary image unavailable"
                    ));
                };
                match cellproof_core::binary::resolve_binary_got_target(
                    bin,
                    *got_addr,
                    Some(env.arch),
                ) {
                    Some(cellproof_core::binary::ResolvedIndirectTarget::InternalAddr {
                        addr,
                        name,
                    }) => {
                        if let Some(ref nm) = name {
                            if let Some(cls) =
                                cellproof_core::binary::classify_panic_or_trap_symbol(nm)
                            {
                                return Err(format!("trap tail-call [{cls}] to {nm}"));
                            }
                        }
                        if call_depth >= MAX_CALL_DEPTH {
                            return Err(format!("call depth > {MAX_CALL_DEPTH} at {addr:#x}"));
                        }
                        let (callee_ops, _) = env.resolve_callee(addr)?;
                        return sim_exec_inner(&callee_ops, env, abi, regs, mem, call_depth + 1);
                    }
                    Some(cellproof_core::binary::ResolvedIndirectTarget::ExternalSymbol {
                        name,
                    }) => {
                        return Err(format!("external GOT tail-call to {name}"));
                    }
                    None => {
                        return Err(format!("unresolved GOT tail-call at {got_addr:#x}"));
                    }
                }
            }
            MicroOp::JmpReg(r) => {
                return Err(format!(
                    "indirect register jump via reg {r} unsupported in concrete simulator"
                ));
            }
            MicroOp::Trap { offset, kind } => {
                return Err(format!("hardware trap '{kind}' at byte offset {offset}"));
            }
        }
    }
    Ok(())
}

pub(super) fn parse_z3_bv_model(output: &str, params: &[String]) -> BTreeMap<String, String> {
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
