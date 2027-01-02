// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Hash-consed `SymDag`, `SymMemory` (`QF_ABV`), and bounded loop/call symbolic executor for B2.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use cellproof_core::binary::{
    classify_panic_or_trap_symbol, extract_binary_function_by_addr_for_arch,
    resolve_binary_got_target, BinaryArch, CallingAbi, ResolvedIndirectTarget,
};
use cellproof_core::vacuity_ast::ContractSpec;

use crate::adapters::CalleeContractSummary;

use super::decoders::decode_arch_ops_with_offsets;
use super::sim::{eval_alu_concrete, eval_cond_concrete};
use super::{
    arg_regs_for_abi, callee_saved_regs_for_abi, is_zero_reg, sp_reg_for_abi, AluKind, Cond,
    MicroOp, Src, MAX_CALL_DEPTH, MAX_SYM_STEPS, RET_ADDR_SENTINEL, STACK_BASE,
};

// ---------------------------------------------------------------------------
// Section 4: Hash-Consed SymDag + SymMemory (QF_ABV) + Bounded Loop & Call Executor
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct SymBv(pub(super) u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct SymBool(pub(super) u32);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum BvNode {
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
    MulHi {
        lhs: SymBv,
        rhs: SymBv,
        signed: bool,
        w64: bool,
    },
    MulHiSu {
        lhs: SymBv,
        rhs: SymBv,
    },
    Ite {
        cond: SymBool,
        t: SymBv,
        f: SymBv,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum BoolNode {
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

pub(super) struct SymDag {
    pub(super) bvs: Vec<BvNode>,
    pub(super) bv_cache: HashMap<BvNode, SymBv>,
    pub(super) bools: Vec<BoolNode>,
    pub(super) bool_cache: HashMap<BoolNode, SymBool>,
    pub(super) zero: SymBv,
    pub(super) one: SymBv,
    pub(super) b_true: SymBool,
    pub(super) b_false: SymBool,
}

impl SymDag {
    pub(super) fn new() -> Self {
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

    pub(super) fn intern_bv(&mut self, node: BvNode) -> SymBv {
        if let Some(&id) = self.bv_cache.get(&node) {
            return id;
        }
        let id = SymBv(self.bvs.len() as u32);
        self.bvs.push(node.clone());
        self.bv_cache.insert(node, id);
        id
    }

    pub(super) fn intern_bool(&mut self, node: BoolNode) -> SymBool {
        if let Some(&id) = self.bool_cache.get(&node) {
            return id;
        }
        let id = SymBool(self.bools.len() as u32);
        self.bools.push(node.clone());
        self.bool_cache.insert(node, id);
        id
    }

    #[inline]
    pub(super) fn const_u64(&self, id: SymBv) -> Option<u64> {
        match self.bvs[id.0 as usize] {
            BvNode::Const(v) => Some(v),
            _ => None,
        }
    }

    #[inline]
    pub(super) fn const_bool(&self, id: SymBool) -> Option<bool> {
        match self.bools[id.0 as usize] {
            BoolNode::Const(b) => Some(b),
            _ => None,
        }
    }

    pub(super) fn bv_const(&mut self, v: u64) -> SymBv {
        self.intern_bv(BvNode::Const(v))
    }

    pub(super) fn bv_var(&mut self, name: &str) -> SymBv {
        self.intern_bv(BvNode::Var(String::from(name)))
    }

    pub(super) fn bool_const(&mut self, b: bool) -> SymBool {
        self.intern_bool(BoolNode::Const(b))
    }

    pub(super) fn bool_not(&mut self, b: SymBool) -> SymBool {
        if let Some(c) = self.const_bool(b) {
            return self.bool_const(!c);
        }
        if let BoolNode::Not(inner) = self.bools[b.0 as usize] {
            return inner;
        }
        self.intern_bool(BoolNode::Not(b))
    }

    pub(super) fn bool_and(&mut self, a: SymBool, b: SymBool) -> SymBool {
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

    pub(super) fn bool_or(&mut self, a: SymBool, b: SymBool) -> SymBool {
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

    pub(super) fn bv_not(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const(!v);
        }
        self.intern_bv(BvNode::Not(a))
    }

    pub(super) fn bv_neg(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const(v.wrapping_neg());
        }
        self.intern_bv(BvNode::Neg(a))
    }

    pub(super) fn bv_sext8(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const((v as u8 as i8 as i64) as u64);
        }
        self.intern_bv(BvNode::Sext8(a))
    }

    pub(super) fn bv_sext16(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const((v as u16 as i16 as i64) as u64);
        }
        self.intern_bv(BvNode::Sext16(a))
    }

    pub(super) fn bv_sext32(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const((v as u32 as i32 as i64) as u64);
        }
        if let Some(folded) = self.try_sext32_ite(a, 0) {
            return folded;
        }
        self.intern_bv(BvNode::Sext32(a))
    }

    fn try_sext32_ite(&mut self, id: SymBv, depth: usize) -> Option<SymBv> {
        if depth > 48 {
            return None;
        }
        match self.bvs[id.0 as usize] {
            BvNode::Const(v) => Some(self.bv_const((v as u32 as i32 as i64) as u64)),
            BvNode::Ite { cond, t, f } => {
                let nt = self.try_sext32_ite(t, depth + 1)?;
                let nf = self.try_sext32_ite(f, depth + 1)?;
                Some(self.bv_ite(cond, nt, nf))
            }
            _ => None,
        }
    }

    fn try_add_const_ite(&mut self, id: SymBv, c: u64, sub_c: bool, depth: usize) -> Option<SymBv> {
        if depth > 48 {
            return None;
        }
        match self.bvs[id.0 as usize] {
            BvNode::Const(v) => {
                let res = if sub_c {
                    v.wrapping_sub(c)
                } else {
                    v.wrapping_add(c)
                };
                Some(self.bv_const(res))
            }
            BvNode::Ite { cond, t, f } => {
                let nt = self.try_add_const_ite(t, c, sub_c, depth + 1)?;
                let nf = self.try_add_const_ite(f, c, sub_c, depth + 1)?;
                Some(self.bv_ite(cond, nt, nf))
            }
            _ => None,
        }
    }

    pub(super) fn bv_bswap(&mut self, a: SymBv, w64: bool) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            let out = if w64 {
                v.swap_bytes()
            } else {
                u64::from((v as u32).swap_bytes())
            };
            return self.bv_const(out);
        }
        let nbytes = if w64 { 8usize } else { 4usize };
        let mask_ff = self.bv_const(0xff);
        let mut acc = self.zero;
        for k in 0..nbytes {
            let src_sh = (k * 8) as u64;
            let dst_sh = ((nbytes - 1 - k) * 8) as u64;
            let shifted = if src_sh == 0 {
                a
            } else {
                let sh = self.bv_const(src_sh);
                self.bv_bin(AluKind::Lshr, a, sh, true)
            };
            let byte = self.bv_bin(AluKind::And, shifted, mask_ff, true);
            let placed = if dst_sh == 0 {
                byte
            } else {
                let sh = self.bv_const(dst_sh);
                self.bv_bin(AluKind::Shl, byte, sh, true)
            };
            acc = if k == 0 {
                placed
            } else {
                self.bv_bin(AluKind::Or, acc, placed, true)
            };
        }
        if w64 {
            acc
        } else {
            self.bv_mask32(acc)
        }
    }

    pub(super) fn bv_mul_hi_su(&mut self, lhs: SymBv, rhs: SymBv) -> SymBv {
        if let (Some(l), Some(r)) = (self.const_u64(lhs), self.const_u64(rhs)) {
            let hi = ((i128::from(l as i64).wrapping_mul(i128::from(r))) >> 64) as u64;
            return self.bv_const(hi);
        }
        self.intern_bv(BvNode::MulHiSu { lhs, rhs })
    }

    pub(super) fn bv_mask32(&mut self, a: SymBv) -> SymBv {
        let mask = self.bv_const(0xffff_ffff);
        self.bv_bin(AluKind::And, a, mask, true)
    }

    pub(super) fn bv_bin(&mut self, kind: AluKind, lhs: SymBv, rhs: SymBv, w64: bool) -> SymBv {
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
                if let Some(c) = self.const_u64(lhs) {
                    if let Some(folded) = self.try_add_const_ite(rhs, c, false, 0) {
                        return folded;
                    }
                }
                if let Some(c) = self.const_u64(rhs) {
                    if let Some(folded) = self.try_add_const_ite(lhs, c, false, 0) {
                        return folded;
                    }
                }
            }
            AluKind::Sub if w64 => {
                if self.const_u64(rhs) == Some(0) {
                    return lhs;
                }
                if lhs == rhs {
                    return self.zero;
                }
                if let Some(c) = self.const_u64(rhs) {
                    if let Some(folded) = self.try_add_const_ite(lhs, c, true, 0) {
                        return folded;
                    }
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

    pub(super) fn bv_mul_hi(&mut self, lhs: SymBv, rhs: SymBv, signed: bool, w64: bool) -> SymBv {
        if let (Some(l), Some(r)) = (self.const_u64(lhs), self.const_u64(rhs)) {
            let hi = if w64 {
                if signed {
                    ((i128::from(l as i64).wrapping_mul(i128::from(r as i64))) >> 64) as u64
                } else {
                    ((u128::from(l).wrapping_mul(u128::from(r))) >> 64) as u64
                }
            } else if signed {
                (((i64::from(l as u32 as i32).wrapping_mul(i64::from(r as u32 as i32))) >> 32)
                    as u32) as u64
            } else {
                (((u64::from(l as u32).wrapping_mul(u64::from(r as u32))) >> 32) as u32) as u64
            };
            return self.bv_const(hi);
        }
        self.intern_bv(BvNode::MulHi {
            lhs,
            rhs,
            signed,
            w64,
        })
    }

    pub(super) fn bv_ite(&mut self, cond: SymBool, t: SymBv, f: SymBv) -> SymBv {
        if cond == self.b_true || t == f {
            return t;
        }
        if cond == self.b_false {
            return f;
        }
        self.intern_bv(BvNode::Ite { cond, t, f })
    }

    pub(super) fn cmp(&mut self, cond: Cond, lhs: SymBv, rhs: SymBv, w64: bool) -> SymBool {
        if let (Some(l), Some(r)) = (self.const_u64(lhs), self.const_u64(rhs)) {
            return self.bool_const(eval_cond_concrete(cond, l, r, w64, FlagOp::Sub));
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

    pub(super) fn test(&mut self, cond: Cond, lhs: SymBv, rhs: SymBv, w64: bool) -> SymBool {
        if let (Some(l), Some(r)) = (self.const_u64(lhs), self.const_u64(rhs)) {
            return self.bool_const(eval_cond_concrete(cond, l, r, w64, FlagOp::Logic));
        }
        self.intern_bool(BoolNode::Test {
            cond,
            lhs,
            rhs,
            w64,
        })
    }

    pub(super) fn bool_xor(&mut self, a: SymBool, b: SymBool) -> SymBool {
        let nb = self.bool_not(b);
        let na = self.bool_not(a);
        let p = self.bool_and(a, nb);
        let q = self.bool_and(na, b);
        self.bool_or(p, q)
    }

    pub(super) fn bool_iff(&mut self, a: SymBool, b: SymBool) -> SymBool {
        let x = self.bool_xor(a, b);
        self.bool_not(x)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum FlagOp {
    Sub,
    AddX86,
    AddArm64,
    Logic,
}

#[derive(Clone)]
pub(super) struct SymFlags {
    pub(super) lhs: SymBv,
    pub(super) rhs: SymBv,
    pub(super) w64: bool,
    pub(super) op: FlagOp,
}

/// Byte-addressed symbolic memory supporting concrete-address fast paths (`BTreeMap<u64, SymBv>`),
/// immutable `.rodata` / `.rdata` / `__const` section backing (with write-protection traps),
/// valid readable/writable bounds enforcement (`mem_fault`), and exact `QF_ABV` McCarthy
/// store-load forwarding (`ite(addr == store_addr, val, prev)`) for symbolic indices.
#[derive(Clone)]
pub(super) struct SymMemory {
    pub(super) concrete: BTreeMap<u64, SymBv>,
    pub(super) sym_stores: Vec<(SymBv, SymBv)>,
    pub(super) ro_sections: Arc<Vec<(u64, Vec<u8>)>>,
    pub(super) writable_ranges: Arc<Vec<(u64, u64)>>,
    pub(super) readable_ranges: Arc<Vec<(u64, u64)>>,
    pub(super) rodata_fault: SymBool,
}

impl SymMemory {
    pub(super) fn with_ro_sections(
        dag: &SymDag,
        ro_sections: Arc<Vec<(u64, Vec<u8>)>>,
        writable_ranges: Arc<Vec<(u64, u64)>>,
        readable_ranges: Arc<Vec<(u64, u64)>>,
    ) -> Self {
        Self {
            concrete: BTreeMap::new(),
            sym_stores: Vec::new(),
            ro_sections,
            writable_ranges,
            readable_ranges,
            rodata_fault: dag.b_false,
        }
    }

    pub(super) fn ro_lookup_concrete(&self, addr: u64) -> Option<u8> {
        for (vaddr, bytes) in self.ro_sections.iter() {
            if addr >= *vaddr {
                let delta = addr - *vaddr;
                if (delta as usize) < bytes.len() {
                    return Some(bytes[delta as usize]);
                }
            }
        }
        None
    }

    fn in_any_range(dag: &mut SymDag, addr: SymBv, ranges: &[(u64, u64)]) -> SymBool {
        if ranges.is_empty() {
            return dag.b_true;
        }
        if let Some(ca) = dag.const_u64(addr) {
            let ok = ranges.iter().any(|&(lo, hi)| ca >= lo && ca < hi);
            return dag.bool_const(ok);
        }
        let mut any = dag.b_false;
        for &(lo, hi) in ranges {
            let lo_bv = dag.bv_const(lo);
            let hi_bv = dag.bv_const(hi);
            let ge = dag.cmp(Cond::Uge, addr, lo_bv, true);
            let lt = dag.cmp(Cond::Ult, addr, hi_bv, true);
            let inside = dag.bool_and(ge, lt);
            any = dag.bool_or(any, inside);
        }
        any
    }

    pub(super) fn check_write_bounds(
        &mut self,
        dag: &mut SymDag,
        base_addr: SymBv,
        size: u8,
        path_cond: SymBool,
    ) -> SymBool {
        let mut any_trap = dag.b_false;
        for k in 0..u64::from(size) {
            let byte_addr = if k == 0 {
                base_addr
            } else {
                let off = dag.bv_const(k);
                dag.bv_bin(AluKind::Add, base_addr, off, true)
            };
            let ok = Self::in_any_range(dag, byte_addr, &self.writable_ranges);
            let bad = dag.bool_not(ok);
            let trap = dag.bool_and(path_cond, bad);
            any_trap = dag.bool_or(any_trap, trap);
            self.rodata_fault = dag.bool_or(self.rodata_fault, trap);
        }
        any_trap
    }

    pub(super) fn check_read_bounds(
        &mut self,
        dag: &mut SymDag,
        base_addr: SymBv,
        size: u8,
        path_cond: SymBool,
    ) -> SymBool {
        let mut any_trap = dag.b_false;
        for k in 0..u64::from(size) {
            let byte_addr = if k == 0 {
                base_addr
            } else {
                let off = dag.bv_const(k);
                dag.bv_bin(AluKind::Add, base_addr, off, true)
            };
            if let Some(ca) = dag.const_u64(byte_addr) {
                if self.ro_lookup_concrete(ca).is_some() {
                    continue;
                }
            }
            let ok = Self::in_any_range(dag, byte_addr, &self.readable_ranges);
            let bad = dag.bool_not(ok);
            let trap = dag.bool_and(path_cond, bad);
            any_trap = dag.bool_or(any_trap, trap);
            self.rodata_fault = dag.bool_or(self.rodata_fault, trap);
        }
        any_trap
    }

    fn find_ro_anchor(&self, dag: &SymDag, addr: SymBv, depth: usize) -> Option<(usize, u64, u64)> {
        if depth > 6 {
            return None;
        }
        match dag.bvs[addr.0 as usize] {
            BvNode::Const(c) => {
                for (sec_idx, (vaddr, bytes)) in self.ro_sections.iter().enumerate() {
                    if c >= *vaddr && (c - *vaddr) < bytes.len() as u64 {
                        return Some((sec_idx, c, 1));
                    }
                }
                None
            }
            BvNode::Bin {
                kind: AluKind::Add,
                lhs,
                rhs,
                ..
            } => {
                let stride_of = |n: SymBv| -> u64 {
                    match dag.bvs[n.0 as usize] {
                        BvNode::Bin {
                            kind: AluKind::Mul,
                            lhs: ml,
                            rhs: mr,
                            ..
                        } => dag
                            .const_u64(mr)
                            .or_else(|| dag.const_u64(ml))
                            .filter(|&s| matches!(s, 2 | 4 | 8))
                            .unwrap_or(1),
                        BvNode::Bin {
                            kind: AluKind::Shl,
                            rhs: sr,
                            ..
                        } => match dag.const_u64(sr) {
                            Some(1) => 2,
                            Some(2) => 4,
                            Some(3) => 8,
                            _ => 1,
                        },
                        _ => 1,
                    }
                };
                if let Some((si, base, _)) = self.find_ro_anchor(dag, lhs, depth + 1) {
                    return Some((si, base, stride_of(rhs)));
                }
                if let Some((si, base, _)) = self.find_ro_anchor(dag, rhs, depth + 1) {
                    return Some((si, base, stride_of(lhs)));
                }
                None
            }
            _ => None,
        }
    }

    pub(super) fn store_byte(&mut self, dag: &mut SymDag, addr: SymBv, byte_val: SymBv) {
        let mask_ff = dag.bv_const(0xff);
        let b = dag.bv_bin(AluKind::And, byte_val, mask_ff, true);
        if let Some(ca) = dag.const_u64(addr) {
            if self.ro_lookup_concrete(ca).is_some() {
                self.rodata_fault = dag.b_true;
                return;
            }
            self.concrete.insert(ca, b);
            if !self.sym_stores.is_empty() {
                self.sym_stores.push((addr, b));
            }
        } else {
            self.sym_stores.push((addr, b));
        }
    }

    pub(super) fn load_byte(&self, dag: &mut SymDag, addr: SymBv) -> SymBv {
        if let Some(ca) = dag.const_u64(addr) {
            let mut acc = if let Some(&v) = self.concrete.get(&ca) {
                v
            } else if let Some(ro_b) = self.ro_lookup_concrete(ca) {
                dag.bv_const(u64::from(ro_b))
            } else {
                dag.zero
            };
            for &(sa, sv) in &self.sym_stores {
                let eq = dag.cmp(Cond::Eq, sa, addr, true);
                acc = dag.bv_ite(eq, sv, acc);
            }
            return acc;
        }
        // Symbolic address: McCarthy select over either a local `.rodata` window anchored at
        // `Const(base) + idx` (works on multi-MB binaries!) or bounded total `.rodata` (<= 512 B).
        let mut acc = dag.zero;
        if let Some((sec_idx, anchor, _)) = self.find_ro_anchor(dag, addr, 0) {
            let (vaddr, bytes) = &self.ro_sections[sec_idx];
            let sec_end = vaddr.wrapping_add(bytes.len() as u64);
            let win_lo = anchor.saturating_sub(16).max(*vaddr);
            let win_hi = anchor.saturating_add(256).min(sec_end);
            let start_off = (win_lo - *vaddr) as usize;
            let end_off = (win_hi - *vaddr) as usize;
            for (rel, &byte) in bytes[start_off..end_off].iter().enumerate() {
                if byte == 0 {
                    continue;
                }
                let ca_bv = dag.bv_const(win_lo.wrapping_add(rel as u64));
                let cv = dag.bv_const(u64::from(byte));
                let eq = dag.cmp(Cond::Eq, addr, ca_bv, true);
                acc = dag.bv_ite(eq, cv, acc);
            }
        } else {
            let total_ro: usize = self.ro_sections.iter().map(|(_, b)| b.len()).sum();
            if total_ro <= 512 {
                for (vaddr, bytes) in self.ro_sections.iter() {
                    for (off, &byte) in bytes.iter().enumerate() {
                        if byte == 0 {
                            continue;
                        }
                        let ca_bv = dag.bv_const(vaddr.wrapping_add(off as u64));
                        let cv = dag.bv_const(u64::from(byte));
                        let eq = dag.cmp(Cond::Eq, addr, ca_bv, true);
                        acc = dag.bv_ite(eq, cv, acc);
                    }
                }
            }
        }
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

    pub(super) fn store(&mut self, dag: &mut SymDag, base_addr: SymBv, val: SymBv, size: u8) {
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

    pub(super) fn load(
        &self,
        dag: &mut SymDag,
        base_addr: SymBv,
        size: u8,
        signed: bool,
        w64: bool,
    ) -> SymBv {
        // Fast path for symbolic table/jump-table reads directly from immutable `.rodata`
        // (`base_addr = Const(ro_table) + idx * stride`): yields a single flat `Ite` tree of constants!
        if dag.const_u64(base_addr).is_none() && matches!(size, 1 | 2 | 4 | 8) {
            if let Some((sec_idx, anchor, stride)) = self.find_ro_anchor(dag, base_addr, 0) {
                let (vaddr, bytes) = &self.ro_sections[sec_idx];
                let step = stride.max(1) as usize;
                let sz = usize::from(size);
                let start_off = (anchor - *vaddr) as usize;
                let max_entries = 32usize;
                let mut acc = dag.zero;
                let mut entries: Vec<(u64, u64)> = Vec::new();
                for k in 0..max_entries {
                    let Some(off) = start_off.checked_add(k.saturating_mul(step)) else {
                        break;
                    };
                    let Some(end) = off.checked_add(sz) else {
                        break;
                    };
                    if end > bytes.len() {
                        break;
                    }
                    let mut raw = 0u64;
                    for b_idx in 0..sz {
                        raw |= u64::from(bytes[off + b_idx]) << (b_idx * 8);
                    }
                    if signed {
                        raw = match size {
                            1 => (raw as u8 as i8 as i64) as u64,
                            2 => (raw as u16 as i16 as i64) as u64,
                            4 => (raw as u32 as i32 as i64) as u64,
                            _ => raw,
                        };
                    }
                    if !w64 {
                        raw &= 0xffff_ffff;
                    }
                    entries.push((vaddr.wrapping_add(off as u64), raw));
                }
                for (ea, val) in entries.into_iter().rev() {
                    let ea_bv = dag.bv_const(ea);
                    let val_bv = dag.bv_const(val);
                    let eq = dag.cmp(Cond::Eq, base_addr, ea_bv, true);
                    acc = dag.bv_ite(eq, val_bv, acc);
                }
                return acc;
            }
        }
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

    pub(super) fn merge(dag: &mut SymDag, cond: SymBool, t: &Self, f: &Self) -> Self {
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
        let t_fault = dag.bool_and(cond, t.rodata_fault);
        let f_fault = dag.bool_and(not_c, f.rodata_fault);
        let rodata_fault = dag.bool_or(t_fault, f_fault);
        Self {
            concrete,
            sym_stores,
            ro_sections: Arc::clone(&t.ro_sections),
            writable_ranges: Arc::clone(&t.writable_ranges),
            readable_ranges: Arc::clone(&t.readable_ranges),
            rodata_fault,
        }
    }
}

#[derive(Clone)]
pub(super) struct SymState {
    pub(super) regs: Vec<SymBv>,
    pub(super) mem: SymMemory,
    pub(super) flags: SymFlags,
    pub(super) abi: CallingAbi,
    pub(super) backedges: BTreeMap<(usize, usize), u32>,
}

impl SymState {
    pub(super) fn read_reg(&self, dag: &SymDag, r: u8) -> SymBv {
        if is_zero_reg(self.abi, r) {
            return dag.zero;
        }
        self.regs.get(r as usize).copied().unwrap_or(dag.zero)
    }

    pub(super) fn write_reg(&mut self, dag: &mut SymDag, r: u8, val: SymBv, w64: bool) {
        if is_zero_reg(self.abi, r) {
            return;
        }
        let v = if w64 { val } else { dag.bv_mask32(val) };
        if let Some(slot) = self.regs.get_mut(r as usize) {
            *slot = v;
        }
    }

    pub(super) fn eval_cond(&self, dag: &mut SymDag, cond: Cond) -> SymBool {
        match self.flags.op {
            FlagOp::Sub => dag.cmp(cond, self.flags.lhs, self.flags.rhs, self.flags.w64),
            FlagOp::Logic => dag.test(cond, self.flags.lhs, self.flags.rhs, self.flags.w64),
            FlagOp::AddX86 | FlagOp::AddArm64 => {
                let w64 = self.flags.w64;
                let a = self.flags.lhs;
                let b = self.flags.rhs;
                let sum = dag.bv_bin(AluKind::Add, a, b, w64);
                let zf = dag.cmp(Cond::Eq, sum, dag.zero, w64);
                let carry = dag.cmp(Cond::Ult, sum, a, w64);
                let sf = dag.cmp(Cond::Slt, sum, dag.zero, w64);
                let a_neg = dag.cmp(Cond::Slt, a, dag.zero, w64);
                let b_neg = dag.cmp(Cond::Slt, b, dag.zero, w64);
                let same_sign = dag.bool_iff(a_neg, b_neg);
                let diff_res = dag.bool_xor(sf, a_neg);
                let vf = dag.bool_and(same_sign, diff_res);
                let arm_c = self.flags.op == FlagOp::AddArm64;
                match cond {
                    Cond::Eq => zf,
                    Cond::Ne => dag.bool_not(zf),
                    Cond::Ult => {
                        if arm_c {
                            dag.bool_not(carry)
                        } else {
                            carry
                        }
                    }
                    Cond::Uge => {
                        if arm_c {
                            carry
                        } else {
                            dag.bool_not(carry)
                        }
                    }
                    Cond::Ule => {
                        if arm_c {
                            let nc = dag.bool_not(carry);
                            dag.bool_or(nc, zf)
                        } else {
                            dag.bool_or(carry, zf)
                        }
                    }
                    Cond::Ugt => {
                        let nzf = dag.bool_not(zf);
                        if arm_c {
                            dag.bool_and(carry, nzf)
                        } else {
                            let nc = dag.bool_not(carry);
                            dag.bool_and(nc, nzf)
                        }
                    }
                    Cond::Slt => dag.bool_xor(sf, vf),
                    Cond::Sge => dag.bool_iff(sf, vf),
                    Cond::Sle => {
                        let lt = dag.bool_xor(sf, vf);
                        dag.bool_or(zf, lt)
                    }
                    Cond::Sgt => {
                        let nzf = dag.bool_not(zf);
                        let ge = dag.bool_iff(sf, vf);
                        dag.bool_and(nzf, ge)
                    }
                }
            }
        }
    }

    pub(super) fn compute_addr(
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

#[derive(Clone, Debug)]
pub(super) struct BinaryTrapSite {
    pub(super) cond: SymBool,
    pub(super) addr: u64,
    pub(super) bug_class: &'static str,
    pub(super) detail: String,
}

pub(super) struct FrameCtx<'a> {
    pub(super) ops: &'a [MicroOp],
    pub(super) offsets: &'a [usize],
    pub(super) fn_addr: u64,
    pub(super) off_to_pc: BTreeMap<u64, usize>,
}

impl<'a> FrameCtx<'a> {
    pub(super) fn new(ops: &'a [MicroOp], offsets: &'a [usize], fn_addr: u64) -> Self {
        let mut off_to_pc = BTreeMap::new();
        for (pc, &off) in offsets.iter().enumerate() {
            off_to_pc
                .entry(fn_addr.wrapping_add(off as u64))
                .or_insert(pc);
        }
        Self {
            ops,
            offsets,
            fn_addr,
            off_to_pc,
        }
    }

    #[inline]
    pub(super) fn insn_vaddr(&self, pc: usize) -> u64 {
        self.fn_addr
            .wrapping_add(self.offsets.get(pc).copied().unwrap_or(0) as u64)
    }
}

pub(super) struct SymExit {
    pub(super) ret_val: SymBv,
    pub(super) regs: Vec<SymBv>,
    pub(super) mem: SymMemory,
    /// Loop backedge or symbolic step-cap unwinding bound failure (NOT a confirmed bug).
    pub(super) unwind_fail: SymBool,
    /// Confirmed safety/hardware trap failure (`#DE`, panic call, `ud2`, stack/memory corruption).
    pub(super) trap_fail: SymBool,
}

impl SymExit {
    pub(super) fn total_fail(&self, dag: &mut SymDag) -> SymBool {
        let u_or_t = dag.bool_or(self.unwind_fail, self.trap_fail);
        dag.bool_or(u_or_t, self.mem.rodata_fault)
    }
}

#[derive(Clone, Debug)]
pub(super) struct ModularCallSite {
    pub(super) path_cond: SymBool,
    pub(super) args: BTreeMap<String, SymBv>,
    pub(super) ret_sym: SymBv,
    pub(super) ret_var_name: String,
    pub(super) contract: ContractSpec,
    pub(super) return_type: String,
}

pub(super) struct SymExecEnv<'a> {
    pub(super) binary_bytes: Option<&'a [u8]>,
    pub(super) arch: BinaryArch,
    pub(super) decoded_cache: BTreeMap<u64, (Vec<MicroOp>, Vec<usize>)>,
    pub(super) callee_summaries: BTreeMap<u64, CalleeContractSummary>,
    pub(super) addr_to_sym_name: BTreeMap<u64, String>,
    pub(super) modular_calls: Vec<ModularCallSite>,
    pub(super) call_counter: usize,
    pub(super) active_addrs: Vec<u64>,
    pub(super) trap_sites: Vec<BinaryTrapSite>,
    pub(super) abi_ud2_sites: Vec<BinaryTrapSite>,
    pub(super) rust_mangled_ud2_is_abi_assume: bool,
    pub(super) refuse_unanchored_arg_ptr: bool,
    pub(super) max_loop_unroll: u32,
}

impl<'a> SymExecEnv<'a> {
    pub(super) fn try_apply_modular_summary(
        &mut self,
        dag: &mut SymDag,
        st: &mut SymState,
        path_cond: SymBool,
        target_addr: u64,
        ret_reg: u8,
    ) -> Option<SymBv> {
        if self.active_addrs.contains(&target_addr) {
            return None;
        }
        let summary = self.callee_summaries.get(&target_addr)?.clone();
        let arg_regs = arg_regs_for_abi(st.abi);
        let ordered_params: Vec<String> =
            if summary.param_order.len() == summary.contract.params.len() {
                summary.param_order.clone()
            } else if summary.contract.params.len() <= 1 {
                summary.contract.params.keys().cloned().collect()
            } else {
                return None;
            };
        if ordered_params.len() > arg_regs.len()
            || !ordered_params
                .iter()
                .all(|n| summary.contract.params.contains_key(n))
        {
            return None;
        }
        let mut args = BTreeMap::new();
        for (idx, pname) in ordered_params.iter().enumerate() {
            args.insert(pname.clone(), st.read_reg(dag, arg_regs[idx]));
        }
        self.call_counter += 1;
        let id = self.call_counter;
        let ret_var_name = format!("__modret_{id}");
        let ret_sym = dag.bv_var(&ret_var_name);
        self.modular_calls.push(ModularCallSite {
            path_cond,
            args,
            ret_sym,
            ret_var_name,
            contract: summary.contract,
            return_type: summary.return_type,
        });
        let sp = sp_reg_for_abi(st.abi);
        let callee_saved = callee_saved_regs_for_abi(st.abi);
        for r in 0..st.regs.len() {
            let ru = r as u8;
            if ru != sp && ru != ret_reg && !callee_saved.contains(&ru) && !is_zero_reg(st.abi, ru)
            {
                st.regs[r] = dag.bv_var(&format!("__clobber_{id}_{r}"));
            }
        }
        st.write_reg(dag, ret_reg, ret_sym, true);
        Some(ret_sym)
    }

    pub(super) fn resolve_callee(
        &mut self,
        target_addr: u64,
    ) -> Result<(Vec<MicroOp>, Vec<usize>), String> {
        if let Some(cached) = self.decoded_cache.get(&target_addr) {
            return Ok(cached.clone());
        }
        let Some(bin) = self.binary_bytes else {
            return Err(format!(
                "cannot inline call to {target_addr:#x}: binary image unavailable"
            ));
        };
        let ext = extract_binary_function_by_addr_for_arch(bin, target_addr, Some(self.arch))
            .map_err(|e| format!("cannot inline call to {target_addr:#x}: {e}"))?;
        let decoded = decode_arch_ops_with_offsets(self.arch, ext.bytes, ext.addr)?;
        self.decoded_cache.insert(target_addr, decoded.clone());
        Ok(decoded)
    }

    fn classify_direct_call_trap(&mut self, target_addr: u64) -> Option<(&'static str, String)> {
        if let Some(sym) = self.addr_to_sym_name.get(&target_addr) {
            if let Some(cls) = classify_panic_or_trap_symbol(sym) {
                return Some((cls, sym.clone()));
            }
        }
        // Check if target is a PLT stub (`[Nop?, TailCallIndirectGot(got_addr)]`)
        if let Ok((ops, _)) = self.resolve_callee(target_addr) {
            let got_opt = ops.iter().take(2).find_map(|o| match o {
                MicroOp::TailCallIndirectGot(g) => Some(*g),
                _ => None,
            });
            if let (Some(got), Some(bin)) = (got_opt, self.binary_bytes) {
                match resolve_binary_got_target(bin, got, Some(self.arch)) {
                    Some(ResolvedIndirectTarget::ExternalSymbol { name }) => {
                        if let Some(cls) = classify_panic_or_trap_symbol(&name) {
                            return Some((cls, name));
                        }
                    }
                    Some(ResolvedIndirectTarget::InternalAddr { addr, name }) => {
                        let sym = name
                            .or_else(|| self.addr_to_sym_name.get(&addr).cloned())
                            .unwrap_or_default();
                        if let Some(cls) = classify_panic_or_trap_symbol(&sym) {
                            return Some((cls, sym));
                        }
                    }
                    None => {}
                }
            }
        }
        None
    }

    fn resolve_got_call(&self, got_addr: u64) -> Result<ResolvedIndirectTarget, String> {
        let Some(bin) = self.binary_bytes else {
            return Err(format!(
                "cannot resolve indirect GOT/IAT call {got_addr:#x}: binary image unavailable"
            ));
        };
        resolve_binary_got_target(bin, got_addr, Some(self.arch))
            .ok_or_else(|| format!("unresolved indirect GOT/IAT call target at {got_addr:#x}"))
    }
}

fn addr_is_unanchored_arg_ptr(dag: &SymDag, addr: SymBv, ro_sections: &[(u64, Vec<u8>)]) -> bool {
    fn walk(dag: &SymDag, id: SymBv, ro_sections: &[(u64, Vec<u8>)], depth: usize) -> (bool, bool) {
        // returns (has_anchor, has_arg_var)
        if depth > 14 {
            return (false, true);
        }
        match &dag.bvs[id.0 as usize] {
            BvNode::Const(c) => {
                let in_stack = *c >= STACK_BASE.saturating_sub(0x10_0000)
                    && *c <= STACK_BASE.saturating_add(0x1000);
                let in_ro = ro_sections
                    .iter()
                    .any(|(va, bs)| *c >= *va && (*c - *va) < bs.len() as u64);
                (in_stack || in_ro, false)
            }
            BvNode::Var(nm) => (false, nm.starts_with("arg")),
            BvNode::Not(a)
            | BvNode::Neg(a)
            | BvNode::Sext8(a)
            | BvNode::Sext16(a)
            | BvNode::Sext32(a) => walk(dag, *a, ro_sections, depth + 1),
            BvNode::Bin { lhs, rhs, .. }
            | BvNode::MulHi { lhs, rhs, .. }
            | BvNode::MulHiSu { lhs, rhs } => {
                let (la, lv) = walk(dag, *lhs, ro_sections, depth + 1);
                let (ra, rv) = walk(dag, *rhs, ro_sections, depth + 1);
                (la || ra, lv || rv)
            }
            BvNode::Ite { t, f, .. } => {
                let (ta, tv) = walk(dag, *t, ro_sections, depth + 1);
                let (fa, fv) = walk(dag, *f, ro_sections, depth + 1);
                (ta && fa, tv || fv)
            }
        }
    }
    let (anchored, uses_arg) = walk(dag, addr, ro_sections, 0);
    !anchored && uses_arg
}

fn collect_ite_leaves(
    dag: &mut SymDag,
    id: SymBv,
    cur_cond: SymBool,
    out: &mut Vec<(SymBool, SymBv)>,
    limit: usize,
) -> bool {
    if out.len() >= limit {
        return false;
    }
    match dag.bvs[id.0 as usize] {
        BvNode::Ite { cond, t, f } => {
            let c_t = dag.bool_and(cur_cond, cond);
            let not_c = dag.bool_not(cond);
            let c_f = dag.bool_and(cur_cond, not_c);
            collect_ite_leaves(dag, t, c_t, out, limit)
                && collect_ite_leaves(dag, f, c_f, out, limit)
        }
        _ => {
            out.push((cur_cond, id));
            true
        }
    }
}

pub(super) fn merge_exits(dag: &mut SymDag, cond: SymBool, t: SymExit, f: SymExit) -> SymExit {
    let ret_val = dag.bv_ite(cond, t.ret_val, f.ret_val);
    let regs: Vec<SymBv> = t
        .regs
        .iter()
        .zip(&f.regs)
        .map(|(&tr, &fr)| dag.bv_ite(cond, tr, fr))
        .collect();
    let mem = SymMemory::merge(dag, cond, &t.mem, &f.mem);
    let not_c = dag.bool_not(cond);
    let t_unw = dag.bool_and(cond, t.unwind_fail);
    let f_unw = dag.bool_and(not_c, f.unwind_fail);
    let unwind_fail = dag.bool_or(t_unw, f_unw);
    let t_trap = dag.bool_and(cond, t.trap_fail);
    let f_trap = dag.bool_and(not_c, f.trap_fail);
    let trap_fail = dag.bool_or(t_trap, f_trap);
    SymExit {
        ret_val,
        regs,
        mem,
        unwind_fail,
        trap_fail,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn sym_exec(
    dag: &mut SymDag,
    env: &mut SymExecEnv<'_>,
    frame: &FrameCtx<'_>,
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
    let ops = frame.ops;
    let mut cur = pc;
    let mut steps = 0usize;
    let mut unwind_fail = dag.b_false;
    let mut trap_fail = dag.b_false;

    while cur < ops.len() {
        steps += 1;
        if steps > MAX_SYM_STEPS {
            unwind_fail = dag.bool_or(unwind_fail, path_cond);
            return Ok(SymExit {
                ret_val: st.read_reg(dag, ret_reg),
                regs: st.regs,
                mem: st.mem,
                unwind_fail,
                trap_fail,
            });
        }
        let cur_vaddr = frame.insn_vaddr(cur);

        match &ops[cur] {
            MicroOp::Nop => cur += 1,
            MicroOp::Ret => {
                if matches!(st.abi, CallingAbi::SysVAmd64 | CallingAbi::Win64) {
                    let sp = sp_reg_for_abi(st.abi);
                    let cur_sp = st.read_reg(dag, sp);
                    if call_depth == 0 {
                        let ret_addr = st.mem.load(dag, cur_sp, 8, false, true);
                        let sentinel = dag.bv_const(RET_ADDR_SENTINEL);
                        let bad_ret = dag.cmp(Cond::Ne, ret_addr, sentinel, true);
                        let exp_sp = dag.bv_const(STACK_BASE);
                        let bad_sp = dag.cmp(Cond::Ne, cur_sp, exp_sp, true);
                        let any_bad = dag.bool_or(bad_ret, bad_sp);
                        let trap = dag.bool_and(path_cond, any_bad);
                        if trap != dag.b_false {
                            env.trap_sites.push(BinaryTrapSite {
                                cond: trap,
                                addr: cur_vaddr,
                                bug_class: "MemoryOrStackFault",
                                detail: String::from(
                                    "stack pointer or return address corrupted at ret",
                                ),
                            });
                            trap_fail = dag.bool_or(trap_fail, trap);
                        }
                    }
                    let eight = dag.bv_const(8);
                    let next_sp = dag.bv_bin(AluKind::Add, cur_sp, eight, true);
                    st.write_reg(dag, sp, next_sp, true);
                } else if call_depth == 0 {
                    let sp = sp_reg_for_abi(st.abi);
                    let cur_sp = st.read_reg(dag, sp);
                    let exp_sp = dag.bv_const(STACK_BASE);
                    let bad_sp = dag.cmp(Cond::Ne, cur_sp, exp_sp, true);
                    let trap = dag.bool_and(path_cond, bad_sp);
                    if trap != dag.b_false {
                        env.trap_sites.push(BinaryTrapSite {
                            cond: trap,
                            addr: cur_vaddr,
                            bug_class: "MemoryOrStackFault",
                            detail: String::from("stack pointer imbalanced at ret"),
                        });
                        trap_fail = dag.bool_or(trap_fail, trap);
                    }
                }
                return Ok(SymExit {
                    ret_val: st.read_reg(dag, ret_reg),
                    regs: st.regs,
                    mem: st.mem,
                    unwind_fail,
                    trap_fail,
                });
            }
            MicroOp::Trap { offset, kind } => {
                let trap_addr = frame.fn_addr.wrapping_add(*offset as u64);
                let site = BinaryTrapSite {
                    cond: path_cond,
                    addr: trap_addr,
                    bug_class: "HardwareTrap",
                    detail: format!("hardware trap '{kind}' reached at {trap_addr:#x}"),
                };
                if env.rust_mangled_ud2_is_abi_assume && *kind == "ud2" {
                    env.abi_ud2_sites.push(site);
                    return Ok(SymExit {
                        ret_val: dag.zero,
                        regs: st.regs,
                        mem: st.mem,
                        unwind_fail,
                        trap_fail,
                    });
                }
                env.trap_sites.push(site);
                trap_fail = dag.bool_or(trap_fail, path_cond);
                return Ok(SymExit {
                    ret_val: dag.zero,
                    regs: st.regs,
                    mem: st.mem,
                    unwind_fail,
                    trap_fail,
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
            MicroOp::MovLow8 { dst, src } => {
                let v = match *src {
                    Src::Reg(r) => st.read_reg(dag, r),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                let prev = st.read_reg(dag, *dst);
                let mask_hi = dag.bv_const(!0xffu64);
                let mask_lo = dag.bv_const(0xffu64);
                let hi = dag.bv_bin(AluKind::And, prev, mask_hi, true);
                let lo = dag.bv_bin(AluKind::And, v, mask_lo, true);
                let merged = dag.bv_bin(AluKind::Or, hi, lo, true);
                st.write_reg(dag, *dst, merged, true);
                cur += 1;
            }
            MicroOp::MovLow16 { dst, src } => {
                let v = match *src {
                    Src::Reg(r) => st.read_reg(dag, r),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                let prev = st.read_reg(dag, *dst);
                let mask_hi = dag.bv_const(!0xffffu64);
                let mask_lo = dag.bv_const(0xffffu64);
                let hi = dag.bv_bin(AluKind::And, prev, mask_hi, true);
                let lo = dag.bv_bin(AluKind::And, v, mask_lo, true);
                let merged = dag.bv_bin(AluKind::Or, hi, lo, true);
                st.write_reg(dag, *dst, merged, true);
                cur += 1;
            }
            MicroOp::Bswap { dst, w64 } => {
                let v = st.read_reg(dag, *dst);
                let out = dag.bv_bswap(v, *w64);
                st.write_reg(dag, *dst, out, *w64);
                cur += 1;
            }
            MicroOp::MulHiReg {
                dst,
                lhs,
                rhs,
                signed,
                lhs_signed_rhs_unsigned,
            } => {
                let a = st.read_reg(dag, *lhs);
                let b = st.read_reg(dag, *rhs);
                let hi = if *lhs_signed_rhs_unsigned {
                    dag.bv_mul_hi_su(a, b)
                } else {
                    dag.bv_mul_hi(a, b, *signed, true)
                };
                st.write_reg(dag, *dst, hi, true);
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
                    match kind {
                        AluKind::Sub => {
                            st.flags = SymFlags {
                                lhs: l,
                                rhs: r,
                                w64: *w64,
                                op: FlagOp::Sub,
                            };
                        }
                        AluKind::Add => {
                            st.flags = SymFlags {
                                lhs: l,
                                rhs: r,
                                w64: *w64,
                                op: if matches!(st.abi, CallingAbi::Aapcs64) {
                                    FlagOp::AddArm64
                                } else {
                                    FlagOp::AddX86
                                },
                            };
                        }
                        AluKind::And | AluKind::Or | AluKind::Xor => {
                            st.flags = SymFlags {
                                lhs: expr,
                                rhs: expr,
                                w64: *w64,
                                op: FlagOp::Logic,
                            };
                        }
                        _ => {
                            st.flags = SymFlags {
                                lhs: expr,
                                rhs: dag.zero,
                                w64: *w64,
                                op: FlagOp::Sub,
                            };
                        }
                    }
                }
                st.write_reg(dag, *dst, expr, *w64);
                cur += 1;
            }
            MicroOp::MulWide { src, signed, w64 } => {
                let a = st.read_reg(dag, 0);
                let b = st.read_reg(dag, *src);
                let lo = dag.bv_bin(AluKind::Mul, a, b, *w64);
                let hi = dag.bv_mul_hi(a, b, *signed, *w64);
                st.write_reg(dag, 0, lo, *w64);
                st.write_reg(dag, 2, hi, *w64);
                cur += 1;
            }
            MicroOp::DivMod { src, signed, w64 } => {
                let dividend = st.read_reg(dag, 0);
                let hi_div = st.read_reg(dag, 2);
                let divisor = st.read_reg(dag, *src);
                // Hardware #DE trap checks: divisor == 0, INT_MIN / -1, or non-trivial rdx:rax overflow
                let div_zero = dag.cmp(Cond::Eq, divisor, dag.zero, *w64);
                let dz_trap = dag.bool_and(path_cond, div_zero);
                if dz_trap != dag.b_false {
                    env.trap_sites.push(BinaryTrapSite {
                        cond: dz_trap,
                        addr: cur_vaddr,
                        bug_class: "DivisionByZero",
                        detail: format!("hardware #DE division by zero at {cur_vaddr:#x}"),
                    });
                    trap_fail = dag.bool_or(trap_fail, dz_trap);
                }
                let ovf_fault = if *signed {
                    let int_min = dag.bv_const(if *w64 { i64::MIN as u64 } else { 0x8000_0000 });
                    let neg_one = dag.bv_const(if *w64 { u64::MAX } else { 0xffff_ffff });
                    let is_min = dag.cmp(Cond::Eq, dividend, int_min, *w64);
                    let is_m1 = dag.cmp(Cond::Eq, divisor, neg_one, *w64);
                    let ovf = dag.bool_and(is_min, is_m1);
                    let sh = dag.bv_const(if *w64 { 63 } else { 31 });
                    let exp_hi = dag.bv_bin(AluKind::Ashr, dividend, sh, *w64);
                    let hi_bad = dag.cmp(Cond::Ne, hi_div, exp_hi, *w64);
                    dag.bool_or(ovf, hi_bad)
                } else {
                    dag.cmp(Cond::Ne, hi_div, dag.zero, *w64)
                };
                let ovf_trap = dag.bool_and(path_cond, ovf_fault);
                if ovf_trap != dag.b_false {
                    env.trap_sites.push(BinaryTrapSite {
                        cond: ovf_trap,
                        addr: cur_vaddr,
                        bug_class: "ArithmeticOverflow",
                        detail: format!("hardware #DE division overflow at {cur_vaddr:#x}"),
                    });
                    trap_fail = dag.bool_or(trap_fail, ovf_trap);
                }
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
                    op: FlagOp::Sub,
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
                    op: FlagOp::Sub,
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
                    op: FlagOp::Logic,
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
                let mt = st.mem.check_write_bounds(dag, next_sp, 8, path_cond);
                if mt != dag.b_false {
                    env.trap_sites.push(BinaryTrapSite {
                        cond: mt,
                        addr: cur_vaddr,
                        bug_class: "MemoryOrStackFault",
                        detail: format!("stack overflow on push at {cur_vaddr:#x}"),
                    });
                    trap_fail = dag.bool_or(trap_fail, mt);
                }
                st.mem.store(dag, next_sp, val, 8);
                cur += 1;
            }
            MicroOp::Pop(r) => {
                let sp = sp_reg_for_abi(st.abi);
                let cur_sp = st.read_reg(dag, sp);
                let mt = st.mem.check_read_bounds(dag, cur_sp, 8, path_cond);
                if mt != dag.b_false {
                    env.trap_sites.push(BinaryTrapSite {
                        cond: mt,
                        addr: cur_vaddr,
                        bug_class: "MemoryOrStackFault",
                        detail: format!("stack underflow on pop at {cur_vaddr:#x}"),
                    });
                    trap_fail = dag.bool_or(trap_fail, mt);
                }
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
                if env.refuse_unanchored_arg_ptr
                    && addr_is_unanchored_arg_ptr(dag, addr, &st.mem.ro_sections)
                {
                    return Err(String::from(
                        "function writes through caller pointer/reference parameter without spec",
                    ));
                }
                let val = match *src {
                    Src::Reg(r) => st.read_reg(dag, r),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                let mt = st.mem.check_write_bounds(dag, addr, *size, path_cond);
                if mt != dag.b_false {
                    env.trap_sites.push(BinaryTrapSite {
                        cond: mt,
                        addr: cur_vaddr,
                        bug_class: "MemoryOrStackFault",
                        detail: format!(
                            "out-of-bounds or read-only memory write at {cur_vaddr:#x}"
                        ),
                    });
                    trap_fail = dag.bool_or(trap_fail, mt);
                }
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
                if env.refuse_unanchored_arg_ptr
                    && addr_is_unanchored_arg_ptr(dag, addr, &st.mem.ro_sections)
                {
                    return Err(String::from(
                        "function reads through caller pointer/reference parameter without spec",
                    ));
                }
                let mt = st.mem.check_read_bounds(dag, addr, *size, path_cond);
                if mt != dag.b_false {
                    env.trap_sites.push(BinaryTrapSite {
                        cond: mt,
                        addr: cur_vaddr,
                        bug_class: "MemoryOrStackFault",
                        detail: format!("out-of-bounds memory read at {cur_vaddr:#x}"),
                    });
                    trap_fail = dag.bool_or(trap_fail, mt);
                }
                let val = st.mem.load(dag, addr, *size, *signed, *w64);
                st.write_reg(dag, *dst, val, *w64);
                cur += 1;
            }
            MicroOp::Jmp(tgt) => {
                let target = *tgt;
                if target <= cur {
                    let cnt = st.backedges.entry((cur, target)).or_insert(0);
                    *cnt += 1;
                    if *cnt > env.max_loop_unroll {
                        unwind_fail = dag.bool_or(unwind_fail, path_cond);
                        return Ok(SymExit {
                            ret_val: st.read_reg(dag, ret_reg),
                            regs: st.regs,
                            mem: st.mem,
                            unwind_fail,
                            trap_fail,
                        });
                    }
                }
                cur = target;
            }
            MicroOp::JmpReg(reg) => {
                let tgt_sym = st.read_reg(dag, *reg);
                let mut leaves: Vec<(SymBool, SymBv)> = Vec::new();
                if !collect_ite_leaves(dag, tgt_sym, dag.b_true, &mut leaves, 48) {
                    return Err(String::from(
                        "indirect register jump exceeds 48 switch targets",
                    ));
                }
                let has_any_valid = leaves.iter().any(|&(_, bv)| {
                    dag.const_u64(bv)
                        .is_some_and(|va| frame.off_to_pc.contains_key(&va))
                });
                if !has_any_valid {
                    return Err(format!(
                        "unmodeled dynamic indirect register jump at {cur_vaddr:#x}"
                    ));
                }
                let mut acc_exit: Option<SymExit> = None;
                for (leaf_cond, leaf_bv) in leaves {
                    let br_pc = dag.bool_and(path_cond, leaf_cond);
                    if br_pc == dag.b_false {
                        continue;
                    }
                    let branch_exit = if let Some(target_pc) = dag
                        .const_u64(leaf_bv)
                        .and_then(|va| frame.off_to_pc.get(&va).copied())
                    {
                        let mut br_st = st.clone();
                        if target_pc <= cur {
                            let cnt = br_st.backedges.entry((cur, target_pc)).or_insert(0);
                            *cnt += 1;
                            if *cnt > env.max_loop_unroll {
                                SymExit {
                                    ret_val: br_st.read_reg(dag, ret_reg),
                                    regs: br_st.regs,
                                    mem: br_st.mem,
                                    unwind_fail: br_pc,
                                    trap_fail: dag.b_false,
                                }
                            } else {
                                sym_exec(
                                    dag,
                                    env,
                                    frame,
                                    target_pc,
                                    br_st,
                                    br_pc,
                                    ret_reg,
                                    budget - 1,
                                    call_depth,
                                )?
                            }
                        } else {
                            sym_exec(
                                dag,
                                env,
                                frame,
                                target_pc,
                                br_st,
                                br_pc,
                                ret_reg,
                                budget - 1,
                                call_depth,
                            )?
                        }
                    } else {
                        env.trap_sites.push(BinaryTrapSite {
                            cond: br_pc,
                            addr: cur_vaddr,
                            bug_class: "InvalidIndirectBranch",
                            detail: format!(
                                "indirect jump-table branch escaped function bounds at {cur_vaddr:#x}"
                            ),
                        });
                        SymExit {
                            ret_val: dag.zero,
                            regs: st.regs.clone(),
                            mem: st.mem.clone(),
                            unwind_fail: dag.b_false,
                            trap_fail: br_pc,
                        }
                    };
                    acc_exit = Some(match acc_exit {
                        None => branch_exit,
                        Some(prev) => merge_exits(dag, leaf_cond, branch_exit, prev),
                    });
                }
                let mut merged = acc_exit.unwrap_or_else(|| SymExit {
                    ret_val: st.read_reg(dag, ret_reg),
                    regs: st.regs,
                    mem: st.mem,
                    unwind_fail: dag.b_false,
                    trap_fail: dag.b_false,
                });
                merged.unwind_fail = dag.bool_or(unwind_fail, merged.unwind_fail);
                merged.trap_fail = dag.bool_or(trap_fail, merged.trap_fail);
                return Ok(merged);
            }
            MicroOp::Jcc(cond, tgt) => {
                let target = *tgt;
                let c = st.eval_cond(dag, *cond);
                if dag.const_bool(c) == Some(true) {
                    if target <= cur {
                        let cnt = st.backedges.entry((cur, target)).or_insert(0);
                        *cnt += 1;
                        if *cnt > env.max_loop_unroll {
                            unwind_fail = dag.bool_or(unwind_fail, path_cond);
                            return Ok(SymExit {
                                ret_val: st.read_reg(dag, ret_reg),
                                regs: st.regs,
                                mem: st.mem,
                                unwind_fail,
                                trap_fail,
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
                    if *cnt > env.max_loop_unroll {
                        SymExit {
                            ret_val: st_taken.read_reg(dag, ret_reg),
                            regs: st_taken.regs,
                            mem: st_taken.mem,
                            unwind_fail: pc_taken,
                            trap_fail: dag.b_false,
                        }
                    } else {
                        sym_exec(
                            dag,
                            env,
                            frame,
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
                        frame,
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
                    frame,
                    cur + 1,
                    st,
                    pc_fall,
                    ret_reg,
                    budget - 1,
                    call_depth,
                )?;
                let mut merged = merge_exits(dag, c, taken_exit, fall_exit);
                merged.unwind_fail = dag.bool_or(unwind_fail, merged.unwind_fail);
                merged.trap_fail = dag.bool_or(trap_fail, merged.trap_fail);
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
                        if *cnt > env.max_loop_unroll {
                            unwind_fail = dag.bool_or(unwind_fail, path_cond);
                            return Ok(SymExit {
                                ret_val: st.read_reg(dag, ret_reg),
                                regs: st.regs,
                                mem: st.mem,
                                unwind_fail,
                                trap_fail,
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
                    if *cnt > env.max_loop_unroll {
                        SymExit {
                            ret_val: st_taken.read_reg(dag, ret_reg),
                            regs: st_taken.regs,
                            mem: st_taken.mem,
                            unwind_fail: pc_taken,
                            trap_fail: dag.b_false,
                        }
                    } else {
                        sym_exec(
                            dag,
                            env,
                            frame,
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
                        frame,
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
                    frame,
                    cur + 1,
                    st,
                    pc_fall,
                    ret_reg,
                    budget - 1,
                    call_depth,
                )?;
                let mut merged = merge_exits(dag, c, taken_exit, fall_exit);
                merged.unwind_fail = dag.bool_or(unwind_fail, merged.unwind_fail);
                merged.trap_fail = dag.bool_or(trap_fail, merged.trap_fail);
                return Ok(merged);
            }
            MicroOp::Call(target_addr) | MicroOp::CallIndirectGot(target_addr) => {
                let resolved_addr = if matches!(ops[cur], MicroOp::CallIndirectGot(_)) {
                    match env.resolve_got_call(*target_addr)? {
                        ResolvedIndirectTarget::InternalAddr { addr, name } => {
                            let sym_nm = name
                                .or_else(|| env.addr_to_sym_name.get(&addr).cloned())
                                .unwrap_or_default();
                            if let Some(cls) = classify_panic_or_trap_symbol(&sym_nm) {
                                env.trap_sites.push(BinaryTrapSite {
                                    cond: path_cond,
                                    addr: cur_vaddr,
                                    bug_class: cls,
                                    detail: format!(
                                        "call to panic/trap handler `{sym_nm}` at {cur_vaddr:#x}"
                                    ),
                                });
                                trap_fail = dag.bool_or(trap_fail, path_cond);
                                return Ok(SymExit {
                                    ret_val: dag.zero,
                                    regs: st.regs,
                                    mem: st.mem,
                                    unwind_fail,
                                    trap_fail,
                                });
                            }
                            addr
                        }
                        ResolvedIndirectTarget::ExternalSymbol { name } => {
                            if let Some(cls) = classify_panic_or_trap_symbol(&name) {
                                env.trap_sites.push(BinaryTrapSite {
                                    cond: path_cond,
                                    addr: cur_vaddr,
                                    bug_class: cls,
                                    detail: format!(
                                        "external panic/trap call `{name}` at {cur_vaddr:#x}"
                                    ),
                                });
                                trap_fail = dag.bool_or(trap_fail, path_cond);
                                return Ok(SymExit {
                                    ret_val: dag.zero,
                                    regs: st.regs,
                                    mem: st.mem,
                                    unwind_fail,
                                    trap_fail,
                                });
                            }
                            return Err(format!("unmodeled external GOT/IAT call to `{name}`"));
                        }
                    }
                } else {
                    if let Some((cls, sym_nm)) = env.classify_direct_call_trap(*target_addr) {
                        env.trap_sites.push(BinaryTrapSite {
                            cond: path_cond,
                            addr: cur_vaddr,
                            bug_class: cls,
                            detail: format!(
                                "call to panic/trap handler `{sym_nm}` at {cur_vaddr:#x}"
                            ),
                        });
                        trap_fail = dag.bool_or(trap_fail, path_cond);
                        return Ok(SymExit {
                            ret_val: dag.zero,
                            regs: st.regs,
                            mem: st.mem,
                            unwind_fail,
                            trap_fail,
                        });
                    }
                    *target_addr
                };
                if env
                    .try_apply_modular_summary(dag, &mut st, path_cond, resolved_addr, ret_reg)
                    .is_some()
                {
                    cur += 1;
                    continue;
                }
                if call_depth >= MAX_CALL_DEPTH {
                    return Err(format!(
                        "call depth > {MAX_CALL_DEPTH} at call to {resolved_addr:#x}"
                    ));
                }
                let (callee_ops, callee_offs) = env.resolve_callee(resolved_addr)?;
                let callee_frame = FrameCtx::new(&callee_ops, &callee_offs, resolved_addr);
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
                env.active_addrs.push(resolved_addr);
                let callee_res = sym_exec(
                    dag,
                    env,
                    &callee_frame,
                    0,
                    callee_st,
                    path_cond,
                    ret_reg,
                    budget.saturating_sub(1).max(1),
                    call_depth + 1,
                );
                env.active_addrs.pop();
                let callee_exit = callee_res?;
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
                trap_fail = dag.bool_or(trap_fail, callee_exit.trap_fail);
                cur += 1;
            }
            MicroOp::TailCall(target_addr) | MicroOp::TailCallIndirectGot(target_addr) => {
                let resolved_addr = if matches!(ops[cur], MicroOp::TailCallIndirectGot(_)) {
                    match env.resolve_got_call(*target_addr)? {
                        ResolvedIndirectTarget::InternalAddr { addr, name } => {
                            let sym_nm = name
                                .or_else(|| env.addr_to_sym_name.get(&addr).cloned())
                                .unwrap_or_default();
                            if let Some(cls) = classify_panic_or_trap_symbol(&sym_nm) {
                                env.trap_sites.push(BinaryTrapSite {
                                    cond: path_cond,
                                    addr: cur_vaddr,
                                    bug_class: cls,
                                    detail: format!(
                                        "tail-call to panic/trap handler `{sym_nm}` at {cur_vaddr:#x}"
                                    ),
                                });
                                trap_fail = dag.bool_or(trap_fail, path_cond);
                                return Ok(SymExit {
                                    ret_val: dag.zero,
                                    regs: st.regs,
                                    mem: st.mem,
                                    unwind_fail,
                                    trap_fail,
                                });
                            }
                            addr
                        }
                        ResolvedIndirectTarget::ExternalSymbol { name } => {
                            if let Some(cls) = classify_panic_or_trap_symbol(&name) {
                                env.trap_sites.push(BinaryTrapSite {
                                    cond: path_cond,
                                    addr: cur_vaddr,
                                    bug_class: cls,
                                    detail: format!(
                                        "external panic/trap tail-call `{name}` at {cur_vaddr:#x}"
                                    ),
                                });
                                trap_fail = dag.bool_or(trap_fail, path_cond);
                                return Ok(SymExit {
                                    ret_val: dag.zero,
                                    regs: st.regs,
                                    mem: st.mem,
                                    unwind_fail,
                                    trap_fail,
                                });
                            }
                            return Err(format!(
                                "unmodeled external GOT/IAT tail-call to `{name}`"
                            ));
                        }
                    }
                } else {
                    if let Some((cls, sym_nm)) = env.classify_direct_call_trap(*target_addr) {
                        env.trap_sites.push(BinaryTrapSite {
                            cond: path_cond,
                            addr: cur_vaddr,
                            bug_class: cls,
                            detail: format!(
                                "tail-call to panic/trap handler `{sym_nm}` at {cur_vaddr:#x}"
                            ),
                        });
                        trap_fail = dag.bool_or(trap_fail, path_cond);
                        return Ok(SymExit {
                            ret_val: dag.zero,
                            regs: st.regs,
                            mem: st.mem,
                            unwind_fail,
                            trap_fail,
                        });
                    }
                    *target_addr
                };
                if let Some(ret_sym) =
                    env.try_apply_modular_summary(dag, &mut st, path_cond, resolved_addr, ret_reg)
                {
                    if matches!(st.abi, CallingAbi::SysVAmd64 | CallingAbi::Win64) {
                        let sp = sp_reg_for_abi(st.abi);
                        let cur_sp = st.read_reg(dag, sp);
                        if call_depth == 0 {
                            let ret_addr = st.mem.load(dag, cur_sp, 8, false, true);
                            let sentinel = dag.bv_const(RET_ADDR_SENTINEL);
                            let bad_ret = dag.cmp(Cond::Ne, ret_addr, sentinel, true);
                            let exp_sp = dag.bv_const(STACK_BASE);
                            let bad_sp = dag.cmp(Cond::Ne, cur_sp, exp_sp, true);
                            let any_bad = dag.bool_or(bad_ret, bad_sp);
                            let trap = dag.bool_and(path_cond, any_bad);
                            if trap != dag.b_false {
                                env.trap_sites.push(BinaryTrapSite {
                                    cond: trap,
                                    addr: cur_vaddr,
                                    bug_class: "MemoryOrStackFault",
                                    detail: String::from(
                                        "stack pointer or return address corrupted at tail-call",
                                    ),
                                });
                                trap_fail = dag.bool_or(trap_fail, trap);
                            }
                        }
                        let eight = dag.bv_const(8);
                        let next_sp = dag.bv_bin(AluKind::Add, cur_sp, eight, true);
                        st.write_reg(dag, sp, next_sp, true);
                    }
                    return Ok(SymExit {
                        ret_val: ret_sym,
                        regs: st.regs,
                        mem: st.mem,
                        unwind_fail,
                        trap_fail,
                    });
                }
                if call_depth >= MAX_CALL_DEPTH {
                    return Err(format!(
                        "call depth > {MAX_CALL_DEPTH} at tail-call to {resolved_addr:#x}"
                    ));
                }
                let (callee_ops, callee_offs) = env.resolve_callee(resolved_addr)?;
                let callee_frame = FrameCtx::new(&callee_ops, &callee_offs, resolved_addr);
                st.backedges.clear();
                env.active_addrs.push(resolved_addr);
                let callee_res = sym_exec(
                    dag,
                    env,
                    &callee_frame,
                    0,
                    st,
                    path_cond,
                    ret_reg,
                    budget.saturating_sub(1).max(1),
                    call_depth + 1,
                );
                env.active_addrs.pop();
                let mut callee_exit = callee_res?;
                callee_exit.unwind_fail = dag.bool_or(unwind_fail, callee_exit.unwind_fail);
                callee_exit.trap_fail = dag.bool_or(trap_fail, callee_exit.trap_fail);
                return Ok(callee_exit);
            }
        }
    }

    Ok(SymExit {
        ret_val: st.read_reg(dag, ret_reg),
        regs: st.regs,
        mem: st.mem,
        unwind_fail,
        trap_fail,
    })
}
