// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Hash-consed `SymDag`, `SymMemory` (`QF_ABV`), and bounded loop/call symbolic executor for B2.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use cellproof_core::binary::{extract_binary_function_by_addr_for_arch, BinaryArch, CallingAbi};

use super::decoders::decode_arch_ops;
use super::sim::{eval_alu_concrete, eval_cond_concrete};
use super::{
    callee_saved_regs_for_abi, is_zero_reg, sp_reg_for_abi, AluKind, Cond, MicroOp, Src,
    MAX_CALL_DEPTH, MAX_LOOP_UNROLL, MAX_SYM_STEPS, RET_ADDR_SENTINEL,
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
        self.intern_bv(BvNode::Sext32(a))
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

    pub(super) fn test(&mut self, cond: Cond, lhs: SymBv, rhs: SymBv, w64: bool) -> SymBool {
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
pub(super) struct SymFlags {
    pub(super) lhs: SymBv,
    pub(super) rhs: SymBv,
    pub(super) w64: bool,
    pub(super) is_test: bool,
}

/// Byte-addressed symbolic memory supporting concrete-address fast paths (`BTreeMap<u64, SymBv>`),
/// immutable `.rodata` / `.rdata` / `__const` section backing (with write-protection traps),
/// and exact `QF_ABV` McCarthy store-load forwarding (`ite(addr == store_addr, val, prev)`)
/// for symbolic indices (e.g. `arr[idx & 1]` or lookup tables in `.rodata`).
#[derive(Clone)]
pub(super) struct SymMemory {
    pub(super) concrete: BTreeMap<u64, SymBv>,
    pub(super) sym_stores: Vec<(SymBv, SymBv)>,
    pub(super) ro_sections: Arc<Vec<(u64, Vec<u8>)>>,
    pub(super) rodata_fault: SymBool,
}

impl SymMemory {
    pub(super) fn with_ro_sections(dag: &SymDag, ro_sections: Arc<Vec<(u64, Vec<u8>)>>) -> Self {
        Self {
            concrete: BTreeMap::new(),
            sym_stores: Vec::new(),
            ro_sections,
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
        // Symbolic address: McCarthy select over bounded `.rodata` tables (<= 512 bytes total),
        // concrete stack/arg cells, and symbolic store log.
        let mut acc = dag.zero;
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
        if self.flags.is_test {
            dag.test(cond, self.flags.lhs, self.flags.rhs, self.flags.w64)
        } else {
            dag.cmp(cond, self.flags.lhs, self.flags.rhs, self.flags.w64)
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

pub(super) struct SymExit {
    pub(super) ret_val: SymBv,
    pub(super) regs: Vec<SymBv>,
    pub(super) mem: SymMemory,
    pub(super) unwind_fail: SymBool,
}

pub(super) struct SymExecEnv<'a> {
    pub(super) binary_bytes: Option<&'a [u8]>,
    pub(super) arch: BinaryArch,
    pub(super) decoded_cache: BTreeMap<u64, Vec<MicroOp>>,
}

impl<'a> SymExecEnv<'a> {
    pub(super) fn resolve_callee(&mut self, target_addr: u64) -> Result<Vec<MicroOp>, String> {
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
        let ops = decode_arch_ops(self.arch, ext.bytes, ext.addr)?;
        self.decoded_cache.insert(target_addr, ops.clone());
        Ok(ops)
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
pub(super) fn sym_exec(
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
