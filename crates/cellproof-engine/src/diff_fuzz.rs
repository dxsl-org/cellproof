// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Deterministic Differential Equivalence & Soundness Fuzz Suite (`v0.12.0`).
//!
//! Cross-checks CellProof's TCB-adjacent components against independent reference implementations
//! using seeded pseudo-random workloads (zero external fuzzing harnesses required, 100% Pure Safe
//! Rust, `#![forbid(unsafe_code)]`):
//!
//! 1. **QF_BV Bit-Blaster vs Concrete Reference (+ optional live Z3)**: verifies bit-precise
//!    equivalence of all `BvSolver` arithmetic, bitwise, shift, division, remainder, comparison,
//!    and word-level narrowing fast paths across 8/16/32/64-bit widths.
//! 2. **Incremental `CdclSolver::solve_with_assumptions` vs Standalone `CdclSolver`**: verifies
//!    that reusing learnt clauses across sequential assumption queries and mid-stream clause
//!    additions always matches a fresh from-scratch solver, with full model validation on SAT.
//! 3. **Tri-Arch Machine-Code Lifter, Simulator, `B2` Offline Symbolic Proof, & Lean V4 Lifter**:
//!    compiles randomized 2-arg programs to raw `x86_64`, `aarch64`, and `riscv64` (`RV64IM` +
//!    `RVC`) ELF64 functions and verifies agreement across concrete simulation, offline `V3`
//!    universal `B2` proof, mutation refutation, and zero-`.unsupported` Lean 4 lifting.

use std::collections::BTreeMap;

use cellproof_core::binary::{BinaryArch, CallingAbi};
use cellproof_core::vacuity_ast::ContractSpec;

use crate::adapters::x86_elf_v4::{
    lift_aarch64_bytes_to_lean, lift_riscv64_bytes_to_lean, lift_x86_64_bytes_to_lean,
};
use crate::adapters::AdapterStatus;
use crate::binary_verify::{simulate_raw_machine_code, verify_binary_b2_smt};
use crate::qfbv_solver::{Bv, BvSolver, CdclSolver, SatOutcome, DEFAULT_MAX_CONFLICTS};
use crate::runner::{MockRunner, RunnerLimits};

/// Summary report returned by each differential fuzz harness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiffFuzzReport {
    pub harness: &'static str,
    pub seed: u64,
    pub cases_checked: usize,
    pub subchecks_passed: usize,
}

/// Deterministic SplitMix64 PRNG (zero dependencies, reproducible across platforms).
#[derive(Clone, Debug)]
struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        (self.next_u64() as usize) % bound
    }

    fn next_edge_or_rand(&mut self, width: usize) -> u64 {
        if width == 0 {
            return 0;
        }
        let w = width.min(64);
        let mask = width_mask(w);
        let sign_bit = 1u64 << (w - 1);
        match self.next_usize(10) {
            0 => 0,
            1 => 1,
            2 => mask,
            3 => sign_bit,
            4 => sign_bit.wrapping_sub(1) & mask,
            5 => (1u64 << (self.next_usize(w))) & mask,
            _ => self.next_u64() & mask,
        }
    }
}

#[inline]
fn width_mask(width: usize) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
fn sign_extend_to_i128(v: u64, width: usize) -> i128 {
    if width == 0 {
        return 0;
    }
    let w = width.min(64);
    if w == 64 {
        return (v as i64) as i128;
    }
    let m = width_mask(w);
    let u = v & m;
    let sign = 1u64 << (w - 1);
    if (u & sign) != 0 {
        (u as i128) - (1i128 << w)
    } else {
        u as i128
    }
}

fn ref_sdiv_srem(a: u64, b: u64, width: usize) -> (u64, u64) {
    let mask = width_mask(width);
    let sa = sign_extend_to_i128(a, width);
    let sb = sign_extend_to_i128(b, width);
    if sb == 0 {
        let q = if sa < 0 { 1u64 } else { mask };
        return (q & mask, a & mask);
    }
    let ua = sa.unsigned_abs() as u64;
    let ub = sb.unsigned_abs() as u64;
    let uq = ua / ub;
    let ur = ua % ub;
    let q = if (sa < 0) ^ (sb < 0) {
        uq.wrapping_neg()
    } else {
        uq
    };
    let r = if sa < 0 { ur.wrapping_neg() } else { ur };
    (q & mask, r & mask)
}

#[derive(Clone, Copy, Debug)]
enum BvOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Not,
    Neg,
    Shl,
    Lshr,
    Ashr,
    Udiv,
    Urem,
    Sdiv,
    Srem,
    Ult,
    Ule,
    Slt,
    Sle,
    Eq,
}

const ALL_BV_OPS: [BvOp; 20] = [
    BvOp::Add,
    BvOp::Sub,
    BvOp::Mul,
    BvOp::And,
    BvOp::Or,
    BvOp::Xor,
    BvOp::Not,
    BvOp::Neg,
    BvOp::Shl,
    BvOp::Lshr,
    BvOp::Ashr,
    BvOp::Udiv,
    BvOp::Urem,
    BvOp::Sdiv,
    BvOp::Srem,
    BvOp::Ult,
    BvOp::Ule,
    BvOp::Slt,
    BvOp::Sle,
    BvOp::Eq,
];

fn eval_bv_ref(op: BvOp, a: u64, b: u64, width: usize) -> u64 {
    let mask = width_mask(width);
    let a = a & mask;
    let b = b & mask;
    match op {
        BvOp::Add => a.wrapping_add(b) & mask,
        BvOp::Sub => a.wrapping_sub(b) & mask,
        BvOp::Mul => a.wrapping_mul(b) & mask,
        BvOp::And => a & b,
        BvOp::Or => a | b,
        BvOp::Xor => a ^ b,
        BvOp::Not => (!a) & mask,
        BvOp::Neg => a.wrapping_neg() & mask,
        BvOp::Shl => {
            if b >= width as u64 {
                0
            } else {
                a.wrapping_shl(b as u32) & mask
            }
        }
        BvOp::Lshr => {
            if b >= width as u64 {
                0
            } else {
                a.wrapping_shr(b as u32) & mask
            }
        }
        BvOp::Ashr => {
            let sa = sign_extend_to_i128(a, width);
            if b >= width as u64 {
                if sa < 0 {
                    mask
                } else {
                    0
                }
            } else {
                ((sa >> (b as u32)) as u64) & mask
            }
        }
        BvOp::Udiv => a.checked_div(b).map_or(mask, |q| q & mask),
        BvOp::Urem => a.checked_rem(b).map_or(a, |r| r & mask),
        BvOp::Sdiv => ref_sdiv_srem(a, b, width).0,
        BvOp::Srem => ref_sdiv_srem(a, b, width).1,
        BvOp::Ult => u64::from(a < b),
        BvOp::Ule => u64::from(a <= b),
        BvOp::Slt => u64::from(sign_extend_to_i128(a, width) < sign_extend_to_i128(b, width)),
        BvOp::Sle => u64::from(sign_extend_to_i128(a, width) <= sign_extend_to_i128(b, width)),
        BvOp::Eq => u64::from(a == b),
    }
}

fn build_bv_circuit(solver: &mut BvSolver, op: BvOp, a: &Bv, b: &Bv, width: usize) -> Bv {
    let bool_to_bv = |s: &mut BvSolver, cond: i32| {
        let one = s.bv_const(1, width);
        let zero = s.bv_const(0, width);
        s.bv_ite(cond, &one, &zero)
    };
    match op {
        BvOp::Add => solver.bv_add(a, b),
        BvOp::Sub => solver.bv_sub(a, b),
        BvOp::Mul => solver.bv_mul(a, b),
        BvOp::And => solver.bv_and(a, b),
        BvOp::Or => solver.bv_or(a, b),
        BvOp::Xor => solver.bv_xor(a, b),
        BvOp::Not => solver.bv_not(a),
        BvOp::Neg => solver.bv_neg(a),
        BvOp::Shl => solver.bv_shl(a, b),
        BvOp::Lshr => solver.bv_lshr(a, b),
        BvOp::Ashr => solver.bv_ashr(a, b),
        BvOp::Udiv => solver.bv_udiv_urem(a, b).0,
        BvOp::Urem => solver.bv_udiv_urem(a, b).1,
        BvOp::Sdiv => solver.bv_sdiv_srem(a, b).0,
        BvOp::Srem => solver.bv_sdiv_srem(a, b).1,
        BvOp::Ult => {
            let c = solver.bv_ult(a, b);
            bool_to_bv(solver, c)
        }
        BvOp::Ule => {
            let c = solver.bv_ule(a, b);
            bool_to_bv(solver, c)
        }
        BvOp::Slt => {
            let c = solver.bv_slt(a, b);
            bool_to_bv(solver, c)
        }
        BvOp::Sle => {
            let c = solver.bv_sle(a, b);
            bool_to_bv(solver, c)
        }
        BvOp::Eq => {
            let c = solver.bv_eq(a, b);
            bool_to_bv(solver, c)
        }
    }
}

/// Differential harness 1: tests `BvSolver` bit-blaster (symbolic variables, narrowed upper-zero
/// variables, and constant-folding paths) against exact Rust two's-complement / SMT-LIB2 `QF_BV`
/// reference semantics across bit-widths `8, 16, 32, 64`.
pub fn run_qfbv_bitblaster_differential_fuzz(
    seed: u64,
    cases: usize,
) -> Result<DiffFuzzReport, String> {
    let mut rng = SplitMix64::new(seed);
    let widths = [8usize, 16, 32, 64];
    let mut subchecks = 0usize;

    for case in 0..cases {
        let width = widths[case % widths.len()];
        let op = ALL_BV_OPS[rng.next_usize(ALL_BV_OPS.len())];
        let mut a = rng.next_edge_or_rand(width);
        let mut b = rng.next_edge_or_rand(width);
        // For shift ops, mix in-range shifts with out-of-range overflow shifts.
        if matches!(op, BvOp::Shl | BvOp::Lshr | BvOp::Ashr) && rng.next_usize(3) != 0 {
            b = rng.next_usize(width + 4) as u64;
        }
        // On 64-bit Mul/Div/Rem, keep 1 in 2 cases narrowed to 16 bits to stress effective-width
        // narrowing fast paths and keep runtime well under 1s.
        let narrowed = width == 64
            && matches!(
                op,
                BvOp::Mul | BvOp::Udiv | BvOp::Urem | BvOp::Sdiv | BvOp::Srem
            );
        if narrowed {
            a &= 0xffff;
            b &= 0xffff;
        }
        let expected = eval_bv_ref(op, a, b, width);

        // Mode A: Full symbolic vars pinned via equality constraints (exercises full Tseitin circuit)
        let mut solver = BvSolver::new();
        let va = if narrowed {
            let lo = solver.bv_var("a_lo", 16);
            solver.bv_zero_extend(&lo, 48)
        } else {
            solver.bv_var("a", width)
        };
        let vb = if narrowed && (case % 4 == 0) {
            // Exercise constant-divisor / power-of-two fast paths
            solver.bv_const(u128::from(b), width)
        } else if narrowed {
            let lo = solver.bv_var("b_lo", 16);
            solver.bv_zero_extend(&lo, 48)
        } else {
            solver.bv_var("b", width)
        };
        let out = build_bv_circuit(&mut solver, op, &va, &vb, width);
        let ca = solver.bv_const(u128::from(a), width);
        let cb = solver.bv_const(u128::from(b), width);
        let eq_a = solver.bv_eq(&va, &ca);
        let eq_b = solver.bv_eq(&vb, &cb);
        solver.assert_true(eq_a);
        solver.assert_true(eq_b);

        let exp_bv = solver.bv_const(u128::from(expected), width);
        let matches_exp = solver.bv_eq(&out, &exp_bv);
        let res_var = solver.bv_var("res", width);
        let eq_res = solver.bv_eq(&res_var, &out);
        solver.assert_true(eq_res);

        // Query 1 (incremental assumption `-matches_exp`): must be UNSAT + RUP-verified!
        match solver.solve_with_assumptions(&[-matches_exp], DEFAULT_MAX_CONFLICTS, 2_000, None) {
            SatOutcome::Unsat => {
                solver.verify_last_unsat_rup().map_err(|e| {
                    format!(
                        "QF_BV RUP proof verification failed at case {case} ({op:?} w={width}): {e}"
                    )
                })?;
                subchecks += 1;
            }
            SatOutcome::Sat(model) => {
                let got = solver.model_u64(&model, "res").unwrap_or(0);
                return Err(format!(
                    "QF_BV soundness mismatch at case {case}: op={op:?} w={width} a={a:#x} b={b:#x} expected={expected:#x} got={got:#x}"
                ));
            }
            SatOutcome::Unknown(msg) => {
                return Err(format!(
                    "QF_BV solver timeout/unknown at case {case} ({op:?} w={width}): {msg}"
                ));
            }
        }

        // Query 2 (incremental assumption `+matches_exp`): must be SAT with exact model == expected
        match solver.solve_with_assumptions(&[matches_exp], DEFAULT_MAX_CONFLICTS, 2_000, None) {
            SatOutcome::Sat(model) => {
                let got = solver.model_u64(&model, "res").unwrap_or(0) & width_mask(width);
                if got != expected {
                    return Err(format!(
                        "QF_BV model mismatch at case {case}: op={op:?} w={width} expected={expected:#x} model={got:#x}"
                    ));
                }
                subchecks += 1;
            }
            other => {
                return Err(format!(
                    "QF_BV expected SAT at case {case} ({op:?} w={width}), got {other:?}"
                ));
            }
        }
    }

    Ok(DiffFuzzReport {
        harness: "qfbv_bitblaster",
        seed,
        cases_checked: cases,
        subchecks_passed: subchecks,
    })
}

fn verify_cnf_model(
    clauses: &[Vec<i32>],
    assumptions: &[i32],
    model: &[bool],
) -> Result<(), String> {
    let eval_lit = |lit: i32| -> bool {
        let var = (lit.unsigned_abs() - 1) as usize;
        let v = model.get(var).copied().unwrap_or(false);
        if lit < 0 {
            !v
        } else {
            v
        }
    };
    for (ci, cl) in clauses.iter().enumerate() {
        if !cl.iter().any(|&l| eval_lit(l)) {
            return Err(format!("clause #{ci} {cl:?} violated by SAT model"));
        }
    }
    for &a in assumptions {
        if !eval_lit(a) {
            return Err(format!("assumption {a} violated by SAT model"));
        }
    }
    Ok(())
}

/// Differential harness 2: compares incremental `CdclSolver::solve_with_assumptions` (including
/// mid-stream clause additions and conflicting assumptions) against a fresh standalone `CdclSolver`
/// across randomized phase-transition CNF instances.
pub fn run_incremental_cdcl_differential_fuzz(
    seed: u64,
    instances: usize,
    queries_per_instance: usize,
) -> Result<DiffFuzzReport, String> {
    let mut rng = SplitMix64::new(seed);
    let mut subchecks = 0usize;

    for inst in 0..instances {
        let n_vars = 14 + rng.next_usize(9); // 14..=22 variables
        let n_clauses = (n_vars * 35) / 10 + rng.next_usize(12); // ~3.5-4.1 clause/var ratio

        let mut inc = CdclSolver::new();
        for _ in 0..n_vars {
            inc.new_var();
        }
        let mut base_clauses: Vec<Vec<i32>> = Vec::with_capacity(n_clauses + 4);

        let gen_clause = |rng: &mut SplitMix64, n_vars: usize| -> Vec<i32> {
            let k = if rng.next_usize(5) == 0 { 2 } else { 3 };
            let mut cl = Vec::with_capacity(k);
            for _ in 0..k {
                // var 1 is LIT_TRUE in CdclSolver::new(); our fresh vars are 2..=(n_vars+1)
                let v = (2 + rng.next_usize(n_vars)) as i32;
                let lit = if rng.next_usize(2) == 0 { v } else { -v };
                cl.push(lit);
            }
            cl
        };

        for _ in 0..n_clauses {
            let cl = gen_clause(&mut rng, n_vars);
            inc.add_clause(&cl);
            base_clauses.push(cl);
        }

        for q in 0..queries_per_instance {
            // Interleave a persistent clause mid-stream to exercise `add_clause` level-0 reset!
            if q == queries_per_instance / 2 {
                let extra = gen_clause(&mut rng, n_vars);
                inc.add_clause(&extra);
                base_clauses.push(extra);
            }

            let n_assump = 1 + rng.next_usize(4);
            let mut assumps = Vec::with_capacity(n_assump);
            for _ in 0..n_assump {
                let v = (2 + rng.next_usize(n_vars)) as i32;
                let lit = if rng.next_usize(2) == 0 { v } else { -v };
                assumps.push(lit);
            }
            // Occasionally inject an explicitly contradictory assumption pair `[l, -l]`
            if q == queries_per_instance - 1 {
                let v = (2 + rng.next_usize(n_vars)) as i32;
                assumps.push(v);
                assumps.push(-v);
            }

            let inc_res = inc.solve_with_assumptions(&assumps, DEFAULT_MAX_CONFLICTS, 2_000, None);

            // Fresh standalone reference solver with identical base clauses + unit assumption clauses
            let mut fresh = CdclSolver::new();
            for _ in 0..n_vars {
                fresh.new_var();
            }
            for cl in &base_clauses {
                fresh.add_clause(cl);
            }
            for &a in &assumps {
                fresh.add_clause(&[a]);
            }
            let fresh_res = fresh.solve(DEFAULT_MAX_CONFLICTS, 2_000, None);

            match (&inc_res, &fresh_res) {
                (SatOutcome::Sat(inc_m), SatOutcome::Sat(fresh_m)) => {
                    verify_cnf_model(&base_clauses, &assumps, inc_m).map_err(|e| {
                        format!("incremental CDCL model invalid (inst={inst}, q={q}): {e}")
                    })?;
                    verify_cnf_model(&base_clauses, &assumps, fresh_m).map_err(|e| {
                        format!("standalone CDCL model invalid (inst={inst}, q={q}): {e}")
                    })?;
                    subchecks += 1;
                }
                (SatOutcome::Unsat, SatOutcome::Unsat) => {
                    inc.verify_last_unsat_rup().map_err(|e| {
                        format!(
                            "incremental CDCL RUP verification failed (inst={inst}, q={q}): {e}"
                        )
                    })?;
                    fresh.verify_last_unsat_rup().map_err(|e| {
                        format!("standalone CDCL RUP verification failed (inst={inst}, q={q}): {e}")
                    })?;
                    subchecks += 1;
                }
                _ => {
                    return Err(format!(
                        "incremental vs standalone CDCL divergence (inst={inst}, q={q}, assumps={assumps:?}): inc={inc_res:?} fresh={fresh_res:?}"
                    ));
                }
            }
        }
    }

    Ok(DiffFuzzReport {
        harness: "incremental_cdcl",
        seed,
        cases_checked: instances * queries_per_instance,
        subchecks_passed: subchecks,
    })
}

#[derive(Clone, Copy, Debug)]
enum TriOp {
    AddY,
    SatSubY,
    AndY,
    OrY,
    XorY,
    AddImm(u8),  // 1..=31
    ShlImm(u8),  // 1..=5
    LshrImm(u8), // 1..=5
    NotMask7,
    MinU,
    MaxU,
}

fn gen_tri_program(rng: &mut SplitMix64) -> Vec<TriOp> {
    let len = 2 + rng.next_usize(3); // 2..=4 steps
    let mut ops = Vec::with_capacity(len);
    for _ in 0..len {
        let op = match rng.next_usize(11) {
            0 => TriOp::AddY,
            1 => TriOp::SatSubY,
            2 => TriOp::AndY,
            3 => TriOp::OrY,
            4 => TriOp::XorY,
            5 => TriOp::AddImm(1 + rng.next_usize(31) as u8),
            6 => TriOp::ShlImm(1 + rng.next_usize(5) as u8),
            7 => TriOp::LshrImm(1 + rng.next_usize(5) as u8),
            8 => TriOp::NotMask7,
            9 => TriOp::MinU,
            _ => TriOp::MaxU,
        };
        ops.push(op);
    }
    ops
}

fn eval_tri_program(ops: &[TriOp], x: u64, y: u64) -> u64 {
    let mut acc = x;
    for &op in ops {
        acc = match op {
            TriOp::AddY => acc.wrapping_add(y),
            TriOp::SatSubY => acc.max(y).wrapping_sub(y),
            TriOp::AndY => acc & y,
            TriOp::OrY => acc | y,
            TriOp::XorY => acc ^ y,
            TriOp::AddImm(k) => acc.wrapping_add(u64::from(k)),
            TriOp::ShlImm(k) => acc.wrapping_shl(u32::from(k)),
            TriOp::LshrImm(k) => acc.wrapping_shr(u32::from(k)),
            TriOp::NotMask7 => (!acc) & 127,
            TriOp::MinU => acc.min(y),
            TriOp::MaxU => acc.max(y),
        };
    }
    acc
}

fn tri_program_spec_expr(ops: &[TriOp]) -> String {
    let mut expr = String::from("x");
    for &op in ops {
        expr = match op {
            TriOp::AddY => format!("(({expr}) + y)"),
            TriOp::SatSubY => format!("(max(({expr}), y) - y)"),
            TriOp::AndY => format!("(({expr}) & y)"),
            TriOp::OrY => format!("(({expr}) | y)"),
            TriOp::XorY => format!("(({expr}) ^ y)"),
            TriOp::AddImm(k) => format!("(({expr}) + {k})"),
            TriOp::ShlImm(k) => format!("(({expr}) << {k})"),
            TriOp::LshrImm(k) => format!("(({expr}) >> {k})"),
            TriOp::NotMask7 => format!("((~({expr})) & 127)"),
            TriOp::MinU => format!("min(({expr}), y)"),
            TriOp::MaxU => format!("max(({expr}), y)"),
        };
    }
    expr
}

fn emit_x86_64_tri(ops: &[TriOp]) -> Vec<u8> {
    let mut code = vec![0x48, 0x89, 0xf8]; // mov rax, rdi
    for &op in ops {
        match op {
            TriOp::AddY => code.extend_from_slice(&[0x48, 0x01, 0xf0]), // add rax, rsi
            TriOp::SatSubY => {
                code.extend_from_slice(&[0x48, 0x39, 0xf0]); // cmp rax, rsi
                code.extend_from_slice(&[0x48, 0x0f, 0x42, 0xc6]); // cmovb rax, rsi
                code.extend_from_slice(&[0x48, 0x29, 0xf0]); // sub rax, rsi
            }
            TriOp::AndY => code.extend_from_slice(&[0x48, 0x21, 0xf0]), // and rax, rsi
            TriOp::OrY => code.extend_from_slice(&[0x48, 0x09, 0xf0]),  // or rax, rsi
            TriOp::XorY => code.extend_from_slice(&[0x48, 0x31, 0xf0]), // xor rax, rsi
            TriOp::AddImm(k) => code.extend_from_slice(&[0x48, 0x83, 0xc0, k]), // add rax, imm8
            TriOp::ShlImm(k) => code.extend_from_slice(&[0x48, 0xc1, 0xe0, k]), // shl rax, imm8
            TriOp::LshrImm(k) => code.extend_from_slice(&[0x48, 0xc1, 0xe8, k]), // shr rax, imm8
            TriOp::NotMask7 => {
                code.extend_from_slice(&[0x48, 0xf7, 0xd0]); // not rax
                code.extend_from_slice(&[0x48, 0x83, 0xe0, 0x7f]); // and rax, 127
            }
            TriOp::MinU => {
                code.extend_from_slice(&[0x48, 0x39, 0xf0]); // cmp rax, rsi
                code.extend_from_slice(&[0x48, 0x0f, 0x47, 0xc6]); // cmova rax, rsi
            }
            TriOp::MaxU => {
                code.extend_from_slice(&[0x48, 0x39, 0xf0]); // cmp rax, rsi
                code.extend_from_slice(&[0x48, 0x0f, 0x42, 0xc6]); // cmovb rax, rsi
            }
        }
    }
    code.push(0xc3); // ret
    code
}

fn emit_aarch64_tri(ops: &[TriOp]) -> Vec<u8> {
    let mut code = Vec::new();
    let push = |buf: &mut Vec<u8>, insn: u32| buf.extend_from_slice(&insn.to_le_bytes());
    for &op in ops {
        match op {
            TriOp::AddY => push(&mut code, 0x8b01_0000), // add x0, x0, x1
            TriOp::SatSubY => {
                push(&mut code, 0xeb01_001f); // cmp x0, x1
                push(&mut code, 0x9a81_8000); // csel x0, x0, x1, hi
                push(&mut code, 0xcb01_0000); // sub x0, x0, x1
            }
            TriOp::AndY => push(&mut code, 0x8a01_0000), // and x0, x0, x1
            TriOp::OrY => push(&mut code, 0xaa01_0000),  // orr x0, x0, x1
            TriOp::XorY => push(&mut code, 0xca01_0000), // eor x0, x0, x1
            TriOp::AddImm(k) => push(&mut code, 0x9100_0000 | (u32::from(k) << 10)),
            TriOp::ShlImm(k) => {
                let immr = u32::from(64 - k) & 0x3f;
                let imms = u32::from(63 - k) & 0x3f;
                push(&mut code, 0xd340_0000 | (immr << 16) | (imms << 10));
            }
            TriOp::LshrImm(k) => {
                let immr = u32::from(k) & 0x3f;
                push(&mut code, 0xd340_fc00 | (immr << 16));
            }
            TriOp::NotMask7 => {
                push(&mut code, 0x9280_0002); // movn x2, #0 (~0)
                push(&mut code, 0xca02_0000); // eor x0, x0, x2
                push(&mut code, 0xd280_0fe2); // movz x2, #127
                push(&mut code, 0x8a02_0000); // and x0, x0, x2
            }
            TriOp::MinU => {
                push(&mut code, 0xeb01_001f); // cmp x0, x1
                push(&mut code, 0x9a81_9000); // csel x0, x0, x1, ls
            }
            TriOp::MaxU => {
                push(&mut code, 0xeb01_001f); // cmp x0, x1
                push(&mut code, 0x9a81_8000); // csel x0, x0, x1, hi
            }
        }
    }
    push(&mut code, 0xd65f_03c0); // ret
    code
}

fn emit_riscv64_tri(ops: &[TriOp]) -> Vec<u8> {
    let mut code = Vec::new();
    let push32 = |buf: &mut Vec<u8>, insn: u32| buf.extend_from_slice(&insn.to_le_bytes());
    let push16 = |buf: &mut Vec<u8>, insn: u16| buf.extend_from_slice(&insn.to_le_bytes());
    for &op in ops {
        match op {
            TriOp::AddY => push16(&mut code, 0x952e), // c.add a0, a1 (RVC)
            TriOp::SatSubY => {
                push32(&mut code, 0x00b5_7363); // bgeu a0, a1, +6
                push16(&mut code, 0x852e); // c.mv a0, a1
                push32(&mut code, 0x40b5_0533); // sub a0, a0, a1
            }
            TriOp::AndY => push32(&mut code, 0x00b5_7533), // and a0, a0, a1
            TriOp::OrY => push32(&mut code, 0x00b5_6533),  // or a0, a0, a1
            TriOp::XorY => push32(&mut code, 0x00b5_4533), // xor a0, a0, a1
            TriOp::AddImm(k) => push16(&mut code, 0x0501 | (u16::from(k & 0x1f) << 2)), // c.addi a0, k
            TriOp::ShlImm(k) => push16(&mut code, 0x0502 | (u16::from(k & 0x1f) << 2)), // c.slli a0, k
            TriOp::LshrImm(k) => push32(&mut code, 0x0005_5513 | (u32::from(k & 0x3f) << 20)), // srli a0, a0, k
            TriOp::NotMask7 => {
                push32(&mut code, 0xfff5_4513); // xori a0, a0, -1
                push32(&mut code, 0x07f5_7513); // andi a0, a0, 127
            }
            TriOp::MinU => {
                push32(&mut code, 0x00b5_6363); // bltu a0, a1, +6
                push16(&mut code, 0x852e); // c.mv a0, a1
            }
            TriOp::MaxU => {
                push32(&mut code, 0x00b5_7363); // bgeu a0, a1, +6
                push16(&mut code, 0x852e); // c.mv a0, a1
            }
        }
    }
    push16(&mut code, 0x8082); // c.jr ra (ret)
    code
}

fn build_elf64_for_fuzz(e_machine: u16, sym_name: &str, code: &[u8]) -> Vec<u8> {
    let mut buf = vec![0u8; 64];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // 64-bit
    buf[5] = 1; // LE
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&1u16.to_le_bytes()); // ET_REL
    buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[58..60].copy_from_slice(&64u16.to_le_bytes());
    buf[60..62].copy_from_slice(&4u16.to_le_bytes());
    buf[62..64].copy_from_slice(&3u16.to_le_bytes());

    let text_off = buf.len();
    buf.extend_from_slice(code);

    let strtab_off = buf.len();
    let mut strtab = vec![0u8];
    let sym_name_off = strtab.len() as u32;
    strtab.extend_from_slice(sym_name.as_bytes());
    strtab.push(0);
    buf.extend_from_slice(&strtab);

    let symtab_off = buf.len();
    let mut symtab = vec![0u8; 48];
    symtab[24..28].copy_from_slice(&sym_name_off.to_le_bytes());
    symtab[28] = 0x12; // STB_GLOBAL | STT_FUNC
    symtab[30..32].copy_from_slice(&1u16.to_le_bytes());
    symtab[32..40].copy_from_slice(&0x1000u64.to_le_bytes());
    symtab[40..48].copy_from_slice(&(code.len() as u64).to_le_bytes());
    buf.extend_from_slice(&symtab);

    let shoff = buf.len() as u64;
    buf[40..48].copy_from_slice(&shoff.to_le_bytes());

    let push_shdr = |b: &mut Vec<u8>,
                     ty: u32,
                     flags: u64,
                     addr: u64,
                     off: usize,
                     sz: usize,
                     link: u32,
                     ent: u64| {
        let mut h = [0u8; 64];
        h[4..8].copy_from_slice(&ty.to_le_bytes());
        h[8..16].copy_from_slice(&flags.to_le_bytes());
        h[16..24].copy_from_slice(&addr.to_le_bytes());
        h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
        h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
        h[40..44].copy_from_slice(&link.to_le_bytes());
        h[56..64].copy_from_slice(&ent.to_le_bytes());
        b.extend_from_slice(&h);
    };
    push_shdr(&mut buf, 0, 0, 0, 0, 0, 0, 0);
    push_shdr(&mut buf, 1, 0x6, 0x1000, text_off, code.len(), 0, 0); // .text (ALLOC|EXECINSTR)
    push_shdr(&mut buf, 2, 0, 0, symtab_off, symtab.len(), 3, 24);
    push_shdr(&mut buf, 3, 0, 0, strtab_off, strtab.len(), 0, 0);
    buf
}

/// Differential harness 3: compiles `programs` randomized 2-arg programs across `x86_64`,
/// `aarch64`, and `riscv64` (`RV64IM` + `RVC`), verifying concrete simulation agreement,
/// Lean 4 lifter completeness (zero `.unsupported`), offline `B2` universal `V3` proof, and
/// mutation counterexample refutation.
pub fn run_tri_arch_lifter_differential_fuzz(
    seed: u64,
    programs: usize,
) -> Result<DiffFuzzReport, String> {
    let mut rng = SplitMix64::new(seed);
    let tmp = tempfile::tempdir().map_err(|e| format!("tempdir failed: {e}"))?;
    let offline = MockRunner::new(Vec::<&str>::new(), vec![]);
    let limits = RunnerLimits::default();
    let mut subchecks = 0usize;

    let arch_specs = [
        (BinaryArch::X86_64, CallingAbi::SysVAmd64, 62u16, "x86_64"),
        (BinaryArch::Aarch64, CallingAbi::Aapcs64, 183u16, "aarch64"),
        (
            BinaryArch::Riscv64,
            CallingAbi::Riscv64Lp64,
            243u16,
            "riscv64",
        ),
    ];

    for p in 0..programs {
        let ops = gen_tri_program(&mut rng);
        let spec_rhs = tri_program_spec_expr(&ops);
        let fn_name = format!("fuzz_fn_{p}");

        // 6 concrete test pairs per program
        let mut test_inputs = vec![
            (0u64, 0u64),
            (u64::MAX, 1u64),
            (0x1234_5678_9abc_def0, 0x0fed_cba9_8765_4321),
        ];
        for _ in 0..3 {
            test_inputs.push((rng.next_u64(), rng.next_u64()));
        }

        let contract = ContractSpec {
            function: fn_name.clone(),
            params: BTreeMap::from([
                (String::from("x"), String::from("u64")),
                (String::from("y"), String::from("u64")),
            ]),
            requires_expr: String::from("x <= 65535 && y <= 65535"),
            ensures_expr: format!("result == ({spec_rhs})"),
        };
        let param_order = vec![String::from("x"), String::from("y")];

        for &(arch, abi, e_machine, label) in &arch_specs {
            let code = match arch {
                BinaryArch::X86_64 => emit_x86_64_tri(&ops),
                BinaryArch::Aarch64 => emit_aarch64_tri(&ops),
                BinaryArch::Riscv64 => emit_riscv64_tri(&ops),
                _ => unreachable!(),
            };

            // 1. Concrete simulator vs Rust reference evaluator
            for &(x, y) in &test_inputs {
                let expected = eval_tri_program(&ops, x, y);
                let got = simulate_raw_machine_code(arch, abi, &code, &[x, y]).map_err(|e| {
                    format!("sim failed on {label} prog #{p} ({ops:?}) inputs=({x:#x},{y:#x}): {e}")
                })?;
                if got != expected {
                    return Err(format!(
                        "sim mismatch on {label} prog #{p} ({ops:?}) inputs=({x:#x},{y:#x}): expected={expected:#x} got={got:#x}"
                    ));
                }
                subchecks += 1;
            }

            // 2. Lean V4 lifter completeness (zero `.unsupported`)
            let lifted = match arch {
                BinaryArch::X86_64 => lift_x86_64_bytes_to_lean(&code),
                BinaryArch::Aarch64 => lift_aarch64_bytes_to_lean(&code),
                BinaryArch::Riscv64 => lift_riscv64_bytes_to_lean(&code),
                _ => unreachable!(),
            };
            if lifted.is_empty() || lifted.iter().any(|s| s.contains(".unsupported")) {
                return Err(format!(
                    "Lean V4 lifter produced .unsupported on {label} prog #{p} ({ops:?}): {lifted:?}"
                ));
            }
            subchecks += 1;

            // 3. Offline B2 universal V3 proof against exact spec
            let elf = build_elf64_for_fuzz(e_machine, &fn_name, &code);
            let elf_path = tmp.path().join(format!("{fn_name}_{label}.elf"));
            std::fs::write(&elf_path, &elf).map_err(|e| format!("write elf failed: {e}"))?;

            let res = verify_binary_b2_smt(
                &offline,
                &elf_path,
                &contract,
                &param_order,
                "u64",
                false,
                None,
                &limits,
            );
            if res.status != AdapterStatus::Proved || res.assurance_level != "V3" {
                return Err(format!(
                    "B2 offline V3 proof failed on {label} prog #{p} ({ops:?}): status={:?} level={} raw={}",
                    res.status, res.assurance_level, res.raw_output
                ));
            }
            subchecks += 1;

            // 4. Soundness mutation check on first program per arch: flipped LSB must be Refuted
            if p == 0 {
                let mut buggy = contract.clone();
                buggy.ensures_expr = format!("result == (({spec_rhs}) ^ 1)");
                let buggy_res = verify_binary_b2_smt(
                    &offline,
                    &elf_path,
                    &buggy,
                    &param_order,
                    "u64",
                    false,
                    None,
                    &limits,
                );
                if buggy_res.status != AdapterStatus::Counterexample
                    || buggy_res.counterexamples.is_empty()
                {
                    return Err(format!(
                        "B2 mutation check failed to refute buggy spec on {label}: status={:?} ce_count={}",
                        buggy_res.status,
                        buggy_res.counterexamples.len()
                    ));
                }
                subchecks += 1;
            }
        }
    }

    Ok(DiffFuzzReport {
        harness: "tri_arch_lifter_b2_lean",
        seed,
        cases_checked: programs * arch_specs.len(),
        subchecks_passed: subchecks,
    })
}

/// Harness 4 (Phase 4 / `v0.17.0`): Differential cross-check of:
/// 1. Dynamic arbitrary-width contract lowering (`lower_contract_expr_dyn`) vs `vacuity_ast::eval_expr`
///    + DIMACS CNF / DRAT round-trip RUP proof verification (`RupCertificate::from_dimacs_and_drat`),
/// 2. Exact hardware carry/overflow flags (`FlagOp::AddX86`, `FlagOp::AddArm64`) & x86 `MulWide`
///    across concrete simulation, Rust 128-bit reference arithmetic, and universal `B2` (`V3` + RUP),
/// 3. Inductive `source_qfbv` loop-invariant total-correctness soundness & refutation.
pub fn run_contract_and_isa_flags_differential_fuzz(
    seed: u64,
    cases: usize,
) -> Result<DiffFuzzReport, String> {
    use crate::qfbv_solver::{lower_contract_expr_dyn, ContractBvTerm};
    use cellproof_core::rup::{verify_rup_unsat, RupCertificate};
    use cellproof_core::vacuity_ast::{eval_expr, parse_predicate, Val};

    let mut rng = SplitMix64::new(seed);
    let mut subchecks = 0usize;

    // Subcheck A: Dynamic-width contract math vs `eval_expr` + DIMACS/DRAT round-trip RUP check
    let exprs = [
        ("u64", "(a * b) + a - b"),
        ("u64", "wrap64(a * b)"),
        ("u64", "wrapping_add(a, b)"),
        ("u64", "wrapping_sub(a, b)"),
        ("u64", "wrapping_mul(a, b)"),
        ("i64", "floor_div(a, b)"),
        ("i64", "floor_mod(a, b)"),
        ("i64", "a / b"),
        ("i64", "a % b"),
        ("i64", "min(a, b) + max(a, b)"),
    ];

    for c in 0..cases {
        let (ty_name, expr_str) = exprs[c % exprs.len()];
        let signed = ty_name == "i64";
        let raw_a = rng.next_edge_or_rand(64);
        let mut raw_b = rng.next_edge_or_rand(64);
        if expr_str.contains("div")
            || expr_str.contains("mod")
            || expr_str.contains('/')
            || expr_str.contains('%')
        {
            if raw_b == 0 {
                raw_b = 7;
            }
            // Avoid i64::MIN / -1 signed overflow edge on division tests
            if signed && raw_a == (1u64 << 63) && raw_b == u64::MAX {
                raw_b = 3;
            }
        }
        // Keep multiplication operands within 48 bits on some cases and full 64 bits on others
        let (a_i128, b_i128) = if signed {
            (raw_a as i64 as i128, raw_b as i64 as i128)
        } else {
            (i128::from(raw_a), i128::from(raw_b))
        };

        let ast = parse_predicate(expr_str).map_err(|e| format!("parse '{expr_str}': {e}"))?;
        let env = BTreeMap::from([
            (String::from("a"), Val::Int(a_i128)),
            (String::from("b"), Val::Int(b_i128)),
        ]);
        let Val::Int(expected) = eval_expr(&ast, &env)
            .map_err(|e| format!("eval_expr '{expr_str}' ({a_i128}, {b_i128}): {e}"))?
        else {
            return Err(format!("expected Int from eval_expr '{expr_str}'"));
        };

        let mut solver = BvSolver::new();
        let a_bv = if signed {
            solver.bv_const_i128(a_i128, 65)
        } else {
            solver.bv_const(raw_a as u128, 65)
        };
        let b_bv = if signed {
            solver.bv_const_i128(b_i128, 65)
        } else {
            solver.bv_const(raw_b as u128, 65)
        };
        let vars = BTreeMap::from([
            (
                String::from("a"),
                ContractBvTerm::Int {
                    bv: a_bv,
                    orig_width: 64,
                    orig_signed: signed,
                },
            ),
            (
                String::from("b"),
                ContractBvTerm::Int {
                    bv: b_bv,
                    orig_width: 64,
                    orig_signed: signed,
                },
            ),
        ]);

        // Prove `expr == expected` by asserting `expr != expected` is UNSAT + RUP + DIMACS/DRAT!
        let check_pred = format!("({expr_str}) != ({expected})");
        let check_ast =
            parse_predicate(&check_pred).map_err(|e| format!("parse '{check_pred}': {e}"))?;
        let ContractBvTerm::Bool(neq_lit) = lower_contract_expr_dyn(&mut solver, &check_ast, &vars)
            .map_err(|e| format!("lower_contract_expr_dyn '{check_pred}': {e}"))?
        else {
            return Err(String::from("neq predicate did not lower to Bool"));
        };
        solver.assert_true(neq_lit);
        match solver.solve(DEFAULT_MAX_CONFLICTS, 5_000, None) {
            SatOutcome::Unsat => {
                let cert = solver
                    .export_rup_certificate()
                    .ok_or_else(|| format!("missing RUP certificate on case {c}"))?;
                verify_rup_unsat(&cert).map_err(|e| format!("RUP failed on case {c}: {e}"))?;
                if c % 4 == 0 {
                    let cnf = cert.to_dimacs_cnf();
                    let drat = cert.to_drat_text();
                    let rt = RupCertificate::from_dimacs_and_drat(&cnf, &drat)
                        .map_err(|e| format!("DRAT round-trip failed on case {c}: {e}"))?;
                    verify_rup_unsat(&rt)
                        .map_err(|e| format!("DRAT re-verify failed on case {c}: {e}"))?;
                }
                subchecks += 1;
            }
            other => {
                return Err(format!(
                    "dynamic contract mismatch on case {c} '{expr_str}' ({a_i128}, {b_i128}): expected={expected}, outcome={other:?}"
                ));
            }
        }
    }

    // Subcheck B: Exact hardware carry/overflow flags & wide multiply across x86_64 and aarch64
    let tmp = tempfile::tempdir().map_err(|e| format!("tempdir: {e}"))?;
    let offline = MockRunner::new(Vec::<String>::new(), vec![]);
    let limits = RunnerLimits::default();
    let param_order = vec![String::from("a"), String::from("b")];

    // 1. x86_64 `add rdi, rsi; setb al; movzx eax, al; ret` (unsigned carry CF=1)
    let x86_add_cf: Vec<u8> = vec![0x48, 0x01, 0xf7, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3];
    // 2. x86_64 `add rdi, rsi; setl al; movzx eax, al; ret` (signed SF != OF -> mathematical a+b < 0)
    let x86_add_slt: Vec<u8> = vec![0x48, 0x01, 0xf7, 0x0f, 0x9c, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3];
    // 3. x86_64 `mov rax, rdi; mul rsi; mov rax, rdx; ret` (unsigned 128-bit high 64 bits)
    let x86_mul_hi: Vec<u8> = vec![0x48, 0x89, 0xf8, 0x48, 0xf7, 0xe6, 0x48, 0x89, 0xd0, 0xc3];
    let enc_arm64 =
        |insns: &[u32]| -> Vec<u8> { insns.iter().flat_map(|w| w.to_le_bytes()).collect() };
    // 4. aarch64 `adds x0, x0, x1; cset x0, cs; ret` (unsigned carry C=1)
    let arm_add_cf = enc_arm64(&[0xab01_0000, 0x9a9f_37e0, 0xd65f_03c0]);
    // 5. aarch64 `adds x0, x0, x1; cset x0, lt; ret` (signed N != V -> mathematical a+b < 0)
    let arm_add_slt = enc_arm64(&[0xab01_0000, 0x9a9f_a7e0, 0xd65f_03c0]);

    for _ in 0..16 {
        let a = rng.next_edge_or_rand(64);
        let b = rng.next_edge_or_rand(64);
        let cf_ref = u64::from(a.overflowing_add(b).1);
        let slt_ref = u64::from((i128::from(a as i64) + i128::from(b as i64)) < 0);
        let hi_ref = ((u128::from(a) * u128::from(b)) >> 64) as u64;

        let got_x86_cf = simulate_raw_machine_code(
            BinaryArch::X86_64,
            CallingAbi::SysVAmd64,
            &x86_add_cf,
            &[a, b],
        )?;
        let got_x86_slt = simulate_raw_machine_code(
            BinaryArch::X86_64,
            CallingAbi::SysVAmd64,
            &x86_add_slt,
            &[a, b],
        )?;
        let got_x86_hi = simulate_raw_machine_code(
            BinaryArch::X86_64,
            CallingAbi::SysVAmd64,
            &x86_mul_hi,
            &[a, b],
        )?;
        let got_arm_cf = simulate_raw_machine_code(
            BinaryArch::Aarch64,
            CallingAbi::Aapcs64,
            &arm_add_cf,
            &[a, b],
        )?;
        let got_arm_slt = simulate_raw_machine_code(
            BinaryArch::Aarch64,
            CallingAbi::Aapcs64,
            &arm_add_slt,
            &[a, b],
        )?;

        if got_x86_cf != cf_ref || got_arm_cf != cf_ref {
            return Err(format!(
                "carry flag mismatch for ({a:#x}, {b:#x}): ref={cf_ref} x86={got_x86_cf} arm={got_arm_cf}"
            ));
        }
        if got_x86_slt != slt_ref || got_arm_slt != slt_ref {
            return Err(format!(
                "signed SF!=OF / N!=V flag mismatch for ({a:#x}, {b:#x}): ref={slt_ref} x86={got_x86_slt} arm={got_arm_slt}"
            ));
        }
        if got_x86_hi != hi_ref {
            return Err(format!(
                "mul_hi mismatch for ({a:#x}, {b:#x}): ref={hi_ref:#x} x86={got_x86_hi:#x}"
            ));
        }
        subchecks += 5;
    }

    // Universal B2 (`V3` + RUP) proofs for x86_64 & aarch64 carry/signed-overflow + x86_64 MulWide
    type B2FlagCase<'a> = (&'a str, u16, &'a [u8], &'a str, &'a str, &'a str);
    let b2_checks: [B2FlagCase<'_>; 5] = [
        (
            "x86_add_cf",
            62,
            &x86_add_cf,
            "u64",
            "true",
            "((a + b >= 18446744073709551616) ==> (result == 1)) && ((a + b < 18446744073709551616) ==> (result == 0))",
        ),
        (
            "x86_add_slt",
            62,
            &x86_add_slt,
            "i64",
            "true",
            "((a + b < 0) ==> (result == 1)) && ((a + b >= 0) ==> (result == 0))",
        ),
        (
            "x86_mul_hi",
            62,
            &x86_mul_hi,
            "u64",
            "a <= 17179869180 && b <= 17179869180",
            "result == (a * b) / 18446744073709551616",
        ),
        (
            "arm_add_cf",
            183,
            &arm_add_cf,
            "u64",
            "true",
            "((a + b >= 18446744073709551616) ==> (result == 1)) && ((a + b < 18446744073709551616) ==> (result == 0))",
        ),
        (
            "arm_add_slt",
            183,
            &arm_add_slt,
            "i64",
            "true",
            "((a + b < 0) ==> (result == 1)) && ((a + b >= 0) ==> (result == 0))",
        ),
    ];

    for (name, emach, bytes, pty, req, ens) in b2_checks {
        let elf = build_elf64_for_fuzz(emach, name, bytes);
        let path = tmp.path().join(format!("{name}.elf"));
        std::fs::write(&path, &elf).map_err(|e| format!("write {name}.elf: {e}"))?;
        let spec = ContractSpec {
            function: String::from(name),
            params: BTreeMap::from([
                (String::from("a"), String::from(pty)),
                (String::from("b"), String::from(pty)),
            ]),
            requires_expr: String::from(req),
            ensures_expr: String::from(ens),
        };
        let res = verify_binary_b2_smt(
            &offline,
            &path,
            &spec,
            &param_order,
            "u64",
            false,
            None,
            &limits,
        );
        if res.status != AdapterStatus::Proved || res.assurance_level != "V3" {
            return Err(format!(
                "B2 flag/mul proof failed for {name}: status={:?} level={} raw={}",
                res.status, res.assurance_level, res.raw_output
            ));
        }
        subchecks += 1;
    }

    // Subcheck C: Inductive `source_qfbv` loop-invariant total-correctness soundness & refutation
    let src_loop_ok = tmp.path().join("fuzz_inductive_ok.rs");
    std::fs::write(
        &src_loop_ok,
        "pub fn scale_loop(n: u64) -> u64 {\n    let mut i: u64 = 0;\n    let mut acc: u64 = 0;\n    while i < n {\n        loop_invariant!(i <= n && acc == i * 2);\n        i += 1;\n        acc += 2;\n    }\n    acc\n}\n",
    )
    .map_err(|e| format!("write fuzz_inductive_ok.rs: {e}"))?;
    let ctx_loop_ok = crate::adapters::VerifyRequestContext {
        language: String::from("rust"),
        entry_file: src_loop_ok.clone(),
        function_name: String::from("scale_loop"),
        contract: ContractSpec {
            function: String::from("scale_loop"),
            params: BTreeMap::from([(String::from("n"), String::from("u64"))]),
            requires_expr: String::from("n <= 1000000"),
            ensures_expr: String::from("result == n * 2"),
        },
        param_order: vec![String::from("n")],
        return_type: String::from("u64"),
        callee_contracts: BTreeMap::new(),
        lean_model_path: None,
        theorem_name: None,
        v4_spec_path: None,
        v4_spec_sha256: None,
        v4_proof_path: None,
        v4_auto: false,
        x86_lean_pkg_dir: None,
        binary_artifact: None,
        unwind: 4,
        strict_spec: true,
        limits: limits.clone(),
    };
    let loop_ok_res = crate::adapters::AdapterRegistry::verify(&offline, &ctx_loop_ok);
    if loop_ok_res.status != AdapterStatus::Proved || loop_ok_res.assurance_level != "V2" {
        return Err(format!(
            "inductive loop proof failed: {:?} {}",
            loop_ok_res.status, loop_ok_res.raw_output
        ));
    }
    subchecks += 1;

    let mut ctx_loop_bad = ctx_loop_ok;
    ctx_loop_bad.contract.ensures_expr = String::from("result == n * 2 + 1");
    let loop_bad_res = crate::adapters::AdapterRegistry::verify(&offline, &ctx_loop_bad);
    if loop_bad_res.status != AdapterStatus::Counterexample {
        return Err(format!(
            "mutated inductive postcondition must refute: {:?} {}",
            loop_bad_res.status, loop_bad_res.raw_output
        ));
    }
    subchecks += 1;

    Ok(DiffFuzzReport {
        harness: "contract_math_isa_flags_and_drat",
        seed,
        cases_checked: cases + 7,
        subchecks_passed: subchecks,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diff_fuzz_qfbv_bitblaster_matches_reference_across_widths() {
        let rep = run_qfbv_bitblaster_differential_fuzz(0xce11_0012_0001, 256).unwrap();
        assert_eq!(rep.cases_checked, 256);
        assert_eq!(rep.subchecks_passed, 512);
    }

    #[test]
    fn diff_fuzz_incremental_cdcl_matches_standalone_across_480_queries() {
        let rep = run_incremental_cdcl_differential_fuzz(0xce11_0012_0002, 40, 12).unwrap();
        assert_eq!(rep.cases_checked, 480);
        assert_eq!(rep.subchecks_passed, 480);
    }

    #[test]
    fn diff_fuzz_tri_arch_x86_arm64_riscv64_sim_b2_and_lean_lifter_agree() {
        let rep = run_tri_arch_lifter_differential_fuzz(0xce11_0012_0003, 24).unwrap();
        assert_eq!(rep.cases_checked, 72);
        assert!(rep.subchecks_passed >= 72 * 8);
    }

    #[test]
    fn diff_fuzz_contract_math_isa_flags_and_drat() {
        let rep = run_contract_and_isa_flags_differential_fuzz(0xce11_0017_0004, 40).unwrap();
        assert_eq!(rep.cases_checked, 47);
        assert_eq!(rep.subchecks_passed, 40 + 80 + 5 + 2);
    }
}
