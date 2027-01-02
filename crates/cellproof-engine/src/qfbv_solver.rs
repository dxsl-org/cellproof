// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure Safe-Rust (`#![forbid(unsafe_code)]`, 0 external C/C++ deps) `QF_BV` Bit-Blaster
//! + CDCL SAT Solver (`cellproof-qfbv-cdcl`).
//!
//! Enables complete mathematical 64-bit bitvector verification (`V3` `binary_equiv`),
//! non-vacuity checking, and `WeakSpec` mutation sanity checks completely offline without
//! requiring an external `z3` binary (ideal for CellOS Tier-2, Windows, and macOS).

use std::collections::{BTreeMap, HashMap};
use std::time::{Duration, Instant};

use cellproof_core::rup::{verify_rup_unsat, RupCertificate, RupError, RupVerifySummary};
use cellproof_core::vacuity_ast::{
    check_weak_spec_ast, eval_expr, expand_composite_params, expand_named_type, parse_predicate,
    type_bounds, BinaryOp, ContractSpec, Expr, UnaryOp, VacuityResult, Val,
};

use crate::mutation_sanity::WeakSpecVerdict;
use crate::runner::{CancelToken, RunnerLimits};

/// Pinned true literal (variable 1 is asserted true as a unit clause).
pub const LIT_TRUE: i32 = 1;
/// Pinned false literal (`-LIT_TRUE`).
pub const LIT_FALSE: i32 = -1;

/// Default conflict limit before returning `SatOutcome::Unknown`.
pub const DEFAULT_MAX_CONFLICTS: usize = 40_000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SatOutcome {
    Sat(Vec<bool>),
    Unsat,
    Unknown(String),
}

// ---------------------------------------------------------------------------
// Part 1: Pure Safe-Rust CDCL SAT Solver (2-Watched Literals, 1-UIP, VSIDS, Luby)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Lit(u32);

impl Lit {
    #[inline]
    fn from_signed(s: i32) -> Self {
        let var = s.unsigned_abs().saturating_sub(1);
        let sign = u32::from(s < 0);
        Self((var << 1) | sign)
    }

    #[inline]
    fn from_var(var: usize, neg: bool) -> Self {
        Self(((var as u32) << 1) | u32::from(neg))
    }

    #[inline]
    fn var(self) -> usize {
        (self.0 >> 1) as usize
    }

    #[inline]
    fn is_neg(self) -> bool {
        (self.0 & 1) != 0
    }

    #[inline]
    fn not(self) -> Self {
        Self(self.0 ^ 1)
    }

    #[inline]
    fn idx(self) -> usize {
        self.0 as usize
    }

    #[inline]
    fn to_signed(self) -> i32 {
        let capped = self.var().min((i32::MAX as usize) - 1);
        let v = (capped + 1) as i32;
        if self.is_neg() {
            -v
        } else {
            v
        }
    }
}

#[derive(Clone)]
struct Clause {
    lits: Vec<Lit>,
    learnt: bool,
    lbd: u32,
    activity: f64,
    deleted: bool,
}

struct VsidsHeap {
    heap: Vec<usize>,
    pos: Vec<usize>,
    activity: Vec<f64>,
}

const NOT_IN_HEAP: usize = usize::MAX;

impl VsidsHeap {
    fn new() -> Self {
        Self {
            heap: Vec::new(),
            pos: Vec::new(),
            activity: Vec::new(),
        }
    }

    fn ensure_var(&mut self, v: usize) {
        if v >= self.pos.len() {
            let old = self.pos.len();
            self.pos.resize(v + 1, NOT_IN_HEAP);
            self.activity.resize(v + 1, 0.0);
            for nv in old..=v {
                self.insert(nv);
            }
        }
    }

    #[inline]
    fn higher(&self, a: usize, b: usize) -> bool {
        self.activity[a] > self.activity[b] || (self.activity[a] == self.activity[b] && a < b)
    }

    fn sift_up(&mut self, mut i: usize) {
        let v = self.heap[i];
        while i > 0 {
            let p = (i - 1) >> 1;
            let pv = self.heap[p];
            if self.higher(v, pv) {
                self.heap[i] = pv;
                self.pos[pv] = i;
                i = p;
            } else {
                break;
            }
        }
        self.heap[i] = v;
        self.pos[v] = i;
    }

    fn sift_down(&mut self, mut i: usize) {
        let n = self.heap.len();
        let v = self.heap[i];
        loop {
            let left = (i << 1) + 1;
            if left >= n {
                break;
            }
            let right = left + 1;
            let best = if right < n && self.higher(self.heap[right], self.heap[left]) {
                right
            } else {
                left
            };
            let bv = self.heap[best];
            if self.higher(bv, v) {
                self.heap[i] = bv;
                self.pos[bv] = i;
                i = best;
            } else {
                break;
            }
        }
        self.heap[i] = v;
        self.pos[v] = i;
    }

    fn insert(&mut self, v: usize) {
        if self.pos[v] == NOT_IN_HEAP {
            let idx = self.heap.len();
            self.heap.push(v);
            self.pos[v] = idx;
            self.sift_up(idx);
        }
    }

    fn bump(&mut self, v: usize, inc: f64) -> bool {
        self.activity[v] += inc;
        if self.pos[v] != NOT_IN_HEAP {
            self.sift_up(self.pos[v]);
        }
        self.activity[v] > 1e100
    }

    fn rescale(&mut self) {
        for a in &mut self.activity {
            *a *= 1e-100;
        }
    }

    fn pop_max(&mut self) -> Option<usize> {
        let top = *self.heap.first()?;
        let last = self.heap.pop().unwrap();
        self.pos[top] = NOT_IN_HEAP;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last] = 0;
            self.sift_down(0);
        }
        Some(top)
    }
}

fn luby(mut i: u32) -> u32 {
    let mut size = 1u32;
    let mut seq = 0u32;
    while size < i + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    while size - 1 != i {
        size = (size - 1) >> 1;
        seq -= 1;
        i %= size;
    }
    1u32 << seq
}

pub struct CdclSolver {
    num_vars: usize,
    clauses: Vec<Clause>,
    watches: Vec<Vec<usize>>,
    assigns: Vec<Option<bool>>,
    saved_phase: Vec<bool>,
    level: Vec<u32>,
    reason: Vec<Option<usize>>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    order: VsidsHeap,
    var_inc: f64,
    cla_inc: f64,
    unsat: bool,
    seen: Vec<bool>,
    lbd_mark: Vec<u32>,
    lbd_stamp: u32,
    orig_clauses: Vec<Vec<i32>>,
    proof_log: Vec<Vec<i32>>,
    last_assumptions: Vec<i32>,
    last_was_unsat: bool,
}

impl CdclSolver {
    pub fn new() -> Self {
        let mut s = Self {
            num_vars: 0,
            clauses: Vec::new(),
            watches: Vec::new(),
            assigns: Vec::new(),
            saved_phase: Vec::new(),
            level: Vec::new(),
            reason: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            qhead: 0,
            order: VsidsHeap::new(),
            var_inc: 1.0,
            cla_inc: 1.0,
            unsat: false,
            seen: Vec::new(),
            lbd_mark: Vec::new(),
            lbd_stamp: 0,
            orig_clauses: Vec::new(),
            proof_log: Vec::new(),
            last_assumptions: Vec::new(),
            last_was_unsat: false,
        };
        // Variable 1 is pinned true (`LIT_TRUE = 1`, `LIT_FALSE = -1`).
        let v1 = s.new_var();
        debug_assert_eq!(v1, LIT_TRUE);
        s.add_clause(&[LIT_TRUE]);
        s
    }

    pub fn new_var(&mut self) -> i32 {
        let v = self.num_vars;
        self.num_vars += 1;
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.assigns.push(None);
        self.saved_phase.push(false);
        self.level.push(0);
        self.reason.push(None);
        self.seen.push(false);
        self.lbd_mark.push(0);
        self.order.ensure_var(v);
        (v + 1) as i32
    }

    #[inline]
    fn decision_level(&self) -> u32 {
        self.trail_lim.len() as u32
    }

    #[inline]
    fn lit_val(&self, lit: Lit) -> Option<bool> {
        self.assigns[lit.var()].map(|v| v ^ lit.is_neg())
    }

    fn enqueue(&mut self, lit: Lit, reason: Option<usize>) -> bool {
        let v = lit.var();
        let val = !lit.is_neg();
        if let Some(existing) = self.assigns[v] {
            return existing == val;
        }
        self.assigns[v] = Some(val);
        self.saved_phase[v] = val;
        self.level[v] = self.decision_level();
        self.reason[v] = reason;
        self.trail.push(lit);
        true
    }

    pub fn add_clause(&mut self, raw_lits: &[i32]) {
        if self.decision_level() > 0 {
            self.cancel_until(0);
        }
        if self.unsat {
            return;
        }
        // Record canonical deduplicated non-tautology original clause BEFORE level-0 simplification
        // so the independent RUP checker sees the exact raw CNF submitted by the caller.
        let mut clean_raw: Vec<i32> = Vec::with_capacity(raw_lits.len());
        for &s in raw_lits {
            debug_assert!(s != 0);
            let var_idx = (s.unsigned_abs() - 1) as usize;
            while self.num_vars <= var_idx {
                self.new_var();
            }
            if clean_raw.contains(&-s) {
                return; // Tautology.
            }
            if !clean_raw.contains(&s) {
                clean_raw.push(s);
            }
        }
        self.orig_clauses.push(clean_raw.clone());

        let mut lits = Vec::with_capacity(clean_raw.len());
        for s in clean_raw {
            let lit = Lit::from_signed(s);
            if let Some(v) = self.lit_val(lit) {
                if v {
                    return; // Already satisfied at decision level 0.
                }
                continue; // Falsified at decision level 0.
            }
            lits.push(lit);
        }
        match lits.len() {
            0 => {
                self.unsat = true;
            }
            1 => {
                if !self.enqueue(lits[0], None) {
                    self.unsat = true;
                }
            }
            _ => {
                let cid = self.clauses.len();
                let w0 = lits[0].idx();
                let w1 = lits[1].idx();
                self.clauses.push(Clause {
                    lits,
                    learnt: false,
                    lbd: 0,
                    activity: 0.0,
                    deleted: false,
                });
                self.watches[w0].push(cid);
                self.watches[w1].push(cid);
            }
        }
    }

    fn propagate(&mut self) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let false_lit = p.not();
            let false_idx = false_lit.idx();
            let ws = std::mem::take(&mut self.watches[false_idx]);
            let mut keep = Vec::with_capacity(ws.len());
            let mut confl = None;

            for (i, &cid) in ws.iter().enumerate() {
                if self.clauses[cid].deleted {
                    continue;
                }
                if self.clauses[cid].lits[0] == false_lit {
                    self.clauses[cid].lits.swap(0, 1);
                }
                let first = self.clauses[cid].lits[0];
                if self.lit_val(first) == Some(true) {
                    keep.push(cid);
                    continue;
                }

                let mut found_watch = false;
                let clen = self.clauses[cid].lits.len();
                for k in 2..clen {
                    let cand = self.clauses[cid].lits[k];
                    if self.lit_val(cand) != Some(false) {
                        self.clauses[cid].lits.swap(1, k);
                        self.watches[cand.idx()].push(cid);
                        found_watch = true;
                        break;
                    }
                }
                if found_watch {
                    continue;
                }

                keep.push(cid);
                if self.lit_val(first) == Some(false) {
                    keep.extend_from_slice(&ws[i + 1..]);
                    confl = Some(cid);
                    break;
                }
                self.enqueue(first, Some(cid));
            }
            if !self.watches[false_idx].is_empty() {
                keep.extend_from_slice(&self.watches[false_idx]);
            }
            self.watches[false_idx] = keep;
            if confl.is_some() {
                self.qhead = self.trail.len();
                return confl;
            }
        }
        None
    }

    fn bump_var(&mut self, v: usize) {
        if self.order.bump(v, self.var_inc) {
            self.order.rescale();
            self.var_inc *= 1e-100;
        }
    }

    fn bump_clause(&mut self, cid: usize) {
        if self.clauses[cid].learnt {
            self.clauses[cid].activity += self.cla_inc;
            if self.clauses[cid].activity > 1e20 {
                for c in &mut self.clauses {
                    if c.learnt {
                        c.activity *= 1e-20;
                    }
                }
                self.cla_inc *= 1e-20;
            }
        }
    }

    fn compute_lbd(&mut self, lits: &[Lit]) -> u32 {
        self.lbd_stamp = self.lbd_stamp.wrapping_add(1);
        if self.lbd_stamp == 0 {
            self.lbd_mark.fill(0);
            self.lbd_stamp = 1;
        }
        let stamp = self.lbd_stamp;
        let mut count = 0u32;
        for &l in lits {
            let lv = self.level[l.var()] as usize;
            if lv >= self.lbd_mark.len() {
                self.lbd_mark.resize(lv + 1, 0);
            }
            if self.lbd_mark[lv] != stamp {
                self.lbd_mark[lv] = stamp;
                count += 1;
            }
        }
        count
    }

    fn analyze_conflict(&mut self, mut confl_cid: usize) -> (Vec<Lit>, u32, u32) {
        let cur_level = self.decision_level();
        let mut learnt = vec![Lit(0)];
        let mut seen_vars = Vec::new();
        let mut path_c = 0u32;
        let mut skip_first = false;
        let mut index = self.trail.len();

        let uip_lit = loop {
            self.bump_clause(confl_cid);
            let start = usize::from(skip_first);
            let clen = self.clauses[confl_cid].lits.len();
            for j in start..clen {
                let q = self.clauses[confl_cid].lits[j];
                let v = q.var();
                if !self.seen[v] && self.level[v] > 0 {
                    self.seen[v] = true;
                    seen_vars.push(v);
                    self.bump_var(v);
                    if self.level[v] >= cur_level {
                        path_c += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }

            let p = loop {
                index -= 1;
                let cand = self.trail[index];
                if self.seen[cand.var()] {
                    break cand;
                }
            };
            let pv = p.var();
            self.seen[pv] = false;
            path_c -= 1;
            if path_c == 0 {
                break p.not();
            }
            confl_cid = self.reason[pv].expect("non-decision literal must have reason clause");
            skip_first = true;
        };

        learnt[0] = uip_lit;
        for v in seen_vars {
            self.seen[v] = false;
        }

        let bt_level = if learnt.len() == 1 {
            0
        } else {
            let mut max_i = 1usize;
            let mut max_lv = self.level[learnt[1].var()];
            for (i, &l) in learnt.iter().enumerate().skip(2) {
                let lv = self.level[l.var()];
                if lv > max_lv {
                    max_lv = lv;
                    max_i = i;
                }
            }
            learnt.swap(1, max_i);
            max_lv
        };

        let lbd = self.compute_lbd(&learnt);
        (learnt, bt_level, lbd)
    }

    fn cancel_until(&mut self, target_level: u32) {
        if self.decision_level() <= target_level {
            return;
        }
        let cut = self.trail_lim[target_level as usize];
        while self.trail.len() > cut {
            let lit = self.trail.pop().unwrap();
            let v = lit.var();
            self.assigns[v] = None;
            self.reason[v] = None;
            self.order.insert(v);
        }
        self.trail_lim.truncate(target_level as usize);
        self.qhead = self.trail.len();
    }

    fn reduce_db(&mut self) {
        let mut locked = vec![false; self.clauses.len()];
        for &r in &self.reason {
            if let Some(cid) = r {
                if cid < locked.len() {
                    locked[cid] = true;
                }
            }
        }
        let mut candidates: Vec<usize> = self
            .clauses
            .iter()
            .enumerate()
            .filter(|&(cid, c)| c.learnt && !c.deleted && c.lbd > 2 && !locked[cid])
            .map(|(cid, _)| cid)
            .collect();
        candidates.sort_by(|&a, &b| {
            self.clauses[a]
                .activity
                .partial_cmp(&self.clauses[b].activity)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        let remove_count = candidates.len() / 2;
        for &cid in candidates.iter().take(remove_count) {
            self.clauses[cid].deleted = true;
        }
        for w in &mut self.watches {
            w.retain(|&cid| !self.clauses[cid].deleted);
        }
    }

    fn pick_branch_lit(&mut self) -> Option<Lit> {
        while let Some(v) = self.order.pop_max() {
            if self.assigns[v].is_none() {
                let phase = self.saved_phase[v];
                return Some(Lit::from_var(v, !phase));
            }
        }
        None
    }

    pub fn solve(
        &mut self,
        max_conflicts: usize,
        timeout_ms: u32,
        cancel: Option<&CancelToken>,
    ) -> SatOutcome {
        self.solve_with_assumptions(&[], max_conflicts, timeout_ms, cancel)
    }

    /// Incremental CDCL solving under temporary `assumptions` (signed 1-based literals).
    ///
    /// Preserves learnt conflict clauses, variable activities, and saved phases across calls
    /// while leaving the solver cleanly reset at decision level 0 on every exit. Never marks
    /// the base formula permanently `unsat` when a conflict depends on an assumption.
    pub fn solve_with_assumptions(
        &mut self,
        assumptions: &[i32],
        max_conflicts: usize,
        timeout_ms: u32,
        cancel: Option<&CancelToken>,
    ) -> SatOutcome {
        self.cancel_until(0);
        self.last_assumptions = assumptions.to_vec();
        self.last_was_unsat = false;
        if self.unsat {
            self.last_was_unsat = true;
            return SatOutcome::Unsat;
        }
        if self.propagate().is_some() {
            self.unsat = true;
            self.last_was_unsat = true;
            return SatOutcome::Unsat;
        }

        let mut assumps: Vec<Lit> = Vec::with_capacity(assumptions.len());
        for &s in assumptions {
            debug_assert!(s != 0);
            let var_idx = (s.unsigned_abs() - 1) as usize;
            while self.num_vars <= var_idx {
                self.new_var();
            }
            let lit = Lit::from_signed(s);
            match self.lit_val(lit) {
                Some(false) => {
                    self.last_was_unsat = true;
                    return SatOutcome::Unsat;
                }
                Some(true) => continue,
                None => {
                    if assumps.contains(&lit.not()) {
                        self.last_was_unsat = true;
                        return SatOutcome::Unsat;
                    }
                    if !assumps.contains(&lit) {
                        assumps.push(lit);
                    }
                }
            }
        }
        let num_assumps = assumps.len() as u32;

        let start = Instant::now();
        let deadline = Duration::from_millis(u64::from(timeout_ms.max(100)));
        let mut conflicts = 0usize;
        let mut restart_idx = 0u32;
        let mut next_restart = (luby(restart_idx) as usize) * 100;
        let mut next_reduce = 2_000usize;

        loop {
            if let Some(confl_cid) = self.propagate() {
                conflicts += 1;
                if self.decision_level() == 0 {
                    self.unsat = true;
                    self.last_was_unsat = true;
                    return SatOutcome::Unsat;
                }
                if conflicts >= max_conflicts {
                    self.cancel_until(0);
                    return SatOutcome::Unknown(format!(
                        "conflict budget ({max_conflicts}) reached"
                    ));
                }
                if (conflicts & 0x7f) == 0 {
                    if cancel.is_some_and(CancelToken::is_cancelled) {
                        self.cancel_until(0);
                        return SatOutcome::Unknown(String::from("cancelled"));
                    }
                    if start.elapsed() >= deadline {
                        self.cancel_until(0);
                        return SatOutcome::Unknown(String::from("timeout"));
                    }
                }

                let (learnt, bt_level, lbd) = self.analyze_conflict(confl_cid);
                self.proof_log
                    .push(learnt.iter().map(|l| l.to_signed()).collect());
                self.cancel_until(bt_level);

                if learnt.len() == 1 {
                    if !self.enqueue(learnt[0], None) {
                        self.unsat = true;
                        self.last_was_unsat = true;
                        return SatOutcome::Unsat;
                    }
                } else {
                    let new_cid = self.clauses.len();
                    let w0 = learnt[0].idx();
                    let w1 = learnt[1].idx();
                    let assert_lit = learnt[0];
                    self.clauses.push(Clause {
                        lits: learnt,
                        learnt: true,
                        lbd,
                        activity: self.cla_inc,
                        deleted: false,
                    });
                    self.watches[w0].push(new_cid);
                    self.watches[w1].push(new_cid);
                    self.enqueue(assert_lit, Some(new_cid));
                }

                self.var_inc /= 0.95;
                self.cla_inc /= 0.999;

                if conflicts >= next_reduce {
                    self.reduce_db();
                    next_reduce += 2_000;
                }
                if conflicts >= next_restart {
                    self.cancel_until(num_assumps.min(self.decision_level()));
                    restart_idx = restart_idx.saturating_add(1);
                    next_restart = conflicts + (luby(restart_idx) as usize) * 100;
                }
            } else {
                let mut assumed_new = false;
                while self.decision_level() < num_assumps {
                    let p = assumps[self.decision_level() as usize];
                    match self.lit_val(p) {
                        Some(true) => {
                            self.trail_lim.push(self.trail.len());
                        }
                        Some(false) => {
                            self.cancel_until(0);
                            self.last_was_unsat = true;
                            return SatOutcome::Unsat;
                        }
                        None => {
                            self.trail_lim.push(self.trail.len());
                            self.enqueue(p, None);
                            assumed_new = true;
                            break;
                        }
                    }
                }
                if assumed_new {
                    continue;
                }

                let Some(branch) = self.pick_branch_lit() else {
                    let model: Vec<bool> =
                        self.assigns.iter().map(|a| a.unwrap_or(false)).collect();
                    self.cancel_until(0);
                    return SatOutcome::Sat(model);
                };
                self.trail_lim.push(self.trail.len());
                self.enqueue(branch, None);
            }
        }
    }

    /// Export a self-contained RUP UNSAT proof certificate for the most recent `SatOutcome::Unsat`
    /// result (including any active assumptions as unit clauses and concluding with `[]`).
    pub fn export_rup_certificate(&self) -> Option<RupCertificate> {
        if !self.last_was_unsat {
            return None;
        }
        let mut original_clauses =
            Vec::with_capacity(self.orig_clauses.len() + self.last_assumptions.len());
        original_clauses.extend(self.orig_clauses.iter().cloned());
        for &a in &self.last_assumptions {
            original_clauses.push(vec![a]);
        }
        let mut derived_clauses = Vec::with_capacity(self.proof_log.len() + 1);
        derived_clauses.extend(self.proof_log.iter().cloned());
        derived_clauses.push(Vec::new());
        Some(RupCertificate {
            num_vars: self.num_vars,
            original_clauses,
            derived_clauses,
        })
    }

    /// Independently verify the most recent `SatOutcome::Unsat` derivation via
    /// `cellproof_core::rup::verify_rup_unsat`.
    pub fn verify_last_unsat_rup(&self) -> Result<RupVerifySummary, RupError> {
        let cert = self.export_rup_certificate().ok_or_else(|| {
            RupError::new(
                "NoUnsatProofAvailable",
                0,
                "verify_last_unsat_rup called when last solver outcome was not Unsat",
            )
        })?;
        verify_rup_unsat(&cert)
    }
}

impl Default for CdclSolver {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// Part 2: Hash-Consed AIG/Tseitin Arbitrary-Width QF_BV Bit-Blaster
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bv {
    /// Bit literals from LSB (`bits[0]`) to MSB (`bits[width - 1]`).
    pub bits: Vec<i32>,
}

impl Bv {
    #[inline]
    pub fn width(&self) -> usize {
        self.bits.len()
    }

    #[inline]
    pub fn sign_bit(&self) -> i32 {
        *self.bits.last().unwrap_or(&LIT_FALSE)
    }

    /// Returns concrete `u64` if all bits are constant `LIT_TRUE`/`LIT_FALSE` (and width <= 64).
    pub fn as_const_u64(&self) -> Option<u64> {
        if self.bits.len() > 64 {
            return None;
        }
        let mut acc = 0u64;
        for (i, &b) in self.bits.iter().enumerate() {
            if b == LIT_TRUE {
                acc |= 1u64 << i;
            } else if b != LIT_FALSE {
                return None;
            }
        }
        Some(acc)
    }

    /// Number of low bits up to and including the highest bit that is not guaranteed `LIT_FALSE`.
    #[inline]
    pub fn effective_unsigned_width(&self) -> usize {
        for i in (0..self.bits.len()).rev() {
            if self.bits[i] != LIT_FALSE {
                return i + 1;
            }
        }
        0
    }
}

pub struct BvSolver {
    sat: CdclSolver,
    and_cache: HashMap<(i32, i32), i32>,
    xor_cache: HashMap<(i32, i32), i32>,
    mux_cache: HashMap<(i32, i32, i32), i32>,
    named_vars: BTreeMap<String, Vec<i32>>,
}

impl BvSolver {
    pub fn new() -> Self {
        Self {
            sat: CdclSolver::new(),
            and_cache: HashMap::new(),
            xor_cache: HashMap::new(),
            mux_cache: HashMap::new(),
            named_vars: BTreeMap::new(),
        }
    }

    #[inline]
    pub fn fresh_bool(&mut self) -> i32 {
        self.sat.new_var()
    }

    #[inline]
    pub fn not(&self, a: i32) -> i32 {
        -a
    }

    pub fn and(&mut self, a: i32, b: i32) -> i32 {
        if a == LIT_FALSE || b == LIT_FALSE || a == -b {
            return LIT_FALSE;
        }
        if a == LIT_TRUE {
            return b;
        }
        if b == LIT_TRUE || a == b {
            return a;
        }
        let key = if a < b { (a, b) } else { (b, a) };
        if let Some(&cached) = self.and_cache.get(&key) {
            return cached;
        }
        let z = self.sat.new_var();
        self.sat.add_clause(&[-z, key.0]);
        self.sat.add_clause(&[-z, key.1]);
        self.sat.add_clause(&[z, -key.0, -key.1]);
        self.and_cache.insert(key, z);
        z
    }

    #[inline]
    pub fn or(&mut self, a: i32, b: i32) -> i32 {
        -self.and(-a, -b)
    }

    #[inline]
    pub fn implies(&mut self, a: i32, b: i32) -> i32 {
        self.or(-a, b)
    }

    pub fn xor(&mut self, a: i32, b: i32) -> i32 {
        if a == LIT_FALSE {
            return b;
        }
        if b == LIT_FALSE {
            return a;
        }
        if a == LIT_TRUE {
            return -b;
        }
        if b == LIT_TRUE {
            return -a;
        }
        if a == b {
            return LIT_FALSE;
        }
        if a == -b {
            return LIT_TRUE;
        }
        // Normalize sign flips: xor(-x, y) = -xor(x, y)
        let flip = (a < 0) ^ (b < 0);
        let pa = a.abs();
        let pb = b.abs();
        let key = if pa < pb { (pa, pb) } else { (pb, pa) };
        let base = if let Some(&cached) = self.xor_cache.get(&key) {
            cached
        } else {
            let z = self.sat.new_var();
            self.sat.add_clause(&[-z, -key.0, -key.1]);
            self.sat.add_clause(&[-z, key.0, key.1]);
            self.sat.add_clause(&[z, -key.0, key.1]);
            self.sat.add_clause(&[z, key.0, -key.1]);
            self.xor_cache.insert(key, z);
            z
        };
        if flip {
            -base
        } else {
            base
        }
    }

    #[inline]
    pub fn iff(&mut self, a: i32, b: i32) -> i32 {
        -self.xor(a, b)
    }

    pub fn mux(&mut self, cond: i32, t: i32, f: i32) -> i32 {
        if cond == LIT_TRUE || t == f {
            return t;
        }
        if cond == LIT_FALSE {
            return f;
        }
        if t == LIT_TRUE && f == LIT_FALSE {
            return cond;
        }
        if t == LIT_FALSE && f == LIT_TRUE {
            return -cond;
        }
        if t == LIT_TRUE {
            return self.or(cond, f);
        }
        if t == LIT_FALSE {
            return self.and(-cond, f);
        }
        if f == LIT_TRUE {
            return self.or(-cond, t);
        }
        if f == LIT_FALSE {
            return self.and(cond, t);
        }
        let key = (cond, t, f);
        if let Some(&cached) = self.mux_cache.get(&key) {
            return cached;
        }
        let z = self.sat.new_var();
        self.sat.add_clause(&[-cond, -z, t]);
        self.sat.add_clause(&[-cond, z, -t]);
        self.sat.add_clause(&[cond, -z, f]);
        self.sat.add_clause(&[cond, z, -f]);
        // Redundant consensus clauses strengthen unit propagation when t == f dynamically.
        self.sat.add_clause(&[-t, -f, z]);
        self.sat.add_clause(&[t, f, -z]);
        self.mux_cache.insert(key, z);
        z
    }

    pub fn and_all(&mut self, lits: &[i32]) -> i32 {
        let mut cur: Vec<i32> = lits.to_vec();
        if cur.is_empty() {
            return LIT_TRUE;
        }
        while cur.len() > 1 {
            let mut next = Vec::with_capacity(cur.len().div_ceil(2));
            let mut i = 0;
            while i + 1 < cur.len() {
                let g = self.and(cur[i], cur[i + 1]);
                if g == LIT_FALSE {
                    return LIT_FALSE;
                }
                next.push(g);
                i += 2;
            }
            if i < cur.len() {
                next.push(cur[i]);
            }
            cur = next;
        }
        cur[0]
    }

    pub fn or_all(&mut self, lits: &[i32]) -> i32 {
        let negs: Vec<i32> = lits.iter().map(|&l| -l).collect();
        -self.and_all(&negs)
    }

    pub fn bv_const(&self, val: u128, width: usize) -> Bv {
        let mut bits = Vec::with_capacity(width);
        for i in 0..width {
            let bit = if i < 128 && ((val >> i) & 1) != 0 {
                LIT_TRUE
            } else {
                LIT_FALSE
            };
            bits.push(bit);
        }
        Bv { bits }
    }

    /// Construct a sign-extended two's-complement `Bv` of arbitrary `width` from `val: i128`.
    pub fn bv_const_i128(&self, val: i128, width: usize) -> Bv {
        let raw = val as u128;
        let neg = val < 0;
        let mut bits = Vec::with_capacity(width);
        for i in 0..width {
            let bit = if i < 128 {
                if ((raw >> i) & 1) != 0 {
                    LIT_TRUE
                } else {
                    LIT_FALSE
                }
            } else if neg {
                LIT_TRUE
            } else {
                LIT_FALSE
            };
            bits.push(bit);
        }
        Bv { bits }
    }

    pub fn bv_const_ones(&self, width: usize) -> Bv {
        Bv {
            bits: vec![LIT_TRUE; width],
        }
    }

    pub fn bv_var(&mut self, name: &str, width: usize) -> Bv {
        if let Some(existing) = self.named_vars.get(name) {
            return Bv {
                bits: existing.clone(),
            };
        }
        let mut bits = Vec::with_capacity(width);
        for _ in 0..width {
            bits.push(self.sat.new_var());
        }
        self.named_vars.insert(String::from(name), bits.clone());
        Bv { bits }
    }

    pub fn bv_not(&self, a: &Bv) -> Bv {
        Bv {
            bits: a.bits.iter().map(|&b| -b).collect(),
        }
    }

    pub fn bv_and(&mut self, a: &Bv, b: &Bv) -> Bv {
        debug_assert_eq!(a.width(), b.width());
        let bits = a
            .bits
            .iter()
            .zip(&b.bits)
            .map(|(&x, &y)| self.and(x, y))
            .collect();
        Bv { bits }
    }

    pub fn bv_or(&mut self, a: &Bv, b: &Bv) -> Bv {
        debug_assert_eq!(a.width(), b.width());
        let bits = a
            .bits
            .iter()
            .zip(&b.bits)
            .map(|(&x, &y)| self.or(x, y))
            .collect();
        Bv { bits }
    }

    pub fn bv_xor(&mut self, a: &Bv, b: &Bv) -> Bv {
        debug_assert_eq!(a.width(), b.width());
        let bits = a
            .bits
            .iter()
            .zip(&b.bits)
            .map(|(&x, &y)| self.xor(x, y))
            .collect();
        Bv { bits }
    }

    pub fn bv_ite(&mut self, cond: i32, t: &Bv, f: &Bv) -> Bv {
        debug_assert_eq!(t.width(), f.width());
        if cond == LIT_TRUE {
            return t.clone();
        }
        if cond == LIT_FALSE {
            return f.clone();
        }
        let bits = t
            .bits
            .iter()
            .zip(&f.bits)
            .map(|(&tb, &fb)| self.mux(cond, tb, fb))
            .collect();
        Bv { bits }
    }

    pub fn bv_extract(&self, a: &Bv, hi: usize, lo: usize) -> Bv {
        debug_assert!(lo <= hi && hi < a.width());
        Bv {
            bits: a.bits[lo..=hi].to_vec(),
        }
    }

    pub fn bv_concat(&self, hi: &Bv, lo: &Bv) -> Bv {
        let mut bits = Vec::with_capacity(hi.width() + lo.width());
        bits.extend_from_slice(&lo.bits);
        bits.extend_from_slice(&hi.bits);
        Bv { bits }
    }

    pub fn bv_zero_extend(&self, a: &Bv, extra: usize) -> Bv {
        let mut bits = Vec::with_capacity(a.width() + extra);
        bits.extend_from_slice(&a.bits);
        bits.resize(a.width() + extra, LIT_FALSE);
        Bv { bits }
    }

    pub fn bv_sign_extend(&self, a: &Bv, extra: usize) -> Bv {
        let sb = a.sign_bit();
        let mut bits = Vec::with_capacity(a.width() + extra);
        bits.extend_from_slice(&a.bits);
        bits.resize(a.width() + extra, sb);
        Bv { bits }
    }

    fn bv_add_carry(&mut self, a: &Bv, b: &Bv, mut cin: i32) -> (Bv, i32) {
        debug_assert_eq!(a.width(), b.width());
        let w = a.width();
        let mut bits = Vec::with_capacity(w);
        for i in 0..w {
            let x = a.bits[i];
            let y = b.bits[i];
            let axb = self.xor(x, y);
            let sum = self.xor(axb, cin);
            let ab = self.and(x, y);
            let c_axb = self.and(cin, axb);
            cin = self.or(ab, c_axb);
            bits.push(sum);
        }
        (Bv { bits }, cin)
    }

    pub fn bv_add(&mut self, a: &Bv, b: &Bv) -> Bv {
        if a.effective_unsigned_width() == 0 {
            return b.clone();
        }
        if b.effective_unsigned_width() == 0 {
            return a.clone();
        }
        self.bv_add_carry(a, b, LIT_FALSE).0
    }

    pub fn bv_sub(&mut self, a: &Bv, b: &Bv) -> Bv {
        if b.effective_unsigned_width() == 0 {
            return a.clone();
        }
        if a == b {
            return self.bv_const(0, a.width());
        }
        let nb = self.bv_not(b);
        self.bv_add_carry(a, &nb, LIT_TRUE).0
    }

    pub fn bv_neg(&mut self, a: &Bv) -> Bv {
        let zero = self.bv_const(0, a.width());
        self.bv_sub(&zero, a)
    }

    fn bv_shl_const(&self, a: &Bv, k: usize) -> Bv {
        let w = a.width();
        if k >= w {
            return self.bv_const(0, w);
        }
        let mut bits = Vec::with_capacity(w);
        bits.resize(k, LIT_FALSE);
        bits.extend_from_slice(&a.bits[..w - k]);
        Bv { bits }
    }

    fn bv_lshr_const(&self, a: &Bv, k: usize) -> Bv {
        let w = a.width();
        if k >= w {
            return self.bv_const(0, w);
        }
        let mut bits = Vec::with_capacity(w);
        bits.extend_from_slice(&a.bits[k..]);
        bits.resize(w, LIT_FALSE);
        Bv { bits }
    }

    pub fn bv_mul(&mut self, a: &Bv, b: &Bv) -> Bv {
        debug_assert_eq!(a.width(), b.width());
        let w = a.width();
        let ea = a.effective_unsigned_width();
        let eb = b.effective_unsigned_width();
        if ea == 0 || eb == 0 {
            return self.bv_const(0, w);
        }
        if let Some(ca) = a.as_const_u64() {
            if ca == 1 {
                return b.clone();
            }
            if ca.is_power_of_two() {
                return self.bv_shl_const(b, ca.trailing_zeros() as usize);
            }
        }
        if let Some(cb) = b.as_const_u64() {
            if cb == 1 {
                return a.clone();
            }
            if cb.is_power_of_two() {
                return self.bv_shl_const(a, cb.trailing_zeros() as usize);
            }
        }
        // Choose operand with fewer active bits as outer multiplier
        let (lhs, rhs, el, er) = if eb <= ea {
            (a, b, ea, eb)
        } else {
            (b, a, eb, ea)
        };
        let mut acc = self.bv_const(0, w);
        for (i, &bi) in rhs.bits.iter().enumerate().take(er.min(w)) {
            if bi == LIT_FALSE {
                continue;
            }
            let max_j = el.min(w - i);
            let mut partial = Vec::with_capacity(w);
            partial.resize(i, LIT_FALSE);
            for &aj in lhs.bits.iter().take(max_j) {
                partial.push(self.and(aj, bi));
            }
            partial.resize(w, LIT_FALSE);
            acc = self.bv_add(&acc, &Bv { bits: partial });
        }
        acc
    }

    pub fn bv_eq(&mut self, a: &Bv, b: &Bv) -> i32 {
        debug_assert_eq!(a.width(), b.width());
        let mut eqs = Vec::with_capacity(a.width());
        for (&x, &y) in a.bits.iter().zip(&b.bits) {
            let e = self.iff(x, y);
            if e == LIT_FALSE {
                return LIT_FALSE;
            }
            if e != LIT_TRUE {
                eqs.push(e);
            }
        }
        self.and_all(&eqs)
    }

    /// Unsigned `<`: `a <u b` iff carry-out of `a + ~b + 1` is `0`.
    pub fn bv_ult(&mut self, a: &Bv, b: &Bv) -> i32 {
        let nb = self.bv_not(b);
        let (_, cout) = self.bv_add_carry(a, &nb, LIT_TRUE);
        -cout
    }

    pub fn bv_ule(&mut self, a: &Bv, b: &Bv) -> i32 {
        -self.bv_ult(b, a)
    }

    pub fn bv_slt(&mut self, a: &Bv, b: &Bv) -> i32 {
        debug_assert_eq!(a.width(), b.width());
        let mut fa = a.clone();
        let mut fb = b.clone();
        if let Some(last) = fa.bits.last_mut() {
            *last = -*last;
        }
        if let Some(last) = fb.bits.last_mut() {
            *last = -*last;
        }
        self.bv_ult(&fa, &fb)
    }

    pub fn bv_sle(&mut self, a: &Bv, b: &Bv) -> i32 {
        -self.bv_slt(b, a)
    }

    fn shift_overflow_mask(&mut self, sh: &Bv, width: usize) -> i32 {
        // Widen `sh` to at least 16 bits before comparing against `width` so narrow shift
        // amounts (e.g. 8-bit shifting a 256-bit BV) never truncate `width`.
        let cmp_w = sh.width().max(16);
        let sh_ext = if sh.width() < cmp_w {
            self.bv_zero_extend(sh, cmp_w - sh.width())
        } else {
            sh.clone()
        };
        let w_bv = self.bv_const(width as u128, cmp_w);
        -self.bv_ult(&sh_ext, &w_bv)
    }

    pub fn bv_shl(&mut self, a: &Bv, sh: &Bv) -> Bv {
        let w = a.width();
        let mut cur = a.clone();
        let mut stage = 1usize;
        let mut bit_idx = 0usize;
        while stage < w && bit_idx < sh.width() {
            let sbit = sh.bits[bit_idx];
            if sbit != LIT_FALSE {
                let mut shifted = Vec::with_capacity(w);
                shifted.resize(stage, LIT_FALSE);
                shifted.extend_from_slice(&cur.bits[..w - stage]);
                cur = self.bv_ite(sbit, &Bv { bits: shifted }, &cur);
            }
            stage <<= 1;
            bit_idx += 1;
        }
        let ovf = self.shift_overflow_mask(sh, w);
        let zero = self.bv_const(0, w);
        self.bv_ite(ovf, &zero, &cur)
    }

    pub fn bv_lshr(&mut self, a: &Bv, sh: &Bv) -> Bv {
        let w = a.width();
        let mut cur = a.clone();
        let mut stage = 1usize;
        let mut bit_idx = 0usize;
        while stage < w && bit_idx < sh.width() {
            let sbit = sh.bits[bit_idx];
            if sbit != LIT_FALSE {
                let mut shifted = Vec::with_capacity(w);
                shifted.extend_from_slice(&cur.bits[stage..]);
                shifted.resize(w, LIT_FALSE);
                cur = self.bv_ite(sbit, &Bv { bits: shifted }, &cur);
            }
            stage <<= 1;
            bit_idx += 1;
        }
        let ovf = self.shift_overflow_mask(sh, w);
        let zero = self.bv_const(0, w);
        self.bv_ite(ovf, &zero, &cur)
    }

    pub fn bv_ashr(&mut self, a: &Bv, sh: &Bv) -> Bv {
        let w = a.width();
        let sign = a.sign_bit();
        let mut cur = a.clone();
        let mut stage = 1usize;
        let mut bit_idx = 0usize;
        while stage < w && bit_idx < sh.width() {
            let sbit = sh.bits[bit_idx];
            if sbit != LIT_FALSE {
                let mut shifted = Vec::with_capacity(w);
                shifted.extend_from_slice(&cur.bits[stage..]);
                shifted.resize(w, sign);
                cur = self.bv_ite(sbit, &Bv { bits: shifted }, &cur);
            }
            stage <<= 1;
            bit_idx += 1;
        }
        let ovf = self.shift_overflow_mask(sh, w);
        let fill = Bv {
            bits: vec![sign; w],
        };
        self.bv_ite(ovf, &fill, &cur)
    }

    /// Unsigned division & remainder with SMT-LIB2 `QF_BV` div-by-zero semantics
    /// (`bvudiv(a, 0) = all_ones`, `bvurem(a, 0) = a`), with word-level power-of-2 fast paths
    /// and effective bit-width narrowing.
    pub fn bv_udiv_urem(&mut self, a: &Bv, b: &Bv) -> (Bv, Bv) {
        debug_assert_eq!(a.width(), b.width());
        let w = a.width();
        if let Some(cb) = b.as_const_u64() {
            if cb == 0 {
                return (self.bv_const_ones(w), a.clone());
            }
            if cb == 1 {
                return (a.clone(), self.bv_const(0, w));
            }
            if cb.is_power_of_two() {
                let k = cb.trailing_zeros() as usize;
                let quot = self.bv_lshr_const(a, k);
                let mut r_bits = Vec::with_capacity(w);
                for (i, &bit) in a.bits.iter().enumerate().take(w) {
                    r_bits.push(if i < k { bit } else { LIT_FALSE });
                }
                return (quot, Bv { bits: r_bits });
            }
        }
        let eff_a = a.effective_unsigned_width();
        let b_ext = self.bv_zero_extend(b, 1);
        let mut rem = self.bv_const(0, w + 1);
        let mut q_bits = vec![LIT_FALSE; w];

        for i in (0..eff_a).rev() {
            let mut cand_bits = Vec::with_capacity(w + 1);
            cand_bits.push(a.bits[i]);
            cand_bits.extend_from_slice(&rem.bits[..w]);
            let cand = Bv { bits: cand_bits };
            let ge = -self.bv_ult(&cand, &b_ext);
            let diff = self.bv_sub(&cand, &b_ext);
            rem = self.bv_ite(ge, &diff, &cand);
            q_bits[i] = ge;
        }

        let rem_w = self.bv_extract(&rem, w - 1, 0);
        let zero = self.bv_const(0, w);
        let is_zero = self.bv_eq(b, &zero);
        let ones = self.bv_const_ones(w);
        let quot = self.bv_ite(is_zero, &ones, &Bv { bits: q_bits });
        let final_rem = self.bv_ite(is_zero, a, &rem_w);
        (quot, final_rem)
    }

    /// Signed division & remainder matching SMT-LIB2 `bvsdiv` / `bvsrem`.
    pub fn bv_sdiv_srem(&mut self, a: &Bv, b: &Bv) -> (Bv, Bv) {
        debug_assert_eq!(a.width(), b.width());
        let w = a.width();
        let sa = a.sign_bit();
        let sb = b.sign_bit();
        let neg_a = self.bv_neg(a);
        let neg_b = self.bv_neg(b);
        let ua = self.bv_ite(sa, &neg_a, a);
        let ub = self.bv_ite(sb, &neg_b, b);
        let (uq, ur) = self.bv_udiv_urem(&ua, &ub);

        let neg_q_cond = self.xor(sa, sb);
        let neg_uq = self.bv_neg(&uq);
        let q_nz = self.bv_ite(neg_q_cond, &neg_uq, &uq);
        let neg_ur = self.bv_neg(&ur);
        let r_nz = self.bv_ite(sa, &neg_ur, &ur);

        let zero = self.bv_const(0, w);
        let is_zero = self.bv_eq(b, &zero);
        let one = self.bv_const(1, w);
        let ones = self.bv_const_ones(w);
        let q_zero = self.bv_ite(sa, &one, &ones);
        let quot = self.bv_ite(is_zero, &q_zero, &q_nz);
        let rem = self.bv_ite(is_zero, a, &r_nz);
        (quot, rem)
    }

    pub fn assert_true(&mut self, lit: i32) {
        self.sat.add_clause(&[lit]);
    }

    pub fn add_clause(&mut self, lits: &[i32]) {
        self.sat.add_clause(lits);
    }

    pub fn solve(
        &mut self,
        max_conflicts: usize,
        timeout_ms: u32,
        cancel: Option<&CancelToken>,
    ) -> SatOutcome {
        self.sat.solve(max_conflicts, timeout_ms, cancel)
    }

    /// Solve incrementally under temporary assumption literals, reusing all base Tseitin clauses
    /// and learnt conflict clauses across sequential queries.
    pub fn solve_with_assumptions(
        &mut self,
        assumptions: &[i32],
        max_conflicts: usize,
        timeout_ms: u32,
        cancel: Option<&CancelToken>,
    ) -> SatOutcome {
        self.sat
            .solve_with_assumptions(assumptions, max_conflicts, timeout_ms, cancel)
    }

    /// Export a self-contained RUP UNSAT proof certificate for the most recent `SatOutcome::Unsat`.
    pub fn export_rup_certificate(&self) -> Option<RupCertificate> {
        self.sat.export_rup_certificate()
    }

    /// Independently verify the most recent `SatOutcome::Unsat` via `cellproof_core::rup::verify_rup_unsat`.
    pub fn verify_last_unsat_rup(&self) -> Result<RupVerifySummary, RupError> {
        self.sat.verify_last_unsat_rup()
    }

    pub fn model_u128(&self, model: &[bool], name: &str) -> Option<u128> {
        let bits = self.named_vars.get(name)?;
        let mut acc = 0u128;
        for (i, &lit) in bits.iter().enumerate() {
            if i >= 128 {
                break;
            }
            let var = (lit.unsigned_abs() - 1) as usize;
            let raw = model.get(var).copied().unwrap_or(false);
            let val = if lit < 0 { !raw } else { raw };
            if val {
                acc |= 1u128 << i;
            }
        }
        Some(acc)
    }

    pub fn model_u64(&self, model: &[bool], name: &str) -> Option<u64> {
        self.model_u128(model, name).map(|v| v as u64)
    }

    pub fn model_i128(&self, model: &[bool], name: &str, signed: bool) -> Option<i128> {
        let bits = self.named_vars.get(name)?;
        let w = bits.len();
        let raw = self.model_u128(model, name)?;
        if signed && w > 0 && w < 128 && ((raw >> (w - 1)) & 1) != 0 {
            let mask = !0u128 << w;
            Some((raw | mask) as i128)
        } else {
            Some(raw as i128)
        }
    }
}

impl Default for BvSolver {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// Part 3: Dynamic Arbitrary-Width Exact Contract Lowering + Offline Vacuity / WeakSpec
// ---------------------------------------------------------------------------

/// Maximum exact bit-width for dynamically widened signed contract expressions (`<= 256` bits).
pub const MAX_CONTRACT_DYN_WIDTH: usize = 256;

#[derive(Clone)]
pub enum ContractBvTerm {
    Int {
        bv: Bv,
        orig_width: usize,
        orig_signed: bool,
    },
    Bool(i32),
}

fn align_signed_pair(solver: &BvSolver, a: &Bv, b: &Bv, extra: usize) -> Result<(Bv, Bv), String> {
    let target = a.width().max(b.width()).saturating_add(extra);
    if target > MAX_CONTRACT_DYN_WIDTH {
        return Err(format!(
            "contract arithmetic width {target} exceeds {MAX_CONTRACT_DYN_WIDTH}-bit exact ceiling"
        ));
    }
    let ae = if a.width() < target {
        solver.bv_sign_extend(a, target - a.width())
    } else {
        a.clone()
    };
    let be = if b.width() < target {
        solver.bv_sign_extend(b, target - b.width())
    } else {
        b.clone()
    };
    Ok((ae, be))
}

fn to_low64(solver: &BvSolver, a: &Bv) -> Bv {
    if a.width() == 64 {
        a.clone()
    } else if a.width() > 64 {
        solver.bv_extract(a, 63, 0)
    } else {
        solver.bv_sign_extend(a, 64 - a.width())
    }
}

fn min_signed_lit_width(v: i128) -> usize {
    if v >= i128::from(i64::MIN) && v <= i128::from(i64::MAX) {
        65
    } else {
        129
    }
}

/// Lower a `.spec.toml` `Expr` into `BvSolver` using **dynamic arbitrary-width signed bitvectors**
/// so intermediate `+`, `-`, `neg`, `abs`, and `*` operations NEVER wrap modulo 64 or 68 bits
/// (up to `MAX_CONTRACT_DYN_WIDTH = 256` bits, failing closed if exceeded).
pub fn lower_contract_expr_dyn(
    solver: &mut BvSolver,
    expr: &Expr,
    vars: &BTreeMap<String, ContractBvTerm>,
) -> Result<ContractBvTerm, String> {
    match expr {
        Expr::Int(v) => {
            let w = min_signed_lit_width(*v);
            Ok(ContractBvTerm::Int {
                bv: solver.bv_const_i128(*v, w),
                orig_width: w,
                orig_signed: true,
            })
        }
        Expr::Bool(b) => Ok(ContractBvTerm::Bool(if *b { LIT_TRUE } else { LIT_FALSE })),
        Expr::Str(_) => Err(String::from("string predicates unsupported in QF_BV")),
        Expr::Var(name) => vars
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unknown variable '{name}' in contract")),
        Expr::Unary(UnaryOp::Not, inner) => {
            let ContractBvTerm::Bool(b) = lower_contract_expr_dyn(solver, inner, vars)? else {
                return Err(String::from("logical '!' requires boolean operand"));
            };
            Ok(ContractBvTerm::Bool(solver.not(b)))
        }
        Expr::Unary(UnaryOp::Neg, inner) => {
            let ContractBvTerm::Int { bv: v, .. } = lower_contract_expr_dyn(solver, inner, vars)?
            else {
                return Err(String::from("unary '-' requires integer operand"));
            };
            let w = v.width().saturating_add(1);
            if w > MAX_CONTRACT_DYN_WIDTH {
                return Err(format!(
                    "contract negation width {w} exceeds {MAX_CONTRACT_DYN_WIDTH}-bit ceiling"
                ));
            }
            let ext = solver.bv_sign_extend(&v, 1);
            Ok(ContractBvTerm::Int {
                bv: solver.bv_neg(&ext),
                orig_width: w,
                orig_signed: true,
            })
        }
        Expr::Unary(UnaryOp::BitNot, inner) => {
            let ContractBvTerm::Int {
                bv: v,
                orig_width,
                orig_signed,
            } = lower_contract_expr_dyn(solver, inner, vars)?
            else {
                return Err(String::from("bitwise '~' requires integer operand"));
            };
            let inv = if !orig_signed && orig_width > 0 && orig_width <= v.width() {
                let low = solver.bv_extract(&v, orig_width - 1, 0);
                let nlow = solver.bv_not(&low);
                solver.bv_zero_extend(&nlow, 1)
            } else {
                solver.bv_not(&v)
            };
            Ok(ContractBvTerm::Int {
                bv: inv,
                orig_width,
                orig_signed,
            })
        }
        Expr::Binary(op, l, r) => {
            let lv = lower_contract_expr_dyn(solver, l, vars)?;
            let rv = lower_contract_expr_dyn(solver, r, vars)?;
            match (op, lv, rv) {
                (BinaryOp::Implies, ContractBvTerm::Bool(a), ContractBvTerm::Bool(b)) => {
                    Ok(ContractBvTerm::Bool(solver.implies(a, b)))
                }
                (BinaryOp::Or, ContractBvTerm::Bool(a), ContractBvTerm::Bool(b)) => {
                    Ok(ContractBvTerm::Bool(solver.or(a, b)))
                }
                (BinaryOp::And, ContractBvTerm::Bool(a), ContractBvTerm::Bool(b)) => {
                    Ok(ContractBvTerm::Bool(solver.and(a, b)))
                }
                (BinaryOp::Eq, ContractBvTerm::Bool(a), ContractBvTerm::Bool(b)) => {
                    Ok(ContractBvTerm::Bool(solver.iff(a, b)))
                }
                (BinaryOp::Ne, ContractBvTerm::Bool(a), ContractBvTerm::Bool(b)) => {
                    Ok(ContractBvTerm::Bool(solver.xor(a, b)))
                }
                (
                    BinaryOp::Eq,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 0)?;
                    Ok(ContractBvTerm::Bool(solver.bv_eq(&ae, &be)))
                }
                (
                    BinaryOp::Ne,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 0)?;
                    let eq = solver.bv_eq(&ae, &be);
                    Ok(ContractBvTerm::Bool(solver.not(eq)))
                }
                (
                    BinaryOp::Lt,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 0)?;
                    Ok(ContractBvTerm::Bool(solver.bv_slt(&ae, &be)))
                }
                (
                    BinaryOp::Le,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 0)?;
                    Ok(ContractBvTerm::Bool(solver.bv_sle(&ae, &be)))
                }
                (
                    BinaryOp::Gt,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 0)?;
                    Ok(ContractBvTerm::Bool(solver.bv_slt(&be, &ae)))
                }
                (
                    BinaryOp::Ge,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 0)?;
                    Ok(ContractBvTerm::Bool(solver.bv_sle(&be, &ae)))
                }
                (
                    BinaryOp::Add,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 1)?;
                    let w = ae.width();
                    Ok(ContractBvTerm::Int {
                        bv: solver.bv_add(&ae, &be),
                        orig_width: w,
                        orig_signed: true,
                    })
                }
                (
                    BinaryOp::Sub,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 1)?;
                    let w = ae.width();
                    Ok(ContractBvTerm::Int {
                        bv: solver.bv_sub(&ae, &be),
                        orig_width: w,
                        orig_signed: true,
                    })
                }
                (
                    BinaryOp::Mul,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let w = a.width().saturating_add(b.width());
                    if w > MAX_CONTRACT_DYN_WIDTH {
                        return Err(format!(
                            "contract multiply width {w} exceeds {MAX_CONTRACT_DYN_WIDTH}-bit exact ceiling"
                        ));
                    }
                    let ae = solver.bv_sign_extend(&a, w - a.width());
                    let be = solver.bv_sign_extend(&b, w - b.width());
                    Ok(ContractBvTerm::Int {
                        bv: solver.bv_mul(&ae, &be),
                        orig_width: w,
                        orig_signed: true,
                    })
                }
                (
                    BinaryOp::Div,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 1)?;
                    let w = ae.width();
                    Ok(ContractBvTerm::Int {
                        bv: solver.bv_sdiv_srem(&ae, &be).0,
                        orig_width: w,
                        orig_signed: true,
                    })
                }
                (
                    BinaryOp::Mod,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 1)?;
                    let w = ae.width();
                    Ok(ContractBvTerm::Int {
                        bv: solver.bv_sdiv_srem(&ae, &be).1,
                        orig_width: w,
                        orig_signed: true,
                    })
                }
                (
                    BinaryOp::BitAnd,
                    ContractBvTerm::Int {
                        bv: a,
                        orig_width,
                        orig_signed,
                    },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 0)?;
                    Ok(ContractBvTerm::Int {
                        bv: solver.bv_and(&ae, &be),
                        orig_width,
                        orig_signed,
                    })
                }
                (
                    BinaryOp::BitOr,
                    ContractBvTerm::Int {
                        bv: a,
                        orig_width,
                        orig_signed,
                    },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 0)?;
                    Ok(ContractBvTerm::Int {
                        bv: solver.bv_or(&ae, &be),
                        orig_width,
                        orig_signed,
                    })
                }
                (
                    BinaryOp::BitXor,
                    ContractBvTerm::Int {
                        bv: a,
                        orig_width,
                        orig_signed,
                    },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 0)?;
                    Ok(ContractBvTerm::Int {
                        bv: solver.bv_xor(&ae, &be),
                        orig_width,
                        orig_signed,
                    })
                }
                (
                    BinaryOp::Shl,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let extra = b.as_const_u64().map(|k| (k as usize).min(64)).unwrap_or(64);
                    let target = a
                        .width()
                        .saturating_add(extra)
                        .max(b.width())
                        .min(MAX_CONTRACT_DYN_WIDTH);
                    let ae = if a.width() < target {
                        solver.bv_sign_extend(&a, target - a.width())
                    } else {
                        a
                    };
                    let be = if b.width() < target {
                        solver.bv_sign_extend(&b, target - b.width())
                    } else {
                        b
                    };
                    Ok(ContractBvTerm::Int {
                        bv: solver.bv_shl(&ae, &be),
                        orig_width: target,
                        orig_signed: true,
                    })
                }
                (
                    BinaryOp::Shr,
                    ContractBvTerm::Int { bv: a, .. },
                    ContractBvTerm::Int { bv: b, .. },
                ) => {
                    let (ae, be) = align_signed_pair(solver, &a, &b, 0)?;
                    let w = ae.width();
                    Ok(ContractBvTerm::Int {
                        bv: solver.bv_ashr(&ae, &be),
                        orig_width: w,
                        orig_signed: true,
                    })
                }
                _ => Err(format!("type mismatch in contract operator {op:?}")),
            }
        }
        Expr::Call(name, args) => match (name.as_str(), args.len()) {
            ("min", 2) => {
                let ContractBvTerm::Int { bv: a, .. } =
                    lower_contract_expr_dyn(solver, &args[0], vars)?
                else {
                    return Err(String::from("min() requires integer arguments"));
                };
                let ContractBvTerm::Int { bv: b, .. } =
                    lower_contract_expr_dyn(solver, &args[1], vars)?
                else {
                    return Err(String::from("min() requires integer arguments"));
                };
                let (ae, be) = align_signed_pair(solver, &a, &b, 0)?;
                let w = ae.width();
                let lt = solver.bv_slt(&ae, &be);
                Ok(ContractBvTerm::Int {
                    bv: solver.bv_ite(lt, &ae, &be),
                    orig_width: w,
                    orig_signed: true,
                })
            }
            ("max", 2) => {
                let ContractBvTerm::Int { bv: a, .. } =
                    lower_contract_expr_dyn(solver, &args[0], vars)?
                else {
                    return Err(String::from("max() requires integer arguments"));
                };
                let ContractBvTerm::Int { bv: b, .. } =
                    lower_contract_expr_dyn(solver, &args[1], vars)?
                else {
                    return Err(String::from("max() requires integer arguments"));
                };
                let (ae, be) = align_signed_pair(solver, &a, &b, 0)?;
                let w = ae.width();
                let gt = solver.bv_slt(&be, &ae);
                Ok(ContractBvTerm::Int {
                    bv: solver.bv_ite(gt, &ae, &be),
                    orig_width: w,
                    orig_signed: true,
                })
            }
            ("abs", 1) => {
                let ContractBvTerm::Int { bv: a, .. } =
                    lower_contract_expr_dyn(solver, &args[0], vars)?
                else {
                    return Err(String::from("abs() requires integer argument"));
                };
                let w = a.width().saturating_add(1);
                if w > MAX_CONTRACT_DYN_WIDTH {
                    return Err(format!(
                        "abs() width {w} exceeds {MAX_CONTRACT_DYN_WIDTH}-bit ceiling"
                    ));
                }
                let ext = solver.bv_sign_extend(&a, 1);
                let neg_a = solver.bv_neg(&ext);
                Ok(ContractBvTerm::Int {
                    bv: solver.bv_ite(ext.sign_bit(), &neg_a, &ext),
                    orig_width: w,
                    orig_signed: true,
                })
            }
            ("floor_div" | "floor_mod", 2) => {
                let ContractBvTerm::Int { bv: a, .. } =
                    lower_contract_expr_dyn(solver, &args[0], vars)?
                else {
                    return Err(format!("{name}() requires integer arguments"));
                };
                let ContractBvTerm::Int { bv: b, .. } =
                    lower_contract_expr_dyn(solver, &args[1], vars)?
                else {
                    return Err(format!("{name}() requires integer arguments"));
                };
                let (ae, be) = align_signed_pair(solver, &a, &b, 1)?;
                let w = ae.width();
                let (qt, rt) = solver.bv_sdiv_srem(&ae, &be);
                let zero = solver.bv_const(0, w);
                let r_nz = -solver.bv_eq(&rt, &zero);
                let diff_sign = solver.xor(ae.sign_bit(), be.sign_bit());
                let adj = solver.and(r_nz, diff_sign);
                let one = solver.bv_const(1, w);
                let q_adj = solver.bv_sub(&qt, &one);
                let r_adj = solver.bv_add(&rt, &be);
                let res = if name == "floor_div" {
                    solver.bv_ite(adj, &q_adj, &qt)
                } else {
                    solver.bv_ite(adj, &r_adj, &rt)
                };
                Ok(ContractBvTerm::Int {
                    bv: res,
                    orig_width: w,
                    orig_signed: true,
                })
            }
            ("wrap64", 1) => {
                let ContractBvTerm::Int { bv: a, .. } =
                    lower_contract_expr_dyn(solver, &args[0], vars)?
                else {
                    return Err(String::from("wrap64() requires integer argument"));
                };
                let lo64 = to_low64(solver, &a);
                Ok(ContractBvTerm::Int {
                    bv: solver.bv_zero_extend(&lo64, 1),
                    orig_width: 64,
                    orig_signed: false,
                })
            }
            ("wrapping_add" | "wrapping_sub" | "wrapping_mul", 2) => {
                let ContractBvTerm::Int { bv: a, .. } =
                    lower_contract_expr_dyn(solver, &args[0], vars)?
                else {
                    return Err(format!("{name}() requires integer arguments"));
                };
                let ContractBvTerm::Int { bv: b, .. } =
                    lower_contract_expr_dyn(solver, &args[1], vars)?
                else {
                    return Err(format!("{name}() requires integer arguments"));
                };
                let a64 = to_low64(solver, &a);
                let b64 = to_low64(solver, &b);
                let r64 = match name.as_str() {
                    "wrapping_add" => solver.bv_add(&a64, &b64),
                    "wrapping_sub" => solver.bv_sub(&a64, &b64),
                    _ => solver.bv_mul(&a64, &b64),
                };
                Ok(ContractBvTerm::Int {
                    bv: solver.bv_zero_extend(&r64, 1),
                    orig_width: 64,
                    orig_signed: false,
                })
            }
            ("old", 1) => {
                let mut old_vars = vars.clone();
                for (k, v) in vars {
                    if let Some(stripped) = k.strip_prefix("old::") {
                        old_vars.insert(String::from(stripped), v.clone());
                    }
                }
                lower_contract_expr_dyn(solver, &args[0], &old_vars)
            }
            ("index", 2) => {
                let Expr::Var(base) = &args[0] else {
                    return Err(String::from("index() requires array variable"));
                };
                let ContractBvTerm::Int { bv: idx_bv, .. } =
                    lower_contract_expr_dyn(solver, &args[1], vars)?
                else {
                    return Err(String::from("index() subscript must be integer"));
                };
                let mut elems: Vec<(usize, &ContractBvTerm)> = Vec::new();
                for k in 0..64usize {
                    let key = format!("{base}[{k}]");
                    if let Some(val) = vars.get(&key) {
                        elems.push((k, val));
                    } else {
                        break;
                    }
                }
                if elems.is_empty() {
                    return Err(format!("unknown spec array '{base}'"));
                }
                match elems[0].1 {
                    ContractBvTerm::Int {
                        bv: first_bv,
                        orig_width,
                        orig_signed,
                    } => {
                        let mut acc = first_bv.clone();
                        for (k, term) in elems.into_iter().skip(1) {
                            let ContractBvTerm::Int { bv: ev, .. } = term else {
                                return Err(String::from("mixed element types in spec array"));
                            };
                            let (a_al, e_al) = align_signed_pair(solver, &acc, ev, 0)?;
                            let k_bv = solver.bv_const_i128(k as i128, idx_bv.width());
                            let eq = solver.bv_eq(&idx_bv, &k_bv);
                            acc = solver.bv_ite(eq, &e_al, &a_al);
                        }
                        Ok(ContractBvTerm::Int {
                            bv: acc,
                            orig_width: *orig_width,
                            orig_signed: *orig_signed,
                        })
                    }
                    ContractBvTerm::Bool(first_b) => {
                        let mut acc = *first_b;
                        for (k, term) in elems.into_iter().skip(1) {
                            let ContractBvTerm::Bool(eb) = term else {
                                return Err(String::from("mixed element types in spec array"));
                            };
                            let k_bv = solver.bv_const_i128(k as i128, idx_bv.width());
                            let eq = solver.bv_eq(&idx_bv, &k_bv);
                            acc = solver.mux(eq, *eb, acc);
                        }
                        Ok(ContractBvTerm::Bool(acc))
                    }
                }
            }
            ("len", 1) => {
                let Expr::Var(base) = &args[0] else {
                    return Err(String::from("len() requires array variable"));
                };
                if let Some(term) = vars.get(&format!("{base}.len")) {
                    return Ok(term.clone());
                }
                let mut count = 0usize;
                while vars.contains_key(&format!("{base}[{count}]")) {
                    count += 1;
                }
                if count > 0 {
                    Ok(ContractBvTerm::Int {
                        bv: solver.bv_const_i128(count as i128, 65),
                        orig_width: 64,
                        orig_signed: false,
                    })
                } else {
                    Err(format!("unknown array length for '{base}'"))
                }
            }
            _ => Err(format!("builtin '{name}' unsupported in QF_BV")),
        },
    }
}

fn declare_math_params(
    solver: &mut BvSolver,
    params: &BTreeMap<String, String>,
) -> Option<BTreeMap<String, ContractBvTerm>> {
    let expanded = expand_composite_params(params);
    let mut vars = BTreeMap::new();
    for (name, ty) in &expanded {
        let t = ty.trim().to_ascii_lowercase();
        if t == "bool" || t == "boolean" {
            let b = solver.bv_var(name, 1);
            vars.insert(name.clone(), ContractBvTerm::Bool(b.bits[0]));
        } else if let Some((lo, hi)) = type_bounds(&t) {
            let signed = lo < 0;
            let raw = solver.bv_var(name, 64);
            let widened = if signed {
                solver.bv_sign_extend(&raw, 1)
            } else {
                solver.bv_zero_extend(&raw, 1)
            };
            let lo_bv = solver.bv_const_i128(lo, 65);
            let hi_bv = solver.bv_const_i128(hi, 65);
            let ge_lo = solver.bv_sle(&lo_bv, &widened);
            let le_hi = solver.bv_sle(&widened, &hi_bv);
            solver.assert_true(ge_lo);
            solver.assert_true(le_hi);
            vars.insert(
                name.clone(),
                ContractBvTerm::Int {
                    bv: widened,
                    orig_width: 64,
                    orig_signed: signed,
                },
            );
        } else {
            return None;
        }
    }
    for (pname, pty) in params {
        if let Some(cellproof_core::vacuity_ast::CompositeType::BoundedSlice { max_len, .. }) =
            cellproof_core::vacuity_ast::parse_composite_type(pty)
        {
            if let Some(ContractBvTerm::Int { bv, .. }) = vars.get(&format!("{pname}.len")) {
                let zero = solver.bv_const_i128(0, bv.width());
                let cap = solver.bv_const_i128(max_len as i128, bv.width());
                let ge0 = solver.bv_sle(&zero, bv);
                let le_cap = solver.bv_sle(bv, &cap);
                solver.assert_true(ge0);
                solver.assert_true(le_cap);
            }
        }
    }
    Some(vars)
}

/// Offline Pure-Rust `QF_BV` non-vacuity check (`exists params, requires(params)`),
/// used automatically when `z3` is not installed.
pub fn check_contract_non_vacuous_qfbv(
    spec: &ContractSpec,
    limits: &RunnerLimits,
) -> Option<VacuityResult> {
    let req_ast = parse_predicate(&spec.requires_expr).ok()?;
    let expanded = expand_composite_params(&spec.params);
    let mut solver = BvSolver::new();
    let vars = declare_math_params(&mut solver, &spec.params)?;
    let ContractBvTerm::Bool(req_lit) =
        lower_contract_expr_dyn(&mut solver, &req_ast, &vars).ok()?
    else {
        return None;
    };
    solver.assert_true(req_lit);
    match solver.solve(
        DEFAULT_MAX_CONFLICTS,
        limits.timeout_ms.min(4_000),
        limits.cancel_token.as_ref(),
    ) {
        SatOutcome::Sat(model) => {
            let mut witness = BTreeMap::new();
            for (name, ty) in &expanded {
                let t = ty.trim().to_ascii_lowercase();
                if t == "bool" || t == "boolean" {
                    let b = solver.model_u64(&model, name).unwrap_or(0) != 0;
                    witness.insert(name.clone(), Val::Bool(b));
                } else {
                    let signed = type_bounds(&t).is_some_and(|(lo, _)| lo < 0);
                    let v = solver.model_i128(&model, name, signed)?;
                    witness.insert(name.clone(), Val::Int(v));
                }
            }
            // Double-check mathematical semantics with `eval_expr` to guarantee zero overflow drift.
            if !matches!(eval_expr(&req_ast, &witness), Ok(Val::Bool(true))) {
                return None;
            }
            let weak = check_weak_spec_ast(&spec.ensures_expr, std::slice::from_ref(&witness));
            Some(VacuityResult {
                function: spec.function.clone(),
                satisfiable: true,
                witness: Some(witness),
                engine: String::from("cellproof-qfbv-cdcl"),
                reason: String::from("Built-in QF_BV CDCL solver found SAT witness"),
                weak_spec_warning: weak,
            })
        }
        SatOutcome::Unsat => {
            // Independently verify UNSAT proof via RUP checker before declaring vacuous.
            if solver.verify_last_unsat_rup().is_err() {
                return None;
            }
            Some(VacuityResult {
                function: spec.function.clone(),
                satisfiable: false,
                witness: None,
                engine: String::from("cellproof-qfbv-cdcl+rup"),
                reason: String::from(
                    "Built-in QF_BV CDCL+RUP solver proved requires UNSAT (vacuous)",
                ),
                weak_spec_warning: None,
            })
        }
        SatOutcome::Unknown(_) => None,
    }
}

/// Offline Pure-Rust `QF_BV` universal `WeakSpec` check (`requires(x) && !ensures(x, const)` UNSAT),
/// reusing a single bit-blasted `BvSolver` across all constant mutation candidates via incremental
/// `solve_with_assumptions`.
pub fn check_weak_spec_qfbv(
    spec: &ContractSpec,
    return_type: &str,
    strict_spec: bool,
    limits: &RunnerLimits,
) -> Option<WeakSpecVerdict> {
    let req_ast = parse_predicate(&spec.requires_expr).ok()?;
    let ens_ast = parse_predicate(spec.ensures_expr.trim()).ok()?;

    let mut ret_expanded = BTreeMap::new();
    expand_named_type("result", return_type, &mut ret_expanded);
    if ret_expanded.is_empty() {
        return None;
    }

    let mut solver = BvSolver::new();
    let mut vars = declare_math_params(&mut solver, &spec.params)?;

    // Allocate symbolic bitvector variables for every return component once.
    let mut ret_bit_vars: Vec<(String, bool, bool, Vec<i32>)> = Vec::new();
    for (rname, rty) in &ret_expanded {
        let rt = rty.trim().to_ascii_lowercase();
        if rt == "bool" || rt == "boolean" {
            let b = solver.bv_var(rname, 1);
            vars.insert(rname.clone(), ContractBvTerm::Bool(b.bits[0]));
            ret_bit_vars.push((rname.clone(), true, false, b.bits));
        } else if let Some((lo, _)) = type_bounds(&rt) {
            let signed = lo < 0;
            let raw = solver.bv_var(rname, 64);
            let widened = if signed {
                solver.bv_sign_extend(&raw, 1)
            } else {
                solver.bv_zero_extend(&raw, 1)
            };
            vars.insert(
                rname.clone(),
                ContractBvTerm::Int {
                    bv: widened,
                    orig_width: 64,
                    orig_signed: signed,
                },
            );
            ret_bit_vars.push((rname.clone(), false, signed, raw.bits));
        } else {
            return None;
        }
    }

    let ContractBvTerm::Bool(req_lit) =
        lower_contract_expr_dyn(&mut solver, &req_ast, &vars).ok()?
    else {
        return None;
    };
    let ContractBvTerm::Bool(ens_lit) =
        lower_contract_expr_dyn(&mut solver, &ens_ast, &vars).ok()?
    else {
        return None;
    };
    solver.assert_true(req_lit);
    solver.assert_true(solver.not(ens_lit));

    let is_composite = ret_expanded.len() > 1 || !ret_expanded.contains_key("result");
    let candidates: Vec<(&'static str, bool, i128)> = if is_composite {
        vec![("0", false, 0), ("Some(0)/Ok(0)", true, 0), ("1", true, 1)]
    } else {
        let (_, is_bool, is_signed, _) = &ret_bit_vars[0];
        if *is_bool {
            vec![("false", false, 0), ("true", true, 1)]
        } else if *is_signed {
            vec![("0", false, 0), ("1", true, 1), ("-1", true, -1)]
        } else {
            vec![("0", false, 0), ("1", true, 1)]
        }
    };

    for (label, bool_val, int_val) in candidates {
        let mut assumps = Vec::new();
        for (_rname, is_bool, _is_signed, bits) in &ret_bit_vars {
            if *is_bool {
                let lit = bits[0];
                assumps.push(if bool_val { lit } else { -lit });
            } else {
                let raw_bits = int_val as u128;
                for (i, &lit) in bits.iter().enumerate() {
                    let bit_set = i < 128 && ((raw_bits >> i) & 1) != 0;
                    assumps.push(if bit_set { lit } else { -lit });
                }
            }
        }
        match solver.solve_with_assumptions(
            &assumps,
            DEFAULT_MAX_CONFLICTS / 2,
            limits.timeout_ms.min(3_000),
            limits.cancel_token.as_ref(),
        ) {
            SatOutcome::Unsat => {
                if solver.verify_last_unsat_rup().is_err() {
                    return None;
                }
                let detail = if is_composite {
                    format!(
                        "trivial constant composite result={label} satisfies `requires => ensures` universally (cellproof-qfbv-cdcl+rup)"
                    )
                } else {
                    format!(
                        "trivial constant result={label} satisfies `requires => ensures` universally (cellproof-qfbv-cdcl+rup)"
                    )
                };
                return Some(if strict_spec {
                    WeakSpecVerdict::WeakSpecRefused {
                        trivial_constant: String::from(label),
                        detail,
                    }
                } else {
                    WeakSpecVerdict::WeakSpecWarning {
                        trivial_constant: String::from(label),
                        detail,
                    }
                });
            }
            SatOutcome::Sat(_) => {}
            SatOutcome::Unknown(_) => return None,
        }
    }
    Some(WeakSpecVerdict::Strong)
}

/// Generate up to `max_examples` distinct concrete witnesses for `spec.requires_expr` offline
/// using a single incremental `BvSolver` with model-blocking clauses.
pub fn explain_spec_witnesses_qfbv(
    spec: &ContractSpec,
    max_examples: usize,
    limits: &RunnerLimits,
) -> Option<Vec<BTreeMap<String, Val>>> {
    let req_ast = parse_predicate(&spec.requires_expr).ok()?;
    let expanded = expand_composite_params(&spec.params);
    if expanded.is_empty() {
        return None;
    }
    let mut solver = BvSolver::new();
    let vars = declare_math_params(&mut solver, &spec.params)?;
    let ContractBvTerm::Bool(req_lit) =
        lower_contract_expr_dyn(&mut solver, &req_ast, &vars).ok()?
    else {
        return None;
    };
    solver.assert_true(req_lit);

    let mut out = Vec::new();
    for _ in 0..max_examples.max(1) {
        let SatOutcome::Sat(model) = solver.solve(
            DEFAULT_MAX_CONFLICTS / 2,
            limits.timeout_ms.min(2_000),
            limits.cancel_token.as_ref(),
        ) else {
            break;
        };
        let mut witness = BTreeMap::new();
        let mut block_clause = Vec::new();
        for (name, ty) in &expanded {
            let t = ty.trim().to_ascii_lowercase();
            if t == "bool" || t == "boolean" {
                let b = solver.model_u64(&model, name).unwrap_or(0) != 0;
                witness.insert(name.clone(), Val::Bool(b));
            } else {
                let signed = type_bounds(&t).is_some_and(|(lo, _)| lo < 0);
                let v = solver.model_i128(&model, name, signed)?;
                witness.insert(name.clone(), Val::Int(v));
            }
            if let Some(bits) = solver.named_vars.get(name) {
                for &lit in bits {
                    let var = (lit.unsigned_abs() - 1) as usize;
                    let raw = model.get(var).copied().unwrap_or(false);
                    let val = if lit < 0 { !raw } else { raw };
                    block_clause.push(if val { -lit } else { lit });
                }
            }
        }
        if !matches!(eval_expr(&req_ast, &witness), Ok(Val::Bool(true))) {
            break;
        }
        if !out.contains(&witness) {
            out.push(witness);
        }
        if block_clause.is_empty() {
            break;
        }
        solver.add_clause(&block_clause);
    }
    (!out.is_empty()).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn qfbv_proves_algebraic_identities_and_div_rem_semantics() {
        // 1. Prove x + x == x << 1 across ALL 2^64 values (negation is UNSAT)
        let mut s = BvSolver::new();
        let x = s.bv_var("x", 64);
        let sum = s.bv_add(&x, &x);
        let one = s.bv_const(1, 64);
        let shl = s.bv_shl(&x, &one);
        let eq = s.bv_eq(&sum, &shl);
        s.assert_true(s.not(eq));
        assert_eq!(
            s.solve(DEFAULT_MAX_CONFLICTS, 5_000, None),
            SatOutcome::Unsat
        );

        // 2. Prove De Morgan ~(a & b) == (~a) | (~b)
        let mut s2 = BvSolver::new();
        let a = s2.bv_var("a", 64);
        let b = s2.bv_var("b", 64);
        let lhs = {
            let ab = s2.bv_and(&a, &b);
            s2.bv_not(&ab)
        };
        let rhs = {
            let na = s2.bv_not(&a);
            let nb = s2.bv_not(&b);
            s2.bv_or(&na, &nb)
        };
        let eq2 = s2.bv_eq(&lhs, &rhs);
        s2.assert_true(s2.not(eq2));
        assert_eq!(
            s2.solve(DEFAULT_MAX_CONFLICTS, 5_000, None),
            SatOutcome::Unsat
        );

        // 3. Prove 8-bit symbolic-by-symbolic udiv/urem identity across all 2^16 pairs:
        //    (b != 0) => (q * b + r == a && r <u b)
        let mut s3 = BvSolver::new();
        let da = s3.bv_var("a", 8);
        let db = s3.bv_var("b", 8);
        let z8 = s3.bv_const(0, 8);
        let b_nz = {
            let is_z = s3.bv_eq(&db, &z8);
            s3.not(is_z)
        };
        let (q, r) = s3.bv_udiv_urem(&da, &db);
        let qb = s3.bv_mul(&q, &db);
        let recon = s3.bv_add(&qb, &r);
        let eq_a = s3.bv_eq(&recon, &da);
        let r_lt = s3.bv_ult(&r, &db);
        let ok = s3.and(eq_a, r_lt);
        s3.assert_true(b_nz);
        s3.assert_true(s3.not(ok));
        assert_eq!(
            s3.solve(DEFAULT_MAX_CONFLICTS, 5_000, None),
            SatOutcome::Unsat
        );

        // 3b. Prove 8-bit signed sdiv/srem identity: (b != 0) => (q * b + r == a)
        let mut s3b = BvSolver::new();
        let sa = s3b.bv_var("a", 8);
        let sb = s3b.bv_var("b", 8);
        let z8b = s3b.bv_const(0, 8);
        let sb_nz = {
            let is_z = s3b.bv_eq(&sb, &z8b);
            s3b.not(is_z)
        };
        let (sq, sr) = s3b.bv_sdiv_srem(&sa, &sb);
        let sqb = s3b.bv_mul(&sq, &sb);
        let srecon = s3b.bv_add(&sqb, &sr);
        let seq_a = s3b.bv_eq(&srecon, &sa);
        s3b.assert_true(sb_nz);
        s3b.assert_true(s3b.not(seq_a));
        assert_eq!(
            s3b.solve(DEFAULT_MAX_CONFLICTS, 15_000, None),
            SatOutcome::Unsat
        );

        // 4. Verify SMT-LIB2 div-by-zero semantics: udiv(a, 0) == 0xffff, urem(a, 0) == a
        let mut s4 = BvSolver::new();
        let da4 = s4.bv_var("a", 16);
        let z4 = s4.bv_const(0, 16);
        let (q0, r0) = s4.bv_udiv_urem(&da4, &z4);
        let ones = s4.bv_const_ones(16);
        let q_ok = s4.bv_eq(&q0, &ones);
        let r_ok = s4.bv_eq(&r0, &da4);
        let both = s4.and(q_ok, r_ok);
        s4.assert_true(s4.not(both));
        assert_eq!(
            s4.solve(DEFAULT_MAX_CONFLICTS, 5_000, None),
            SatOutcome::Unsat
        );
    }

    #[test]
    fn qfbv_finds_exact_non_boundary_counterexamples_and_checks_weak_spec_offline() {
        // 1. Solve non-boundary equation: x * 7 == 91 && x > 10 -> x = 13
        let mut s = BvSolver::new();
        let x = s.bv_var("x", 64);
        let seven = s.bv_const(7, 64);
        let ninety_one = s.bv_const(91, 64);
        let ten = s.bv_const(10, 64);
        let prod = s.bv_mul(&x, &seven);
        let eq = s.bv_eq(&prod, &ninety_one);
        let gt = s.bv_ult(&ten, &x);
        s.assert_true(eq);
        s.assert_true(gt);
        let SatOutcome::Sat(model) = s.solve(DEFAULT_MAX_CONFLICTS, 5_000, None) else {
            panic!("expected SAT");
        };
        assert_eq!(s.model_u64(&model, "x"), Some(13));

        // 2. Catch hidden magic-constant backdoor: x == 0x1337_cafe
        let mut s2 = BvSolver::new();
        let x2 = s2.bv_var("x", 64);
        let magic = s2.bv_const(0x1337_cafe, 64);
        let hit = s2.bv_eq(&x2, &magic);
        s2.assert_true(hit);
        let SatOutcome::Sat(m2) = s2.solve(DEFAULT_MAX_CONFLICTS, 5_000, None) else {
            panic!("expected SAT");
        };
        assert_eq!(s2.model_u64(&m2, "x"), Some(0x1337_cafe));

        // 3. Offline vacuity & WeakSpec checks without Z3
        let spec_sat = ContractSpec {
            function: String::from("solve_div"),
            params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
            requires_expr: String::from("x * 7 == 91 && x > 10"),
            ensures_expr: String::from("result == x + 1"),
        };
        let vac = check_contract_non_vacuous_qfbv(&spec_sat, &RunnerLimits::default()).unwrap();
        assert!(vac.satisfiable);
        assert_eq!(vac.witness.unwrap().get("x"), Some(&Val::Int(13)));

        let spec_weak = ContractSpec {
            function: String::from("weak"),
            params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
            requires_expr: String::from("x <= 100"),
            ensures_expr: String::from("result >= 0"),
        };
        assert!(matches!(
            check_weak_spec_qfbv(&spec_weak, "u64", true, &RunnerLimits::default()).unwrap(),
            WeakSpecVerdict::WeakSpecRefused { .. }
        ));
    }

    #[test]
    fn qfbv_word_level_narrowing_solves_bounded_mul_div_fast_and_handles_spec_v2() {
        // 1. Bounded 64-bit mul + power-of-2 div/rem identity with effective width narrowing:
        //    For 10-bit zero-extended x in [0, 1023]: ((x * 8) / 8 == x) && ((x * 8) % 8 == 0)
        let start = Instant::now();
        let mut s = BvSolver::new();
        let x10 = s.bv_var("x10", 10);
        let x = s.bv_zero_extend(&x10, 54);
        assert_eq!(x.effective_unsigned_width(), 10);
        let eight = s.bv_const(8, 64);
        let prod = s.bv_mul(&x, &eight);
        let (q, r) = s.bv_udiv_urem(&prod, &eight);
        let zero = s.bv_const(0, 64);
        let ok_q = s.bv_eq(&q, &x);
        let ok_r = s.bv_eq(&r, &zero);
        let both = s.and(ok_q, ok_r);
        s.assert_true(s.not(both));
        assert_eq!(
            s.solve(DEFAULT_MAX_CONFLICTS, 2_000, None),
            SatOutcome::Unsat
        );
        assert!(
            start.elapsed().as_millis() < 500,
            "narrowed 64-bit mul/div should be instant"
        );

        // 2. Non-power-of-2 narrowed 64-bit symbolic division: for 8-bit zero-extended to 64-bit
        //    a, b (b != 0): (a/b)*b + (a%b) == a (without narrowing, 64-bit div*mul would time out!)
        let mut s2 = BvSolver::new();
        let a8 = s2.bv_var("a8", 8);
        let b8 = s2.bv_var("b8", 8);
        let a = s2.bv_zero_extend(&a8, 56);
        let b = s2.bv_zero_extend(&b8, 56);
        let z64 = s2.bv_const(0, 64);
        let b_nz = {
            let eq0 = s2.bv_eq(&b, &z64);
            s2.not(eq0)
        };
        let (q2, r2) = s2.bv_udiv_urem(&a, &b);
        let qb2 = s2.bv_mul(&q2, &b);
        let recon = s2.bv_add(&qb2, &r2);
        let ok2 = s2.bv_eq(&recon, &a);
        s2.assert_true(b_nz);
        s2.assert_true(s2.not(ok2));
        assert_eq!(
            s2.solve(DEFAULT_MAX_CONFLICTS, 5_000, None),
            SatOutcome::Unsat
        );

        // 3. Spec Language v2 non-vacuity & WeakSpec offline via cellproof-qfbv-cdcl
        let spec_v2 = ContractSpec {
            function: String::from("cap_attenuate"),
            params: BTreeMap::from([
                (
                    String::from("cap"),
                    String::from("{ rights: u64, badge: u64 }"),
                ),
                (String::from("arr"), String::from("[u64; 3]")),
            ]),
            requires_expr: String::from(
                "cap.rights <= 15 && forall(i, 0, 3, arr[i] <= 10) && arr.len == 3",
            ),
            ensures_expr: String::from(
                "result.rights == (cap.rights & 7) && result.badge == cap.badge",
            ),
        };
        let vac = check_contract_non_vacuous_qfbv(&spec_v2, &RunnerLimits::default()).unwrap();
        assert!(vac.satisfiable);
        assert_eq!(
            check_weak_spec_qfbv(
                &spec_v2,
                "{ rights: u64, badge: u64 }",
                true,
                &RunnerLimits::default(),
            )
            .unwrap(),
            WeakSpecVerdict::Strong
        );
    }
}
