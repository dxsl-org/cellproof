// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Independent `#![no_std]` + `alloc` Reverse Unit Propagation (RUP) UNSAT proof certificate
//! checker (`#![forbid(unsafe_code)]`, 0 external default dependencies).
//!
//! Removes the CDCL SAT solver (`cellproof-qfbv-cdcl`) from the Trusted Computing Base (TCB):
//! every `Unsat` proof emitted by `CdclSolver` / `BvSolver` is independently re-verified via
//! pure 2-watched-literal Boolean Constraint Propagation (BCP) before `V2` or `V3` is granted.

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

/// A self-contained RUP (Reverse Unit Propagation) UNSAT proof certificate.
///
/// Literals use standard DIMACS 1-based signed encoding (`+v` for positive, `-v` for negated,
/// `0` forbidden). `derived_clauses` MUST end with the empty clause `[]` certifying `⊥`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RupCertificate {
    pub num_vars: usize,
    pub original_clauses: Vec<Vec<i32>>,
    pub derived_clauses: Vec<Vec<i32>>,
}

/// Summary returned when an independent RUP check mathematically certifies UNSAT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RupVerifySummary {
    pub num_vars: usize,
    pub original_clause_count: usize,
    pub derived_clause_count: usize,
    pub propagations: usize,
}

/// Error returned when a RUP proof certificate is malformed, incomplete, or forged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RupError {
    pub code: &'static str,
    pub step: usize,
    pub detail: String,
}

impl RupError {
    pub fn new(code: &'static str, step: usize, detail: impl Into<String>) -> Self {
        Self {
            code,
            step,
            detail: detail.into(),
        }
    }
}

impl core::fmt::Display for RupError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "[{}] (step {}): {}", self.code, self.step, self.detail)
    }
}

#[inline]
fn encode_lit(signed: i32, num_vars: usize, step: usize) -> Result<u32, RupError> {
    if signed == 0 {
        return Err(RupError::new(
            "MalformedRupCertificate",
            step,
            "literal 0 is forbidden in DIMACS/RUP clauses",
        ));
    }
    let var_1based = signed.unsigned_abs() as usize;
    if var_1based > num_vars {
        return Err(RupError::new(
            "MalformedRupCertificate",
            step,
            format!("literal {signed} exceeds declared num_vars={num_vars}"),
        ));
    }
    let var = (var_1based - 1) as u32;
    Ok((var << 1) | u32::from(signed < 0))
}

#[inline]
fn lit_var(lit: u32) -> usize {
    (lit >> 1) as usize
}

#[inline]
fn lit_is_neg(lit: u32) -> bool {
    (lit & 1) != 0
}

#[inline]
fn lit_not(lit: u32) -> u32 {
    lit ^ 1
}

struct RupChecker {
    clauses: Vec<Vec<u32>>,
    watches: Vec<Vec<usize>>,
    assigns: Vec<Option<bool>>,
    trail: Vec<u32>,
    qhead: usize,
    propagations: usize,
    root_conflict: bool,
}

impl RupChecker {
    fn new(num_vars: usize) -> Self {
        Self {
            clauses: Vec::new(),
            watches: vec![Vec::new(); num_vars.saturating_mul(2)],
            assigns: vec![None; num_vars],
            trail: Vec::with_capacity(num_vars),
            qhead: 0,
            propagations: 0,
            root_conflict: false,
        }
    }

    #[inline]
    fn lit_val(&self, lit: u32) -> Option<bool> {
        self.assigns[lit_var(lit)].map(|v| v ^ lit_is_neg(lit))
    }

    fn enqueue(&mut self, lit: u32) -> bool {
        let v = lit_var(lit);
        let val = !lit_is_neg(lit);
        if let Some(existing) = self.assigns[v] {
            return existing == val;
        }
        self.assigns[v] = Some(val);
        self.trail.push(lit);
        true
    }

    /// Runs 2-watched-literal BCP. Returns `true` if a conflict is derived.
    fn propagate(&mut self) -> bool {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            self.propagations += 1;

            let false_lit = lit_not(p);
            let false_idx = false_lit as usize;
            let ws = core::mem::take(&mut self.watches[false_idx]);
            let mut keep = Vec::with_capacity(ws.len());
            let mut conflict = false;

            for (i, &cid) in ws.iter().enumerate() {
                if self.clauses[cid][0] == false_lit {
                    self.clauses[cid].swap(0, 1);
                }
                let first = self.clauses[cid][0];
                if self.lit_val(first) == Some(true) {
                    keep.push(cid);
                    continue;
                }

                let mut moved = false;
                let clen = self.clauses[cid].len();
                for k in 2..clen {
                    let cand = self.clauses[cid][k];
                    if self.lit_val(cand) != Some(false) {
                        self.clauses[cid].swap(1, k);
                        self.watches[cand as usize].push(cid);
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }

                keep.push(cid);
                if self.lit_val(first) == Some(false) {
                    keep.extend_from_slice(&ws[i + 1..]);
                    conflict = true;
                    break;
                }
                if !self.enqueue(first) {
                    keep.extend_from_slice(&ws[i + 1..]);
                    conflict = true;
                    break;
                }
            }
            if !self.watches[false_idx].is_empty() {
                keep.extend_from_slice(&self.watches[false_idx]);
            }
            self.watches[false_idx] = keep;

            if conflict {
                self.qhead = self.trail.len();
                return true;
            }
        }
        false
    }

    fn backtrack_to(&mut self, saved_trail: usize) {
        while self.trail.len() > saved_trail {
            let lit = self.trail.pop().unwrap();
            self.assigns[lit_var(lit)] = None;
        }
        self.qhead = saved_trail;
    }

    /// Add a clause permanently at decision level 0 (original or already RUP-verified).
    fn add_root_clause(&mut self, encoded: &[u32]) {
        if self.root_conflict {
            return;
        }
        let mut lits = Vec::with_capacity(encoded.len());
        for &lit in encoded {
            match self.lit_val(lit) {
                Some(true) => return, // Already satisfied at level 0.
                Some(false) => continue,
                None => {}
            }
            if lits.contains(&lit_not(lit)) {
                return; // Tautology.
            }
            if !lits.contains(&lit) {
                lits.push(lit);
            }
        }
        match lits.len() {
            0 => {
                self.root_conflict = true;
            }
            1 => {
                if !self.enqueue(lits[0]) || self.propagate() {
                    self.root_conflict = true;
                }
            }
            _ => {
                let cid = self.clauses.len();
                let w0 = lits[0] as usize;
                let w1 = lits[1] as usize;
                self.clauses.push(lits);
                self.watches[w0].push(cid);
                self.watches[w1].push(cid);
            }
        }
    }

    /// Check that `encoded` is a Reverse Unit Propagation (RUP) consequence of the current
    /// clause database: assuming `¬l` for every `l ∈ encoded` must yield a BCP conflict.
    fn check_rup(&mut self, encoded: &[u32]) -> bool {
        if self.root_conflict {
            return true;
        }
        let saved_trail = self.trail.len();
        let mut conflict = false;
        for &lit in encoded {
            if !self.enqueue(lit_not(lit)) {
                conflict = true;
                break;
            }
        }
        if !conflict {
            conflict = self.propagate();
        }
        self.backtrack_to(saved_trail);
        conflict
    }
}

/// Independently verify a RUP UNSAT proof certificate using pure 2-watched-literal BCP.
///
/// Fails closed (`Err(RupError)`) if:
/// - Any literal is `0` or out of `1..=cert.num_vars`,
/// - Any derived clause fails Reverse Unit Propagation against prior clauses, or
/// - The derivation does not conclude with the empty clause `[]`.
pub fn verify_rup_unsat(cert: &RupCertificate) -> Result<RupVerifySummary, RupError> {
    if cert.derived_clauses.is_empty() {
        return Err(RupError::new(
            "IncompleteRupProof",
            0,
            "RUP certificate has no derived clauses (must conclude with empty clause [])",
        ));
    }
    if !cert.derived_clauses.last().is_some_and(Vec::is_empty) {
        return Err(RupError::new(
            "IncompleteRupProof",
            cert.derived_clauses.len().saturating_sub(1),
            "RUP certificate does not conclude with empty clause []",
        ));
    }

    let mut checker = RupChecker::new(cert.num_vars);

    for (idx, raw) in cert.original_clauses.iter().enumerate() {
        let mut enc = Vec::with_capacity(raw.len());
        for &s in raw {
            enc.push(encode_lit(s, cert.num_vars, idx)?);
        }
        checker.add_root_clause(&enc);
    }
    if !checker.root_conflict && checker.propagate() {
        checker.root_conflict = true;
    }

    for (step, raw) in cert.derived_clauses.iter().enumerate() {
        let mut enc = Vec::with_capacity(raw.len());
        for &s in raw {
            enc.push(encode_lit(s, cert.num_vars, step)?);
        }
        if !checker.check_rup(&enc) {
            return Err(RupError::new(
                "InvalidRupStep",
                step,
                format!("derived clause at step {step} failed Reverse Unit Propagation"),
            ));
        }
        if enc.is_empty() {
            checker.root_conflict = true;
        } else {
            checker.add_root_clause(&enc);
        }
    }

    if !checker.root_conflict {
        return Err(RupError::new(
            "IncompleteRupProof",
            cert.derived_clauses.len(),
            "RUP proof did not derive a root conflict",
        ));
    }

    Ok(RupVerifySummary {
        num_vars: cert.num_vars,
        original_clause_count: cert.original_clauses.len(),
        derived_clause_count: cert.derived_clauses.len(),
        propagations: checker.propagations,
    })
}

/// Compute a canonical domain-separated SHA-256 hex digest of a `RupCertificate`
/// for optional attachment to proof receipts / audit logs.
#[cfg(any(feature = "receipt-json", feature = "signing"))]
pub fn rup_certificate_sha256_hex(cert: &RupCertificate) -> String {
    use sha2::{Digest, Sha256};

    let mut h = Sha256::new();
    h.update(b"CELLPROOF-RUP-CERT-V1\0");
    h.update((cert.num_vars as u64).to_le_bytes());
    h.update((cert.original_clauses.len() as u64).to_le_bytes());
    for cl in &cert.original_clauses {
        h.update((cl.len() as u32).to_le_bytes());
        for &lit in cl {
            h.update(lit.to_le_bytes());
        }
    }
    h.update((cert.derived_clauses.len() as u64).to_le_bytes());
    for cl in &cert.derived_clauses {
        h.update((cl.len() as u32).to_le_bytes());
        for &lit in cl {
            h.update(lit.to_le_bytes());
        }
    }
    let digest: [u8; 32] = h.finalize().into();
    crate::receipt::hex_encode(&digest)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn verifies_valid_rup_proof_and_rejects_forged_or_incomplete_proofs() {
        // Pigeonhole / classic 2-var UNSAT: (1 v 2) & (1 v -2) & (-1 v 2) & (-1 v -2)
        // Derived: [1] (from assuming -1 -> 2 and -2 conflict), then [] (from -1 and 1 conflict)
        let valid = RupCertificate {
            num_vars: 2,
            original_clauses: vec![vec![1, 2], vec![1, -2], vec![-1, 2], vec![-1, -2]],
            derived_clauses: vec![vec![1], vec![]],
        };
        let summary = verify_rup_unsat(&valid).expect("valid RUP proof must verify");
        assert_eq!(summary.original_clause_count, 4);
        assert_eq!(summary.derived_clause_count, 2);
        assert!(summary.propagations > 0);

        // Forged proof on SAT formula: (1 v 2) & (-1 v 2) is SAT (x2 = true), claiming [-2] then []
        let forged = RupCertificate {
            num_vars: 2,
            original_clauses: vec![vec![1, 2], vec![-1, 2]],
            derived_clauses: vec![vec![-2], vec![]],
        };
        let err = verify_rup_unsat(&forged).unwrap_err();
        assert_eq!(err.code, "InvalidRupStep");
        assert_eq!(err.step, 0);

        // Incomplete proof missing trailing empty clause []
        let incomplete = RupCertificate {
            num_vars: 2,
            original_clauses: vec![vec![1, 2], vec![1, -2], vec![-1, 2], vec![-1, -2]],
            derived_clauses: vec![vec![1]],
        };
        assert_eq!(
            verify_rup_unsat(&incomplete).unwrap_err().code,
            "IncompleteRupProof"
        );

        // Malformed literal 0 or out-of-range variable
        let bad_lit = RupCertificate {
            num_vars: 2,
            original_clauses: vec![vec![1, 3]],
            derived_clauses: vec![vec![]],
        };
        assert_eq!(
            verify_rup_unsat(&bad_lit).unwrap_err().code,
            "MalformedRupCertificate"
        );
    }

    #[test]
    fn verifies_multi_step_3var_rup_chain() {
        // Formula: (1 v 2), (-1 v 3), (-2 v 3), (-3 v 1), (-3 v -1)
        // RUP step 0: [3] (assume -3 -> -1 from (-1 v 3), -2 from (-2 v 3), conflict on (1 v 2))
        // RUP step 1: [] (3 is unit -> (-3 v 1) gives 1, (-3 v -1) conflicts!)
        let cert = RupCertificate {
            num_vars: 3,
            original_clauses: vec![
                vec![1, 2],
                vec![-1, 3],
                vec![-2, 3],
                vec![-3, 1],
                vec![-3, -1],
            ],
            derived_clauses: vec![vec![3], vec![]],
        };
        assert!(verify_rup_unsat(&cert).is_ok());

        // Skipping intermediate RUP step [3] and claiming [] directly MUST fail because BCP alone
        // without [3] cannot derive conflict from 2-literal clauses!
        let skipped = RupCertificate {
            num_vars: 3,
            original_clauses: cert.original_clauses,
            derived_clauses: vec![vec![]],
        };
        assert_eq!(
            verify_rup_unsat(&skipped).unwrap_err().code,
            "InvalidRupStep"
        );
    }
}
