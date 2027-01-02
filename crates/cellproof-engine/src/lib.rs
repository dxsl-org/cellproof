// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Tier-2 cross-platform (`std`, Pure Safe Rust, 0 C/C++ FFI) formal verification engine.
//!
//! Coordinates sandboxed verifier execution (`CommandRunner` over Host / WSL2 / Container / Mock),
//! untrusted bundle auditing (`bundle_guard`), SMT-LIB2 non-vacuity and `WeakSpec` mutation sanity
//! (`vacuity_smt`, `mutation_sanity`), filesystem Merkle freshness (`freshness`), Lean 4 kernel
//! replay (`lean_replay`), human-attested `PartialVerified` fallback (`manual_fallback`), and
//! multi-language verifier adapters (`adapters`).

#![forbid(unsafe_code)]

pub mod adapters;
pub mod binary_verify;
pub mod bug_hunt;
pub mod bundle_guard;
pub mod cegis;
pub mod compiler;
pub mod diff_fuzz;
pub mod freshness;
pub mod lean_replay;
pub mod manual_fallback;
pub mod mutation_sanity;
pub mod qfbv_solver;
pub mod runner;
pub mod source_fuzz;
pub mod source_qfbv;
pub mod spec_infer;
pub mod toolchain_pack;
pub mod vacuity_smt;
