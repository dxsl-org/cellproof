// SPDX-License-Identifier: Apache-2.0 OR MIT

use super::*;
use crate::adapters::AdapterRegistry;
use crate::runner::{MockRunner, RunnerLimits};
use cellproof_core::vacuity_ast::ContractSpec;

fn make_ctx(
    lang: &str,
    entry: std::path::PathBuf,
    fn_name: &str,
    params: &[(&str, &str)],
    ret_ty: &str,
    req: &str,
    ens: &str,
) -> VerifyRequestContext {
    let mut pmap = BTreeMap::new();
    let mut order = Vec::new();
    for &(k, v) in params {
        pmap.insert(k.to_string(), v.to_string());
        order.push(k.to_string());
    }
    VerifyRequestContext {
        language: lang.to_string(),
        entry_file: entry,
        function_name: fn_name.to_string(),
        contract: ContractSpec {
            function: fn_name.to_string(),
            params: pmap,
            requires_expr: req.to_string(),
            ensures_expr: ens.to_string(),
        },
        param_order: order,
        return_type: ret_ty.to_string(),
        strict_spec: true,
        unwind: 16,
        lean_model_path: None,
        theorem_name: None,
        v4_spec_path: None,
        v4_spec_sha256: None,
        v4_proof_path: None,
        v4_auto: false,
        x86_lean_pkg_dir: None,
        binary_artifact: None,
        callee_contracts: BTreeMap::new(),
        limits: RunnerLimits::default(),
    }
}

#[test]
fn offline_source_qfbv_proves_and_refutes_python_monty_with_zero_external_tools() {
    let tmp = tempfile::tempdir().unwrap();
    let py_ok = tmp.path().join("quota.py");
    std::fs::write(
        &py_ok,
        "def debit(balance: int, amount: int) -> int:\n    if amount > balance:\n        return 0\n    elif amount == 0:\n        return balance\n    else:\n        return balance - amount\n",
    )
    .unwrap();

    let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);
    let ctx_ok = make_ctx(
        "python",
        py_ok,
        "debit",
        &[("balance", "int"), ("amount", "int")],
        "int",
        "balance >= 0 && balance <= 1000 && amount >= 0 && amount <= 1000",
        "((amount > balance) ==> (result == 0)) && ((amount <= balance) ==> (result == balance - amount))",
    );
    let res = AdapterRegistry::verify(&empty_mock, &ctx_ok);
    assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
    assert_eq!(res.assurance_level, "V2");
    assert_eq!(res.verifier_tool, "cellproof-source-qfbv");

    // Buggy Python with magic backdoor caught with exact counterexample
    let py_bug = tmp.path().join("bug.py");
    std::fs::write(
        &py_bug,
        "def safe_div(a: int, b: int) -> int:\n    if a == 42:\n        return 999\n    return a // b\n",
    )
    .unwrap();
    let ctx_bug = make_ctx(
        "python",
        py_bug,
        "safe_div",
        &[("a", "int"), ("b", "int")],
        "int",
        "a >= 0 && a <= 100 && b >= 1 && b <= 10",
        "result == a / b",
    );
    let res_bug = AdapterRegistry::verify(&empty_mock, &ctx_bug);
    assert_eq!(res_bug.status, AdapterStatus::Counterexample);
    assert_eq!(
        res_bug.counterexamples[0]
            .inputs
            .get("a")
            .map(String::as_str),
        Some("42")
    );
}

#[test]
fn offline_source_qfbv_proves_rust_zig_c_ts_loops_helpers_and_catches_overflow() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);

    // 1. Rust with intra-file helper + bounded `for` loop
    let rs_ok = tmp.path().join("sum_upto.rs");
    std::fs::write(
        &rs_ok,
        "fn step_add(acc: u64, v: u64) -> u64 { acc.wrapping_add(v) }\npub fn sum_upto(n: u64) -> u64 {\n    let mut s: u64 = 0;\n    for i in 0..n {\n        s = step_add(s, 2);\n    }\n    s\n}\n",
    )
    .unwrap();
    let r_rs = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_ok,
            "sum_upto",
            &[("n", "u64")],
            "u64",
            "n <= 8",
            "result == n * 2",
        ),
    );
    assert_eq!(
        r_rs.status,
        AdapterStatus::Proved,
        "raw={}",
        r_rs.raw_output
    );
    assert_eq!(r_rs.assurance_level, "V2");

    // Rust checked overflow trap caught when `requires` allows u64::MAX
    let rs_ovf = tmp.path().join("ovf.rs");
    std::fs::write(&rs_ovf, "pub fn inc(x: u64) -> u64 { x + 1 }\n").unwrap();
    let r_ovf = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_ovf,
            "inc",
            &[("x", "u64")],
            "u64",
            "x >= 0",
            "result == x + 1",
        ),
    );
    assert_eq!(r_ovf.status, AdapterStatus::Counterexample);
    assert!(
        r_ovf.counterexamples[0]
            .property_violated
            .contains("overflow"),
        "got: {}",
        r_ovf.counterexamples[0].property_violated
    );

    // 2. Zig without `.zean.lean` proved offline at V2!
    let zig_ok = tmp.path().join("clamp.zig");
    std::fs::write(
        &zig_ok,
        "pub fn clamp(x: u64, cap: u64) u64 {\n    if (x > cap) { return cap; }\n    return x;\n}\n",
    )
    .unwrap();
    let r_zig = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "zig",
            zig_ok,
            "clamp",
            &[("x", "u64"), ("cap", "u64")],
            "u64",
            "cap <= 1000",
            "result == min(x, cap)",
        ),
    );
    assert_eq!(
        r_zig.status,
        AdapterStatus::Proved,
        "raw={}",
        r_zig.raw_output
    );
    assert_eq!(r_zig.assurance_level, "V2");

    // 3. C11 function proved offline at V2!
    let c_ok = tmp.path().join("fee.c");
    std::fs::write(
        &c_ok,
        "#include <stdint.h>\nuint64_t apply_fee(uint64_t amt, uint64_t fee) {\n    if (fee >= amt) { return 0; }\n    return amt - fee;\n}\n",
    )
    .unwrap();
    let r_c = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "c",
            c_ok,
            "apply_fee",
            &[("amt", "u64"), ("fee", "u64")],
            "u64",
            "amt <= 10000 && fee <= 10000",
            "((fee >= amt) ==> (result == 0)) && ((fee < amt) ==> (result == amt - fee))",
        ),
    );
    assert_eq!(r_c.status, AdapterStatus::Proved, "raw={}", r_c.raw_output);

    // 4. TypeScript `ts_pure` bigint proved offline with zero Z3!
    let ts_ok = tmp.path().join("clamp.ts");
    std::fs::write(
        &ts_ok,
        "export function clamp(x: bigint, cap: bigint): bigint {\n    return x > cap ? cap : x;\n}\n",
    )
    .unwrap();
    let r_ts = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "typescript",
            ts_ok,
            "clamp",
            &[("x", "bigint"), ("cap", "bigint")],
            "bigint",
            "x >= 0 && cap >= 0 && x <= 1000 && cap <= 1000",
            "result == min(x, cap)",
        ),
    );
    assert_eq!(
        r_ts.status,
        AdapterStatus::Proved,
        "raw={}",
        r_ts.raw_output
    );
    assert_eq!(r_ts.assurance_level, "V2");
}

#[test]
fn offline_source_qfbv_proves_cross_file_helpers_match_switch_and_array_bounds() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);

    // 1. Cross-file Rust `mod helper;` + `match` expression with range pattern
    std::fs::write(
        tmp.path().join("helper.rs"),
        "pub fn bump(x: u64) -> u64 { x.wrapping_add(10) }\n",
    )
    .unwrap();
    let rs_main = tmp.path().join("lib.rs");
    std::fs::write(
        &rs_main,
        "mod helper;\npub fn tier_fee(tier: u64) -> u64 {\n    match tier {\n        0 => 0,\n        1..=2 => helper::bump(tier),\n        _ => 100,\n    }\n}\n",
    )
    .unwrap();
    let r_match = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_main,
            "tier_fee",
            &[("tier", "u64")],
            "u64",
            "tier <= 5",
            "((tier == 0) ==> (result == 0)) && (((tier >= 1) && (tier <= 2)) ==> (result == tier + 10)) && ((tier > 2) ==> (result == 100))",
        ),
    );
    assert_eq!(
        r_match.status,
        AdapterStatus::Proved,
        "raw={}",
        r_match.raw_output
    );

    // 2. Cross-file Python `from util import double_val` + `match` statement
    std::fs::write(
        tmp.path().join("util.py"),
        "def double_val(x: int) -> int:\n    return x * 2\n",
    )
    .unwrap();
    let py_main = tmp.path().join("app.py");
    std::fs::write(
        &py_main,
        "from util import double_val\ndef score(k: int) -> int:\n    match k:\n        case 0:\n            return 1\n        case 1 | 2:\n            return double_val(k)\n        case _:\n            return 9\n",
    )
    .unwrap();
    let r_py_match = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "python",
            py_main,
            "score",
            &[("k", "int")],
            "int",
            "k >= 0 && k <= 5",
            "((k == 0) ==> (result == 1)) && (((k == 1) || (k == 2)) ==> (result == k * 2)) && ((k >= 3) ==> (result == 9))",
        ),
    );
    assert_eq!(
        r_py_match.status,
        AdapterStatus::Proved,
        "raw={}",
        r_py_match.raw_output
    );

    // 3. C fixed array read/write with automatic OOB safety trap
    let c_arr = tmp.path().join("table.c");
    std::fs::write(
        &c_arr,
        "#include <stdint.h>\nuint64_t lookup(uint64_t idx, uint64_t bonus) {\n    uint64_t arr[4] = {10, 20, 30, 40};\n    arr[1] = 20 + bonus;\n    return arr[idx];\n}\n",
    )
    .unwrap();
    let r_ok = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "c",
            c_arr.clone(),
            "lookup",
            &[("idx", "u64"), ("bonus", "u64")],
            "u64",
            "idx <= 3 && bonus <= 10",
            "((idx == 1) ==> (result == 20 + bonus)) && ((idx != 1) ==> (result == (idx + 1) * 10))",
        ),
    );
    assert_eq!(
        r_ok.status,
        AdapterStatus::Proved,
        "raw={}",
        r_ok.raw_output
    );

    // Out-of-bounds `idx == 4` must be caught with exact counterexample!
    let r_oob = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "c",
            c_arr,
            "lookup",
            &[("idx", "u64"), ("bonus", "u64")],
            "u64",
            "idx <= 4 && bonus <= 10",
            "((idx == 1) ==> (result == 20 + bonus)) && ((idx != 1) ==> (result == (idx + 1) * 10))",
        ),
    );
    assert_eq!(r_oob.status, AdapterStatus::Counterexample);
    assert!(
        r_oob.counterexamples[0]
            .property_violated
            .contains("out of bounds"),
        "got: {}",
        r_oob.counterexamples[0].property_violated
    );
    assert_eq!(
        r_oob.counterexamples[0]
            .inputs
            .get("idx")
            .map(String::as_str),
        Some("4")
    );
}

#[test]
fn offline_source_qfbv_proves_structs_mut_old_and_forall_arrays() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);

    // 1. Rust struct parameter + struct literal return (`CapRights`)
    let rs_struct_path = tmp.path().join("cap.rs");
    std::fs::write(
        &rs_struct_path,
        r#"
pub struct CapRights {
pub rights: u64,
pub badge: u64,
}
pub fn attenuate(cap: CapRights, mask: u64) -> CapRights {
CapRights {
    rights: cap.rights & mask,
    badge: cap.badge,
}
}
"#,
    )
    .unwrap();
    let r_struct = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_struct_path,
            "attenuate",
            &[("cap", "{ rights: u64, badge: u64 }"), ("mask", "u64")],
            "{ rights: u64, badge: u64 }",
            "cap.rights <= 255 && mask <= 255",
            "result.rights == (cap.rights & mask) && result.badge == cap.badge",
        ),
    );
    assert_eq!(
        r_struct.status,
        AdapterStatus::Proved,
        "struct failed: {}",
        r_struct.raw_output
    );
    assert_eq!(r_struct.assurance_level, "V2");

    // 2. C mutable pointer parameter with `old(balance)` pre/post state contract
    let c_mut_path = tmp.path().join("debit.c");
    std::fs::write(
        &c_mut_path,
        r#"
#include <stdint.h>
uint64_t debit_mut(uint64_t *balance, uint64_t amount) {
if (amount > *balance) {
    return 0;
}
*balance = *balance - amount;
return 1;
}
"#,
    )
    .unwrap();
    let r_mut = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "c",
            c_mut_path,
            "debit_mut",
            &[("balance", "*mut u64"), ("amount", "u64")],
            "u64",
            "balance <= 1000 && amount <= 1000",
            "((amount > old(balance)) ==> (result == 0 && balance == old(balance))) && ((amount <= old(balance)) ==> (result == 1 && balance == old(balance) - amount))",
        ),
    );
    assert_eq!(
        r_mut.status,
        AdapterStatus::Proved,
        "mut ptr old() failed: {}",
        r_mut.raw_output
    );

    // 3. Rust mutable fixed-size array with `forall(i, 0, 3, ...)`
    let rs_arr_path = tmp.path().join("inc_all.rs");
    std::fs::write(
        &rs_arr_path,
        r#"
pub fn inc_all(buf: &mut [u64; 3]) -> u64 {
let mut i: u64 = 0;
while i < 3 {
    buf[i] = buf[i] + 1;
    i += 1;
}
buf[0] + buf[1] + buf[2]
}
"#,
    )
    .unwrap();
    let r_arr = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_arr_path,
            "inc_all",
            &[("buf", "&mut [u64; 3]")],
            "u64",
            "forall(i, 0, 3, buf[i] <= 100)",
            "forall(i, 0, 3, buf[i] == old(buf[i]) + 1) && result == old(buf[0]) + old(buf[1]) + old(buf[2]) + 3",
        ),
    );
    assert_eq!(
        r_arr.status,
        AdapterStatus::Proved,
        "forall array failed: {}",
        r_arr.raw_output
    );
}

#[test]
fn source_qfbv_proves_rust_option_result_try_zig_optionals_and_enums_offline() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);

    // 1. Rust Result<u64, u32> + Option<u64> + `?` try operator + `if let` + `match` + Rust enum
    let rs_adt = tmp.path().join("cap_checked.rs");
    std::fs::write(
        &rs_adt,
        r#"
pub enum ErrCode {
    ZeroDiv = 1,
    Denied = 2,
}

fn checked_sub_cap(balance: u64, amount: u64) -> Result<u64, u32> {
    if amount > balance {
        return Err(ErrCode::Denied as u32);
    }
    Ok(balance - amount)
}

pub fn charge_with_fee(balance: u64, amount: u64, fee: Option<u64>) -> Result<u64, u32> {
    let f = match fee {
        Some(v) => v,
        None => 0,
    };
    let after_amt = checked_sub_cap(balance, amount)?;
    let after_fee = checked_sub_cap(after_amt, f)?;
    Ok(after_fee)
}

pub fn unsafe_unwrap_opt(x: Option<u64>) -> u64 {
    x.unwrap()
}
"#,
    )
    .unwrap();

    let r_res = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_adt.clone(),
            "charge_with_fee",
            &[
                ("balance", "u64"),
                ("amount", "u64"),
                ("fee", "Option<u64>"),
            ],
            "Result<u64, u32>",
            "balance <= 1000 && amount <= 1000 && fee.value <= 100",
            "((!fee.is_some && amount <= balance) ==> (result == Ok(balance - amount))) && ((fee.is_some && amount <= balance && fee.value <= balance - amount) ==> (result == Ok(balance - amount - fee.value))) && ((amount > balance || (fee.is_some && fee.value > balance - amount)) ==> (result == Err(2)))",
        ),
    );
    assert_eq!(
        r_res.status,
        AdapterStatus::Proved,
        "Rust Result + ? + Option + enum failed: {}",
        r_res.raw_output
    );
    assert_eq!(r_res.assurance_level, "V2");

    // Unchecked `.unwrap()` on `Option<u64>` MUST be caught as a Counterexample when `is_some == false`
    let r_unwrap_bad = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_adt,
            "unsafe_unwrap_opt",
            &[("x", "Option<u64>")],
            "u64",
            "x.value <= 100",
            "result == x.value",
        ),
    );
    assert_eq!(
        r_unwrap_bad.status,
        AdapterStatus::Counterexample,
        "expected unwrap panic counterexample, got: {:?}",
        r_unwrap_bad
    );

    // 2. Zig `?u64` optional + implicit `T -> ?T` return + `null` + `orelse` + `if (opt) |v|` + Zig enum
    let zig_opt = tmp.path().join("quota_opt.zig");
    std::fs::write(
        &zig_opt,
        r#"
const Mode = enum(u8) {
    strict = 0,
    clamp = 1,
};

pub fn safe_debit(balance: u64, amount: u64, mode: u64) ?u64 {
    if (mode == .strict) {
        if (amount > balance) {
            return null;
        }
        return balance - amount;
    }
    if (amount > balance) {
        return 0;
    }
    return balance - amount;
}

pub fn unwrap_or_add(opt: ?u64, fallback: u64) u64 {
    if (opt) |v| {
        return v + 1;
    } else {
        return fallback;
    }
}

pub fn use_orelse(opt: ?u64, fallback: u64) u64 {
    const val = opt orelse fallback;
    return val;
}
"#,
    )
    .unwrap();

    let r_zopt = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "zig",
            zig_opt.clone(),
            "safe_debit",
            &[("balance", "u64"), ("amount", "u64"), ("mode", "u64")],
            "?u64",
            "balance <= 500 && amount <= 500 && mode <= 1",
            "((mode == 0 && amount > balance) ==> (result == None)) && ((mode == 1 && amount > balance) ==> (result == Some(0))) && ((amount <= balance) ==> (result == Some(balance - amount)))",
        ),
    );
    assert_eq!(
        r_zopt.status,
        AdapterStatus::Proved,
        "Zig ?u64 + enum failed: {}",
        r_zopt.raw_output
    );

    let r_zif = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "zig",
            zig_opt.clone(),
            "unwrap_or_add",
            &[("opt", "?u64"), ("fallback", "u64")],
            "u64",
            "opt.value <= 100 && fallback <= 100",
            "(opt.is_some ==> (result == opt.value + 1)) && (opt.is_none ==> (result == fallback))",
        ),
    );
    assert_eq!(
        r_zif.status,
        AdapterStatus::Proved,
        "Zig if (opt) |v| failed: {}",
        r_zif.raw_output
    );

    let r_zorelse = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "zig",
            zig_opt,
            "use_orelse",
            &[("opt", "?u64"), ("fallback", "u64")],
            "u64",
            "opt.value <= 100 && fallback <= 100",
            "(opt.is_some ==> (result == opt.value)) && (opt.is_none ==> (result == fallback))",
        ),
    );
    assert_eq!(
        r_zorelse.status,
        AdapterStatus::Proved,
        "Zig orelse failed: {}",
        r_zorelse.raw_output
    );

    // 3. C enum switch
    let c_enum = tmp.path().join("status.c");
    std::fs::write(
        &c_enum,
        r#"
#include <stdint.h>
typedef enum {
    ST_OK = 0,
    ST_RETRY = 1,
    ST_DENY = 2
} Status;

uint64_t status_weight(uint64_t s) {
    switch (s) {
        case ST_OK: return 10;
        case ST_RETRY: return 20;
        case ST_DENY: return 30;
        default: return 0;
    }
}
"#,
    )
    .unwrap();
    let r_cenum = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "c",
            c_enum,
            "status_weight",
            &[("s", "u64")],
            "u64",
            "s <= 3",
            "((s == 0) ==> (result == 10)) && ((s == 1) ==> (result == 20)) && ((s == 2) ==> (result == 30)) && ((s == 3) ==> (result == 0))",
        ),
    );
    assert_eq!(
        r_cenum.status,
        AdapterStatus::Proved,
        "C enum switch failed: {}",
        r_cenum.raw_output
    );
}

#[test]
fn source_qfbv_c_promotion_shift_bounds_and_modular_callee_summaries() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);

    // 1. C integer promotion: `uint8_t a + uint8_t b` promotes to `int` (i32) -> 200 + 200 == 400 (no u8 wrap)
    let c_prom = tmp.path().join("prom.c");
    std::fs::write(
        &c_prom,
        r#"
#include <stdint.h>
int32_t sum_bytes(uint8_t a, uint8_t b) {
    return a + b;
}
int32_t neg_byte(uint8_t a) {
    return -a;
}
"#,
    )
    .unwrap();
    let r_prom = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "c",
            c_prom.clone(),
            "sum_bytes",
            &[("a", "u8"), ("b", "u8")],
            "i32",
            "true",
            "result == a + b",
        ),
    );
    assert_eq!(
        r_prom.status,
        AdapterStatus::Proved,
        "raw={}",
        r_prom.raw_output
    );
    let r_neg = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "c",
            c_prom,
            "neg_byte",
            &[("a", "u8")],
            "i32",
            "true",
            "result == -a",
        ),
    );
    assert_eq!(
        r_neg.status,
        AdapterStatus::Proved,
        "raw={}",
        r_neg.raw_output
    );

    // 2. Shift-count bounds safety check: `1u32 << sh` MUST fail when sh >= 32 is allowed, and pass when sh < 32
    let rs_sh = tmp.path().join("sh.rs");
    std::fs::write(&rs_sh, "pub fn bit_mask(sh: u32) -> u32 { 1u32 << sh }\n").unwrap();
    let r_sh_bad = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_sh.clone(),
            "bit_mask",
            &[("sh", "u32")],
            "u32",
            "sh <= 32",
            "result == (1 << sh)",
        ),
    );
    assert_eq!(
        r_sh_bad.status,
        AdapterStatus::Counterexample,
        "expected shift overflow counterexample at sh=32, got: {}",
        r_sh_bad.raw_output
    );
    let r_sh_ok = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_sh,
            "bit_mask",
            &[("sh", "u32")],
            "u32",
            "sh < 32",
            "result == (1 << sh)",
        ),
    );
    assert_eq!(
        r_sh_ok.status,
        AdapterStatus::Proved,
        "raw={}",
        r_sh_ok.raw_output
    );

    // 3. Modular inter-procedural call summary: `caller` calls external/summarized `clamp_budget`
    //    WITHOUT needing `clamp_budget` body inlined (O(1) summary), catches violated callee requires!
    let rs_mod = tmp.path().join("modular.rs");
    std::fs::write(
        &rs_mod,
        "pub fn alloc_budget(req: u64, lim: u64) -> u64 { clamp_budget(req, lim) }\n",
    )
    .unwrap();
    let summary = crate::adapters::CalleeContractSummary {
        contract: ContractSpec {
            function: String::from("clamp_budget"),
            params: BTreeMap::from([
                (String::from("x"), String::from("u64")),
                (String::from("cap"), String::from("u64")),
            ]),
            requires_expr: String::from("cap <= 1000"),
            ensures_expr: String::from("result == min(x, cap)"),
        },
        param_order: vec![String::from("x"), String::from("cap")],
        return_type: String::from("u64"),
    };
    let mut ctx_ok = make_ctx(
        "rust",
        rs_mod.clone(),
        "alloc_budget",
        &[("req", "u64"), ("lim", "u64")],
        "u64",
        "lim <= 1000",
        "result == min(req, lim)",
    );
    ctx_ok
        .callee_contracts
        .insert(String::from("clamp_budget"), summary.clone());
    let r_mod_ok = AdapterRegistry::verify(&empty_mock, &ctx_ok);
    assert_eq!(
        r_mod_ok.status,
        AdapterStatus::Proved,
        "modular summary proof failed: {}",
        r_mod_ok.raw_output
    );

    // Relax caller precondition to `lim <= 2000` -> violates callee's `cap <= 1000` precondition!
    let mut ctx_bad = make_ctx(
        "rust",
        rs_mod,
        "alloc_budget",
        &[("req", "u64"), ("lim", "u64")],
        "u64",
        "lim <= 2000",
        "result == min(req, lim)",
    );
    ctx_bad
        .callee_contracts
        .insert(String::from("clamp_budget"), summary);
    let r_mod_bad = AdapterRegistry::verify(&empty_mock, &ctx_bad);
    assert_eq!(
        r_mod_bad.status,
        AdapterStatus::Counterexample,
        "expected callee precondition violation counterexample, got: {}",
        r_mod_bad.raw_output
    );
}

#[test]
fn inductive_loop_invariant_proves_unbounded_loops_and_refutes_non_termination() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);

    // 1. Unbounded Rust while loop (n up to 1_000_000 with unwind=4!) proved inductively at V2.
    let rs_unbounded = tmp.path().join("inductive_ok.rs");
    std::fs::write(
        &rs_unbounded,
        r#"pub fn triple_loop(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut acc: u64 = 0;
    while i < n {
        loop_invariant!(i <= n && acc == i * 3);
        i += 1;
        acc += 3;
    }
    acc
}
"#,
    )
    .unwrap();
    let mut ctx_ok = make_ctx(
        "rust",
        rs_unbounded,
        "triple_loop",
        &[("n", "u64")],
        "u64",
        "n <= 1000000",
        "result == n * 3",
    );
    ctx_ok.unwind = 4;
    let r_ok = AdapterRegistry::verify(&empty_mock, &ctx_ok);
    assert_eq!(
        r_ok.status,
        AdapterStatus::Proved,
        "expected inductive V2 proof for unbounded loop, got: {}",
        r_ok.raw_output
    );
    assert_eq!(r_ok.assurance_level, "V2");

    // 2. Python unbounded loop with explicit `loop_invariant(...)` + `loop_decreases(...)`.
    let py_unbounded = tmp.path().join("inductive_py.py");
    std::fs::write(
        &py_unbounded,
        r#"def add_via_countdown(a: int, n: int) -> int:
    rem: int = n
    acc: int = a
    while rem > 0:
        loop_invariant(rem >= 0 and acc + rem == a + n)
        loop_decreases(rem)
        rem -= 1
        acc += 1
    return acc
"#,
    )
    .unwrap();
    let mut ctx_py = make_ctx(
        "python",
        py_unbounded,
        "add_via_countdown",
        &[("a", "int"), ("n", "int")],
        "int",
        "a >= 0 && a <= 100000 && n >= 0 && n <= 100000",
        "result == a + n",
    );
    ctx_py.unwind = 2;
    let r_py = AdapterRegistry::verify(&empty_mock, &ctx_py);
    assert_eq!(
        r_py.status,
        AdapterStatus::Proved,
        "expected Python inductive V2 proof, got: {}",
        r_py.raw_output
    );

    // 3. Soundness check: non-terminating loop (`i` never incremented!) MUST be refuted even
    //    though `i == 0` holds on entry and is preserved by the empty body.
    let rs_inf = tmp.path().join("inductive_inf.rs");
    std::fs::write(
        &rs_inf,
        r#"pub fn stuck_loop(n: u64) -> u64 {
    let mut i: u64 = 0;
    while i < n {
        loop_invariant!(i == 0);
    }
    i
}
"#,
    )
    .unwrap();
    let ctx_inf = make_ctx(
        "rust",
        rs_inf,
        "stuck_loop",
        &[("n", "u64")],
        "u64",
        "n <= 100",
        "result == n",
    );
    let r_inf = AdapterRegistry::verify(&empty_mock, &ctx_inf);
    assert_eq!(
        r_inf.status,
        AdapterStatus::Counterexample,
        "non-terminating loop MUST be refuted, got: {}",
        r_inf.raw_output
    );

    // 4. Invariant violated on entry (`acc == 1` when `acc = 0`) MUST be refuted.
    let rs_bad_entry = tmp.path().join("inductive_bad_entry.rs");
    std::fs::write(
        &rs_bad_entry,
        r#"pub fn bad_entry(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut acc: u64 = 0;
    while i < n {
        loop_invariant!(i <= n && acc == i + 1);
        i += 1;
        acc += 1;
    }
    acc
}
"#,
    )
    .unwrap();
    let ctx_be = make_ctx(
        "rust",
        rs_bad_entry,
        "bad_entry",
        &[("n", "u64")],
        "u64",
        "n <= 100",
        "result == n + 1",
    );
    let r_be = AdapterRegistry::verify(&empty_mock, &ctx_be);
    assert_eq!(
        r_be.status,
        AdapterStatus::Counterexample,
        "invalid entry invariant MUST be refuted, got: {}",
        r_be.raw_output
    );

    // 5. Invariant not preserved by body (`acc += 2` instead of `acc += 3`) MUST be refuted.
    let rs_bad_step = tmp.path().join("inductive_bad_step.rs");
    std::fs::write(
        &rs_bad_step,
        r#"pub fn bad_step(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut acc: u64 = 0;
    while i < n {
        loop_invariant!(i <= n && acc == i * 3);
        i += 1;
        acc += 2;
    }
    acc
}
"#,
    )
    .unwrap();
    let ctx_bs = make_ctx(
        "rust",
        rs_bad_step,
        "bad_step",
        &[("n", "u64")],
        "u64",
        "n <= 100",
        "result == n * 3",
    );
    let r_bs = AdapterRegistry::verify(&empty_mock, &ctx_bs);
    assert_eq!(
        r_bs.status,
        AdapterStatus::Counterexample,
        "unpreserved invariant MUST be refuted, got: {}",
        r_bs.raw_output
    );
}

#[test]
fn phase1_exact_line_attribution_and_explicit_panic_sites() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);

    let rs_path = tmp.path().join("traps.rs");
    std::fs::write(
        &rs_path,
        concat!(
            "pub fn guarded_traps(mode: u64, x: u64) -> u64 {\n", // line 1
            "    if mode == 1 {\n",                               // line 2
            "        panic!(\"forbidden mode\");\n",              // line 3
            "    }\n",                                            // line 4
            "    if mode == 2 {\n",                               // line 5
            "        let opt: Option<u64> = None;\n",             // line 6
            "        return opt.expect(\"missing\");\n",          // line 7
            "    }\n",                                            // line 8
            "    x\n",                                            // line 9
            "}\n",                                                // line 10
        ),
    )
    .unwrap();

    // Mode 1 triggers explicit panic at exact line 3
    let r1 = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_path.clone(),
            "guarded_traps",
            &[("mode", "u64"), ("x", "u64")],
            "u64",
            "mode == 1 && x <= 10",
            "result == x",
        ),
    );
    assert_eq!(r1.status, AdapterStatus::Counterexample);
    assert_eq!(r1.counterexamples[0].line, 3);

    // Mode 2 triggers `.expect(...)` unwrap trap at exact line 7
    let r2 = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_path.clone(),
            "guarded_traps",
            &[("mode", "u64"), ("x", "u64")],
            "u64",
            "mode == 2 && x <= 10",
            "result == x",
        ),
    );
    assert_eq!(r2.status, AdapterStatus::Counterexample);
    assert_eq!(r2.counterexamples[0].line, 7);

    // Mode 0 avoids both traps and proves V2
    let r0 = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_path,
            "guarded_traps",
            &[("mode", "u64"), ("x", "u64")],
            "u64",
            "mode == 0 && x <= 10",
            "result == x",
        ),
    );
    assert_eq!(r0.status, AdapterStatus::Proved, "raw={}", r0.raw_output);
    assert_eq!(r0.assurance_level, "V2");
}

#[test]
fn phase2_bounded_slices_subslice_foreach_loop_break_continue() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);

    // 1. Rust `&[u64]`: safe `first_or_zero` proves V2; buggy `last_unchecked` refutes on len==0
    let rs_slice = tmp.path().join("slices.rs");
    std::fs::write(
        &rs_slice,
        concat!(
            "pub fn first_or_zero(s: &[u64]) -> u64 {\n",
            "    if s.is_empty() {\n",
            "        return 0;\n",
            "    }\n",
            "    s[0]\n",
            "}\n",
            "pub fn last_unchecked(s: &[u64]) -> u64 {\n",
            "    s[s.len() - 1]\n",
            "}\n",
            "pub fn sum_tail_skip_zero(s: &[u64], cap: u64) -> u64 {\n",
            "    if s.len() <= 1 {\n",
            "        return 0;\n",
            "    }\n",
            "    let tail = s[1..s.len()];\n",
            "    let mut acc: u64 = 0;\n",
            "    for x in tail {\n",
            "        if x == 0 {\n",
            "            continue;\n",
            "        }\n",
            "        acc = acc + x;\n",
            "        if acc >= cap {\n",
            "            break;\n",
            "        }\n",
            "    }\n",
            "    acc\n",
            "}\n",
            "pub fn count_with_loop(n: u64) -> u64 {\n",
            "    let mut i: u64 = 0;\n",
            "    loop {\n",
            "        if i >= n {\n",
            "            break;\n",
            "        }\n",
            "        i += 1;\n",
            "    }\n",
            "    i\n",
            "}\n",
        ),
    )
    .unwrap();

    let r_first = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_slice.clone(),
            "first_or_zero",
            &[("s", "&[u64]")],
            "u64",
            "len(s) <= 4",
            "((len(s) == 0) ==> (result == 0)) && ((len(s) > 0) ==> (result == s[0]))",
        ),
    );
    assert_eq!(
        r_first.status,
        AdapterStatus::Proved,
        "first_or_zero failed: {}",
        r_first.raw_output
    );

    let r_last_bug = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_slice.clone(),
            "last_unchecked",
            &[("s", "&[u64]")],
            "u64",
            "len(s) <= 4",
            "result == s[0]",
        ),
    );
    assert_eq!(r_last_bug.status, AdapterStatus::Counterexample);
    assert_eq!(r_last_bug.counterexamples[0].line, 8);

    let r_tail = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_slice.clone(),
            "sum_tail_skip_zero",
            &[("s", "[u64; <= 4]"), ("cap", "u64")],
            "u64",
            "len(s) <= 4 && cap <= 1000 && forall(i, 0, 4, s[i] <= 100)",
            "((len(s) <= 1) ==> (result == 0)) && ((len(s) == 2 && s[1] <= cap) ==> (result == s[1])) && (result <= 400)",
        ),
    );
    assert_eq!(
        r_tail.status,
        AdapterStatus::Proved,
        "sum_tail_skip_zero failed: {}",
        r_tail.raw_output
    );

    let r_loop = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_slice,
            "count_with_loop",
            &[("n", "u64")],
            "u64",
            "n <= 8",
            "result == n",
        ),
    );
    assert_eq!(
        r_loop.status,
        AdapterStatus::Proved,
        "count_with_loop failed: {}",
        r_loop.raw_output
    );

    // 2. Python `list[int]` bounded slice
    let py_slice = tmp.path().join("slices.py");
    std::fs::write(
        &py_slice,
        "def head_or_neg1(xs: list[int]) -> int:\n    if len(xs) == 0:\n        return -1\n    return xs[0]\n",
    )
    .unwrap();
    let r_py = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "python",
            py_slice,
            "head_or_neg1",
            &[("xs", "list[int]")],
            "int",
            "len(xs) <= 4",
            "((len(xs) == 0) ==> (result == -1)) && ((len(xs) > 0) ==> (result == xs[0]))",
        ),
    );
    assert_eq!(
        r_py.status,
        AdapterStatus::Proved,
        "python list[int] failed: {}",
        r_py.raw_output
    );
}

#[test]
fn phase2_local_structs_impl_methods_tuples_and_std_intrinsics() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);

    let rs_path = tmp.path().join("intrinsics.rs");
    std::fs::write(
        &rs_path,
        r#"
pub struct Quota {
    pub used: u64,
    pub limit: u64,
}

impl Quota {
    pub fn remaining(&self) -> u64 {
        self.limit.saturating_sub(self.used)
    }
}

pub fn quota_left(q: Quota) -> u64 {
    q.remaining()
}

pub fn safe_add_clamped(a: u64, b: u64, hi: u64) -> u64 {
    let (sum, ovf) = a.overflowing_add(b);
    if ovf {
        return hi;
    }
    sum.clamp(0, hi)
}

pub fn bit_props(x: u32) -> u32 {
    if x.is_power_of_two() {
        x.count_ones()
    } else {
        0
    }
}
"#,
    )
    .unwrap();

    let r_impl = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_path.clone(),
            "quota_left",
            &[("q", "{ used: u64, limit: u64 }")],
            "u64",
            "q.used <= 1000 && q.limit <= 1000",
            "((q.used <= q.limit) ==> (result == q.limit - q.used)) && ((q.used > q.limit) ==> (result == 0))",
        ),
    );
    assert_eq!(
        r_impl.status,
        AdapterStatus::Proved,
        "impl method failed: {}",
        r_impl.raw_output
    );

    let r_tuple = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_path.clone(),
            "safe_add_clamped",
            &[("a", "u64"), ("b", "u64"), ("hi", "u64")],
            "u64",
            "hi <= 5000",
            "(((a + b) > hi) ==> (result == hi)) && (((a + b) <= hi) ==> (result == a + b))",
        ),
    );
    assert_eq!(
        r_tuple.status,
        AdapterStatus::Proved,
        "overflowing_add + clamp failed: {}",
        r_tuple.raw_output
    );

    let r_bits = AdapterRegistry::verify(
        &empty_mock,
        &make_ctx(
            "rust",
            rs_path,
            "bit_props",
            &[("x", "u32")],
            "u32",
            "x <= 1024",
            "((x == 1 || x == 2 || x == 4 || x == 8) ==> (result == 1)) && ((x == 0 || x == 3 || x == 6) ==> (result == 0))",
        ),
    );
    assert_eq!(
        r_bits.status,
        AdapterStatus::Proved,
        "bit intrinsics failed: {}",
        r_bits.raw_output
    );
}

#[test]
fn v021_real_world_rust_lifetimes_chars_matches_ascii_str_and_sound_unmodeled_refusal() {
    use crate::source_qfbv::{hunt_function_safety_qfbv, HuntSafetyOutcome};

    let tmp = tempfile::tempdir().unwrap();
    let rs_path = tmp.path().join("real_idioms.rs");
    std::fs::write(
        &rs_path,
        r#"
pub const MAX_TIER: u8 = 5;

pub struct UnmodeledHolder {
    pub label: String,
}

pub fn is_ident_or_ws(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b.is_ascii_whitespace()
}

pub fn tier_code<'a>(level: &'a str) -> Option<u8> {
    match level {
        "V0" => Some(0),
        "V1" => Some(1),
        "V2" => Some(2),
        "PartialVerified" => Some(MAX_TIER),
        _ => None,
    }
}

pub fn is_valid_code(code: u8, flag: bool) -> u16 {
    let ok = matches!(code, 0..=5);
    u16::from(ok) | (u16::from(flag) << 1)
}

pub fn too_long_str_match(s: &str) -> bool {
    s == "this_string_literal_exceeds_16_bytes"
}

pub fn unmodeled_param_must_not_become_u64(_h: &UnmodeledHolder) -> u64 {
    1 / 0
}
"#,
    )
    .unwrap();
    let src = std::fs::read_to_string(&rs_path).unwrap();

    // 1. Real ASCII + byte literal `b'_'` proves VerifiedSafe
    let r1 = hunt_function_safety_qfbv(&rs_path, &src, "rust", "is_ident_or_ws", 8, 4_000).unwrap();
    assert!(
        matches!(r1, HuntSafetyOutcome::VerifiedSafe { .. }),
        "expected VerifiedSafe for is_ident_or_ws, got {r1:?}"
    );

    // 2. Lifetimes `<'a>` + `&'a str` + `match` on `"V0"`..`"PartialVerified"` (15 bytes <= 16) + module `const`
    let r2 = hunt_function_safety_qfbv(&rs_path, &src, "rust", "tier_code", 8, 4_000).unwrap();
    assert!(
        matches!(r2, HuntSafetyOutcome::VerifiedSafe { .. }),
        "expected VerifiedSafe for tier_code, got {r2:?}"
    );

    // 3. `matches!(code, 0..=5)` + `u16::from(bool)` lossless conversions
    let r3 = hunt_function_safety_qfbv(&rs_path, &src, "rust", "is_valid_code", 8, 4_000).unwrap();
    assert!(
        matches!(r3, HuntSafetyOutcome::VerifiedSafe { .. }),
        "expected VerifiedSafe for is_valid_code, got {r3:?}"
    );

    // 4. Fail closed when comparing symbolic `&str` (max_len=16) with literal > 16 bytes
    let r4 = hunt_function_safety_qfbv(&rs_path, &src, "rust", "too_long_str_match", 8, 4_000);
    assert!(
        r4.is_err(),
        "expected fail-closed Err for >16-byte string literal comparison, got {r4:?}"
    );

    // 5. Sound refusal: unmodeled typed param MUST return Err (SkippedUnsupported), never cast to u64!
    let r5 = hunt_function_safety_qfbv(
        &rs_path,
        &src,
        "rust",
        "unmodeled_param_must_not_become_u64",
        8,
        4_000,
    );
    assert!(
        r5.is_err(),
        "expected fail-closed Err for unmodeled parameter type, got {r5:?}"
    );
}

#[test]
fn v022_checked_range_get_endian_bytes_closed_enums_while_let_and_str_methods() {
    use crate::source_qfbv::{hunt_function_safety_qfbv, HuntSafetyOutcome};

    let tmp = tempfile::tempdir().unwrap();
    let rs_path = tmp.path().join("tcb_idioms.rs");
    std::fs::write(
        &rs_path,
        r#"
#[repr(u8)]
pub enum FrameKind {
    Submit = 1,
    Cancel = 2,
    Reply = 3,
}

impl FrameKind {
    pub const fn from_wire(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::Submit),
            2 => Some(Self::Cancel),
            3 => Some(Self::Reply),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Submit => "submit",
            Self::Cancel => "cancel",
            Self::Reply => "reply",
        }
    }
}

pub enum PayloadArch {
    X86,
    Unknown(u32),
}

impl PayloadArch {
    pub fn tag(self) -> u8 {
        match self {
            PayloadArch::X86 => 1,
            _ => 0,
        }
    }
}

pub struct Cursor<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    pub fn read_u16_safe(&mut self) -> Option<u16> {
        let end = self.pos.checked_add(2)?;
        let sl = self.data.get(self.pos..end)?;
        self.pos = end;
        Some(u16::from_le_bytes([sl[0], sl[1]]))
    }

    pub fn read_u16_buggy(&mut self) -> Option<u16> {
        let sl = self.data.get(self.pos..self.pos + 2)?;
        self.pos += 2;
        Some(u16::from_le_bytes([sl[0], sl[1]]))
    }

    pub fn read_u8(&mut self) -> Option<u8> {
        let b = *self.data.get(self.pos)?;
        self.pos += 1;
        Some(b)
    }

    pub fn count_nonzero(&mut self) -> u64 {
        let mut n: u64 = 0;
        while let Some(b) = self.read_u8() {
            if b != 0 {
                n = n.saturating_add(1);
            }
        }
        n
    }
}

pub fn classify_pair(a: u8, b: u8) -> u8 {
    match (a, b) {
        (0, _) => 0,
        (1, 2) => 3,
        _ => 9,
    }
}

pub enum ExoticEnum {
    A,
    B(String, u32),
}

impl ExoticEnum {
    pub fn tag(self) -> u32 {
        match self {
            Self::A => 1,
            Self::B(_, n) => n,
        }
    }
}

pub fn is_mut_ref_prefix(raw: &str) -> bool {
    let t = raw.trim();
    t.starts_with("&mut ") || t.eq_ignore_ascii_case("mut")
}
"#,
    )
    .unwrap();
    let src = std::fs::read_to_string(&rs_path).unwrap();

    // 1. Closed C-like enum `from_wire` & `as_str` (`Self::Variant`) prove VerifiedSafe
    let r_fw = hunt_function_safety_qfbv(&rs_path, &src, "rust", "FrameKind::from_wire", 8, 4_000)
        .unwrap();
    assert!(
        matches!(r_fw, HuntSafetyOutcome::VerifiedSafe { .. }),
        "{r_fw:?}"
    );
    let r_as =
        hunt_function_safety_qfbv(&rs_path, &src, "rust", "FrameKind::as_str", 8, 4_000).unwrap();
    assert!(
        matches!(r_as, HuntSafetyOutcome::VerifiedSafe { .. }),
        "{r_as:?}"
    );

    // 2. Single-scalar payload enum `PayloadArch` is now canonically modeled in v0.24.0,
    //    while multi-field/non-scalar `ExoticEnum` MUST still fail closed as unmodeled!
    let r_pa =
        hunt_function_safety_qfbv(&rs_path, &src, "rust", "PayloadArch::tag", 8, 4_000).unwrap();
    assert!(
        matches!(r_pa, HuntSafetyOutcome::VerifiedSafe { .. }),
        "single-scalar tagged enum should prove VerifiedSafe, got {r_pa:?}"
    );
    let r_ex = hunt_function_safety_qfbv(&rs_path, &src, "rust", "ExoticEnum::tag", 8, 4_000);
    assert!(
        r_ex.is_err(),
        "multi-field/String payload enum must fail closed as unmodeled, got {r_ex:?}"
    );

    // 3. `Cursor::read_u16_safe` proves VerifiedSafe; `read_u16_buggy` catches `self.pos + 2` overflow!
    let r_safe =
        hunt_function_safety_qfbv(&rs_path, &src, "rust", "Cursor::read_u16_safe", 8, 4_000)
            .unwrap();
    assert!(
        matches!(r_safe, HuntSafetyOutcome::VerifiedSafe { .. }),
        "{r_safe:?}"
    );

    let r_bug =
        hunt_function_safety_qfbv(&rs_path, &src, "rust", "Cursor::read_u16_buggy", 8, 4_000)
            .unwrap();
    assert!(
        matches!(
            r_bug,
            HuntSafetyOutcome::BugFound {
                ref bug_class,
                ..
            } if bug_class == "ArithmeticOverflow"
        ),
        "expected ArithmeticOverflow on self.pos + 2, got {r_bug:?}"
    );

    // 4. `while let Some(b) = self.read_u8()`, tuple `match (a, b)`, and `&str` trim/prefix/case
    let r_wl = hunt_function_safety_qfbv(&rs_path, &src, "rust", "Cursor::count_nonzero", 9, 6_000)
        .unwrap();
    assert!(
        matches!(r_wl, HuntSafetyOutcome::VerifiedSafe { .. }),
        "{r_wl:?}"
    );

    let r_tp =
        hunt_function_safety_qfbv(&rs_path, &src, "rust", "classify_pair", 8, 4_000).unwrap();
    assert!(
        matches!(r_tp, HuntSafetyOutcome::VerifiedSafe { .. }),
        "{r_tp:?}"
    );

    let r_str =
        hunt_function_safety_qfbv(&rs_path, &src, "rust", "is_mut_ref_prefix", 8, 6_000).unwrap();
    assert!(
        matches!(r_str, HuntSafetyOutcome::VerifiedSafe { .. }),
        "{r_str:?}"
    );
}

#[test]
fn v023_rust_bitnot_try_into_copy_from_slice_let_else_closures_and_utf8() {
    use crate::source_qfbv::{hunt_function_safety_qfbv, HuntSafetyOutcome};

    let tmp = tempfile::tempdir().unwrap();
    let rs_path = tmp.path().join("v023_idioms.rs");
    std::fs::write(
        &rs_path,
        r#"
pub const MAGIC: [u8; 4] = *b"CPRF";
pub const FRAME_LEN: usize = 8;

pub fn bitnot_mask(x: i64, shift: u32) -> i64 {
    if shift < 64 {
        x | (!0i64 << shift)
    } else {
        x
    }
}

pub fn read_u32_safe(buf: &[u8], off: usize) -> Option<u32> {
    let end = off.checked_add(4)?;
    Some(u32::from_le_bytes(buf.get(off..end)?.try_into().ok()?))
}

pub fn read_u32_buggy(buf: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_le_bytes(buf.get(off..off + 4)?.try_into().ok()?))
}

pub fn oversized_try_into_must_fail_closed(buf: &[u8]) -> Option<u8> {
    if buf.len() < 32 {
        return None;
    }
    let arr: [u8; 32] = buf[0..32].try_into().ok()?;
    Some(arr[0])
}

pub fn encode_frame_safe(val: u32) -> [u8; FRAME_LEN] {
    let mut out = [0u8; FRAME_LEN];
    out[0..4].copy_from_slice(&MAGIC);
    out[4..8].copy_from_slice(&val.to_le_bytes());
    out
}

pub fn encode_frame_bad_len(val: u32) -> [u8; FRAME_LEN] {
    let mut out = [0u8; FRAME_LEN];
    out[0..3].copy_from_slice(&MAGIC);
    out[4..8].copy_from_slice(&val.to_le_bytes());
    out
}

pub fn count_lines_and_find(text: &str, offset: usize) -> Option<usize> {
    let prefix = &text.as_bytes()[..offset.min(text.len())];
    let nl_count = prefix.iter().filter(|&&b| b == b'\n').count() + 1;
    let first_nul = prefix.iter().position(|&b| b == 0).or_else(|| Some(0));
    let Some(pos) = first_nul else {
        return None;
    };
    if (1..=32).contains(&nl_count) {
        nl_count.checked_add(pos)
    } else {
        None
    }
}

pub fn utf8_checked_safe(raw: &[u8]) -> bool {
    core::str::from_utf8(raw).is_ok()
}

pub fn utf8_unchecked_unwrap_bug(raw: &[u8]) -> usize {
    core::str::from_utf8(raw).unwrap().len()
}
"#,
    )
    .unwrap();
    let src = std::fs::read_to_string(&rs_path).unwrap();

    // 1. Rust unary `!0i64` bitwise complement
    let r_bn = hunt_function_safety_qfbv(&rs_path, &src, "rust", "bitnot_mask", 8, 4_000).unwrap();
    assert!(
        matches!(r_bn, HuntSafetyOutcome::VerifiedSafe { .. }),
        "{r_bn:?}"
    );

    // 2. `.try_into()` safe vs `off + 4` overflow bug vs oversized `K > slice_cap` fail-closed
    let r_ok =
        hunt_function_safety_qfbv(&rs_path, &src, "rust", "read_u32_safe", 8, 4_000).unwrap();
    assert!(
        matches!(r_ok, HuntSafetyOutcome::VerifiedSafe { .. }),
        "{r_ok:?}"
    );

    let r_ovf =
        hunt_function_safety_qfbv(&rs_path, &src, "rust", "read_u32_buggy", 8, 4_000).unwrap();
    assert!(
        matches!(
            r_ovf,
            HuntSafetyOutcome::BugFound { ref bug_class, .. } if bug_class == "ArithmeticOverflow"
        ),
        "expected ArithmeticOverflow on off + 4, got {r_ovf:?}"
    );

    let r_fc = hunt_function_safety_qfbv(
        &rs_path,
        &src,
        "rust",
        "oversized_try_into_must_fail_closed",
        8,
        4_000,
    );
    assert!(
        r_fc.is_err(),
        "oversized K=32 > slice cap=16 must fail closed, got {r_fc:?}"
    );

    // 3. `.copy_from_slice` valid vs mismatched destination slice length panic
    let r_enc =
        hunt_function_safety_qfbv(&rs_path, &src, "rust", "encode_frame_safe", 8, 4_000).unwrap();
    assert!(
        matches!(r_enc, HuntSafetyOutcome::VerifiedSafe { .. }),
        "{r_enc:?}"
    );

    let r_bad_enc =
        hunt_function_safety_qfbv(&rs_path, &src, "rust", "encode_frame_bad_len", 8, 4_000)
            .unwrap();
    assert!(
        matches!(
            r_bad_enc,
            HuntSafetyOutcome::BugFound { ref bug_class, .. } if bug_class == "ExplicitPanicOrAssert"
        ),
        "expected copy_from_slice length mismatch panic, got {r_bad_enc:?}"
    );

    // 4. `.iter().filter().count()`, `.position()`, `.or_else(|| ...)`, `let-else`, `(1..=32).contains(&x)`
    let r_cl = hunt_function_safety_qfbv(&rs_path, &src, "rust", "count_lines_and_find", 8, 6_000)
        .unwrap();
    assert!(
        matches!(r_cl, HuntSafetyOutcome::VerifiedSafe { .. }),
        "{r_cl:?}"
    );

    // 5. RFC-3629 `core::str::from_utf8`: checked `.is_ok()` is VerifiedSafe; `.unwrap()` catches invalid UTF-8!
    let r_u8_ok =
        hunt_function_safety_qfbv(&rs_path, &src, "rust", "utf8_checked_safe", 8, 6_000).unwrap();
    assert!(
        matches!(r_u8_ok, HuntSafetyOutcome::VerifiedSafe { .. }),
        "{r_u8_ok:?}"
    );

    let r_u8_bug = hunt_function_safety_qfbv(
        &rs_path,
        &src,
        "rust",
        "utf8_unchecked_unwrap_bug",
        8,
        6_000,
    )
    .unwrap();
    assert!(
        matches!(
            r_u8_bug,
            HuntSafetyOutcome::BugFound { ref bug_class, .. } if bug_class == "UnwrapOnNoneOrErr"
        ),
        "expected UnwrapOnNoneOrErr on invalid UTF-8 bytes, got {r_u8_bug:?}"
    );
}

#[test]
fn v024_tuple_structs_tagged_enums_struct_eq_match_guards_and_str_split() {
    use crate::source_qfbv::{hunt_function_safety_qfbv, HuntSafetyOutcome};

    let tmp = tempfile::tempdir().unwrap();
    let rs_path = tmp.path().join("v024_idioms.rs");
    std::fs::write(
        &rs_path,
        r#"
pub struct Counter(u64);

impl Counter {
    pub fn new(v: u64) -> Self {
        Self(v)
    }

    pub fn bump_safe(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(1);
        self.0
    }
}

pub enum Op {
    Noop,
    Add(u8),
    Sub(u8),
}

pub fn eval_ops(ops: &[Op], init: u64) -> u64 {
    let mut acc = init;
    for &op in ops {
        match op {
            Op::Noop => {}
            Op::Add(k) if k > 0 => acc = acc.wrapping_add(u64::from(k)),
            Op::Add(_) => {}
            Op::Sub(k) => acc = acc.wrapping_sub(u64::from(k)),
        }
    }
    acc
}

pub fn host_flag(opt: Option<u8>) -> bool {
    let target = if cfg!(target_os = "linux") {
        Some(1u8)
    } else {
        Some(2u8)
    };
    let val = if let Some(x) = opt { x } else { 0u8 };
    opt == target || val == 0
}

pub fn safe_ident_and_path(raw: &str) -> bool {
    let clean = raw.trim_end_matches('/');
    if clean.split('/').any(|seg| seg.is_empty() || seg == "..") {
        return false;
    }
    if let Some((lhs, rhs)) = clean.split_once(':') {
        let mut chars = lhs.chars();
        let Some(first) = chars.next() else {
            return false;
        };
        return (first.is_ascii_alphabetic() || first == '_')
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
            && rhs.find('/').is_none();
    }
    true
}
"#,
    )
    .unwrap();
    let src = std::fs::read_to_string(&rs_path).unwrap();

    for fn_name in [
        "Counter::new",
        "Counter::bump_safe",
        "eval_ops",
        "host_flag",
        "safe_ident_and_path",
    ] {
        let r = hunt_function_safety_qfbv(&rs_path, &src, "rust", fn_name, 8, 8_000)
            .unwrap_or_else(|e| panic!("{fn_name} failed: {e}"));
        assert!(
            matches!(r, HuntSafetyOutcome::VerifiedSafe { .. }),
            "expected {fn_name} VerifiedSafe, got {r:?}"
        );
    }
}
