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
