// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Multi-language recursive-descent parser for `source_qfbv`.

use super::*;

/// Pre-scan top-level C-like integer `enum` definitions across Rust, Zig, C, and C++ so
/// variant constants resolve in expressions and `match`/`switch` arms regardless of declaration order.
pub(super) fn collect_module_enums(toks: &[Tok], lang: SourceLang) -> BTreeMap<String, i128> {
    let mut enums = BTreeMap::new();
    let n = toks.len();
    let mut i = 0usize;
    let mut depth = 0usize;

    let parse_signed_int = |toks: &[Tok], pos: &mut usize| -> Option<i128> {
        let neg = matches!(toks.get(*pos), Some(Tok::Sym("-")));
        if neg {
            *pos += 1;
        }
        if let Some(&Tok::Int(v, _)) = toks.get(*pos) {
            *pos += 1;
            let sv = i128::try_from(v).ok()?;
            Some(if neg { -sv } else { sv })
        } else {
            None
        }
    };

    while i < n {
        match &toks[i] {
            Tok::Sym("{") => {
                depth += 1;
                i += 1;
                continue;
            }
            Tok::Sym("}") => {
                depth = depth.saturating_sub(1);
                i += 1;
                continue;
            }
            _ => {}
        }
        if depth > 0 {
            i += 1;
            continue;
        }

        // Rust: `enum Name { A = 0, B, ... }`
        if lang == SourceLang::Rust && matches!(&toks[i], Tok::Ident(w) if w == "enum") {
            let mut k = i + 1;
            if let Some(Tok::Ident(ename)) = toks.get(k).cloned() {
                k += 1;
                if matches!(toks.get(k), Some(Tok::Sym("{"))) {
                    k += 1;
                    let mut next_disc = 0i128;
                    let mut local = Vec::new();
                    let mut ok_c_like = true;
                    while k < n && !matches!(toks.get(k), Some(Tok::Sym("}"))) {
                        if let Some(Tok::Ident(vname)) = toks.get(k).cloned() {
                            k += 1;
                            if matches!(toks.get(k), Some(Tok::Sym("(" | "{"))) {
                                ok_c_like = false;
                                break;
                            }
                            if matches!(toks.get(k), Some(Tok::Sym("="))) {
                                k += 1;
                                if let Some(val) = parse_signed_int(toks, &mut k) {
                                    next_disc = val;
                                } else {
                                    ok_c_like = false;
                                    break;
                                }
                            }
                            local.push((format!("{ename}::{vname}"), next_disc));
                            next_disc += 1;
                            if matches!(toks.get(k), Some(Tok::Sym(","))) {
                                k += 1;
                            }
                        } else {
                            ok_c_like = false;
                            break;
                        }
                    }
                    if ok_c_like {
                        for (full, val) in local {
                            enums.insert(full, val);
                        }
                    }
                    i = k;
                    continue;
                }
            }
        }

        // Zig: `const Name = enum [(u8)] { a = 0, b, ... };`
        if lang == SourceLang::Zig
            && matches!(&toks[i], Tok::Ident(w) if w == "const")
            && matches!(toks.get(i + 2), Some(Tok::Sym("=")))
            && matches!(toks.get(i + 3), Some(Tok::Ident(w)) if w == "enum")
        {
            if let Some(Tok::Ident(ename)) = toks.get(i + 1).cloned() {
                let mut k = i + 4;
                if matches!(toks.get(k), Some(Tok::Sym("("))) {
                    let mut pd = 1usize;
                    k += 1;
                    while k < n && pd > 0 {
                        match toks.get(k) {
                            Some(Tok::Sym("(")) => pd += 1,
                            Some(Tok::Sym(")")) => pd -= 1,
                            _ => {}
                        }
                        k += 1;
                    }
                }
                if matches!(toks.get(k), Some(Tok::Sym("{"))) {
                    k += 1;
                    let mut next_disc = 0i128;
                    while k < n && !matches!(toks.get(k), Some(Tok::Sym("}"))) {
                        // Stop scanning variants if methods (`pub fn` / `fn`) begin inside enum
                        if matches!(toks.get(k), Some(Tok::Ident(w)) if w == "pub" || w == "fn") {
                            break;
                        }
                        if let Some(Tok::Ident(vname)) = toks.get(k).cloned() {
                            k += 1;
                            if matches!(toks.get(k), Some(Tok::Sym("="))) {
                                k += 1;
                                if let Some(val) = parse_signed_int(toks, &mut k) {
                                    next_disc = val;
                                }
                            }
                            enums.insert(format!("{ename}.{vname}"), next_disc);
                            enums.insert(format!(".{vname}"), next_disc);
                            next_disc += 1;
                            if matches!(toks.get(k), Some(Tok::Sym(","))) {
                                k += 1;
                            }
                        } else {
                            k += 1;
                        }
                    }
                    i = k;
                    continue;
                }
            }
        }

        // C / C++: `[typedef] enum [class|struct] [Name] [: base] { A = 0, B } [TypedefName];`
        if lang.is_c_like() && matches!(&toks[i], Tok::Ident(w) if w == "enum") {
            let mut k = i + 1;
            let is_scoped =
                matches!(toks.get(k), Some(Tok::Ident(w)) if w == "class" || w == "struct");
            if is_scoped {
                k += 1;
            }
            let ename = if let Some(Tok::Ident(nm)) = toks.get(k).cloned() {
                k += 1;
                Some(nm)
            } else {
                None
            };
            if matches!(toks.get(k), Some(Tok::Sym(":"))) {
                k += 1;
                while k < n && !matches!(toks.get(k), Some(Tok::Sym("{"))) {
                    k += 1;
                }
            }
            if matches!(toks.get(k), Some(Tok::Sym("{"))) {
                k += 1;
                let mut next_disc = 0i128;
                let mut local = Vec::new();
                while k < n && !matches!(toks.get(k), Some(Tok::Sym("}"))) {
                    if let Some(Tok::Ident(vname)) = toks.get(k).cloned() {
                        k += 1;
                        if matches!(toks.get(k), Some(Tok::Sym("="))) {
                            k += 1;
                            if let Some(val) = parse_signed_int(toks, &mut k) {
                                next_disc = val;
                            }
                        }
                        local.push((vname, next_disc));
                        next_disc += 1;
                        if matches!(toks.get(k), Some(Tok::Sym(","))) {
                            k += 1;
                        }
                    } else {
                        k += 1;
                    }
                }
                if matches!(toks.get(k), Some(Tok::Sym("}"))) {
                    k += 1;
                }
                let typedef_name = if let Some(Tok::Ident(tn)) = toks.get(k).cloned() {
                    Some(tn)
                } else {
                    None
                };
                for (vname, val) in local {
                    if !is_scoped {
                        enums.insert(vname.clone(), val);
                    }
                    if let Some(ref en) = ename {
                        enums.insert(format!("{en}::{vname}"), val);
                    }
                    if let Some(ref tn) = typedef_name {
                        enums.insert(format!("{tn}::{vname}"), val);
                    }
                }
                i = k;
                continue;
            }
        }

        i += 1;
    }
    enums
}

/// Collect closed C-like `enum` definitions (where EVERY variant is a pure unit discriminant
/// without tuple/struct payloads) mapping `EnumName -> Vec<discriminant>`.
pub(super) fn collect_closed_enums(toks: &[Tok], lang: SourceLang) -> BTreeMap<String, Vec<i128>> {
    let mut out = BTreeMap::new();
    let n = toks.len();
    let mut i = 0usize;
    let mut depth = 0usize;
    let parse_signed_int = |toks: &[Tok], pos: &mut usize| -> Option<i128> {
        let neg = matches!(toks.get(*pos), Some(Tok::Sym("-")));
        if neg {
            *pos += 1;
        }
        if let Some(&Tok::Int(v, _)) = toks.get(*pos) {
            *pos += 1;
            let sv = i128::try_from(v).ok()?;
            Some(if neg { -sv } else { sv })
        } else {
            None
        }
    };

    while i < n {
        match &toks[i] {
            Tok::Sym("{") => {
                depth += 1;
                i += 1;
                continue;
            }
            Tok::Sym("}") => {
                depth = depth.saturating_sub(1);
                i += 1;
                continue;
            }
            _ => {}
        }
        if depth > 0 {
            i += 1;
            continue;
        }
        if lang == SourceLang::Rust && matches!(&toks[i], Tok::Ident(w) if w == "enum") {
            let mut k = i + 1;
            if let Some(Tok::Ident(ename)) = toks.get(k).cloned() {
                k += 1;
                if matches!(toks.get(k), Some(Tok::Sym("{"))) {
                    k += 1;
                    let mut next_disc = 0i128;
                    let mut discs = Vec::new();
                    let mut ok_closed = true;
                    while k < n && !matches!(toks.get(k), Some(Tok::Sym("}"))) {
                        if matches!(toks.get(k), Some(Tok::Sym("#")))
                            && matches!(toks.get(k + 1), Some(Tok::Sym("[")))
                        {
                            k += 2;
                            let mut bd = 1usize;
                            while k < n && bd > 0 {
                                match toks.get(k) {
                                    Some(Tok::Sym("[")) => bd += 1,
                                    Some(Tok::Sym("]")) => bd -= 1,
                                    _ => {}
                                }
                                k += 1;
                            }
                            continue;
                        }
                        if let Some(Tok::Ident(_)) = toks.get(k) {
                            k += 1;
                            if matches!(toks.get(k), Some(Tok::Sym("(" | "{"))) {
                                ok_closed = false;
                                break;
                            }
                            if matches!(toks.get(k), Some(Tok::Sym("="))) {
                                k += 1;
                                if let Some(val) = parse_signed_int(toks, &mut k) {
                                    next_disc = val;
                                } else {
                                    ok_closed = false;
                                    break;
                                }
                            }
                            discs.push(next_disc);
                            next_disc += 1;
                            if matches!(toks.get(k), Some(Tok::Sym(","))) {
                                k += 1;
                            }
                        } else {
                            ok_closed = false;
                            break;
                        }
                    }
                    if ok_closed && !discs.is_empty() {
                        out.insert(ename, discs);
                    }
                    i = k;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

/// Collect Rust algebraic `enum`s where every variant is either a unit variant or a
/// single-scalar tuple variant (`enum BinaryArch { X86_64, Aarch64, Riscv64, Unknown(u32) }`)
/// and at least one variant carries a scalar payload.
pub(super) fn collect_tagged_enums(
    toks: &[Tok],
    lang: SourceLang,
) -> BTreeMap<String, TaggedEnumInfo> {
    let mut out = BTreeMap::new();
    if lang != SourceLang::Rust {
        return out;
    }
    let n = toks.len();
    let mut i = 0usize;
    let mut depth = 0usize;
    while i < n {
        match &toks[i] {
            Tok::Sym("{") => {
                depth += 1;
                i += 1;
                continue;
            }
            Tok::Sym("}") => {
                depth = depth.saturating_sub(1);
                i += 1;
                continue;
            }
            _ => {}
        }
        if depth > 0 {
            i += 1;
            continue;
        }
        if matches!(&toks[i], Tok::Ident(w) if w == "enum") {
            let mut k = i + 1;
            if let Some(Tok::Ident(ename)) = toks.get(k).cloned() {
                k += 1;
                if matches!(toks.get(k), Some(Tok::Sym("{"))) {
                    k += 1;
                    let mut unit_variants = BTreeMap::new();
                    let mut payload_variants = BTreeMap::new();
                    let mut total = 0usize;
                    let mut ok = true;
                    while k < n && !matches!(toks.get(k), Some(Tok::Sym("}"))) {
                        if matches!(toks.get(k), Some(Tok::Sym("#")))
                            && matches!(toks.get(k + 1), Some(Tok::Sym("[")))
                        {
                            k += 2;
                            let mut bd = 1usize;
                            while k < n && bd > 0 {
                                match toks.get(k) {
                                    Some(Tok::Sym("[")) => bd += 1,
                                    Some(Tok::Sym("]")) => bd -= 1,
                                    _ => {}
                                }
                                k += 1;
                            }
                            continue;
                        }
                        let Some(Tok::Ident(vname)) = toks.get(k).cloned() else {
                            ok = false;
                            break;
                        };
                        k += 1;
                        if matches!(toks.get(k), Some(Tok::Sym("("))) {
                            k += 1;
                            let pty_opt = match toks.get(k) {
                                Some(Tok::Ident(tw)) => SymType::parse(tw, lang)
                                    .filter(|t| !t.is_bool && !t.math_unbounded),
                                _ => None,
                            };
                            if let Some(pty) = pty_opt {
                                k += 1;
                                if matches!(toks.get(k), Some(Tok::Sym(","))) {
                                    k += 1;
                                }
                                if matches!(toks.get(k), Some(Tok::Sym(")"))) {
                                    k += 1;
                                    payload_variants.insert(vname, (total, pty));
                                    total += 1;
                                } else {
                                    ok = false;
                                    break;
                                }
                            } else {
                                ok = false;
                                break;
                            }
                        } else if matches!(toks.get(k), Some(Tok::Sym("{" | "="))) {
                            ok = false;
                            break;
                        } else {
                            unit_variants.insert(vname, total);
                            total += 1;
                        }
                        if matches!(toks.get(k), Some(Tok::Sym(","))) {
                            k += 1;
                        }
                    }
                    if ok && !payload_variants.is_empty() && total <= 32 {
                        let mut max_w = 0usize;
                        let mut any_signed = false;
                        let mut all_same = true;
                        let mut first_ty: Option<SymType> = None;
                        for (_, ty) in payload_variants.values() {
                            max_w = max_w.max(ty.width);
                            any_signed |= ty.signed;
                            if let Some(ft) = first_ty {
                                if ft != *ty {
                                    all_same = false;
                                }
                            } else {
                                first_ty = Some(*ty);
                            }
                        }
                        let payload_ty = if all_same {
                            first_ty.unwrap_or_else(|| SymType::fixed(64, false))
                        } else {
                            SymType::fixed(max_w.max(64), any_signed)
                        };
                        out.insert(
                            ename,
                            TaggedEnumInfo {
                                total_variants: total,
                                unit_variants,
                                payload_variants,
                                payload_spec: String::from(payload_ty.to_spec_str()),
                                payload_ty,
                            },
                        );
                    }
                    i = k;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

pub(super) struct CollectedStructs {
    pub structs: BTreeMap<String, String>,
    pub tuple_structs: BTreeMap<String, usize>,
    pub struct_domains: BTreeMap<String, Vec<(String, ParamDomain)>>,
    pub struct_str_fields: BTreeMap<String, Vec<String>>,
}

/// Pre-scan top-level `struct` / `interface` definitions across Rust, Zig, C, C++, and TypeScript
/// (including Rust tuple structs like `struct Lit(u32);`) so `source_qfbv` and `cellproof hunt`
/// automatically understand local struct parameter/return types, enum field domains, and `&str` fields.
pub(super) fn collect_module_structs(
    toks: &[Tok],
    lang: SourceLang,
    closed_enums: &BTreeMap<String, Vec<i128>>,
    tagged_enums: &BTreeMap<String, TaggedEnumInfo>,
    consts: &BTreeMap<String, SExpr>,
    preexisting_structs: &BTreeMap<String, String>,
) -> CollectedStructs {
    let mut structs = preexisting_structs.clone();
    let mut tuple_structs = BTreeMap::new();
    let mut struct_domains: BTreeMap<String, Vec<(String, ParamDomain)>> = BTreeMap::new();
    let mut struct_str_fields: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let n = toks.len();
    let mut i = 0usize;
    let mut depth = 0usize;

    let parse_simple_field_ty =
        |toks: &[Tok],
         pos: &mut usize,
         known_structs: &BTreeMap<String, String>|
         -> Option<(String, Option<ParamDomain>, bool, Option<String>)> {
            let save = *pos;
            if lang == SourceLang::Rust && matches!(toks.get(*pos), Some(Tok::Sym("&"))) {
                *pos += 1;
                if matches!(toks.get(*pos), Some(Tok::Lifetime(_))) {
                    *pos += 1;
                }
                let is_mut = matches!(toks.get(*pos), Some(Tok::Ident(w)) if w == "mut");
                if is_mut {
                    *pos += 1;
                }
                if !is_mut && matches!(toks.get(*pos), Some(Tok::Ident(w)) if w == "str") {
                    *pos += 1;
                    return Some((String::from("[u8; <= 16]"), None, true, None));
                }
                if matches!(toks.get(*pos), Some(Tok::Sym("["))) {
                    *pos += 1;
                    if let Some(Tok::Ident(et)) = toks.get(*pos) {
                        if let Some(ety) = SymType::parse(et, lang) {
                            *pos += 1;
                            if matches!(toks.get(*pos), Some(Tok::Sym("]"))) {
                                *pos += 1;
                                let pfx = if is_mut { "&mut " } else { "&" };
                                return Some((
                                    format!("{pfx}[{}]", ety.to_spec_str()),
                                    None,
                                    false,
                                    None,
                                ));
                            }
                            if matches!(toks.get(*pos), Some(Tok::Sym(";"))) {
                                *pos += 1;
                                let len_opt = match toks.get(*pos) {
                                    Some(&Tok::Int(v, _)) => usize::try_from(v).ok(),
                                    Some(Tok::Ident(cn)) => match consts.get(cn) {
                                        Some(SExpr::Int(v, _)) => usize::try_from(*v).ok(),
                                        _ => None,
                                    },
                                    _ => None,
                                };
                                if let Some(len) = len_opt.filter(|&l| l <= MAX_ARRAY_LEN) {
                                    *pos += 1;
                                    if matches!(toks.get(*pos), Some(Tok::Sym("]"))) {
                                        *pos += 1;
                                        let pfx = if is_mut { "&mut " } else { "&" };
                                        return Some((
                                            format!("{pfx}[{}; {len}]", ety.to_spec_str()),
                                            None,
                                            false,
                                            None,
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
                *pos = save;
                return None;
            }
            if lang == SourceLang::Rust && matches!(toks.get(*pos), Some(Tok::Sym("["))) {
                *pos += 1;
                if let Some(Tok::Ident(et)) = toks.get(*pos) {
                    if let Some(ety) = SymType::parse(et, lang) {
                        *pos += 1;
                        if matches!(toks.get(*pos), Some(Tok::Sym(";"))) {
                            *pos += 1;
                            let len_opt = match toks.get(*pos) {
                                Some(&Tok::Int(v, _)) => usize::try_from(v).ok(),
                                Some(Tok::Ident(cn)) => match consts.get(cn) {
                                    Some(SExpr::Int(v, _)) => usize::try_from(*v).ok(),
                                    _ => None,
                                },
                                _ => None,
                            };
                            if let Some(len) = len_opt.filter(|&l| l <= MAX_ARRAY_LEN) {
                                *pos += 1;
                                if matches!(toks.get(*pos), Some(Tok::Sym("]"))) {
                                    *pos += 1;
                                    return Some((
                                        format!("[{}; {len}]", ety.to_spec_str()),
                                        None,
                                        false,
                                        None,
                                    ));
                                }
                            }
                        }
                    }
                }
                *pos = save;
                return None;
            }
            if let Some(Tok::Ident(w)) = toks.get(*pos) {
                if let Some(discs) = closed_enums.get(w) {
                    *pos += 1;
                    return Some((
                        String::from("i64"),
                        Some(ParamDomain::ClosedDiscs(discs.clone())),
                        false,
                        None,
                    ));
                }
                if let Some(info) = tagged_enums.get(w) {
                    *pos += 1;
                    return Some((
                        format!("{{ __tag: u8, __payload: {} }}", info.payload_spec),
                        Some(ParamDomain::TaggedCanonical {
                            total: info.total_variants,
                            unit_tags: info.unit_variants.values().copied().collect(),
                        }),
                        false,
                        None,
                    ));
                }
                if let Some(st_spec) = known_structs.get(w) {
                    let s_ref = w.clone();
                    *pos += 1;
                    return Some((st_spec.clone(), None, false, Some(s_ref)));
                }
            }
            let mut words = Vec::new();
            while let Some(Tok::Ident(w)) = toks.get(*pos) {
                if matches!(
                    w.as_str(),
                    "const"
                        | "unsigned"
                        | "signed"
                        | "long"
                        | "short"
                        | "int"
                        | "char"
                        | "bool"
                        | "boolean"
                        | "bigint"
                        | "SafeInt53"
                        | "u8"
                        | "u16"
                        | "u32"
                        | "u64"
                        | "usize"
                        | "i8"
                        | "i16"
                        | "i32"
                        | "i64"
                        | "isize"
                        | "uint8_t"
                        | "uint16_t"
                        | "uint32_t"
                        | "uint64_t"
                        | "int8_t"
                        | "int16_t"
                        | "int32_t"
                        | "int64_t"
                        | "size_t"
                        | "ssize_t"
                        | "_Bool"
                ) {
                    words.push(w.as_str());
                    *pos += 1;
                } else {
                    break;
                }
            }
            if words.is_empty() {
                *pos = save;
                return None;
            }
            let joined = words.join(" ");
            if lang == SourceLang::Rust && joined == "char" {
                return Some((String::from("u32"), None, false, None));
            }
            SymType::parse(&joined, lang)
                .map(|t| (String::from(t.to_spec_str()), None, false, None))
        };

    while i < n {
        match &toks[i] {
            Tok::Sym("{") => {
                depth += 1;
                i += 1;
                continue;
            }
            Tok::Sym("}") => {
                depth = depth.saturating_sub(1);
                i += 1;
                continue;
            }
            _ => {}
        }
        if depth > 0 {
            i += 1;
            continue;
        }

        // Rust: `struct Name[<'a>] { [pub] f: T, ... }` OR tuple struct `struct Name[<'a>]([pub] T0, ...);`
        if lang == SourceLang::Rust && matches!(&toks[i], Tok::Ident(w) if w == "struct") {
            let mut k = i + 1;
            if let Some(Tok::Ident(sname)) = toks.get(k).cloned() {
                k += 1;
                let mut lifetimes_only = true;
                if matches!(toks.get(k), Some(Tok::Sym("<"))) {
                    k += 1;
                    let mut ad = 1usize;
                    while k < n && ad > 0 {
                        match toks.get(k) {
                            Some(Tok::Sym("<")) => {
                                ad += 1;
                                lifetimes_only = false;
                            }
                            Some(Tok::Sym(">")) => ad -= 1,
                            Some(Tok::Lifetime(_)) | Some(Tok::Sym(",")) => {}
                            _ => lifetimes_only = false,
                        }
                        k += 1;
                    }
                }
                if lifetimes_only && matches!(toks.get(k), Some(Tok::Sym("("))) {
                    k += 1;
                    let mut fields = Vec::new();
                    let mut doms = Vec::new();
                    let mut str_fs = Vec::new();
                    let mut ok = true;
                    let mut fidx = 0usize;
                    while k < n && !matches!(toks.get(k), Some(Tok::Sym(")"))) {
                        if matches!(toks.get(k), Some(Tok::Ident(w)) if w == "pub") {
                            k += 1;
                            if matches!(toks.get(k), Some(Tok::Sym("("))) {
                                while k < n && !matches!(toks.get(k), Some(Tok::Sym(")"))) {
                                    k += 1;
                                }
                                k += 1;
                            }
                        }
                        if let Some((fty, fdom, is_str, nested_s)) =
                            parse_simple_field_ty(toks, &mut k, &structs)
                        {
                            let fname = fidx.to_string();
                            fields.push(format!("{fname}: {fty}"));
                            if let Some(d) = fdom {
                                doms.push((fname.clone(), d));
                            }
                            if is_str {
                                str_fs.push(fname.clone());
                            }
                            if let Some(ns) = nested_s {
                                if let Some(sub_d) = struct_domains.get(&ns) {
                                    for (sp, sd) in sub_d {
                                        doms.push((format!("{fname}.{sp}"), sd.clone()));
                                    }
                                }
                                if let Some(sub_s) = struct_str_fields.get(&ns) {
                                    for sp in sub_s {
                                        str_fs.push(format!("{fname}.{sp}"));
                                    }
                                }
                            }
                            fidx += 1;
                            if matches!(toks.get(k), Some(Tok::Sym(","))) {
                                k += 1;
                            }
                            continue;
                        }
                        ok = false;
                        break;
                    }
                    if ok && fidx > 0 && matches!(toks.get(k), Some(Tok::Sym(")"))) {
                        k += 1;
                        structs.insert(sname.clone(), format!("{{ {} }}", fields.join(", ")));
                        tuple_structs.insert(sname.clone(), fidx);
                        if !doms.is_empty() {
                            struct_domains.insert(sname.clone(), doms);
                        }
                        if !str_fs.is_empty() {
                            struct_str_fields.insert(sname, str_fs);
                        }
                    }
                    i = k;
                    continue;
                }
                if lifetimes_only && matches!(toks.get(k), Some(Tok::Sym("{"))) {
                    k += 1;
                    let mut fields = Vec::new();
                    let mut doms = Vec::new();
                    let mut str_fs = Vec::new();
                    let mut ok = true;
                    while k < n && !matches!(toks.get(k), Some(Tok::Sym("}"))) {
                        if matches!(toks.get(k), Some(Tok::Sym("#")))
                            && matches!(toks.get(k + 1), Some(Tok::Sym("[")))
                        {
                            k += 2;
                            let mut bd = 1usize;
                            while k < n && bd > 0 {
                                match toks.get(k) {
                                    Some(Tok::Sym("[")) => bd += 1,
                                    Some(Tok::Sym("]")) => bd -= 1,
                                    _ => {}
                                }
                                k += 1;
                            }
                            continue;
                        }
                        if matches!(toks.get(k), Some(Tok::Ident(w)) if w == "pub") {
                            k += 1;
                            if matches!(toks.get(k), Some(Tok::Sym("("))) {
                                while k < n && !matches!(toks.get(k), Some(Tok::Sym(")"))) {
                                    k += 1;
                                }
                                k += 1;
                            }
                        }
                        if let Some(Tok::Ident(fname)) = toks.get(k).cloned() {
                            k += 1;
                            if matches!(toks.get(k), Some(Tok::Sym(":"))) {
                                k += 1;
                                if let Some((fty, fdom, is_str, nested_s)) =
                                    parse_simple_field_ty(toks, &mut k, &structs)
                                {
                                    fields.push(format!("{fname}: {fty}"));
                                    if let Some(d) = fdom {
                                        doms.push((fname.clone(), d));
                                    }
                                    if is_str {
                                        str_fs.push(fname.clone());
                                    }
                                    if let Some(ns) = nested_s {
                                        if let Some(sub_d) = struct_domains.get(&ns) {
                                            for (sp, sd) in sub_d {
                                                doms.push((format!("{fname}.{sp}"), sd.clone()));
                                            }
                                        }
                                        if let Some(sub_s) = struct_str_fields.get(&ns) {
                                            for sp in sub_s {
                                                str_fs.push(format!("{fname}.{sp}"));
                                            }
                                        }
                                    }
                                    if matches!(toks.get(k), Some(Tok::Sym(","))) {
                                        k += 1;
                                    }
                                    continue;
                                }
                            }
                        }
                        ok = false;
                        break;
                    }
                    if ok && !fields.is_empty() {
                        structs.insert(sname.clone(), format!("{{ {} }}", fields.join(", ")));
                        if !doms.is_empty() {
                            struct_domains.insert(sname.clone(), doms);
                        }
                        if !str_fs.is_empty() {
                            struct_str_fields.insert(sname, str_fs);
                        }
                    }
                    i = k;
                    continue;
                }
            }
        }

        // Zig: `const Name = struct { f: T, ... };`
        if lang == SourceLang::Zig
            && matches!(&toks[i], Tok::Ident(w) if w == "const")
            && matches!(toks.get(i + 2), Some(Tok::Sym("=")))
            && matches!(toks.get(i + 3), Some(Tok::Ident(w)) if w == "struct")
        {
            if let Some(Tok::Ident(sname)) = toks.get(i + 1).cloned() {
                let mut k = i + 4;
                if matches!(toks.get(k), Some(Tok::Sym("{"))) {
                    k += 1;
                    let mut fields = Vec::new();
                    while k < n && !matches!(toks.get(k), Some(Tok::Sym("}"))) {
                        if matches!(toks.get(k), Some(Tok::Ident(w)) if w == "pub" || w == "fn") {
                            break;
                        }
                        if let Some(Tok::Ident(fname)) = toks.get(k).cloned() {
                            if matches!(toks.get(k + 1), Some(Tok::Sym(":"))) {
                                k += 2;
                                if let Some((fty, _, _, _)) =
                                    parse_simple_field_ty(toks, &mut k, &structs)
                                {
                                    fields.push(format!("{fname}: {fty}"));
                                }
                                while k < n && !matches!(toks.get(k), Some(Tok::Sym("," | "}"))) {
                                    k += 1;
                                }
                                if matches!(toks.get(k), Some(Tok::Sym(","))) {
                                    k += 1;
                                }
                                continue;
                            }
                        }
                        k += 1;
                    }
                    if !fields.is_empty() {
                        structs.insert(sname, format!("{{ {} }}", fields.join(", ")));
                    }
                    i = k;
                    continue;
                }
            }
        }

        // C / C++: `[typedef] struct [Name] { Ty f; ... } [TypedefName];`
        if lang.is_c_like() && matches!(&toks[i], Tok::Ident(w) if w == "struct") {
            let mut k = i + 1;
            let tag = if let Some(Tok::Ident(nm)) = toks.get(k).cloned() {
                k += 1;
                Some(nm)
            } else {
                None
            };
            if matches!(toks.get(k), Some(Tok::Sym("{"))) {
                k += 1;
                let mut fields = Vec::new();
                let mut ok = true;
                while k < n && !matches!(toks.get(k), Some(Tok::Sym("}"))) {
                    if let Some((fty, _, _, _)) = parse_simple_field_ty(toks, &mut k, &structs) {
                        if let Some(Tok::Ident(fname)) = toks.get(k).cloned() {
                            k += 1;
                            if matches!(toks.get(k), Some(Tok::Sym(";"))) {
                                k += 1;
                                fields.push(format!("{fname}: {fty}"));
                                continue;
                            }
                        }
                    }
                    ok = false;
                    break;
                }
                if matches!(toks.get(k), Some(Tok::Sym("}"))) {
                    k += 1;
                }
                let td_name = if let Some(Tok::Ident(tn)) = toks.get(k).cloned() {
                    Some(tn)
                } else {
                    None
                };
                if ok && !fields.is_empty() {
                    let spec = format!("{{ {} }}", fields.join(", "));
                    if let Some(t) = tag {
                        structs.insert(t, spec.clone());
                    }
                    if let Some(td) = td_name {
                        structs.insert(td, spec);
                    }
                }
                i = k;
                continue;
            }
        }

        // TypeScript: `interface Name { f: bigint; ... }`
        if lang == SourceLang::TypeScript && matches!(&toks[i], Tok::Ident(w) if w == "interface") {
            let mut k = i + 1;
            if let Some(Tok::Ident(sname)) = toks.get(k).cloned() {
                k += 1;
                if matches!(toks.get(k), Some(Tok::Sym("{"))) {
                    k += 1;
                    let mut fields = Vec::new();
                    let mut ok = true;
                    while k < n && !matches!(toks.get(k), Some(Tok::Sym("}"))) {
                        if matches!(toks.get(k), Some(Tok::Ident(w)) if w == "readonly") {
                            k += 1;
                        }
                        if let Some(Tok::Ident(fname)) = toks.get(k).cloned() {
                            k += 1;
                            if matches!(toks.get(k), Some(Tok::Sym(":"))) {
                                k += 1;
                                if let Some((fty, _, _, _)) =
                                    parse_simple_field_ty(toks, &mut k, &structs)
                                {
                                    fields.push(format!("{fname}: {fty}"));
                                    if matches!(toks.get(k), Some(Tok::Sym(";" | ","))) {
                                        k += 1;
                                    }
                                    continue;
                                }
                            }
                        }
                        ok = false;
                        break;
                    }
                    if ok && !fields.is_empty() {
                        structs.insert(sname, format!("{{ {} }}", fields.join(", ")));
                    }
                    i = k;
                    continue;
                }
            }
        }

        i += 1;
    }
    CollectedStructs {
        structs,
        tuple_structs,
        struct_domains,
        struct_str_fields,
    }
}

/// Pre-scan top-level integer/boolean `const` declarations (`pub const NOTE_SIZE: usize = 64;`,
/// `const MAX_BYTES: usize = 32 * 1024;`, etc.) across Rust, Zig, C/C++, and TypeScript.
pub(super) fn collect_module_consts(toks: &[Tok], lang: SourceLang) -> BTreeMap<String, SExpr> {
    let mut consts = BTreeMap::new();
    let n = toks.len();
    let mut i = 0usize;
    let mut depth = 0usize;

    let parse_const_atom = |toks: &[Tok],
                            pos: &mut usize,
                            lang: SourceLang,
                            consts: &BTreeMap<String, SExpr>|
     -> Option<i128> {
        let neg = matches!(toks.get(*pos), Some(Tok::Sym("-")));
        if neg {
            *pos += 1;
        }
        match toks.get(*pos) {
            Some(Tok::Int(v, _)) => {
                *pos += 1;
                let iv = i128::try_from(*v).ok()?;
                Some(if neg { iv.checked_neg()? } else { iv })
            }
            Some(Tok::Ident(w)) if lang == SourceLang::Rust => {
                if matches!(toks.get(*pos + 1), Some(Tok::Sym("::"))) {
                    if let Some(Tok::Ident(mem)) = toks.get(*pos + 2) {
                        if let Some((lo, hi)) = type_bounds(&w.to_ascii_lowercase()) {
                            let val = match mem.as_str() {
                                "MAX" => Some(hi),
                                "MIN" => Some(lo),
                                _ => None,
                            };
                            if let Some(v) = val {
                                *pos += 3;
                                return Some(if neg { v.checked_neg()? } else { v });
                            }
                        }
                    }
                    return None;
                }
                match consts.get(w) {
                    Some(SExpr::Int(v, _)) => {
                        *pos += 1;
                        let iv = i128::try_from(*v).ok()?;
                        Some(if neg { iv.checked_neg()? } else { iv })
                    }
                    Some(SExpr::Unary("-", inner)) => {
                        if let SExpr::Int(v, _) = inner.as_ref() {
                            *pos += 1;
                            let iv = i128::try_from(*v).ok()?.checked_neg()?;
                            Some(if neg { iv.checked_neg()? } else { iv })
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            Some(Tok::Ident(w)) => match consts.get(w) {
                Some(SExpr::Int(v, _)) => {
                    *pos += 1;
                    let iv = i128::try_from(*v).ok()?;
                    Some(if neg { iv.checked_neg()? } else { iv })
                }
                _ => None,
            },
            _ => None,
        }
    };

    while i < n {
        match &toks[i] {
            Tok::Sym("{") => {
                depth += 1;
                i += 1;
                continue;
            }
            Tok::Sym("}") => {
                depth = depth.saturating_sub(1);
                i += 1;
                continue;
            }
            _ => {}
        }
        if depth > 0 {
            i += 1;
            continue;
        }

        if matches!(&toks[i], Tok::Ident(w) if w == "const") {
            let mut k = i + 1;
            if let Some(Tok::Ident(cname)) = toks.get(k).cloned() {
                k += 1;
                let mut ty_hint = None;
                if matches!(toks.get(k), Some(Tok::Sym(":"))) {
                    k += 1;
                    if let Some(Tok::Ident(tw)) = toks.get(k) {
                        ty_hint = SymType::parse(tw, lang);
                    }
                    let mut bd = 0usize;
                    while k < n {
                        match toks.get(k) {
                            Some(Tok::Sym("[")) => bd += 1,
                            Some(Tok::Sym("]")) => bd = bd.saturating_sub(1),
                            Some(Tok::Sym("=" | ";")) if bd == 0 => break,
                            _ => {}
                        }
                        k += 1;
                    }
                }
                if matches!(toks.get(k), Some(Tok::Sym("="))) {
                    k += 1;
                    if let Some(Tok::Bool(b)) = toks.get(k) {
                        if matches!(toks.get(k + 1), Some(Tok::Sym(";"))) {
                            consts.insert(cname, SExpr::Bool(*b));
                            i = k + 2;
                            continue;
                        }
                    } else if matches!(toks.get(k), Some(Tok::Sym("*")))
                        && matches!(toks.get(k + 1), Some(Tok::ByteStr(_)))
                        && matches!(toks.get(k + 2), Some(Tok::Sym(";")))
                    {
                        if let Some(Tok::ByteStr(bs)) = toks.get(k + 1) {
                            if bs.len() <= MAX_ARRAY_LEN {
                                consts.insert(cname, SExpr::ByteSliceLit(bs.clone()));
                            }
                        }
                        i = k + 3;
                        continue;
                    } else if matches!(toks.get(k), Some(Tok::ByteStr(_)))
                        && matches!(toks.get(k + 1), Some(Tok::Sym(";")))
                    {
                        if let Some(Tok::ByteStr(bs)) = toks.get(k) {
                            if bs.len() <= MAX_ARRAY_LEN {
                                consts.insert(cname, SExpr::ByteSliceLit(bs.clone()));
                            }
                        }
                        i = k + 2;
                        continue;
                    } else if matches!(toks.get(k), Some(Tok::Str(_)))
                        && matches!(toks.get(k + 1), Some(Tok::Sym(";")))
                    {
                        if let Some(Tok::Str(s)) = toks.get(k) {
                            if s.len() <= MAX_ARRAY_LEN {
                                consts.insert(cname, SExpr::ByteSliceLit(s.as_bytes().to_vec()));
                            }
                        }
                        i = k + 2;
                        continue;
                    } else if let Some(Tok::Ident(alias)) = toks.get(k) {
                        if matches!(toks.get(k + 1), Some(Tok::Sym(";"))) {
                            if let Some(prev_expr) = consts.get(alias).cloned() {
                                consts.insert(cname, prev_expr);
                                i = k + 2;
                                continue;
                            }
                        }
                    }
                    if let Some(mut acc) = parse_const_atom(toks, &mut k, lang, &consts) {
                        let mut ok_fold = true;
                        while !matches!(toks.get(k), Some(Tok::Sym(";"))) {
                            if let Some(&Tok::Sym(op)) = toks.get(k) {
                                if matches!(op, "+" | "-" | "*" | "<<" | ">>" | "|" | "&" | "^") {
                                    k += 1;
                                    if let Some(rhs) = parse_const_atom(toks, &mut k, lang, &consts)
                                    {
                                        let next = match op {
                                            "+" => acc.checked_add(rhs),
                                            "-" => acc.checked_sub(rhs),
                                            "*" => acc.checked_mul(rhs),
                                            "<<" if (0..120).contains(&rhs) => {
                                                acc.checked_shl(rhs as u32)
                                            }
                                            ">>" if (0..120).contains(&rhs) => {
                                                acc.checked_shr(rhs as u32)
                                            }
                                            "|" => Some(acc | rhs),
                                            "&" => Some(acc & rhs),
                                            "^" => Some(acc ^ rhs),
                                            _ => None,
                                        };
                                        if let Some(nv) = next {
                                            acc = nv;
                                            continue;
                                        }
                                    }
                                }
                            }
                            ok_fold = false;
                            break;
                        }
                        if ok_fold && matches!(toks.get(k), Some(Tok::Sym(";"))) {
                            let expr = if acc < 0 {
                                SExpr::Unary("-", Box::new(SExpr::Int(acc.unsigned_abs(), ty_hint)))
                            } else {
                                SExpr::Int(acc as u128, ty_hint)
                            };
                            consts.insert(cname, expr);
                            i = k + 1;
                            continue;
                        }
                    }
                }
            }
        }
        i += 1;
    }
    consts
}

/// Propagate known target array length `K` into `.try_into()` calls nested inside transparent
/// `Option`/`Result` unwrappers (e.g. `u32::from_le_bytes(sl.try_into().ok()?)`, `let a: [u8; 8] = sl.try_into().unwrap();`).
fn inject_try_into_len(expr: &mut SExpr, target_len: usize) {
    match expr {
        SExpr::Try(inner) => inject_try_into_len(inner, target_len),
        SExpr::MethodCall { recv, method, args } => {
            if method == "try_into" && args.is_empty() {
                args.push(SExpr::Int(target_len as u128, None));
            } else if matches!(method.as_str(), "ok" | "unwrap" | "expect") && args.is_empty() {
                inject_try_into_len(recv, target_len);
            }
        }
        _ => {}
    }
}

impl<'a> Parser<'a> {
    pub(super) fn new(toks: &'a [Tok], tok_lines: &'a [u32], lang: SourceLang) -> Self {
        let enums = collect_module_enums(toks, lang);
        let closed_enums = collect_closed_enums(toks, lang);
        let tagged_enums = collect_tagged_enums(toks, lang);
        let mut pre_structs = BTreeMap::new();
        for (ename, info) in &tagged_enums {
            pre_structs.insert(
                ename.clone(),
                format!("{{ __tag: u8, __payload: {} }}", info.payload_spec),
            );
        }
        let consts = collect_module_consts(toks, lang);
        let col = collect_module_structs(
            toks,
            lang,
            &closed_enums,
            &tagged_enums,
            &consts,
            &pre_structs,
        );
        Self {
            toks,
            tok_lines,
            pos: 0,
            lang,
            enums,
            closed_enums,
            tagged_enums,
            structs: col.structs,
            tuple_structs: col.tuple_structs,
            struct_domains: col.struct_domains,
            struct_str_fields: col.struct_str_fields,
            consts,
            current_impl_type: None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn new_with_context(
        toks: &'a [Tok],
        tok_lines: &'a [u32],
        lang: SourceLang,
        enums: BTreeMap<String, i128>,
        closed_enums: BTreeMap<String, Vec<i128>>,
        tagged_enums: BTreeMap<String, TaggedEnumInfo>,
        structs: BTreeMap<String, String>,
        tuple_structs: BTreeMap<String, usize>,
        struct_domains: BTreeMap<String, Vec<(String, ParamDomain)>>,
        struct_str_fields: BTreeMap<String, Vec<String>>,
        consts: BTreeMap<String, SExpr>,
    ) -> Self {
        Self {
            toks,
            tok_lines,
            pos: 0,
            lang,
            enums,
            closed_enums,
            tagged_enums,
            structs,
            tuple_structs,
            struct_domains,
            struct_str_fields,
            consts,
            current_impl_type: None,
        }
    }

    pub(super) fn cur_line(&self) -> u32 {
        self.tok_lines
            .get(self.pos)
            .copied()
            .or_else(|| self.tok_lines.last().copied())
            .unwrap_or(1)
    }

    fn peek(&self) -> Option<&'a Tok> {
        self.toks.get(self.pos)
    }

    fn peek_n(&self, n: usize) -> Option<&'a Tok> {
        self.toks.get(self.pos + n)
    }

    fn bump(&mut self) -> Option<&'a Tok> {
        let t = self.toks.get(self.pos)?;
        self.pos += 1;
        Some(t)
    }

    fn eat_sym(&mut self, s: &str) -> bool {
        if matches!(self.peek(), Some(Tok::Sym(x)) if *x == s) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_sym(&mut self, s: &str) -> Result<(), String> {
        if self.eat_sym(s) {
            Ok(())
        } else {
            Err(format!("expected '{s}', found {:?}", self.peek()))
        }
    }

    fn eat_ident(&mut self, kw: &str) -> bool {
        if matches!(self.peek(), Some(Tok::Ident(x)) if x == kw) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_ident_name(&mut self) -> Result<String, String> {
        match self.bump() {
            Some(Tok::Ident(s)) => Ok(s.clone()),
            other => Err(format!("expected identifier, found {other:?}")),
        }
    }

    fn skip_newlines(&mut self) {
        while matches!(self.peek(), Some(Tok::Newline)) {
            self.pos += 1;
        }
    }

    fn skip_balanced(&mut self, open: &str, close: &str) -> Result<(), String> {
        self.expect_sym(open)?;
        let mut depth = 1usize;
        while depth > 0 {
            match self.bump() {
                Some(Tok::Sym(s)) if *s == open => depth += 1,
                Some(Tok::Sym(s)) if *s == close => depth -= 1,
                None => return Err(format!("unterminated '{open}'")),
                _ => {}
            }
        }
        Ok(())
    }

    fn find_matching_brace(&self, open_pos: usize) -> Option<usize> {
        if !matches!(self.toks.get(open_pos), Some(Tok::Sym("{"))) {
            return None;
        }
        let mut depth = 1usize;
        let mut k = open_pos + 1;
        while k < self.toks.len() {
            match &self.toks[k] {
                Tok::Sym("{") => depth += 1,
                Tok::Sym("}") => {
                    depth -= 1;
                    if depth == 0 {
                        return Some(k);
                    }
                }
                _ => {}
            }
            k += 1;
        }
        None
    }

    /// Skip `<...>` generic/lifetime parameter list; returns `true` iff it contained only lifetimes.
    fn skip_angle_generics(&mut self) -> bool {
        if !self.eat_sym("<") {
            return true;
        }
        let mut depth = 1usize;
        let mut lifetimes_only = true;
        while depth > 0 && self.pos < self.toks.len() {
            match self.bump() {
                Some(Tok::Sym("<")) => {
                    depth += 1;
                    lifetimes_only = false;
                }
                Some(Tok::Sym(">")) => depth -= 1,
                Some(Tok::Sym(">>")) => depth = depth.saturating_sub(2),
                Some(Tok::Lifetime(_)) | Some(Tok::Sym(",")) => {}
                _ => lifetimes_only = false,
            }
        }
        lifetimes_only
    }

    fn parse_type_tokens(&mut self) -> Option<SymType> {
        let save = self.pos;
        let mut words = Vec::new();
        while let Some(Tok::Ident(w)) = self.peek() {
            if matches!(
                w.as_str(),
                "const"
                    | "unsigned"
                    | "signed"
                    | "long"
                    | "short"
                    | "int"
                    | "char"
                    | "bool"
                    | "boolean"
                    | "bigint"
                    | "SafeInt53"
                    | "u8"
                    | "u16"
                    | "u32"
                    | "u64"
                    | "usize"
                    | "i8"
                    | "i16"
                    | "i32"
                    | "i64"
                    | "isize"
                    | "uint8_t"
                    | "uint16_t"
                    | "uint32_t"
                    | "uint64_t"
                    | "int8_t"
                    | "int16_t"
                    | "int32_t"
                    | "int64_t"
                    | "size_t"
                    | "ssize_t"
                    | "_Bool"
            ) {
                words.push(w.as_str());
                self.pos += 1;
            } else {
                break;
            }
        }
        if words.is_empty() {
            self.pos = save;
            return None;
        }
        let joined = words.join(" ");
        if self.lang == SourceLang::Rust && joined == "char" {
            return Some(SymType::fixed(32, false));
        }
        if let Some(ty) = SymType::parse(&joined, self.lang) {
            Some(ty)
        } else {
            self.pos = save;
            None
        }
    }

    /// Parse a scalar or composite parameter/return type into `(Option<SymType>, Option<spec_type_str>)`.
    fn parse_rich_type_spec(&mut self) -> (Option<SymType>, Option<String>) {
        let save = self.pos;
        // Handle `&['a] [mut]` / `*const` / `*mut`
        let mut is_ref = false;
        let mut is_mut = false;
        if self.eat_sym("&") {
            is_ref = true;
            if matches!(self.peek(), Some(Tok::Lifetime(_))) {
                self.pos += 1;
            }
            if self.eat_ident("mut") {
                is_mut = true;
            }
        } else if self.eat_sym("*") {
            is_ref = true;
            if self.eat_ident("mut") {
                is_mut = true;
            } else {
                let _ = self.eat_ident("const");
            }
        }

        // Rust `&str` / `&'a str` and Python `str` -> bounded UTF-8 byte slice `[u8; <= 16]`
        if ((self.lang == SourceLang::Rust && is_ref && !is_mut) || self.lang == SourceLang::Python)
            && self.eat_ident("str")
        {
            return (None, Some(String::from("[u8; <= 16]")));
        }

        // Zig `?T`
        if self.lang == SourceLang::Zig && self.eat_sym("?") {
            let (_, inner) = self.parse_rich_type_spec();
            if let Some(it) = inner {
                return (None, Some(format!("?{it}")));
            }
            self.pos = save;
            return (None, None);
        }

        // Zig `[]const T` / `[]T`, Rust `[T; N]` / `[T]`
        if self.eat_sym("[") {
            if self.eat_sym("]") {
                let zig_const = self.eat_ident("const");
                let (_, elem) = self.parse_rich_type_spec();
                if let Some(et) = elem {
                    let s = if zig_const {
                        format!("[]const {et}")
                    } else {
                        format!("[]{et}")
                    };
                    return (None, Some(s));
                }
                self.pos = save;
                return (None, None);
            }
            let (_, elem) = self.parse_rich_type_spec();
            if let Some(et) = elem {
                if self.eat_sym(";") {
                    let len_opt = match self.peek() {
                        Some(&Tok::Int(len, _)) => Some(len),
                        Some(Tok::Ident(cname)) => match self.consts.get(cname) {
                            Some(SExpr::Int(len, _)) => Some(*len),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(len) = len_opt {
                        self.pos += 1;
                        if self.eat_sym("]") {
                            let prefix = if is_mut {
                                "&mut "
                            } else if is_ref {
                                "&"
                            } else {
                                ""
                            };
                            return (None, Some(format!("{prefix}[{et}; {len}]")));
                        }
                    }
                } else if self.eat_sym("]") {
                    let prefix = if is_mut { "&mut " } else { "&" };
                    return (None, Some(format!("{prefix}[{et}]")));
                }
            }
            self.pos = save;
            return (None, None);
        }

        // Tuple `(T1, T2, ...)` or Rust unit `()`
        if self.eat_sym("(") {
            if self.eat_sym(")") {
                return (None, Some(String::from("()")));
            }
            let mut elems = Vec::new();
            while !self.eat_sym(")") {
                let (_, et) = self.parse_rich_type_spec();
                let Some(et_s) = et else {
                    self.pos = save;
                    return (None, None);
                };
                elems.push(et_s);
                let _ = self.eat_sym(",");
            }
            if elems.len() >= 2 {
                return (None, Some(format!("({})", elems.join(", "))));
            }
            self.pos = save;
            return (None, None);
        }

        // Rust `Option<T>` / `Result<T, E>` / Python `list[T]` / `Optional[T]`
        if let Some(Tok::Ident(ident)) = self.peek().cloned() {
            if matches!(ident.as_str(), "Option" | "Result")
                && matches!(self.peek_n(1), Some(Tok::Sym("<")))
            {
                self.pos += 2;
                let (_, t1) = self.parse_rich_type_spec();
                if ident == "Option" {
                    if let Some(t1s) = t1 {
                        if self.eat_sym(">") {
                            return (None, Some(format!("Option<{t1s}>")));
                        }
                    }
                } else if let Some(t1s) = t1 {
                    if self.eat_sym(",") {
                        let (_, t2) = self.parse_rich_type_spec();
                        if let Some(t2s) = t2 {
                            if self.eat_sym(">") {
                                return (None, Some(format!("Result<{t1s}, {t2s}>")));
                            }
                        }
                    }
                }
                self.pos = save;
                return (None, None);
            }
            if self.lang == SourceLang::Python
                && matches!(ident.as_str(), "list" | "List" | "Sequence" | "Optional")
                && matches!(self.peek_n(1), Some(Tok::Sym("[")))
            {
                self.pos += 2;
                let (_, inner) = self.parse_rich_type_spec();
                if let Some(it) = inner {
                    if self.eat_sym("]") {
                        let out = if ident == "Optional" {
                            format!("Option<{it}>")
                        } else {
                            format!("list[{it}]")
                        };
                        return (None, Some(out));
                    }
                }
                self.pos = save;
                return (None, None);
            }
            if self.lang == SourceLang::TypeScript && ident == "readonly" {
                self.pos += 1;
                let (_, inner) = self.parse_rich_type_spec();
                return (None, inner);
            }
        }

        // Scalar type (possibly followed by TypeScript `[]`)
        if let Some(ty) = self.parse_type_tokens() {
            if self.lang == SourceLang::TypeScript && self.eat_sym("[") && self.eat_sym("]") {
                return (None, Some(format!("{}[]", ty.to_spec_str())));
            }
            let spec = if is_mut {
                format!("&mut {}", ty.to_spec_str())
            } else {
                String::from(ty.to_spec_str())
            };
            return (if is_ref && is_mut { None } else { Some(ty) }, Some(spec));
        }

        // Local module struct name (`Point`, `CapRights`, `Cursor<'a>`, `Self`) or closed C-like enum
        if let Some(Tok::Ident(sname)) = self.peek().cloned() {
            if sname == "Self" {
                if let Some((ref impl_nm, ref self_spec_opt)) = self.current_impl_type {
                    if self.closed_enums.contains_key(impl_nm) {
                        self.pos += 1;
                        let ty = SymType::fixed(64, true);
                        let spec = if is_mut {
                            String::from("&mut i64")
                        } else {
                            String::from("i64")
                        };
                        return (if is_ref && is_mut { None } else { Some(ty) }, Some(spec));
                    }
                    if let Some(ref self_spec) = self_spec_opt {
                        self.pos += 1;
                        let spec = if is_mut {
                            format!("&mut {self_spec}")
                        } else {
                            self_spec.clone()
                        };
                        return (None, Some(spec));
                    }
                }
            }
            if self.closed_enums.contains_key(&sname) {
                self.pos += 1;
                let ty = SymType::fixed(64, true);
                let spec = if is_mut {
                    String::from("&mut i64")
                } else {
                    String::from("i64")
                };
                return (if is_ref && is_mut { None } else { Some(ty) }, Some(spec));
            }
            if let Some(struct_spec) = self.structs.get(&sname).cloned() {
                self.pos += 1;
                if matches!(self.peek(), Some(Tok::Sym("<"))) && !self.skip_angle_generics() {
                    self.pos = save;
                    return (None, None);
                }
                let spec = if is_mut {
                    format!("&mut {struct_spec}")
                } else {
                    struct_spec
                };
                return (None, Some(spec));
            }
        }

        self.pos = save;
        (None, None)
    }

    pub(super) fn parse_module_functions(
        &mut self,
    ) -> Result<BTreeMap<String, SourceFnDef>, String> {
        let mut fns = BTreeMap::new();
        while self.pos < self.toks.len() {
            match self.lang {
                SourceLang::Python => {
                    self.skip_newlines();
                    if self.pos >= self.toks.len() {
                        break;
                    }
                    if self.eat_sym("@") {
                        while !matches!(self.peek(), None | Some(Tok::Newline)) {
                            self.pos += 1;
                        }
                        continue;
                    }
                    if self.eat_ident("def") {
                        let def = self.parse_python_fn()?;
                        fns.insert(def.name.clone(), def);
                    } else {
                        // Skip top-level non-def line (e.g. `from typing import ...`)
                        while !matches!(self.peek(), None | Some(Tok::Newline)) {
                            self.pos += 1;
                        }
                    }
                }
                SourceLang::Rust => {
                    if self.eat_sym("#") {
                        let _ = self.eat_sym("!");
                        if matches!(self.peek(), Some(Tok::Sym("["))) {
                            let _ = self.skip_balanced("[", "]");
                        }
                        continue;
                    }
                    if self.eat_ident("macro_rules") {
                        let _ = self.eat_sym("!");
                        let _ = self.expect_ident_name();
                        if matches!(self.peek(), Some(Tok::Sym("{"))) {
                            let _ = self.skip_balanced("{", "}");
                        } else if matches!(self.peek(), Some(Tok::Sym("("))) {
                            let _ = self.skip_balanced("(", ")");
                            let _ = self.eat_sym(";");
                        }
                        continue;
                    }
                    if self.eat_ident("impl") {
                        // Support `impl<'a> StructName<'a> { ... }` and skip trait impls cleanly
                        let impl_lifetimes_only = self.skip_angle_generics();
                        let mut type_name_opt: Option<String> = None;
                        let mut is_trait_impl = false;
                        while self.pos < self.toks.len()
                            && !matches!(self.peek(), Some(Tok::Sym("{")))
                        {
                            if self.eat_ident("for") {
                                is_trait_impl = true;
                                type_name_opt = None;
                                continue;
                            }
                            if self.eat_ident("where") {
                                while self.pos < self.toks.len()
                                    && !matches!(self.peek(), Some(Tok::Sym("{")))
                                {
                                    self.pos += 1;
                                }
                                break;
                            }
                            if matches!(self.peek(), Some(Tok::Sym("<"))) {
                                let _ = self.skip_angle_generics();
                                continue;
                            }
                            if let Some(Tok::Ident(nm)) = self.peek().cloned() {
                                type_name_opt = Some(nm);
                            }
                            self.pos += 1;
                        }
                        if matches!(self.peek(), Some(Tok::Sym("{"))) {
                            self.pos += 1;
                            let type_name = type_name_opt.unwrap_or_else(|| String::from("_Impl"));
                            let self_spec = if impl_lifetimes_only && !is_trait_impl {
                                self.structs.get(&type_name).cloned().or_else(|| {
                                    self.closed_enums
                                        .contains_key(&type_name)
                                        .then(|| String::from("i64"))
                                })
                            } else {
                                None
                            };
                            self.current_impl_type = Some((type_name.clone(), self_spec.clone()));
                            while self.pos < self.toks.len() && !self.eat_sym("}") {
                                if self.eat_sym("#") {
                                    if matches!(self.peek(), Some(Tok::Sym("["))) {
                                        let _ = self.skip_balanced("[", "]");
                                    }
                                    continue;
                                }
                                if self.eat_ident("fn") {
                                    if let Ok(def) =
                                        self.parse_rust_or_zig_fn_with_self(self_spec.as_deref())
                                    {
                                        let qual = format!("{type_name}::{}", def.name);
                                        fns.insert(qual, def.clone());
                                        fns.entry(def.name.clone()).or_insert(def);
                                    }
                                } else if matches!(self.peek(), Some(Tok::Sym("{"))) {
                                    let _ = self.skip_balanced("{", "}");
                                } else {
                                    self.pos += 1;
                                }
                            }
                            self.current_impl_type = None;
                            continue;
                        }
                    }
                    if self.eat_ident("fn") {
                        if let Ok(def) = self.parse_rust_or_zig_fn_with_self(None) {
                            fns.insert(def.name.clone(), def);
                        }
                    } else if matches!(self.peek(), Some(Tok::Sym("{"))) {
                        let _ = self.skip_balanced("{", "}");
                    } else {
                        self.pos += 1;
                    }
                }
                SourceLang::Zig => {
                    if self.eat_ident("fn") {
                        if let Ok(def) = self.parse_rust_or_zig_fn_with_self(None) {
                            fns.insert(def.name.clone(), def);
                        }
                    } else if matches!(self.peek(), Some(Tok::Sym("{"))) {
                        let _ = self.skip_balanced("{", "}");
                    } else {
                        self.pos += 1;
                    }
                }
                SourceLang::TypeScript => {
                    if self.eat_ident("function") {
                        if let Ok(def) = self.parse_ts_fn() {
                            fns.insert(def.name.clone(), def);
                        }
                    } else if matches!(self.peek(), Some(Tok::Sym("{"))) {
                        let _ = self.skip_balanced("{", "}");
                    } else {
                        self.pos += 1;
                    }
                }
                SourceLang::C | SourceLang::Cpp => {
                    let save = self.pos;
                    if let Ok(def) = self.parse_c_fn() {
                        fns.insert(def.name.clone(), def);
                    } else {
                        self.pos = save;
                        if matches!(self.peek(), Some(Tok::Sym("{"))) {
                            let _ = self.skip_balanced("{", "}");
                        } else {
                            self.pos += 1;
                        }
                    }
                }
            }
        }
        Ok(fns)
    }

    fn parse_python_fn(&mut self) -> Result<SourceFnDef, String> {
        let start_line = self.cur_line();
        let name = self.expect_ident_name()?;
        self.expect_sym("(")?;
        let mut params = Vec::new();
        let mut param_specs = Vec::new();
        let mut unmodeled_sig: Option<String> = None;
        while !self.eat_sym(")") {
            let pname = self.expect_ident_name()?;
            let (ty, spec) = if self.eat_sym(":") {
                let parsed = self.parse_rich_type_spec();
                if parsed.0.is_none() && parsed.1.is_none() && unmodeled_sig.is_none() {
                    unmodeled_sig = Some(format!("unmodeled parameter type for '{pname}'"));
                }
                parsed
            } else {
                (None, None)
            };
            // Skip any remaining complex type tokens before `,` or `)`
            while !matches!(self.peek(), None | Some(Tok::Sym("," | ")"))) {
                self.pos += 1;
            }
            params.push((pname, ty));
            param_specs.push(spec);
            let _ = self.eat_sym(",");
        }
        let mut ret_type = None;
        let mut ret_spec = None;
        if self.eat_sym("->") {
            let (rt, rs) = self.parse_rich_type_spec();
            ret_type = rt;
            ret_spec = rs;
            while !matches!(self.peek(), None | Some(Tok::Sym(":"))) {
                self.pos += 1;
            }
        }
        self.expect_sym(":")?;
        self.skip_newlines();
        let body = self.parse_python_block()?;
        Ok(SourceFnDef {
            name,
            params,
            param_specs,
            param_domains: BTreeMap::new(),
            str_param_paths: Vec::new(),
            ret_type,
            ret_spec,
            start_line,
            body,
            unmodeled_reason: unmodeled_sig,
        })
    }

    fn parse_rust_or_zig_fn_with_self(
        &mut self,
        impl_self_spec: Option<&str>,
    ) -> Result<SourceFnDef, String> {
        let start_line = self.cur_line();
        let name = self.expect_ident_name()?;
        let mut unmodeled_sig: Option<String> = None;
        if matches!(self.peek(), Some(Tok::Sym("<"))) && !self.skip_angle_generics() {
            unmodeled_sig = Some(String::from("generic type parameters are not modeled"));
        }
        if !self.eat_sym("(") {
            return Err(String::from("expected '(' in fn signature"));
        }
        let mut params = Vec::new();
        let mut param_specs = Vec::new();
        let mut param_domains: BTreeMap<String, ParamDomain> = BTreeMap::new();
        let mut str_param_paths: Vec<String> = Vec::new();
        let record_type_meta = |root_path: &str,
                                type_nm: &str,
                                closed_enums: &BTreeMap<String, Vec<i128>>,
                                tagged_enums: &BTreeMap<String, TaggedEnumInfo>,
                                struct_domains: &BTreeMap<String, Vec<(String, ParamDomain)>>,
                                struct_str_fields: &BTreeMap<String, Vec<String>>,
                                param_domains: &mut BTreeMap<String, ParamDomain>,
                                str_param_paths: &mut Vec<String>| {
            if let Some(discs) = closed_enums.get(type_nm) {
                param_domains.insert(
                    root_path.to_string(),
                    ParamDomain::ClosedDiscs(discs.clone()),
                );
            } else if let Some(info) = tagged_enums.get(type_nm) {
                param_domains.insert(
                    root_path.to_string(),
                    ParamDomain::TaggedCanonical {
                        total: info.total_variants,
                        unit_tags: info.unit_variants.values().copied().collect(),
                    },
                );
            }
            if let Some(sub_doms) = struct_domains.get(type_nm) {
                for (fp, fd) in sub_doms {
                    param_domains.insert(format!("{root_path}.{fp}"), fd.clone());
                }
            }
            if let Some(sub_strs) = struct_str_fields.get(type_nm) {
                for fp in sub_strs {
                    str_param_paths.push(format!("{root_path}.{fp}"));
                }
            }
        };
        while !self.eat_sym(")") {
            if self.pos >= self.toks.len() {
                return Err(String::from("unterminated parameter list"));
            }
            // Rust receiver `&['a] [mut] self`, `self`, `mut self`
            if self.lang == SourceLang::Rust {
                let save = self.pos;
                let has_ref = self.eat_sym("&");
                if has_ref && matches!(self.peek(), Some(Tok::Lifetime(_))) {
                    self.pos += 1;
                }
                let has_mut = self.eat_ident("mut");
                if self.eat_ident("self") {
                    let s_spec = impl_self_spec.map(|base| {
                        if has_ref && has_mut {
                            format!("&mut {base}")
                        } else {
                            String::from(base)
                        }
                    });
                    if let Some((ref impl_nm, _)) = self.current_impl_type {
                        record_type_meta(
                            "self",
                            impl_nm,
                            &self.closed_enums,
                            &self.tagged_enums,
                            &self.struct_domains,
                            &self.struct_str_fields,
                            &mut param_domains,
                            &mut str_param_paths,
                        );
                    }
                    if s_spec.is_none() && unmodeled_sig.is_none() {
                        unmodeled_sig = Some(String::from(
                            "unmodeled 'self' receiver type (non-scalar struct or trait)",
                        ));
                    }
                    params.push((String::from("self"), None));
                    param_specs.push(s_spec);
                    let _ = self.eat_sym(",");
                    continue;
                }
                self.pos = save;
            }
            let _ = self.eat_ident("mut");
            let pname = match self.expect_ident_name() {
                Ok(n) => n,
                Err(_) => {
                    if unmodeled_sig.is_none() {
                        unmodeled_sig = Some(String::from("unmodeled parameter pattern"));
                    }
                    while !matches!(self.peek(), None | Some(Tok::Sym("," | ")"))) {
                        self.pos += 1;
                    }
                    let _ = self.eat_sym(",");
                    continue;
                }
            };
            if !self.eat_sym(":") {
                if unmodeled_sig.is_none() {
                    unmodeled_sig = Some(format!("missing type annotation for '{pname}'"));
                }
                while !matches!(self.peek(), None | Some(Tok::Sym("," | ")"))) {
                    self.pos += 1;
                }
                let _ = self.eat_sym(",");
                continue;
            }
            if self.lang == SourceLang::Rust {
                let mut pk = self.pos;
                if matches!(self.toks.get(pk), Some(Tok::Sym("&"))) {
                    pk += 1;
                    if matches!(self.toks.get(pk), Some(Tok::Lifetime(_))) {
                        pk += 1;
                    }
                    let is_mut_r = matches!(self.toks.get(pk), Some(Tok::Ident(w)) if w == "mut");
                    if is_mut_r {
                        pk += 1;
                    }
                    if !is_mut_r && matches!(self.toks.get(pk), Some(Tok::Ident(w)) if w == "str") {
                        str_param_paths.push(pname.clone());
                    }
                }
                if matches!(self.toks.get(pk), Some(Tok::Sym("["))) {
                    if let Some(Tok::Ident(elem_tn)) = self.toks.get(pk + 1) {
                        let resolved_elem = if elem_tn == "Self" {
                            self.current_impl_type.as_ref().map(|(nm, _)| nm.as_str())
                        } else {
                            Some(elem_tn.as_str())
                        };
                        if let Some(etn) = resolved_elem {
                            record_type_meta(
                                &format!("{pname}.*"),
                                etn,
                                &self.closed_enums,
                                &self.tagged_enums,
                                &self.struct_domains,
                                &self.struct_str_fields,
                                &mut param_domains,
                                &mut str_param_paths,
                            );
                        }
                    }
                } else if let Some(Tok::Ident(tn)) = self.toks.get(pk) {
                    if tn == "Option" && matches!(self.toks.get(pk + 1), Some(Tok::Sym("<"))) {
                        if let Some(Tok::Ident(inner_tn)) = self.toks.get(pk + 2) {
                            record_type_meta(
                                &format!("{pname}.value"),
                                inner_tn,
                                &self.closed_enums,
                                &self.tagged_enums,
                                &self.struct_domains,
                                &self.struct_str_fields,
                                &mut param_domains,
                                &mut str_param_paths,
                            );
                        }
                    } else if tn == "Self" {
                        if let Some((ref impl_nm, _)) = self.current_impl_type {
                            record_type_meta(
                                &pname,
                                impl_nm,
                                &self.closed_enums,
                                &self.tagged_enums,
                                &self.struct_domains,
                                &self.struct_str_fields,
                                &mut param_domains,
                                &mut str_param_paths,
                            );
                        }
                    } else {
                        record_type_meta(
                            &pname,
                            tn,
                            &self.closed_enums,
                            &self.tagged_enums,
                            &self.struct_domains,
                            &self.struct_str_fields,
                            &mut param_domains,
                            &mut str_param_paths,
                        );
                    }
                }
            }
            let (ty, spec) = self.parse_rich_type_spec();
            let mut extra_type_toks = false;
            let mut angle_d = 0usize;
            let mut paren_d = 0usize;
            let mut brack_d = 0usize;
            while self.pos < self.toks.len() {
                if angle_d == 0
                    && paren_d == 0
                    && brack_d == 0
                    && matches!(self.peek(), Some(Tok::Sym("," | ")")))
                {
                    break;
                }
                extra_type_toks = true;
                match self.bump() {
                    Some(Tok::Sym("<")) => angle_d += 1,
                    Some(Tok::Sym(">")) => angle_d = angle_d.saturating_sub(1),
                    Some(Tok::Sym("(")) => paren_d += 1,
                    Some(Tok::Sym(")")) => paren_d = paren_d.saturating_sub(1),
                    Some(Tok::Sym("[")) => brack_d += 1,
                    Some(Tok::Sym("]")) => brack_d = brack_d.saturating_sub(1),
                    _ => {}
                }
            }
            if ((ty.is_none() && spec.is_none()) || extra_type_toks) && unmodeled_sig.is_none() {
                unmodeled_sig = Some(format!("unmodeled parameter type for '{pname}'"));
            }
            params.push((pname, ty));
            param_specs.push(if extra_type_toks { None } else { spec });
            let _ = self.eat_sym(",");
        }
        let mut ret_type = None;
        let ret_spec;
        if self.lang == SourceLang::Rust {
            if self.eat_sym("->") {
                let (rt, rs) = self.parse_rich_type_spec();
                ret_type = rt;
                ret_spec = rs;
            } else {
                ret_spec = Some(String::from("()"));
            }
        } else {
            // Zig return type appears directly before `{` (skipping `callconv(...)` if present)
            if self.eat_ident("callconv") && matches!(self.peek(), Some(Tok::Sym("("))) {
                let _ = self.skip_balanced("(", ")");
            }
            if self.eat_ident("void") {
                ret_spec = Some(String::from("()"));
            } else {
                let (rt, rs) = self.parse_rich_type_spec();
                ret_type = rt;
                ret_spec = rs;
            }
        }
        while !matches!(self.peek(), None | Some(Tok::Sym("{" | ";"))) {
            self.pos += 1;
        }
        if self.eat_sym(";") {
            return Err(String::from("function declaration without body"));
        }
        let Some(close_idx) = self.find_matching_brace(self.pos) else {
            return Err(String::from("unterminated function body"));
        };
        if let Some(reason) = unmodeled_sig {
            self.pos = close_idx + 1;
            return Ok(SourceFnDef {
                name,
                params,
                param_specs,
                param_domains,
                str_param_paths,
                ret_type,
                ret_spec,
                start_line,
                body: Vec::new(),
                unmodeled_reason: Some(reason),
            });
        }
        match self.parse_brace_block() {
            Ok(body) => Ok(SourceFnDef {
                name,
                params,
                param_specs,
                param_domains,
                str_param_paths,
                ret_type,
                ret_spec,
                start_line,
                body,
                unmodeled_reason: None,
            }),
            Err(reason) => {
                self.pos = close_idx + 1;
                Ok(SourceFnDef {
                    name,
                    params,
                    param_specs,
                    param_domains,
                    str_param_paths,
                    ret_type,
                    ret_spec,
                    start_line,
                    body: Vec::new(),
                    unmodeled_reason: Some(reason),
                })
            }
        }
    }

    fn parse_ts_fn(&mut self) -> Result<SourceFnDef, String> {
        let start_line = self.cur_line();
        let name = self.expect_ident_name()?;
        self.expect_sym("(")?;
        let mut params = Vec::new();
        let mut param_specs = Vec::new();
        let mut unmodeled_sig: Option<String> = None;
        while !self.eat_sym(")") {
            let pname = self.expect_ident_name()?;
            let (ty, spec) = if self.eat_sym(":") {
                let parsed = self.parse_rich_type_spec();
                if parsed.0.is_none() && parsed.1.is_none() && unmodeled_sig.is_none() {
                    unmodeled_sig = Some(format!("unmodeled parameter type for '{pname}'"));
                }
                parsed
            } else {
                (None, None)
            };
            while !matches!(self.peek(), None | Some(Tok::Sym("," | ")"))) {
                self.pos += 1;
            }
            params.push((pname, ty));
            param_specs.push(spec);
            let _ = self.eat_sym(",");
        }
        let (ret_type, ret_spec) = if self.eat_sym(":") {
            self.parse_rich_type_spec()
        } else {
            (None, None)
        };
        while !matches!(self.peek(), None | Some(Tok::Sym("{"))) {
            self.pos += 1;
        }
        let Some(close_idx) = self.find_matching_brace(self.pos) else {
            return Err(String::from("unterminated TypeScript function body"));
        };
        if let Some(reason) = unmodeled_sig {
            self.pos = close_idx + 1;
            return Ok(SourceFnDef {
                name,
                params,
                param_specs,
                param_domains: BTreeMap::new(),
                str_param_paths: Vec::new(),
                ret_type,
                ret_spec,
                start_line,
                body: Vec::new(),
                unmodeled_reason: Some(reason),
            });
        }
        match self.parse_brace_block() {
            Ok(body) => Ok(SourceFnDef {
                name,
                params,
                param_specs,
                param_domains: BTreeMap::new(),
                str_param_paths: Vec::new(),
                ret_type,
                ret_spec,
                start_line,
                body,
                unmodeled_reason: None,
            }),
            Err(reason) => {
                self.pos = close_idx + 1;
                Ok(SourceFnDef {
                    name,
                    params,
                    param_specs,
                    param_domains: BTreeMap::new(),
                    str_param_paths: Vec::new(),
                    ret_type,
                    ret_spec,
                    start_line,
                    body: Vec::new(),
                    unmodeled_reason: Some(reason),
                })
            }
        }
    }

    fn parse_c_fn(&mut self) -> Result<SourceFnDef, String> {
        let start_line = self.cur_line();
        while matches!(
            self.peek(),
            Some(Tok::Ident(w)) if matches!(w.as_str(), "static" | "inline" | "__inline__" | "extern" | "constexpr")
        ) {
            self.pos += 1;
        }
        let (ret_type, ret_spec) = if self.eat_ident("void") {
            (None, Some(String::from("()")))
        } else if let Some(ty) = self.parse_type_tokens() {
            (Some(ty), Some(String::from(ty.to_spec_str())))
        } else {
            let _ = self.eat_ident("struct");
            let sname = self.expect_ident_name()?;
            (None, self.structs.get(&sname).cloned())
        };
        let name = self.expect_ident_name()?;
        if !self.eat_sym("(") {
            return Err(String::from("not a C function signature"));
        }
        let mut params = Vec::new();
        let mut param_specs = Vec::new();
        let mut unmodeled_sig: Option<String> = None;
        if self.eat_ident("void") {
            self.expect_sym(")")?;
        } else {
            while !self.eat_sym(")") {
                let is_const = self.eat_ident("const");
                let (ty, base_spec) = if let Some(t) = self.parse_type_tokens() {
                    (Some(t), Some(String::from(t.to_spec_str())))
                } else {
                    let _ = self.eat_ident("struct");
                    let sname = self.expect_ident_name()?;
                    (None, self.structs.get(&sname).cloned())
                };
                let is_ptr = self.eat_sym("*");
                let pname = self.expect_ident_name()?;
                let mut is_arr = false;
                if self.eat_sym("[") {
                    is_arr = true;
                    while !self.eat_sym("]") {
                        if self.pos >= self.toks.len() {
                            return Err(String::from("unterminated C array parameter"));
                        }
                        self.pos += 1;
                    }
                }
                let final_ty = if is_ptr || is_arr { None } else { ty };
                let final_spec = if is_arr {
                    base_spec.map(|b| format!("&[{b}]"))
                } else if is_ptr {
                    base_spec.map(|b| if is_const { b } else { format!("&mut {b}") })
                } else {
                    base_spec
                };
                if final_ty.is_none() && final_spec.is_none() && unmodeled_sig.is_none() {
                    unmodeled_sig = Some(format!("unmodeled C parameter type for '{pname}'"));
                }
                params.push((pname, final_ty));
                param_specs.push(final_spec);
                if !self.eat_sym(",") {
                    self.expect_sym(")")?;
                    break;
                }
            }
        }
        if !matches!(self.peek(), Some(Tok::Sym("{"))) {
            return Err(String::from("prototype only"));
        }
        let Some(close_idx) = self.find_matching_brace(self.pos) else {
            return Err(String::from("unterminated C function body"));
        };
        if let Some(reason) = unmodeled_sig {
            self.pos = close_idx + 1;
            return Ok(SourceFnDef {
                name,
                params,
                param_specs,
                param_domains: BTreeMap::new(),
                str_param_paths: Vec::new(),
                ret_type,
                ret_spec,
                start_line,
                body: Vec::new(),
                unmodeled_reason: Some(reason),
            });
        }
        match self.parse_brace_block() {
            Ok(body) => Ok(SourceFnDef {
                name,
                params,
                param_specs,
                param_domains: BTreeMap::new(),
                str_param_paths: Vec::new(),
                ret_type,
                ret_spec,
                start_line,
                body,
                unmodeled_reason: None,
            }),
            Err(reason) => {
                self.pos = close_idx + 1;
                Ok(SourceFnDef {
                    name,
                    params,
                    param_specs,
                    param_domains: BTreeMap::new(),
                    str_param_paths: Vec::new(),
                    ret_type,
                    ret_spec,
                    start_line,
                    body: Vec::new(),
                    unmodeled_reason: Some(reason),
                })
            }
        }
    }

    fn parse_python_block(&mut self) -> Result<Vec<Stmt>, String> {
        if !matches!(self.bump(), Some(Tok::Indent)) {
            return Err(String::from("expected indented Python block"));
        }
        let mut stmts = Vec::new();
        loop {
            self.skip_newlines();
            if matches!(self.peek(), Some(Tok::Dedent) | None) {
                if matches!(self.peek(), Some(Tok::Dedent)) {
                    self.pos += 1;
                }
                break;
            }
            stmts.push(Stmt::Line(self.cur_line()));
            stmts.push(self.parse_python_stmt()?);
        }
        Ok(stmts)
    }

    fn parse_python_stmt(&mut self) -> Result<Stmt, String> {
        if self.eat_ident("pass") {
            self.skip_newlines();
            return Ok(Stmt::Noop);
        }
        if self.eat_ident("break") {
            self.skip_newlines();
            return Ok(Stmt::Break);
        }
        if self.eat_ident("continue") {
            self.skip_newlines();
            return Ok(Stmt::Continue);
        }
        if self.eat_ident("raise") {
            while !matches!(self.peek(), None | Some(Tok::Newline)) {
                self.pos += 1;
            }
            self.skip_newlines();
            return Ok(Stmt::Expr(SExpr::ExplicitTrap(
                "Python raise exception reached",
            )));
        }
        if self.eat_ident("return") {
            let e = self.parse_expr()?;
            self.skip_newlines();
            return Ok(Stmt::Return(e));
        }
        if self.eat_ident("assert") {
            let c = self.parse_expr()?;
            if self.eat_sym(",") {
                while !matches!(self.peek(), None | Some(Tok::Newline)) {
                    self.pos += 1;
                }
            }
            self.skip_newlines();
            return Ok(Stmt::Assert(c));
        }
        if matches!(self.peek(), Some(Tok::Ident(w)) if w == "loop_invariant")
            && matches!(self.peek_n(1), Some(Tok::Sym("(")))
        {
            self.pos += 2;
            let c = self.parse_expr()?;
            self.expect_sym(")")?;
            self.skip_newlines();
            return Ok(Stmt::LoopInvariant(c));
        }
        if matches!(self.peek(), Some(Tok::Ident(w)) if w == "loop_decreases")
            && matches!(self.peek_n(1), Some(Tok::Sym("(")))
        {
            self.pos += 2;
            let c = self.parse_expr()?;
            self.expect_sym(")")?;
            self.skip_newlines();
            return Ok(Stmt::LoopDecreases(c));
        }
        if self.eat_ident("if") {
            return self.parse_python_if_tail();
        }
        if self.eat_ident("match") {
            return self.parse_python_match();
        }
        if self.eat_ident("while") {
            let cond = self.parse_expr()?;
            self.expect_sym(":")?;
            self.skip_newlines();
            let body = self.parse_python_block()?;
            return Ok(Stmt::While { cond, body });
        }
        if self.eat_ident("for") {
            let var = self.expect_ident_name()?;
            if !self.eat_ident("in") {
                return Err(String::from("expected 'in' in Python for-loop"));
            }
            if self.eat_ident("range") {
                self.expect_sym("(")?;
                let mut rargs = Vec::new();
                while !self.eat_sym(")") {
                    rargs.push(self.parse_expr()?);
                    let _ = self.eat_sym(",");
                }
                let (start, end, step) = match rargs.len() {
                    1 => (SExpr::Int(0, None), rargs.remove(0), None),
                    2 => {
                        let s = rargs.remove(0);
                        let e = rargs.remove(0);
                        (s, e, None)
                    }
                    3 => {
                        let s = rargs.remove(0);
                        let e = rargs.remove(0);
                        let st = rargs.remove(0);
                        (s, e, Some(st))
                    }
                    _ => return Err(String::from("invalid range() argument count")),
                };
                self.expect_sym(":")?;
                self.skip_newlines();
                let body = self.parse_python_block()?;
                return Ok(Stmt::ForRange {
                    var,
                    start,
                    end,
                    inclusive: false,
                    step,
                    body,
                });
            }
            let iter = self.parse_expr()?;
            self.expect_sym(":")?;
            self.skip_newlines();
            let body = self.parse_python_block()?;
            return Ok(Stmt::ForEach {
                idx_var: None,
                var,
                skip: None,
                iter,
                body,
            });
        }

        // Python tuple unpacking: `a, b = expr`
        if let Some(Tok::Ident(first)) = self.peek().cloned() {
            if matches!(self.peek_n(1), Some(Tok::Sym(","))) {
                let save = self.pos;
                let mut names = vec![first];
                self.pos += 1;
                let mut ok = true;
                while self.eat_sym(",") {
                    if let Some(Tok::Ident(nm)) = self.peek().cloned() {
                        names.push(nm);
                        self.pos += 1;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok && self.eat_sym("=") {
                    let init = self.parse_expr()?;
                    self.skip_newlines();
                    return Ok(Stmt::LetTuple { names, init });
                }
                self.pos = save;
            }
        }

        // Assignment, index assignment `arr[idx] = expr`, or annotated assignment `x [: int] = expr`
        if let Some(Tok::Ident(name)) = self.peek().cloned() {
            if matches!(self.peek_n(1), Some(Tok::Sym("["))) {
                let save = self.pos;
                self.pos += 2;
                if let Ok(index) = self.parse_expr() {
                    if self.eat_sym("]") && self.eat_sym("=") {
                        let rhs = self.parse_expr()?;
                        self.skip_newlines();
                        return Ok(Stmt::IndexAssign { name, index, rhs });
                    }
                }
                self.pos = save;
            }
            if matches!(self.peek_n(1), Some(Tok::Sym(":"))) {
                self.pos += 2;
                let ty = self.parse_type_tokens();
                self.expect_sym("=")?;
                let init = self.parse_expr()?;
                self.skip_newlines();
                return Ok(Stmt::Let { name, ty, init });
            }
            if let Some(Tok::Sym(op)) = self.peek_n(1) {
                let op = *op;
                if op == "=" {
                    self.pos += 2;
                    let rhs = self.parse_expr()?;
                    self.skip_newlines();
                    return Ok(Stmt::Assign {
                        name,
                        op: None,
                        rhs,
                    });
                }
                if matches!(op, "+=" | "-=" | "*=" | "&=" | "|=" | "^=" | "<<=" | ">>=") {
                    self.pos += 2;
                    let rhs = self.parse_expr()?;
                    self.skip_newlines();
                    return Ok(Stmt::Assign {
                        name,
                        op: Some(op),
                        rhs,
                    });
                }
            }
        }
        Err(format!(
            "unsupported Python statement near {:?}",
            self.peek()
        ))
    }

    fn parse_python_if_tail(&mut self) -> Result<Stmt, String> {
        let cond = self.parse_expr()?;
        self.expect_sym(":")?;
        self.skip_newlines();
        let then_body = self.parse_python_block()?;
        self.skip_newlines();
        let else_body = if self.eat_ident("elif") {
            vec![self.parse_python_if_tail()?]
        } else if self.eat_ident("else") {
            self.expect_sym(":")?;
            self.skip_newlines();
            self.parse_python_block()?
        } else {
            Vec::new()
        };
        Ok(Stmt::If {
            cond,
            then_body,
            else_body,
        })
    }

    fn parse_pat_int(&mut self) -> Result<i128, String> {
        let neg = self.eat_sym("-");
        let Some(&Tok::Int(v, _)) = self.peek() else {
            return Err(format!("expected integer pattern, found {:?}", self.peek()));
        };
        self.pos += 1;
        let signed_v = i128::try_from(v).map_err(|_| String::from("pattern int overflow"))?;
        Ok(if neg { -signed_v } else { signed_v })
    }

    fn parse_match_pattern(&mut self) -> Result<Option<MatchPat>, String> {
        if self.eat_ident("_") || self.eat_ident("else") {
            return Ok(None);
        }
        if self.eat_sym("(") {
            let mut subpats = Vec::new();
            while !self.eat_sym(")") {
                if self.pos >= self.toks.len() {
                    return Err(String::from("unterminated tuple pattern"));
                }
                let sp = match self.parse_match_pattern()? {
                    Some(p) => p,
                    None => MatchPat::Wild,
                };
                subpats.push(sp);
                let _ = self.eat_sym(",");
            }
            if subpats.len() >= 2 {
                return Ok(Some(MatchPat::Tuple(subpats)));
            }
            if let Some(only) = subpats.into_iter().next() {
                return Ok(if matches!(only, MatchPat::Wild) {
                    None
                } else {
                    Some(only)
                });
            }
            return Ok(None);
        }
        if let Some(&Tok::Bool(b)) = self.peek() {
            self.pos += 1;
            return Ok(Some(MatchPat::Bool(b)));
        }
        // Zig inferred enum literal `.variant`
        if self.lang == SourceLang::Zig && matches!(self.peek(), Some(Tok::Sym("."))) {
            if let Some(Tok::Ident(vname)) = self.peek_n(1).cloned() {
                if let Some(&disc) = self.enums.get(&format!(".{vname}")) {
                    self.pos += 2;
                    return Ok(Some(MatchPat::Int(disc)));
                }
            }
        }
        // ADT patterns (`Some(v)`, `Option::Some(v)`, `None`, `Option::None`, `Ok(v)`, `Result::Ok(v)`, `Err(e)`, `Result::Err(e)`, `null`)
        // and integer enum variant patterns (`Status::Ok`, `Status.ok`, `STATUS_OK`)
        if let Some(Tok::Ident(ident)) = self.peek().cloned() {
            let save = self.pos;
            self.pos += 1;
            let qualified_variant = if self.eat_sym("::") {
                let member = self.expect_ident_name()?;
                Some((format!("{ident}::{member}"), member))
            } else if self.lang == SourceLang::Zig && self.eat_sym(".") {
                let member = self.expect_ident_name()?;
                Some((format!("{ident}.{member}"), member))
            } else {
                None
            };

            let adt_kind: Option<&'static str> = match (&ident, qualified_variant.as_ref()) {
                (n, None) if n == "None" || (self.lang == SourceLang::Zig && n == "null") => {
                    Some("None")
                }
                (n, None) if n == "Some" => Some("Some"),
                (n, None) if n == "Ok" => Some("Ok"),
                (n, None) if n == "Err" => Some("Err"),
                (n, Some((_, m))) if n == "Option" && m == "None" => Some("None"),
                (n, Some((_, m))) if n == "Option" && m == "Some" => Some("Some"),
                (n, Some((_, m))) if n == "Result" && m == "Ok" => Some("Ok"),
                (n, Some((_, m))) if n == "Result" && m == "Err" => Some("Err"),
                _ => None,
            };

            if let Some(kind) = adt_kind {
                if kind == "None" {
                    return Ok(Some(MatchPat::Adt {
                        kind,
                        bind: None,
                        subpat: None,
                    }));
                }
                self.expect_sym("(")?;
                let (bind, subpat) = if self.eat_ident("_") {
                    (None, None)
                } else if matches!(self.peek(), Some(Tok::Ident(_)))
                    && !matches!(self.peek_n(1), Some(Tok::Sym("(" | "::" | ".")))
                    && !self.enums.contains_key(match self.peek() {
                        Some(Tok::Ident(w)) => w.as_str(),
                        _ => "",
                    })
                {
                    let b = self.expect_ident_name()?;
                    (Some(b), None)
                } else {
                    let inner = self.parse_match_pattern()?;
                    (None, inner.map(Box::new))
                };
                self.expect_sym(")")?;
                return Ok(Some(MatchPat::Adt { kind, bind, subpat }));
            }

            if let Some((full, member)) = &qualified_variant {
                if let Some(&disc) = self.enums.get(full) {
                    return Ok(Some(MatchPat::Int(disc)));
                }
                let resolved_enum_nm = if ident == "Self" {
                    self.current_impl_type.as_ref().map(|(nm, _)| nm.as_str())
                } else {
                    Some(ident.as_str())
                };
                if let Some(enm) = resolved_enum_nm {
                    if let Some(&disc) = self.enums.get(&format!("{enm}::{member}")) {
                        return Ok(Some(MatchPat::Int(disc)));
                    }
                    if let Some(tinfo) = self.tagged_enums.get(enm).cloned() {
                        if let Some(&utag) = tinfo.unit_variants.get(member) {
                            return Ok(Some(MatchPat::TaggedEnum {
                                tag: utag,
                                subpat: None,
                            }));
                        }
                        if let Some(&(ptag, _)) = tinfo.payload_variants.get(member) {
                            self.expect_sym("(")?;
                            let inner = self.parse_match_pattern()?;
                            self.expect_sym(")")?;
                            return Ok(Some(MatchPat::TaggedEnum {
                                tag: ptag,
                                subpat: inner.map(Box::new),
                            }));
                        }
                    }
                }
            } else if let Some(&disc) = self.enums.get(&ident) {
                return Ok(Some(MatchPat::Int(disc)));
            } else if qualified_variant.is_none() {
                if let Some(cexpr) = self.consts.get(&ident) {
                    match cexpr {
                        SExpr::Int(v, _) => {
                            if let Ok(iv) = i128::try_from(*v) {
                                return Ok(Some(MatchPat::Int(iv)));
                            }
                        }
                        SExpr::Unary("-", inner) => {
                            if let SExpr::Int(v, _) = inner.as_ref() {
                                if let Ok(iv) = i128::try_from(*v) {
                                    if let Some(nv) = iv.checked_neg() {
                                        return Ok(Some(MatchPat::Int(nv)));
                                    }
                                }
                            }
                        }
                        SExpr::ByteSliceLit(bs) => {
                            return Ok(Some(MatchPat::Bytes(bs.clone())));
                        }
                        _ => {}
                    }
                }
                if self.lang == SourceLang::Rust
                    && !matches!(self.peek(), Some(Tok::Sym("(" | "{" | "::")))
                {
                    return Ok(Some(MatchPat::Bind(ident)));
                }
            }
            self.pos = save;
        }

        if let Some(Tok::Str(s)) = self.peek().cloned() {
            self.pos += 1;
            if s.len() > MAX_ARRAY_LEN {
                return Err(format!(
                    "string pattern length {} exceeds MAX_ARRAY_LEN ({MAX_ARRAY_LEN})",
                    s.len()
                ));
            }
            return Ok(Some(MatchPat::Bytes(s.into_bytes())));
        }
        if let Some(Tok::ByteStr(bs)) = self.peek().cloned() {
            self.pos += 1;
            if bs.len() > MAX_ARRAY_LEN {
                return Err(format!(
                    "byte string pattern length {} exceeds MAX_ARRAY_LEN ({MAX_ARRAY_LEN})",
                    bs.len()
                ));
            }
            return Ok(Some(MatchPat::Bytes(bs)));
        }

        let lo = self.parse_pat_int()?;
        if self.eat_sym("..=") || self.eat_sym("...") {
            let hi = self.parse_pat_int()?;
            return Ok(Some(MatchPat::Range(lo, hi)));
        }
        Ok(Some(MatchPat::Int(lo)))
    }

    pub(super) fn pat_cond_expr(scrutinee: &SExpr, pats: &[MatchPat]) -> SExpr {
        let mut iter = pats.iter().map(|p| match p {
            MatchPat::Bool(b) => {
                SExpr::Binary("==", Box::new(scrutinee.clone()), Box::new(SExpr::Bool(*b)))
            }
            MatchPat::Int(v) => {
                let lit = if *v < 0 {
                    SExpr::Unary("-", Box::new(SExpr::Int(v.unsigned_abs(), None)))
                } else {
                    SExpr::Int(*v as u128, None)
                };
                SExpr::Binary("==", Box::new(scrutinee.clone()), Box::new(lit))
            }
            MatchPat::Range(lo, hi) => {
                let lo_e = if *lo < 0 {
                    SExpr::Unary("-", Box::new(SExpr::Int(lo.unsigned_abs(), None)))
                } else {
                    SExpr::Int(*lo as u128, None)
                };
                let hi_e = if *hi < 0 {
                    SExpr::Unary("-", Box::new(SExpr::Int(hi.unsigned_abs(), None)))
                } else {
                    SExpr::Int(*hi as u128, None)
                };
                SExpr::Binary(
                    "&&",
                    Box::new(SExpr::Binary(
                        ">=",
                        Box::new(scrutinee.clone()),
                        Box::new(lo_e),
                    )),
                    Box::new(SExpr::Binary(
                        "<=",
                        Box::new(scrutinee.clone()),
                        Box::new(hi_e),
                    )),
                )
            }
            MatchPat::Bytes(bs) => SExpr::Binary(
                "==",
                Box::new(scrutinee.clone()),
                Box::new(SExpr::ByteSliceLit(bs.clone())),
            ),
            MatchPat::Wild | MatchPat::Bind(_) => SExpr::Bool(true),
            MatchPat::Tuple(_) | MatchPat::Adt { .. } | MatchPat::TaggedEnum { .. } => {
                SExpr::Bool(false)
            }
        });
        let first = iter.next().unwrap_or(SExpr::Bool(false));
        iter.fold(first, |acc, e| {
            SExpr::Binary("||", Box::new(acc), Box::new(e))
        })
    }

    fn parse_python_match(&mut self) -> Result<Stmt, String> {
        let scrutinee = self.parse_expr()?;
        self.expect_sym(":")?;
        self.skip_newlines();
        if !matches!(self.bump(), Some(Tok::Indent)) {
            return Err(String::from("expected indented Python match block"));
        }
        let mut arms: Vec<(Vec<MatchPat>, Vec<Stmt>)> = Vec::new();
        let mut default_body: Option<Vec<Stmt>> = None;
        loop {
            self.skip_newlines();
            if matches!(self.peek(), Some(Tok::Dedent) | None) {
                if matches!(self.peek(), Some(Tok::Dedent)) {
                    self.pos += 1;
                }
                break;
            }
            if !self.eat_ident("case") {
                return Err(format!(
                    "expected 'case' in Python match, found {:?}",
                    self.peek()
                ));
            }
            let mut pats = Vec::new();
            let mut is_wild = false;
            loop {
                match self.parse_match_pattern()? {
                    Some(p) => pats.push(p),
                    None => is_wild = true,
                }
                if !self.eat_sym("|") {
                    break;
                }
            }
            self.expect_sym(":")?;
            self.skip_newlines();
            let body = self.parse_python_block()?;
            if is_wild {
                default_body = Some(body);
            } else {
                arms.push((pats, body));
            }
        }
        let mut cur_else = default_body.unwrap_or_else(|| vec![Stmt::Assert(SExpr::Bool(false))]);
        for (pats, body) in arms.into_iter().rev() {
            cur_else = vec![Stmt::If {
                cond: Self::pat_cond_expr(&scrutinee, &pats),
                then_body: body,
                else_body: cur_else,
            }];
        }
        Ok(cur_else.into_iter().next().unwrap_or(Stmt::Noop))
    }

    fn parse_c_switch(&mut self) -> Result<Stmt, String> {
        self.expect_sym("(")?;
        let scrutinee = self.parse_expr()?;
        self.expect_sym(")")?;
        self.expect_sym("{")?;
        let mut arms: Vec<(Vec<MatchPat>, Vec<Stmt>)> = Vec::new();
        let mut default_body: Option<Vec<Stmt>> = None;
        while !self.eat_sym("}") {
            if self.pos >= self.toks.len() {
                return Err(String::from("unterminated switch block"));
            }
            let mut pats = Vec::new();
            let mut is_default = false;
            loop {
                if self.eat_ident("case") {
                    if let Some(p) = self.parse_match_pattern()? {
                        pats.push(p);
                    }
                    self.expect_sym(":")?;
                } else if self.eat_ident("default") {
                    is_default = true;
                    self.expect_sym(":")?;
                } else {
                    break;
                }
            }
            if pats.is_empty() && !is_default {
                return Err(format!(
                    "expected 'case' or 'default' in switch, found {:?}",
                    self.peek()
                ));
            }
            let mut body = Vec::new();
            let mut terminated = false;
            while !matches!(self.peek(), None | Some(Tok::Sym("}")))
                && !matches!(self.peek(), Some(Tok::Ident(w)) if w == "case" || w == "default")
            {
                if self.eat_ident("break") {
                    let _ = self.eat_sym(";");
                    terminated = true;
                    break;
                }
                let st = self.parse_brace_stmt()?;
                if matches!(st, Stmt::Return(_)) {
                    terminated = true;
                }
                body.push(st);
            }
            if !terminated && !is_default && !matches!(self.peek(), Some(Tok::Sym("}"))) {
                return Err(String::from(
                    "non-empty switch fallthrough without break/return is not modeled",
                ));
            }
            if is_default {
                default_body = Some(body);
            } else {
                arms.push((pats, body));
            }
        }
        let mut cur_else = default_body.unwrap_or_else(|| vec![Stmt::Assert(SExpr::Bool(false))]);
        for (pats, body) in arms.into_iter().rev() {
            cur_else = vec![Stmt::If {
                cond: Self::pat_cond_expr(&scrutinee, &pats),
                then_body: body,
                else_body: cur_else,
            }];
        }
        Ok(cur_else.into_iter().next().unwrap_or(Stmt::Noop))
    }

    fn parse_brace_block(&mut self) -> Result<Vec<Stmt>, String> {
        self.expect_sym("{")?;
        let mut stmts = Vec::new();
        while !self.eat_sym("}") {
            if self.pos >= self.toks.len() {
                return Err(String::from("unterminated '{' block"));
            }
            if self.eat_sym(";") {
                continue;
            }
            stmts.push(Stmt::Line(self.cur_line()));
            let mut st = self.parse_brace_stmt()?;
            if !matches!(self.peek(), None | Some(Tok::Sym("}"))) {
                demote_stmt_tail(&mut st);
            }
            stmts.push(st);
        }
        Ok(stmts)
    }

    fn parse_brace_stmt(&mut self) -> Result<Stmt, String> {
        if matches!(self.peek(), Some(Tok::Lifetime(_))) {
            return Err(String::from("labeled loops/breaks are not modeled"));
        }
        if self.eat_ident("return") {
            let e = self.parse_expr()?;
            let _ = self.eat_sym(";");
            return Ok(Stmt::Return(e));
        }
        if self.eat_ident("break") {
            if matches!(self.peek(), Some(Tok::Lifetime(_))) {
                return Err(String::from("labeled break is not modeled"));
            }
            let _ = self.eat_sym(";");
            return Ok(Stmt::Break);
        }
        if self.eat_ident("continue") {
            if matches!(self.peek(), Some(Tok::Lifetime(_))) {
                return Err(String::from("labeled continue is not modeled"));
            }
            let _ = self.eat_sym(";");
            return Ok(Stmt::Continue);
        }
        if self.lang == SourceLang::Rust && self.eat_ident("loop") {
            let mut body = self.parse_brace_block()?;
            demote_tail_exprs(&mut body);
            return Ok(Stmt::Loop { body });
        }
        if self.lang == SourceLang::TypeScript && self.eat_ident("throw") {
            while !matches!(self.peek(), None | Some(Tok::Sym(";" | "}"))) {
                self.pos += 1;
            }
            let _ = self.eat_sym(";");
            return Ok(Stmt::Expr(SExpr::ExplicitTrap(
                "TypeScript throw exception reached",
            )));
        }
        if self.eat_ident("if") {
            return self.parse_brace_if();
        }
        if matches!(
            self.lang,
            SourceLang::C | SourceLang::Cpp | SourceLang::TypeScript
        ) && self.eat_ident("switch")
        {
            return self.parse_c_switch();
        }
        if self.eat_ident("while") {
            if self.lang == SourceLang::Rust && self.eat_ident("let") {
                let Some(pat) = self.parse_match_pattern()? else {
                    return Err(String::from("while let requires a refutable pattern"));
                };
                self.expect_sym("=")?;
                let scrutinee = self.parse_expr()?;
                let mut body = self.parse_brace_block()?;
                demote_tail_exprs(&mut body);
                return Ok(Stmt::Loop {
                    body: vec![Stmt::IfLet {
                        pat,
                        scrutinee,
                        then_body: body,
                        else_body: vec![Stmt::Break],
                    }],
                });
            }
            let cond = if self.lang != SourceLang::Rust {
                self.expect_sym("(")?;
                let c = self.parse_expr()?;
                self.expect_sym(")")?;
                c
            } else {
                self.parse_expr()?
            };
            let mut body = self.parse_brace_block()?;
            demote_tail_exprs(&mut body);
            return Ok(Stmt::While { cond, body });
        }
        if self.eat_ident("for") {
            return self.parse_brace_for();
        }
        if self.eat_ident("assert")
            || (self.lang == SourceLang::Rust && self.eat_ident("debug_assert"))
        {
            let _ = self.eat_sym("!");
            self.expect_sym("(")?;
            let c = self.parse_expr()?;
            if self.eat_sym(",") {
                // Skip optional format/message args in assert!(cond, "msg: {}", x)
                let mut depth = 1usize;
                while depth > 0 {
                    match self.bump() {
                        Some(Tok::Sym("(")) => depth += 1,
                        Some(Tok::Sym(")")) => depth -= 1,
                        None => return Err(String::from("unterminated assert!(...)")),
                        _ => {}
                    }
                }
            } else {
                self.expect_sym(")")?;
            }
            let _ = self.eat_sym(";");
            return Ok(Stmt::Assert(c));
        }
        if self.lang == SourceLang::Rust
            && (self.eat_ident("assert_eq") || self.eat_ident("debug_assert_eq"))
        {
            let _ = self.eat_sym("!");
            self.expect_sym("(")?;
            let lhs = self.parse_expr()?;
            self.expect_sym(",")?;
            let rhs = self.parse_expr()?;
            if self.eat_sym(",") {
                let mut depth = 1usize;
                while depth > 0 {
                    match self.bump() {
                        Some(Tok::Sym("(")) => depth += 1,
                        Some(Tok::Sym(")")) => depth -= 1,
                        None => return Err(String::from("unterminated assert_eq!(...)")),
                        _ => {}
                    }
                }
            } else {
                self.expect_sym(")")?;
            }
            let _ = self.eat_sym(";");
            return Ok(Stmt::Assert(SExpr::Binary(
                "==",
                Box::new(lhs),
                Box::new(rhs),
            )));
        }
        if matches!(
            self.peek(),
            Some(Tok::Ident(w)) if matches!(w.as_str(), "loop_invariant" | "invariant")
        ) && (matches!(self.peek_n(1), Some(Tok::Sym("(")))
            || (matches!(self.peek_n(1), Some(Tok::Sym("!")))
                && matches!(self.peek_n(2), Some(Tok::Sym("(")))))
        {
            self.pos += 1;
            let _ = self.eat_sym("!");
            self.expect_sym("(")?;
            let c = self.parse_expr()?;
            self.expect_sym(")")?;
            let _ = self.eat_sym(";");
            return Ok(Stmt::LoopInvariant(c));
        }
        if matches!(
            self.peek(),
            Some(Tok::Ident(w)) if matches!(w.as_str(), "loop_decreases" | "decreases")
        ) && (matches!(self.peek_n(1), Some(Tok::Sym("(")))
            || (matches!(self.peek_n(1), Some(Tok::Sym("!")))
                && matches!(self.peek_n(2), Some(Tok::Sym("(")))))
        {
            self.pos += 1;
            let _ = self.eat_sym("!");
            self.expect_sym("(")?;
            let c = self.parse_expr()?;
            self.expect_sym(")")?;
            let _ = self.eat_sym(";");
            return Ok(Stmt::LoopDecreases(c));
        }

        // Local declarations: `let Some(v) = e else { ... };`, `let (a, b) = e;`,
        // `let [mut] x [: T | [T; N]] = e;`, `const/var x [: T] = e;`
        if matches!(
            self.peek(),
            Some(Tok::Ident(kw)) if matches!(kw.as_str(), "let" | "var" | "const")
        ) {
            let is_let = matches!(self.peek(), Some(Tok::Ident(kw)) if kw == "let");
            self.pos += 1;
            // Rust `let Some(v) / Some((a, b)) / Ok(v) / Err(e) / None = scrutinee else { diverge };`
            if self.lang == SourceLang::Rust
                && is_let
                && matches!(
                    self.peek(),
                    Some(Tok::Ident(w)) if matches!(w.as_str(), "Some" | "None" | "Ok" | "Err" | "Option" | "Result")
                )
            {
                let save = self.pos;
                if let Ok(Some(pat @ MatchPat::Adt { .. })) = self.parse_match_pattern() {
                    if self.eat_sym("=") {
                        let scrutinee = self.parse_expr()?;
                        if self.eat_ident("else") {
                            let mut else_body = self.parse_brace_block()?;
                            demote_tail_exprs(&mut else_body);
                            let _ = self.eat_sym(";");
                            return Ok(Stmt::LetElse {
                                pat,
                                scrutinee,
                                else_body,
                            });
                        }
                    }
                }
                self.pos = save;
            }
            // Tuple/array destructuring: `let (a, b) = expr;` / `const [a, b] = expr;`
            if self.eat_sym("(") || (self.lang == SourceLang::TypeScript && self.eat_sym("[")) {
                let close = if matches!(
                    self.toks.get(self.pos.saturating_sub(1)),
                    Some(Tok::Sym("["))
                ) {
                    "]"
                } else {
                    ")"
                };
                let mut names = Vec::new();
                while !self.eat_sym(close) {
                    let _ = self.eat_ident("mut");
                    names.push(self.expect_ident_name()?);
                    let _ = self.eat_sym(",");
                }
                self.expect_sym("=")?;
                let init = self.parse_expr()?;
                let _ = self.eat_sym(";");
                return Ok(Stmt::LetTuple { names, init });
            }
            let _ = self.eat_ident("mut");
            let name = self.expect_ident_name()?;
            let mut target_arr_len: Option<usize> = None;
            let ty = if self.eat_sym(":") {
                if matches!(self.peek(), Some(Tok::Sym("["))) {
                    self.pos += 1;
                    let elem_ty = self.parse_type_tokens();
                    if self.eat_sym(";") {
                        target_arr_len = match self.peek() {
                            Some(&Tok::Int(v, _)) => usize::try_from(v).ok(),
                            Some(Tok::Ident(cn)) => match self.consts.get(cn) {
                                Some(SExpr::Int(v, _)) => usize::try_from(*v).ok(),
                                _ => None,
                            },
                            _ => None,
                        }
                        .filter(|&l| l <= MAX_ARRAY_LEN);
                    }
                    while !matches!(self.peek(), None | Some(Tok::Sym("]"))) {
                        self.pos += 1;
                    }
                    let _ = self.eat_sym("]");
                    elem_ty
                } else {
                    let t = self.parse_type_tokens();
                    while !matches!(self.peek(), None | Some(Tok::Sym("=" | ";"))) {
                        self.pos += 1;
                    }
                    t
                }
            } else {
                None
            };
            self.expect_sym("=")?;
            let mut init = self.parse_expr()?;
            if let Some(arr_n) = target_arr_len {
                inject_try_into_len(&mut init, arr_n);
            }
            let _ = self.eat_sym(";");
            return Ok(Stmt::Let { name, ty, init });
        }

        // C/C++ typed local declaration: `uint64_t acc = 0;` or `uint64_t arr[4] = {1, 2, 3, 4};`
        if self.lang.is_c_like() {
            let save = self.pos;
            if let Some(ty) = self.parse_type_tokens() {
                if let Some(Tok::Ident(name)) = self.peek().cloned() {
                    self.pos += 1;
                    if self.eat_sym("[") {
                        while !matches!(self.peek(), None | Some(Tok::Sym("]"))) {
                            self.pos += 1;
                        }
                        if self.eat_sym("]") && self.eat_sym("=") && self.eat_sym("{") {
                            let mut elems = Vec::new();
                            while !self.eat_sym("}") {
                                elems.push(self.parse_expr()?);
                                let _ = self.eat_sym(",");
                            }
                            let _ = self.eat_sym(";");
                            return Ok(Stmt::Let {
                                name,
                                ty: Some(ty),
                                init: SExpr::ArrayLit(elems),
                            });
                        }
                    } else if self.eat_sym("=") {
                        let init = self.parse_expr()?;
                        let _ = self.eat_sym(";");
                        return Ok(Stmt::Let {
                            name,
                            ty: Some(ty),
                            init,
                        });
                    }
                }
            }
            self.pos = save;
        }

        // Deref assignment `*p = rhs;` / `*p += rhs;` (Rust `&mut T` / C `T *p` mutable scalar params)
        if matches!(self.peek(), Some(Tok::Sym("*"))) {
            if let Some(Tok::Ident(name)) = self.peek_n(1).cloned() {
                if let Some(Tok::Sym(op)) = self.peek_n(2) {
                    let op = *op;
                    if op == "=" {
                        self.pos += 3;
                        let rhs = self.parse_expr()?;
                        let _ = self.eat_sym(";");
                        return Ok(Stmt::Assign {
                            name,
                            op: None,
                            rhs,
                        });
                    }
                    if matches!(op, "+=" | "-=" | "*=" | "&=" | "|=" | "^=" | "<<=" | ">>=") {
                        self.pos += 3;
                        let rhs = self.parse_expr()?;
                        let _ = self.eat_sym(";");
                        return Ok(Stmt::Assign {
                            name,
                            op: Some(op),
                            rhs,
                        });
                    }
                }
            }
        }

        // Field assignment `s.field = rhs;` / `s->field = rhs;`, Index assignment `arr[idx] = rhs;`,
        // `arr[a..b].copy_from_slice(&src);` / `arr.copy_from_slice(&src);`,
        // or scalar assignment `x = e;` / `x += e;` / `x++`
        if let Some(Tok::Ident(name)) = self.peek().cloned() {
            if self.lang == SourceLang::Rust
                && matches!(self.peek_n(1), Some(Tok::Sym(".")))
                && matches!(self.peek_n(2), Some(Tok::Ident(m)) if m == "copy_from_slice")
                && matches!(self.peek_n(3), Some(Tok::Sym("(")))
            {
                self.pos += 4;
                let src = self.parse_expr()?;
                self.expect_sym(")")?;
                let _ = self.eat_sym(";");
                return Ok(Stmt::CopyFromSlice {
                    name,
                    start: None,
                    end: None,
                    inclusive: false,
                    src,
                });
            }
            if self.lang == SourceLang::Rust && matches!(self.peek_n(1), Some(Tok::Sym("["))) {
                let save = self.pos;
                self.pos += 2;
                let parsed_range = if self.eat_sym("..=") {
                    self.parse_expr().ok().map(|e| (None, Some(e), true))
                } else if self.eat_sym("..") {
                    if matches!(self.peek(), Some(Tok::Sym("]"))) {
                        Some((None, None, false))
                    } else {
                        self.parse_expr().ok().map(|e| (None, Some(e), false))
                    }
                } else if let Ok(first) = self.parse_expr() {
                    if self.eat_sym("..=") {
                        self.parse_expr().ok().map(|e| (Some(first), Some(e), true))
                    } else if self.eat_sym("..") {
                        if matches!(self.peek(), Some(Tok::Sym("]"))) {
                            Some((Some(first), None, false))
                        } else {
                            self.parse_expr()
                                .ok()
                                .map(|e| (Some(first), Some(e), false))
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some((start, end, inclusive)) = parsed_range {
                    if self.eat_sym("]")
                        && self.eat_sym(".")
                        && self.eat_ident("copy_from_slice")
                        && self.eat_sym("(")
                    {
                        let src = self.parse_expr()?;
                        self.expect_sym(")")?;
                        let _ = self.eat_sym(";");
                        return Ok(Stmt::CopyFromSlice {
                            name,
                            start,
                            end,
                            inclusive,
                            src,
                        });
                    }
                }
                self.pos = save;
            }
            if matches!(self.peek_n(1), Some(Tok::Sym("." | "->"))) {
                let field_opt = match self.peek_n(2) {
                    Some(Tok::Ident(f)) => Some(f.clone()),
                    Some(&Tok::Int(idx, _)) => Some(idx.to_string()),
                    _ => None,
                };
                if let Some(field) = field_opt {
                    if let Some(Tok::Sym(op)) = self.peek_n(3) {
                        let op = *op;
                        if op == "=" {
                            self.pos += 4;
                            let rhs = self.parse_expr()?;
                            let _ = self.eat_sym(";");
                            return Ok(Stmt::FieldAssign {
                                name,
                                field,
                                op: None,
                                rhs,
                            });
                        }
                        if matches!(op, "+=" | "-=" | "*=" | "&=" | "|=" | "^=" | "<<=" | ">>=") {
                            self.pos += 4;
                            let rhs = self.parse_expr()?;
                            let _ = self.eat_sym(";");
                            return Ok(Stmt::FieldAssign {
                                name,
                                field,
                                op: Some(op),
                                rhs,
                            });
                        }
                    }
                }
            }
            if matches!(self.peek_n(1), Some(Tok::Sym("["))) {
                let save = self.pos;
                self.pos += 2;
                if let Ok(index) = self.parse_expr() {
                    if self.eat_sym("]") && self.eat_sym("=") {
                        let rhs = self.parse_expr()?;
                        let _ = self.eat_sym(";");
                        return Ok(Stmt::IndexAssign { name, index, rhs });
                    }
                }
                self.pos = save;
            }
            if let Some(Tok::Sym(op)) = self.peek_n(1) {
                let op = *op;
                if op == "=" {
                    self.pos += 2;
                    let rhs = self.parse_expr()?;
                    let _ = self.eat_sym(";");
                    return Ok(Stmt::Assign {
                        name,
                        op: None,
                        rhs,
                    });
                }
                if matches!(op, "+=" | "-=" | "*=" | "&=" | "|=" | "^=" | "<<=" | ">>=") {
                    self.pos += 2;
                    let rhs = self.parse_expr()?;
                    let _ = self.eat_sym(";");
                    return Ok(Stmt::Assign {
                        name,
                        op: Some(op),
                        rhs,
                    });
                }
                if op == "+" && matches!(self.peek_n(2), Some(Tok::Sym("+"))) {
                    self.pos += 3;
                    let _ = self.eat_sym(";");
                    return Ok(Stmt::Assign {
                        name,
                        op: Some("+="),
                        rhs: SExpr::Int(1, None),
                    });
                }
                if op == "-" && matches!(self.peek_n(2), Some(Tok::Sym("-"))) {
                    self.pos += 3;
                    let _ = self.eat_sym(";");
                    return Ok(Stmt::Assign {
                        name,
                        op: Some("-="),
                        rhs: SExpr::Int(1, None),
                    });
                }
            }
        }

        // Tail expression (Rust implicit return without `;`) or expression statement (`foo()?;`)
        let expr = self.parse_expr()?;
        if self.eat_sym(";")
            || (self.lang == SourceLang::Rust
                && matches!(expr, SExpr::Match { .. } | SExpr::Block { .. })
                && !matches!(self.peek(), None | Some(Tok::Sym("}"))))
        {
            Ok(Stmt::Expr(expr))
        } else {
            Ok(Stmt::TailExpr(expr))
        }
    }

    fn parse_brace_if(&mut self) -> Result<Stmt, String> {
        // Rust `if let Pat = scrutinee { ... } [else ...]`
        if self.lang == SourceLang::Rust && self.eat_ident("let") {
            let Some(pat) = self.parse_match_pattern()? else {
                return Err(String::from("if let requires a refutable pattern"));
            };
            self.expect_sym("=")?;
            let scrutinee = self.parse_expr()?;
            let mut then_body = self.parse_brace_block()?;
            let else_body = if self.eat_ident("else") {
                if self.eat_ident("if") {
                    vec![self.parse_brace_if()?]
                } else {
                    self.parse_brace_block()?
                }
            } else {
                Vec::new()
            };
            if else_body.is_empty() {
                demote_tail_exprs(&mut then_body);
            }
            return Ok(Stmt::IfLet {
                pat,
                scrutinee,
                then_body,
                else_body,
            });
        }
        let cond = if self.lang != SourceLang::Rust {
            self.expect_sym("(")?;
            let c = self.parse_expr()?;
            self.expect_sym(")")?;
            c
        } else {
            self.parse_expr()?
        };
        // Zig optional payload capture: `if (opt) |v| { ... } [else ...]`
        if self.lang == SourceLang::Zig && self.eat_sym("|") {
            let bind_name = self.expect_ident_name()?;
            self.expect_sym("|")?;
            let mut then_body = if matches!(self.peek(), Some(Tok::Sym("{"))) {
                self.parse_brace_block()?
            } else {
                vec![self.parse_brace_stmt()?]
            };
            let else_body = if self.eat_ident("else") {
                if self.eat_ident("if") {
                    vec![self.parse_brace_if()?]
                } else if matches!(self.peek(), Some(Tok::Sym("{"))) {
                    self.parse_brace_block()?
                } else {
                    vec![self.parse_brace_stmt()?]
                }
            } else {
                Vec::new()
            };
            if else_body.is_empty() {
                demote_tail_exprs(&mut then_body);
            }
            return Ok(Stmt::IfLet {
                pat: MatchPat::Adt {
                    kind: "Some",
                    bind: if bind_name == "_" {
                        None
                    } else {
                        Some(bind_name)
                    },
                    subpat: None,
                },
                scrutinee: cond,
                then_body,
                else_body,
            });
        }
        let mut then_body = if matches!(self.peek(), Some(Tok::Sym("{"))) {
            self.parse_brace_block()?
        } else {
            vec![self.parse_brace_stmt()?]
        };
        let else_body = if self.eat_ident("else") {
            if self.eat_ident("if") {
                vec![self.parse_brace_if()?]
            } else if matches!(self.peek(), Some(Tok::Sym("{"))) {
                self.parse_brace_block()?
            } else {
                vec![self.parse_brace_stmt()?]
            }
        } else {
            Vec::new()
        };
        if else_body.is_empty() {
            demote_tail_exprs(&mut then_body);
        }
        Ok(Stmt::If {
            cond,
            then_body,
            else_body,
        })
    }

    fn parse_brace_for(&mut self) -> Result<Stmt, String> {
        if self.lang == SourceLang::Rust {
            let (idx_var, var) = if self.eat_sym("(") {
                let _ = self.eat_sym("&");
                let _ = self.eat_ident("mut");
                let iv = self.expect_ident_name()?;
                self.expect_sym(",")?;
                let _ = self.eat_sym("&");
                let _ = self.eat_ident("mut");
                let ev = self.expect_ident_name()?;
                let _ = self.eat_sym(",");
                self.expect_sym(")")?;
                (Some(iv), ev)
            } else {
                let _ = self.eat_sym("&");
                let _ = self.eat_ident("mut");
                (None, self.expect_ident_name()?)
            };
            if !self.eat_ident("in") {
                return Err(String::from("expected 'in' in Rust for-loop"));
            }
            let first = self.parse_expr()?;
            if idx_var.is_none() && self.eat_sym("..=") {
                let end = self.parse_expr()?;
                let mut body = self.parse_brace_block()?;
                demote_tail_exprs(&mut body);
                return Ok(Stmt::ForRange {
                    var,
                    start: first,
                    end,
                    inclusive: true,
                    step: None,
                    body,
                });
            }
            if idx_var.is_none() && self.eat_sym("..") {
                let end = self.parse_expr()?;
                let mut body = self.parse_brace_block()?;
                demote_tail_exprs(&mut body);
                return Ok(Stmt::ForRange {
                    var,
                    start: first,
                    end,
                    inclusive: false,
                    step: None,
                    body,
                });
            }
            let mut body = self.parse_brace_block()?;
            demote_tail_exprs(&mut body);
            // Unwrap `.iter().enumerate()[.skip(n)]` when looping with `(idx, elem)`
            let mut iter_expr = first;
            let mut skip_expr: Option<SExpr> = None;
            if let SExpr::MethodCall { recv, method, args } = &iter_expr {
                if method == "skip" && args.len() == 1 {
                    skip_expr = Some(args[0].clone());
                    iter_expr = *recv.clone();
                }
            }
            if idx_var.is_some() {
                if let SExpr::MethodCall { recv, method, args } = &iter_expr {
                    if method == "enumerate" && args.is_empty() {
                        iter_expr = *recv.clone();
                    } else {
                        return Err(String::from(
                            "tuple for-loop requires `.enumerate()` iterator",
                        ));
                    }
                } else {
                    return Err(String::from(
                        "tuple for-loop requires `.enumerate()` iterator",
                    ));
                }
            }
            return Ok(Stmt::ForEach {
                idx_var,
                var,
                skip: skip_expr,
                iter: iter_expr,
                body,
            });
        }
        // Zig `for (slice) |x| { ... }`
        if self.lang == SourceLang::Zig {
            self.expect_sym("(")?;
            let iter = self.parse_expr()?;
            self.expect_sym(")")?;
            self.expect_sym("|")?;
            let var = self.expect_ident_name()?;
            self.expect_sym("|")?;
            let mut body = self.parse_brace_block()?;
            demote_tail_exprs(&mut body);
            return Ok(Stmt::ForEach {
                idx_var: None,
                var,
                skip: None,
                iter,
                body,
            });
        }
        // TypeScript `for (const x of arr) { ... }`
        if self.lang == SourceLang::TypeScript {
            let save = self.pos;
            if self.eat_sym("(") {
                let _ = self.eat_ident("const") || self.eat_ident("let") || self.eat_ident("var");
                if let Some(Tok::Ident(var)) = self.peek().cloned() {
                    self.pos += 1;
                    if self.eat_ident("of") {
                        let iter = self.parse_expr()?;
                        self.expect_sym(")")?;
                        let mut body = self.parse_brace_block()?;
                        demote_tail_exprs(&mut body);
                        return Ok(Stmt::ForEach {
                            idx_var: None,
                            var,
                            skip: None,
                            iter,
                            body,
                        });
                    }
                }
            }
            self.pos = save;
        }
        // C/C++/TS `for (init; cond; step) { body }` -> desugar into `{ init; while (cond) { body; step; } }`
        self.expect_sym("(")?;
        let init_stmt = if self.eat_sym(";") {
            Stmt::Noop
        } else {
            self.parse_brace_stmt()?
        };
        let cond = if self.eat_sym(";") {
            SExpr::Bool(true)
        } else {
            let c = self.parse_expr()?;
            self.expect_sym(";")?;
            c
        };
        let step_stmt = if self.eat_sym(")") {
            Stmt::Noop
        } else {
            let st = self.parse_brace_stmt()?;
            self.expect_sym(")")?;
            st
        };
        let mut body = self.parse_brace_block()?;
        demote_tail_exprs(&mut body);
        body.push(step_stmt);
        Ok(Stmt::If {
            cond: SExpr::Bool(true),
            then_body: vec![init_stmt, Stmt::While { cond, body }],
            else_body: Vec::new(),
        })
    }

    // Precedence climbing expression parser
    fn parse_expr(&mut self) -> Result<SExpr, String> {
        self.parse_ternary()
    }

    fn parse_ternary(&mut self) -> Result<SExpr, String> {
        let e = self.parse_or()?;
        // Zig `opt orelse default` / `opt orelse return expr`
        if self.lang == SourceLang::Zig && self.eat_ident("orelse") {
            let rhs = if self.eat_ident("return") {
                SExpr::EarlyReturn(Box::new(self.parse_expr()?))
            } else {
                self.parse_expr()?
            };
            return Ok(SExpr::Orelse(Box::new(e), Box::new(rhs)));
        }
        // C/TS `cond ? then_e : else_e` (never steal Rust's postfix `?` try operator)
        if self.lang != SourceLang::Rust && self.eat_sym("?") {
            let then_e = self.parse_expr()?;
            self.expect_sym(":")?;
            let else_e = self.parse_expr()?;
            return Ok(SExpr::Ternary {
                cond: Box::new(e),
                then_e: Box::new(then_e),
                else_e: Box::new(else_e),
            });
        }
        // Python `then_e if cond else else_e`
        if self.lang == SourceLang::Python && self.eat_ident("if") {
            let cond = self.parse_or()?;
            if !self.eat_ident("else") {
                return Err(String::from("expected 'else' in Python ternary expression"));
            }
            let else_e = self.parse_expr()?;
            return Ok(SExpr::Ternary {
                cond: Box::new(cond),
                then_e: Box::new(e),
                else_e: Box::new(else_e),
            });
        }
        Ok(e)
    }

    fn parse_or(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_and()?;
        while self.eat_sym("||") || (self.lang == SourceLang::Python && self.eat_ident("or")) {
            let rhs = self.parse_and()?;
            lhs = SExpr::Binary("||", Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_bitor()?;
        while self.eat_sym("&&") || (self.lang == SourceLang::Python && self.eat_ident("and")) {
            let rhs = self.parse_bitor()?;
            lhs = SExpr::Binary("&&", Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_bitor(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_bitxor()?;
        while self.eat_sym("|") {
            let rhs = self.parse_bitxor()?;
            lhs = SExpr::Binary("|", Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_bitand()?;
        while self.eat_sym("^") {
            let rhs = self.parse_bitand()?;
            lhs = SExpr::Binary("^", Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_eq()?;
        while self.eat_sym("&") {
            let rhs = self.parse_eq()?;
            lhs = SExpr::Binary("&", Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_eq(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_cmp()?;
        loop {
            let op = if self.eat_sym("===") || self.eat_sym("==") {
                "=="
            } else if self.eat_sym("!==") || self.eat_sym("!=") {
                "!="
            } else {
                break;
            };
            let rhs = self.parse_cmp()?;
            lhs = SExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_shift()?;
        loop {
            let op = if self.eat_sym("<=") {
                "<="
            } else if self.eat_sym(">=") {
                ">="
            } else if self.eat_sym("<") {
                "<"
            } else if self.eat_sym(">") {
                ">"
            } else {
                break;
            };
            let rhs = self.parse_shift()?;
            lhs = SExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = if self.eat_sym("<<") {
                "<<"
            } else if self.eat_sym(">>") {
                ">>"
            } else {
                break;
            };
            let rhs = self.parse_add()?;
            lhs = SExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = if self.eat_sym("+%") {
                "+%"
            } else if self.eat_sym("-%") {
                "-%"
            } else if self.eat_sym("+") {
                "+"
            } else if self.eat_sym("-") {
                "-"
            } else {
                break;
            };
            let rhs = self.parse_mul()?;
            lhs = SExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_cast()?;
        loop {
            let op = if self.eat_sym("*%") {
                "*%"
            } else if self.eat_sym("//") {
                "//"
            } else if self.eat_sym("*") {
                "*"
            } else if self.eat_sym("/") {
                "/"
            } else if self.eat_sym("%") {
                "%"
            } else {
                break;
            };
            let rhs = self.parse_cast()?;
            lhs = SExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_cast(&mut self) -> Result<SExpr, String> {
        let mut expr = self.parse_unary()?;
        while self.lang == SourceLang::Rust && self.eat_ident("as") {
            let ty = self
                .parse_type_tokens()
                .ok_or_else(|| String::from("unsupported Rust `as` cast target type"))?;
            expr = SExpr::Cast(Box::new(expr), ty);
        }
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<SExpr, String> {
        if self.eat_sym("-") {
            return Ok(SExpr::Unary("-", Box::new(self.parse_unary()?)));
        }
        if self.eat_sym("!") || (self.lang == SourceLang::Python && self.eat_ident("not")) {
            return Ok(SExpr::Unary("!", Box::new(self.parse_unary()?)));
        }
        if self.eat_sym("~") {
            return Ok(SExpr::Unary("~", Box::new(self.parse_unary()?)));
        }
        // Borrow `&x` / `&mut x` and dereference `*p`
        if self.lang == SourceLang::Rust && self.eat_sym("&") {
            let _ = self.eat_ident("mut");
            return self.parse_unary();
        }
        if matches!(
            self.lang,
            SourceLang::Rust | SourceLang::C | SourceLang::Cpp
        ) && self.eat_sym("*")
        {
            return self.parse_unary();
        }
        // C/C++ prefix cast `(uint64_t)x`
        if self.lang.is_c_like() && matches!(self.peek(), Some(Tok::Sym("("))) {
            let save = self.pos;
            self.pos += 1;
            if let Some(ty) = self.parse_type_tokens() {
                if self.eat_sym(")") {
                    let inner = self.parse_unary()?;
                    return Ok(SExpr::Cast(Box::new(inner), ty));
                }
            }
            self.pos = save;
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Result<SExpr, String> {
        let mut expr = self.parse_primary()?;
        loop {
            if self.lang == SourceLang::Rust && self.eat_sym("?") {
                expr = SExpr::Try(Box::new(expr));
                continue;
            }
            if self.eat_sym(".") || (self.lang.is_c_like() && self.eat_sym("->")) {
                if self.lang == SourceLang::Zig && self.eat_sym("?") {
                    expr = SExpr::MethodCall {
                        recv: Box::new(expr),
                        method: String::from("unwrap"),
                        args: Vec::new(),
                    };
                    continue;
                }
                if let Some(&Tok::Int(tidx, _)) = self.peek() {
                    self.pos += 1;
                    expr = SExpr::FieldAccess {
                        base: Box::new(expr),
                        field: tidx.to_string(),
                    };
                    continue;
                }
                let method = self.expect_ident_name()?;
                if !self.eat_sym("(") {
                    if self.lang == SourceLang::Zig {
                        if let SExpr::Var(ref base_name) = expr {
                            if let Some(&disc) = self.enums.get(&format!("{base_name}.{method}")) {
                                expr = if disc < 0 {
                                    SExpr::Unary(
                                        "-",
                                        Box::new(SExpr::Int(disc.unsigned_abs(), None)),
                                    )
                                } else {
                                    SExpr::Int(disc as u128, None)
                                };
                                continue;
                            }
                        }
                    }
                    if method == "length" && self.lang == SourceLang::TypeScript {
                        expr = SExpr::MethodCall {
                            recv: Box::new(expr),
                            method: String::from("len"),
                            args: Vec::new(),
                        };
                        continue;
                    }
                    expr = SExpr::FieldAccess {
                        base: Box::new(expr),
                        field: method,
                    };
                    continue;
                }
                let mut args = Vec::new();
                if method == "expect" && self.lang == SourceLang::Rust {
                    // `.expect("msg")` — skip arbitrary string/format tokens inside `(...)`
                    let mut depth = 1usize;
                    while depth > 0 {
                        match self.bump() {
                            Some(Tok::Sym("(")) => depth += 1,
                            Some(Tok::Sym(")")) => depth -= 1,
                            None => return Err(String::from("unterminated .expect(...)")),
                            _ => {}
                        }
                    }
                    expr = SExpr::MethodCall {
                        recv: Box::new(expr),
                        method,
                        args,
                    };
                    continue;
                }
                if method == "get" && self.lang == SourceLang::Rust {
                    if self.eat_sym("..=") {
                        let end = self.parse_expr()?;
                        self.expect_sym(")")?;
                        args.push(SExpr::Range {
                            start: None,
                            end: Some(Box::new(end)),
                            inclusive: true,
                        });
                    } else if self.eat_sym("..") {
                        let end = if self.eat_sym(")") {
                            None
                        } else {
                            let e = self.parse_expr()?;
                            self.expect_sym(")")?;
                            Some(Box::new(e))
                        };
                        args.push(SExpr::Range {
                            start: None,
                            end,
                            inclusive: false,
                        });
                    } else if !self.eat_sym(")") {
                        let first = self.parse_expr()?;
                        if self.eat_sym("..=") {
                            let end = self.parse_expr()?;
                            self.expect_sym(")")?;
                            args.push(SExpr::Range {
                                start: Some(Box::new(first)),
                                end: Some(Box::new(end)),
                                inclusive: true,
                            });
                        } else if self.eat_sym("..") {
                            let end = if self.eat_sym(")") {
                                None
                            } else {
                                let e = self.parse_expr()?;
                                self.expect_sym(")")?;
                                Some(Box::new(e))
                            };
                            args.push(SExpr::Range {
                                start: Some(Box::new(first)),
                                end,
                                inclusive: false,
                            });
                        } else {
                            let _ = self.eat_sym(",");
                            self.expect_sym(")")?;
                            args.push(first);
                        }
                    }
                    expr = SExpr::MethodCall {
                        recv: Box::new(expr),
                        method,
                        args,
                    };
                    continue;
                }
                while !self.eat_sym(")") {
                    args.push(self.parse_expr()?);
                    let _ = self.eat_sym(",");
                }
                expr = SExpr::MethodCall {
                    recv: Box::new(expr),
                    method,
                    args,
                };
            } else if self.eat_sym("[") {
                // Support subslicing: `s[a..b]`, `s[a..=b]`, `s[..b]`, `s[a..]`, `s[..]` (Rust/Zig)
                // and Python `s[a:b]`, `s[:b]`, `s[a:]`.
                if self.eat_sym("..=") {
                    let end = self.parse_expr()?;
                    self.expect_sym("]")?;
                    expr = SExpr::Subslice {
                        base: Box::new(expr),
                        start: None,
                        end: Some(Box::new(end)),
                        inclusive: true,
                    };
                    continue;
                }
                if self.eat_sym("..") || (self.lang == SourceLang::Python && self.eat_sym(":")) {
                    let end = if self.eat_sym("]") {
                        None
                    } else {
                        let e = self.parse_expr()?;
                        self.expect_sym("]")?;
                        Some(Box::new(e))
                    };
                    expr = SExpr::Subslice {
                        base: Box::new(expr),
                        start: None,
                        end,
                        inclusive: false,
                    };
                    continue;
                }
                let first = self.parse_expr()?;
                if self.eat_sym("..=") {
                    let end = self.parse_expr()?;
                    self.expect_sym("]")?;
                    expr = SExpr::Subslice {
                        base: Box::new(expr),
                        start: Some(Box::new(first)),
                        end: Some(Box::new(end)),
                        inclusive: true,
                    };
                    continue;
                }
                if self.eat_sym("..") || (self.lang == SourceLang::Python && self.eat_sym(":")) {
                    let end = if self.eat_sym("]") {
                        None
                    } else {
                        let e = self.parse_expr()?;
                        self.expect_sym("]")?;
                        Some(Box::new(e))
                    };
                    expr = SExpr::Subslice {
                        base: Box::new(expr),
                        start: Some(Box::new(first)),
                        end,
                        inclusive: false,
                    };
                    continue;
                }
                self.expect_sym("]")?;
                expr = SExpr::Index {
                    base: Box::new(expr),
                    index: Box::new(first),
                };
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_rust_zig_match_expr(&mut self, is_zig: bool) -> Result<SExpr, String> {
        let scrutinee = if is_zig {
            self.expect_sym("(")?;
            let s = self.parse_expr()?;
            self.expect_sym(")")?;
            s
        } else {
            self.parse_expr()?
        };
        self.expect_sym("{")?;
        let mut arms = Vec::new();
        let mut default_arm = None;
        while !self.eat_sym("}") {
            if self.pos >= self.toks.len() {
                return Err(String::from("unterminated match/switch expression"));
            }
            let mut pats = Vec::new();
            let mut is_wild = false;
            loop {
                match self.parse_match_pattern()? {
                    Some(p) => pats.push(p),
                    None => is_wild = true,
                }
                let more = if is_zig {
                    self.eat_sym(",")
                } else {
                    self.eat_sym("|")
                };
                if !more {
                    break;
                }
            }
            let guard = if !is_zig && self.eat_ident("if") {
                Some(self.parse_expr()?)
            } else {
                None
            };
            self.expect_sym("=>")?;
            let arm_expr = if matches!(self.peek(), Some(Tok::Sym("{"))) {
                self.parse_block_expr()?
            } else if !is_zig && self.eat_ident("return") {
                let re = self.parse_expr()?;
                SExpr::EarlyReturn(Box::new(re))
            } else if !is_zig && self.eat_ident("break") {
                SExpr::Block {
                    stmts: vec![Stmt::Break],
                    tail: None,
                }
            } else if !is_zig && self.eat_ident("continue") {
                SExpr::Block {
                    stmts: vec![Stmt::Continue],
                    tail: None,
                }
            } else if !is_zig
                && matches!(self.peek(), Some(Tok::Ident(_)))
                && matches!(
                    self.peek_n(1),
                    Some(Tok::Sym(
                        "=" | "+=" | "-=" | "*=" | "&=" | "|=" | "^=" | "<<=" | ">>="
                    ))
                )
            {
                let lhs = self.expect_ident_name()?;
                let Some(&Tok::Sym(op)) = self.bump() else {
                    unreachable!()
                };
                let rhs = self.parse_expr()?;
                SExpr::Block {
                    stmts: vec![Stmt::Assign {
                        name: lhs,
                        op: if op == "=" { None } else { Some(op) },
                        rhs,
                    }],
                    tail: None,
                }
            } else if !is_zig
                && matches!(self.peek(), Some(Tok::Ident(_)))
                && matches!(self.peek_n(1), Some(Tok::Sym(".")))
                && matches!(self.peek_n(2), Some(Tok::Ident(_) | Tok::Int(_, _)))
                && matches!(
                    self.peek_n(3),
                    Some(Tok::Sym(
                        "=" | "+=" | "-=" | "*=" | "&=" | "|=" | "^=" | "<<=" | ">>="
                    ))
                )
            {
                let lhs = self.expect_ident_name()?;
                self.pos += 1;
                let field = match self.bump() {
                    Some(Tok::Ident(f)) => f.clone(),
                    Some(&Tok::Int(idx, _)) => idx.to_string(),
                    _ => unreachable!(),
                };
                let Some(&Tok::Sym(op)) = self.bump() else {
                    unreachable!()
                };
                let rhs = self.parse_expr()?;
                SExpr::Block {
                    stmts: vec![Stmt::FieldAssign {
                        name: lhs,
                        field,
                        op: if op == "=" { None } else { Some(op) },
                        rhs,
                    }],
                    tail: None,
                }
            } else {
                self.parse_expr()?
            };
            let _ = self.eat_sym(",");
            if is_wild && guard.is_none() {
                default_arm = Some(Box::new(arm_expr));
            } else {
                if is_wild {
                    pats.push(MatchPat::Wild);
                }
                arms.push((pats, guard, arm_expr));
            }
        }
        Ok(SExpr::Match {
            scrutinee: Box::new(scrutinee),
            arms,
            default_arm,
        })
    }

    fn parse_primary(&mut self) -> Result<SExpr, String> {
        if let Some(Tok::Unsupported(msg)) = self.peek().cloned() {
            self.pos += 1;
            return Err(msg);
        }
        if let Some(&Tok::Int(v, hint)) = self.peek() {
            self.pos += 1;
            return Ok(SExpr::Int(v, hint));
        }
        if let Some(&Tok::Bool(b)) = self.peek() {
            self.pos += 1;
            return Ok(SExpr::Bool(b));
        }
        if let Some(Tok::Str(s)) = self.peek().cloned() {
            self.pos += 1;
            if s.len() > MAX_ARRAY_LEN {
                return Err(format!(
                    "string literal length {} exceeds MAX_ARRAY_LEN ({MAX_ARRAY_LEN})",
                    s.len()
                ));
            }
            return Ok(SExpr::ByteSliceLit(s.into_bytes()));
        }
        if let Some(Tok::ByteStr(bs)) = self.peek().cloned() {
            self.pos += 1;
            if bs.len() > MAX_ARRAY_LEN {
                return Err(format!(
                    "byte string literal length {} exceeds MAX_ARRAY_LEN ({MAX_ARRAY_LEN})",
                    bs.len()
                ));
            }
            return Ok(SExpr::ByteSliceLit(bs));
        }
        if self.eat_sym("(") {
            // Rust parenthesized ranges `(..b)` / `(..=b)` / `(a..b)` / `(a..=b)` / `(a..)`
            if self.lang == SourceLang::Rust {
                if self.eat_sym("..=") {
                    let end = self.parse_expr()?;
                    self.expect_sym(")")?;
                    return Ok(SExpr::Range {
                        start: None,
                        end: Some(Box::new(end)),
                        inclusive: true,
                    });
                }
                if self.eat_sym("..") {
                    let end = if self.eat_sym(")") {
                        None
                    } else {
                        let e = self.parse_expr()?;
                        self.expect_sym(")")?;
                        Some(Box::new(e))
                    };
                    return Ok(SExpr::Range {
                        start: None,
                        end,
                        inclusive: false,
                    });
                }
            }
            let first = self.parse_expr()?;
            if self.lang == SourceLang::Rust && self.eat_sym("..=") {
                let end = self.parse_expr()?;
                self.expect_sym(")")?;
                return Ok(SExpr::Range {
                    start: Some(Box::new(first)),
                    end: Some(Box::new(end)),
                    inclusive: true,
                });
            }
            if self.lang == SourceLang::Rust && self.eat_sym("..") {
                let end = if self.eat_sym(")") {
                    None
                } else {
                    let e = self.parse_expr()?;
                    self.expect_sym(")")?;
                    Some(Box::new(e))
                };
                return Ok(SExpr::Range {
                    start: Some(Box::new(first)),
                    end,
                    inclusive: false,
                });
            }
            if self.eat_sym(",") {
                let mut elems = vec![first];
                while !self.eat_sym(")") {
                    elems.push(self.parse_expr()?);
                    let _ = self.eat_sym(",");
                }
                return Ok(SExpr::TupleLit(elems));
            }
            self.expect_sym(")")?;
            return Ok(first);
        }
        // Rust inline closures `|| expr` and `|p1, p2| expr`
        if self.lang == SourceLang::Rust && self.eat_sym("||") {
            let body = if matches!(self.peek(), Some(Tok::Sym("{"))) {
                self.parse_block_expr()?
            } else {
                self.parse_expr()?
            };
            return Ok(SExpr::Closure {
                params: Vec::new(),
                body: Box::new(body),
            });
        }
        if self.lang == SourceLang::Rust && self.eat_sym("|") {
            let mut params = Vec::new();
            while !self.eat_sym("|") {
                if self.pos >= self.toks.len() {
                    return Err(String::from("unterminated Rust closure parameter list"));
                }
                while self.eat_sym("&&") || self.eat_sym("&") {}
                let _ = self.eat_ident("mut");
                let p = self.expect_ident_name()?;
                if self.eat_sym(":") {
                    while !matches!(self.peek(), None | Some(Tok::Sym("," | "|"))) {
                        self.pos += 1;
                    }
                }
                params.push(p);
                let _ = self.eat_sym(",");
            }
            if self.eat_sym("->") {
                while !matches!(self.peek(), None | Some(Tok::Sym("{"))) {
                    self.pos += 1;
                }
            }
            let body = if matches!(self.peek(), Some(Tok::Sym("{"))) {
                self.parse_block_expr()?
            } else {
                self.parse_expr()?
            };
            return Ok(SExpr::Closure {
                params,
                body: Box::new(body),
            });
        }
        // Zig inferred enum literal `.variant` (distinct from anonymous struct literal `.{ ... }`)
        if self.lang == SourceLang::Zig
            && matches!(self.peek(), Some(Tok::Sym(".")))
            && matches!(self.peek_n(1), Some(Tok::Ident(_)))
        {
            if let Some(Tok::Ident(vname)) = self.peek_n(1).cloned() {
                if let Some(&disc) = self.enums.get(&format!(".{vname}")) {
                    self.pos += 2;
                    return Ok(if disc < 0 {
                        SExpr::Unary("-", Box::new(SExpr::Int(disc.unsigned_abs(), None)))
                    } else {
                        SExpr::Int(disc as u128, None)
                    });
                }
            }
        }
        // Zig anonymous struct literal `.{ .field = val, ... }`
        if self.lang == SourceLang::Zig
            && matches!(self.peek(), Some(Tok::Sym(".")))
            && matches!(self.peek_n(1), Some(Tok::Sym("{")))
        {
            self.pos += 2;
            let mut fields = Vec::new();
            while !self.eat_sym("}") {
                let _ = self.eat_sym(".");
                let fname = self.expect_ident_name()?;
                self.expect_sym("=")?;
                let fval = self.parse_expr()?;
                fields.push((fname, fval));
                let _ = self.eat_sym(",");
            }
            return Ok(SExpr::StructLit(fields));
        }
        // Array literal `[e0, e1, ...]` or Rust repeat `[init; N]`
        if self.eat_sym("[") {
            if self.eat_sym("]") {
                return Ok(SExpr::ArrayLit(Vec::new()));
            }
            let first = self.parse_expr()?;
            if self.eat_sym(";") {
                let cnt = match self.peek() {
                    Some(&Tok::Int(v, _)) => {
                        self.pos += 1;
                        v
                    }
                    Some(Tok::Ident(cn)) => match self.consts.get(cn) {
                        Some(SExpr::Int(v, _)) => {
                            let val = *v;
                            self.pos += 1;
                            val
                        }
                        _ => {
                            return Err(String::from(
                                "array repeat length must be an integer constant",
                            ));
                        }
                    },
                    _ => {
                        return Err(String::from(
                            "array repeat length must be an integer constant",
                        ));
                    }
                };
                self.expect_sym("]")?;
                let len = usize::try_from(cnt)
                    .ok()
                    .filter(|&n| n <= MAX_ARRAY_LEN)
                    .ok_or_else(|| {
                        format!("array length {cnt} exceeds MAX_ARRAY_LEN ({MAX_ARRAY_LEN})")
                    })?;
                return Ok(SExpr::ArrayRepeat(Box::new(first), len));
            }
            let mut elems = vec![first];
            while self.eat_sym(",") {
                if matches!(self.peek(), Some(Tok::Sym("]"))) {
                    break;
                }
                elems.push(self.parse_expr()?);
            }
            self.expect_sym("]")?;
            if elems.len() > MAX_ARRAY_LEN {
                return Err(format!(
                    "array literal length exceeds MAX_ARRAY_LEN ({MAX_ARRAY_LEN})"
                ));
            }
            return Ok(SExpr::ArrayLit(elems));
        }
        // Rust `match` / Zig `switch` expression
        if self.lang == SourceLang::Rust && self.eat_ident("match") {
            return self.parse_rust_zig_match_expr(false);
        }
        if self.lang == SourceLang::Zig && self.eat_ident("switch") {
            return self.parse_rust_zig_match_expr(true);
        }
        // Zig built-ins: `@as(T, expr)`, `@intCast`, `@truncate`, `@min`, `@max`, `@abs`,
        // `@clz`, `@ctz`, `@popCount`, `@byteSwap`, `@addWithOverflow`, `@subWithOverflow`,
        // `@mulWithOverflow`, `@panic(...)`
        if self.lang == SourceLang::Zig && self.eat_sym("@") {
            let builtin = self.expect_ident_name()?;
            if builtin == "panic" {
                self.skip_balanced("(", ")")?;
                return Ok(SExpr::ExplicitTrap("Zig @panic(...) reached"));
            }
            self.expect_sym("(")?;
            if builtin == "as" {
                let ty = self
                    .parse_type_tokens()
                    .ok_or_else(|| String::from("unsupported Zig @as target type"))?;
                self.expect_sym(",")?;
                let inner = self.parse_expr()?;
                self.expect_sym(")")?;
                return Ok(SExpr::Cast(Box::new(inner), ty));
            }
            let mut args = Vec::new();
            while !self.eat_sym(")") {
                args.push(self.parse_expr()?);
                let _ = self.eat_sym(",");
            }
            return Ok(SExpr::Call {
                name: format!("@{builtin}"),
                args,
            });
        }
        // Rust / Zig `if cond { ... } else { ... }` and Rust `if let pat = e { ... } else { ... }` expression
        if matches!(self.lang, SourceLang::Rust | SourceLang::Zig) && self.eat_ident("if") {
            if self.lang == SourceLang::Rust && self.eat_ident("let") {
                let Some(pat) = self.parse_match_pattern()? else {
                    return Err(String::from(
                        "if let expression requires a refutable pattern",
                    ));
                };
                self.expect_sym("=")?;
                let scrutinee = self.parse_expr()?;
                let then_e = self.parse_block_expr()?;
                if !self.eat_ident("else") {
                    return Err(String::from("if let expression requires an else branch"));
                }
                let else_e = if matches!(self.peek(), Some(Tok::Ident(w)) if w == "if") {
                    self.parse_primary()?
                } else {
                    self.parse_block_expr()?
                };
                return Ok(SExpr::Match {
                    scrutinee: Box::new(scrutinee),
                    arms: vec![(vec![pat], None, then_e)],
                    default_arm: Some(Box::new(else_e)),
                });
            }
            let cond = if self.lang == SourceLang::Zig {
                self.expect_sym("(")?;
                let c = self.parse_expr()?;
                self.expect_sym(")")?;
                c
            } else {
                self.parse_expr()?
            };
            let then_e = self.parse_block_expr()?;
            if !self.eat_ident("else") {
                return Err(String::from("if-expression requires an else branch"));
            }
            let else_e = if matches!(self.peek(), Some(Tok::Ident(w)) if w == "if") {
                self.parse_primary()?
            } else {
                self.parse_block_expr()?
            };
            return Ok(SExpr::Ternary {
                cond: Box::new(cond),
                then_e: Box::new(then_e),
                else_e: Box::new(else_e),
            });
        }
        // Rust / Zig block expression `{ ... }`
        if matches!(self.lang, SourceLang::Rust | SourceLang::Zig)
            && matches!(self.peek(), Some(Tok::Sym("{")))
        {
            return self.parse_block_expr();
        }
        if let Some(Tok::Ident(name)) = self.peek().cloned() {
            self.pos += 1;
            // Rust `matches!(scrutinee, pat1 | pat2 | ...)` macro
            if self.lang == SourceLang::Rust
                && name == "matches"
                && matches!(self.peek(), Some(Tok::Sym("!")))
                && matches!(self.peek_n(1), Some(Tok::Sym("(")))
            {
                self.pos += 2;
                let scrutinee = self.parse_expr()?;
                self.expect_sym(",")?;
                let mut pats = Vec::new();
                let mut is_wild = false;
                loop {
                    match self.parse_match_pattern()? {
                        Some(p) => pats.push(p),
                        None => is_wild = true,
                    }
                    if !self.eat_sym("|") {
                        break;
                    }
                }
                let guard_opt = if self.eat_ident("if") {
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                let _ = self.eat_sym(",");
                self.expect_sym(")")?;
                let matched_expr = guard_opt.unwrap_or(SExpr::Bool(true));
                if is_wild {
                    return Ok(matched_expr);
                }
                return Ok(SExpr::Match {
                    scrutinee: Box::new(scrutinee),
                    arms: vec![(pats, None, matched_expr)],
                    default_arm: Some(Box::new(SExpr::Bool(false))),
                });
            }
            // Rust `cfg!(...)` -> symbolic unconstrained bool (verifies ALL target OS/arch branches simultaneously!)
            if self.lang == SourceLang::Rust
                && name == "cfg"
                && matches!(self.peek(), Some(Tok::Sym("!")))
                && matches!(self.peek_n(1), Some(Tok::Sym("(")))
            {
                self.pos += 1;
                self.skip_balanced("(", ")")?;
                return Ok(SExpr::SymbolicBool);
            }
            // Explicit panic / trap macros & keywords
            if self.lang == SourceLang::Rust
                && matches!(
                    name.as_str(),
                    "panic" | "unreachable" | "todo" | "unimplemented"
                )
                && matches!(self.peek(), Some(Tok::Sym("!")))
                && matches!(self.peek_n(1), Some(Tok::Sym("(")))
            {
                self.pos += 1;
                self.skip_balanced("(", ")")?;
                let msg = match name.as_str() {
                    "unreachable" => "Rust unreachable!() reached",
                    "todo" => "Rust todo!() reached",
                    "unimplemented" => "Rust unimplemented!() reached",
                    _ => "Rust panic!() reached",
                };
                return Ok(SExpr::ExplicitTrap(msg));
            }
            if self.lang == SourceLang::Zig && name == "unreachable" {
                return Ok(SExpr::ExplicitTrap("Zig unreachable reached"));
            }
            if self.lang.is_c_like()
                && matches!(
                    name.as_str(),
                    "abort" | "__builtin_trap" | "__builtin_unreachable"
                )
                && matches!(self.peek(), Some(Tok::Sym("(")))
            {
                self.skip_balanced("(", ")")?;
                return Ok(SExpr::ExplicitTrap("C/C++ abort/trap reached"));
            }
            if self.lang == SourceLang::Zig && name == "null" {
                return Ok(SExpr::NullLit);
            }
            if self.lang == SourceLang::Rust
                && name == "None"
                && !matches!(self.peek(), Some(Tok::Sym("(" | "::")))
            {
                return Ok(SExpr::NullLit);
            }
            // Handle Rust `u64::MAX`/`MIN`, `Option::None`/`Some`, `Result::Ok`/`Err`, enum variants,
            // multi-segment paths like `core::str::from_utf8(...)`, `u8::is_ascii_*` fn refs,
            // OR cross-module `helper::fn_name(...)` calls
            if matches!(self.lang, SourceLang::Rust | SourceLang::Cpp) && self.eat_sym("::") {
                let member = self.expect_ident_name()?;
                let mut qual = if name == "Self" {
                    if let Some((ref impl_nm, _)) = self.current_impl_type {
                        format!("{impl_nm}::{member}")
                    } else {
                        format!("{name}::{member}")
                    }
                } else {
                    format!("{name}::{member}")
                };
                let mut multi_seg = false;
                while self.eat_sym("::") {
                    multi_seg = true;
                    let next_seg = self.expect_ident_name()?;
                    qual.push_str("::");
                    qual.push_str(&next_seg);
                }
                if !multi_seg && self.lang == SourceLang::Rust {
                    if name == "Option" && member == "None" {
                        return Ok(SExpr::NullLit);
                    }
                    if let Some(ty) = SymType::parse(&name, self.lang) {
                        if let Some((lo, hi)) = type_bounds(&name.to_ascii_lowercase()) {
                            match member.as_str() {
                                "MAX" => return Ok(SExpr::Int(hi as u128, Some(ty))),
                                "MIN" if lo >= 0 => return Ok(SExpr::Int(lo as u128, Some(ty))),
                                "MIN" => {
                                    return Ok(SExpr::Unary(
                                        "-",
                                        Box::new(SExpr::Int(lo.unsigned_abs(), Some(ty))),
                                    ));
                                }
                                _ => {}
                            }
                        }
                    }
                }
                if let Some(&disc) = self.enums.get(&qual) {
                    return Ok(if disc < 0 {
                        SExpr::Unary("-", Box::new(SExpr::Int(disc.unsigned_abs(), None)))
                    } else {
                        SExpr::Int(disc as u128, None)
                    });
                }
                if !multi_seg && self.lang == SourceLang::Rust {
                    let resolved_enm = if name == "Self" {
                        self.current_impl_type.as_ref().map(|(nm, _)| nm.as_str())
                    } else {
                        Some(name.as_str())
                    };
                    if let Some(enm) = resolved_enm {
                        if let Some(tinfo) = self.tagged_enums.get(enm).cloned() {
                            if let Some(&utag) = tinfo.unit_variants.get(&member) {
                                return Ok(SExpr::StructLit(vec![
                                    (
                                        String::from("__tag"),
                                        SExpr::Int(utag as u128, Some(SymType::fixed(8, false))),
                                    ),
                                    (
                                        String::from("__payload"),
                                        SExpr::Int(0, Some(tinfo.payload_ty)),
                                    ),
                                ]));
                            }
                            if let Some(&(ptag, _)) = tinfo.payload_variants.get(&member) {
                                self.expect_sym("(")?;
                                let arg = self.parse_expr()?;
                                let _ = self.eat_sym(",");
                                self.expect_sym(")")?;
                                return Ok(SExpr::StructLit(vec![
                                    (
                                        String::from("__tag"),
                                        SExpr::Int(ptag as u128, Some(SymType::fixed(8, false))),
                                    ),
                                    (
                                        String::from("__payload"),
                                        SExpr::Cast(Box::new(arg), tinfo.payload_ty),
                                    ),
                                ]));
                            }
                        }
                    }
                }
                if self.eat_sym("(") {
                    let mut args = Vec::new();
                    while !self.eat_sym(")") {
                        args.push(self.parse_expr()?);
                        let _ = self.eat_sym(",");
                    }
                    if args.len() == 1 {
                        let byte_len_opt = match qual.as_str() {
                            "u8::from_le_bytes" | "u8::from_be_bytes" | "i8::from_le_bytes"
                            | "i8::from_be_bytes" => Some(1),
                            "u16::from_le_bytes" | "u16::from_be_bytes" | "i16::from_le_bytes"
                            | "i16::from_be_bytes" => Some(2),
                            "u32::from_le_bytes" | "u32::from_be_bytes" | "i32::from_le_bytes"
                            | "i32::from_be_bytes" => Some(4),
                            "u64::from_le_bytes" | "u64::from_be_bytes" | "i64::from_le_bytes"
                            | "i64::from_be_bytes" => Some(8),
                            _ => None,
                        };
                        if let Some(nbytes) = byte_len_opt {
                            inject_try_into_len(&mut args[0], nbytes);
                        }
                    }
                    return Ok(SExpr::Call { name: qual, args });
                }
                if self.lang == SourceLang::Rust
                    && matches!(
                        qual.as_str(),
                        "u8::is_ascii"
                            | "u8::is_ascii_digit"
                            | "u8::is_ascii_hexdigit"
                            | "u8::is_ascii_alphabetic"
                            | "u8::is_ascii_alphanumeric"
                            | "u8::is_ascii_lowercase"
                            | "u8::is_ascii_uppercase"
                            | "u8::is_ascii_whitespace"
                    )
                {
                    return Ok(SExpr::FnRef(qual));
                }
                return Err(format!("unsupported path '{qual}'"));
            }
            if self.lang.is_c_like() && !matches!(self.peek(), Some(Tok::Sym("("))) {
                if let Some(&disc) = self.enums.get(&name) {
                    return Ok(if disc < 0 {
                        SExpr::Unary("-", Box::new(SExpr::Int(disc.unsigned_abs(), None)))
                    } else {
                        SExpr::Int(disc as u128, None)
                    });
                }
            }
            if self.eat_sym("(") {
                let mut args = Vec::new();
                while !self.eat_sym(")") {
                    args.push(self.parse_expr()?);
                    let _ = self.eat_sym(",");
                }
                if self.lang == SourceLang::Rust {
                    let resolved_ts = if name == "Self" {
                        self.current_impl_type.as_ref().map(|(nm, _)| nm.as_str())
                    } else {
                        Some(name.as_str())
                    };
                    if let Some(ts_name) = resolved_ts {
                        if self.tuple_structs.get(ts_name).copied() == Some(args.len()) {
                            let fields = args
                                .into_iter()
                                .enumerate()
                                .map(|(idx, e)| (idx.to_string(), e))
                                .collect();
                            return Ok(SExpr::StructLit(fields));
                        }
                    }
                }
                return Ok(SExpr::Call { name, args });
            }
            // Rust/Zig struct literal `CapRights { rights: r, badge: b }` or `Self { data, pos: 0 }`
            let is_known_struct_lit = (name == "Self" && self.current_impl_type.is_some())
                || self.structs.contains_key(&name);
            if matches!(self.lang, SourceLang::Rust | SourceLang::Zig)
                && matches!(self.peek(), Some(Tok::Sym("{")))
                && matches!(self.peek_n(1), Some(Tok::Ident(_)))
                && (matches!(self.peek_n(2), Some(Tok::Sym(":")))
                    || (is_known_struct_lit && matches!(self.peek_n(2), Some(Tok::Sym("," | "}")))))
            {
                self.pos += 1;
                let mut fields = Vec::new();
                while !self.eat_sym("}") {
                    let fname = self.expect_ident_name()?;
                    let fval = if self.eat_sym(":") {
                        self.parse_expr()?
                    } else {
                        SExpr::Var(fname.clone())
                    };
                    fields.push((fname, fval));
                    let _ = self.eat_sym(",");
                }
                return Ok(SExpr::StructLit(fields));
            }
            if let Some(const_expr) = self.consts.get(&name).cloned() {
                return Ok(const_expr);
            }
            return Ok(SExpr::Var(name));
        }
        Err(format!("unexpected expression token {:?}", self.peek()))
    }

    fn parse_block_expr(&mut self) -> Result<SExpr, String> {
        let stmts = self.parse_brace_block()?;
        Ok(stmts_into_block_expr(stmts))
    }
}

fn demote_stmt_tail(st: &mut Stmt) {
    match st {
        Stmt::TailExpr(e) => {
            let expr = std::mem::replace(e, SExpr::Bool(false));
            *st = Stmt::Expr(expr);
        }
        Stmt::If {
            then_body,
            else_body,
            ..
        }
        | Stmt::IfLet {
            then_body,
            else_body,
            ..
        } => {
            demote_tail_exprs(then_body);
            demote_tail_exprs(else_body);
        }
        Stmt::Loop { body }
        | Stmt::While { body, .. }
        | Stmt::ForRange { body, .. }
        | Stmt::ForEach { body, .. }
        | Stmt::LetElse {
            else_body: body, ..
        } => {
            demote_tail_exprs(body);
        }
        _ => {}
    }
}

fn demote_tail_exprs(stmts: &mut [Stmt]) {
    for st in stmts {
        demote_stmt_tail(st);
    }
}

fn stmts_have_tail_expr(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|st| match st {
        Stmt::TailExpr(_) => true,
        Stmt::If {
            then_body,
            else_body,
            ..
        }
        | Stmt::IfLet {
            then_body,
            else_body,
            ..
        } => stmts_have_tail_expr(then_body) || stmts_have_tail_expr(else_body),
        _ => false,
    })
}

fn stmts_into_block_expr(mut stmts: Vec<Stmt>) -> SExpr {
    let tail = match stmts.pop() {
        Some(Stmt::TailExpr(e)) => Some(Box::new(e)),
        Some(Stmt::If {
            cond,
            then_body,
            else_body,
        }) if !else_body.is_empty()
            && (stmts_have_tail_expr(&then_body) || stmts_have_tail_expr(&else_body)) =>
        {
            Some(Box::new(SExpr::Ternary {
                cond: Box::new(cond),
                then_e: Box::new(stmts_into_block_expr(then_body)),
                else_e: Box::new(stmts_into_block_expr(else_body)),
            }))
        }
        Some(Stmt::IfLet {
            pat,
            scrutinee,
            then_body,
            else_body,
        }) if !else_body.is_empty()
            && (stmts_have_tail_expr(&then_body) || stmts_have_tail_expr(&else_body)) =>
        {
            Some(Box::new(SExpr::Match {
                scrutinee: Box::new(scrutinee),
                arms: vec![(vec![pat], None, stmts_into_block_expr(then_body))],
                default_arm: Some(Box::new(stmts_into_block_expr(else_body))),
            }))
        }
        Some(other) => {
            stmts.push(other);
            None
        }
        None => None,
    };
    demote_tail_exprs(&mut stmts);
    SExpr::Block { stmts, tail }
}
