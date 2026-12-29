// SPDX-License-Identifier: Apache-2.0 OR MIT
//! CellOS CSpace capability attenuation reference module (Rust).

#[repr(C)]
pub struct CapRights {
    pub rights: u64,
    pub badge: u64,
}

pub fn attenuate_cap(cap: CapRights, mask: u64) -> CapRights {
    CapRights {
        rights: cap.rights & mask,
        badge: cap.badge,
    }
}
