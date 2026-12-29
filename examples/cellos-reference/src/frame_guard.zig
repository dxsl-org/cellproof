// SPDX-License-Identifier: Apache-2.0 OR MIT
// CellOS CPW1 wire frame kind classifier reference module (Zig).

pub fn classify_cpw1_kind(kind: u64) u64 {
    return switch (kind) {
        1 => 10,
        2 => 20,
        3 => 30,
        4 => 40,
        5 => 50,
        else => 0,
    };
}
