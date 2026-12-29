// SPDX-License-Identifier: Apache-2.0 OR MIT
// CellOS ChargeJournal mutable quota debit reference module (C).

#include <stdint.h>

uint64_t debit_quota(uint64_t *balance, uint64_t amount) {
    if (amount > *balance) {
        return 0;
    }
    *balance = *balance - amount;
    return 1;
}
