# SPDX-License-Identifier: Apache-2.0 OR MIT
# Haily / CellOS AI agent tool-call risk policy reference module (Python Monty).


def allow_tool_call(tier: int, risk: int) -> bool:
    if tier < 1:
        return False
    return risk <= tier * 2
