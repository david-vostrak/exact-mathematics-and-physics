-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.

def drLhs : Nat := 9^36 * 36^36 * 5^20 * 5^20 * 5^20 * 3^12
def drRhs : Nat := 18^72 * 3^12 * 2^8 * 2^8 * 2^8 * 12^12 * 8^8 * 8^8 * 8^8

theorem diagonalReturn_fails_F2sq : drRhs < drLhs := by decide

#print axioms diagonalReturn_fails_F2sq
