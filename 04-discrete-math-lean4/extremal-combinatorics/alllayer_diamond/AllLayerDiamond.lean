/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

AllLayerDiamond:
  Choice-free, zero-Mathlib (`Init`-only Lean 4.34.1) formalization of the general
  all-layer diamond-free (Q₂-free) Boolean lattice upper bound:
    La(n, Q₂) ≤ (8,765,765,483 / 4,000,000,000 + 46 / n) * choose n (n / 2),
  strictly improving the Grósz–Methuku–Tompkins (2018) bound (3 + √2) / 2.
-/
import AllLayerDiamond.Rat
import AllLayerDiamond.Bernstein
import AllLayerDiamond.Combinatorics
import AllLayerDiamond.LambdaInduction
import AllLayerDiamond.LambdaInductionStep
import AllLayerDiamond.MainTheorem
