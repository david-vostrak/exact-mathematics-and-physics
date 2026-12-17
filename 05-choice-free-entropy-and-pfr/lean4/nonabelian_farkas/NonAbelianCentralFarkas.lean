-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.

/-!
Linear (Farkas) core of non-abelian central-quotient entropy inequalities, Init only.
Variables are entropies (integers after clearing a common denominator):
`hX = H(X1)`, `hQ = H(Q1)`, `hS = H(S12)`, `hQS = H(Q1 Q2)`, `hSQ = H(S12, Q1, Q2)`, `hRQ = H(R1, Q1)`,
`hTQ = H(T, Q1, Q2)`, `hCQ = H(C, Q1, Q2)`.
Rows (each a Shannon inequality proved in the accompanying paper):
* row1 : H(S12,Q) + H(Q1 Q2) <= H(S12) + H(Q)                      (H(Q) = 2 hQ)
* row2 : H(T|Q) <= 2 H(S12|Q) - H(X1|Q1) + Delta,  Delta = H(C|Q) - H(Y1|Q1)
* row3 : H(R1|Q1) <= H(T|Q)
Conclusion: E sigma[X|piX] <= 2 (sigma[X] - sigma[piX]) + Delta.
-/

theorem w7na_farkas (hX hQ hS hQS hSQ hRQ hTQ hCQ : Int)
    (row1 : hSQ + hQS ≤ hS + 2 * hQ)
    (row2 : hTQ - 2 * hQ ≤ 2 * (hSQ - 2 * hQ) - (hX - hQ) + ((hCQ - 2 * hQ) - (hX - hQ)))
    (row3 : hRQ - hQ ≤ hTQ - 2 * hQ) :
    (hRQ - hQ) - (hX - hQ) ≤
      2 * ((hS - hX) - (hQS - hQ)) + ((hCQ - 2 * hQ) - (hX - hQ)) := by
  omega

/-- Central case: zero defect gives the constant 1/2 exactly. -/
theorem w7na_central (hX hQ hS hQS hSQ hRQ hTQ : Int)
    (row1 : hSQ + hQS ≤ hS + 2 * hQ)
    (row2 : hTQ - 2 * hQ ≤ 2 * (hSQ - 2 * hQ) - (hX - hQ))
    (row3 : hRQ - hQ ≤ hTQ - 2 * hQ) :
    (hRQ - hQ) - (hX - hQ) ≤ 2 * ((hS - hX) - (hQS - hQ)) := by
  omega

/-- Tamper witness: dropping row1 breaks the conclusion (a concrete counter-assignment exists). -/
theorem w7na_row1_needed :
    ∃ hX hQ hS hQS hSQ hRQ hTQ : Int,
      hTQ - 2 * hQ ≤ 2 * (hSQ - 2 * hQ) - (hX - hQ) ∧ hRQ - hQ ≤ hTQ - 2 * hQ ∧
      ¬ ((hRQ - hQ) - (hX - hQ) ≤ 2 * ((hS - hX) - (hQS - hQ))) :=
  ⟨0, 0, 0, 0, 1, 2, 2, by decide, by decide, by decide⟩

#print axioms w7na_farkas
#print axioms w7na_central
#print axioms w7na_row1_needed
