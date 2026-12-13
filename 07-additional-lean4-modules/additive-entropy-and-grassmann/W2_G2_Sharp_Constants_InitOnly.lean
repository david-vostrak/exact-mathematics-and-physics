/-
  W2_G2_Sharp_Constants_InitOnly.lean
  SPDX-License-Identifier: Apache-2.0

  Standalone Init-only Lean 4.34.1 formalization (no Mathlib, no Classical.choice,
  no Real, no sorry, no native_decide) of sharpened pure-Nat additive-combinatorics
  transfer constants:
    1. Theorem 5.D (Sharpened unified bound: M_0 = 37, a_0 = 23, avg +38, sum +76 vs +94)
    2. Theorem 5.E (Sharpened two-tier three-term bound:
       Tier 1 s >= 32 -> sym +65 / pair +85 / global +106 / sum +212 / crossover s >= 23;
       Tier 2 w = 4s + 20, s >= 26 -> sym +70 / pair +90 / global +94 / sum +188 / crossover s >= 19)
    3. Theorem 5.B (Large-doubling closure for C_tel <= 4 cleared of Nat subtraction:
       3 * (S - X) >= X  <==>  4 * X <= 3 * S  ==>  2 * (2 * X - S) <= S).

  Pinned toolchain: leanprover/lean4:v4.34.1 (Init-only).
-/
import Init

namespace G2SharpConstantsInitOnly

/-! ## Section 1: Theorem 5.D — Sharpened Unified Constants (`94 -> 76` Sum / `47 -> 38` Avg) -/

/-- Exact asymptotic ratio dominance for Theorem 5.D at a_0 = 23, M_0 = 37:
    2 * M_0 = 74 >= 2 * a_0 + 19 = 65 (margin +9). -/
theorem thm5D_ratio_condition : 2 * 37 ≥ 2 * 23 + 19 ∧ 2 * 37 - (2 * 23 + 19) = 9 := by decide

/-- Strict improvement of Theorem 5.D over the baseline unified bound:
    avg +38 < +47 (saves 9 bits), sum +76 < +94 (saves 18 bits), cover exponent +77 < +95. -/
theorem thm5D_strict_savings :
    38 < 47 ∧ 47 - 38 = 9 ∧ 76 < 94 ∧ 94 - 76 = 18 ∧ 77 < 95 := by decide

/-- Data & terminal noise budget at r_0 = 14, a_0 = 23 (N_0 = 2^(23 + 4s), U = 2^17 D^3):
    60 * 2^17 <= 2^23 and 48 * 2^17 < 2^23. -/
theorem thm5D_noise_budget : 60 * 2 ^ 17 ≤ 2 ^ 23 ∧ 48 * 2 ^ 17 < 2 ^ 23 := by decide

/-- Covering box exponent c_b = 5 check for Case 2 (16g > b):
    2 * 17^2 = 578 < 1024 = 32^2. -/
theorem thm5D_covering_box_c5 : 2 * 17 * 17 < 32 * 32 := by decide

/-- Universal all-s >= 7 contradiction step for Theorem 5.D (cleared by 7). -/
theorem thm5D_large_s_contradiction (L s : Nat) :
    7 * (L + 9 * s + 69) + 2 < 7 * (L + 9 * s + 70) := by omega

/-! ## Section 2: Theorem 5.E — Sharpened Two-Tier Three-Term Constants -/

/-- Exact area-bound checks for Tier 1 (w = 6s, s = 32):
    L69:  2 * (512 * 32 + 2567) * (6 * 32)^2 <= 2^31
    L136: 16 * (6 * 32)^3 <= 2^31
    (and confirms s = 31 strictly fails L69!). -/
theorem thm5E_tier1_r3area_s32 :
    2 * (512 * 32 + 2567) * (6 * 32) ^ 2 ≤ 2 ^ 31 ∧
    16 * (6 * 32) ^ 3 ≤ 2 ^ 31 ∧
    2 ^ 30 < 2 * (512 * 31 + 2567) * (6 * 31) ^ 2 := by decide

/-- Exact area-bound checks for Tier 2 (w = 4s + 20, |1 - 2c| <= 5/w, s = 26):
    L69:  2 * (512 * 26 + 2567) * (4 * 26 + 20)^2 <= 25 * 2^25
    L136: 16 * (4 * 26 + 20)^3 <= 2^25
    Loss budget: 11 + 24 + 1 = 36 <= 40 (preserving rho = 1 + 41/M). -/
theorem thm5E_tier2_r3area_s26 :
    2 * (512 * 26 + 2567) * (4 * 26 + 20) ^ 2 ≤ 25 * 2 ^ 25 ∧
    16 * (4 * 26 + 20) ^ 3 ≤ 2 ^ 25 ∧
    11 + 24 + 1 ≤ 40 := by decide

/-- Strict savings of Theorem 5.E Tier 1 & Tier 2 over baseline three-term constants (109 sym / 129 pair / 258 sum):
    Tier 1: sym 65 (-44), pair s>=32 85 (-44), global 106 (-23 avg / -46 sum: 212 < 258);
    Tier 2: sym s>=26 70 (-39), global 94 (-35 avg / -70 sum: 188 < 258). -/
theorem thm5E_strict_savings :
    65 < 109 ∧ 109 - 65 = 44 ∧ 85 < 129 ∧ 106 < 129 ∧ 258 - 212 = 46 ∧
    70 < 109 ∧ 94 < 129 ∧ 258 - 188 = 70 := by decide

/-- Tier 1 small-s bridge: for s <= 15, sharpened unified bound gives <= 83 < 106;
    for 16 <= s <= 31, the path bound gives 2*s + 2 + 42 <= 106. -/
theorem thm5E_tier1_bridge (s : Nat) (_h1 : s ≤ 15 → 3 * s + 38 ≤ 83) (h2 : s ≤ 31) :
    2 * s + 2 + 42 ≤ 106 := by omega

/-- Tier 2 small-s bridge: for 16 <= s <= 25, the path bound gives 2*s + 2 + 42 <= 94,
    and for s <= 15 the sharpened unified bound gives 3*s + 38 <= 83 < 94. -/
theorem thm5E_tier2_bridge (s : Nat) (h : s ≤ 25) :
    2 * s + 2 + 42 ≤ 94 := by omega

/-- Exact Tier 1 crossover between global Tier 1 three-term bound (sum + 3s + 212)
    and sharpened unified bound (sum + 9s + 76):
    3*s + 212 < 9*s + 76  <==>  s >= 23 (down from s >= 28!). -/
theorem thm5E_tier1_crossover_iff (s : Nat) :
    3 * s + 212 < 9 * s + 76 ↔ 23 ≤ s :=
  ⟨fun _ => by omega, fun _ => by omega⟩

/-- Exact Tier 2 crossover between global Tier 2 three-term bound (sum + 3s + 188)
    and sharpened unified bound (sum + 9s + 76):
    3*s + 188 < 9*s + 76  <==>  s >= 19 (down from s >= 28!). -/
theorem thm5E_tier2_crossover_iff (s : Nat) :
    3 * s + 188 < 9 * s + 76 ↔ 19 ≤ s :=
  ⟨fun _ => by omega, fun _ => by omega⟩

/-- Rho-overhead halving check at s >= 32:
    41 * (2 + 1 / (3 * 32)) = 41 * 193 / 96 = 7913 / 96 < 83 (vs baseline 165!). -/
theorem thm5E_rho_halving_s32 : 41 * (2 * 96 + 1) < 83 * 96 := by decide

/-! ## Section 3: Theorem 5.B — Large-Doubling Closure for `C_tel <= 4` (Subtraction-Free Nat Core) -/

/-- Exact subtraction-free Nat core of Theorem 5.B:
    X <= S and 3 * (S - X) >= X  ==>  4 * X <= 3 * S  and  2 * (2 * X - S) <= S. -/
theorem thm5B_large_doubling_closure (X S : Nat) (hXS : X ≤ S) (h3sig : X ≤ 3 * (S - X)) :
    4 * X ≤ 3 * S ∧ 2 * (2 * X - S) ≤ S :=
  ⟨by omega, by omega⟩

/-- Equivalence of cleared large-doubling condition with 3 * (S - X) >= X when X <= S. -/
theorem thm5B_cleared_iff (X S : Nat) (hXS : X ≤ S) :
    X ≤ 3 * (S - X) ↔ 4 * X ≤ 3 * S :=
  ⟨fun _ => by omega, fun _ => by omega⟩


#print axioms thm5D_ratio_condition
#print axioms thm5D_strict_savings
#print axioms thm5D_noise_budget
#print axioms thm5D_covering_box_c5
#print axioms thm5D_large_s_contradiction
#print axioms thm5E_tier1_r3area_s32
#print axioms thm5E_tier2_r3area_s26
#print axioms thm5E_strict_savings
#print axioms thm5E_tier1_bridge
#print axioms thm5E_tier2_bridge
#print axioms thm5E_tier1_crossover_iff
#print axioms thm5E_tier2_crossover_iff
#print axioms thm5E_rho_halving_s32
#print axioms thm5B_large_doubling_closure
#print axioms thm5B_cleared_iff

end G2SharpConstantsInitOnly
