-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  UniversalRamsey.Schur
  Pillar 2: Choice-free Init-only proof of Schur's Theorem (1916) for ALL c >= 1 colors,
  deduced directly from `ramsey_multicolor_all c 3`.
-/
import UniversalRamsey.Ramsey

namespace UniversalRamsey

/-- Computable Schur bound `S_bound(c) = R_c(3) - 1`. -/
def schurBound (c : Nat) : Nat := ramseyMulti c 3 - 1

theorem ramseyMulti_three_ge_three : ∀ c : Nat, 1 ≤ c → 3 ≤ ramseyMulti c 3
  | 0, hc => absurd hc (by omega)
  | 1, _ => Nat.le_refl 3
  | c + 2, _ => by
      have ih : 3 ≤ ramseyMulti (c + 1) 3 := ramseyMulti_three_ge_three (c + 1) (by omega)
      simp only [ramseyMulti]
      have hstep : 4 ≤ 3 + ramseyMulti (c + 1) 3 - 2 := by omega
      have hmono : binom 4 2 ≤ binom (3 + ramseyMulti (c + 1) 3 - 2) 2 := binom_mono_left hstep
      have h42 : binom 4 2 = 6 := rfl
      change 3 ≤ binom (3 + ramseyMulti (c + 1) 3 - 2) 2
      omega

theorem schurBound_pos (c : Nat) (hc : 1 ≤ c) : 2 ≤ schurBound c := by
  have h := ramseyMulti_three_ge_three c hc
  dsimp only [schurBound]
  omega

/-- **THEOREM 2 — Universal Schur's Theorem (`schur_theorem_all_colors`):**
    For every `c >= 1`, every `c`-coloring of `{1, ..., R_c(3) - 1}` contains
    positive integers `x, y, z` in `{1, ..., R_c(3) - 1}` of the same color
    such that `x + y = z`. -/
theorem schur_theorem_all_colors (c : Nat) (hc : 1 ≤ c) (f : Nat → Nat)
    (hf : ∀ x : Nat, 1 ≤ x → x ≤ schurBound c → f x < c) :
    ∃ x y z : Nat,
      1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
      x ≤ schurBound c ∧ y ≤ schurBound c ∧ z ≤ schurBound c ∧
      x + y = z ∧ f x = f y ∧ f y = f z := by
  let N := ramseyMulti c 3
  have hN3 : 3 ≤ N := ramseyMulti_three_ge_three c hc
  let col : Nat → Nat → Nat := fun u v => f (v - u)
  have hcol : ∀ u v : Nat, u < v → v < N → col u v < c := by
    intro u v huv hvN
    exact hf (v - u) (by omega) (by dsimp only [schurBound]; omega)
  rcases ramsey_multicolor_all c 3 N hc (by omega) (Nat.le_refl N) col hcol with
    ⟨j, _, S, hSlt, hSlen, hSp, hSc⟩
  match S, hSlen, hSlt, hSp, hSc with
  | [a, b, d], _, hSlt, hSp, hSc =>
      have ha_mem : a ∈ [a, b, d] := List.mem_cons_self
      have hb_mem : b ∈ [a, b, d] := List.mem_cons_of_mem a List.mem_cons_self
      have hd_mem : d ∈ [a, b, d] := List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self)
      have hab : a < b := (List.pairwise_cons.mp hSp).1 b List.mem_cons_self
      have had : a < d := (List.pairwise_cons.mp hSp).1 d (List.mem_cons_of_mem b List.mem_cons_self)
      have hbd : b < d := (List.pairwise_cons.mp (List.pairwise_cons.mp hSp).2).1 d List.mem_cons_self
      have hdN : d < N := hSlt d hd_mem
      have h1 : f (b - a) = j := hSc a ha_mem b hb_mem hab
      have h2 : f (d - b) = j := hSc b hb_mem d hd_mem hbd
      have h3 : f (d - a) = j := hSc a ha_mem d hd_mem had
      refine ⟨b - a, d - b, d - a, by omega, by omega, by omega,
        by dsimp only [schurBound]; omega,
        by dsimp only [schurBound]; omega,
        by dsimp only [schurBound]; omega,
        by omega, ?_, ?_⟩
      · rw [h1, h2]
      · rw [h2, h3]

end UniversalRamsey
