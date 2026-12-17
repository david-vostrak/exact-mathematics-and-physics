-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import MatusTangentSymW7

namespace MatusIntegerFacetW7

open MatusTangentBandW7 MatusTangentGlueW7 MatusTangentSymW7

def prodOver : List Nat → (Nat → Nat) → Nat
  | [], _ => 1
  | S :: rest, f => f S * prodOver rest f

def sumOver : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | S :: rest, f => f S + sumOver rest f

theorem prod_mul (l : List Nat) (f g : Nat → Nat) :
    prodOver l (fun S => f S * g S) = prodOver l f * prodOver l g := by
  induction l with
  | nil => rfl
  | cons S rest ih =>
    show f S * g S * prodOver rest (fun S => f S * g S) = f S * prodOver rest f * (g S * prodOver rest g)
    rw [ih]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prod_const_pow (l : List Nat) (c : Nat) (e : Nat → Nat) :
    prodOver l (fun S => c ^ e S) = c ^ sumOver l e := by
  induction l with
  | nil => rfl
  | cons S rest ih =>
    show c ^ e S * prodOver rest (fun S => c ^ e S) = c ^ (e S + sumOver rest e)
    rw [ih, Nat.pow_add]

theorem prod_pos (l : List Nat) (f : Nat → Nat) (h : ∀ S, S ∈ l → 0 < f S) : 0 < prodOver l f := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons S rest ih =>
    show 0 < f S * prodOver rest f
    exact Nat.mul_pos (h S (List.mem_cons_self ..)) (ih (fun T hT => h T (List.mem_cons_of_mem _ hT)))

theorem prod_le (l : List Nat) (c : Nat) (f g k : Nat → Nat) (h : ∀ S, S ∈ l → f S ≤ c * g S) :
    prodOver l (fun S => f S ^ k S) ≤ c ^ sumOver l k * prodOver l (fun S => g S ^ k S) := by
  induction l with
  | nil => show 1 ≤ 1 * 1; exact Nat.le_refl _
  | cons S rest ih =>
    show f S ^ k S * prodOver rest (fun S => f S ^ k S) ≤
      c ^ (k S + sumOver rest k) * (g S ^ k S * prodOver rest (fun S => g S ^ k S))
    have h1 : f S ^ k S ≤ c ^ k S * g S ^ k S := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (h S (List.mem_cons_self ..)) _
    have h2 := ih (fun T hT => h T (List.mem_cons_of_mem _ hT))
    calc f S ^ k S * prodOver rest (fun S => f S ^ k S)
        ≤ (c ^ k S * g S ^ k S) * (c ^ sumOver rest k * prodOver rest (fun S => g S ^ k S)) :=
          Nat.mul_le_mul h1 h2
      _ = c ^ (k S + sumOver rest k) * (g S ^ k S * prodOver rest (fun S => g S ^ k S)) := by
          rw [Nat.pow_add]
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prod_pow_pow (l : List Nat) (f k : Nat → Nat) (e : Nat) :
    prodOver l (fun S => (f S ^ e) ^ k S) = prodOver l (fun S => f S ^ k S) ^ e := by
  induction l with
  | nil => show 1 = 1 ^ e; rw [Nat.one_pow]
  | cons S rest ih =>
    show (f S ^ e) ^ k S * prodOver rest (fun S => (f S ^ e) ^ k S) =
      (f S ^ k S * prodOver rest (fun S => f S ^ k S)) ^ e
    rw [ih, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e (k S)]

theorem sum_add (l : List Nat) (f g : Nat → Nat) :
    sumOver l (fun S => f S + g S) = sumOver l f + sumOver l g := by
  induction l with
  | nil => rfl
  | cons S rest ih =>
    show f S + g S + sumOver rest (fun S => f S + g S) = f S + sumOver rest f + (g S + sumOver rest g)
    rw [ih]
    omega

theorem sum_mul_const (l : List Nat) (c : Nat) (f : Nat → Nat) :
    sumOver l (fun S => c * f S) = c * sumOver l f := by
  induction l with
  | nil => rfl
  | cons S rest ih =>
    show c * f S + sumOver rest (fun S => c * f S) = c * (f S + sumOver rest f)
    rw [ih, Nat.mul_add]

def ms : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem ms_range (S : Nat) (h : S ∈ ms) : 1 ≤ S ∧ S ≤ 15 := by
  simp only [ms, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

def lInd (S : Nat) : Nat := lForm (typeOf S)

def qInd (S : Nat) : Nat := if qForm (typeOf S) = 4 then 1 else 0

theorem q_is_pow (S : Nat) (h : S ∈ ms) : prodS S [1, 1, 1, 0] = 4 ^ qInd S := by
  simp only [ms, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem l_le_one (S : Nat) : lInd S ≤ 1 := by
  unfold lInd lForm
  split <;> omega

def bigA (S m : Nat) : Nat := (3 * m + 1) ^ (3 * (3 * m + 1) - 3 * lInd S) * prodS S [1, 1, 1, 0] ^ (3 * m + 1)

def bigB (S m : Nat) : Nat := prodS S [m, m, m, 1] ^ 3 * 27 ^ (3 * m + 1)

theorem band_AB (S m : Nat) (hm : 1 ≤ m) (h : S ∈ ms) : bigA S m ≤ 256 * bigB S m ∧ bigB S m ≤ 256 * bigA S m := by
  have r := ms_range S h
  exact lemma_T_prime_all_masks m hm S r.1 r.2

theorem B_pos (S m : Nat) (hm : 1 ≤ m) (h : S ∈ ms) : 0 < bigB S m := by
  have b := (band_AB S m hm h).1
  have r := ms_range S h
  have hA : 0 < bigA S m := by
    unfold bigA
    rw [q_is_pow S h]
    exact Nat.mul_pos (ppos _ _ (by omega)) (ppos _ _ (ppos _ _ (by omega)))
  omega

theorem prod_congr (l : List Nat) (f g : Nat → Nat) (h : ∀ S, S ∈ l → f S = g S) : prodOver l f = prodOver l g := by
  induction l with
  | nil => rfl
  | cons S rest ih =>
    show f S * prodOver rest f = g S * prodOver rest g
    rw [h S (List.mem_cons_self ..), ih (fun T hT => h T (List.mem_cons_of_mem _ hT))]

theorem sum_congr (l : List Nat) (f g : Nat → Nat) (h : ∀ S, S ∈ l → f S = g S) : sumOver l f = sumOver l g := by
  induction l with
  | nil => rfl
  | cons S rest ih =>
    show f S + sumOver rest f = g S + sumOver rest g
    rw [h S (List.mem_cons_self ..), ih (fun T hT => h T (List.mem_cons_of_mem _ hT))]

theorem prodA (m : Nat) (k : Nat → Nat) :
    prodOver ms (fun S => bigA S m ^ k S) =
      (3 * m + 1) ^ sumOver ms (fun S => (3 * (3 * m + 1) - 3 * lInd S) * k S) *
      4 ^ ((3 * m + 1) * sumOver ms (fun S => qInd S * k S)) := by
  have e1 : prodOver ms (fun S => bigA S m ^ k S) =
      prodOver ms (fun S => (3 * m + 1) ^ ((3 * (3 * m + 1) - 3 * lInd S) * k S) *
        4 ^ ((3 * m + 1) * (qInd S * k S))) := by
    apply prod_congr
    intro S h
    unfold bigA
    rw [q_is_pow S h, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 2
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, prod_mul, prod_const_pow, prod_const_pow, sum_mul_const]

theorem prodB (m : Nat) (k : Nat → Nat) :
    prodOver ms (fun S => bigB S m ^ k S) =
      prodOver ms (fun S => prodS S [m, m, m, 1] ^ k S) ^ 3 * 27 ^ ((3 * m + 1) * sumOver ms k) := by
  have e1 : prodOver ms (fun S => bigB S m ^ k S) =
      prodOver ms (fun S => (prodS S [m, m, m, 1] ^ 3) ^ k S * 27 ^ ((3 * m + 1) * k S)) := by
    apply prod_congr
    intro S _
    unfold bigB
    rw [Nat.mul_pow, ← Nat.pow_mul 27]
  rw [e1, prod_mul, prod_pow_pow, prod_const_pow, sum_mul_const]

theorem exp_identity (m : Nat) (k : Nat → Nat) :
    sumOver ms (fun S => (3 * (3 * m + 1) - 3 * lInd S) * k S) + 3 * sumOver ms (fun S => lInd S * k S) =
      3 * (3 * m + 1) * sumOver ms k := by
  rw [← sum_mul_const, ← sum_add, ← sum_mul_const]
  apply sum_congr
  intro S _
  have hl := l_le_one S
  have e : 3 * (3 * m + 1) - 3 * lInd S + 3 * lInd S = 3 * (3 * m + 1) := by omega
  calc (3 * (3 * m + 1) - 3 * lInd S) * k S + 3 * (lInd S * k S)
      = (3 * (3 * m + 1) - 3 * lInd S) * k S + 3 * lInd S * k S := by rw [Nat.mul_assoc]
    _ = (3 * (3 * m + 1) - 3 * lInd S + 3 * lInd S) * k S := by rw [Nat.add_mul]
    _ = 3 * (3 * m + 1) * k S := by rw [e]

theorem row_violated_at (ap an : Nat → Nat) (m : Nat) (hm : 1 ≤ m) (hs : sumOver ms ap = sumOver ms an)
    (hw : sumOver ms (fun S => qInd S * ap S) = sumOver ms (fun S => qInd S * an S))
    (hL : sumOver ms (fun S => lInd S * ap S) + 1 ≤ sumOver ms (fun S => lInd S * an S))
    (hN3 : 256 ^ (2 * sumOver ms ap) < (3 * m + 1) ^ 3) :
    prodOver ms (fun S => prodS S [m, m, m, 1] ^ an S) <
      prodOver ms (fun S => prodS S [m, m, m, 1] ^ ap S) := by
  have s1 := prod_le ms 256 (fun S => bigA S m) (fun S => bigB S m) ap (fun S h => (band_AB S m hm h).1)
  have s2 := prod_le ms 256 (fun S => bigB S m) (fun S => bigA S m) an (fun S h => (band_AB S m hm h).2)
  rw [← hs] at s2
  have hE := exp_identity m ap
  have hE' := exp_identity m an
  rw [← hs] at hE'
  have hA := prodA m ap
  have hA' := prodA m an
  rw [← hw] at hA'
  have hNpos : 0 < 3 * m + 1 := by omega
  generalize sumOver ms (fun S => (3 * (3 * m + 1) - 3 * lInd S) * ap S) = Ep at hE hA
  generalize sumOver ms (fun S => (3 * (3 * m + 1) - 3 * lInd S) * an S) = En at hE' hA'
  have hle : En + 3 ≤ Ep := by
    have h3 : 3 * sumOver ms (fun S => lInd S * ap S) + 3 ≤ 3 * sumOver ms (fun S => lInd S * an S) := by omega
    omega
  have step3 : (3 * m + 1) ^ 3 * prodOver ms (fun S => bigA S m ^ an S) ≤
      prodOver ms (fun S => bigA S m ^ ap S) := by
    rw [hA, hA', ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    rw [← Nat.pow_add, Nat.add_comm 3 En]
    exact Nat.pow_le_pow_right hNpos hle
  have hBpos : 0 < prodOver ms (fun S => bigB S m ^ an S) :=
    prod_pos ms _ (fun S h => ppos _ _ (B_pos S m hm h))
  generalize sumOver ms ap = M at s1 s2 hN3
  have chain : (3 * m + 1) ^ 3 * prodOver ms (fun S => bigB S m ^ an S) ≤
      256 ^ (2 * M) * prodOver ms (fun S => bigB S m ^ ap S) := by
    calc (3 * m + 1) ^ 3 * prodOver ms (fun S => bigB S m ^ an S)
        ≤ (3 * m + 1) ^ 3 * (256 ^ M * prodOver ms (fun S => bigA S m ^ an S)) := Nat.mul_le_mul_left _ s2
      _ = 256 ^ M * ((3 * m + 1) ^ 3 * prodOver ms (fun S => bigA S m ^ an S)) := Nat.mul_left_comm _ _ _
      _ ≤ 256 ^ M * prodOver ms (fun S => bigA S m ^ ap S) := Nat.mul_le_mul_left _ step3
      _ ≤ 256 ^ M * (256 ^ M * prodOver ms (fun S => bigB S m ^ ap S)) := Nat.mul_le_mul_left _ s1
      _ = 256 ^ (2 * M) * prodOver ms (fun S => bigB S m ^ ap S) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, show M + M = 2 * M by omega]
  have hBlt : prodOver ms (fun S => bigB S m ^ an S) < prodOver ms (fun S => bigB S m ^ ap S) := by
    apply Nat.lt_of_not_le
    intro hc
    have c1 : 256 ^ (2 * M) * prodOver ms (fun S => bigB S m ^ ap S) ≤
        256 ^ (2 * M) * prodOver ms (fun S => bigB S m ^ an S) := Nat.mul_le_mul_left _ hc
    have c2 : 256 ^ (2 * M) * prodOver ms (fun S => bigB S m ^ an S) <
        (3 * m + 1) ^ 3 * prodOver ms (fun S => bigB S m ^ an S) := Nat.mul_lt_mul_of_pos_right hN3 hBpos
    omega
  rw [prodB, prodB, ← hs] at hBlt
  have hcube := Nat.lt_of_not_le (fun hc => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hBlt (Nat.mul_le_mul_right _ hc)))
  apply Nat.lt_of_not_le
  intro hc
  have := Nat.pow_le_pow_left hc 3
  omega

theorem big_N (M : Nat) : 256 ^ (2 * M) < (3 * 256 ^ (2 * M) + 1) ^ 3 := by
  generalize 256 ^ (2 * M) = x
  have h1 : 3 * x + 1 ≤ (3 * x + 1) ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < 3 * x + 1 by omega) (show 1 ≤ 3 by decide)
    rw [Nat.pow_one] at this
    exact this
  omega

theorem row_violated (ap an : Nat → Nat) (hs : sumOver ms ap = sumOver ms an)
    (hw : sumOver ms (fun S => qInd S * ap S) = sumOver ms (fun S => qInd S * an S))
    (hL : sumOver ms (fun S => lInd S * ap S) + 1 ≤ sumOver ms (fun S => lInd S * an S)) :
    ∃ m, 1 ≤ m ∧ prodOver ms (fun S => prodS S [m, m, m, 1] ^ an S) <
      prodOver ms (fun S => prodS S [m, m, m, 1] ^ ap S) :=
  ⟨256 ^ (2 * sumOver ms ap), ppos 256 _ (by decide),
    row_violated_at ap an _ (ppos 256 _ (by decide)) hs hw hL (big_N _)⟩

def ingAp (S : Nat) : Nat := if S = 3 ∨ S = 5 ∨ S = 6 ∨ S = 9 ∨ S = 12 then 1 else 0

def ingAn (S : Nat) : Nat := if S = 1 ∨ S = 4 ∨ S = 7 ∨ S = 10 ∨ S = 13 then 1 else 0

theorem ingleton_row_is_nING :
    (List.range 16).all (fun S => ((ingAp S : Int) - ingAn S) ==
      -(([(1, 1), (3, -1), (4, 1), (5, -1), (6, -1), (7, 1), (9, -1), (10, 1), (12, -1), (13, 1)] : List (Nat × Int)).filter
        (fun t => t.1 == S)).foldl (fun acc t => acc + t.2) 0) = true := by decide

theorem ingleton_hyps :
    sumOver ms ingAp = sumOver ms ingAn ∧
    sumOver ms (fun S => qInd S * ingAp S) = sumOver ms (fun S => qInd S * ingAn S) ∧
    sumOver ms (fun S => lInd S * ingAp S) + 1 ≤ sumOver ms (fun S => lInd S * ingAn S) := by decide

theorem ingleton_violated_on_some_law :
    ∃ m, 1 ≤ m ∧ prodOver ms (fun S => prodS S [m, m, m, 1] ^ ingAn S) <
      prodOver ms (fun S => prodS S [m, m, m, 1] ^ ingAp S) :=
  row_violated ingAp ingAn ingleton_hyps.1 ingleton_hyps.2.1 ingleton_hyps.2.2

end MatusIntegerFacetW7
