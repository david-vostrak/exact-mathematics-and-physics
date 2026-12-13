-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import PolyMethod.Nullstellensatz

/-!
# Theorems 2 & 3: Cauchy–Davenport and Erdős–Heilbronn (All Primes `p`)

Direct constructive corollaries of Alon's Combinatorial Nullstellensatz (`alon_combinatorial_nullstellensatz`):
- **Theorem 2 (`cauchy_davenport_all_p`)**: For every prime `p` and nonempty sets `A, B ⊆ ℤ/pℤ`,
  `|A + B| ≥ min p (|A| + |B| - 1)`.
- **Theorem 3 (`erdos_heilbronn_all_p`)**: For every prime `p` and set `A ⊆ ℤ/pℤ`,
  `|{a + b : a, b ∈ A, a ≠ b}| ≥ min p (2|A| - 3)`.
-/

namespace PolyMethod

/-! ## 1. Sumset and Restricted Sumset Definitions -/

def sumset {R : Type u} [Add R] [DecidableEq R] (A B : List R) : List R :=
  dedup (A.flatMap (fun a => B.map (fun b => a + b)))

def restrictedSumset {R : Type u} [Add R] [DecidableEq R] (A : List R) : List R :=
  dedup (A.flatMap (fun a => (A.filter (fun b => b ≠ a)).map (fun b => a + b)))

theorem mem_sumset {R : Type u} [Add R] [DecidableEq R] {A B : List R} {c : R} :
    c ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = c := by
  simp only [sumset, mem_dedup, List.mem_flatMap, List.mem_map]

theorem sumset_nodup {R : Type u} [Add R] [DecidableEq R] (A B : List R) :
    (sumset A B).Nodup :=
  dedup_nodup _

theorem mem_restrictedSumset {R : Type u} [Add R] [DecidableEq R] {A : List R} {c : R} :
    c ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, b ≠ a ∧ a + b = c := by
  simp only [restrictedSumset, mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter,
             decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hne⟩, heq⟩; exact ⟨a, ha, b, hb, hne, heq⟩
  · rintro ⟨a, ha, b, hb, hne, heq⟩; exact ⟨a, ha, b, ⟨hb, hne⟩, heq⟩

theorem restrictedSumset_nodup {R : Type u} [Add R] [DecidableEq R] (A : List R) :
    (restrictedSumset A).Nodup :=
  dedup_nodup _

/-! ## 2. Exact Two-Variable Top-Degree Coefficient Lemmas -/

section TwoVarCoeffs

variable {K : Type u} [Field K] [DecidableEq K]

abbrev pairIdx (t0 t1 : Nat) : Fin 2 → Nat :=
  finCons t0 (finCons t1 Fin.elim0)

theorem sumFinNat_pairIdx (t0 t1 : Nat) : sumFinNat (pairIdx t0 t1) = t0 + t1 := by
  simp [pairIdx, sumFinNat_succ, sumFinNat_zero]

theorem coeffMv_var0_mul (p : MvPoly K 2) (t0 t1 : Nat) :
    MvPoly.coeffMv (MvPoly.varMv (R := K) (n := 2) 0 * p) (pairIdx t0 t1) =
    if t0 = 0 then 0 else MvPoly.coeffMv p (pairIdx (t0 - 1) t1) := by
  show MvPoly.coeffMv (Poly.coeff (Poly.X * p) t0) (finCons t1 Fin.elim0) = _
  rw [Poly.coeff_X_mul]
  if h0 : t0 = 0 then
    simp [h0]
  else
    simp [h0]; rfl

theorem coeffMv_var1_mul (p : MvPoly K 2) (t0 t1 : Nat) :
    MvPoly.coeffMv (MvPoly.varMv (R := K) (n := 2) 1 * p) (pairIdx t0 t1) =
    if t1 = 0 then 0 else MvPoly.coeffMv p (pairIdx t0 (t1 - 1)) := by
  show MvPoly.coeffMv (Poly.coeff (Poly.C (MvPoly.varMv (R := K) (n := 1) 0) * p) t0) (finCons t1 Fin.elim0) = _
  rw [Poly.C_mul_eq_smul, Poly.coeff_smul]
  show MvPoly.coeffMv (Poly.coeff (Poly.X * Poly.coeff p t0) t1) Fin.elim0 = _
  rw [Poly.coeff_X_mul]
  if h1 : t1 = 0 then
    simp [h1]
  else
    simp [h1]; rfl

theorem coeffMv_constMv_mul (c : K) (p : MvPoly K 2) (t0 t1 : Nat) :
    MvPoly.coeffMv (MvPoly.constMv c * p) (pairIdx t0 t1) = c * MvPoly.coeffMv p (pairIdx t0 t1) := by
  show MvPoly.coeffMv (n := 1) (Poly.coeff (Poly.C (MvPoly.constMv (n := 1) c) * p) t0) (finCons t1 Fin.elim0) = _
  rw [Poly.C_mul_eq_smul, Poly.coeff_smul]
  show Poly.coeff (Poly.C c * Poly.coeff p t0) t1 = _
  rw [Poly.C_mul_eq_smul, Poly.coeff_smul]
  rfl

/-- Polynomial `∏_{c ∈ C} (x_0 + x_1 - c)` in `MvPoly K 2`. -/
def sumsetPoly (C : List K) : MvPoly K 2 :=
  listProd (C.map (fun c => MvPoly.varMv 0 + MvPoly.varMv 1 - MvPoly.constMv c))

theorem totalDegLe_sumsetPoly (C : List K) : MvPoly.TotalDegLe C.length (sumsetPoly C) := by
  have h1 : ∀ c ∈ C, MvPoly.TotalDegLe 1 (MvPoly.varMv (R := K) (n := 2) 0 + MvPoly.varMv 1 - MvPoly.constMv c) := by
    intro c _
    exact MvPoly.totalDegLe_sub
      (MvPoly.totalDegLe_add (MvPoly.totalDegLe_varMv 0) (MvPoly.totalDegLe_varMv 1))
      (MvPoly.totalDegLe_constMv 1 c)
  have hp := MvPoly.totalDegLe_listProd (fun _ => 1)
    (fun c => MvPoly.varMv (R := K) (n := 2) 0 + MvPoly.varMv 1 - MvPoly.constMv c) h1
  have hsum : (C.map (fun _ => 1)).sum = C.length := by
    clear h1 hp
    induction C with
    | nil => rfl
    | cons _ xs ih => simp [List.map_cons, List.sum_cons, ih]; omega
  rw [hsum] at hp
  exact hp

theorem evalMv_sumsetPoly (C : List K) (a b : K) :
    MvPoly.evalMv (finCons a (finCons b Fin.elim0)) (sumsetPoly C) =
    listProd (C.map (fun c => a + b - c)) := by
  rw [sumsetPoly, MvPoly.evalMv_listProd]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [MvPoly.evalMv_sub, MvPoly.evalMv_add, MvPoly.evalMv_varMv, MvPoly.evalMv_varMv,
      MvPoly.evalMv_constMv]
  rfl

/-- Exact top-degree binomial coefficient of `∏_{c ∈ C} (x_0 + x_1 - c)`. -/
theorem coeffMv_sumsetPoly_top (C : List K) (t0 t1 : Nat) (hsum : t0 + t1 = C.length) :
    MvPoly.coeffMv (sumsetPoly C) (pairIdx t0 t1) = natCast (choose C.length t0) := by
  induction C generalizing t0 t1 with
  | nil =>
    have ht0 : t0 = 0 := by simp at hsum; omega
    have ht1 : t1 = 0 := by simp at hsum; omega
    subst ht0; subst ht1
    rw [sumsetPoly, List.map_nil, listProd_nil, ← MvPoly.constMv_one, MvPoly.coeffMv_constMv]
    simp [CommRing.natCast_one]
  | cons c cs ih =>
    have hstep : sumsetPoly (c :: cs) =
        (MvPoly.varMv 0 + MvPoly.varMv 1 - MvPoly.constMv c) * sumsetPoly cs := rfl
    rw [hstep, CommRing.sub_mul, CommRing.right_distrib, MvPoly.coeffMv_sub, MvPoly.coeffMv_add]
    rw [coeffMv_var0_mul, coeffMv_var1_mul, coeffMv_constMv_mul]
    have hdeg_cs : MvPoly.TotalDegLe cs.length (sumsetPoly cs) := totalDegLe_sumsetPoly cs
    have hconst0 : MvPoly.coeffMv (sumsetPoly cs) (pairIdx t0 t1) = 0 := by
      if hc : MvPoly.coeffMv (sumsetPoly cs) (pairIdx t0 t1) = 0 then exact hc
      else
        have hle := hdeg_cs (pairIdx t0 t1) hc
        rw [sumFinNat_pairIdx] at hle
        simp only [List.length_cons] at hsum
        omega
    rw [hconst0, CommRing.mul_zero, CommRing.sub_zero]
    simp only [List.length_cons] at hsum ⊢
    cases t0 with
    | zero =>
      have ht1 : t1 = cs.length + 1 := by omega
      subst ht1
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, CommRing.zero_add]
      rw [ih 0 cs.length (by omega), choose_zero_right, choose_zero_right]
    | succ k =>
      cases t1 with
      | zero =>
        have hk : k = cs.length := by omega
        subst hk
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, CommRing.add_zero]
        rw [ih cs.length 0 (by omega), choose_self, choose_self]
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [ih k (j + 1) (by omega), ih (k + 1) j (by omega), choose_succ_succ, CommRing.natCast_add]

/-- Exact top-degree coefficient of `(x_0 - x_1) * ∏_{c ∈ C} (x_0 + x_1 - c)`. -/
theorem coeffMv_diff_mul_sumsetPoly_top (C : List K) (t0 t1 : Nat) (hsum : t0 + t1 = C.length + 1) :
    MvPoly.coeffMv ((MvPoly.varMv 0 - MvPoly.varMv 1) * sumsetPoly C) (pairIdx t0 t1) =
    (if t0 = 0 then 0 else natCast (choose C.length (t0 - 1))) -
    (if t1 = 0 then 0 else natCast (choose C.length t0)) := by
  rw [CommRing.sub_mul, MvPoly.coeffMv_sub, coeffMv_var0_mul, coeffMv_var1_mul]
  congr 1
  · if h0 : t0 = 0 then simp [h0]
    else
      simp only [h0, ↓reduceIte]
      exact coeffMv_sumsetPoly_top C (t0 - 1) t1 (by omega)
  · if h1 : t1 = 0 then simp [h1]
    else
      simp only [h1, ↓reduceIte]
      exact coeffMv_sumsetPoly_top C t0 (t1 - 1) (by omega)

end TwoVarCoeffs

/-! ## 3. THEOREM 2 — Cauchy–Davenport Theorem (All Primes `p`) -/

/-- Core Cauchy–Davenport case `|A| + |B| - 1 ≤ p`. -/
theorem cauchy_davenport_main {p : Nat} (hp : IsPrime p)
    {A B : List (ZMod p)} (hA : A.Nodup) (hB : B.Nodup)
    (hAne : A ≠ []) (hBne : B ≠ [])
    (hle_p : A.length + B.length - 1 ≤ p) :
    A.length + B.length - 1 ≤ (sumset A B).length := by
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  letI : Field (ZMod p) := ZMod.mkField hp
  if hgoal : A.length + B.length - 1 ≤ (sumset A B).length then
    exact hgoal
  else
    exfalso
    let C := sumset A B
    have hClt : C.length < A.length + B.length - 1 := by
      change (sumset A B).length < _; omega
    have hClt_p : C.length < p := by omega
    have hApos : 0 < A.length := list_length_pos_of_ne_nil hAne
    have hBpos : 0 < B.length := list_length_pos_of_ne_nil hBne
    let t0 := min (A.length - 1) C.length
    let t1 := C.length - t0
    have ht0_lt : t0 < A.length := by omega
    have ht1_lt : t1 < B.length := by omega
    have hsum : t0 + t1 = C.length := by omega
    let f : MvPoly (ZMod p) 2 := sumsetPoly C
    have hdeg : MvPoly.TotalDegLe (sumFinNat (pairIdx t0 t1)) f := by
      rw [sumFinNat_pairIdx, hsum]
      exact totalDegLe_sumsetPoly C
    have hcoeff : MvPoly.coeffMv f (pairIdx t0 t1) ≠ 0 := by
      rw [coeffMv_sumsetPoly_top C t0 t1 hsum]
      intro hz
      have hdvd : p ∣ choose C.length t0 := (ZMod.natCast_eq_zero_iff (choose C.length t0)).mp hz
      exact not_dvd_choose_of_lt hp (by omega) hClt_p hdvd
    let S : Fin 2 → List (ZMod p) := finCons A (finCons B Fin.elim0)
    have hSnd : ∀ i : Fin 2, (S i).Nodup := by
      intro i
      cases i using Fin.cases with
      | zero => exact hA
      | succ j =>
        cases j using Fin.cases with
        | zero => exact hB
        | succ k => exact Fin.elim0 k
    have hSlen : ∀ i : Fin 2, pairIdx t0 t1 i < (S i).length := by
      intro i
      cases i using Fin.cases with
      | zero => exact ht0_lt
      | succ j =>
        cases j using Fin.cases with
        | zero => exact ht1_lt
        | succ k => exact Fin.elim0 k
    obtain ⟨x, hx_mem, hx_ne⟩ := alon_combinatorial_nullstellensatz f (pairIdx t0 t1) hdeg hcoeff S hSnd hSlen
    have hx_eq : x = finCons (x 0) (finCons (x 1) Fin.elim0) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ k => exact Fin.elim0 k
    rw [hx_eq, evalMv_sumsetPoly] at hx_ne
    apply hx_ne
    apply listProd_eq_zero_of_mem
    have hsum_mem : x 0 + x 1 ∈ C := mem_sumset.mpr ⟨x 0, hx_mem 0, x 1, hx_mem 1, rfl⟩
    have hmap := List.mem_map_of_mem (f := fun c => x 0 + x 1 - c) hsum_mem
    rw [CommRing.sub_self] at hmap
    exact hmap

/-- **THEOREM 2 — Cauchy–Davenport Theorem (All Primes `p`):**
For EVERY prime `p` and ALL nonempty sets `A, B ⊆ ℤ/pℤ`,
`|A + B| ≥ min p (|A| + |B| - 1)`. -/
theorem cauchy_davenport_all_p {p : Nat} (hp : IsPrime p)
    (A B : List (ZMod p)) (hA : A.Nodup) (hB : B.Nodup)
    (hAne : A ≠ []) (hBne : B ≠ []) :
    min p (A.length + B.length - 1) ≤ (sumset A B).length := by
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  have hAle_p : A.length ≤ p := by
    have := length_le_of_subset_nodup hA (fun x _ => ZMod.mem_allElems x)
    rw [ZMod.allElems_length] at this
    exact this
  if hle : A.length + B.length - 1 ≤ p then
    have hmain := cauchy_davenport_main hp hA hB hAne hBne hle
    omega
  else
    -- Shrink `B` to `B' := B.take (p + 1 - A.length)` so `|A| + |B'| - 1 = p`!
    let k := p + 1 - A.length
    have hApos : 0 < A.length := list_length_pos_of_ne_nil hAne
    have hk_pos : 0 < k := by omega
    have hk_le : k ≤ B.length := by omega
    let B' := B.take k
    have hB'_len : B'.length = k := by simp [B', List.length_take]; omega
    have hB'_nd : B'.Nodup := nodup_sublist_of_take hB k
    have hB'_ne : B' ≠ [] := by intro h; rw [h] at hB'_len; simp at hB'_len; omega
    have hmain := cauchy_davenport_main hp hA hB'_nd hAne hB'_ne (by omega)
    have hsub : ∀ c ∈ sumset A B', c ∈ sumset A B := by
      intro c hc
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sumset.mp hc
      exact mem_sumset.mpr ⟨a, ha, b, List.mem_of_mem_take hb, rfl⟩
    have hlen_le := length_le_of_subset_nodup (sumset_nodup A B') hsub
    omega

/-! ## 4. THEOREM 3 — Erdős–Heilbronn / Dias da Silva–Hamidoune Theorem (All Primes `p`) -/

/-- Core Erdős–Heilbronn case `2 ≤ |A|` and `2 * |A| - 3 ≤ p`. -/
theorem erdos_heilbronn_main {p : Nat} (hp : IsPrime p)
    {A : List (ZMod p)} (hA : A.Nodup) (hA2 : 2 ≤ A.length)
    (hle_p : 2 * A.length - 3 ≤ p) :
    2 * A.length - 3 ≤ (restrictedSumset A).length := by
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  letI : Field (ZMod p) := ZMod.mkField hp
  if hgoal : 2 * A.length - 3 ≤ (restrictedSumset A).length then
    exact hgoal
  else
    exfalso
    let C := restrictedSumset A
    have hClt : C.length < 2 * A.length - 3 := by
      change (restrictedSumset A).length < _; omega
    have hClt_p : C.length < p := by omega
    let t0 := min (A.length - 1) (C.length + 1)
    let t1 := (C.length + 1) - t0
    have ht0_lt : t0 < A.length := by omega
    have ht1_lt : t1 < A.length := by omega
    have hsum : t0 + t1 = C.length + 1 := by omega
    let f : MvPoly (ZMod p) 2 := (MvPoly.varMv 0 - MvPoly.varMv 1) * sumsetPoly C
    have hdeg : MvPoly.TotalDegLe (sumFinNat (pairIdx t0 t1)) f := by
      rw [sumFinNat_pairIdx, hsum]
      have hlin : MvPoly.TotalDegLe 1 (MvPoly.varMv (R := ZMod p) (n := 2) 0 - MvPoly.varMv 1) :=
        MvPoly.totalDegLe_sub (MvPoly.totalDegLe_varMv 0) (MvPoly.totalDegLe_varMv 1)
      have hm := MvPoly.totalDegLe_mul hlin (totalDegLe_sumsetPoly C)
      have h1 : 1 + C.length = C.length + 1 := Nat.add_comm _ _
      rw [h1] at hm
      exact hm
    have hcoeff : MvPoly.coeffMv f (pairIdx t0 t1) ≠ 0 := by
      rw [coeffMv_diff_mul_sumsetPoly_top C t0 t1 hsum]
      if hcase : C.length + 1 ≤ A.length - 1 then
        have ht0_eq : t0 = C.length + 1 := by omega
        have ht1_eq : t1 = 0 := by omega
        have ht0_ne : t0 ≠ 0 := by omega
        simp only [ht0_ne, ht1_eq, ↓reduceIte, CommRing.sub_zero]
        have hsub : t0 - 1 = C.length := by omega
        rw [hsub, choose_self, CommRing.natCast_one]
        exact fun h => Field.zero_ne_one h.symm
      else
        -- Here `t0 = A.length - 1`, `1 ≤ t1 < t0 ≤ C.length < p`!
        have ht0_eq : t0 = A.length - 1 := by omega
        have ht0_ge1 : 1 ≤ t0 := by omega
        have ht0_le_C : t0 ≤ C.length := by omega
        have ht1_ge1 : 1 ≤ t1 := by omega
        have ht1_lt_t0 : t1 < t0 := by omega
        have ht0_ne : t0 ≠ 0 := by omega
        have ht1_ne : t1 ≠ 0 := by omega
        simp only [ht0_ne, ht1_ne, ↓reduceIte]
        intro hdiff0
        -- Multiply by `natCast t1` and use `choose C.length (t0 - 1) * t1 = choose C.length t0 * t0`!
        have hmul0 : ((natCast (choose C.length (t0 - 1)) : ZMod p) - natCast (choose C.length t0)) *
                     natCast t1 = 0 := by
          rw [hdiff0, CommRing.zero_mul]
        have hid : choose C.length (t0 - 1) * t1 = choose C.length t0 * t0 := by
          have := choose_pred_mul C.length t0 ht0_ge1 ht0_le_C
          have hsub : C.length + 1 - t0 = t1 := by omega
          rw [hsub] at this
          exact this
        have hprod_eq :
            ((natCast (choose C.length (t0 - 1)) : ZMod p) - natCast (choose C.length t0)) * natCast t1 =
            natCast (choose C.length t0 * (t0 - t1)) := by
          rw [CommRing.sub_mul, ← CommRing.natCast_mul, ← CommRing.natCast_mul, hid]
          have hsplit : choose C.length t0 * t0 = choose C.length t0 * (t0 - t1) + choose C.length t0 * t1 := by
            rw [← Nat.mul_add]; congr 1; omega
          rw [hsplit, CommRing.natCast_add, CommRing.add_sub_cancel]
        rw [hprod_eq] at hmul0
        have hdvd : p ∣ choose C.length t0 * (t0 - t1) :=
          (ZMod.natCast_eq_zero_iff _).mp hmul0
        rcases prime_dvd_mul hp hdvd with h1 | h2
        · exact not_dvd_choose_of_lt hp ht0_le_C hClt_p h1
        · have hpos : 0 < t0 - t1 := by omega
          have hle_diff : p ≤ t0 - t1 := Nat.le_of_dvd hpos h2
          omega
    let S : Fin 2 → List (ZMod p) := finCons A (finCons A Fin.elim0)
    have hSnd : ∀ i : Fin 2, (S i).Nodup := by
      intro i
      cases i using Fin.cases with
      | zero => exact hA
      | succ j =>
        cases j using Fin.cases with
        | zero => exact hA
        | succ k => exact Fin.elim0 k
    have hSlen : ∀ i : Fin 2, pairIdx t0 t1 i < (S i).length := by
      intro i
      cases i using Fin.cases with
      | zero => exact ht0_lt
      | succ j =>
        cases j using Fin.cases with
        | zero => exact ht1_lt
        | succ k => exact Fin.elim0 k
    obtain ⟨x, hx_mem, hx_ne⟩ := alon_combinatorial_nullstellensatz f (pairIdx t0 t1) hdeg hcoeff S hSnd hSlen
    have hx_eq : x = finCons (x 0) (finCons (x 1) Fin.elim0) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ k => exact Fin.elim0 k
    rw [hx_eq, MvPoly.evalMv_mul, MvPoly.evalMv_sub, MvPoly.evalMv_varMv, MvPoly.evalMv_varMv,
        evalMv_sumsetPoly] at hx_ne
    apply hx_ne
    if hxeq : x 0 = x 1 then
      have h0 : finCons (x 0) (finCons (x 1) Fin.elim0) 0 - finCons (x 0) (finCons (x 1) Fin.elim0) 1 = 0 := by
        show x 0 - x 1 = 0
        rw [hxeq, CommRing.sub_self]
      rw [h0, CommRing.zero_mul]
    else
      have hmemC : x 0 + x 1 ∈ C :=
        mem_restrictedSumset.mpr ⟨x 0, hx_mem 0, x 1, hx_mem 1, Ne.symm hxeq, rfl⟩
      have hmap := List.mem_map_of_mem (f := fun c => x 0 + x 1 - c) hmemC
      rw [CommRing.sub_self] at hmap
      rw [listProd_eq_zero_of_mem hmap, CommRing.mul_zero]

/-- **THEOREM 3 — Erdős–Heilbronn / Dias da Silva–Hamidoune Restricted Sumset Theorem (All Primes `p`):**
For EVERY prime `p` and EVERY finite set `A ⊆ ℤ/pℤ`,
`|{a + b : a, b ∈ A, a ≠ b}| ≥ min p (2|A| - 3)`. -/
theorem erdos_heilbronn_all_p {p : Nat} (hp : IsPrime p)
    (A : List (ZMod p)) (hA : A.Nodup) :
    min p (2 * A.length - 3) ≤ (restrictedSumset A).length := by
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  if hA1 : A.length < 2 then
    have h0 : 2 * A.length - 3 = 0 := by omega
    omega
  else if hle : 2 * A.length - 3 ≤ p then
    have hmain := erdos_heilbronn_main hp hA (by omega) hle
    omega
  else
    -- Here `2 * A.length - 3 > p`, which forces `p ≥ 3` and `p` odd (since `|A| ≤ p` implies `p = 2 → 2|A|-3 ≤ 1 < 2`)!
    have hAle_p : A.length ≤ p := by
      have := length_le_of_subset_nodup hA (fun x _ => ZMod.mem_allElems x)
      rw [ZMod.allElems_length] at this
      exact this
    have hp3 : 3 ≤ p := by omega
    have hp_odd : p % 2 = 1 := by
      if hev : p % 2 = 0 then
        exfalso
        have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero hev
        rcases hp.2 2 hdvd with h1 | h2
        · omega
        · omega
      else omega
    let m := (p + 3) / 2
    have hm_eq : 2 * m - 3 = p := by omega
    have hm_le : m ≤ A.length := by omega
    have hm_ge2 : 2 ≤ m := by omega
    let A' := A.take m
    have hA'_len : A'.length = m := by simp [A', List.length_take]; omega
    have hA'_nd : A'.Nodup := nodup_sublist_of_take hA m
    have hmain := erdos_heilbronn_main hp hA'_nd (by omega) (by omega)
    have hsub : ∀ c ∈ restrictedSumset A', c ∈ restrictedSumset A := by
      intro c hc
      obtain ⟨a, ha, b, hb, hne, rfl⟩ := mem_restrictedSumset.mp hc
      exact mem_restrictedSumset.mpr ⟨a, List.mem_of_mem_take ha, b, List.mem_of_mem_take hb, hne, rfl⟩
    have hlen_le := length_le_of_subset_nodup (restrictedSumset_nodup A') hsub
    omega

end PolyMethod
