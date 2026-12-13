-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import PolyMethod.Nullstellensatz
import PolyMethod.LinearAlgebra

/-!
# Theorems 4 & 5: Dvir's Kakeya Bound (2009) & DKSS Multiplicity Kakeya Bound (2013)

100% constructive, choice-free (`0` Mathlib, `0` `Classical.choice`) formalization of:
- **Interpolation Lemma** (`exists_nonzero_poly_vanishing_mult`): Constructive Gaussian elimination
  producing a nonzero polynomial of degree `≤ d` vanishing to multiplicity `≥ m` on `Kset`.
- **Theorem 4 (`dvir_kakeya_bound_all_n_q`)**: Zeev Dvir's Finite-Field Kakeya Theorem (*JAMS* 2009):
  For ALL `n ≥ 1`, ALL finite fields `F` (`q = card F`), and ALL Kakeya sets `Kset ⊆ F^n`,
  `|Kset| ≥ choose (n + q - 1) n`.
- **Multiplicity Schwartz–Zippel Lemma (`multiplicity_schwartz_zippel`)**: Over ANY field `K`,
  `∑_{a ∈ S^{n+1}} mult(P, a) ≤ d * |S|^n`.
- **Theorem 5A (`dkss_multiplicity_kakeya_binomial`)**: Exact finite-multiplicity DKSS bound:
  `∀ r ≥ 1, choose (n + r * q^2 - 1) n ≤ |Kset| * choose (n + r * (2*q - 1) - 1) n`.
- **Theorem 5B (`dkss_kakeya_sharp_asymptotic_bound`)**: Sharp DKSS 2013 Theorem 11 bound:
  `q ^ (2 * n) ≤ (2 * q - 1) ^ n * |Kset|` (i.e. `|Kset| ≥ (q / (2 - 1/q))^n`).
- **Theorem 5C (`dkss_kakeya_half_pow_bound`)**: Asymptotic `(q/2)^n` bound:
  `q ^ n ≤ 2 ^ n * |Kset|`.
-/

namespace PolyMethod

/-! ## 1. Kakeya Sets and Constructive Multiplicity Interpolation -/

/-- A subset `Kset ⊆ F^n` is a Kakeya set if it contains an affine line in every nonzero direction. -/
def IsKakeya {F : Type u} [FiniteField F] {n : Nat} (Kset : List (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, (∃ i : Fin n, v i ≠ 0) →
    ∃ x : Fin n → F, ∀ t : F, (fun i => x i + t * v i) ∈ Kset

section Interpolation

variable {K : Type u} [Field K] [DecidableEq K]

theorem monomialMv_eq_constMv_mul {n : Nat} (α : Fin n → Nat) (c : K) :
    MvPoly.monomialMv α c = MvPoly.constMv c * MvPoly.monomialMv α 1 := by
  apply MvPoly.ext; intro β
  rw [MvPoly.coeffMv_monomialMv]
  have hmul : ∀ {m : Nat} (r : K) (p : MvPoly K m) (γ : Fin m → Nat),
      MvPoly.coeffMv (MvPoly.constMv r * p) γ = r * MvPoly.coeffMv p γ := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ihm =>
      intro r p γ
      show MvPoly.coeffMv (Poly.coeff (Poly.C (MvPoly.constMv r) * p) (γ 0)) (finTail γ) = _
      rw [Poly.C_mul_eq_smul, Poly.coeff_smul]
      exact ihm r (Poly.coeff p (γ 0)) (finTail γ)
  rw [hmul, MvPoly.coeffMv_monomialMv]
  split
  · rw [CommRing.mul_one]
  · rw [CommRing.mul_zero]

theorem hasseMv_monomialMv_scale {n : Nat} (α β : Fin n → Nat) (c : K) :
    MvPoly.hasseMv α (MvPoly.monomialMv β c) =
    MvPoly.constMv c * MvPoly.hasseMv α (MvPoly.monomialMv β 1) := by
  apply MvPoly.ext; intro γ
  have hmul : ∀ {m : Nat} (r : K) (p : MvPoly K m) (δ : Fin m → Nat),
      MvPoly.coeffMv (MvPoly.constMv r * p) δ = r * MvPoly.coeffMv p δ := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ihm =>
      intro r p δ
      show MvPoly.coeffMv (Poly.coeff (Poly.C (MvPoly.constMv r) * p) (δ 0)) (finTail δ) = _
      rw [Poly.C_mul_eq_smul, Poly.coeff_smul]
      exact ihm r (Poly.coeff p (δ 0)) (finTail δ)
  rw [hmul, MvPoly.coeffMv_hasseMv, MvPoly.coeffMv_hasseMv, MvPoly.coeffMv_monomialMv,
      MvPoly.coeffMv_monomialMv]
  split
  · rw [CommRing.nsmul_mul_right, CommRing.mul_one]
  · rw [CommRing.nsmul_zero_right, CommRing.mul_zero]

/-- **Constructive Multiplicity Interpolation Lemma:**
If `|Kset| * choose (n + m - 1) n < choose (n + d) n` (with `m ≥ 1`), there constructively exists
a nonzero polynomial `P : MvPoly K n` of total degree `≤ d` vanishing to multiplicity `≥ m`
at every point of `Kset`. -/
theorem exists_nonzero_poly_vanishing_mult {n d m : Nat} (hm : 1 ≤ m)
    (Kset : List (Fin n → K))
    (hlt : Kset.length * choose (n + (m - 1)) n < choose (n + d) n) :
    ∃ P : MvPoly K n, P ≠ 0 ∧ MvPoly.TotalDegLe d P ∧
      ∀ a ∈ Kset, MvPoly.VanishesMultMv P a m := by
  let cols := MvPoly.multiIndices n d
  let derivs := MvPoly.multiIndices n (m - 1)
  let rows : List ((Fin n → K) × (Fin n → Nat)) :=
    Kset.flatMap (fun a => derivs.map (fun α => (a, α)))
  have hrows_len : rows.length = Kset.length * choose (n + (m - 1)) n := by
    simp only [rows, List.length_flatMap]
    have hcongr : Kset.map (fun a => (derivs.map (fun α => (a, α))).length) =
                  Kset.map (fun _ => choose (n + (m - 1)) n) := by
      apply List.map_congr_left
      intro _ _
      rw [List.length_map, MvPoly.multiIndices_length]
    rw [hcongr]
    have hsum : ∀ (l : List (Fin n → K)) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
      intro l c
      induction l with
      | nil => simp
      | cons _ xs ih => simp [List.map_cons, List.sum_cons, ih, Nat.succ_mul]; omega
    exact hsum Kset _
  have hcols_len : cols.length = choose (n + d) n := MvPoly.multiIndices_length n d
  have hlt_rc : rows.length < cols.length := by rw [hrows_len, hcols_len]; exact hlt
  let entry : ((Fin n → K) × (Fin n → Nat)) → (Fin n → Nat) → K :=
    fun row β => MvPoly.evalMv row.1 (MvPoly.hasseMv row.2 (MvPoly.monomialMv β 1))
  obtain ⟨c, ⟨β0, hβ0_mem, hβ0_ne⟩, hc_ker⟩ :=
    exists_nonzero_list_ker_of_lt rows cols (MvPoly.multiIndices_nodup n d) hlt_rc entry
  let P : MvPoly K n := listSum (cols.map (fun β => MvPoly.monomialMv β (c β)))
  have hP_deg : MvPoly.TotalDegLe d P := by
    apply MvPoly.totalDegLe_listSum
    intro β hβ
    exact MvPoly.totalDegLe_monomialMv β (c β) ((MvPoly.mem_multiIndices β).mp hβ)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p => MvPoly.coeffMv p β0) h0
    rw [MvPoly.coeffMv_zero, MvPoly.coeffMv_listSum] at hcoeff
    rw [listSum_map_single (MvPoly.multiIndices_nodup n d) hβ0_mem] at hcoeff
    · simp only [MvPoly.coeffMv_monomialMv, ↓reduceIte] at hcoeff
      exact hβ0_ne hcoeff
    · intro β _ hne
      simp [MvPoly.coeffMv_monomialMv, hne]
  have hP_vanish : ∀ a ∈ Kset, MvPoly.VanishesMultMv P a m := by
    intro a ha α hα
    have hα_mem : α ∈ derivs := (MvPoly.mem_multiIndices α).mpr (by omega)
    have hrow_mem : (a, α) ∈ rows := by
      simp only [rows, List.mem_flatMap, List.mem_map]
      exact ⟨a, ha, α, hα_mem, rfl⟩
    rw [MvPoly.hasseMv_listSum, MvPoly.evalMv_listSum]
    have hcongr : cols.map (fun β => MvPoly.evalMv a (MvPoly.hasseMv α (MvPoly.monomialMv β (c β)))) =
                  cols.map (fun β => entry (a, α) β * c β) := by
      apply List.map_congr_left
      intro β _
      rw [hasseMv_monomialMv_scale, MvPoly.evalMv_mul, MvPoly.evalMv_constMv, CommRing.mul_comm]
    rw [hcongr]
    exact hc_ker (a, α) hrow_mem
  exact ⟨P, hP_ne, hP_deg, hP_vanish⟩

end Interpolation

/-! ## 2. THEOREM 4 — Zeev Dvir's Finite-Field Kakeya Theorem (*JAMS* 2009) -/

/-- **THEOREM 4 — Zeev Dvir's Finite-Field Kakeya Bound (*JAMS* 2009):**
For ALL dimensions `n ≥ 1`, ALL finite fields `F` (of size `q := FiniteField.card F`),
and ALL Kakeya sets `Kset ⊆ F^n`,
`|Kset| ≥ choose (n + q - 1) n`. -/
theorem dvir_kakeya_bound_all_n_q {F : Type u} [FiniteField F] [DecidableEq F]
    {n : Nat} (hn : 1 ≤ n) (Kset : List (Fin n → F)) (hK : IsKakeya Kset) :
    choose (n + FiniteField.card F - 1) n ≤ Kset.length := by
  let q := FiniteField.card F
  have hq2 : 2 ≤ q := FiniteField.two_le_card F
  if hgoal : choose (n + q - 1) n ≤ Kset.length then
    exact hgoal
  else
    exfalso
    have hlt : Kset.length * choose (n + (1 - 1)) n < choose (n + (q - 1)) n := by
      have h1 : n + (1 - 1) = n := by omega
      have h2 : n + (q - 1) = n + q - 1 := by omega
      rw [h1, choose_self, Nat.mul_one, h2]
      omega
    obtain ⟨P, hP_ne, hP_deg, hP_vanish⟩ :=
      exists_nonzero_poly_vanishing_mult (m := 1) (d := q - 1) (Nat.le_refl 1) Kset hlt
    obtain ⟨hdp_le, hdp_deg, ⟨α0, hα0_sum, hα0_ne⟩⟩ := MvPoly.exactDegBound_spec P hP_deg hP_ne
    let dp := MvPoly.exactDegBound (q - 1) P
    -- First show `Kset` is nonempty (using direction `e_0` since `n ≥ 1`), hence `dp ≥ 1`.
    let e0 : Fin n → F := fun i => if i.val = 0 then 1 else 0
    have he0_ne : ∃ i : Fin n, e0 i ≠ 0 :=
      ⟨⟨0, hn⟩, by simp only [e0, ↓reduceIte]; exact fun h => Field.zero_ne_one h.symm⟩
    obtain ⟨x0, hx0⟩ := hK e0 he0_ne
    have hdp_ge1 : 1 ≤ dp := by
      if h0 : dp = 0 then
        exfalso
        have hP_const : P = MvPoly.constMv (MvPoly.coeffMv P α0) := by
          have := MvPoly.hasseMv_top_eq_const hdp_deg hα0_sum
          have hα0_zero : α0 = (fun _ => 0) :=
            funext ((sumFinNat_eq_zero_iff α0).mp (by omega))
          rw [hα0_zero, MvPoly.hasseMv_zero_idx] at this
          rw [← hα0_zero] at this
          exact this
        have hsz : sumFinNat (fun _ : Fin n => 0) = 0 := (sumFinNat_eq_zero_iff _).mpr (fun _ => rfl)
        have hv0 := hP_vanish (fun i => x0 i + 0 * e0 i) (hx0 0) (fun _ => 0) (by rw [hsz]; omega)
        rw [MvPoly.hasseMv_zero_idx, hP_const, MvPoly.evalMv_constMv] at hv0
        exact hα0_ne hv0
      else omega
    -- Consider the top homogeneous part `Ptop := homogPart dp P`.
    let Ptop : MvPoly F n := MvPoly.homogPart dp P
    have hPtop_deg : MvPoly.TotalDegLe (sumFinNat α0) Ptop := by
      rw [hα0_sum]; exact MvPoly.totalDegLe_homogPart dp P
    have hPtop_coeff : MvPoly.coeffMv Ptop α0 ≠ 0 := by
      change MvPoly.coeffMv (MvPoly.homogPart (MvPoly.exactDegBound (q - 1) P) P) α0 ≠ 0
      rw [MvPoly.coeffMv_homogPart]; simp [hα0_sum, hα0_ne]
    -- Show `Ptop` vanishes on ALL of `F^n`!
    have hPtop_vanish : ∀ v : Fin n → F, MvPoly.evalMv v Ptop = 0 := by
      intro v
      if hv0 : ∀ i ∈ finList n, v i = 0 then
        have hv_eq : v = (fun _ => 0) := funext (fun i => hv0 i (mem_finList i))
        rw [hv_eq]
        exact MvPoly.evalMv_homogPart_zero hdp_ge1 P
      else
        obtain ⟨i0, _, hi0⟩ := exists_of_not_forall_mem hv0
        obtain ⟨xv, hxv⟩ := hK v ⟨i0, hi0⟩
        let Q : Poly F := MvPoly.restrictLine xv v P
        have hQ_len : Q.coeffs.length ≤ (FiniteField.elems (F := F)).length := by
          have hl : Q.coeffs.length ≤ dp + 1 := MvPoly.length_restrictLine_le xv v hdp_deg
          change Q.coeffs.length ≤ FiniteField.card F
          omega
        have hQ_vanish : ∀ t ∈ (FiniteField.elems (F := F)), Poly.eval t Q = 0 := by
          intro t _
          rw [MvPoly.eval_restrictLine]
          have hmem := hxv t
          have hsz : sumFinNat (fun _ : Fin n => 0) = 0 := (sumFinNat_eq_zero_iff _).mpr (fun _ => rfl)
          have hv1 := hP_vanish _ hmem (fun _ => 0) (by rw [hsz]; omega)
          rw [MvPoly.hasseMv_zero_idx] at hv1
          exact hv1
        have hQ0 : Q = 0 := Poly.eq_zero_of_vanishes_on_nodup FiniteField.nodup hQ_len hQ_vanish
        rw [← MvPoly.coeff_restrictLine_top xv v hdp_deg]
        change Q.coeff dp = 0
        rw [hQ0, Poly.coeff_zero]
    -- Apply Theorem 1 (`alon_combinatorial_nullstellensatz`) on `S_i = FiniteField.elems`!
    have hlen_S : ∀ i : Fin n, α0 i < (FiniteField.elems (F := F)).length := by
      intro i
      have hle := le_sumFinNat α0 i
      change α0 i < q
      omega
    obtain ⟨v, _, hv_ne⟩ := alon_combinatorial_nullstellensatz Ptop α0 hPtop_deg hPtop_coeff
      (fun _ => FiniteField.elems) (fun _ => FiniteField.nodup) hlen_S
    exact hv_ne (hPtop_vanish v)

/-! ## 3. Multiplicity Schwartz–Zippel Lemma (All Dimensions, All Fields) -/

section MultSchwartzZippel

variable {K : Type u} [Field K] [DecidableEq K]

def hasNonzeroHasseAt {n : Nat} (P : MvPoly K n) (a : Fin n → K) (j : Nat) : Bool :=
  (MvPoly.multiIndices n j).any
    (fun α => decide (sumFinNat α = j ∧ MvPoly.evalMv a (MvPoly.hasseMv α P) ≠ 0))

def exactMultFrom {n : Nat} (P : MvPoly K n) (a : Fin n → K) : Nat → Nat → Nat
  | 0, cur => cur
  | fuel + 1, cur =>
    if hasNonzeroHasseAt P a cur then cur else exactMultFrom P a fuel (cur + 1)

def exactMult {n : Nat} (d : Nat) (P : MvPoly K n) (a : Fin n → K) : Nat :=
  exactMultFrom P a (d + 1) 0

theorem hasNonzeroHasseAt_eq_true_iff {n : Nat} (P : MvPoly K n) (a : Fin n → K) (j : Nat) :
    hasNonzeroHasseAt P a j = true ↔
    ∃ α : Fin n → Nat, sumFinNat α = j ∧ MvPoly.evalMv a (MvPoly.hasseMv α P) ≠ 0 := by
  simp only [hasNonzeroHasseAt, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨α, _, h1, h2⟩; exact ⟨α, h1, h2⟩
  · rintro ⟨α, h1, h2⟩; exact ⟨α, (MvPoly.mem_multiIndices α).mpr (by omega), h1, h2⟩

theorem exactMult_spec {n d : Nat} (P : MvPoly K n) (hdeg : MvPoly.TotalDegLe d P)
    (hne : P ≠ 0) (a : Fin n → K) :
    let s := exactMult d P a
    MvPoly.VanishesMultMv P a s ∧
    ∃ α : Fin n → Nat, sumFinNat α = s ∧ MvPoly.evalMv a (MvPoly.hasseMv α P) ≠ 0 := by
  obtain ⟨hdp_le, hdp_deg, ⟨α0, hα0_sum, hα0_ne⟩⟩ := MvPoly.exactDegBound_spec P hdeg hne
  have hex_top : hasNonzeroHasseAt P a (MvPoly.exactDegBound d P) = true := by
    rw [hasNonzeroHasseAt_eq_true_iff]
    refine ⟨α0, hα0_sum, ?_⟩
    rw [MvPoly.hasseMv_top_eq_const hdp_deg hα0_sum, MvPoly.evalMv_constMv]
    exact hα0_ne
  have haux : ∀ (fuel cur : Nat),
      (∀ j < cur, hasNonzeroHasseAt P a j = false) →
      (∃ j, cur ≤ j ∧ j < cur + fuel ∧ hasNonzeroHasseAt P a j = true) →
      let s := exactMultFrom P a fuel cur
      (∀ j < s, hasNonzeroHasseAt P a j = false) ∧ hasNonzeroHasseAt P a s = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur _ ⟨j, h1, h2, _⟩; omega
    | succ fuel ih =>
      intro cur hbelow hex
      simp only [exactMultFrom]
      cases hcur : hasNonzeroHasseAt P a cur with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hbelow, hcur⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply ih (cur + 1)
        · intro j hj
          if hjc : j = cur then subst hjc; exact hcur
          else exact hbelow j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjc)
        · obtain ⟨j, hj1, hj2, hjt⟩ := hex
          have hne_j : j ≠ cur := by intro heq; subst heq; rw [hcur] at hjt; cases hjt
          exact ⟨j, Nat.lt_of_le_of_ne hj1 (Ne.symm hne_j),
                 by rw [Nat.add_right_comm]; exact hj2, hjt⟩
  have ⟨hbelow, htrue⟩ := haux (d + 1) 0 (fun _ h => absurd h (Nat.not_lt_zero _))
    ⟨MvPoly.exactDegBound d P, Nat.zero_le _, by omega, hex_top⟩
  refine ⟨?_, (hasNonzeroHasseAt_eq_true_iff P a _).mp htrue⟩
  intro α hα
  if hev : MvPoly.evalMv a (MvPoly.hasseMv α P) = 0 then exact hev
  else
    exfalso
    have ht : hasNonzeroHasseAt P a (sumFinNat α) = true :=
      (hasNonzeroHasseAt_eq_true_iff P a _).mpr ⟨α, rfl, hev⟩
    have hf := hbelow (sumFinNat α) hα
    rw [hf] at ht; cases ht

theorem nat_list_sum_flatMap {l : List α} (g : α → List β) (f : β → Nat) :
    ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, List.sum_cons, ih]

theorem nat_list_sum_swap {l1 : List α} {l2 : List β} (f : α → β → Nat) :
    (l1.map (fun x => (l2.map (fun y => f x y)).sum)).sum =
    (l2.map (fun y => (l1.map (fun x => f x y)).sum)).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    induction l2 with
    | nil => rfl
    | cons _ ys ih2 => simp [List.map_cons, List.sum_cons, ih2]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hadd : ∀ (l : List β) (g1 g2 : β → Nat),
        (l.map g1).sum + (l.map g2).sum = (l.map (fun y => g1 y + g2 y)).sum := by
      intro l g1 g2
      induction l with
      | nil => rfl
      | cons y ys ihl => simp [List.map_cons, List.sum_cons]; omega
    exact hadd l2 (fun y => f x y) (fun y => (xs.map (fun a => f a y)).sum)

theorem nat_list_sum_le_of_forall {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem nat_list_sum_const {l : List α} (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp [List.map_cons, List.sum_cons, ih, Nat.succ_mul]; omega

theorem nat_list_sum_add {l : List α} (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; omega

theorem nat_list_sum_mul_left {l : List α} (c : Nat) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- **Multiplicity Schwartz–Zippel Lemma (Dvir–Kopparty–Saraf–Sudan, Lemma 8):**
Over ANY field `K`, for ANY `n : Nat`, ANY nonzero polynomial `P : MvPoly K (n + 1)`
of total degree `≤ d`, ANY list `S : List K` of distinct elements, and ANY multiplicity
assignment `m : (Fin (n + 1) → K) → Nat` such that `P` vanishes to multiplicity `≥ m a`
at every `a ∈ S^{n+1}`, we have:
`∑_{a ∈ S^{n+1}} m(a) ≤ d * |S|^n`. -/
theorem multiplicity_schwartz_zippel :
    ∀ {n d : Nat} (P : MvPoly K (n + 1)),
      P ≠ 0 → MvPoly.TotalDegLe d P →
      ∀ (S : List K), S.Nodup →
      ∀ (m : (Fin (n + 1) → K) → Nat),
      (∀ a ∈ MvPoly.cubeFin (n + 1) S, MvPoly.VanishesMultMv P a (m a)) →
      ((MvPoly.cubeFin (n + 1) S).map m).sum ≤ d * S.length ^ n := by
  intro n
  induction n with
  | zero =>
    intro d P hne hdeg S hnd m hv
    -- Here `MvPoly K 1 = Poly K`, and `cubeFin 1 S = S.map (fun b => finCons b Fin.elim0)`.
    have hcube : MvPoly.cubeFin 1 S = S.map (fun b => finCons b Fin.elim0) := by
      clear hnd hv
      simp only [MvPoly.cubeFin, MvPoly.gridFin]
      induction S with
      | nil => rfl
      | cons b bs ih =>
        rw [List.flatMap_cons, List.map_singleton, List.singleton_append, List.map_cons]
        congr 1
    rw [hcube, List.map_map, Nat.pow_zero, Nat.mul_one]
    have hvm1 : ∀ b ∈ S, Poly.VanishesMult1 P b (m (finCons b Fin.elim0)) := by
      intro b hb k hk
      have hmem : finCons b Fin.elim0 ∈ MvPoly.cubeFin 1 S :=
        (MvPoly.mem_cubeFin _).mpr (fun i => by
          cases i using Fin.cases with
          | zero => exact hb
          | succ j => exact Fin.elim0 j)
      have hv_k := hv (finCons b Fin.elim0) hmem (finCons k Fin.elim0) (by simp [sumFinNat_succ, sumFinNat_zero, hk])
      -- `evalMv (finCons b Fin.elim0) (hasseMv (finCons k Fin.elim0) P)` is `Poly.eval b (Poly.hasseDeriv k P)`!
      have heq_id : Poly.map (fun x : K => x) (Poly.hasseDeriv k P) = Poly.hasseDeriv k P := by
        apply Poly.ext; intro i; rw [Poly.coeff_map rfl]
      have heq_ev : MvPoly.evalMv (finCons b Fin.elim0) (MvPoly.hasseMv (finCons k Fin.elim0) P) =
                    Poly.eval b (Poly.hasseDeriv k P) := by
        show Poly.eval b (Poly.map (fun x : K => x) (Poly.map (fun x : K => x) (Poly.hasseDeriv k P))) = _
        rw [heq_id, heq_id]
      rw [← heq_ev]
      exact hv_k
    have hbound := Poly.sum_mult1_le_natDegree hne hnd (fun b => m (finCons b Fin.elim0)) hvm1
    have hdeg_P : P.natDegree ≤ d := by
      have hlen := MvPoly.length_le_of_totalDegLe hdeg
      unfold Poly.natDegree
      omega
    exact Nat.le_trans hbound hdeg_P
  | succ n ih =>
    intro d P hne hdeg S hnd m hv
    -- Let `k := P.coeffs.length - 1`, `Pk := Poly.coeff P k : MvPoly K (n + 1)`.
    let k := P.coeffs.length - 1
    let Pk : MvPoly K (n + 1) := Poly.coeff P k
    have hPk_ne : Pk ≠ 0 := Poly.coeff_last_ne_zero hne
    have ⟨hk_le_fn, hPk_deg⟩ := MvPoly.totalDegLe_succ_coeff hdeg k
    have hk_le : k ≤ d := hk_le_fn hPk_ne
    -- Define `s a' := exactMult (d - k) Pk a'` for `a' : Fin (n + 1) → K`.
    let s : (Fin (n + 1) → K) → Nat := fun a' => exactMult (d - k) Pk a'
    -- For each `a' ∈ cubeFin (n + 1) S`, bound `∑_{b ∈ S} m (finCons b a') ≤ S.length * s a' + k`.
    have hfiber : ∀ a' ∈ MvPoly.cubeFin (n + 1) S,
        (S.map (fun b => m (finCons b a'))).sum ≤ S.length * s a' + k := by
      intro a' ha'
      obtain ⟨_, ⟨α', hα'_sum, hα'_ne⟩⟩ := exactMult_spec Pk hPk_deg hPk_ne a'
      let φ : MvPoly K (n + 1) → K := fun q => MvPoly.evalMv a' (MvPoly.hasseMv α' q)
      have hφ0 : φ 0 = 0 := by simp [φ, MvPoly.hasseMv_zero_poly, MvPoly.evalMv_zero]
      have hφadd : ∀ q1 q2, φ (q1 + q2) = φ q1 + φ q2 := by
        intro q1 q2
        show MvPoly.evalMv a' (MvPoly.hasseMv α' (q1 + q2)) = _
        rw [MvPoly.hasseMv_add, MvPoly.evalMv_add]
      let Q : Poly K := Poly.map φ P
      have hQ_coeff_k : Q.coeff k = φ Pk := Poly.coeff_map hφ0 P k
      have hQ_ne : Q ≠ 0 := by
        intro hQ0
        rw [hQ0, Poly.coeff_zero] at hQ_coeff_k
        exact hα'_ne hQ_coeff_k.symm
      have hQ_deg : Q.natDegree ≤ k := by
        have hlen : Q.coeffs.length ≤ P.coeffs.length := Poly.length_map_le φ P
        unfold Poly.natDegree
        change Q.coeffs.length - 1 ≤ P.coeffs.length - 1
        omega
      have hQ_vm : ∀ b ∈ S, Poly.VanishesMult1 Q b (m (finCons b a') - s a') := by
        intro b hb j hj
        have hhd : Poly.hasseDeriv j Q = Poly.map φ (Poly.hasseDeriv j P) :=
          (Poly.hasseDeriv_map hφ0 hφadd j P).symm
        rw [hhd]
        have hmap_comp : Poly.map φ (Poly.hasseDeriv j P) =
            Poly.map (MvPoly.evalMv a') (Poly.map (MvPoly.hasseMv α') (Poly.hasseDeriv j P)) := by
          apply Poly.ext; intro i
          rw [Poly.coeff_map hφ0, Poly.coeff_map (MvPoly.evalMv_zero a'),
              Poly.coeff_map (MvPoly.hasseMv_zero_poly α')]
        rw [hmap_comp]
        have hmem_full : finCons b a' ∈ MvPoly.cubeFin (n + 2) S := by
          rw [MvPoly.mem_cubeFin]
          intro i
          cases i using Fin.cases with
          | zero => exact hb
          | succ r => exact (MvPoly.mem_cubeFin a').mp ha' r
        have hsum_lt : sumFinNat (finCons j α') < m (finCons b a') := by
          rw [sumFinNat_succ, finCons_zero, finTail_finCons, hα'_sum]
          change j + s a' < m (finCons b a')
          omega
        exact hv (finCons b a') hmem_full (finCons j α') hsum_lt
      have h1d := Poly.sum_mult1_le_natDegree hQ_ne hnd (fun b => m (finCons b a') - s a') hQ_vm
      have hle_sum : (S.map (fun b => m (finCons b a'))).sum ≤
                     (S.map (fun b => s a' + (m (finCons b a') - s a'))).sum :=
        nat_list_sum_le_of_forall (fun b _ => by omega)
      rw [nat_list_sum_add, nat_list_sum_const] at hle_sum
      omega
    -- Rewrite the sum over `cubeFin (n + 2) S` as a double sum over `a' ∈ cubeFin (n + 1) S` and `b ∈ S`.
    have hsplit : ((MvPoly.cubeFin (n + 2) S).map m).sum =
        ((MvPoly.cubeFin (n + 1) S).map (fun a' => (S.map (fun b => m (finCons b a'))).sum)).sum := by
      show (((S.flatMap (fun b => (MvPoly.cubeFin (n + 1) S).map (finCons b)))).map m).sum = _
      rw [nat_list_sum_flatMap]
      have hcongr : S.map (fun b => (((MvPoly.cubeFin (n + 1) S).map (finCons b)).map m).sum) =
                    S.map (fun b => ((MvPoly.cubeFin (n + 1) S).map (fun a' => m (finCons b a'))).sum) := by
        apply List.map_congr_left
        intro b _
        rw [List.map_map]
        rfl
      rw [hcongr]
      exact nat_list_sum_swap (fun b a' => m (finCons b a'))
    rw [hsplit]
    have hsum_le : ((MvPoly.cubeFin (n + 1) S).map (fun a' => (S.map (fun b => m (finCons b a'))).sum)).sum ≤
                   ((MvPoly.cubeFin (n + 1) S).map (fun a' => S.length * s a' + k)).sum :=
      nat_list_sum_le_of_forall hfiber
    rw [nat_list_sum_add, nat_list_sum_mul_left, nat_list_sum_const, MvPoly.cubeFin_length] at hsum_le
    -- Apply IH to `Pk` (`TotalDegLe (d - k) Pk`, `VanishesMultMv Pk a' (s a')`)!
    have hPk_van : ∀ a' ∈ MvPoly.cubeFin (n + 1) S, MvPoly.VanishesMultMv Pk a' (s a') :=
      fun a' _ => (exactMult_spec Pk hPk_deg hPk_ne a').1
    have hih := ih Pk hPk_ne hPk_deg S hnd s hPk_van
    calc ((MvPoly.cubeFin (n + 1) S).map (fun a' => (S.map (fun b => m (finCons b a'))).sum)).sum
        ≤ S.length * ((MvPoly.cubeFin (n + 1) S).map s).sum + S.length ^ (n + 1) * k := hsum_le
      _ ≤ S.length * ((d - k) * S.length ^ n) + S.length ^ (n + 1) * k :=
            Nat.add_le_add_right (Nat.mul_le_mul_left S.length hih) _
      _ = (d - k) * S.length ^ (n + 1) + k * S.length ^ (n + 1) := by
            rw [Nat.pow_succ]
            have t1 : S.length * ((d - k) * S.length ^ n) = (d - k) * (S.length ^ n * S.length) := by ac_rfl
            have t2 : (S.length ^ n * S.length) * k = k * (S.length ^ n * S.length) := Nat.mul_comm _ _
            rw [t1, t2]
      _ = d * S.length ^ (n + 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hk_le]

/-- Corollary: If `P : MvPoly K n` (`n ≥ 1`) has `TotalDegLe d P`, `d < ℓ * |S|`,
and `P` vanishes to multiplicity `≥ ℓ` at every point of `S^n`, then `P = 0`. -/
theorem eq_zero_of_vanishesMultMv_cube {n d ℓ : Nat} (hn : 1 ≤ n)
    (P : MvPoly K n) (hdeg : MvPoly.TotalDegLe d P)
    (S : List K) (hnd : S.Nodup) (hSne : S ≠ [])
    (hlt : d < ℓ * S.length)
    (hv : ∀ a ∈ MvPoly.cubeFin n S, MvPoly.VanishesMultMv P a ℓ) : P = 0 := by
  cases n with
  | zero => omega
  | succ n' =>
    if hP : P = 0 then exact hP
    else
      exfalso
      have hbound := multiplicity_schwartz_zippel P hP hdeg S hnd (fun _ => ℓ) hv
      rw [nat_list_sum_const, MvPoly.cubeFin_length] at hbound
      have hSpos : 0 < S.length := list_length_pos_of_ne_nil hSne
      have hpow_pos : 0 < S.length ^ n' := Nat.pow_pos hSpos
      have hLHS : S.length ^ (n' + 1) * ℓ = (ℓ * S.length) * S.length ^ n' := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hLHS] at hbound
      have hstrict : d * S.length ^ n' < (ℓ * S.length) * S.length ^ n' :=
        Nat.mul_lt_mul_of_pos_right hlt hpow_pos
      omega

end MultSchwartzZippel

/-! ## 4. THEOREM 5 — Dvir–Kopparty–Saraf–Sudan Multiplicity Kakeya Bounds (2013) -/

/-- **THEOREM 5 (Master Parametric DKSS Multiplicity Kakeya Theorem):**
For ALL dimensions `n ≥ 1`, ALL finite fields `F` (`q = card F`), ALL Kakeya sets `Kset ⊆ F^n`,
and ALL multiplicity parameters `m ≥ 1, ℓ ≥ 1, d ≥ 1` satisfying:
- `ℓ ≤ m`,
- `d < ℓ * q`, and
- `∀ j < ℓ, d - j < (m - j) * q`,
we have `choose (n + d) n ≤ |Kset| * choose (n + m - 1) n`. -/
theorem dkss_multiplicity_kakeya_general {F : Type u} [FiniteField F] [DecidableEq F]
    {n m ℓ d : Nat} (hn : 1 ≤ n) (hm : 1 ≤ m) (hℓm : ℓ ≤ m)
    (Kset : List (Fin n → F)) (hK : IsKakeya Kset)
    (hd_top : d < ℓ * FiniteField.card F)
    (hd_line : ∀ j < ℓ, d - j < (m - j) * FiniteField.card F) :
    choose (n + d) n ≤ Kset.length * choose (n + (m - 1)) n := by
  let q := FiniteField.card F
  have hq2 : 2 ≤ q := FiniteField.two_le_card F
  if hgoal : choose (n + d) n ≤ Kset.length * choose (n + (m - 1)) n then
    exact hgoal
  else
    exfalso
    obtain ⟨P, hP_ne, hP_deg, hP_vanish⟩ :=
      exists_nonzero_poly_vanishing_mult (d := d) hm Kset (by omega)
    obtain ⟨hdp_le, hdp_deg, ⟨α0, hα0_sum, hα0_ne⟩⟩ := MvPoly.exactDegBound_spec P hP_deg hP_ne
    let dp := MvPoly.exactDegBound d P
    -- First prove `m ≤ dp`: pick any point `a0 ∈ Kset`; `D^(α0) P = constMv (coeffMv P α0) ≠ 0`.
    let e0 : Fin n → F := fun i => if i.val = 0 then 1 else 0
    have he0_ne : ∃ i : Fin n, e0 i ≠ 0 :=
      ⟨⟨0, hn⟩, by simp only [e0, ↓reduceIte]; exact fun h => Field.zero_ne_one h.symm⟩
    obtain ⟨x0, hx0⟩ := hK e0 he0_ne
    have hm_le_dp : m ≤ dp := by
      if hlt_m : dp < m then
        exfalso
        have hv0 := hP_vanish (fun i => x0 i + 0 * e0 i) (hx0 0) α0 (by omega)
        rw [MvPoly.hasseMv_top_eq_const hdp_deg hα0_sum, MvPoly.evalMv_constMv] at hv0
        exact hα0_ne hv0
      else omega
    -- Let `Ptop := homogPart dp P` (nonzero of total degree `≤ dp ≤ d`).
    let Ptop : MvPoly F n := MvPoly.homogPart dp P
    have hPtop_deg : MvPoly.TotalDegLe dp Ptop := MvPoly.totalDegLe_homogPart dp P
    have hPtop_ne : Ptop ≠ 0 := by
      intro h0
      have hc := congrArg (fun p => MvPoly.coeffMv p α0) h0
      rw [MvPoly.coeffMv_zero] at hc
      change MvPoly.coeffMv (MvPoly.homogPart (MvPoly.exactDegBound d P) P) α0 = 0 at hc
      rw [MvPoly.coeffMv_homogPart] at hc
      simp only [hα0_sum, ↓reduceIte] at hc
      exact hα0_ne hc
    -- Prove `Ptop` vanishes to multiplicity `≥ ℓ` at EVERY point `v ∈ F^n`!
    have hPtop_vanish : ∀ v ∈ MvPoly.cubeFin n (FiniteField.elems (F := F)),
        MvPoly.VanishesMultMv Ptop v ℓ := by
      intro v _ β hβ
      have hβ_le_dp : sumFinNat β ≤ dp := by omega
      rw [← MvPoly.homogPart_hasseMv β hβ_le_dp P]
      if hv0 : ∀ i ∈ finList n, v i = 0 then
        have hv_eq : v = (fun _ => 0) := funext (fun i => hv0 i (mem_finList i))
        rw [hv_eq]
        exact MvPoly.evalMv_homogPart_zero (by omega) (MvPoly.hasseMv β P)
      else
        obtain ⟨i0, _, hi0⟩ := exists_of_not_forall_mem hv0
        obtain ⟨xv, hxv⟩ := hK v ⟨i0, hi0⟩
        let Pβ : MvPoly F n := MvPoly.hasseMv β P
        have hPβ_deg : MvPoly.TotalDegLe (dp - sumFinNat β) Pβ :=
          MvPoly.totalDegLe_hasseMv β hdp_deg
        let Qβ : Poly F := MvPoly.restrictLine xv v Pβ
        have hQβ_len : Qβ.coeffs.length ≤ (m - sumFinNat β) * (FiniteField.elems (F := F)).length := by
          have hl : Qβ.coeffs.length ≤ dp - sumFinNat β + 1 := MvPoly.length_restrictLine_le xv v hPβ_deg
          have hdl := hd_line (sumFinNat β) hβ
          change Qβ.coeffs.length ≤ (m - sumFinNat β) * FiniteField.card F
          omega
        have hQβ_vm : ∀ t ∈ (FiniteField.elems (F := F)),
            Poly.VanishesMult1 Qβ t (m - sumFinNat β) := by
          intro t _
          exact MvPoly.vanishesMult1_restrictLine
            (MvPoly.vanishesMultMv_hasseMv (hP_vanish _ (hxv t)) β)
        have hQβ0 : Qβ = 0 :=
          Poly.eq_zero_of_vanishesMult1_on_nodup FiniteField.nodup hQβ_len hQβ_vm
        rw [← MvPoly.coeff_restrictLine_top xv v hPβ_deg]
        change Qβ.coeff (dp - sumFinNat β) = 0
        rw [hQβ0, Poly.coeff_zero]
    -- Apply Multiplicity Schwartz–Zippel to `Ptop` on `F^n`!
    have hSne : (FiniteField.elems (F := F)) ≠ [] := by
      intro hnil
      have h0 : FiniteField.card F = 0 := by unfold FiniteField.card; rw [hnil]; rfl
      omega
    have hPtop0 := eq_zero_of_vanishesMultMv_cube hn Ptop hPtop_deg
      FiniteField.elems FiniteField.nodup hSne (by change dp < ℓ * FiniteField.card F; omega) hPtop_vanish
    exact hPtop_ne hPtop0

/-- **THEOREM 5A (Exact Finite-Multiplicity DKSS Binomial Bound — *SIAM J. Discrete Math.* 2013):**
For ALL `n ≥ 1`, ALL finite fields `F` (`q = card F`), ALL `r ≥ 1`, and ALL Kakeya sets `Kset ⊆ F^n`:
`choose (n + r * q^2 - 1) n ≤ |Kset| * choose (n + r * (2 * q - 1) - 1) n`. -/
theorem dkss_multiplicity_kakeya_binomial {F : Type u} [FiniteField F] [DecidableEq F]
    {n r : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r) (Kset : List (Fin n → F)) (hK : IsKakeya Kset) :
    choose (n + r * FiniteField.card F * FiniteField.card F - 1) n ≤
    Kset.length * choose (n + r * (2 * FiniteField.card F - 1) - 1) n := by
  let q := FiniteField.card F
  have hq2 : 2 ≤ q := FiniteField.two_le_card F
  let ℓ := r * q
  let m := r * (2 * q - 1)
  let d := r * q * q - 1
  have hm1 : 1 ≤ m := by
    have : 1 ≤ 2 * q - 1 := by omega
    exact Nat.mul_pos hr (by omega)
  have hℓm : ℓ ≤ m := Nat.mul_le_mul_left r (by omega)
  have hd_top : d < ℓ * q := by
    have hpos : 0 < r * q * q := Nat.mul_pos (Nat.mul_pos hr (by omega)) (by omega)
    have hmul : ℓ * q = r * q * q := rfl
    omega
  have hd_line : ∀ j < ℓ, d - j < (m - j) * q := by
    intro j hj
    have hm_q : m * q = 2 * r * q * q - r * q := by
      have h1 : m * q = r * ((2 * q - 1) * q) := Nat.mul_assoc r (2 * q - 1) q
      have h2 : (2 * q - 1) * q = 2 * q * q - q := by
        rw [Nat.sub_mul, Nat.one_mul]
      have h3 : r * (2 * q * q - q) = r * (2 * q * q) - r * q := Nat.mul_sub_left_distrib r _ _
      have h4 : r * (2 * q * q) = 2 * r * q * q := by ac_rfl
      rw [h1, h2, h3, h4]
    have hmq_ge : r * q ≤ 2 * r * q * q := by
      have : r * q * 1 ≤ r * q * (2 * q) := Nat.mul_le_mul_left (r * q) (by omega)
      have h1 : r * q * (2 * q) = 2 * r * q * q := by ac_rfl
      omega
    have hj_le_m : j ≤ m := by omega
    have hLHS : (m - j) * q = m * q - j * q := Nat.sub_mul m j q
    have hbound_j : j * (q - 1) ≤ (r * q - 1) * (q - 1) :=
      Nat.mul_le_mul_right (q - 1) (by omega)
    have hprod_expand : (r * q - 1) * (q - 1) + (r * q + q - 1) = r * q * q := by
      have hrq1 : 1 ≤ r * q := Nat.mul_pos hr (by omega)
      have h1 : (r * q - 1) * (q - 1) + (r * q - 1) = (r * q - 1) * q := by
        have := Nat.mul_sub_left_distrib (r * q - 1) q 1
        rw [Nat.mul_one] at this
        have hle : r * q - 1 ≤ (r * q - 1) * q := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have h2 : (r * q - 1) * q + q = r * q * q := by
        rw [Nat.sub_mul, Nat.one_mul]
        have hle : q ≤ r * q * q := by
          have : 1 * q ≤ (r * q) * q := Nat.mul_le_mul_right q hrq1
          omega
        omega
      omega
    have hjq : j * q = j * (q - 1) + j := by
      have : j * (q - 1) + j * 1 = j * ((q - 1) + 1) := (Nat.mul_add j (q - 1) 1).symm
      rw [Nat.mul_one] at this
      have hq1 : (q - 1) + 1 = q := by omega
      rw [hq1] at this
      exact this.symm
    have hjq_le : j * q ≤ m * q := Nat.mul_le_mul_right q hj_le_m
    have hrqq_pos : 1 ≤ r * q * q := Nat.mul_pos (Nat.mul_pos hr (by omega)) (by omega)
    have h2rqq : 2 * r * q * q = r * q * q + r * q * q := by
      have : 2 * (r * q * q) = r * q * q + r * q * q := Nat.two_mul _
      have ha : 2 * r * q * q = 2 * (r * q * q) := by ac_rfl
      rw [ha, this]
    omega
  have hgen := dkss_multiplicity_kakeya_general hn hm1 hℓm Kset hK hd_top hd_line
  have heq1 : n + d = n + r * q * q - 1 := by
    have : 1 ≤ r * q * q := Nat.mul_pos (Nat.mul_pos hr (by omega)) (by omega)
    omega
  have heq2 : n + (m - 1) = n + r * (2 * q - 1) - 1 := by omega
  rw [heq1, heq2] at hgen
  exact hgen

/-- Simple DKSS family (`ℓ = r, m = 2*r - 1, d = r*q - 1`), recovering Dvir's bound at `r = 1`. -/
theorem dkss_multiplicity_kakeya_simple_binomial {F : Type u} [FiniteField F] [DecidableEq F]
    {n r : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r) (Kset : List (Fin n → F)) (hK : IsKakeya Kset) :
    choose (n + r * FiniteField.card F - 1) n ≤ Kset.length * choose (n + 2 * r - 2) n := by
  let q := FiniteField.card F
  have hq2 : 2 ≤ q := FiniteField.two_le_card F
  let m := 2 * r - 1
  let d := r * q - 1
  have hm1 : 1 ≤ m := by omega
  have hℓm : r ≤ m := by omega
  have hrq1 : 1 ≤ r * q := Nat.mul_pos hr (by omega)
  have hd_top : d < r * q := by omega
  have hd_line : ∀ j < r, d - j < (m - j) * q := by
    intro j hj
    have hge : r ≤ m - j := by omega
    have hmq : r * q ≤ (m - j) * q := Nat.mul_le_mul_right q hge
    omega
  have hgen := dkss_multiplicity_kakeya_general hn hm1 hℓm Kset hK hd_top hd_line
  have heq1 : n + d = n + r * q - 1 := by omega
  have heq2 : n + (m - 1) = n + 2 * r - 2 := by omega
  rw [heq1, heq2] at hgen
  exact hgen

/-- **THEOREM 5B — Sharp DKSS 2013 Asymptotic Kakeya Bound (Theorem 11, *SIAM J. Discrete Math.* 2013):**
For ALL dimensions `n ≥ 1`, ALL finite fields `F` (`q = card F`), and ALL Kakeya sets `Kset ⊆ F^n`:
`q ^ (2 * n) ≤ (2 * q - 1) ^ n * |Kset|` (equivalently `|Kset| ≥ (q / (2 - 1/q))^n`). -/
theorem dkss_kakeya_sharp_asymptotic_bound {F : Type u} [FiniteField F] [DecidableEq F]
    {n : Nat} (hn : 1 ≤ n) (Kset : List (Fin n → F)) (hK : IsKakeya Kset) :
    FiniteField.card F ^ (2 * n) ≤ (2 * FiniteField.card F - 1) ^ n * Kset.length := by
  let q := FiniteField.card F
  have hq2 : 2 ≤ q := FiniteField.two_le_card F
  let A := 2 * q - 1
  have hA1 : 1 ≤ A := by omega
  let B := q ^ (2 * n)
  if hgoal : B ≤ A ^ n * Kset.length then
    exact hgoal
  else
    exfalso
    have hlt_B : A ^ n * Kset.length + 1 ≤ B := by omega
    -- Choose an explicit constructive multiplicity parameter `r : Nat`!
    let r := max n (Kset.length * n * 3 ^ n * A ^ (n - 1) + 1)
    have hr1 : 1 ≤ r := by omega
    have hr_ge_n : n ≤ r := Nat.le_max_left _ _
    have hr_big : Kset.length * n * 3 ^ n * A ^ (n - 1) < r := by
      have := Nat.le_max_right n (Kset.length * n * 3 ^ n * A ^ (n - 1) + 1)
      omega
    have hbin := dkss_multiplicity_kakeya_binomial hn hr1 Kset hK
    -- Multiply both sides by `fact n` and convert to `risingFact`.
    have hfact_ineq : choose (n + r * q * q - 1) n * fact n ≤
                      Kset.length * (choose (n + r * A - 1) n * fact n) := by
      have h1 := Nat.mul_le_mul_right (fact n) hbin
      rw [Nat.mul_assoc Kset.length] at h1
      exact h1
    have hmq1 : 1 ≤ r * q * q := Nat.mul_pos (Nat.mul_pos hr1 (by omega)) (by omega)
    have hmA1 : 1 ≤ r * A := Nat.mul_pos hr1 hA1
    have hrf1 : choose (n + r * q * q - 1) n * fact n = risingFact (r * q * q) n :=
      choose_mul_fact_eq_risingFact (r * q * q) n hmq1
    have hrf2 : choose (n + r * A - 1) n * fact n = risingFact (r * A) n :=
      choose_mul_fact_eq_risingFact (r * A) n hmA1
    rw [hrf1, hrf2] at hfact_ineq
    have hlower : r ^ n * B ≤ risingFact (r * q * q) n := by
      have h1 := pow_le_risingFact (r * q * q) n
      have hpow_eq : (r * q * q) ^ n = r ^ n * B := by
        have hq2n : (q * q) ^ n = q ^ (2 * n) := by
          rw [Nat.mul_pow, ← Nat.pow_add]
          congr 1; omega
        rw [Nat.mul_assoc, Nat.mul_pow, hq2n]
      rw [← hpow_eq]
      exact h1
    have hupper : risingFact (r * A) n ≤ (r * A + n) ^ n := risingFact_le_pow (r * A) n
    have hcomb : r ^ n * B ≤ Kset.length * (r * A + n) ^ n :=
      Nat.le_trans hlower (Nat.le_trans hfact_ineq (Nat.mul_le_mul_left Kset.length hupper))
    -- Apply our elementary `Nat` binomial-tail bound `(r*A + n)^n ≤ (r*A)^n + n * 3^n * (r*A)^(n - 1)`!
    have hn_le_rA : n ≤ r * A := by
      have : r * 1 ≤ r * A := Nat.mul_le_mul_left r hA1
      omega
    have htail := add_pow_le_main_plus_tail (r * A) n n hn_le_rA
    have hKtail : Kset.length * (r * A + n) ^ n ≤
        r ^ (n - 1) * (r * (A ^ n * Kset.length) + Kset.length * n * 3 ^ n * A ^ (n - 1)) := by
      have h1 := Nat.mul_le_mul_left Kset.length htail
      rw [Nat.mul_add] at h1
      have hr_pow : r ^ n = r ^ (n - 1) * r := by
        conv => lhs; rw [show n = (n - 1) + 1 by omega]
        exact Nat.pow_succ r (n - 1)
      have t1 : Kset.length * (r * A) ^ n = r ^ (n - 1) * (r * (A ^ n * Kset.length)) := by
        rw [Nat.mul_pow, hr_pow]; ac_rfl
      have t2 : Kset.length * (n * 3 ^ n * (r * A) ^ (n - 1)) =
                r ^ (n - 1) * (Kset.length * n * 3 ^ n * A ^ (n - 1)) := by
        rw [Nat.mul_pow]; ac_rfl
      rw [t1, t2, ← Nat.mul_add] at h1
      exact h1
    have hLHS_fact : r ^ n * B = r ^ (n - 1) * (r * B) := by
      have hr_pow : r ^ n = r ^ (n - 1) * r := by
        conv => lhs; rw [show n = (n - 1) + 1 by omega]
        exact Nat.pow_succ r (n - 1)
      rw [hr_pow, Nat.mul_assoc]
    have hstrict_inner :
        r * (A ^ n * Kset.length) + Kset.length * n * 3 ^ n * A ^ (n - 1) < r * B := by
      have h1 : r * (A ^ n * Kset.length) + r ≤ r * B := by
        have := Nat.mul_le_mul_left r hlt_B
        rw [Nat.mul_add, Nat.mul_one] at this
        exact this
      omega
    have hrpow_pos : 0 < r ^ (n - 1) := Nat.pow_pos hr1
    have hstrict : Kset.length * (r * A + n) ^ n < r ^ n * B := by
      calc Kset.length * (r * A + n) ^ n
          ≤ r ^ (n - 1) * (r * (A ^ n * Kset.length) + Kset.length * n * 3 ^ n * A ^ (n - 1)) := hKtail
        _ < r ^ (n - 1) * (r * B) := Nat.mul_lt_mul_of_pos_left hstrict_inner hrpow_pos
        _ = r ^ n * B := hLHS_fact.symm
    omega

/-- **THEOREM 5C — Asymptotic `(q/2)^n` Kakeya Bound (Corollary of DKSS 2013):**
For ALL `n ≥ 1`, ALL finite fields `F` (`q = card F`), and ALL Kakeya sets `Kset ⊆ F^n`:
`q ^ n ≤ 2 ^ n * |Kset|` (equivalently `|Kset| ≥ (q/2)^n`). -/
theorem dkss_kakeya_half_pow_bound {F : Type u} [FiniteField F] [DecidableEq F]
    {n : Nat} (hn : 1 ≤ n) (Kset : List (Fin n → F)) (hK : IsKakeya Kset) :
    FiniteField.card F ^ n ≤ 2 ^ n * Kset.length := by
  let q := FiniteField.card F
  have hq2 : 2 ≤ q := FiniteField.two_le_card F
  have hsharp := dkss_kakeya_sharp_asymptotic_bound hn Kset hK
  have hle : (2 * q - 1) ^ n ≤ (2 * q) ^ n := Nat.pow_le_pow_left (by omega) n
  have h1 : q ^ (2 * n) ≤ (2 * q) ^ n * Kset.length :=
    Nat.le_trans hsharp (Nat.mul_le_mul_right Kset.length hle)
  have hLHS : q ^ (2 * n) = q ^ n * q ^ n := by
    rw [← Nat.pow_add]; congr 1; omega
  have hRHS : (2 * q) ^ n * Kset.length = (2 ^ n * Kset.length) * q ^ n := by
    rw [Nat.mul_pow]; ac_rfl
  rw [hLHS, hRHS] at h1
  exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))

end PolyMethod
