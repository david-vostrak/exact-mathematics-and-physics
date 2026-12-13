-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import UniversalGegenbauer
import Cap4D

namespace UnifiedKissing

/-!
# Choice-Free Kissing Numbers in Dimensions `d = 1, 2, 4` over Every Ordered Ring / Field (`LowDimAnd4D`)

Proves:
1. **`d = 1`:** Exact `τ_R(1) = 2` over every linearly ordered commutative ring `O : ORing R`
   (`kissing1_le_2_oring`, `kissing1_attained_oring`, `kissing1_eq_2_oring`, `kissing1_eq_2_ofield`).
2. **`d = 2`:** Exact upper bound `τ_R(2) ≤ 6` over every `ORing R` directly via the universal
   `d = 2` Gegenbauer engine `UniversalGegenbauer` (`kissing2_le_6_oring`, `kissing2_le_6_ofield`,
   `kissing2_le_6_int`), plus explicit regular-hexagon attainment over every `OField K` containing
   an element `s` with `s² = 3` (`hex2_attained_of_sqrt3_ofield`, `kissing2_eq_6_of_sqrt3_ofield`).
3. **`d = 4`:** Exact `τ_K(4) = 24` over every linearly ordered field `F : OField K`
   (`kissing4_le_24_ofield`, `kissing4_le_24_int`, `cell24_attained_ofield`, `kissing4_eq_24_ofield`),
   driven by the universal `d = 4` Gegenbauer engine (`Cap4D`) and the rational 24-cell `F₄`.

The real case (`K = ℝ`) follows once an `OField ℝ` instance is supplied.
Zero `Mathlib`, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/

-- ============================================================================
-- Section 1: Exact 1D Kissing Number `τ_R(1) = 2` over Every `ORing R`
-- ============================================================================

private theorem dot1_expand {R : Type} (C : CRing R) (u v : Fin 1 → R) :
    C.dot 1 u v = C.mul (u 0) (v 0) := by
  change C.add (C.mul (u 0) (v 0)) C.zero = C.mul (u 0) (v 0)
  exact C.add_zero _

private theorem unit1_cases {R : Type} (O : ORing R) (x : Fin 1 → R)
    (hx : O.toCRing.dot 1 x x = O.one) :
    x 0 = O.one ∨ x 0 = O.neg O.one := by
  have hsq : O.mul (x 0) (x 0) = O.one := by
    rw [dot1_expand] at hx; exact hx
  have hfac : O.mul (O.toCRing.sub (x 0) O.one) (O.add (x 0) O.one) = O.zero := by
    rw [O.toCRing.sub_mul, O.left_distrib, O.left_distrib, O.toCRing.mul_one, O.one_mul, hsq, O.one_mul]
    unfold CRing.sub
    rw [O.toCRing.neg_add_distrib, O.add_assoc, ← O.add_assoc (x 0),
        O.add_comm (x 0) (O.neg (x 0)), O.toCRing.neg_add, O.zero_add, O.add_neg]
  rcases O.mul_eq_zero_iff.mp hfac with h1 | h2
  · left
    have := O.toCRing.sub_add_cancel (x 0) O.one
    rw [h1, O.zero_add] at this
    exact this.symm
  · right
    exact (O.toCRing.neg_unique (by rw [O.add_comm]; exact h2))

private theorem dot1_eq_one_of_eq0 {R : Type} (O : ORing R) (a b : Fin 1 → R)
    (ha : O.toCRing.dot 1 a a = O.one) (heq : a 0 = b 0) :
    O.toCRing.dot 1 a b = O.one := by
  have hab : a = b := funext (fun i => by
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi, heq])
  rw [← hab]; exact ha

private theorem not_kiss1_of_eq0 {R : Type} (O : ORing R) (a b : Fin 1 → R)
    (ha : O.toCRing.dot 1 a a = O.one) (heq : a 0 = b 0)
    (hk : O.le (O.toCRing.rZMul 2 (O.toCRing.dot 1 a b)) O.one) : False := by
  rw [dot1_eq_one_of_eq0 O a b ha heq] at hk
  have h2 : O.toCRing.rZMul 2 O.one = O.toCRing.rNMul 2 O.one := rfl
  have h1 : O.one = O.toCRing.rNMul 1 O.one := (O.toCRing.rNMul_one O.one).symm
  have hk' : O.le (O.toCRing.rNMul 2 O.one) (O.toCRing.rNMul 1 O.one) := by
    rw [← h2, ← h1]; exact hk
  have h21 := O.rNMul_one_le_iff 2 1 hk'
  omega

/-- **Theorem (`kissing1_le_2_oring`):** Over every linearly ordered commutative ring `O : ORing R`,
    every finite unit-sphere kissing configuration in `R¹` has at most `2` vectors. -/
theorem kissing1_le_2_oring {R : Type} (O : ORing R)
    (X : List (Fin 1 → R)) (hK : IsUnitKissingRing 1 O X) :
    X.length ≤ 2 := by
  match X with
  | [] => exact Nat.zero_le 2
  | [_] => exact Nat.le_succ 1
  | [_, _] => exact Nat.le_refl 2
  | a :: b :: c :: _ =>
    exfalso
    have ha := hK.1 a List.mem_cons_self
    have hb := hK.1 b (List.mem_cons_of_mem a List.mem_cons_self)
    have hc := hK.1 c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
    have hpw1 := List.pairwise_cons.mp hK.2
    have hab := hpw1.1 b List.mem_cons_self
    have hac := hpw1.1 c (List.mem_cons_of_mem b List.mem_cons_self)
    have hpw2 := List.pairwise_cons.mp hpw1.2
    have hbc := hpw2.1 c List.mem_cons_self
    rcases unit1_cases O a ha with ha1 | ha2
    · rcases unit1_cases O b hb with hb1 | hb2
      · exact not_kiss1_of_eq0 O a b ha (ha1.trans hb1.symm) hab
      · rcases unit1_cases O c hc with hc1 | hc2
        · exact not_kiss1_of_eq0 O a c ha (ha1.trans hc1.symm) hac
        · exact not_kiss1_of_eq0 O b c hb (hb2.trans hc2.symm) hbc
    · rcases unit1_cases O b hb with hb1 | hb2
      · rcases unit1_cases O c hc with hc1 | hc2
        · exact not_kiss1_of_eq0 O b c hb (hb1.trans hc1.symm) hbc
        · exact not_kiss1_of_eq0 O a c ha (ha2.trans hc2.symm) hac
      · exact not_kiss1_of_eq0 O a b ha (ha2.trans hb2.symm) hab

/-- Explicit antipodal witness `{+1, -1} ⊂ S⁰(R)` over every `ORing R`. -/
def kissing1Witness {R : Type} (O : ORing R) : List (Fin 1 → R) :=
  [fun _ => O.one, fun _ => O.neg O.one]

theorem kissing1_attained_oring {R : Type} (O : ORing R) :
    ∃ X : List (Fin 1 → R), IsUnitKissingRing 1 O X ∧ X.length = 2 := by
  refine ⟨kissing1Witness O, ⟨?_, ?_⟩, rfl⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · rw [dot1_expand]; exact O.one_mul O.one
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · rw [dot1_expand, O.toCRing.neg_mul_neg]; exact O.one_mul O.one
      · cases hx2
  · apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_cons.mpr ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy2
    · have hdot : O.toCRing.dot 1 (fun _ => O.one) (fun _ => O.neg O.one) = O.neg O.one := by
        rw [dot1_expand]; exact O.one_mul (O.neg O.one)
      rw [hdot]
      have hle : O.le (O.toCRing.ofInt (-2)) (O.toCRing.ofInt 1) := O.ofInt_le_ofInt (by decide)
      have h2eq : O.toCRing.rZMul 2 (O.neg O.one) = O.toCRing.ofInt (-2) := by
        rw [← O.toCRing.ofInt_mul, ← O.toCRing.ofInt_one, ← O.toCRing.ofInt_neg, O.toCRing.ofInt_mul_ofInt]
        rfl
      rw [h2eq, ← O.toCRing.ofInt_one]
      exact hle
    · cases hy2

/-- **Exact 1D Kissing Number Theorem over Every `ORing R` (`τ_R(1) = 2`).** -/
theorem kissing1_eq_2_oring {R : Type} (O : ORing R) :
    (∀ X : List (Fin 1 → R), IsUnitKissingRing 1 O X → X.length ≤ 2) ∧
    (∃ X : List (Fin 1 → R), IsUnitKissingRing 1 O X ∧ X.length = 2) :=
  ⟨kissing1_le_2_oring O, kissing1_attained_oring O⟩

/-- **Exact 1D Kissing Number Theorem over Every `OField K` (`τ_K(1) = 2`).** -/
theorem kissing1_eq_2_ofield {K : Type} (F : OField K) :
    (∀ X : List (Fin 1 → K), IsUnitKissing 1 F X → X.length ≤ 2) ∧
    (∃ X : List (Fin 1 → K), IsUnitKissing 1 F X ∧ X.length = 2) :=
  kissing1_eq_2_oring F.toORing

-- ============================================================================
-- Section 2: 2D Kissing Number via Universal `d = 2` Gegenbauer Engine (`τ_R(2) ≤ 6`)
-- ============================================================================

/-- Scaled degree-4 Delsarte polynomial for `d = 2`:
    `F₂(t) = 144 · (t + 1) · (2t + 1)² · (2t - 1)`. -/
def polyF2 {R : Type} (C : CRing R) (t : R) : R :=
  let t2p1 := C.add (C.rZMul 2 t) C.one
  let t2m1 := C.sub (C.rZMul 2 t) C.one
  C.rNMul 144 (C.mul (C.add t C.one) (C.mul (C.mul t2p1 t2p1) t2m1))

/-- `UPoly` representation of `polyF2`. -/
def polyF2UPoly : UPoly :=
  UPoly.scale 144
    (UPoly.mul [1, 1]
      (UPoly.mul (UPoly.mul [1, 2] [1, 2]) [-1, 2]))

/-- Exact strictly positive integer Gegenbauer coefficients of `polyF2` in the `gegenQ 2` basis. -/
def coeffsF2 : List Nat :=
  [432, 864, 360, 36, 1]

theorem eval_polyF2UPoly {R : Type} (C : CRing R) (t : R) :
    UPoly.eval C polyF2UPoly t = polyF2 C t := by
  unfold polyF2UPoly polyF2
  simp only [UPoly.eval_scale, UPoly.eval_mul, UPoly.eval,
             C.ofInt_one, C.mul_zero, C.add_zero, C.mul_one]
  have h2t : C.mul t (C.ofInt 2) = C.rZMul 2 t := by
    rw [C.mul_comm, C.ofInt_mul]
  have h2p1 : C.add C.one (C.mul t (C.ofInt 2)) = C.add (C.rZMul 2 t) C.one := by
    rw [h2t, C.add_comm]
  have h2m1 : C.add (C.ofInt (-1)) (C.mul t (C.ofInt 2)) = C.sub (C.rZMul 2 t) C.one := by
    rw [h2t, C.ofInt_neg, C.ofInt_one, C.add_comm]; rfl
  have ht1 : C.add C.one t = C.add t C.one := C.add_comm _ _
  rw [ht1, h2p1, h2m1]; rfl

theorem polyF2_trim_eq : UPoly.trim polyF2UPoly = UPoly.trim (gegenSumPoly 2 coeffsF2) := by
  decide +kernel

theorem polyF2_gegenQ_expansion {R : Type} (C : CRing R) (t : R) :
    polyF2 C t = gegenSum C 2 coeffsF2 t := by
  rw [← eval_polyF2UPoly, ← eval_gegenSumPoly]
  exact UPoly.eval_eq_of_trim_eq C polyF2_trim_eq t

theorem polyF2_diag {R : Type} (C : CRing R) :
    polyF2 C C.one = C.rNMul (432 * 6) C.one := by
  unfold polyF2
  dsimp only
  have h1p1 : C.add C.one C.one = C.ofInt 2 := by
    rw [← C.ofInt_one, ← C.ofInt_add]; rfl
  have h2p1 : C.add (C.rZMul 2 C.one) C.one = C.ofInt 3 := by
    show C.add (C.ofInt 2) C.one = C.ofInt 3
    rw [← C.ofInt_one, ← C.ofInt_add]; rfl
  have h2m1 : C.sub (C.rZMul 2 C.one) C.one = C.ofInt 1 := by
    show C.add (C.ofInt 2) (C.neg C.one) = C.ofInt 1
    rw [← C.ofInt_one, ← C.ofInt_neg, ← C.ofInt_add]; rfl
  rw [h1p1, h2p1, h2m1, C.ofInt_mul_ofInt, C.ofInt_mul_ofInt, C.ofInt_mul_ofInt]
  have h18 : C.ofInt (2 * (3 * 3 * 1)) = C.rNMul 18 C.one := rfl
  rw [h18, ← C.rNMul_mul_left]

theorem polyF2_nonpos_oring {R : Type} (O : ORing R) (t : R)
    (hlo : O.le O.zero (O.add t O.one))
    (hhi : O.le (O.toCRing.rZMul 2 t) O.one) :
    O.le (polyF2 O.toCRing t) O.zero := by
  unfold polyF2
  have hsq : O.le O.zero (O.mul (O.add (O.toCRing.rZMul 2 t) O.one) (O.add (O.toCRing.rZMul 2 t) O.one)) :=
    O.sq_nonneg _
  have hle0 : O.le (O.toCRing.sub (O.toCRing.rZMul 2 t) O.one) O.zero := O.sub_nonpos_of_le hhi
  have hp1 := O.mul_nonpos_of_nonneg_of_nonpos hsq hle0
  have hp2 := O.mul_nonpos_of_nonneg_of_nonpos hlo hp1
  have hsc := O.rNMul_le_rNMul_left 144 hp2
  rw [O.toCRing.rNMul_of_zero] at hsc
  exact hsc

/-- **Theorem (`kissing2_le_6_oring`):** Over every linearly ordered commutative ring `O : ORing R`,
    every finite unit-sphere kissing configuration in `R²` has at most `6` vectors. -/
theorem kissing2_le_6_oring {R : Type} (O : ORing R)
    (X : List (Fin 2 → R)) (hK : IsUnitKissingRing 2 O X) :
    X.length ≤ 6 :=
  delsarte_upper_bound_oring O 2 (by decide) 432 6 (by decide)
    [864, 360, 36, 1]
    (polyF2 O.toCRing)
    (polyF2_gegenQ_expansion O.toCRing)
    (polyF2_diag O.toCRing)
    (polyF2_nonpos_oring O)
    X hK

theorem kissing2_le_6_ofield {K : Type} (F : OField K)
    (X : List (Fin 2 → K)) (hK : IsUnitKissing 2 F X) :
    X.length ≤ 6 :=
  kissing2_le_6_oring F.toORing X hK

theorem kissing2_le_6_int (X : List (Fin 2 → Int)) (hK : IsUnitKissingRing 2 intORing X) :
    X.length ≤ 6 :=
  kissing2_le_6_oring intORing X hK

private def mk2 {R : Type} (a b : R) : Fin 2 → R := fun
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Regular hexagon witness on `S¹(K)` over any `OField K` containing `s` with `s² = 3`. -/
def hex2Witness {K : Type} (F : OField K) (s : K) : List (Fin 2 → K) :=
  let h := F.inv (F.toCRing.ofInt 2)
  let hs := F.mul h s
  [ mk2 F.one F.zero,
    mk2 (F.neg F.one) F.zero,
    mk2 h hs,
    mk2 h (F.neg hs),
    mk2 (F.neg h) hs,
    mk2 (F.neg h) (F.neg hs) ]

private theorem dot2_expand {R : Type} (C : CRing R) (u v : Fin 2 → R) :
    C.dot 2 u v = C.add (C.mul (u 0) (v 0)) (C.mul (u 1) (v 1)) := by
  change C.add (C.mul (u 0) (v 0)) (C.add (C.mul (u 1) (v 1)) C.zero) = _
  rw [C.add_zero]

private theorem dot2_mk2 {R : Type} (C : CRing R) (a b c d : R) :
    C.dot 2 (mk2 a b) (mk2 c d) = C.add (C.mul a c) (C.mul b d) :=
  dot2_expand C (mk2 a b) (mk2 c d)

private theorem inv2_sq_mul_4 {K : Type} (F : OField K) :
    let h := F.inv (F.toCRing.ofInt 2)
    F.toCRing.rZMul 4 (F.mul h h) = F.one := by
  dsimp only
  let C := F.toCRing
  have h2ne : C.ofInt 2 ≠ F.zero := Ne.symm (F.toORing.ofInt_pos 2 (by decide)).2
  have h4 : C.ofInt 4 = F.mul (C.ofInt 2) (C.ofInt 2) := (C.ofInt_mul_ofInt 2 2).symm
  rw [← C.ofInt_mul, h4]
  calc F.mul (F.mul (C.ofInt 2) (C.ofInt 2)) (F.mul (F.inv (C.ofInt 2)) (F.inv (C.ofInt 2)))
      = F.mul (F.mul (C.ofInt 2) (F.inv (C.ofInt 2))) (F.mul (C.ofInt 2) (F.inv (C.ofInt 2))) := by
        let env : Nat → K := fun | 0 => C.ofInt 2 | _ => F.inv (C.ofInt 2)
        have heq : pMul (pMul (pVar 0) (pVar 0)) (pMul (pVar 1) (pVar 1)) =
                   pMul (pMul (pVar 0) (pVar 1)) (pMul (pVar 0) (pVar 1)) := rfl
        have h := cring_norm_eq C env _ _ heq
        simp only [evalNorm_pMul, evalNorm_pVar] at h
        exact h
    _ = F.mul F.one F.one := by rw [F.mul_inv_cancel _ h2ne]
    _ = F.one := F.one_mul F.one

/-- Regular hexagon attainment on `S¹(K)` over every `OField K` containing `s` with `s² = 3`. -/
theorem hex2_attained_of_sqrt3_ofield {K : Type} (F : OField K)
    (s : K) (hs3 : F.mul s s = F.toCRing.ofInt 3) :
    ∃ X : List (Fin 2 → K), IsUnitKissing 2 F X ∧ X.length = 6 := by
  let C := F.toCRing
  let O := F.toORing
  let h := F.inv (C.ofInt 2)
  let hs := F.mul h s
  have h2ne : C.ofInt 2 ≠ F.zero := Ne.symm (O.ofInt_pos 2 (by decide)).2
  have h2h : C.rZMul 2 h = F.one := by
    rw [← C.ofInt_mul]; exact F.mul_inv_cancel _ h2ne
  have h4hh : C.rZMul 4 (F.mul h h) = F.one := inv2_sq_mul_4 F
  have hhh_plus_hshs : F.add (F.mul h h) (F.mul hs hs) = F.one := by
    have hshs : F.mul hs hs = C.rZMul 3 (F.mul h h) := by
      dsimp only [hs]
      have hre : F.mul (F.mul h s) (F.mul h s) = F.mul (F.mul s s) (F.mul h h) := by
        let env : Nat → K := fun | 0 => h | _ => s
        have heq : pMul (pMul (pVar 0) (pVar 1)) (pMul (pVar 0) (pVar 1)) =
                   pMul (pMul (pVar 1) (pVar 1)) (pMul (pVar 0) (pVar 0)) := rfl
        have h := cring_norm_eq C env _ _ heq
        simp only [evalNorm_pMul, evalNorm_pVar] at h
        exact h
      rw [hre, hs3, C.ofInt_mul]
    rw [hshs]
    have hsum : F.add (F.mul h h) (C.rZMul 3 (F.mul h h)) = C.rZMul (1 + 3) (F.mul h h) := by
      rw [C.rZMul_add, C.rZMul_one]
    rw [hsum]; exact h4hh
  have hhh_sub_hshs : F.add (F.mul h h) (F.mul hs (F.neg hs)) = F.neg h := by
    have hshs : F.mul hs hs = C.rZMul 3 (F.mul h h) := by
      dsimp only [hs]
      have hre : F.mul (F.mul h s) (F.mul h s) = F.mul (F.mul s s) (F.mul h h) := by
        let env : Nat → K := fun | 0 => h | _ => s
        have heq : pMul (pMul (pVar 0) (pVar 1)) (pMul (pVar 0) (pVar 1)) =
                   pMul (pMul (pVar 1) (pVar 1)) (pMul (pVar 0) (pVar 0)) := rfl
        have h := cring_norm_eq C env _ _ heq
        simp only [evalNorm_pMul, evalNorm_pVar] at h
        exact h
      rw [hre, hs3, C.ofInt_mul]
    rw [C.mul_neg, hshs]
    have hsum : F.add (F.mul h h) (F.neg (C.rZMul 3 (F.mul h h))) = C.rZMul (1 + -3) (F.mul h h) := by
      rw [C.rZMul_add, C.rZMul_one, C.rZMul_neg]
    rw [hsum]
    have hm2 : C.rZMul (1 + -3) (F.mul h h) = F.neg (C.rZMul 2 (F.mul h h)) := by
      have : (1 + -3 : Int) = -2 := by decide
      rw [this, C.rZMul_neg]
    rw [hm2, ← C.rZMul_mul_assoc, h2h, F.one_mul]
  have h2_le_1_of_int : ∀ z : Int, z ≤ 1 → O.le (C.ofInt z) F.one := fun z hz => by
    rw [← C.ofInt_one]; exact O.ofInt_le_ofInt hz
  have h2_neg_one_le : O.le (C.rZMul 2 (F.neg F.one)) F.one := by
    have h2m : C.rZMul 2 (F.neg F.one) = C.ofInt (-2) := by
      rw [← C.ofInt_mul, ← C.ofInt_one, ← C.ofInt_neg, C.ofInt_mul_ofInt]; rfl
    rw [h2m]
    exact h2_le_1_of_int (-2) (by decide)
  have h2_h_le : O.le (C.rZMul 2 h) F.one := by rw [h2h]; exact O.le_refl _
  have h2_nh_le : O.le (C.rZMul 2 (F.neg h)) F.one := by
    have hnh : C.rZMul 2 (F.neg h) = C.ofInt (-1) := by
      rw [← C.ofInt_mul, C.mul_neg, C.ofInt_mul, h2h, ← C.ofInt_one, ← C.ofInt_neg]
    rw [hnh]
    exact h2_le_1_of_int (-1) (by decide)
  have h2_neg_2h : C.rZMul 2 (F.add (F.mul h (F.neg h)) (F.mul hs hs)) = F.one := by
    rw [C.mul_neg]
    have hshs : F.mul hs hs = C.rZMul 3 (F.mul h h) := by
      dsimp only [hs]
      have hre : F.mul (F.mul h s) (F.mul h s) = F.mul (F.mul s s) (F.mul h h) := by
        let env : Nat → K := fun | 0 => h | _ => s
        have heq : pMul (pMul (pVar 0) (pVar 1)) (pMul (pVar 0) (pVar 1)) =
                   pMul (pMul (pVar 1) (pVar 1)) (pMul (pVar 0) (pVar 0)) := rfl
        have h := cring_norm_eq C env _ _ heq
        simp only [evalNorm_pMul, evalNorm_pVar] at h
        exact h
      rw [hre, hs3, C.ofInt_mul]
    rw [hshs]
    have hneg1 : F.neg (F.mul h h) = C.rZMul (-1) (F.mul h h) := by rw [C.rZMul_neg, C.rZMul_one]
    rw [hneg1, ← C.rZMul_add, ← C.rZMul_mul_left]
    exact h4hh
  refine ⟨hex2Witness F s, ⟨?_, ?_⟩, rfl⟩
  · intro x hx
    unfold hex2Witness at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [dot2_mk2, F.one_mul, C.zero_mul, C.add_zero]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [dot2_mk2, C.neg_mul_neg, F.one_mul, C.zero_mul, C.add_zero]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [dot2_mk2]; exact hhh_plus_hshs
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [dot2_mk2, C.neg_mul_neg]; exact hhh_plus_hshs
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [dot2_mk2, C.neg_mul_neg]; exact hhh_plus_hshs
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [dot2_mk2, C.neg_mul_neg, C.neg_mul_neg]; exact hhh_plus_hshs
    cases hx
  · unfold hex2Witness
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
        List.pairwise_cons.mpr ⟨(fun _ hx => nomatch hx), List.Pairwise.nil⟩⟩⟩⟩⟩⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2, F.one_mul, C.zero_mul, C.add_zero]; exact h2_neg_one_le
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2, F.one_mul, C.zero_mul, C.add_zero]; exact h2_h_le
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2, F.one_mul, C.zero_mul, C.add_zero]; exact h2_h_le
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2, F.one_mul, C.zero_mul, C.add_zero]; exact h2_nh_le
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2, F.one_mul, C.zero_mul, C.add_zero]; exact h2_nh_le
      cases hy
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2, C.neg_mul, F.one_mul, C.zero_mul, C.add_zero]; exact h2_nh_le
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2, C.neg_mul, F.one_mul, C.zero_mul, C.add_zero]; exact h2_nh_le
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2, C.neg_mul_neg, F.one_mul, C.zero_mul, C.add_zero]; exact h2_h_le
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2, C.neg_mul_neg, F.one_mul, C.zero_mul, C.add_zero]; exact h2_h_le
      cases hy
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2]; change O.le (C.rZMul 2 (F.add (F.mul h h) (F.mul hs (F.neg hs)))) F.one
        rw [hhh_sub_hshs]; exact h2_nh_le
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2]; change O.le (C.rZMul 2 (F.add (F.mul h (F.neg h)) (F.mul hs hs))) F.one
        rw [h2_neg_2h]; exact O.le_refl _
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2]; change O.le (C.rZMul 2 (F.add (F.mul h (F.neg h)) (F.mul hs (F.neg hs)))) F.one
        rw [C.mul_neg, C.mul_neg, ← C.neg_add_distrib, hhh_plus_hshs]; exact h2_neg_one_le
      cases hy
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2]; change O.le (C.rZMul 2 (F.add (F.mul h (F.neg h)) (F.mul (F.neg hs) hs))) F.one
        rw [C.mul_neg, C.neg_mul, ← C.neg_add_distrib, hhh_plus_hshs]; exact h2_neg_one_le
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2]; change O.le (C.rZMul 2 (F.add (F.mul h (F.neg h)) (F.mul (F.neg hs) (F.neg hs)))) F.one
        rw [C.neg_mul_neg, h2_neg_2h]; exact O.le_refl _
      cases hy
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [dot2_mk2]; change O.le (C.rZMul 2 (F.add (F.mul (F.neg h) (F.neg h)) (F.mul hs (F.neg hs)))) F.one
        rw [C.neg_mul_neg, hhh_sub_hshs]; exact h2_nh_le
      cases hy

/-- **Exact 2D Kissing Number Theorem over Every `OField K` with `√3` (`τ_K(2) = 6`).** -/
theorem kissing2_eq_6_of_sqrt3_ofield {K : Type} (F : OField K)
    (s : K) (hs3 : F.mul s s = F.toCRing.ofInt 3) :
    (∀ X : List (Fin 2 → K), IsUnitKissing 2 F X → X.length ≤ 6) ∧
    (∃ X : List (Fin 2 → K), IsUnitKissing 2 F X ∧ X.length = 6) :=
  ⟨kissing2_le_6_ofield F, hex2_attained_of_sqrt3_ofield F s hs3⟩

-- ============================================================================
-- Section 3: Exact 4D Kissing Number `τ_K(4) = 24` over Every `OField K`
-- ============================================================================

/-- Field-level upper bound `τ_K(4) ≤ 24` over every linearly ordered field `F : OField K`. -/
theorem kissing4_le_24_ofield {K : Type} (F : OField K)
    (X : List (Fin 4 → K)) (hK : IsUnitKissing 4 F X) :
    X.length ≤ 24 :=
  kissing4_le_24_oring F.toORing X hK

/-- Concrete ordered-ring instantiation at `Int` (`intORing`). -/
theorem kissing4_le_24_int (X : List (Fin 4 → Int)) (hK : IsUnitKissingRing 4 intORing X) :
    X.length ≤ 24 :=
  kissing4_le_24_oring intORing X hK

/-- Integer-scaled 24-cell `F₄` vertices (`‖c‖² = 4`, so `c / 2 ∈ S³(K)` over every `OField K`):
    8 axis vectors `(±2, 0, 0, 0)` + 16 half-integer vectors `(±1, ±1, ±1, ±1)`. -/
def cell24Int : List (Fin 4 → Int) :=
  let mk (a b c d : Int) : Fin 4 → Int := fun
    | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
  [ mk 2 0 0 0, mk (-2) 0 0 0, mk 0 2 0 0, mk 0 (-2) 0 0,
    mk 0 0 2 0, mk 0 0 (-2) 0, mk 0 0 0 2, mk 0 0 0 (-2),
    mk 1 1 1 1, mk 1 1 1 (-1), mk 1 1 (-1) 1, mk 1 1 (-1) (-1),
    mk 1 (-1) 1 1, mk 1 (-1) 1 (-1), mk 1 (-1) (-1) 1, mk 1 (-1) (-1) (-1),
    mk (-1) 1 1 1, mk (-1) 1 1 (-1), mk (-1) 1 (-1) 1, mk (-1) 1 (-1) (-1),
    mk (-1) (-1) 1 1, mk (-1) (-1) 1 (-1), mk (-1) (-1) (-1) 1, mk (-1) (-1) (-1) (-1) ]

def dot4Int (a b : Fin 4 → Int) : Int :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

private theorem cell24Int_norms : ∀ c ∈ cell24Int, dot4Int c c = 4 := by decide

private theorem cell24Int_kiss : cell24Int.Pairwise (fun a b => dot4Int a b ≤ 2) := by decide

/-- Embed integer vector `c` onto `S³(K)` as `c / 2` over any `OField K`. -/
def embedHalf4 {K : Type} (F : OField K) (c : Fin 4 → Int) : Fin 4 → K :=
  fun i => F.div (F.toCRing.ofInt (c i)) (F.toCRing.ofInt 2)

private theorem dot4_embedHalf4 {K : Type} (F : OField K) (a b : Fin 4 → Int) :
    F.mul (F.toCRing.ofInt 4) (F.toCRing.dot 4 (embedHalf4 F a) (embedHalf4 F b)) =
      F.toCRing.ofInt (dot4Int a b) := by
  rw [← dot4_eq_dot]
  let C := F.toCRing
  have h2ne : C.ofInt 2 ≠ F.zero := Ne.symm (F.toORing.ofInt_pos 2 (by decide)).2
  have h4eq : C.ofInt 4 = F.mul (C.ofInt 2) (C.ofInt 2) := (C.ofInt_mul_ofInt 2 2).symm
  have hterm : ∀ i : Fin 4,
      F.mul (C.ofInt 4) (F.mul (embedHalf4 F a i) (embedHalf4 F b i)) = C.ofInt (a i * b i) := by
    intro i; unfold embedHalf4 OField.div
    rw [h4eq]
    have hmul : F.mul (F.mul (C.ofInt 2) (C.ofInt 2))
                      (F.mul (F.mul (C.ofInt (a i)) (F.inv (C.ofInt 2))) (F.mul (C.ofInt (b i)) (F.inv (C.ofInt 2)))) =
                F.mul (F.mul (C.ofInt (a i)) (C.ofInt (b i)))
                      (F.mul (F.mul (C.ofInt 2) (F.inv (C.ofInt 2))) (F.mul (C.ofInt 2) (F.inv (C.ofInt 2)))) := by
      let env : Nat → K := fun | 0 => C.ofInt 2 | 1 => F.inv (C.ofInt 2) | 2 => C.ofInt (a i) | _ => C.ofInt (b i)
      have heq : pMul (pMul (pVar 0) (pVar 0)) (pMul (pMul (pVar 2) (pVar 1)) (pMul (pVar 3) (pVar 1))) =
                 pMul (pMul (pVar 2) (pVar 3)) (pMul (pMul (pVar 0) (pVar 1)) (pMul (pVar 0) (pVar 1))) := rfl
      have h := cring_norm_eq C env _ _ heq
      simp only [evalNorm_pMul, evalNorm_pVar] at h; exact h
    rw [hmul, F.mul_inv_cancel _ h2ne, F.one_mul, C.mul_one, C.ofInt_mul_ofInt]
  unfold dot4 dot4Int
  rw [F.left_distrib, F.left_distrib, F.left_distrib, hterm 0, hterm 1, hterm 2, hterm 3]
  rw [← C.ofInt_add, ← C.ofInt_add, ← C.ofInt_add]
  congr 1; omega

/-- Rational 24-cell (`F₄`) attainment on `S³(K)` over every linearly ordered field `F : OField K`. -/
theorem cell24_attained_ofield {K : Type} (F : OField K) :
    ∃ X : List (Fin 4 → K), IsUnitKissing 4 F X ∧ X.length = 24 := by
  let C := F.toCRing
  let O := F.toORing
  let X := cell24Int.map (embedHalf4 F)
  have h4pos : O.lt F.zero (C.ofInt 4) := O.ofInt_pos 4 (by decide)
  have h4ne : C.ofInt 4 ≠ F.zero := Ne.symm h4pos.2
  refine ⟨X, ⟨?_, ?_⟩, rfl⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    have h4 := dot4_embedHalf4 F c c
    rw [cell24Int_norms c hc] at h4
    have hinv := congrArg (fun z => F.mul (F.inv (C.ofInt 4)) z) h4
    rw [← F.mul_assoc, F.inv_mul_cancel h4ne, F.one_mul] at hinv
    exact hinv
  · have hgen : ∀ (L : List (Fin 4 → Int)),
        L.Pairwise (fun a b => dot4Int a b ≤ 2) →
        (L.map (embedHalf4 F)).Pairwise (fun a b => O.le (C.rZMul 2 (C.dot 4 a b)) F.one) := by
      intro L hL; induction L with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
        have hc := List.pairwise_cons.mp hL
        apply List.pairwise_cons.mpr
        refine ⟨fun y hy => ?_, ih hc.2⟩
        rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
        have hab : dot4Int a b ≤ 2 := hc.1 b hb
        have h4mul : O.le F.zero (F.mul (C.ofInt 4) (C.sub F.one (C.rZMul 2 (C.dot 4 (embedHalf4 F a) (embedHalf4 F b))))) := by
          rw [C.mul_sub, C.mul_one, ← C.ofInt_mul, F.mul_comm (C.ofInt 4),
              F.mul_assoc (C.ofInt 2), F.mul_comm (C.dot 4 _ _) (C.ofInt 4),
              dot4_embedHalf4 F a b, C.ofInt_mul]
          have hsub : C.sub (C.ofInt 4) (C.rZMul 2 (C.ofInt (dot4Int a b))) = C.ofInt (4 - 2 * dot4Int a b) := by
            unfold CRing.sub CRing.ofInt
            rw [← C.rZMul_mul_left, ← C.rZMul_neg, ← C.rZMul_add]
            rfl
          rw [hsub]
          exact O.ofInt_nonneg _ (by omega)
        exact O.sub_nonneg_iff.mp (O.nonneg_of_pos_mul_nonneg h4pos h4mul)
    exact hgen cell24Int cell24Int_kiss

/-- **Exact 4D Kissing Number Theorem over Every `OField K` (`τ_K(4) = 24`).** -/
theorem kissing4_eq_24_ofield {K : Type} (F : OField K) :
    (∀ X : List (Fin 4 → K), IsUnitKissing 4 F X → X.length ≤ 24) ∧
    (∃ X : List (Fin 4 → K), IsUnitKissing 4 F X ∧ X.length = 24) :=
  ⟨kissing4_le_24_ofield F, cell24_attained_ofield F⟩

end UnifiedKissing
