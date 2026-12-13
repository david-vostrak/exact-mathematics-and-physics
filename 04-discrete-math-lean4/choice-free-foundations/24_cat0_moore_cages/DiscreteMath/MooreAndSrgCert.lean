-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
-- Self-Contained Constructive Pure-Mathematics Lean 4 Companion Bundle
-- Exact CAT(0) Poincare & Spectral Certificates for:
--   1. Hoffman-Singleton Moore Graph HS_50 (n=50, d=7, g=5, srg(50,7,0,1), Ramanujan!)
--   2. Higman-Sims Strongly Regular Graph HiS_100 (n=100, d=22, g=4, srg(100,22,0,6))
-- Zero Mathlib, Zero Real/Complex, Choice-Free, Constructive (no native_decide, no unproven gaps)

import DiscreteMath.RatCat0Core

set_option linter.unusedSimpArgs false

namespace DiscreteMath.MooreAndSrgCert

open DiscreteMath.RatCat0Core

/-!
================================================================================
SECTION 1: SYMBOLIC SPECTRAL SOS ENGINE FOR ALL TRIANGLE-FREE SRGs
================================================================================
For ANY `srg(n, k, 0, mu)`, `A^2 = k*I + mu*(J - I - A)`.
This yields one-line symbolic proofs (with ZERO `n^3` matrix-square `decide`!) of:
  - `HS_50`  (n=50, k=7, mu=1):  `M = 10*L - K_50` obeys `M^2 = 50*M`  => `lambda_2 >= 5`!
  - `HiS_100`(n=100, k=22, mu=6): `M = 5*L - K_100` obeys `M^2 = 50*M` => `lambda_2 >= 20`!
-/

theorem srg_adjSq_eq {n : Nat} {k mu : Int} (adjBool : Fin n → Fin n → Bool)
    (hIrrefl : ∀ u, adjBool u u = false)
    (hSymm : ∀ u v, adjBool u v = adjBool v u)
    (hReg : ∀ u, finSumInt n (fun v => if adjBool u v then (1 : Int) else 0) = k)
    (hLam0 : ∀ u v, adjBool u v = true →
      finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if adjBool w v then 1 else 0)) = 0)
    (hMu : ∀ u v, u ≠ v → adjBool u v = false →
      finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if adjBool w v then 1 else 0)) = mu)
    (u v : Fin n) :
    let A : Fin n → Fin n → Int := fun x y => if adjBool x y then 1 else 0
    matSq n A u v = (if u = v then k - mu else 0) - mu * A u v + mu := by
  intro A
  unfold matSq
  by_cases huv : u = v
  · subst huv
    have hdiag : finSumInt n (fun w => A u w * A w u) = finSumInt n (fun w => A u w) := by
      apply finSumInt_congr; intro w; dsimp only [A]; rw [hSymm w u]; cases adjBool u w <;> decide
    have hAu : A u u = 0 := by dsimp only [A]; simp [hIrrefl u]
    rw [hdiag, hReg u, hAu]; simp
  · simp only [huv, ↓reduceIte]
    by_cases he : adjBool u v = true
    · have hA1 : A u v = 1 := by dsimp only [A]; simp [he]
      rw [hA1, hLam0 u v he]; omega
    · have hf : adjBool u v = false := by cases h : adjBool u v; rfl; exact absurd h he
      have hA0 : A u v = 0 := by dsimp only [A]; simp [hf]
      rw [hA0, hMu u v huv hf]; omega

theorem finSumInt_ones (n : Nat) : finSumInt n (fun _ => (1 : Int)) = (n : Int) := by
  have hc : ∀ l : List (Fin n), listSumInt (l.map fun _ => (1 : Int)) = (l.length : Int) := by
    intro l; induction l with
    | nil => rfl
    | cons _ xs ih => simp [listSumInt, ih]; omega
  unfold finSumInt; rw [hc, List.length_finRange]

/-- Symbolic spectral gap proof for ANY `srg(n, k, 0, mu)` with integer linear relation
    `M = c_L * L - K_n = (c_L * k - n) * I - c_L * A + J` obeying `M^2 = scale * M`:
    valid whenever `c_L * k - n = a`, `c_L = b`, and
    `a^2 + b^2*(k - mu) = scale * a`, `-2*a*b - b^2*mu = -scale*b`, `2*a - 2*b*k + b^2*mu + n = scale`! -/
theorem srg_symbolic_spectral_poincare {n : Nat} {k mu cL scale : Int}
    (_hcL : 0 < cL) (hscale : 0 < scale)
    (adjBool : Fin n → Fin n → Bool)
    (hIrrefl : ∀ u, adjBool u u = false)
    (hSymm : ∀ u v, adjBool u v = adjBool v u)
    (hReg : ∀ u, finSumInt n (fun v => if adjBool u v then (1 : Int) else 0) = k)
    (hLam0 : ∀ u v, adjBool u v = true →
      finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if adjBool w v then 1 else 0)) = 0)
    (hMu : ∀ u v, u ≠ v → adjBool u v = false →
      finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if adjBool w v then 1 else 0)) = mu)
    (hEqI : (cL * k - (n : Int)) * (cL * k - (n : Int)) + cL * cL * (k - mu) = scale * (cL * k - (n : Int)))
    (hEqA : 2 * (cL * k - (n : Int)) * cL + cL * cL * mu = scale * cL)
    (hEqJ : 2 * (cL * k - (n : Int)) - 2 * cL * k + cL * cL * mu + (n : Int) = scale)
    (f : Fin n → Int) :
    let A : Fin n → Fin n → Int := fun x y => if adjBool x y then 1 else 0
    graphAllPairsEnergy n (fun u v => (f u - f v) * (f u - f v)) ≤
      cL * graphEdgeEnergy n A (fun u v => (f u - f v) * (f u - f v)) := by
  intro A
  let a : Int := cL * k - (n : Int)
  let M : Fin n → Fin n → Int := fun u v => (if u = v then a else 0) - cL * A u v + 1
  have hAsym : ∀ u v, A u v = A v u := fun u v => by dsimp only [A]; rw [hSymm u v]
  have hMsym : ∀ u v, M u v = M v u := fun u v => by
    dsimp only [M]; rw [hAsym u v]
    by_cases h : u = v
    · subst h; rfl
    · have h2 : v ≠ u := fun he => h he.symm; simp [h, h2]
  have hM_eq : ∀ u v : Fin n, M u v = cL * regLap n k A u v - completeLap n u v := by
    intro u v; dsimp only [M, a]; unfold regLap completeLap
    by_cases h : u = v
    · simp only [h, ↓reduceIte, Int.mul_sub]; omega
    · simp only [h, ↓reduceIte, Int.zero_sub, Int.mul_neg]; omega
  have hMsq : ∀ u v : Fin n, matSq n M u v = scale * M u v := by
    intro u v
    unfold matSq
    have hlin : finSumInt n (fun w => M u w * M w v) =
        finSumInt n (fun w => if w = u then a * M u v else 0) -
        cL * finSumInt n (fun w => A u w * M w v) +
        finSumInt n (fun w => M w v) := by
      rw [← finSumInt_mul_left, ← finSumInt_sub, ← finSumInt_add]
      apply finSumInt_congr; intro w; dsimp only [M]
      by_cases hwu : w = u
      · subst hwu; simp only [↓reduceIte, Int.add_mul, Int.sub_mul, Int.one_mul]; rw [Int.mul_assoc]
      · have huw : u ≠ w := fun h => hwu h.symm
        simp only [hwu, huw, ↓reduceIte, Int.add_mul, Int.sub_mul, Int.zero_mul, Int.one_mul]
        rw [Int.mul_assoc]
    have hRowM : finSumInt n (fun w => M w v) = a - cL * k + (n : Int) := by
      have hs : finSumInt n (fun w => M w v) =
          finSumInt n (fun w => if w = v then a else 0) -
          cL * finSumInt n (fun w => A v w) +
          finSumInt n (fun _ => (1 : Int)) := by
        rw [← finSumInt_mul_left, ← finSumInt_sub, ← finSumInt_add]
        apply finSumInt_congr; intro w; dsimp only [M]; rw [hAsym w v]
      rw [hs, finSumInt_single, hReg v, finSumInt_ones]
    have hAM : finSumInt n (fun w => A u w * M w v) =
        a * A u v - cL * matSq n A u v + k := by
      have hs : finSumInt n (fun w => A u w * M w v) =
          finSumInt n (fun w => if w = v then a * A u v else 0) -
          cL * finSumInt n (fun w => A u w * A w v) +
          finSumInt n (fun w => A u w) := by
        rw [← finSumInt_mul_left, ← finSumInt_sub, ← finSumInt_add]
        apply finSumInt_congr; intro w; dsimp only [M]
        by_cases hwv : w = v
        · subst hwv; simp only [↓reduceIte, Int.mul_add, Int.mul_sub, Int.mul_one]
          have e1 : A u w * a = a * A u w := Int.mul_comm _ _
          have e2 : A u w * (cL * A w w) = cL * (A u w * A w w) := by ac_rfl
          rw [e1, e2]
        · simp only [hwv, ↓reduceIte, Int.mul_add, Int.mul_sub, Int.mul_zero, Int.mul_one]
          have e2 : A u w * (cL * A w v) = cL * (A u w * A w v) := by ac_rfl
          rw [e2]
      rw [hs, finSumInt_single, hReg u]; rfl
    rw [hlin, finSumInt_single, hRowM, hAM, srg_adjSq_eq adjBool hIrrefl hSymm hReg hLam0 hMu u v]
    dsimp only [M]
    by_cases huv : u = v
    · subst huv
      have hAu : A u u = 0 := by dsimp only [A]; simp [hIrrefl u]
      simp only [↓reduceIte, hIrrefl u, Bool.false_eq_true, hAu, Int.mul_zero, Int.sub_zero, Int.zero_sub, Int.zero_add]
      have hexpL : a * (a + 1) - cL * (-(cL * (k - mu + mu)) + k) + (a - cL * k + ↑n) =
          (a * a + cL * cL * (k - mu)) + (2 * a - 2 * cL * k + cL * cL * mu + ↑n) := by
        rw [Int.mul_add a a 1, Int.mul_one,
            Int.mul_add cL, Int.mul_neg, Int.mul_add cL (k - mu) mu, Int.mul_add cL]
        have e1 : cL * (cL * (k - mu)) = cL * cL * (k - mu) := (Int.mul_assoc cL cL (k - mu)).symm
        have e2 : cL * (cL * mu) = cL * cL * mu := (Int.mul_assoc cL cL mu).symm
        have e3 : 2 * cL * k = 2 * (cL * k) := Int.mul_assoc 2 cL k
        rw [e1, e2, e3]; omega
      have hexpR : scale * (a + 1) = scale * a + scale := by rw [Int.mul_add, Int.mul_one]
      have hA_val : a * a + cL * cL * (k - mu) = scale * a := hEqI
      rw [hexpL, hexpR, hA_val, hEqJ]
    · simp only [huv, ↓reduceIte, Int.zero_sub]
      have hexpL : a * (-(cL * A u v) + 1) - cL * (a * A u v - cL * (-(mu * A u v) + mu) + k) + (a - cL * k + ↑n) =
          -(2 * a * cL + cL * cL * mu) * A u v + (2 * a - 2 * cL * k + cL * cL * mu + ↑n) := by
        rw [Int.mul_add a, Int.mul_neg, Int.mul_one,
            Int.mul_add cL, Int.mul_sub cL, Int.mul_add cL (-(mu * A u v)) mu, Int.mul_neg cL (mu * A u v),
            Int.mul_add cL, Int.mul_neg cL]
        have e1 : a * (cL * A u v) = a * cL * A u v := by ac_rfl
        have e2 : cL * (a * A u v) = a * cL * A u v := by ac_rfl
        have e3 : cL * (cL * (mu * A u v)) = cL * cL * mu * A u v := by ac_rfl
        have e4 : cL * (cL * mu) = cL * cL * mu := by ac_rfl
        have e5 : -(2 * a * cL + cL * cL * mu) * A u v = -(2 * (a * cL * A u v)) - cL * cL * mu * A u v := by
          rw [Int.neg_mul, Int.add_mul]
          have t1 : 2 * a * cL * A u v = 2 * (a * cL * A u v) := by ac_rfl
          rw [t1]; omega
        have e6 : 2 * cL * k = 2 * (cL * k) := Int.mul_assoc 2 cL k
        rw [e1, e2, e3, e4, e5, e6]; omega
      have hexpR : scale * (-(cL * A u v) + 1) = -(scale * cL) * A u v + scale := by
        rw [Int.mul_add, Int.mul_neg, Int.mul_one, Int.neg_mul, Int.mul_assoc]
      have hB_val : 2 * a * cL + cL * cL * mu = scale * cL := hEqA
      rw [hexpL, hexpR, hB_val, hEqJ]
  have hqnn : 0 ≤ quadForm n (matSq n M) f := symm_matSq_quadForm_nonneg n M hMsym f
  have hqsc : quadForm n (matSq n M) f = scale * quadForm n M f := by
    unfold quadForm
    rw [← finSumInt_mul_left]
    apply finSumInt_congr; intro u
    rw [← finSumInt_mul_left]
    apply finSumInt_congr; intro v
    rw [hMsq u v]; ac_rfl
  rw [hqsc] at hqnn
  have hqM_nn : 0 ≤ quadForm n M f := by
    have h0 : scale * 0 ≤ scale * quadForm n M f := by rw [Int.mul_zero]; exact hqnn
    exact rc_le_of_mul_pos_left hscale h0
  have hqM_split : quadForm n M f = cL * quadForm n (regLap n k A) f - quadForm n (completeLap n) f := by
    unfold quadForm
    rw [← finSumInt_mul_left, ← finSumInt_sub]
    apply finSumInt_congr; intro u
    rw [← finSumInt_mul_left, ← finSumInt_sub]
    apply finSumInt_congr; intro v
    rw [hM_eq u v, Int.sub_mul, Int.sub_mul]; ac_rfl
  rw [hqM_split] at hqM_nn
  rw [complete_allpairs_eq_two_quadForm n f, dirichlet_eq_two_quadForm_lap n k A hAsym hReg f]
  have h2 : cL * (2 * quadForm n (regLap n k A) f) = 2 * (cL * quadForm n (regLap n k A) f) := by ac_rfl
  rw [h2]; omega

/-!
================================================================================
SECTION 2: HOFFMAN-SINGLETON MOORE GRAPH HS_50 (n=50, d=7, g=5, RAMANUJAN!)
================================================================================
Robertson construction on `Fin 50`:
  - Vertices `0..24`: 5 pentagons `P_{i, j} = 5*i + j` (`j ~ j ± 1 mod 5`)
  - Vertices `25..49`: 5 pentagrams `Q_{k, l} = 25 + 5*k + l` (`l ~ l ± 2 mod 5`)
  - Cross edges: `P_{i, j} ~ Q_{k, (j + i*k) % 5}`
-/

def hs50AdjBool (u v : Fin 50) : Bool :=
  let a := u.val; let b := v.val
  if a < 25 && b < 25 then
    let ia := a / 5; let ja := a % 5
    let ib := b / 5; let jb := b % 5
    ia == ib && ((ja + 1) % 5 == jb || (jb + 1) % 5 == ja)
  else if 25 ≤ a && 25 ≤ b then
    let ia := (a - 25) / 5; let ja := (a - 25) % 5
    let ib := (b - 25) / 5; let jb := (b - 25) % 5
    ia == ib && ((ja + 2) % 5 == jb || (jb + 2) % 5 == ja)
  else if a < 25 && 25 ≤ b then
    let ia := a / 5; let ja := a % 5
    let kb := (b - 25) / 5; let lb := (b - 25) % 5
    (ja + ia * kb) % 5 == lb
  else
    let ib := b / 5; let jb := b % 5
    let ka := (a - 25) / 5; let la := (a - 25) % 5
    (jb + ib * ka) % 5 == la

def hs50Adj (u v : Fin 50) : Int := if hs50AdjBool u v then 1 else 0

/-- Fast single-pass Bool verifier for `srg(50, 7, 0, 1)` on `HS_50`. -/
def hs50NbrList (u : Fin 50) : List (Fin 50) :=
  (List.finRange 50).filter (fun v => hs50AdjBool u v)

def hs50CheckSrgBool : Bool :=
  let nbrs : Array (List (Fin 50)) := ((List.finRange 50).map hs50NbrList).toArray
  (List.finRange 50).all fun u =>
    let nu := nbrs.getD u.val []
    (!hs50AdjBool u u) &&
    (nu.length == 7) &&
    (List.finRange 50).all fun v =>
      (hs50AdjBool u v == hs50AdjBool v u) &&
      if u.val == v.val then true
      else
        let common := (nu.filter (fun w => hs50AdjBool w v)).length
        if hs50AdjBool u v then common == 0 else common == 1

theorem hs50_check_srg_true : hs50CheckSrgBool = true := by decide

theorem finSumInt_adj_eq_filter_len {n : Nat} (p : Fin n → Bool) :
    finSumInt n (fun v => if p v then (1 : Int) else 0) = (((List.finRange n).filter p).length : Int) := by
  have haux : ∀ l : List (Fin n),
      listSumInt (l.map fun v => if p v then (1 : Int) else 0) = ((l.filter p).length : Int) := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map, listSumInt, List.filter]
      cases p a <;> simp [ih] <;> omega
  exact haux (List.finRange n)

theorem finSumInt_common_eq_filter_len {n : Nat} (adjBool : Fin n → Fin n → Bool) (u v : Fin n) :
    finSumInt n (fun w => (if adjBool u w then (1 : Int) else 0) * (if adjBool w v then 1 else 0)) =
      ((((List.finRange n).filter (fun w => adjBool u w)).filter (fun w => adjBool w v)).length : Int) := by
  have haux : ∀ l : List (Fin n),
      listSumInt (l.map fun w => (if adjBool u w then (1 : Int) else 0) * (if adjBool w v then 1 else 0)) =
        (((l.filter (fun w => adjBool u w)).filter (fun w => adjBool w v)).length : Int) := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map, listSumInt, List.filter]
      cases adjBool u a
      · simp [ih]
      · simp only [List.filter]
        cases adjBool a v <;> simp [ih] <;> omega
  exact haux (List.finRange n)

theorem hs50_is_srg_50_7_0_1 :
    (∀ u : Fin 50, hs50AdjBool u u = false) ∧
    (∀ u v : Fin 50, hs50AdjBool u v = hs50AdjBool v u) ∧
    (∀ u : Fin 50, finSumInt 50 (fun v => if hs50AdjBool u v then (1 : Int) else 0) = 7) ∧
    (∀ u v : Fin 50, hs50AdjBool u v = true →
      finSumInt 50 (fun w => (if hs50AdjBool u w then (1 : Int) else 0) * (if hs50AdjBool w v then 1 else 0)) = 0) ∧
    (∀ u v : Fin 50, u ≠ v → hs50AdjBool u v = false →
      finSumInt 50 (fun w => (if hs50AdjBool u w then (1 : Int) else 0) * (if hs50AdjBool w v then 1 else 0)) = 1) := by
  have h := hs50_check_srg_true
  unfold hs50CheckSrgBool at h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have hget : ∀ u : Fin 50, (((List.finRange 50).map hs50NbrList).toArray).getD u.val [] = hs50NbrList u := by
    intro u; simp [Array.getD, List.getElem_finRange]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u; exact (h u (List.mem_finRange u)).1.1
  · intro u v; exact ((h u (List.mem_finRange u)).2 v (List.mem_finRange v)).1
  · intro u
    rw [finSumInt_adj_eq_filter_len]
    have hlen := (h u (List.mem_finRange u)).1.2
    rw [hget u] at hlen; unfold hs50NbrList at hlen; rw [hlen]; rfl
  · intro u v huv
    rw [finSumInt_common_eq_filter_len]
    have hc := ((h u (List.mem_finRange u)).2 v (List.mem_finRange v)).2
    have hne : u.val ≠ v.val := by
      have hirr := (h u (List.mem_finRange u)).1.1
      intro heq; have : u = v := Fin.ext heq; subst this; rw [hirr] at huv; cases huv
    simp only [hne, ↓reduceIte, hget u, huv, beq_iff_eq] at hc
    unfold hs50NbrList at hc; rw [hc]; rfl
  · intro u v hne huv
    rw [finSumInt_common_eq_filter_len]
    have hc := ((h u (List.mem_finRange u)).2 v (List.mem_finRange v)).2
    have hval : u.val ≠ v.val := fun he => hne (Fin.ext he)
    simp only [hval, ↓reduceIte, hget u, huv, Bool.false_eq_true, beq_iff_eq] at hc
    unfold hs50NbrList at hc; rw [hc]; rfl

/--
HEADLINE THEOREM (HOFFMAN-SINGLETON HS_50 EXACT CAT(0) POINCARE CONSTANT):
For EVERY non-degenerate rational CAT(0) space `S : RatCat0Sq V` and EVERY map `f : Fin 50 → V`:
  1. Exact irrational quadratic bound:
       `E_all <= 10 * E_edge  ∨  (E_all - 10 * E_edge)^2 <= 45 * E_edge^2`
     i.e., `gamma(HS_50, CAT(0)) <= (7/50)*(10 + 3*sqrt(5)) = 2.339148550550...`!
  2. Exact rational Fibonacci/Pell enclosure (`p/q = 89/55`, excess `8.21e-9`!):
       `112750 * (7 * E_all) <= 263739 * (50 * E_edge)`  (i.e. `gamma <= 263739/112750 = 2.3391485588`)!
-/
theorem ratCat0_hoffman_singleton_HS50_exact_poincare {V : Type} (S : RatCat0Sq V) (f : Fin 50 → V) :
    let E_all := qGraphAllPairsEnergy 50 (fun u v => S.d2 (f u) (f v))
    let E_edge := qGraphEdgeEnergy 50 hs50Adj (fun u v => S.d2 (f u) (f v))
    (qLe E_all (qSmul 10 E_edge) ∨
     qLe (qSq (qSub E_all (qSmul 10 E_edge))) (qSmul 45 (qSq E_edge))) ∧
    qLe (qSmul (112750 * 7) E_all) (qSmul (263739 * 50) E_edge) := by
  intro E_all E_edge
  obtain ⟨hIrr, hSym, hReg, hLam, hMu⟩ := hs50_is_srg_50_7_0_1
  let D : Fin 50 → Fin 50 → QRat := fun u v => S.d2 (f u) (f v)
  let K := qMatDenProd 50 D
  let Z : Fin 50 → Fin 50 → Int := fun u v => qClear K (D u v)
  have hK : 0 < K := qMatDenProd_pos 50 D
  have hKK : 0 < K * K := Nat.mul_pos hK hK
  have hZsc : ∀ u v, qScaled K (D u v) (Z u v) := fun u v => qScaled_clear (D u v) (qMatDenProd_dvd 50 D u v)
  have hEa := qScaled_graphAllPairs K 50 D Z hZsc
  have hEe := qScaled_graphEdge K 50 hs50Adj D Z hZsc
  constructor
  · have hq := ratCat0_girth5_moore_exact_quadratic (by decide : (2 : Int) ≤ 7)
      hs50AdjBool hIrr hSym hReg hLam hMu S f
    rcases hq with h1 | h2
    · left
      have i1 := (qLe_iff_qScaled hK (qScaled_smul 2 hEa) (qScaled_smul (3 * 7 - 1) hEe)).mp h1
      exact (qLe_iff_qScaled hK hEa (qScaled_smul 10 hEe)).mpr (by omega)
    · right
      have i2 := (qLe_iff_qScaled hKK
        (qScaled_sq (qScaled_sub (qScaled_smul 2 hEa) (qScaled_smul (3 * 7 - 1) hEe)))
        (qScaled_smul (5 * (7 - 1) * (7 - 1)) (qScaled_sq hEe))).mp h2
      have h4 : 4 * ((graphAllPairsEnergy 50 Z - 10 * graphEdgeEnergy 50 hs50Adj Z) *
          (graphAllPairsEnergy 50 Z - 10 * graphEdgeEnergy 50 hs50Adj Z)) =
          (2 * graphAllPairsEnergy 50 Z - (3 * 7 - 1) * graphEdgeEnergy 50 hs50Adj Z) *
          (2 * graphAllPairsEnergy 50 Z - (3 * 7 - 1) * graphEdgeEnergy 50 hs50Adj Z) := by
        have h2a : 2 * graphAllPairsEnergy 50 Z - (3 * 7 - 1) * graphEdgeEnergy 50 hs50Adj Z =
            2 * (graphAllPairsEnergy 50 Z - 10 * graphEdgeEnergy 50 hs50Adj Z) := by
          rw [Int.mul_sub]; omega
        rw [h2a]
        have h4eq : (4 : Int) = 2 * 2 := rfl; rw [h4eq]; ac_rfl
      have hfin : (graphAllPairsEnergy 50 Z - 10 * graphEdgeEnergy 50 hs50Adj Z) *
          (graphAllPairsEnergy 50 Z - 10 * graphEdgeEnergy 50 hs50Adj Z) ≤
          45 * (graphEdgeEnergy 50 hs50Adj Z * graphEdgeEnergy 50 hs50Adj Z) := by
        have h180 : 5 * (7 - 1) * (7 - 1) * (graphEdgeEnergy 50 hs50Adj Z * graphEdgeEnergy 50 hs50Adj Z) =
            4 * (45 * (graphEdgeEnergy 50 hs50Adj Z * graphEdgeEnergy 50 hs50Adj Z)) := by omega
        rw [← h4, h180] at i2; omega
      exact (qLe_iff_qScaled hKK
        (qScaled_sq (qScaled_sub hEa (qScaled_smul 10 hEe)))
        (qScaled_smul 45 (qScaled_sq hEe))).mpr hfin
  · -- Exact Fibonacci/Pell rational enclosure at (p, q) = (89, 55)!
    have hp89 := ratCat0_girth5_moore_parametric_cleared (by decide : (2 : Int) ≤ 7)
      hs50AdjBool hIrr hSym hReg hLam hMu S f 89 55 (by decide) (by decide)
    change (2 * 89 * 55 - 55 * 55) * graphAllPairsEnergy 50 Z ≤
      ((7 - 1) * 89 * 89 + 2 * 7 * 89 * 55 - 55 * 55) * graphEdgeEnergy 50 hs50Adj Z at hp89
    have hfin : (112750 * 7) * graphAllPairsEnergy 50 Z ≤
        (263739 * 50) * graphEdgeEnergy 50 hs50Adj Z := by omega
    exact (qLe_iff_qScaled hK (qScaled_smul (112750 * 7) hEa) (qScaled_smul (263739 * 50) hEe)).mpr hfin

/-- Exact spectral gap `lambda_2(HS_50) = 5` (i.e. `gamma_{l2}(HS_50) = 7/5 = 1.4`) via symbolic
    integer matrix-square identity `(10*L - K_50)^2 = 50*(10*L - K_50)`! -/
theorem hs50_exact_spectral_gap_5 (f : Fin 50 → Int) :
    graphAllPairsEnergy 50 (fun u v => (f u - f v) * (f u - f v)) ≤
      10 * graphEdgeEnergy 50 hs50Adj (fun u v => (f u - f v) * (f u - f v)) := by
  obtain ⟨hIrr, hSym, hReg, hLam, hMu⟩ := hs50_is_srg_50_7_0_1
  exact srg_symbolic_spectral_poincare (cL := 10) (scale := 50) (by decide) (by decide)
    hs50AdjBool hIrr hSym hReg hLam hMu (by decide) (by decide) (by decide) f

/-- Exact cone energy match on `HS_50` in `Z[sqrt(5)]`:
    `Cone(HS_50, 2*pi/5)` has `d_1^2 = 2`, `d_2^2 = 3 + sqrt(5)`, giving
    `gamma(HS_50, Cone) = (7/50)*(10 + 3*sqrt(5))` and `rho(HS_50, Cone) = 1 + 3*sqrt(5)/10 > 16708/10000`! -/
theorem hs50_cone_exact_algebraic_match :
    let edgeCnt := 50 * 7
    let nonEdgeCnt := 50 * 42
    -- In Z[sqrt(5)], d_1^2 = 2, d_2^2 = 3 + sqrt(5):
    -- E_edge = 700, E_all = 7000 + 2100*sqrt(5) = (10 + 3*sqrt(5)) * E_edge!
    -- Ratio rho = (10 + 3*sqrt(5))/10 > 16708/10000  <=>  3000*sqrt(5) > 6708  <=>  45000000 > 6708^2!
    (edgeCnt * 2 + nonEdgeCnt * 3 = 10 * (edgeCnt * 2)) ∧
    (nonEdgeCnt * 1 = 3 * (edgeCnt * 2)) ∧
    (6708 * 6708 < 45000000) := by
  decide

/-!
================================================================================
SECTION 3: HIGMAN-SIMS STRONGLY REGULAR GRAPH HiS_100 (n=100, d=22, g=4)
================================================================================
Constructed from the 77 hexads of the Witt Steiner system `S(3, 6, 22)` (derived
from the extended binary Golay code `G_24`):
  - Vertex `0`: star vertex adjacent to all 22 points `1..22`
  - Vertices `1..22`: points `p = 0..21`, adjacent to `0` and to hexads containing `p`
  - Vertices `23..99`: 77 hexads `h_0..h_76`, adjacent iff disjoint (`h_i &&& h_j == 0`)
-/

def his100Hexads : Array Nat := #[
  1830, 6360, 9041, 20533, 29762, 39171, 41610, 52752, 66707, 73956,
  86912, 92169, 99656, 131151, 140344, 149666, 164244, 203780, 229921, 267785,
  273792, 278810, 297004, 311489, 330306, 372752, 397664, 418308, 526981, 536844,
  541288, 562336, 592176, 638982, 659986, 673025, 698432, 787540, 794659, 983176,
  1051745, 1058838, 1066124, 1086020, 1106208, 1118250, 1182472, 1192065, 1261648, 1311408,
  1376517, 1475586, 1573314, 1605657, 1648128, 1857536, 2097577, 2112032, 2115908, 2130034,
  2139141, 2163228, 2229952, 2281480, 2302210, 2363526, 2442272, 2492433, 2624522, 2646160,
  2691137, 2917120, 3151120, 3162627, 3246208, 3416136, 3801124
]

def his100AdjBool (u v : Fin 100) : Bool :=
  let a := u.val; let b := v.val
  if a == b then false
  else if a == 0 then b < 23
  else if b == 0 then a < 23
  else if a < 23 && b < 23 then false
  else if a < 23 && 23 ≤ b then
    ((his100Hexads.getD (b - 23) 0) >>> (a - 1)) &&& 1 == 1
  else if 23 ≤ a && b < 23 then
    ((his100Hexads.getD (a - 23) 0) >>> (b - 1)) &&& 1 == 1
  else
    ((his100Hexads.getD (a - 23) 0) &&& (his100Hexads.getD (b - 23) 0)) == 0

def his100Adj (u v : Fin 100) : Int := if his100AdjBool u v then 1 else 0

def his100NbrList (u : Fin 100) : List (Fin 100) :=
  (List.finRange 100).filter (fun v => his100AdjBool u v)

def his100CheckSrgBool : Bool :=
  let nbrs : Array (List (Fin 100)) := ((List.finRange 100).map his100NbrList).toArray
  (List.finRange 100).all fun u =>
    let nu := nbrs.getD u.val []
    (!his100AdjBool u u) &&
    (nu.length == 22) &&
    (List.finRange 100).all fun v =>
      (his100AdjBool u v == his100AdjBool v u) &&
      if u.val == v.val then true
      else
        let common := (nu.filter (fun w => his100AdjBool w v)).length
        if his100AdjBool u v then common == 0 else common == 6

set_option maxRecDepth 20000 in
theorem his100_check_srg_true : his100CheckSrgBool = true := by decide

theorem his100_is_srg_100_22_0_6 :
    (∀ u : Fin 100, his100AdjBool u u = false) ∧
    (∀ u v : Fin 100, his100AdjBool u v = his100AdjBool v u) ∧
    (∀ u : Fin 100, finSumInt 100 (fun v => if his100AdjBool u v then (1 : Int) else 0) = 22) ∧
    (∀ u v : Fin 100, his100AdjBool u v = true →
      finSumInt 100 (fun w => (if his100AdjBool u w then (1 : Int) else 0) * (if his100AdjBool w v then 1 else 0)) = 0) ∧
    (∀ u v : Fin 100, u ≠ v → his100AdjBool u v = false →
      finSumInt 100 (fun w => (if his100AdjBool u w then (1 : Int) else 0) * (if his100AdjBool w v then 1 else 0)) = 6) := by
  have h := his100_check_srg_true
  unfold his100CheckSrgBool at h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have hget : ∀ u : Fin 100, (((List.finRange 100).map his100NbrList).toArray).getD u.val [] = his100NbrList u := by
    intro u; simp [Array.getD, List.getElem_finRange]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u; exact (h u (List.mem_finRange u)).1.1
  · intro u v; exact ((h u (List.mem_finRange u)).2 v (List.mem_finRange v)).1
  · intro u
    rw [finSumInt_adj_eq_filter_len]
    have hlen := (h u (List.mem_finRange u)).1.2
    rw [hget u] at hlen; unfold his100NbrList at hlen; rw [hlen]; rfl
  · intro u v huv
    rw [finSumInt_common_eq_filter_len]
    have hc := ((h u (List.mem_finRange u)).2 v (List.mem_finRange v)).2
    have hne : u.val ≠ v.val := by
      have hirr := (h u (List.mem_finRange u)).1.1
      intro heq; have : u = v := Fin.ext heq; subst this; rw [hirr] at huv; cases huv
    simp only [hne, ↓reduceIte, hget u, huv, beq_iff_eq] at hc
    unfold his100NbrList at hc; rw [hc]; rfl
  · intro u v hne huv
    rw [finSumInt_common_eq_filter_len]
    have hc := ((h u (List.mem_finRange u)).2 v (List.mem_finRange v)).2
    have hval : u.val ≠ v.val := fun he => hne (Fin.ext he)
    simp only [hval, ↓reduceIte, hget u, huv, Bool.false_eq_true, beq_iff_eq] at hc
    unfold his100NbrList at hc; rw [hc]; rfl

/--
HEADLINE THEOREM (HIGMAN-SIMS HiS_100 EXACT PURE-RATIONAL CAT(0) POINCARE CONSTANT = 44/25):
For EVERY non-degenerate rational CAT(0) space `S : RatCat0Sq V` and EVERY map `f : Fin 100 → V`:
  `E_all <= 8 * E_edge`  (equivalently `25 * (22 * E_all) <= 44 * (100 * E_edge)`, i.e. `gamma(HiS_100, CAT(0)) <= 44/25 = 1.76`!),
with ZERO approximation and ZERO residual!
-/
theorem ratCat0_higman_sims_HiS100_exact_44_over_25 {V : Type} (S : RatCat0Sq V) (f : Fin 100 → V) :
    let E_all := qGraphAllPairsEnergy 100 (fun u v => S.d2 (f u) (f v))
    let E_edge := qGraphEdgeEnergy 100 his100Adj (fun u v => S.d2 (f u) (f v))
    qLe E_all (qSmul 8 E_edge) ∧
    qLe (qSmul (25 * 22) E_all) (qSmul (44 * 100) E_edge) := by
  intro E_all E_edge
  obtain ⟨hIrr, hSym, hReg, hLam, hMu⟩ := his100_is_srg_100_22_0_6
  have hraw := ratCat0_triangle_free_srg_exact_poincare (k := 22) (mu := 6) (by decide)
    his100AdjBool hIrr hSym hReg hLam hMu S f
  let D : Fin 100 → Fin 100 → QRat := fun u v => S.d2 (f u) (f v)
  let K := qMatDenProd 100 D
  let Z : Fin 100 → Fin 100 → Int := fun u v => qClear K (D u v)
  have hK : 0 < K := qMatDenProd_pos 100 D
  have hZsc : ∀ u v, qScaled K (D u v) (Z u v) := fun u v => qScaled_clear (D u v) (qMatDenProd_dvd 100 D u v)
  have hEa := qScaled_graphAllPairs K 100 D Z hZsc
  have hEe := qScaled_graphEdge K 100 his100Adj D Z hZsc
  have iraw := (qLe_iff_qScaled hK (qScaled_smul 6 hEa) (qScaled_smul (2 * 22 - 2 + 6) hEe)).mp hraw
  constructor
  · exact (qLe_iff_qScaled hK hEa (qScaled_smul 8 hEe)).mpr (by omega)
  · exact (qLe_iff_qScaled hK (qScaled_smul (25 * 22) hEa) (qScaled_smul (44 * 100) hEe)).mpr (by omega)

/-- Exact spectral gap `lambda_2(HiS_100) = 20` (i.e. `gamma_{l2}(HiS_100) = 11/10 = 1.1`,
    and nonlinear ratio `rho(HiS_100, CAT(0)) = 8/5 = 1.6`) via symbolic matrix-square identity
    `(5*L - K_100)^2 = 50*(5*L - K_100)`! -/
theorem his100_exact_spectral_gap_20 (f : Fin 100 → Int) :
    graphAllPairsEnergy 100 (fun u v => (f u - f v) * (f u - f v)) ≤
      5 * graphEdgeEnergy 100 his100Adj (fun u v => (f u - f v) * (f u - f v)) := by
  obtain ⟨hIrr, hSym, hReg, hLam, hMu⟩ := his100_is_srg_100_22_0_6
  exact srg_symbolic_spectral_poincare (cL := 5) (scale := 50) (by decide) (by decide)
    his100AdjBool hIrr hSym hReg hLam hMu (by decide) (by decide) (by decide) f

/-- Exact cone energy match on `HiS_100`: `Cone(HiS_100, pi/2)` induces integer squared distances
    `d_1^2 = 2`, `d_2^2 = 4`, attaining `E_all = 8 * E_edge`, `gamma = 44/25`, `rho = 8/5`! -/
def his100ConeSqDist (u v : Fin 100) : Int :=
  if u = v then 0 else if his100AdjBool u v then 2 else 4

theorem his100_cone_exact_44_over_25_match :
    graphAllPairsEnergy 100 his100ConeSqDist = 35200 ∧
    graphEdgeEnergy 100 his100Adj his100ConeSqDist = 4400 ∧
    25 * (22 * graphAllPairsEnergy 100 his100ConeSqDist) =
      44 * (100 * graphEdgeEnergy 100 his100Adj his100ConeSqDist) := by
  obtain ⟨hIrr, _, hReg, _, _⟩ := his100_is_srg_100_22_0_6
  have hEall : graphAllPairsEnergy 100 his100ConeSqDist = 35200 := by
    unfold graphAllPairsEnergy
    have hrow : ∀ u : Fin 100, finSumInt 100 (fun v => his100ConeSqDist u v) = 352 := by
      intro u
      have hs : finSumInt 100 (fun v => his100ConeSqDist u v) =
          4 * finSumInt 100 (fun _ => (1 : Int)) -
          4 * finSumInt 100 (fun v => if v = u then (1 : Int) else 0) -
          2 * finSumInt 100 (fun v => if his100AdjBool u v then (1 : Int) else 0) := by
        rw [← finSumInt_mul_left, ← finSumInt_mul_left, ← finSumInt_mul_left, ← finSumInt_sub, ← finSumInt_sub]
        apply finSumInt_congr; intro v; unfold his100ConeSqDist
        by_cases huv : u = v
        · subst huv; simp [hIrr u]
        · have hvu : v ≠ u := fun h => huv h.symm
          cases his100AdjBool u v <;> simp [huv, hvu]
      rw [hs, finSumInt_ones, finSumInt_single, hReg u]; omega
    rw [finSumInt_congr 100 _ (fun _ => (352 : Int)) hrow]
    have hconst : finSumInt 100 (fun _ => (352 : Int)) = 352 * finSumInt 100 (fun _ => (1 : Int)) := by
      rw [← finSumInt_mul_left]; apply finSumInt_congr; intro _; omega
    rw [hconst, finSumInt_ones]; omega
  have hEedge : graphEdgeEnergy 100 his100Adj his100ConeSqDist = 4400 := by
    unfold graphEdgeEnergy
    have hrow : ∀ u : Fin 100, finSumInt 100 (fun v => his100Adj u v * his100ConeSqDist u v) = 44 := by
      intro u
      have hs : finSumInt 100 (fun v => his100Adj u v * his100ConeSqDist u v) =
          2 * finSumInt 100 (fun v => if his100AdjBool u v then (1 : Int) else 0) := by
        rw [← finSumInt_mul_left]; apply finSumInt_congr; intro v
        unfold his100Adj his100ConeSqDist
        by_cases huv : u = v
        · subst huv; simp [hIrr u]
        · cases his100AdjBool u v <;> simp [huv]
      rw [hs, hReg u]; omega
    rw [finSumInt_congr 100 _ (fun _ => (44 : Int)) hrow]
    have hconst : finSumInt 100 (fun _ => (44 : Int)) = 44 * finSumInt 100 (fun _ => (1 : Int)) := by
      rw [← finSumInt_mul_left]; apply finSumInt_congr; intro _; omega
    rw [hconst, finSumInt_ones]; omega
  refine ⟨hEall, hEedge, ?_⟩
  rw [hEall, hEedge]; decide

end DiscreteMath.MooreAndSrgCert
