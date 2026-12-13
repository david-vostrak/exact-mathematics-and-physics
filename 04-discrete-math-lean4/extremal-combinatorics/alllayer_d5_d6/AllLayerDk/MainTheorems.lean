-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import AllLayerDk.SOS4

/-!
# General All-Layer `D₅`-Free and `D₆`-Free Upper Bounds in the Boolean Lattice

Choice-free (`Init`-only, zero Mathlib) formalization of:
1. `lambda5_free_lubell_bound`: Every `Λ₅`-free family `G ⊆ 2^U \ {∅}` (`|U| = m ≥ 4`)
   satisfies `lubell U G ≤ 9 / 4 + 1 / (2 * (m - 3))`.
2. `lambda6_free_lubell_bound`: Every `Λ₆`-free family `G ⊆ 2^U \ {∅}` (`|U| = m ≥ 4`)
   satisfies `lubell U G ≤ 81 / 32 + 25 / (72 * (m - 3))`.
3. `alllayer_d5_free_card_bound`: For every finite `n ≥ 1` and every weak `D₅`-free
   family `F ⊆ 2^[n]` across all layers `0 ≤ |S| ≤ n`,
   `|F| ≤ (13 / 4 + 28 / n) * choose n (n / 2)`, improving Griggs-Li-Lu (2012) (`10 / 3`)
   by `-1 / 12` in the leading constant (strictly below `10 / 3` for all `n ≥ 337`).
4. `alllayer_d6_free_card_bound`: For every finite `n ≥ 1` and every weak `D₆`-free
   family `F ⊆ 2^[n]` across all layers `0 ≤ |S| ≤ n`,
   `|F| ≤ (113 / 32 + 24 / n) * choose n (n / 2)`, improving Griggs-Li-Lu (2012) (`11 / 3`)
   by `-13 / 96` in the leading constant (strictly below `11 / 3` for all `n ≥ 178`).
5. Explicit finite non-vacuity, separation, and rejection probes for `D₅` and `D₆`.
-/

namespace AllLayerDk

/-! ## Canonical 1-Element and 2-Element Subset Helpers -/

/-- Canonical pair subset `{x, y}` in the sublist order of `U`. -/
def pairInU (U : List Nat) (x y : Nat) : List Nat :=
  U.filter (fun z => decide (z = x) || decide (z = y))

theorem pairInU_symm (U : List Nat) (x y : Nat) : pairInU U x y = pairInU U y x := by
  unfold pairInU
  congr 1; funext z; cases decide (z = x) <;> cases decide (z = y) <;> rfl

theorem pairInU_mem_powerset (U : List Nat) (x y : Nat) : pairInU U x y ∈ powerset U :=
  filter_mem_powerset U _

theorem pairInU_of_sublist2 {U : List Nat} (hU : U.Nodup) {a b : Nat}
    (hsub : [a, b] ∈ powerset U) : pairInU U a b = [a, b] := by
  apply powerset_ext hU (pairInU_mem_powerset U a b) hsub
  intro z
  simp only [pairInU, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · exact fun h => h.2
  · rintro (hz | hz)
    · exact ⟨powerset_subset hsub z (hz ▸ List.mem_cons_self ..), Or.inl hz⟩
    · exact ⟨powerset_subset hsub z (hz ▸ List.mem_cons_of_mem a (List.mem_cons_self ..)), Or.inr hz⟩

/-- Induced vertex coloring `col` and symmetric irreflexive edge predicate `edge` of a family `G` on `U`. -/
def familyCol (G : List Nat → Bool) (x : Nat) : Bool := G [x]

def familyEdge (U : List Nat) (G : List Nat → Bool) (x y : Nat) : Bool :=
  if x == y then false else G (pairInU U x y)

theorem familyEdge_symm (U : List Nat) (G : List Nat → Bool) (x y : Nat) :
    familyEdge U G x y = familyEdge U G y x := by
  unfold familyEdge
  by_cases h : x = y
  · subst h; rfl
  · have h1 : (x == y) = false := beq_false_of_ne h
    have h2 : (y == x) = false := beq_false_of_ne (Ne.symm h)
    rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, pairInU_symm]

theorem familyEdge_irrefl (U : List Nat) (G : List Nat → Bool) (x : Nat) :
    familyEdge U G x x = false := by
  unfold familyEdge
  have h : (x == x) = true := beq_iff_eq.mpr rfl
  rw [h]; rfl

/-- Helper: strict subset of a canonical sublist `R ∈ powerset U` belongs to `powerset U` and `strictSubB`. -/
theorem mem_powerset_trans {U R S : List Nat} (hR : R ∈ powerset U) (hS : S ∈ powerset R) :
    S ∈ powerset U :=
  (mem_powerset_iff U S).mpr (((mem_powerset_iff R S).mp hS).trans ((mem_powerset_iff U R).mp hR))

/-- Helper: if `S ∈ powerset R`, `R ∈ powerset U`, `U.Nodup`, and `S.length < R.length`,
    then `strictSubB S R = true`. -/
theorem strictSubB_of_mem_powerset_lt {R S : List Nat} (hS : S ∈ powerset R) (hlt : S.length < R.length) :
    strictSubB S R = true := by
  unfold strictSubB
  simp [(subsetB_eq_true S R).mpr (powerset_subset hS), hlt]

/-- Helper: if `S ∈ powerset U` has `S.length ≤ R.length` and both `S` and `R` lie on chain `π`,
    then `S ∈ powerset R`. -/
theorem mem_powerset_of_onChain_le {U R S π : List Nat} (hU : U.Nodup)
    (hπ : π ∈ perms U) (hR : R ∈ powerset U) (hS : S ∈ powerset U)
    (honR : onChain π R = true) (honS : onChain π S = true) (hle : S.length ≤ R.length) :
    S ∈ powerset R := by
  have pR := (onChain_perm_take hU hπ hR).mp honR
  have pS := (onChain_perm_take hU hπ hS).mp honS
  have hsub : ∀ x, x ∈ S → x ∈ R := by
    intro x hxS
    have h1 : x ∈ π.take S.length := pS.mem_iff.mpr hxS
    have htk : (π.take S.length).Sublist (π.take R.length) := by
      have : π.take S.length = (π.take R.length).take S.length := by
        rw [List.take_take, Nat.min_eq_left hle]
      rw [this]; exact List.take_sublist _ _
    exact pR.mem_iff.mp (htk.subset h1)
  exact mem_powerset_of_subsetB hU hR hS ((subsetB_eq_true S R).mpr hsub)

/-- Helper: for any `R ∈ powerset U`, `π1 ∈ perms R`, `π2 ∈ perms (complU U R)`,
    a set `S ∈ powerset U` with `R.length + 1 ≤ S.length` lies on `π1 ++ π2` iff
    `R ⊂ S` and `diffU S R` lies on `π2`. -/
theorem hits_ge_depends_only_on_suffix {U R π1 π2 : List Nat} (hU : U.Nodup)
    (hR : R ∈ powerset U) (hπ1 : π1 ∈ perms R) (hπ2 : π2 ∈ perms (complU U R))
    (G : List Nat → Bool) :
    let Gge := (powerset U).filter (fun S => G S && decide (R.length + 1 ≤ S.length))
    let Gup := (powerset (complU U R)).filter (upwardShift U R G)
    Gge.any (fun S => onChain (π1 ++ π2) S) = Gup.any (fun T => onChain π2 T) := by
  intro Gge Gup
  have hπU := append_mem_perms hU hR hπ1 hπ2
  have honR : onChain (π1 ++ π2) R = true := by
    have hp1 := (mem_perms_iff R π1).mp hπ1
    exact (onChain_perm_take hU hπU hR).mpr (by rw [← hp1.length_eq, List.take_left]; exact hp1)
  apply Bool.eq_iff_iff.mpr
  dsimp only [Gge, Gup]
  simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨S, ⟨hSp, hGS, hSlen⟩, honS⟩
    have hRsubS : ∀ x, x ∈ R → x ∈ S := by
      have hsub := mem_powerset_of_onChain_le hU hπU hSp hR honS honR (by omega)
      exact powerset_subset hsub
    let T := diffU S R
    have hTp : T ∈ powerset (complU U R) := by
      have hTU : T ∈ powerset U := (mem_powerset_iff U T).mpr ((List.filter_sublist).trans ((mem_powerset_iff U S).mp hSp))
      exact mem_powerset_of_subsetB hU (complU_mem_powerset U R) hTU
        ((subsetB_eq_true _ _).mpr (fun z hz => by
          rcases (mem_diffU_iff z).mp hz with ⟨hzS, hznR⟩
          exact (mem_complU_iff z).mpr ⟨powerset_subset hSp z hzS, hznR⟩))
    have hunion : unionU U R T = S := by
      apply powerset_ext hU (unionU_mem_powerset U R T) hSp
      intro z; rw [mem_unionU_iff]
      have hzT : z ∈ T ↔ z ∈ S ∧ z ∉ R := mem_diffU_iff z
      rw [hzT]
      constructor
      · rintro ⟨_, hzR | ⟨hzS, _⟩⟩; exact hRsubS z hzR; exact hzS
      · intro hzS; refine ⟨powerset_subset hSp z hzS, ?_⟩
        by_cases hzR : z ∈ R; exact Or.inl hzR; exact Or.inr ⟨hzS, hzR⟩
    have hTne : T ≠ [] := by
      intro hnil
      have hlen := length_unionU_disjoint hU hR hTp
      rw [hunion, hnil] at hlen; simp at hlen; omega
    have hGT : upwardShift U R G T = true := by
      simp only [upwardShift, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      exact ⟨hTne, hunion ▸ hGS⟩
    have honT : onChain π2 T = true := by
      rw [← onChain_append_unionU hU hR hTp hπ1 hπ2, hunion]; exact honS
    exact ⟨T, ⟨hTp, hGT⟩, honT⟩
  · rintro ⟨T, ⟨hTp, hGT⟩, honT⟩
    simp only [upwardShift, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hGT
    have hTpos : 1 ≤ T.length := by cases T with | nil => exact absurd rfl hGT.1 | cons _ _ => simp
    have hlen := length_unionU_disjoint hU hR hTp
    refine ⟨unionU U R T, ⟨unionU_mem_powerset U R T, hGT.2, by omega⟩, ?_⟩
    rw [onChain_append_unionU hU hR hTp hπ1 hπ2]; exact honT

/-- Helper: when a chain `π1 ++ π2` (`π1 ∈ perms R`, `π2 ∈ perms (complU U R)`) avoids all
    sets of size `≥ R.length + 1` in `G`, `chainHits U G (π1 ++ π2) = chainHits R G π1`. -/
theorem chainHits_eq_prefix_when_no_high {U R π1 π2 : List Nat} (hU : U.Nodup)
    (hR : R ∈ powerset U) (hπ1 : π1 ∈ perms R) (hπ2 : π2 ∈ perms (complU U R))
    (G : List Nat → Bool)
    (hno : ((powerset U).filter (fun S => G S && decide (R.length + 1 ≤ S.length))).any (fun S => onChain (π1 ++ π2) S) = false) :
    chainHits U G (π1 ++ π2) = chainHits R G π1 := by
  have hπU := append_mem_perms hU hR hπ1 hπ2
  have honR : onChain (π1 ++ π2) R = true := by
    have hp1 := (mem_perms_iff R π1).mp hπ1
    exact (onChain_perm_take hU hπU hR).mpr (by rw [← hp1.length_eq, List.take_left]; exact hp1)
  have hperm : (((powerset U).filter G).filter (fun S => onChain (π1 ++ π2) S)).Perm
      (((powerset R).filter G).filter (fun S => onChain π1 S)) := by
    rw [perm_ext_iff_of_nodup' (((nodup_powerset hU).filter G).filter _)
          (((nodup_powerset (powerset_nodup_elem hU hR)).filter G).filter _)]
    intro S
    simp only [List.mem_filter]
    constructor
    · rintro ⟨⟨hSp, hGS⟩, honS⟩
      have hSle : S.length ≤ R.length := by
        by_cases hgt : R.length + 1 ≤ S.length
        · exfalso
          have hbad := List.any_eq_false.mp hno S (List.mem_filter.mpr ⟨hSp, by simp [hGS, hgt]⟩)
          exact hbad honS
        · omega
      have hSR : S ∈ powerset R := mem_powerset_of_onChain_le hU hπU hR hSp honR honS hSle
      rw [onChain_append_sub hSR hπ1] at honS
      exact ⟨⟨hSR, hGS⟩, honS⟩
    · rintro ⟨⟨hSR, hGS⟩, hon1⟩
      have hSU : S ∈ powerset U := mem_powerset_trans hR hSR
      rw [← onChain_append_sub hSR hπ1 (π2 := π2)] at hon1
      exact ⟨⟨hSU, hGS⟩, hon1⟩
  exact hperm.length_eq

/-- Helper: exact count of proper nonempty subsets of `R` in `G` is `< k` whenever `R` has a
    superset `M ∈ G` (including `M = R`) and `IsLambdaKFree U k G`. -/
theorem proper_subsets_lt_of_superset {U R M : List Nat} (hU : U.Nodup)
    (hR : R ∈ powerset U) (hM : M ∈ powerset U) (hRM : subsetB R M = true)
    {k : Nat} {G : List Nat → Bool} (hLk : IsLambdaKFree U k G) (hGM : G M = true) :
    ((powerset R).filter (fun S => G S && decide (S.length < R.length))).length < k := by
  have hLkM := hLk.2 M hM hGM
  let L1 := (powerset R).filter (fun S => G S && decide (S.length < R.length))
  let L2 := (powerset U).filter (fun B => G B && strictSubB B M)
  have hsub : ∀ S, S ∈ L1 → S ∈ L2 := by
    intro S hS
    rcases List.mem_filter.mp hS with ⟨hSR, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hSU : S ∈ powerset U := mem_powerset_trans hR hSR
    have hRM' : R ∈ powerset M := mem_powerset_of_subsetB hU hM hR hRM
    have hSM : ∀ x, x ∈ S → x ∈ M := fun x hx => (subsetB_eq_true R M).mp hRM x (powerset_subset hSR x hx)
    have hRleM : R.length ≤ M.length := powerset_length_le hRM'
    have hst : strictSubB S M = true := by
      unfold strictSubB; simp [(subsetB_eq_true S M).mpr hSM, Nat.lt_of_lt_of_le hcond.2 hRleM]
    exact List.mem_filter.mpr ⟨hSU, by simp [hcond.1, hst]⟩
  have hle_len : ∀ (A' B' : List (List Nat)), A'.Nodup → (∀ x, x ∈ A' → x ∈ B') → A'.length ≤ B'.length := by
    intro A'; induction A' with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro B' hnd hs
      rcases List.nodup_cons.mp hnd with ⟨han, has⟩
      have haB : a ∈ B' := hs a (List.mem_cons_self ..)
      let B2 := B'.filter (fun y => decide (y ≠ a))
      have hsub' : ∀ x, x ∈ as → x ∈ B2 := fun x hx =>
        List.mem_filter.mpr ⟨hs x (List.mem_cons_of_mem a hx), decide_eq_true (fun h => han (h ▸ hx))⟩
      have h1 := ih B2 has hsub'
      have hlt : B2.length < B'.length := by
        have hgen : ∀ (L : List (List Nat)), a ∈ L → (L.filter (fun y => decide (y ≠ a))).length < L.length := by
          intro L; induction L with
          | nil => intro h; exact absurd h List.not_mem_nil
          | cons y ys ihy =>
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hys
            · have hfl : ((a :: ys).filter (fun z => decide (z ≠ a))) = ys.filter (fun z => decide (z ≠ a)) := by
                rw [List.filter_cons]; simp
              rw [hfl, List.length_cons]
              have := List.length_filter_le (fun z => decide (z ≠ a)) ys; omega
            · have hlt' := ihy hys
              rw [List.filter_cons, List.length_cons]
              cases decide (y ≠ a)
              · simp only [Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [↓reduceIte, List.length_cons]; omega
        exact hgen B' haB
      simp only [List.length_cons]; omega
  have hlen := hle_len L1 L2 ((nodup_powerset (powerset_nodup_elem hU hR)).filter _) hsub
  dsimp only [L1, L2] at hlen; omega

/-! ## Auxiliary Algebraic Helpers for Filter Splitting and Certificate Dominance -/

theorem sumQ_filter_split {α : Type} (L : List α) (p : α → Bool) (f : α → Q) :
    sumQ (L.filter p) f + sumQ (L.filter (fun x => !p x)) f ≈ sumQ L f := by
  induction L with
  | nil => exact Q.zero_add 0
  | cons x xs ih =>
    simp only [List.filter_cons, sumQ]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact Q.eq_trans (Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _))
        (Q.add_congr (Q.add_comm _ _) (Q.eq_refl _)))
        (Q.eq_trans (Q.add_assoc _ _ _) (Q.add_congr (Q.eq_refl _) ih))
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact Q.eq_trans (Q.add_assoc _ _ _) (Q.add_congr (Q.eq_refl _) ih)

theorem q_mul_divNat_cancel (k : Nat) (hk : 0 < k) (z : Q) :
    Q.ofNat k * Q.divNat z k hk ≈ z := by
  show ((k : Int) * z.num) * (z.den : Int) = z.num * ((1 * (z.den * k) : Nat) : Int)
  simp only [Nat.one_mul, Int.natCast_mul]; ac_rfl

theorem phi5Scaled_ge_192 (s : Nat) (h : s ≤ 4) : (192 : Int) ≤ phi5Scaled s := by
  unfold phi5Scaled
  rw [beq_false_of_ne (by omega : s ≠ 5)]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases (s == 4) <;> simp <;> omega

theorem phi5Scaled_ge_lubell (s : Nat) (g3 : Bool) (hle6 : s ≤ 6) (h : g3 = true → s ≤ 4) :
    ((2 * s + 6 * bNat g3 : Nat) : Int) * 16 ≤ phi5Scaled s := by
  unfold phi5Scaled
  cases g3
  · simp only [bNat, Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : s = 4
    · subst h4; decide
    · by_cases h5 : s = 5
      · subst h5; decide
      · rw [beq_false_of_ne h4, beq_false_of_ne h5]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have hs4 := h rfl
    simp only [bNat, ↓reduceIte]
    rw [beq_false_of_ne (by omega : s ≠ 5)]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : s = 4
    · subst h4; decide
    · rw [beq_false_of_ne h4]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem psi6Scaled12_ge_24 (c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 : Bool)
    (h : (bNat c0 + bNat c1 + bNat c2 + bNat c3) +
         (bNat e01 + bNat e02 + bNat e03 + bNat e12 + bNat e13 + bNat e23) ≤ 5) :
    (24 : Int) ≤ psi6Scaled12 c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 := by
  unfold psi6Scaled12; dsimp only
  generalize bNat c0 + bNat c1 + bNat c2 + bNat c3 = s1 at h ⊢
  generalize bNat e01 + bNat e02 + bNat e03 + bNat e12 + bNat e13 + bNat e23 = s2 at h ⊢
  have hnot6 : ¬(6 ≤ s1 + s2) := by omega
  simp only [hnot6, ↓reduceIte]
  split <;> omega

theorem psi6Scaled12_ge_lubell (c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 g4 : Bool) (s3 : Nat)
    (hs3_tok : s3 ≤
      (if bNat c0 + bNat c1 + bNat c2 + bNat e01 + bNat e02 + bNat e12 ≤ 5 then 1 else 0) +
      (if bNat c0 + bNat c1 + bNat c3 + bNat e01 + bNat e03 + bNat e13 ≤ 5 then 1 else 0) +
      (if bNat c0 + bNat c2 + bNat c3 + bNat e02 + bNat e03 + bNat e23 ≤ 5 then 1 else 0) +
      (if bNat c1 + bNat c2 + bNat c3 + bNat e12 + bNat e13 + bNat e23 ≤ 5 then 1 else 0))
    (hg4 : g4 = true → (bNat c0 + bNat c1 + bNat c2 + bNat c3) +
         (bNat e01 + bNat e02 + bNat e03 + bNat e12 + bNat e13 + bNat e23) + s3 ≤ 5) :
    ((3 * (bNat c0 + bNat c1 + bNat c2 + bNat c3) +
      2 * (bNat e01 + bNat e02 + bNat e03 + bNat e12 + bNat e13 + bNat e23) +
      3 * s3 + 12 * bNat g4 : Nat) : Int) ≤
    psi6Scaled12 c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 := by
  unfold psi6Scaled12; dsimp only
  generalize bNat c0 + bNat c1 + bNat c2 + bNat c3 = s1 at hg4 ⊢
  generalize bNat e01 + bNat e02 + bNat e03 + bNat e12 + bNat e13 + bNat e23 = s2 at hg4 ⊢
  generalize (if bNat c0 + bNat c1 + bNat c2 + bNat e01 + bNat e02 + bNat e12 ≤ 5 then 1 else 0) +
      (if bNat c0 + bNat c1 + bNat c3 + bNat e01 + bNat e03 + bNat e13 ≤ 5 then 1 else 0) +
      (if bNat c0 + bNat c2 + bNat c3 + bNat e02 + bNat e03 + bNat e23 ≤ 5 then 1 else 0) +
      (if bNat c1 + bNat c2 + bNat c3 + bNat e12 + bNat e13 + bNat e23 ≤ 5 then 1 else 0) = tok at hs3_tok ⊢
  by_cases h6 : 6 ≤ s1 + s2
  · simp only [h6, ↓reduceIte]
    cases g4
    · simp only [bNat, Bool.false_eq_true, ↓reduceIte]; omega
    · have := hg4 rfl; omega
  · simp only [h6, ↓reduceIte]
    cases g4
    · simp only [bNat, Bool.false_eq_true, ↓reduceIte]
      split <;> (split <;> omega)
    · have hle5 := hg4 rfl
      simp only [bNat, ↓reduceIte]
      have hml := Nat.min_le_left tok (5 - (s1 + s2))
      have hmr := Nat.min_le_right tok (5 - (s1 + s2))
      have hm : s3 ≤ Nat.min tok (5 - (s1 + s2)) := Nat.le_min.mpr ⟨hs3_tok, by omega⟩
      split <;> (split <;> omega)

/-! ## `Λ₅`-Free Lubell Bound (`≤ 9/4 + 1/(2(m-3))`) -/

/-- Exact evaluation of `6 * lubell [a, b, c] G` and strict-subset count on a 3-subset `T = [a, b, c]`. -/
theorem triple_lubell_and_count {U : List Nat} (hU : U.Nodup) {a b c : Nat}
    (hT : [a, b, c] ∈ powerset U) {G : List Nat → Bool} (hG0 : G [] = false) :
    let col := familyCol G
    let edge := familyEdge U G
    let s := bNat (col a) + bNat (col b) + bNat (col c) +
             bNat (edge a b) + bNat (edge a c) + bNat (edge b c)
    (Q.ofNat 6 * lubell [a, b, c] G ≈ Q.ofNat (2 * s + 6 * bNat (G [a, b, c]))) ∧
    ((powerset [a, b, c]).filter (fun S => G S && decide (S.length < 3))).length = s := by
  intro col edge s
  have hTnd := powerset_nodup_elem hU hT
  have hab : a ≠ b := by rcases List.nodup_cons.mp hTnd with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_self ..)
  have hac : a ≠ c := by rcases List.nodup_cons.mp hTnd with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_of_mem b (List.mem_cons_self ..))
  have hbc : b ≠ c := by rcases List.nodup_cons.mp (List.nodup_cons.mp hTnd).2 with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_self ..)
  have hpow : powerset [a, b, c] = [[], [c], [b], [b, c], [a], [a, c], [a, b], [a, b, c]] := rfl
  have habU : [a, b] ∈ powerset U := mem_powerset_trans hT (by rw [hpow]; simp)
  have hacU : [a, c] ∈ powerset U := mem_powerset_trans hT (by rw [hpow]; simp)
  have hbcU : [b, c] ∈ powerset U := mem_powerset_trans hT (by rw [hpow]; simp)
  have he_ab : edge a b = G [a, b] := by
    simp only [edge, familyEdge, beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte, pairInU_of_sublist2 hU habU]
  have he_ac : edge a c = G [a, c] := by
    simp only [edge, familyEdge, beq_false_of_ne hac, Bool.false_eq_true, ↓reduceIte, pairInU_of_sublist2 hU hacU]
  have he_bc : edge b c = G [b, c] := by
    simp only [edge, familyEdge, beq_false_of_ne hbc, Bool.false_eq_true, ↓reduceIte, pairInU_of_sublist2 hU hbcU]
  have hs_eq : s = bNat (G [a]) + bNat (G [b]) + bNat (G [c]) + bNat (G [a, b]) + bNat (G [a, c]) + bNat (G [b, c]) := by
    simp only [s, col, familyCol, he_ab, he_ac, he_bc]
  constructor
  · unfold lubell
    have hmul : Q.ofNat 6 * lubell [a, b, c] G ≈
        sumQ (powerset [a, b, c]) (fun S => if G S then Q.ofNat 6 * lubellWeight [a, b, c] S else 0) := by
      unfold lubell
      exact Q.eq_trans (Q.eq_symm (sumQ_mul_left _ _ _))
        (sumQ_filter_eq_if (powerset [a, b, c]) G (fun S => Q.ofNat 6 * lubellWeight [a, b, c] S))
    have hterm : ∀ (S : List Nat) (k : Nat), Q.ofNat 6 * lubellWeight [a, b, c] S ≈ Q.ofNat k →
        (if G S then Q.ofNat 6 * lubellWeight [a, b, c] S else 0) ≈ Q.ofNat (k * bNat (G S)) := by
      intro S k hk; cases G S
      · simp only [Bool.false_eq_true, ↓reduceIte, bNat, Nat.mul_zero]; exact Q.eq_refl 0
      · simp only [↓reduceIte, bNat, Nat.mul_one]; exact hk
    have hw1 : ∀ x : Nat, Q.ofNat 6 * lubellWeight [a, b, c] [x] ≈ Q.ofNat 2 := fun _ => by
      show (6 * 1 : Int) * 1 = 2 * ((1 * choose 3 1 : Nat) : Int); decide
    have hw2 : ∀ x y : Nat, Q.ofNat 6 * lubellWeight [a, b, c] [x, y] ≈ Q.ofNat 2 := fun _ _ => by
      show (6 * 1 : Int) * 1 = 2 * ((1 * choose 3 2 : Nat) : Int); decide
    have hw3 : Q.ofNat 6 * lubellWeight [a, b, c] [a, b, c] ≈ Q.ofNat 6 := by
      show (6 * 1 : Int) * 1 = 6 * ((1 * choose 3 3 : Nat) : Int); decide
    have hfold : ∀ (L : List (List Nat)) (w : List Nat → Nat),
        (∀ S, S ∈ L → (if G S then Q.ofNat 6 * lubellWeight [a, b, c] S else 0) ≈ Q.ofNat (w S * bNat (G S))) →
        sumQ L (fun S => if G S then Q.ofNat 6 * lubellWeight [a, b, c] S else 0) ≈
        Q.ofNat (L.foldr (fun S acc => w S * bNat (G S) + acc) 0) := by
      intro L w hw; induction L with
      | nil => exact Q.eq_refl 0
      | cons x xs ih =>
        simp only [sumQ, List.foldr_cons]
        exact Q.eq_trans (Q.add_congr (hw x (List.mem_cons_self ..))
          (ih (fun y hy => hw y (List.mem_cons_of_mem x hy)))) (Q.eq_symm (Q.ofNat_add _ _))
    let wLen (S : List Nat) : Nat := match S.length with | 1 => 2 | 2 => 2 | 3 => 6 | _ => 0
    have hsum8 : sumQ (powerset [a, b, c]) (fun S => if G S then Q.ofNat 6 * lubellWeight [a, b, c] S else 0) ≈
        Q.ofNat (2 * s + 6 * bNat (G [a, b, c])) := by
      rw [hpow]
      change (if G [] = true then Q.ofNat 6 * lubellWeight [a, b, c] [] else 0) +
        sumQ [[c], [b], [b, c], [a], [a, c], [a, b], [a, b, c]]
          (fun S => if G S then Q.ofNat 6 * lubellWeight [a, b, c] S else 0) ≈ _
      rw [hG0]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 := Q.zero_add (sumQ [[c], [b], [b, c], [a], [a, c], [a, b], [a, b, c]]
        (fun S => if G S then Q.ofNat 6 * lubellWeight [a, b, c] S else 0))
      have hff := hfold [[c], [b], [b, c], [a], [a, c], [a, b], [a, b, c]] wLen (fun S hS => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hterm _ 2 (hw1 c)
        · exact hterm _ 2 (hw1 b)
        · exact hterm _ 2 (hw2 b c)
        · exact hterm _ 2 (hw1 a)
        · exact hterm _ 2 (hw2 a c)
        · exact hterm _ 2 (hw2 a b)
        · exact hterm _ 6 hw3)
      have heq_nat : ([[c], [b], [b, c], [a], [a, c], [a, b], [a, b, c]].foldr
          (fun S acc => wLen S * bNat (G S) + acc) 0) = 2 * s + 6 * bNat (G [a, b, c]) := by
        rw [hs_eq]; simp only [List.foldr, wLen, List.length]; omega
      rw [heq_nat] at hff
      exact Q.eq_trans h0 hff
    exact Q.eq_trans hmul hsum8
  · rw [hpow, hs_eq]
    have hflt_len : ∀ (L : List (List Nat)) (p : List Nat → Bool),
        (L.filter p).length = L.foldr (fun S acc => bNat (p S) + acc) 0 := by
      intro L p; induction L with
      | nil => rfl
      | cons x xs ih =>
        rw [List.filter_cons, List.foldr_cons]
        cases p x <;> simp [bNat, ih] <;> omega
    rw [hflt_len]
    have hb0 : bNat false = 0 := rfl
    have h1 : ∀ x : Nat, decide ([x].length < 3) = true := fun _ => rfl
    have h2 : ∀ x y : Nat, decide ([x, y].length < 3) = true := fun _ _ => rfl
    have h3 : decide ([a, b, c].length < 3) = false := rfl
    simp only [List.foldr, hG0, h1, h2, h3, Bool.false_and, Bool.and_true, Bool.and_false, hb0]
    omega

/-- **Theorem 1 (`Λ₅`-Free Lubell Bound):**
    Every `Λ₅`-free family `G ⊆ 2^U \ {∅}` on a `Nodup` ground set `U` of size `m ≥ 4` satisfies
    `lubell U G ≤ 9 / 4 + 1 / (2 * (m - 3))`. -/
theorem lambda5_free_lubell_bound {U : List Nat} (hU : U.Nodup) (hm : 4 ≤ U.length)
    {G : List Nat → Bool} (hLk : IsLambdaKFree U 5 G) :
    lubell U G ≤ cLam5Q + Q.mk' 1 (2 * (U.length - 3)) (by omega) := by
  let m := U.length
  let col := familyCol G
  let edge := familyEdge U G
  let Gge := (powerset U).filter (fun S => G S && decide (4 ≤ S.length))
  let hits4 (π : List Nat) : Bool := Gge.any (fun S => onChain π S)
  let Cge := (perms U).filter hits4
  let Cle := (perms U).filter (fun π => !hits4 π)
  -- Step 1: Split sumQ (perms U) (chainHits) into Cge (≤ 2 * |Cge|) + Cle
  have hsplit_all : sumQ (perms U) (fun π => Q.ofNat (chainHits U G π)) ≤
      sumQ (perms U) (fun π => if hits4 π then (2 : Q) else Q.ofNat (chainHits U G π)) := by
    have h1 := Q.eq_symm (sumQ_filter_split (perms U) hits4 (fun π => Q.ofNat (chainHits U G π)))
    have h2 : sumQ (perms U) (fun π => if hits4 π then (2 : Q) else Q.ofNat (chainHits U G π)) ≈
        (2 : Q) * Q.ofNat Cge.length + sumQ Cle (fun π => Q.ofNat (chainHits U G π)) := by
      have hs := Q.eq_symm (sumQ_filter_split (perms U) hits4 (fun π => if hits4 π then (2 : Q) else Q.ofNat (chainHits U G π)))
      have ha : sumQ Cge (fun π => if hits4 π then (2 : Q) else Q.ofNat (chainHits U G π)) ≈ (2 : Q) * Q.ofNat Cge.length := by
        have hcon : sumQ Cge (fun π => if hits4 π then (2 : Q) else Q.ofNat (chainHits U G π)) ≈ sumQ Cge (fun _ => (2 : Q)) :=
          sumQ_congr (fun π hπ => by rw [(List.mem_filter.mp hπ).2]; simp only [↓reduceIte]; exact Q.eq_refl 2)
        exact Q.eq_trans hcon (Q.eq_trans (sumQ_const Cge 2) (Q.mul_comm _ _))
      have hb : sumQ Cle (fun π => if hits4 π then (2 : Q) else Q.ofNat (chainHits U G π)) ≈
          sumQ Cle (fun π => Q.ofNat (chainHits U G π)) :=
        sumQ_congr (fun π hπ => by
          have hf : hits4 π = false := by
            have := (List.mem_filter.mp hπ).2; simp at this; exact this
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Q.eq_refl _)
      exact Q.eq_trans hs (Q.add_congr ha hb)
    have htail := max_element_tail_bound hU hLk (k := 5) (r0 := 4) (by omega) (by omega)
    exact Q.le_congr (Q.eq_symm h1) (Q.eq_symm h2) (Q.add_le_add_right _ htail)
  -- Step 2: Decompose RHS by prefix of length 3 via sumQ_perms_by_prefix_len
  have hdecomp := sumQ_perms_by_prefix_len hU (r := 3) (by omega)
    (fun π => if hits4 π then (2 : Q) else Q.ofNat (chainHits U G π))
  -- Step 3: Bound each 3-subset T = [a, b, c] by (1 / 16) * fact (m - 3) * phi5OnTriple col edge T
  have hperT : ∀ T, T ∈ kSubsets U 3 →
      sumQ (perms T) (fun π1 => sumQ (perms (complU U T)) (fun π2 =>
        if hits4 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2)))) ≤
      Q.divNat (Q.ofNat (fact (m - 3)) * Q.ofInt (phi5OnTriple col edge T)) 16 (by decide) := by
    intro T hT
    rcases mem_kSubsets_iff.mp hT with ⟨hTp, hTlen⟩
    match T with
    | [a, b, c] =>
      let Urest := complU U [a, b, c]
      have hUrest_len : Urest.length = m - 3 := by rw [length_complU hU hTp, hTlen]
      let sufHit (π2 : List Nat) : Bool := ((powerset Urest).filter (upwardShift U [a, b, c] G)).any (fun D => onChain π2 D)
      have hsw := sumQ_swap (perms [a, b, c]) (perms Urest) (fun π1 π2 =>
        if hits4 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2)))
      rcases triple_lubell_and_count hU hTp hLk.1 with ⟨hlub6, hcnt⟩
      let s := bNat (col a) + bNat (col b) + bNat (col c) +
               bNat (edge a b) + bNat (edge a c) + bNat (edge b c)
      have hinner : ∀ π2, π2 ∈ perms Urest →
          sumQ (perms [a, b, c]) (fun π1 =>
            if hits4 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2))) ≤
          Q.divNat (Q.ofInt (phi5OnTriple col edge [a, b, c])) 16 (by decide) := by
        intro π2 hπ2
        have hhits4_eq : ∀ π1, π1 ∈ perms [a, b, c] → hits4 (π1 ++ π2) = sufHit π2 := by
          intro π1 hπ1
          have h := hits_ge_depends_only_on_suffix hU hTp hπ1 hπ2 G
          rw [hTlen] at h; exact h
        by_cases hsuf : sufHit π2 = true
        · have hs_le4 : s ≤ 4 := by
            rcases List.any_eq_true.mp hsuf with ⟨D, hDf, _⟩
            rcases List.mem_filter.mp hDf with ⟨hDp, hGD⟩
            simp only [upwardShift, Bool.and_eq_true] at hGD
            have hM := unionU_mem_powerset U [a, b, c] D
            have hRM : subsetB [a, b, c] (unionU U [a, b, c] D) = true :=
              (subsetB_eq_true _ _).mpr (subset_unionU_left hTp)
            have hlt5 := proper_subsets_lt_of_superset hU hTp hM hRM hLk hGD.2
            simp only [List.length_cons, List.length_nil] at hlt5
            rw [hcnt] at hlt5; dsimp only [s, col, edge]; omega
          have hsum12 : sumQ (perms [a, b, c]) (fun π1 =>
                if hits4 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2))) ≈ (12 : Q) := by
            have h1 : sumQ (perms [a, b, c]) (fun π1 =>
                  if hits4 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2))) ≈
                sumQ (perms [a, b, c]) (fun _ => (2 : Q)) :=
              sumQ_congr (fun π1 hπ1 => by rw [hhits4_eq π1 hπ1, hsuf]; simp only [↓reduceIte]; exact Q.eq_refl 2)
            exact Q.eq_trans h1 (Q.eq_trans (sumQ_const _ 2) (by
              rw [length_perms]; have hl : [a, b, c].length = 3 := rfl; rw [hl]; decide))
          have h12_le : (12 : Q) ≤ Q.divNat (Q.ofInt (phi5OnTriple col edge [a, b, c])) 16 (by decide) := by
            have h192 := phi5Scaled_ge_192 s hs_le4
            show (12 : Int) * ((1 * 16 : Nat) : Int) ≤ phi5OnTriple col edge [a, b, c] * 1
            dsimp only [phi5OnTriple, s] at h192 ⊢; omega
          exact Q.le_congr (Q.eq_symm hsum12) (Q.eq_refl _) h12_le
        · have hsuff : sufHit π2 = false := Bool.eq_false_iff.mpr hsuf
          have hsum_eq : sumQ (perms [a, b, c]) (fun π1 =>
                if hits4 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2))) ≈
              Q.ofNat (2 * s + 6 * bNat (G [a, b, c])) := by
            have h1 : sumQ (perms [a, b, c]) (fun π1 =>
                  if hits4 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2))) ≈
                sumQ (perms [a, b, c]) (fun π1 => Q.ofNat (chainHits [a, b, c] G π1)) := by
              refine sumQ_congr (fun π1 hπ1 => ?_)
              have hno : hits4 (π1 ++ π2) = false := by rw [hhits4_eq π1 hπ1, hsuff]
              rw [hno]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hch := chainHits_eq_prefix_when_no_high hU hTp hπ1 hπ2 G (by rw [hTlen]; exact hno)
              rw [hch]; exact Q.eq_refl _
            have havg := lubell_eq_chain_avg (powerset_nodup_elem hU hTp) G
            have h6mul : Q.ofNat 6 * lubell [a, b, c] G ≈
                sumQ (perms [a, b, c]) (fun π1 => Q.ofNat (chainHits [a, b, c] G π1)) := by
              have hm1 := Q.mul_congr (Q.eq_refl (Q.ofNat 6)) havg
              exact Q.eq_trans hm1 (q_mul_divNat_cancel 6 (by decide) _)
            exact Q.eq_trans h1 (Q.eq_trans (Q.eq_symm h6mul) hlub6)
          have hbound : Q.ofNat (2 * s + 6 * bNat (G [a, b, c])) ≤
              Q.divNat (Q.ofInt (phi5OnTriple col edge [a, b, c])) 16 (by decide) := by
            have hs_le6 : s ≤ 6 := by
              have hb : ∀ x : Bool, bNat x ≤ 1 := fun x => by cases x <;> decide
              have := hb (col a); have := hb (col b); have := hb (col c)
              have := hb (edge a b); have := hb (edge a c); have := hb (edge b c); omega
            have hGT_s : G [a, b, c] = true → s ≤ 4 := by
              intro hGT
              have hlt5 := proper_subsets_lt_of_superset hU hTp hTp ((subsetB_eq_true _ _).mpr (fun _ h => h)) hLk hGT
              simp only [List.length_cons, List.length_nil] at hlt5
              rw [hcnt] at hlt5; dsimp only [s, col, edge]; omega
            have hle := phi5Scaled_ge_lubell s (G [a, b, c]) hs_le6 hGT_s
            show ((2 * s + 6 * bNat (G [a, b, c]) : Nat) : Int) * ((1 * 16 : Nat) : Int) ≤
                 phi5OnTriple col edge [a, b, c] * 1
            dsimp only [phi5OnTriple, s] at hle ⊢; omega
          exact Q.le_congr (Q.eq_symm hsum_eq) (Q.eq_refl _) hbound
      have hsum_u := sumQ_le_sumQ hinner
      have hconst : sumQ (perms Urest) (fun _ => Q.divNat (Q.ofInt (phi5OnTriple col edge [a, b, c])) 16 (by decide)) ≈
          Q.divNat (Q.ofNat (fact (m - 3)) * Q.ofInt (phi5OnTriple col edge [a, b, c])) 16 (by decide) := by
        refine Q.eq_trans (sumQ_const _ _) ?_
        rw [length_perms, hUrest_len]
        show ((fact (m - 3) : Int) * phi5OnTriple col edge [a, b, c]) * ((1 * 16 : Nat) : Int) =
             ((fact (m - 3) : Int) * phi5OnTriple col edge [a, b, c]) * ((1 * (1 * 16) : Nat) : Int)
        simp only [Nat.one_mul]
      exact Q.le_congr (Q.eq_symm hsw) hconst hsum_u
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
      simp only [List.length_nil, List.length_cons] at hTlen; omega
  -- Step 4: Sum hperT over T ∈ kSubsets U 3, divide by fact m = 6 * fact (m - 3) * choose m 3, and apply phi5_avg_bound
  have hsum_all : sumQ (perms U) (fun π => Q.ofNat (chainHits U G π)) ≤
      Q.divNat (Q.ofNat (fact (m - 3)) * Q.ofInt (sumInt (kSubsets U 3) (phi5OnTriple col edge))) 16 (by decide) := by
    have hstep1 := Q.le_trans hsplit_all (Q.le_congr (Q.eq_symm hdecomp) (Q.eq_refl _) (sumQ_le_sumQ hperT))
    have hpull : sumQ (kSubsets U 3) (fun T => Q.divNat (Q.ofNat (fact (m - 3)) * Q.ofInt (phi5OnTriple col edge T)) 16 (by decide)) ≈
        Q.divNat (Q.ofNat (fact (m - 3)) * Q.ofInt (sumInt (kSubsets U 3) (phi5OnTriple col edge))) 16 (by decide) := by
      have h1 : sumQ (kSubsets U 3) (fun T => Q.divNat (Q.ofNat (fact (m - 3)) * Q.ofInt (phi5OnTriple col edge T)) 16 (by decide)) ≈
          Q.divNat (sumQ (kSubsets U 3) (fun T => Q.ofNat (fact (m - 3)) * Q.ofInt (phi5OnTriple col edge T))) 16 (by decide) := by
        refine Q.eq_trans (sumQ_congr (fun T _ => Q.divNat_eq_mul_inv _ 16 (by decide))) ?_
        exact Q.eq_trans (sumQ_mul_right _ _ _) (Q.eq_symm (Q.divNat_eq_mul_inv _ 16 (by decide)))
      have h2 : sumQ (kSubsets U 3) (fun T => Q.ofNat (fact (m - 3)) * Q.ofInt (phi5OnTriple col edge T)) ≈
          Q.ofNat (fact (m - 3)) * Q.ofInt (sumInt (kSubsets U 3) (phi5OnTriple col edge)) :=
        Q.eq_trans (sumQ_mul_left _ _ _) (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (sumInt_eq_sumQ _ _)))
      exact Q.eq_trans h1 (Q.eq_trans (Q.divNat_eq_mul_inv _ 16 (by decide))
        (Q.eq_trans (Q.mul_congr h2 (Q.eq_refl _)) (Q.eq_symm (Q.divNat_eq_mul_inv _ 16 (by decide)))))
    exact Q.le_congr (Q.eq_refl _) hpull hstep1
  have hdiv := Q.divNat_le_divNat (fact m) (fact_pos m) hsum_all
  have hden_eq : Q.divNat (Q.divNat (Q.ofNat (fact (m - 3)) * Q.ofInt (sumInt (kSubsets U 3) (phi5OnTriple col edge))) 16 (by decide))
        (fact m) (fact_pos m) ≈
      Q.divNat (Q.ofInt (sumInt (kSubsets U 3) (phi5OnTriple col edge)))
        (96 * choose m 3) (Nat.mul_pos (by decide) (choose_pos (by omega))) := by
    have hch := choose_mul_fact (n := m) (k := 3) (by omega)
    have hf3 : fact 3 = 6 := rfl
    rw [hf3] at hch
    show ((fact (m - 3) : Int) * sumInt (kSubsets U 3) (phi5OnTriple col edge)) * ((1 * (96 * choose m 3) : Nat) : Int) =
         sumInt (kSubsets U 3) (phi5OnTriple col edge) * ((((1 * 1) * 16) * fact m : Nat) : Int)
    rw [← hch]
    simp only [Nat.one_mul, Int.natCast_mul]
    have h96 : ((96 : Nat) : Int) = ((16 : Nat) : Int) * ((6 : Nat) : Int) := rfl
    rw [h96]; ac_rfl
  exact Q.le_trans (Q.le_congr (Q.eq_symm (lubell_eq_chain_avg hU G)) hden_eq hdiv)
    (phi5_avg_bound hU hm col edge (familyEdge_symm U G) (familyEdge_irrefl U G))

/-! ## `Λ₆`-Free Lubell Bound (`≤ 81/32 + 25/(72(m-3))`) -/

/-- Exact evaluation of `24 * lubell [a, b, c, d] G` and subset counts on a 4-subset `Q = [a, b, c, d]`. -/
theorem quad_lubell_and_counts {U : List Nat} (hU : U.Nodup) {a b c d : Nat}
    (hQ : [a, b, c, d] ∈ powerset U) {G : List Nat → Bool} (hLk : IsLambdaKFree U 6 G) :
    let col := familyCol G
    let edge := familyEdge U G
    let s1 := bNat (col a) + bNat (col b) + bNat (col c) + bNat (col d)
    let s2 := bNat (edge a b) + bNat (edge a c) + bNat (edge a d) +
              bNat (edge b c) + bNat (edge b d) + bNat (edge c d)
    let s3 := bNat (G [a, b, c]) + bNat (G [a, b, d]) + bNat (G [a, c, d]) + bNat (G [b, c, d])
    let t012 := bNat (col a) + bNat (col b) + bNat (col c) + bNat (edge a b) + bNat (edge a c) + bNat (edge b c)
    let t013 := bNat (col a) + bNat (col b) + bNat (col d) + bNat (edge a b) + bNat (edge a d) + bNat (edge b d)
    let t023 := bNat (col a) + bNat (col c) + bNat (col d) + bNat (edge a c) + bNat (edge a d) + bNat (edge c d)
    let t123 := bNat (col b) + bNat (col c) + bNat (col d) + bNat (edge b c) + bNat (edge b d) + bNat (edge c d)
    let tok : Nat := (if t012 ≤ 5 then 1 else 0) + (if t013 ≤ 5 then 1 else 0) +
                     (if t023 ≤ 5 then 1 else 0) + (if t123 ≤ 5 then 1 else 0)
    (Q.ofNat 24 * lubell [a, b, c, d] G ≈ Q.ofNat (2 * (3 * s1 + 2 * s2 + 3 * s3 + 12 * bNat (G [a, b, c, d])))) ∧
    ((powerset [a, b, c, d]).filter (fun S => G S && decide (S.length < 4))).length = s1 + s2 + s3 ∧
    s3 ≤ tok := by
  intro col edge s1 s2 s3 t012 t013 t023 t123 tok
  have hQnd := powerset_nodup_elem hU hQ
  have hab : a ≠ b := by rcases List.nodup_cons.mp hQnd with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_self ..)
  have hac : a ≠ c := by rcases List.nodup_cons.mp hQnd with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_of_mem b (List.mem_cons_self ..))
  have had : a ≠ d := by rcases List.nodup_cons.mp hQnd with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_of_mem b (List.mem_cons_of_mem c (List.mem_cons_self ..)))
  have hbc : b ≠ c := by rcases List.nodup_cons.mp (List.nodup_cons.mp hQnd).2 with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_self ..)
  have hbd : b ≠ d := by rcases List.nodup_cons.mp (List.nodup_cons.mp hQnd).2 with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_of_mem c (List.mem_cons_self ..))
  have hcd : c ≠ d := by rcases List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hQnd).2).2 with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_self ..)
  have hpow : powerset [a, b, c, d] =
      [[], [d], [c], [c, d], [b], [b, d], [b, c], [b, c, d],
       [a], [a, d], [a, c], [a, c, d], [a, b], [a, b, d], [a, b, c], [a, b, c, d]] := rfl
  have habU : [a, b] ∈ powerset U := mem_powerset_trans hQ (by rw [hpow]; simp)
  have hacU : [a, c] ∈ powerset U := mem_powerset_trans hQ (by rw [hpow]; simp)
  have hadU : [a, d] ∈ powerset U := mem_powerset_trans hQ (by rw [hpow]; simp)
  have hbcU : [b, c] ∈ powerset U := mem_powerset_trans hQ (by rw [hpow]; simp)
  have hbdU : [b, d] ∈ powerset U := mem_powerset_trans hQ (by rw [hpow]; simp)
  have hcdU : [c, d] ∈ powerset U := mem_powerset_trans hQ (by rw [hpow]; simp)
  have habcU : [a, b, c] ∈ powerset U := mem_powerset_trans hQ (by rw [hpow]; simp)
  have habdU : [a, b, d] ∈ powerset U := mem_powerset_trans hQ (by rw [hpow]; simp)
  have hacdU : [a, c, d] ∈ powerset U := mem_powerset_trans hQ (by rw [hpow]; simp)
  have hbcdU : [b, c, d] ∈ powerset U := mem_powerset_trans hQ (by rw [hpow]; simp)
  have he_ab : edge a b = G [a, b] := by simp only [edge, familyEdge, beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte, pairInU_of_sublist2 hU habU]
  have he_ac : edge a c = G [a, c] := by simp only [edge, familyEdge, beq_false_of_ne hac, Bool.false_eq_true, ↓reduceIte, pairInU_of_sublist2 hU hacU]
  have he_ad : edge a d = G [a, d] := by simp only [edge, familyEdge, beq_false_of_ne had, Bool.false_eq_true, ↓reduceIte, pairInU_of_sublist2 hU hadU]
  have he_bc : edge b c = G [b, c] := by simp only [edge, familyEdge, beq_false_of_ne hbc, Bool.false_eq_true, ↓reduceIte, pairInU_of_sublist2 hU hbcU]
  have he_bd : edge b d = G [b, d] := by simp only [edge, familyEdge, beq_false_of_ne hbd, Bool.false_eq_true, ↓reduceIte, pairInU_of_sublist2 hU hbdU]
  have he_cd : edge c d = G [c, d] := by simp only [edge, familyEdge, beq_false_of_ne hcd, Bool.false_eq_true, ↓reduceIte, pairInU_of_sublist2 hU hcdU]
  have hs1_eq : s1 = bNat (G [a]) + bNat (G [b]) + bNat (G [c]) + bNat (G [d]) := rfl
  have hs2_eq : s2 = bNat (G [a, b]) + bNat (G [a, c]) + bNat (G [a, d]) + bNat (G [b, c]) + bNat (G [b, d]) + bNat (G [c, d]) := by
    simp only [s2, he_ab, he_ac, he_ad, he_bc, he_bd, he_cd]
  -- Helper: Q.ofNat 24 * (if b then w else 0) = Q.ofNat (k * bNat b)
  have hterm : ∀ (S : List Nat) (k : Nat), Q.ofNat 24 * lubellWeight [a, b, c, d] S ≈ Q.ofNat k →
      (if G S then Q.ofNat 24 * lubellWeight [a, b, c, d] S else 0) ≈ Q.ofNat (k * bNat (G S)) := by
    intro S k hk
    cases G S
    · simp only [Bool.false_eq_true, ↓reduceIte, bNat, Nat.mul_zero]; exact Q.eq_refl 0
    · simp only [↓reduceIte, bNat, Nat.mul_one]; exact hk
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: 24 * lubell [a, b, c, d] G ≈ 2 * (3*s1 + 2*s2 + 3*s3 + 12*bNat(G Q))
    have hmul : Q.ofNat 24 * lubell [a, b, c, d] G ≈
        sumQ (powerset [a, b, c, d]) (fun S => if G S then Q.ofNat 24 * lubellWeight [a, b, c, d] S else 0) := by
      unfold lubell
      refine Q.eq_trans (Q.eq_symm (sumQ_mul_left _ _ _)) ?_
      exact sumQ_filter_eq_if (powerset [a, b, c, d]) G (fun S => Q.ofNat 24 * lubellWeight [a, b, c, d] S)
    have hw1 : ∀ x : Nat, Q.ofNat 24 * lubellWeight [a, b, c, d] [x] ≈ Q.ofNat 6 := fun _ => by
      show (24 * 1 : Int) * 1 = 6 * ((1 * choose 4 1 : Nat) : Int); decide
    have hw2 : ∀ x y : Nat, Q.ofNat 24 * lubellWeight [a, b, c, d] [x, y] ≈ Q.ofNat 4 := fun _ _ => by
      show (24 * 1 : Int) * 1 = 4 * ((1 * choose 4 2 : Nat) : Int); decide
    have hw3 : ∀ x y z : Nat, Q.ofNat 24 * lubellWeight [a, b, c, d] [x, y, z] ≈ Q.ofNat 6 := fun _ _ _ => by
      show (24 * 1 : Int) * 1 = 6 * ((1 * choose 4 3 : Nat) : Int); decide
    have hw4 : Q.ofNat 24 * lubellWeight [a, b, c, d] [a, b, c, d] ≈ Q.ofNat 24 := by
      show (24 * 1 : Int) * 1 = 24 * ((1 * choose 4 4 : Nat) : Int); decide
    have hsum16 : sumQ (powerset [a, b, c, d]) (fun S => if G S then Q.ofNat 24 * lubellWeight [a, b, c, d] S else 0) ≈
        Q.ofNat (6 * bNat (G [d]) + 6 * bNat (G [c]) + 4 * bNat (G [c, d]) +
                 6 * bNat (G [b]) + 4 * bNat (G [b, d]) + 4 * bNat (G [b, c]) + 6 * bNat (G [b, c, d]) +
                 6 * bNat (G [a]) + 4 * bNat (G [a, d]) + 4 * bNat (G [a, c]) + 6 * bNat (G [a, c, d]) +
                 4 * bNat (G [a, b]) + 6 * bNat (G [a, b, d]) + 6 * bNat (G [a, b, c]) + 24 * bNat (G [a, b, c, d])) := by
      rw [hpow]
      change (if G [] = true then Q.ofNat 24 * lubellWeight [a, b, c, d] [] else 0) +
        sumQ [[d], [c], [c, d], [b], [b, d], [b, c], [b, c, d],
          [a], [a, d], [a, c], [a, c, d], [a, b], [a, b, d], [a, b, c], [a, b, c, d]]
          (fun S => if G S then Q.ofNat 24 * lubellWeight [a, b, c, d] S else 0) ≈ _
      rw [hLk.1]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 := Q.zero_add (sumQ [[d], [c], [c, d], [b], [b, d], [b, c], [b, c, d],
        [a], [a, d], [a, c], [a, c, d], [a, b], [a, b, d], [a, b, c], [a, b, c, d]]
        (fun S => if G S then Q.ofNat 24 * lubellWeight [a, b, c, d] S else 0))
      -- Helper to fold a list of Q.ofNat terms into Q.ofNat of their Nat sum
      have hfold : ∀ (L : List (List Nat)) (w : List Nat → Nat),
          (∀ S, S ∈ L → (if G S then Q.ofNat 24 * lubellWeight [a, b, c, d] S else 0) ≈ Q.ofNat (w S * bNat (G S))) →
          sumQ L (fun S => if G S then Q.ofNat 24 * lubellWeight [a, b, c, d] S else 0) ≈
          Q.ofNat (L.foldr (fun S acc => w S * bNat (G S) + acc) 0) := by
        intro L w hw; induction L with
        | nil => exact Q.eq_refl 0
        | cons x xs ih =>
          simp only [sumQ, List.foldr_cons]
          exact Q.eq_trans (Q.add_congr (hw x (List.mem_cons_self ..))
            (ih (fun y hy => hw y (List.mem_cons_of_mem x hy)))) (Q.eq_symm (Q.ofNat_add _ _))
      let wLen (S : List Nat) : Nat := match S.length with | 1 => 6 | 2 => 4 | 3 => 6 | 4 => 24 | _ => 0
      have hff := hfold [[d], [c], [c, d], [b], [b, d], [b, c], [b, c, d],
        [a], [a, d], [a, c], [a, c, d], [a, b], [a, b, d], [a, b, c], [a, b, c, d]] wLen (fun S hS => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
          rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hterm _ 6 (hw1 d)
          · exact hterm _ 6 (hw1 c)
          · exact hterm _ 4 (hw2 c d)
          · exact hterm _ 6 (hw1 b)
          · exact hterm _ 4 (hw2 b d)
          · exact hterm _ 4 (hw2 b c)
          · exact hterm _ 6 (hw3 b c d)
          · exact hterm _ 6 (hw1 a)
          · exact hterm _ 4 (hw2 a d)
          · exact hterm _ 4 (hw2 a c)
          · exact hterm _ 6 (hw3 a c d)
          · exact hterm _ 4 (hw2 a b)
          · exact hterm _ 6 (hw3 a b d)
          · exact hterm _ 6 (hw3 a b c)
          · exact hterm _ 24 hw4)
      have heq_nat : ([[d], [c], [c, d], [b], [b, d], [b, c], [b, c, d],
        [a], [a, d], [a, c], [a, c, d], [a, b], [a, b, d], [a, b, c], [a, b, c, d]].foldr
        (fun S acc => wLen S * bNat (G S) + acc) 0) =
        6 * bNat (G [d]) + 6 * bNat (G [c]) + 4 * bNat (G [c, d]) +
        6 * bNat (G [b]) + 4 * bNat (G [b, d]) + 4 * bNat (G [b, c]) + 6 * bNat (G [b, c, d]) +
        6 * bNat (G [a]) + 4 * bNat (G [a, d]) + 4 * bNat (G [a, c]) + 6 * bNat (G [a, c, d]) +
        4 * bNat (G [a, b]) + 6 * bNat (G [a, b, d]) + 6 * bNat (G [a, b, c]) + 24 * bNat (G [a, b, c, d]) := by
        simp only [List.foldr, wLen, List.length]; omega
      rw [heq_nat] at hff
      exact Q.eq_trans h0 hff
    have hnat_eq : 6 * bNat (G [d]) + 6 * bNat (G [c]) + 4 * bNat (G [c, d]) +
        6 * bNat (G [b]) + 4 * bNat (G [b, d]) + 4 * bNat (G [b, c]) + 6 * bNat (G [b, c, d]) +
        6 * bNat (G [a]) + 4 * bNat (G [a, d]) + 4 * bNat (G [a, c]) + 6 * bNat (G [a, c, d]) +
        4 * bNat (G [a, b]) + 6 * bNat (G [a, b, d]) + 6 * bNat (G [a, b, c]) + 24 * bNat (G [a, b, c, d]) =
        2 * (3 * s1 + 2 * s2 + 3 * s3 + 12 * bNat (G [a, b, c, d])) := by
      rw [hs1_eq, hs2_eq]; dsimp only [s3]; omega
    rw [hnat_eq] at hsum16
    exact Q.eq_trans hmul hsum16
  · -- Part 2: strict subset count = s1 + s2 + s3
    rw [hpow, hs1_eq, hs2_eq]
    have hflt_len : ∀ (L : List (List Nat)) (p : List Nat → Bool),
        (L.filter p).length = L.foldr (fun S acc => bNat (p S) + acc) 0 := by
      intro L p; induction L with
      | nil => rfl
      | cons x xs ih =>
        rw [List.filter_cons, List.foldr_cons]
        cases p x <;> simp [bNat, ih] <;> omega
    rw [hflt_len]
    have hb0 : bNat false = 0 := rfl
    have h1 : ∀ x : Nat, decide ([x].length < 4) = true := fun _ => rfl
    have h2 : ∀ x y : Nat, decide ([x, y].length < 4) = true := fun _ _ => rfl
    have h3 : ∀ x y z : Nat, decide ([x, y, z].length < 4) = true := fun _ _ _ => rfl
    have h4 : decide ([a, b, c, d].length < 4) = false := rfl
    simp only [List.foldr, hLk.1, h1, h2, h3, h4, Bool.false_and, Bool.and_true, Bool.and_false, hb0,
      Nat.add_zero, Nat.zero_add]
    dsimp only [s3]
    ac_rfl
  · -- Part 3: s3 ≤ tok (every triple T ⊂ Q in G has s(T) ≤ 5 by IsLambdaKFree U 6 G)
    have htr : ∀ x y z : Nat, [x, y, z] ∈ powerset U → G [x, y, z] = true →
        bNat (col x) + bNat (col y) + bNat (col z) + bNat (edge x y) + bNat (edge x z) + bNat (edge y z) ≤ 5 := by
      intro x y z hxyz hGxyz
      have hcnt := (triple_lubell_and_count hU hxyz hLk.1).2
      have hlt6 := proper_subsets_lt_of_superset hU hxyz hxyz ((subsetB_eq_true _ _).mpr (fun _ h => h)) hLk hGxyz
      simp only [List.length_cons, List.length_nil] at hlt6
      rw [hcnt] at hlt6; dsimp only [col, edge]; omega
    have h1 : bNat (G [a, b, c]) ≤ if t012 ≤ 5 then 1 else 0 := by
      cases h : G [a, b, c] with
      | false => simp [bNat]
      | true => have ht : t012 ≤ 5 := htr a b c habcU h; simp only [ht, ↓reduceIte, bNat]; exact Nat.le_refl 1
    have h2 : bNat (G [a, b, d]) ≤ if t013 ≤ 5 then 1 else 0 := by
      cases h : G [a, b, d] with
      | false => simp [bNat]
      | true => have ht : t013 ≤ 5 := htr a b d habdU h; simp only [ht, ↓reduceIte, bNat]; exact Nat.le_refl 1
    have h3 : bNat (G [a, c, d]) ≤ if t023 ≤ 5 then 1 else 0 := by
      cases h : G [a, c, d] with
      | false => simp [bNat]
      | true => have ht : t023 ≤ 5 := htr a c d hacdU h; simp only [ht, ↓reduceIte, bNat]; exact Nat.le_refl 1
    have h4 : bNat (G [b, c, d]) ≤ if t123 ≤ 5 then 1 else 0 := by
      cases h : G [b, c, d] with
      | false => simp [bNat]
      | true => have ht : t123 ≤ 5 := htr b c d hbcdU h; simp only [ht, ↓reduceIte, bNat]; exact Nat.le_refl 1
    dsimp only [s3, tok]; omega

/-- **Theorem 2 (`Λ₆`-Free Lubell Bound):**
    Every `Λ₆`-free family `G ⊆ 2^U \ {∅}` on a `Nodup` ground set `U` of size `m ≥ 4` satisfies
    `lubell U G ≤ 81 / 32 + 25 / (72 * (m - 3))`. -/
theorem lambda6_free_lubell_bound {U : List Nat} (hU : U.Nodup) (hm : 4 ≤ U.length)
    {G : List Nat → Bool} (hLk : IsLambdaKFree U 6 G) :
    lubell U G ≤ cLam6Q + Q.mk' 25 (72 * (U.length - 3)) (by omega) := by
  let m := U.length
  let col := familyCol G
  let edge := familyEdge U G
  let Gge := (powerset U).filter (fun S => G S && decide (5 ≤ S.length))
  let hits5 (π : List Nat) : Bool := Gge.any (fun S => onChain π S)
  let Cge := (perms U).filter hits5
  let Cle := (perms U).filter (fun π => !hits5 π)
  -- Step 1: Split sumQ (perms U) (chainHits) into Cge (≤ 2 * |Cge|) + Cle
  have hsplit_all : sumQ (perms U) (fun π => Q.ofNat (chainHits U G π)) ≤
      sumQ (perms U) (fun π => if hits5 π then (2 : Q) else Q.ofNat (chainHits U G π)) := by
    have h1 := Q.eq_symm (sumQ_filter_split (perms U) hits5 (fun π => Q.ofNat (chainHits U G π)))
    have h2 : sumQ (perms U) (fun π => if hits5 π then (2 : Q) else Q.ofNat (chainHits U G π)) ≈
        (2 : Q) * Q.ofNat Cge.length + sumQ Cle (fun π => Q.ofNat (chainHits U G π)) := by
      have hs := Q.eq_symm (sumQ_filter_split (perms U) hits5 (fun π => if hits5 π then (2 : Q) else Q.ofNat (chainHits U G π)))
      have ha : sumQ Cge (fun π => if hits5 π then (2 : Q) else Q.ofNat (chainHits U G π)) ≈ (2 : Q) * Q.ofNat Cge.length := by
        have hcon : sumQ Cge (fun π => if hits5 π then (2 : Q) else Q.ofNat (chainHits U G π)) ≈ sumQ Cge (fun _ => (2 : Q)) :=
          sumQ_congr (fun π hπ => by rw [(List.mem_filter.mp hπ).2]; simp only [↓reduceIte]; exact Q.eq_refl 2)
        exact Q.eq_trans hcon (Q.eq_trans (sumQ_const Cge 2) (Q.mul_comm _ _))
      have hb : sumQ Cle (fun π => if hits5 π then (2 : Q) else Q.ofNat (chainHits U G π)) ≈
          sumQ Cle (fun π => Q.ofNat (chainHits U G π)) :=
        sumQ_congr (fun π hπ => by
          have hf : hits5 π = false := by
            have := (List.mem_filter.mp hπ).2; simp at this; exact this
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Q.eq_refl _)
      exact Q.eq_trans hs (Q.add_congr ha hb)
    have htail := max_element_tail_bound hU hLk (k := 6) (r0 := 5) (by omega) (by omega)
    exact Q.le_congr (Q.eq_symm h1) (Q.eq_symm h2) (Q.add_le_add_right _ htail)
  -- Step 2: Decompose RHS by prefix of length 4 via sumQ_perms_by_prefix_len
  have hdecomp := sumQ_perms_by_prefix_len hU (r := 4) (by omega)
    (fun π => if hits5 π then (2 : Q) else Q.ofNat (chainHits U G π))
  -- Step 3: Bound each 4-subset Q = [a, b, c, d] by 2 * fact (m - 4) * psi6OnQuad col edge Q
  have hperQ : ∀ Q4, Q4 ∈ kSubsets U 4 →
      sumQ (perms Q4) (fun π1 => sumQ (perms (complU U Q4)) (fun π2 =>
        if hits5 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2)))) ≤
      Q.ofNat (2 * fact (m - 4)) * Q.ofInt (psi6OnQuad col edge Q4) := by
    intro Q4 hQ4
    rcases mem_kSubsets_iff.mp hQ4 with ⟨hQ4p, hQ4len⟩
    match Q4 with
    | [a, b, c, d] =>
      let Urest := complU U [a, b, c, d]
      have hUrest_len : Urest.length = m - 4 := by rw [length_complU hU hQ4p, hQ4len]
      let sufHit (π2 : List Nat) : Bool := ((powerset Urest).filter (upwardShift U [a, b, c, d] G)).any (fun D => onChain π2 D)
      have hsw := sumQ_swap (perms [a, b, c, d]) (perms Urest) (fun π1 π2 =>
        if hits5 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2)))
      rcases quad_lubell_and_counts hU hQ4p hLk with ⟨hlub24, hcnt, hs3_le_tok⟩
      let s1 := bNat (col a) + bNat (col b) + bNat (col c) + bNat (col d)
      let s2 := bNat (edge a b) + bNat (edge a c) + bNat (edge a d) +
                bNat (edge b c) + bNat (edge b d) + bNat (edge c d)
      let s3 := bNat (G [a, b, c]) + bNat (G [a, b, d]) + bNat (G [a, c, d]) + bNat (G [b, c, d])
      have hinner : ∀ π2, π2 ∈ perms Urest →
          sumQ (perms [a, b, c, d]) (fun π1 =>
            if hits5 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2))) ≤
          (2 : Q) * Q.ofInt (psi6OnQuad col edge [a, b, c, d]) := by
        intro π2 hπ2
        have hhits5_eq : ∀ π1, π1 ∈ perms [a, b, c, d] → hits5 (π1 ++ π2) = sufHit π2 := by
          intro π1 hπ1
          have h := hits_ge_depends_only_on_suffix hU hQ4p hπ1 hπ2 G
          rw [hQ4len] at h; exact h
        by_cases hsuf : sufHit π2 = true
        · have hs12_le5 : s1 + s2 ≤ 5 := by
            rcases List.any_eq_true.mp hsuf with ⟨D, hDf, _⟩
            rcases List.mem_filter.mp hDf with ⟨hDp, hGD⟩
            simp only [upwardShift, Bool.and_eq_true] at hGD
            have hM := unionU_mem_powerset U [a, b, c, d] D
            have hRM : subsetB [a, b, c, d] (unionU U [a, b, c, d] D) = true :=
              (subsetB_eq_true _ _).mpr (subset_unionU_left hQ4p)
            have hlt6 := proper_subsets_lt_of_superset hU hQ4p hM hRM hLk hGD.2
            simp only [List.length_cons, List.length_nil] at hlt6
            rw [hcnt] at hlt6; dsimp only [s1, s2, col, edge]; omega
          have hsum48 : sumQ (perms [a, b, c, d]) (fun π1 =>
                if hits5 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2))) ≈ (48 : Q) := by
            have h1 : sumQ (perms [a, b, c, d]) (fun π1 =>
                  if hits5 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2))) ≈
                sumQ (perms [a, b, c, d]) (fun _ => (2 : Q)) :=
              sumQ_congr (fun π1 hπ1 => by rw [hhits5_eq π1 hπ1, hsuf]; simp only [↓reduceIte]; exact Q.eq_refl 2)
            exact Q.eq_trans h1 (Q.eq_trans (sumQ_const _ 2) (by
              rw [length_perms]; have hl : [a, b, c, d].length = 4 := rfl; rw [hl]; decide))
          have h48_le : (48 : Q) ≤ (2 : Q) * Q.ofInt (psi6OnQuad col edge [a, b, c, d]) := by
            have hge24 := psi6Scaled12_ge_24 (col a) (col b) (col c) (col d)
                (edge a b) (edge a c) (edge a d) (edge b c) (edge b d) (edge c d) hs12_le5
            show (48 : Int) * 1 ≤ (2 * psi6OnQuad col edge [a, b, c, d]) * 1
            simp only [psi6OnQuad]; omega
          exact Q.le_congr (Q.eq_symm hsum48) (Q.eq_refl _) h48_le
        · have hsuff : sufHit π2 = false := Bool.eq_false_iff.mpr hsuf
          have hsum_eq : sumQ (perms [a, b, c, d]) (fun π1 =>
                if hits5 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2))) ≈
              Q.ofNat (2 * (3 * s1 + 2 * s2 + 3 * s3 + 12 * bNat (G [a, b, c, d]))) := by
            have h1 : sumQ (perms [a, b, c, d]) (fun π1 =>
                  if hits5 (π1 ++ π2) then (2 : Q) else Q.ofNat (chainHits U G (π1 ++ π2))) ≈
                sumQ (perms [a, b, c, d]) (fun π1 => Q.ofNat (chainHits [a, b, c, d] G π1)) := by
              refine sumQ_congr (fun π1 hπ1 => ?_)
              have hno : hits5 (π1 ++ π2) = false := by rw [hhits5_eq π1 hπ1, hsuff]
              rw [hno]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hch := chainHits_eq_prefix_when_no_high hU hQ4p hπ1 hπ2 G (by rw [hQ4len]; exact hno)
              rw [hch]; exact Q.eq_refl _
            have havg := lubell_eq_chain_avg (powerset_nodup_elem hU hQ4p) G
            have h24mul : Q.ofNat 24 * lubell [a, b, c, d] G ≈
                sumQ (perms [a, b, c, d]) (fun π1 => Q.ofNat (chainHits [a, b, c, d] G π1)) := by
              have hm1 := Q.mul_congr (Q.eq_refl (Q.ofNat 24)) havg
              exact Q.eq_trans hm1 (q_mul_divNat_cancel 24 (by decide) _)
            exact Q.eq_trans h1 (Q.eq_trans (Q.eq_symm h24mul) hlub24)
          have hbound : Q.ofNat (2 * (3 * s1 + 2 * s2 + 3 * s3 + 12 * bNat (G [a, b, c, d]))) ≤
              (2 : Q) * Q.ofInt (psi6OnQuad col edge [a, b, c, d]) := by
            have hGQ_s : G [a, b, c, d] = true → s1 + s2 + s3 ≤ 5 := by
              intro hGQ
              have hlt6 := proper_subsets_lt_of_superset hU hQ4p hQ4p ((subsetB_eq_true _ _).mpr (fun _ h => h)) hLk hGQ
              simp only [List.length_cons, List.length_nil] at hlt6
              rw [hcnt] at hlt6; dsimp only [s1, s2, s3, col, edge]; omega
            have hle12 := psi6Scaled12_ge_lubell (col a) (col b) (col c) (col d)
                (edge a b) (edge a c) (edge a d) (edge b c) (edge b d) (edge c d)
                (G [a, b, c, d]) s3 hs3_le_tok hGQ_s
            show ((2 * (3 * s1 + 2 * s2 + 3 * s3 + 12 * bNat (G [a, b, c, d])) : Nat) : Int) * 1 ≤
                 (2 * psi6OnQuad col edge [a, b, c, d]) * 1
            simp only [psi6OnQuad]; omega
          exact Q.le_congr (Q.eq_symm hsum_eq) (Q.eq_refl _) hbound
      have hsum_u := sumQ_le_sumQ hinner
      have hconst : sumQ (perms Urest) (fun _ => (2 : Q) * Q.ofInt (psi6OnQuad col edge [a, b, c, d])) ≈
          Q.ofNat (2 * fact (m - 4)) * Q.ofInt (psi6OnQuad col edge [a, b, c, d]) := by
        refine Q.eq_trans (sumQ_const _ _) ?_
        rw [length_perms, hUrest_len]
        show ((fact (m - 4) : Int) * (2 * psi6OnQuad col edge [a, b, c, d])) * 1 =
             (((2 * fact (m - 4) : Nat) : Int) * psi6OnQuad col edge [a, b, c, d]) * 1
        simp only [Int.natCast_mul]; ac_rfl
      exact Q.le_congr (Q.eq_symm hsw) hconst hsum_u
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [List.length_nil, List.length_cons] at hQ4len; omega
  -- Step 4: Sum hperQ over Q4 ∈ kSubsets U 4, divide by fact m = 24 * fact (m - 4) * choose m 4, and apply psi6_avg_bound
  have hsum_all : sumQ (perms U) (fun π => Q.ofNat (chainHits U G π)) ≤
      Q.ofNat (2 * fact (m - 4)) * Q.ofInt (sumInt (kSubsets U 4) (psi6OnQuad col edge)) := by
    have hstep1 := Q.le_trans hsplit_all (Q.le_congr (Q.eq_symm hdecomp) (Q.eq_refl _) (sumQ_le_sumQ hperQ))
    have hpull : sumQ (kSubsets U 4) (fun Q4 => Q.ofNat (2 * fact (m - 4)) * Q.ofInt (psi6OnQuad col edge Q4)) ≈
        Q.ofNat (2 * fact (m - 4)) * Q.ofInt (sumInt (kSubsets U 4) (psi6OnQuad col edge)) :=
      Q.eq_trans (sumQ_mul_left _ _ _) (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (sumInt_eq_sumQ _ _)))
    exact Q.le_congr (Q.eq_refl _) hpull hstep1
  have hdiv := Q.divNat_le_divNat (fact m) (fact_pos m) hsum_all
  have hden_eq : Q.divNat (Q.ofNat (2 * fact (m - 4)) * Q.ofInt (sumInt (kSubsets U 4) (psi6OnQuad col edge)))
        (fact m) (fact_pos m) ≈
      Q.divNat (Q.ofInt (sumInt (kSubsets U 4) (psi6OnQuad col edge)))
        (12 * choose m 4) (Nat.mul_pos (by decide) (choose_pos (by omega))) := by
    have hch := choose_mul_fact (n := m) (k := 4) (by omega)
    have hf4 : fact 4 = 24 := rfl
    rw [hf4] at hch
    show (((2 * fact (m - 4) : Nat) : Int) * sumInt (kSubsets U 4) (psi6OnQuad col edge)) * ((1 * (12 * choose m 4) : Nat) : Int) =
         sumInt (kSubsets U 4) (psi6OnQuad col edge) * (((1 * 1) * fact m : Nat) : Int)
    rw [← hch]
    simp only [Nat.one_mul, Int.natCast_mul]
    have h24 : ((24 : Nat) : Int) = ((2 : Nat) : Int) * ((12 : Nat) : Int) := rfl
    rw [h24]; ac_rfl
  exact Q.le_trans (Q.le_congr (Q.eq_symm (lubell_eq_chain_avg hU G)) hden_eq hdiv)
    (psi6_avg_bound hU hm col edge (familyEdge_symm U G) (familyEdge_irrefl U G))

/-! ## Unrestricted All-Layer `D₅`-Free and `D₆`-Free Cardinality Bounds (All `n ≥ 1`) -/

/-- Helper: top-tail cardinality bound `|F_hi| ≤ (12 / n) * choose n (n / 2)` for `n ≥ 12`. -/
theorem high_tail_card_bound {U : List Nat} (hU : U.Nodup) {n : Nat} (hUlen : U.length = n)
    (h12 : 12 ≤ n) (hn : 0 < n) (F : List Nat → Bool) :
    let np := n / 4
    let F_hi (S : List Nat) : Bool := F S && decide (n - np < S.length)
    Q.ofNat ((powerset U).filter F_hi).length ≤
    Q.mk' 12 n hn * Q.ofNat (choose n (n / 2)) := by
  intro np F_hi
  have h1 : ((powerset U).filter F_hi).length ≤
      ((powerset U).filter (fun S => decide (n - np < S.length))).length := by
    have hgen : ∀ (L : List (List Nat)), (L.filter F_hi).length ≤
        (L.filter (fun S => decide (n - np < S.length))).length := by
      intro L; induction L with
      | nil => simp
      | cons S Ls ih =>
        simp only [List.filter_cons, F_hi] at ih ⊢
        cases F S <;> cases decide (n - np < S.length) <;> simp <;> omega
    exact hgen (powerset U)
  have hperm : (((powerset U).filter (fun S => decide (n - np < S.length))).map (complU U)).Perm
      ((powerset U).filter (fun S => decide (S.length < np))) := by
    have hnd1 : (((powerset U).filter (fun S => decide (n - np < S.length))).map (complU U)).Nodup := by
      have hgen : ∀ (L : List (List Nat)), L.Nodup → (∀ S, S ∈ L → S ∈ powerset U) → (L.map (complU U)).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons S Ls ihL =>
          intro hndL hmemL
          rcases List.nodup_cons.mp hndL with ⟨hnot, hLs⟩
          refine List.nodup_cons.mpr ⟨?_, ihL hLs (fun x hx => hmemL x (List.mem_cons_of_mem S hx))⟩
          intro hm; rcases List.mem_map.mp hm with ⟨S', hS', heq⟩
          have hb := congrArg (complU U) heq
          rw [complU_complU hU (hmemL S' (List.mem_cons_of_mem S hS')),
              complU_complU hU (hmemL S (List.mem_cons_self ..))] at hb
          exact hnot (hb ▸ hS')
      exact hgen _ ((nodup_powerset hU).filter _) (fun S hS => (List.mem_filter.mp hS).1)
    rw [perm_ext_iff_of_nodup' hnd1 ((nodup_powerset hU).filter _)]
    intro T
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨S, hSf, rfl⟩
      rcases List.mem_filter.mp hSf with ⟨hSp, hgt⟩
      simp only [decide_eq_true_eq] at hgt
      have hlen := length_complU hU hSp
      have hSle := powerset_length_le hSp
      exact List.mem_filter.mpr ⟨complU_mem_powerset U S, decide_eq_true_eq.mpr (by omega)⟩
    · intro hTf
      rcases List.mem_filter.mp hTf with ⟨hTp, hlt⟩
      simp only [decide_eq_true_eq] at hlt
      have hlen := length_complU hU hTp
      have hTle := powerset_length_le hTp
      exact List.mem_map.mpr ⟨complU U T,
        List.mem_filter.mpr ⟨complU_mem_powerset U T, decide_eq_true_eq.mpr (by omega)⟩,
        complU_complU hU hTp⟩
  have hlen_eq : ((powerset U).filter (fun S => decide (n - np < S.length))).length = sumChoose n np := by
    have hp := hperm.length_eq
    rw [List.length_map, count_powerset_lt hU np, hUlen] at hp; exact hp
  have hbt := binomial_tail_bound h12
  have hnat : ((powerset U).filter F_hi).length * n ≤ 12 * choose n (n / 2) := by
    have hle : ((powerset U).filter F_hi).length ≤ sumChoose n np := by omega
    have hmul := Nat.mul_le_mul_right n hle
    have h2 : 2 * (((powerset U).filter F_hi).length * n) ≤ 2 * (12 * choose n (n / 2)) := by
      calc 2 * (((powerset U).filter F_hi).length * n)
          ≤ 2 * (sumChoose n np * n) := Nat.mul_le_mul_left 2 hmul
        _ = 2 * n * sumChoose n np := by ac_rfl
        _ ≤ 24 * choose n (n / 2) := hbt
        _ = 2 * (12 * choose n (n / 2)) := by ac_rfl
    omega
  show (((powerset U).filter F_hi).length : Int) * ((n * 1 : Nat) : Int) ≤
       (12 * (choose n (n / 2) : Int)) * 1
  simp only [Nat.mul_one, Int.mul_one]
  have := Int.ofNat_le.mpr hnat
  simp only [Int.natCast_mul] at this
  exact this

/-- Helper: filtering a weak `D_k`-free family preserves `IsDkFree`. -/
theorem isDkFree_of_sub {U : List Nat} {k : Nat} {F F' : List Nat → Bool}
    (hDk : IsDkFree U k F) (hsub : ∀ S, F' S = true → F S = true) :
    IsDkFree U k F' := by
  intro A hA C hC hFA' hFC' hAC
  have hlt := hDk A hA C hC (hsub A hFA') (hsub C hFC') hAC
  have hle : ((powerset U).filter (fun B => F' B && strictSubB A B && strictSubB B C)).length ≤
      ((powerset U).filter (fun B => F B && strictSubB A B && strictSubB B C)).length := by
    have hgen : ∀ (L : List (List Nat)),
        (L.filter (fun B => F' B && strictSubB A B && strictSubB B C)).length ≤
        (L.filter (fun B => F B && strictSubB A B && strictSubB B C)).length := by
      intro L; induction L with
      | nil => simp
      | cons B Bs ih =>
        simp only [List.filter_cons]
        cases h1 : F' B
        · cases F B <;> cases strictSubB A B <;> cases strictSubB B C <;> simp <;> omega
        · rw [hsub B h1]; cases strictSubB A B <;> cases strictSubB B C <;> simp <;> omega
    exact hgen (powerset U)
  omega

/-- Helper: partition `F` into `|S| ≤ m` and `m < |S|`. -/
theorem card_split_cutoff (U : List Nat) (m : Nat) (F : List Nat → Bool) :
    ((powerset U).filter F).length =
    ((powerset U).filter (fun S => F S && decide (S.length ≤ m))).length +
    ((powerset U).filter (fun S => F S && decide (m < S.length))).length := by
  have hgen : ∀ (L : List (List Nat)),
      (L.filter F).length =
      (L.filter (fun S => F S && decide (S.length ≤ m))).length +
      (L.filter (fun S => F S && decide (m < S.length))).length := by
    intro L; induction L with
    | nil => rfl
    | cons S Ls ih =>
      simp only [List.filter_cons]
      cases F S
      · simp; exact ih
      · by_cases h : S.length ≤ m
        · have hnot : ¬(m < S.length) := by omega
          simp [h, hnot]; omega
        · have hgt : m < S.length := by omega
          simp [h, hgt]; omega
  exact hgen (powerset U)

/-- **MAIN THEOREM A (Unrestricted All-Layer `D₅`-Free Cardinality Bound):**
    For every finite `n ≥ 1` and every weak `D₅`-free family `F ⊆ 2^[n]` across all layers,
    `|F| ≤ (13 / 4 + 28 / n) * choose n (n / 2)`. -/
theorem alllayer_d5_free_card_bound {n : Nat} (hn : 0 < n) {F : List Nat → Bool}
    (hD5 : IsDkFree (List.range n) 5 F) :
    Q.ofNat ((powerset (List.range n)).filter F).length ≤
    (cD5Q + Q.mk' 28 n hn) * Q.ofNat (choose n (n / 2)) := by
  let U := List.range n
  have hU : U.Nodup := nodup_range' n
  have hUlen : U.length = n := List.length_range
  by_cases h16 : 16 ≤ n
  · let np := n / 4
    let F_lo (S : List Nat) : Bool := F S && decide (S.length ≤ n - np)
    let F_hi (S : List Nat) : Bool := F S && decide (n - np < S.length)
    have hD5_lo : IsDkFree U 5 F_lo := isDkFree_of_sub hD5 (fun S h => (Bool.and_eq_true _ _).mp h |>.1)
    have hnp4 : 4 ≤ np := by omega
    have hnp3 : 0 < np - 3 := by omega
    -- Lubell bound on F_lo via min-element chain partition + lambda5_free_lubell_bound
    have hlub_lo : lubell U F_lo ≤ 1 + (cLam5Q + Q.mk' 1 (2 * (np - 3)) (by omega)) := by
      refine lubell_le_one_add_max_upward hU F_lo
        (Q.le_congr (Q.zero_add 0) (Q.eq_refl _) (Q.add_le_add (by decide : (0 : Q) ≤ cLam5Q) (by
          show (0 : Int) * ((2 * (np - 3) : Nat) : Int) ≤ 1 * 1; omega))) ?_
      intro A hAp hFA
      have hLk := upward_isLambdaKFree hU hAp hD5_lo hFA
      have hAlen : A.length ≤ n - np := by
        have := (Bool.and_eq_true _ _).mp hFA |>.2; exact decide_eq_true_eq.mp this
      have hClen : np ≤ (complU U A).length := by rw [length_complU hU hAp, hUlen]; omega
      have hCnd : (complU U A).Nodup := hU.filter _
      have hbd := lambda5_free_lubell_bound hCnd (by omega) hLk
      have hmono : Q.mk' 1 (2 * ((complU U A).length - 3)) (by omega) ≤ Q.mk' 1 (2 * (np - 3)) (by omega) := by
        show (1 : Int) * ((2 * (np - 3) : Nat) : Int) ≤ 1 * ((2 * ((complU U A).length - 3) : Nat) : Int)
        omega
      exact Q.le_trans hbd (Q.add_le_add_left cLam5Q hmono)
    have hcard_lo : Q.ofNat ((powerset U).filter F_lo).length ≤
        (cD5Q + Q.mk' 1 (2 * (np - 3)) (by omega)) * Q.ofNat (choose n (n / 2)) := by
      have h1 := card_le_lubell_mul_mid (U := U) F_lo
      rw [hUlen] at h1
      have hre : 1 + (cLam5Q + Q.mk' 1 (2 * (np - 3)) (by omega)) ≈
          cD5Q + Q.mk' 1 (2 * (np - 3)) (by omega) :=
        Q.eq_trans (Q.eq_symm (Q.add_assoc 1 cLam5Q _)) (Q.add_congr (Q.eq_symm cD5Q_eq) (Q.eq_refl _))
      exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_right (Q.ofNat_nonneg _) (Q.le_congr (Q.eq_refl _) hre hlub_lo))
    have hcard_hi : Q.ofNat ((powerset U).filter F_hi).length ≤
        Q.mk' 12 n hn * Q.ofNat (choose n (n / 2)) :=
      high_tail_card_bound hU hUlen (by omega) hn F
    -- Consolidate error: 1 / (2*(np - 3)) + 12 / n ≤ 28 / n (since 19 * (np - 3) ≥ n for n ≥ 16)
    have herr : cD5Q + Q.mk' 1 (2 * (np - 3)) (by omega) + Q.mk' 12 n hn ≤ cD5Q + Q.mk' 28 n hn := by
      have hsub : Q.mk' 1 (2 * (np - 3)) (by omega) ≤ Q.mk' 16 n hn := by
        show (1 : Int) * (n : Int) ≤ 16 * ((2 * (np - 3) : Nat) : Int)
        have : n ≤ 32 * (np - 3) := by omega
        omega
      have h16_12 : Q.mk' 16 n hn + Q.mk' 12 n hn ≈ Q.mk' 28 n hn := by
        show ((16 : Int) * (n : Int) + 12 * (n : Int)) * (n : Int) = 28 * ((n * n : Nat) : Int)
        simp only [Int.natCast_mul, ← Int.add_mul, Int.mul_assoc]; omega
      exact Q.le_congr (Q.eq_symm (Q.add_assoc cD5Q _ _)) (Q.add_congr (Q.eq_refl cD5Q) h16_12)
        (Q.add_le_add_left cD5Q (Q.add_le_add_right (Q.mk' 12 n hn) hsub))
    have hsplit_eq : Q.ofNat ((powerset U).filter F).length ≈
        Q.ofNat ((powerset U).filter F_lo).length + Q.ofNat ((powerset U).filter F_hi).length := by
      rw [card_split_cutoff U (n - np) F]; exact Q.ofNat_add _ _
    have hsum := Q.add_le_add hcard_lo hcard_hi
    exact Q.le_trans (Q.le_congr (Q.eq_symm hsplit_eq) (Q.eq_symm (Q.add_mul _ _ _)) hsum)
      (Q.mul_le_mul_of_nonneg_right (Q.ofNat_nonneg _) herr)
  · -- Small n (1 ≤ n ≤ 15): |F| ≤ 2^n ≤ (13/4 + 28/n) * choose n (n/2)
    have hsmall := small_n_d5_bound hn (by omega)
    have hcard_le : ((powerset U).filter F).length ≤ 2 ^ n := by
      have h1 := List.length_filter_le F (powerset U)
      rw [powerset_length, hUlen] at h1; exact h1
    have hmul : 4 * n * ((powerset U).filter F).length ≤ (13 * n + 112) * choose n (n / 2) :=
      Nat.le_trans (Nat.mul_le_mul_left (4 * n) hcard_le) hsmall
    show (((powerset U).filter F).length : Int) * (((4 * n) * 1 : Nat) : Int) ≤
         ((13 * (n : Int) + 28 * 4) * (choose n (n / 2) : Int)) * 1
    simp only [Nat.mul_one, Int.mul_one]
    have hcast := Int.ofNat_le.mpr hmul
    simp only [Int.natCast_mul, Int.natCast_add] at hcast
    have h112 : (28 : Int) * 4 = 112 := rfl
    rw [h112, Int.mul_comm (((powerset U).filter F).length : Int)]; exact hcast

/-- **MAIN THEOREM B (Unrestricted All-Layer `D₆`-Free Cardinality Bound):**
    For every finite `n ≥ 1` and every weak `D₆`-free family `F ⊆ 2^[n]` across all layers,
    `|F| ≤ (113 / 32 + 24 / n) * choose n (n / 2)`. -/
theorem alllayer_d6_free_card_bound {n : Nat} (hn : 0 < n) {F : List Nat → Bool}
    (hD6 : IsDkFree (List.range n) 6 F) :
    Q.ofNat ((powerset (List.range n)).filter F).length ≤
    (cD6Q + Q.mk' 24 n hn) * Q.ofNat (choose n (n / 2)) := by
  let U := List.range n
  have hU : U.Nodup := nodup_range' n
  have hUlen : U.length = n := List.length_range
  by_cases h16 : 16 ≤ n
  · let np := n / 4
    let F_lo (S : List Nat) : Bool := F S && decide (S.length ≤ n - np)
    let F_hi (S : List Nat) : Bool := F S && decide (n - np < S.length)
    have hD6_lo : IsDkFree U 6 F_lo := isDkFree_of_sub hD6 (fun S h => (Bool.and_eq_true _ _).mp h |>.1)
    have hnp4 : 4 ≤ np := by omega
    have hnp3 : 0 < np - 3 := by omega
    have hlub_lo : lubell U F_lo ≤ 1 + (cLam6Q + Q.mk' 25 (72 * (np - 3)) (by omega)) := by
      refine lubell_le_one_add_max_upward hU F_lo
        (Q.le_congr (Q.zero_add 0) (Q.eq_refl _) (Q.add_le_add (by decide : (0 : Q) ≤ cLam6Q) (by
          show (0 : Int) * ((72 * (np - 3) : Nat) : Int) ≤ 25 * 1; omega))) ?_
      intro A hAp hFA
      have hLk := upward_isLambdaKFree hU hAp hD6_lo hFA
      have hAlen : A.length ≤ n - np := by
        have := (Bool.and_eq_true _ _).mp hFA |>.2; exact decide_eq_true_eq.mp this
      have hClen : np ≤ (complU U A).length := by rw [length_complU hU hAp, hUlen]; omega
      have hCnd : (complU U A).Nodup := hU.filter _
      have hbd := lambda6_free_lubell_bound hCnd (by omega) hLk
      have hmono : Q.mk' 25 (72 * ((complU U A).length - 3)) (by omega) ≤ Q.mk' 25 (72 * (np - 3)) (by omega) := by
        show (25 : Int) * ((72 * (np - 3) : Nat) : Int) ≤ 25 * ((72 * ((complU U A).length - 3) : Nat) : Int)
        omega
      exact Q.le_trans hbd (Q.add_le_add_left cLam6Q hmono)
    have hcard_lo : Q.ofNat ((powerset U).filter F_lo).length ≤
        (cD6Q + Q.mk' 25 (72 * (np - 3)) (by omega)) * Q.ofNat (choose n (n / 2)) := by
      have h1 := card_le_lubell_mul_mid (U := U) F_lo
      rw [hUlen] at h1
      have hre : 1 + (cLam6Q + Q.mk' 25 (72 * (np - 3)) (by omega)) ≈
          cD6Q + Q.mk' 25 (72 * (np - 3)) (by omega) :=
        Q.eq_trans (Q.eq_symm (Q.add_assoc 1 cLam6Q _)) (Q.add_congr (Q.eq_symm cD6Q_eq) (Q.eq_refl _))
      exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_right (Q.ofNat_nonneg _) (Q.le_congr (Q.eq_refl _) hre hlub_lo))
    have hcard_hi : Q.ofNat ((powerset U).filter F_hi).length ≤
        Q.mk' 12 n hn * Q.ofNat (choose n (n / 2)) :=
      high_tail_card_bound hU hUlen (by omega) hn F
    -- Consolidate error: 25 / (72*(np - 3)) + 12 / n ≤ 24 / n (since 25*n ≤ 12*72*(np - 3) = 864*(np - 3) for n ≥ 16)
    have herr : cD6Q + Q.mk' 25 (72 * (np - 3)) (by omega) + Q.mk' 12 n hn ≤ cD6Q + Q.mk' 24 n hn := by
      have hsub : Q.mk' 25 (72 * (np - 3)) (by omega) ≤ Q.mk' 12 n hn := by
        show (25 : Int) * (n : Int) ≤ 12 * ((72 * (np - 3) : Nat) : Int)
        have : 25 * n ≤ 864 * (np - 3) := by omega
        omega
      have h12_12 : Q.mk' 12 n hn + Q.mk' 12 n hn ≈ Q.mk' 24 n hn := by
        show ((12 : Int) * (n : Int) + 12 * (n : Int)) * (n : Int) = 24 * ((n * n : Nat) : Int)
        simp only [Int.natCast_mul, ← Int.add_mul, Int.mul_assoc]; omega
      exact Q.le_congr (Q.eq_symm (Q.add_assoc cD6Q _ _)) (Q.add_congr (Q.eq_refl cD6Q) h12_12)
        (Q.add_le_add_left cD6Q (Q.add_le_add_right (Q.mk' 12 n hn) hsub))
    have hsplit_eq : Q.ofNat ((powerset U).filter F).length ≈
        Q.ofNat ((powerset U).filter F_lo).length + Q.ofNat ((powerset U).filter F_hi).length := by
      rw [card_split_cutoff U (n - np) F]; exact Q.ofNat_add _ _
    have hsum := Q.add_le_add hcard_lo hcard_hi
    exact Q.le_trans (Q.le_congr (Q.eq_symm hsplit_eq) (Q.eq_symm (Q.add_mul _ _ _)) hsum)
      (Q.mul_le_mul_of_nonneg_right (Q.ofNat_nonneg _) herr)
  · -- Small n (1 ≤ n ≤ 15): |F| ≤ 2^n ≤ (113/32 + 24/n) * choose n (n/2)
    have hsmall := small_n_d6_bound hn (by omega)
    have hcard_le : ((powerset U).filter F).length ≤ 2 ^ n := by
      have h1 := List.length_filter_le F (powerset U)
      rw [powerset_length, hUlen] at h1; exact h1
    have hmul : 32 * n * ((powerset U).filter F).length ≤ (113 * n + 768) * choose n (n / 2) :=
      Nat.le_trans (Nat.mul_le_mul_left (32 * n) hcard_le) hsmall
    show (((powerset U).filter F).length : Int) * (((32 * n) * 1 : Nat) : Int) ≤
         ((113 * (n : Int) + 24 * 32) * (choose n (n / 2) : Int)) * 1
    simp only [Nat.mul_one, Int.mul_one]
    have hcast := Int.ofNat_le.mpr hmul
    simp only [Int.natCast_mul, Int.natCast_add] at hcast
    have h768 : (24 : Int) * 32 = 768 := rfl
    rw [h768, Int.mul_comm (((powerset U).filter F).length : Int)]; exact hcast

/-! ## Main bundled theorems & Finite Non-Vacuity / Rejection Probes -/

/-- **Main Theorem 1 (`D₅`):**
    Bundles the unrestricted all-layer `D₅`-free cardinality upper bound `13 / 4 + 28 / n`
    with the exact rational strict improvement over Griggs-Li-Lu (2012) (`10 / 3`, gap `1 / 12`)
    and explicit crossover for all `n ≥ 337`. -/
theorem alllayer_d5_beats_gll_record :
    (∀ (n : Nat) (hn : 0 < n) (F : List Nat → Bool),
      IsDkFree (List.range n) 5 F →
      Q.ofNat ((powerset (List.range n)).filter F).length ≤
        (cD5Q + Q.mk' 28 n hn) * Q.ofNat (choose n (n / 2))) ∧
    cD5Q < cGll5Q ∧
    (cGll5Q - cD5Q ≈ Q.mk' 1 12 (by decide)) ∧
    (∀ (n : Nat) (hn : 337 ≤ n), cD5Q + Q.mk' 28 n (by omega) < cGll5Q) := by
  refine ⟨fun _ hn _ h => alllayer_d5_free_card_bound hn h, cD5_beats_gll, cD5_gap_gll, ?_⟩
  intro n hn
  show (13 * (n : Int) + 28 * 4) * 3 < 10 * ((4 * n : Nat) : Int)
  simp only [Int.natCast_mul]; omega

/-- **Main Theorem 2 (`D₆`):**
    Bundles the unrestricted all-layer `D₆`-free cardinality upper bound `113 / 32 + 24 / n`
    with the exact rational strict improvement over Griggs-Li-Lu (2012) (`11 / 3`, gap `13 / 96`)
    and explicit crossover for all `n ≥ 178`. -/
theorem alllayer_d6_beats_gll_record :
    (∀ (n : Nat) (hn : 0 < n) (F : List Nat → Bool),
      IsDkFree (List.range n) 6 F →
      Q.ofNat ((powerset (List.range n)).filter F).length ≤
        (cD6Q + Q.mk' 24 n hn) * Q.ofNat (choose n (n / 2))) ∧
    cD6Q < cGll6Q ∧
    (cGll6Q - cD6Q ≈ Q.mk' 13 96 (by decide)) ∧
    (∀ (n : Nat) (hn : 178 ≤ n), cD6Q + Q.mk' 24 n (by omega) < cGll6Q) := by
  refine ⟨fun _ hn _ h => alllayer_d6_free_card_bound hn h, cD6_beats_gll, cD6_gap_gll, ?_⟩
  intro n hn
  show (113 * (n : Int) + 24 * 32) * 3 < 11 * ((32 * n : Nat) : Int)
  simp only [Int.natCast_mul]; omega

/-- Decidable finite check for `IsDkFree U k F` (used for concrete non-vacuity and rejection probes). -/
def checkDkFreeB (U : List Nat) (k : Nat) (F : List Nat → Bool) : Bool :=
  (powerset U).all (fun A =>
    (powerset U).all (fun C =>
      !(F A && F C && strictSubB A C) ||
      decide (((powerset U).filter (fun B => F B && strictSubB A B && strictSubB B C)).length < k)))

theorem checkDkFreeB_iff (U : List Nat) (k : Nat) (F : List Nat → Bool) :
    checkDkFreeB U k F = true ↔ IsDkFree U k F := by
  unfold checkDkFreeB IsDkFree
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq]
  constructor
  · intro h A hA C hC hFA hFC hAC
    have h1 := h A hA C hC
    rcases h1 with ((hbad | hbad) | hbad) | hok
    · rw [hFA] at hbad; exact absurd hbad (by decide)
    · rw [hFC] at hbad; exact absurd hbad (by decide)
    · rw [hAC] at hbad; exact absurd hbad (by decide)
    · exact hok
  · intro h A hA C hC
    by_cases hFA : F A = true
    · by_cases hFC : F C = true
      · by_cases hAC : strictSubB A C = true
        · exact Or.inr (h A hA C hC hFA hFC hAC)
        · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hAC))
      · exact Or.inl (Or.inl (Or.inr (Bool.eq_false_iff.mpr hFC)))
    · exact Or.inl (Or.inl (Or.inl (Bool.eq_false_iff.mpr hFA)))

/-- Concrete non-vacuous `D₅`-free family on `B_4`: `∅`, singletons `{0},{1}`, all pairs except `{0,1}`,
    and all triples (`12` sets, Lubell value `10 / 3 > 13 / 4`, witnessing tightness of `overline{l}(D_5)`). -/
def probeD5Extremal4 (S : List Nat) : Bool :=
  match S.length with
  | 0 => true
  | 1 => decide (S == [0] || S == [1])
  | 2 => !(S == [0, 1])
  | 3 => true
  | _ => false

/-- Concrete family on `B_3` with 5 interior sets between `∅` and `{0,1,2}`:
    contains weak `D₅`, but is weak `D₆`-free (strictly separating `D₅` and `D₆`). -/
def probeSepD5D6 (S : List Nat) : Bool :=
  !(S == [0, 1])

/-- Full Boolean lattice `2^[3]` (contains both weak `D₅` and weak `D₆`). -/
def probeFull3 (_ : List Nat) : Bool := true

/-- Non-vacuity probe 1: `probeD5Extremal4` is weak `D₅`-free on `B_4` with exact Lubell `10/3`. -/
theorem probe_d5_nonvacuous :
    IsDkFree (List.range 4) 5 probeD5Extremal4 ∧
    lubell (List.range 4) probeD5Extremal4 ≈ Q.mk' 10 3 (by decide) ∧
    ((powerset (List.range 4)).filter probeD5Extremal4).length = 12 := by
  exact ⟨(checkDkFreeB_iff (List.range 4) 5 probeD5Extremal4).mp (by decide), by decide, by decide⟩

/-- Non-vacuity and separation probe 2: `probeSepD5D6` on `B_3` is weak `D₆`-free (`7` sets)
    and is REJECTED by `IsDkFree (List.range 3) 5`. -/
theorem probe_d6_nonvacuous_and_separates_d5 :
    IsDkFree (List.range 3) 6 probeSepD5D6 ∧
    ¬ IsDkFree (List.range 3) 5 probeSepD5D6 ∧
    HasWeakDk (List.range 3) 5 probeSepD5D6 ∧
    ((powerset (List.range 3)).filter probeSepD5D6).length = 7 := by
  have h6 : IsDkFree (List.range 3) 6 probeSepD5D6 :=
    (checkDkFreeB_iff (List.range 3) 6 probeSepD5D6).mp (by decide)
  have hnot5 : ¬ IsDkFree (List.range 3) 5 probeSepD5D6 := by
    intro h
    have hb := (checkDkFreeB_iff (List.range 3) 5 probeSepD5D6).mpr h
    exact absurd hb (by decide)
  have hhas5 : HasWeakDk (List.range 3) 5 probeSepD5D6 := by
    -- Construct explicit witness without classical double negation
    let bs : Fin 5 → List Nat := fun i =>
      match i.val with
      | 0 => [0]
      | 1 => [1]
      | 2 => [2]
      | 3 => [0, 2]
      | _ => [1, 2]
    refine ⟨[], [0, 1, 2], bs, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · have hfin5 : ∀ (i : Fin 5),
          i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ ∨ i = ⟨4, by decide⟩ := by
        intro ⟨v, hv⟩
        match v with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr (Or.inl rfl)
        | 2 => exact Or.inr (Or.inr (Or.inl rfl))
        | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        | _ + 5 => omega
      intro i; rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;> decide
    · have hfin5 : ∀ (i : Fin 5),
          i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ ∨ i = ⟨4, by decide⟩ := by
        intro ⟨v, hv⟩
        match v with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr (Or.inl rfl)
        | 2 => exact Or.inr (Or.inr (Or.inl rfl))
        | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        | _ + 5 => omega
      intro i j heq
      rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;>
        rcases hfin5 j with rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd heq (by decide)
  exact ⟨h6, hnot5, hhas5, by decide⟩

/-- Rejection probe 3: the full lattice `2^[3]` is rejected by BOTH `IsDkFree ... 5` and `IsDkFree ... 6`. -/
theorem probe_full3_rejected_by_d5_and_d6 :
    ¬ IsDkFree (List.range 3) 5 probeFull3 ∧
    ¬ IsDkFree (List.range 3) 6 probeFull3 ∧
    HasWeakDk (List.range 3) 6 probeFull3 := by
  have hnot5 : ¬ IsDkFree (List.range 3) 5 probeFull3 := fun h =>
    absurd ((checkDkFreeB_iff (List.range 3) 5 probeFull3).mpr h) (by decide)
  have hnot6 : ¬ IsDkFree (List.range 3) 6 probeFull3 := fun h =>
    absurd ((checkDkFreeB_iff (List.range 3) 6 probeFull3).mpr h) (by decide)
  have hhas6 : HasWeakDk (List.range 3) 6 probeFull3 := by
    let bs : Fin 6 → List Nat := fun i =>
      match i.val with
      | 0 => [0]
      | 1 => [1]
      | 2 => [2]
      | 3 => [0, 1]
      | 4 => [0, 2]
      | _ => [1, 2]
    have hfin6 : ∀ (i : Fin 6),
        i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨
        i = ⟨3, by decide⟩ ∨ i = ⟨4, by decide⟩ ∨ i = ⟨5, by decide⟩ := by
      intro ⟨v, hv⟩
      match v with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr (Or.inl rfl))
      | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      | _ + 6 => omega
    refine ⟨[], [0, 1, 2], bs, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · intro i; rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i j heq
      rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hfin6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd heq (by decide)
  exact ⟨hnot5, hnot6, hhas6⟩

end AllLayerDk
