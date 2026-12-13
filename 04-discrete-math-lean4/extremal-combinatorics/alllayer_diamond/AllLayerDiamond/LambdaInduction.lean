-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import AllLayerDiamond.Bernstein
import AllLayerDiamond.Combinatorics

/-!
# Lemma 2.1: Finite-`n` Variance-Weighted `Λ`-Free Induction

Proves the exact finite-`n` inductive bound for `Λ`-free families with forbidden
element set `X` and forbidden antichain `calX`:
  `lubell U F ≤ evalA (|X| / |U|) + β * (dFunc U F + (1 - |X| / |U|) * muD U X calX) - alphaO U X calX + K / n'`
where `β = 6/5` and `K = 16/5`, by strong induction on `|U|`.
-/

namespace AllLayerDiamond

/-! ## Canonical Element-Insertion Bijection `insU` Between `U.erase o` and `U` -/

/-- Canonical set in `powerset U` obtained by inserting `o ∈ U` into `T ∈ powerset (U.erase o)`. -/
def insU (U : List Nat) (o : Nat) (T : List Nat) : List Nat :=
  U.filter (fun z => (z == o) || decide (z ∈ T))

theorem insU_mem_powerset (U : List Nat) (o : Nat) (T : List Nat) :
    insU U o T ∈ powerset U :=
  filter_mem_powerset U _

theorem mem_insU_iff {U : List Nat} {o : Nat} (ho : o ∈ U) {T : List Nat}
    (hT : T ∈ powerset (U.erase o)) (z : Nat) :
    z ∈ insU U o T ↔ z = o ∨ z ∈ T := by
  unfold insU
  simp only [List.mem_filter, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro (rfl | hzT)
    · exact ⟨ho, Or.inl rfl⟩
    · exact ⟨List.mem_of_mem_erase (powerset_subset hT z hzT), Or.inr hzT⟩

theorem erase_insU {U : List Nat} (hU : U.Nodup) {o : Nat} (ho : o ∈ U)
    {T : List Nat} (hT : T ∈ powerset (U.erase o)) :
    (insU U o T).erase o = T := by
  apply powerset_ext (hU.erase o) (erase_mem_powerset hU (insU_mem_powerset U o T) o) hT
  intro z
  have ho_not_T : o ∉ T := fun hm => (nodup_not_mem_erase' hU) (powerset_subset hT o hm)
  by_cases hzo : z = o
  · subst hzo
    have hnd := powerset_nodup_elem hU (insU_mem_powerset U z T)
    exact ⟨fun hm => absurd hm (nodup_not_mem_erase' hnd), fun hm => absurd hm ho_not_T⟩
  · rw [mem_erase_of_ne' hzo, mem_insU_iff ho hT z]
    exact ⟨fun h => h.resolve_left hzo, Or.inr⟩

theorem insU_erase {U : List Nat} (hU : U.Nodup) {o : Nat} (ho : o ∈ U)
    {S : List Nat} (hS : S ∈ powerset U) (hoS : o ∈ S) :
    insU U o (S.erase o) = S := by
  apply powerset_ext hU (insU_mem_powerset U o (S.erase o)) hS
  intro z
  rw [mem_insU_iff ho (erase_mem_powerset hU hS o) z]
  by_cases hzo : z = o
  · subst hzo; exact ⟨fun _ => hoS, fun _ => Or.inl rfl⟩
  · rw [mem_erase_of_ne' hzo]
    exact ⟨fun h => h.resolve_left hzo, Or.inr⟩

theorem length_insU {U : List Nat} (hU : U.Nodup) {o : Nat} (ho : o ∈ U)
    {T : List Nat} (hT : T ∈ powerset (U.erase o)) :
    (insU U o T).length = T.length + 1 := by
  have ho_in : o ∈ insU U o T := (mem_insU_iff ho hT o).mpr (Or.inl rfl)
  have h1 := length_erase_of_mem' ho_in
  have hpos := List.length_pos_of_mem ho_in
  rw [erase_insU hU ho hT] at h1
  omega

theorem subsetB_insU_iff {U : List Nat} (hU : U.Nodup) {o : Nat} (ho : o ∈ U)
    {T1 T2 : List Nat} (hT1 : T1 ∈ powerset (U.erase o)) (hT2 : T2 ∈ powerset (U.erase o)) :
    subsetB (insU U o T1) (insU U o T2) = true ↔ subsetB T1 T2 = true := by
  simp only [subsetB_eq_true, mem_insU_iff ho hT1, mem_insU_iff ho hT2]
  constructor
  · intro h z hz1
    have hzo : z ≠ o := fun heq => by subst heq; exact absurd (powerset_subset hT1 z hz1) (nodup_not_mem_erase' hU)
    exact (h z (Or.inr hz1)).resolve_left hzo
  · intro h z hz
    rcases hz with rfl | hz1
    · exact Or.inl rfl
    · exact Or.inr (h z hz1)

theorem strictSubB_insU_iff {U : List Nat} (hU : U.Nodup) {o : Nat} (ho : o ∈ U)
    {T1 T2 : List Nat} (hT1 : T1 ∈ powerset (U.erase o)) (hT2 : T2 ∈ powerset (U.erase o)) :
    strictSubB (insU U o T1) (insU U o T2) = true ↔ strictSubB T1 T2 = true := by
  unfold strictSubB
  simp only [Bool.and_eq_true, decide_eq_true_eq, subsetB_insU_iff hU ho hT1 hT2,
    length_insU hU ho hT1, length_insU hU ho hT2]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩

theorem Q_divNat_congr {a b : Q} {d1 d2 : Nat} (h1 : 0 < d1) (h2 : 0 < d2)
    (hab : a ≈ b) (hd : d1 = d2) : Q.divNat a d1 h1 ≈ Q.divNat b d2 h2 := by
  subst hd
  exact Q.eq_trans (Q.divNat_eq_mul_inv a d1 h1)
    (Q.eq_trans (Q.mul_congr hab (Q.eq_refl _)) (Q.eq_symm (Q.divNat_eq_mul_inv b d1 h1)))

theorem take_map {α β : Type} (f : α → β) (l : List α) (k : Nat) :
    (l.map f).take k = (l.take k).map f := by
  induction l generalizing k with
  | nil => simp
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [List.map_cons, List.take_succ_cons, ih k]

theorem sumQ_indicator_eq_one {X : List Nat} (hXn : X.Nodup) {d : Nat} (hd : d ∈ X) :
    sumQ X (fun d' => if d' = d then (1 : Q) else 0) ≈ 1 := by
  induction X with
  | nil => exact absurd hd List.not_mem_nil
  | cons a as iha =>
    rcases List.nodup_cons.mp hXn with ⟨hanot, has⟩
    simp only [sumQ_cons]
    rcases List.mem_cons.mp hd with rfl | hdin
    · simp only [↓reduceIte]
      have hz : sumQ as (fun d' => if d' = d then (1 : Q) else 0) ≈ 0 :=
        Q.eq_trans (sumQ_congr (fun d' hd' => by
          have hne : d' ≠ d := fun h => hanot (h ▸ hd')
          simp [hne]; exact Q.eq_refl 0)) (sumQ_zero as)
      exact Q.eq_trans (Q.add_congr (Q.eq_refl 1) hz) (Q.add_zero 1)
    · have hne : a ≠ d := fun h => hanot (h ▸ hdin)
      simp only [hne, ↓reduceIte]
      exact Q.eq_trans (Q.zero_add _) (iha has hdin)

theorem onChain_cons_insU {U : List Nat} (hU : U.Nodup) {o : Nat} (ho : o ∈ U)
    {σ T : List Nat} (hσ : σ ∈ perms (U.erase o)) (hT : T ∈ powerset (U.erase o)) :
    onChain (o :: σ) (insU U o T) = onChain σ T := by
  have hπ : (o :: σ) ∈ perms U := by
    rw [mem_perms_iff] at hσ ⊢
    exact (List.Perm.cons o hσ).trans (perm_cons_erase' ho).symm
  have hne : insU U o T ≠ [] := by
    intro h
    have ho_in : o ∈ insU U o T := (mem_insU_iff ho hT o).mpr (Or.inl rfl)
    rw [h] at ho_in; exact List.not_mem_nil ho_in
  apply Bool.eq_iff_iff.mpr
  rw [onChain_cons_iff hU hπ (insU_mem_powerset U o T) hne, erase_insU hU ho hT]
  exact ⟨fun h => h.2, fun h => ⟨(mem_insU_iff ho hT o).mpr (Or.inl rfl), h⟩⟩

/-! ## Valid Forbidden Structure `(X, calX)` and Uniformization Lemma -/

/-- Valid forbidden element set `X ⊆ U` and forbidden antichain `calX` for `F` on `U`. -/
structure ValidForb (U : List Nat) (F : List Nat → Bool) (X : List Nat) (calX : List Nat → Bool) : Prop where
  hX_pow : X ∈ powerset U
  hcalX_anti : IsAntichain U calX
  hcalX_inter : ∀ D, D ∈ powerset U → calX D = true → (D.filter (fun z => decide (z ∈ X))).length = 1
  hF_disj : ∀ S, S ∈ powerset U → F S = true → ∀ z, z ∈ S → z ∉ X
  hF_unrel : ∀ S, S ∈ powerset U → F S = true → ∀ D, D ∈ powerset U → calX D = true → subsetB S D = false

/-- Helper: if `S ∈ powerset U` is nonempty and `∀ z ∈ S, z ∉ X`, then `S` contains no singleton `[d]` for `d ∈ X`,
    and if `D ∈ powerset U` has `|(D ∩ X)| = 1`, then `D ≠ []`. -/
theorem validForb_calX_nonempty {U : List Nat} {F : List Nat → Bool} {X : List Nat} {calX : List Nat → Bool}
    (hv : ValidForb U F X calX) {D : List Nat} (hD : D ∈ powerset U) (hcalD : calX D = true) :
    D ≠ [] := by
  intro hnil
  have h1 := hv.hcalX_inter D hD hcalD
  rw [hnil] at h1; simp at h1

theorem validForb_calX_unique_elem {U : List Nat} {F : List Nat → Bool} {X : List Nat} {calX : List Nat → Bool}
    (hv : ValidForb U F X calX) {D : List Nat} (hD : D ∈ powerset U) (hcalD : calX D = true) :
    ∃ d, d ∈ X ∧ d ∈ D ∧ ∀ d', d' ∈ X → d' ∈ D → d' = d := by
  have hlen := hv.hcalX_inter D hD hcalD
  cases hf : D.filter (fun z => decide (z ∈ X)) with
  | nil => rw [hf] at hlen; exact Nat.noConfusion hlen
  | cons d rest =>
    rw [hf] at hlen
    have hrest : rest = [] := by cases rest with | nil => rfl | cons _ _ => simp only [List.length_cons] at hlen; omega
    subst hrest
    have hd_mem : d ∈ D.filter (fun z => decide (z ∈ X)) := by rw [hf]; exact List.mem_cons_self ..
    rcases List.mem_filter.mp hd_mem with ⟨hdD, hdX⟩
    simp only [decide_eq_true_eq] at hdX
    refine ⟨d, hdX, hdD, ?_⟩
    intro d' hd'X hd'D
    have hmem' : d' ∈ D.filter (fun z => decide (z ∈ X)) :=
      List.mem_filter.mpr ⟨hd'D, decide_eq_true_eq.mpr hd'X⟩
    rw [hf] at hmem'
    exact List.mem_singleton.mp hmem'

/-- Cloned antichain `calX^{(d_0)}`: for a fixed `d_0 ∈ X`, clones the slice `calX_{d_0}` to every `d' ∈ X`. -/
def cloneCalX (U X : List Nat) (calX : List Nat → Bool) (d0 : Nat) (E : List Nat) : Bool :=
  match E.filter (fun z => decide (z ∈ X)) with
  | [d'] => calX (U.filter (fun z => (z == d0) || (decide (z ∈ E) && !(z == d'))))
  | _ => false

/-- Slice `calX_d`: sets in `calX` containing `d`. -/
def sliceCalX (calX : List Nat → Bool) (d : Nat) (E : List Nat) : Bool :=
  calX E && decide (d ∈ E)

/-- Elementwise transposition on canonical subsets of `U`. -/
def swapSet (U : List Nat) (d d' : Nat) (S : List Nat) : List Nat :=
  U.filter (fun z => decide (swapVal d d' z ∈ S))

theorem swapSet_mem_powerset (U : List Nat) (d d' : Nat) (S : List Nat) :
    swapSet U d d' S ∈ powerset U :=
  filter_mem_powerset U _

theorem mem_swapSet_iff {U : List Nat} {d d' : Nat} (hd : d ∈ U) (hd' : d' ∈ U)
    {S : List Nat} (hS : S ∈ powerset U) (z : Nat) :
    z ∈ swapSet U d d' S ↔ swapVal d d' z ∈ S := by
  unfold swapSet
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hsw
    refine ⟨?_, hsw⟩
    have hmemU := powerset_subset hS (swapVal d d' z) hsw
    unfold swapVal at hmemU
    by_cases h1 : z = d
    · subst h1; exact hd
    · by_cases h2 : z = d'
      · subst h2; exact hd'
      · simp [h1, h2] at hmemU; exact hmemU

theorem swapSet_invol {U : List Nat} (hU : U.Nodup) {d d' : Nat} (hd : d ∈ U) (hd' : d' ∈ U)
    {S : List Nat} (hS : S ∈ powerset U) :
    swapSet U d d' (swapSet U d d' S) = S := by
  apply powerset_ext hU (swapSet_mem_powerset U d d' _) hS
  intro z
  rw [mem_swapSet_iff hd hd' (swapSet_mem_powerset U d d' S), mem_swapSet_iff hd hd' hS, swapVal_invol]

theorem length_swapSet {U : List Nat} (hU : U.Nodup) {d d' : Nat} (hd : d ∈ U) (hd' : d' ∈ U)
    {S : List Nat} (hS : S ∈ powerset U) :
    (swapSet U d d' S).length = S.length := by
  have hperm : (S.map (swapVal d d')).Perm (swapSet U d d' S) := by
    have hnd1 : (S.map (swapVal d d')).Nodup :=
      nodup_map_of_inj (fun a b h => by
        have := congrArg (swapVal d d') h; rw [swapVal_invol, swapVal_invol] at this; exact this)
        (powerset_nodup_elem hU hS)
    have hnd2 : (swapSet U d d' S).Nodup := hU.filter _
    rw [perm_ext_iff_of_nodup' hnd1 hnd2]
    intro z
    rw [mem_swapSet_iff hd hd' hS z]
    constructor
    · intro hm; rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩; rw [swapVal_invol]; exact hw
    · intro hm; exact List.mem_map.mpr ⟨swapVal d d' z, hm, swapVal_invol d d' z⟩
  rw [← hperm.length_eq, List.length_map]

theorem onChain_map_swapVal {U : List Nat} (hU : U.Nodup) {d d' : Nat} (hd : d ∈ U) (hd' : d' ∈ U)
    {π S : List Nat} (hS : S ∈ powerset U) :
    onChain (π.map (swapVal d d')) (swapSet U d d' S) = onChain π S := by
  unfold onChain
  rw [length_swapSet hU hd hd' hS, take_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_map]
  constructor
  · intro h x hx
    have hsw : swapVal d d' x ∈ swapSet U d d' S :=
      (mem_swapSet_iff hd hd' hS _).mpr (by rw [swapVal_invol]; exact hx)
    rcases h (swapVal d d' x) hsw with ⟨w, hw, heq⟩
    have hwx : w = x := by
      have := congrArg (swapVal d d') heq; rw [swapVal_invol, swapVal_invol] at this; exact this
    exact hwx ▸ hw
  · intro h z hz
    have hx := (mem_swapSet_iff hd hd' hS z).mp hz
    exact ⟨swapVal d d' z, h (swapVal d d' z) hx, swapVal_invol d d' z⟩

/-- Clone validity + exact averaging of `muD` and `alphaO` over `d0 ∈ X` (Uniformization Lemma). -/
theorem cloneCalX_valid {U : List Nat} (hU : U.Nodup) {F : List Nat → Bool} {X : List Nat}
    {calX : List Nat → Bool} (hv : ValidForb U F X calX) {d0 : Nat} (hd0 : d0 ∈ X) :
    ValidForb U F X (cloneCalX U X calX d0) := by
  have hd0U : d0 ∈ U := powerset_subset hv.hX_pow d0 hd0
  -- Helper: if cloneCalX d0 E = true, extract unique d' ∈ X ∩ E and swapSet U d0 d' E ∈ calX
  have hchar : ∀ E, E ∈ powerset U → cloneCalX U X calX d0 E = true →
      ∃ d', d' ∈ X ∧ E.filter (fun z => decide (z ∈ X)) = [d'] ∧
        calX (swapSet U d0 d' E) = true := by
    intro E hE hcl
    unfold cloneCalX at hcl
    cases hf : E.filter (fun z => decide (z ∈ X)) with
    | nil => rw [hf] at hcl; cases hcl
    | cons d' rest =>
      cases rest with
      | cons _ _ => rw [hf] at hcl; cases hcl
      | nil =>
        rw [hf] at hcl; dsimp only at hcl
        have hd'_in : d' ∈ E.filter (fun z => decide (z ∈ X)) := by rw [hf]; exact List.mem_cons_self ..
        rcases List.mem_filter.mp hd'_in with ⟨hd'E, hd'X⟩
        simp only [decide_eq_true_eq] at hd'X
        have hd'U : d' ∈ U := powerset_subset hv.hX_pow d' hd'X
        have hsw_eq : U.filter (fun z => (z == d0) || (decide (z ∈ E) && !(z == d'))) = swapSet U d0 d' E := by
          apply powerset_ext hU (filter_mem_powerset U _) (swapSet_mem_powerset U d0 d' E)
          intro z
          rw [mem_swapSet_iff hd0U hd'U hE z]
          simp only [List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.not_eq_true', beq_eq_false_iff_ne]
          unfold swapVal
          by_cases hz0 : z = d0
          · subst hz0
            simp only [↓reduceIte, true_or, and_true]
            exact ⟨fun _ => hd'E, fun _ => hd0U⟩
          · by_cases hz' : z = d'
            · subst hz'
              simp only [hz0, ↓reduceIte, false_or, ne_eq, not_true_eq_false, and_false, false_iff]
              intro hd0E
              have hmem0 : d0 ∈ E.filter (fun z => decide (z ∈ X)) :=
                List.mem_filter.mpr ⟨hd0E, decide_eq_true_eq.mpr hd0⟩
              rw [hf] at hmem0
              exact hz0 (List.mem_singleton.mp hmem0).symm
            · simp only [hz0, hz', ↓reduceIte, false_or, ne_eq, not_false_eq_true, and_true]
              exact ⟨fun h => h.2, fun h => ⟨powerset_subset hE z h, h⟩⟩
        rw [hsw_eq] at hcl
        exact ⟨d', hd'X, rfl, hcl⟩
  refine ⟨hv.hX_pow, ?_, ?_, hv.hF_disj, ?_⟩
  · -- IsAntichain U (cloneCalX U X calX d0)
    intro E1 hE1 E2 hE2 hc1 hc2 hsub
    rcases hchar E1 hE1 hc1 with ⟨d1, hd1X, hf1, hcal1⟩
    rcases hchar E2 hE2 hc2 with ⟨d2, hd2X, hf2, hcal2⟩
    have hd1E1 : d1 ∈ E1 := (List.mem_filter.mp (hf1 ▸ List.mem_cons_self ..)).1
    have hd1E2 : d1 ∈ E2 := (subsetB_eq_true E1 E2).mp hsub d1 hd1E1
    have hd1_in2 : d1 ∈ E2.filter (fun z => decide (z ∈ X)) :=
      List.mem_filter.mpr ⟨hd1E2, decide_eq_true_eq.mpr hd1X⟩
    rw [hf2] at hd1_in2
    have hd12 : d1 = d2 := List.mem_singleton.mp hd1_in2
    subst hd12
    have hd1U : d1 ∈ U := powerset_subset hv.hX_pow d1 hd1X
    have hsub_sw : subsetB (swapSet U d0 d1 E1) (swapSet U d0 d1 E2) = true := by
      rw [subsetB_eq_true]
      intro z hz
      rw [mem_swapSet_iff hd0U hd1U hE2 z]
      exact (subsetB_eq_true E1 E2).mp hsub _ ((mem_swapSet_iff hd0U hd1U hE1 z).mp hz)
    have hsw_eq := hv.hcalX_anti _ (swapSet_mem_powerset U d0 d1 E1) _ (swapSet_mem_powerset U d0 d1 E2) hcal1 hcal2 hsub_sw
    have hback := congrArg (swapSet U d0 d1) hsw_eq
    rw [swapSet_invol hU hd0U hd1U hE1, swapSet_invol hU hd0U hd1U hE2] at hback
    exact hback
  · -- Intersection with X has length 1
    intro E hE hc
    rcases hchar E hE hc with ⟨d', _, hf, _⟩
    rw [hf]; rfl
  · -- Unrelated to F
    intro S hS hFS E hE hc
    rcases hchar E hE hc with ⟨d', hd'X, _, hcal⟩
    have hd'U : d' ∈ U := powerset_subset hv.hX_pow d' hd'X
    cases hsub : subsetB S E with
    | false => rfl
    | true =>
      exfalso
      have hsub_sw : subsetB S (swapSet U d0 d' E) = true := by
        rw [subsetB_eq_true]
        intro z hzS
        rw [mem_swapSet_iff hd0U hd'U hE z]
        have hznotX := hv.hF_disj S hS hFS z hzS
        have hzd0 : z ≠ d0 := fun h => hznotX (h ▸ hd0)
        have hzd' : z ≠ d' := fun h => hznotX (h ▸ hd'X)
        unfold swapVal; simp only [hzd0, hzd', ↓reduceIte]
        exact (subsetB_eq_true S E).mp hsub z hzS
      have hfalse := hv.hF_unrel S hS hFS _ (swapSet_mem_powerset U d0 d' E) hcal
      rw [hsub_sw] at hfalse; cases hfalse

/-- Exact `cloneCalX` hit characterization: for `d' ∈ X` and any `π ∈ perms U`,
    `hitsChain U (sliceCalX (cloneCalX U X calX d0) d') π = hitsChain U (sliceCalX calX d0) (π.map (swapVal d0 d'))`. -/
theorem hitsChain_clone_slice {U : List Nat} (hU : U.Nodup) {F : List Nat → Bool} {X : List Nat}
    {calX : List Nat → Bool} (hv : ValidForb U F X calX) {d0 d' : Nat} (hd0 : d0 ∈ X) (hd' : d' ∈ X)
    {π : List Nat} :
    hitsChain U (sliceCalX (cloneCalX U X calX d0) d') π =
    hitsChain U (sliceCalX calX d0) (π.map (swapVal d0 d')) := by
  have hd0U : d0 ∈ U := powerset_subset hv.hX_pow d0 hd0
  have hd'U : d' ∈ U := powerset_subset hv.hX_pow d' hd'
  -- Helper: sliceCalX (cloneCalX d0) d' E = true ↔ sliceCalX calX d0 (swapSet U d0 d' E) = true
  have hmem_iff : ∀ E, E ∈ powerset U →
      (sliceCalX (cloneCalX U X calX d0) d' E = true ↔ sliceCalX calX d0 (swapSet U d0 d' E) = true) := by
    intro E hE
    unfold sliceCalX cloneCalX
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hcl, hd'E⟩
      cases hf : E.filter (fun z => decide (z ∈ X)) with
      | nil => rw [hf] at hcl; cases hcl
      | cons d1 rest =>
        cases rest with
        | cons _ _ => rw [hf] at hcl; cases hcl
        | nil =>
          rw [hf] at hcl; dsimp only at hcl
          have hd'f : d' ∈ E.filter (fun z => decide (z ∈ X)) := List.mem_filter.mpr ⟨hd'E, decide_eq_true_eq.mpr hd'⟩
          rw [hf] at hd'f
          have hd1_eq : d1 = d' := (List.mem_singleton.mp hd'f).symm
          rw [hd1_eq] at hcl hf
          have hsw_eq : U.filter (fun z => (z == d0) || (decide (z ∈ E) && !(z == d'))) = swapSet U d0 d' E := by
            apply powerset_ext hU (filter_mem_powerset U _) (swapSet_mem_powerset U d0 d' E)
            intro z; rw [mem_swapSet_iff hd0U hd'U hE z]
            simp only [List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
              Bool.not_eq_true', beq_eq_false_iff_ne]
            unfold swapVal
            by_cases hz0 : z = d0
            · subst hz0; simp only [↓reduceIte, true_or, and_true]; exact ⟨fun _ => hd'E, fun _ => hd0U⟩
            · by_cases hz' : z = d'
              · subst hz'; simp only [hz0, ↓reduceIte, false_or, ne_eq, not_true_eq_false, and_false, false_iff]
                intro hd0E
                have hm : d0 ∈ E.filter (fun z => decide (z ∈ X)) := List.mem_filter.mpr ⟨hd0E, decide_eq_true_eq.mpr hd0⟩
                rw [hf] at hm; exact hz0 (List.mem_singleton.mp hm).symm
              · simp only [hz0, hz', ↓reduceIte, false_or, ne_eq, not_false_eq_true, and_true]
                exact ⟨fun h => h.2, fun h => ⟨powerset_subset hE z h, h⟩⟩
          rw [hsw_eq] at hcl
          refine ⟨hcl, (mem_swapSet_iff hd0U hd'U hE d0).mpr ?_⟩
          unfold swapVal; simp [hd'E]
    · rintro ⟨hcal, hd0_sw⟩
      have hd'E : d' ∈ E := by
        have := (mem_swapSet_iff hd0U hd'U hE d0).mp hd0_sw
        unfold swapVal at this; simp at this; exact this
      rcases validForb_calX_unique_elem hv (swapSet_mem_powerset U d0 d' E) hcal with ⟨u, huX, hu_sw, huniq⟩
      have hu_eq : u = d0 := (huniq d0 hd0 hd0_sw).symm
      rw [hu_eq] at huniq
      have hf : E.filter (fun z => decide (z ∈ X)) = [d'] := by
        apply powerset_ext hU (filter_mem_powerset E _ |> fun h => (mem_powerset_iff U _).mpr
          (((mem_powerset_iff E _).mp h).trans ((mem_powerset_iff U E).mp hE)))
          ((mem_powerset_iff U [d']).mpr (List.singleton_sublist.mpr hd'U))
        intro z
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
        constructor
        · rintro ⟨hzE, hzX⟩
          by_cases hzd' : z = d'
          · exact hzd'
          · exfalso
            by_cases hzd0 : z = d0
            · have hsw_d' : d' ∈ swapSet U d0 d' E :=
                (mem_swapSet_iff hd0U hd'U hE d').mpr (by
                  unfold swapVal
                  by_cases h0' : d' = d0
                  · exact absurd (hzd0.trans h0'.symm) hzd'
                  · simp [h0', hzd0 ▸ hzE])
              exact hzd' (hzd0.trans (huniq d' hd' hsw_d').symm)
            · have hsw_z : z ∈ swapSet U d0 d' E :=
                (mem_swapSet_iff hd0U hd'U hE z).mpr (by unfold swapVal; simp [hzd0, hzd', hzE])
              exact hzd0 (huniq z hzX hsw_z)
        · rintro rfl; exact ⟨hd'E, hd'⟩
      rw [hf]; dsimp only
      have hsw_eq : U.filter (fun z => (z == d0) || (decide (z ∈ E) && !(z == d'))) = swapSet U d0 d' E := by
        apply powerset_ext hU (filter_mem_powerset U _) (swapSet_mem_powerset U d0 d' E)
        intro z; rw [mem_swapSet_iff hd0U hd'U hE z]
        simp only [List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          Bool.not_eq_true', beq_eq_false_iff_ne]
        unfold swapVal
        by_cases hz0 : z = d0
        · subst hz0; simp only [↓reduceIte, true_or, and_true]; exact ⟨fun _ => hd'E, fun _ => hd0U⟩
        · by_cases hz' : z = d'
          · subst hz'; simp only [hz0, ↓reduceIte, false_or, ne_eq, not_true_eq_false, and_false, false_iff]
            intro hd0E
            have hm : d0 ∈ E.filter (fun z => decide (z ∈ X)) := List.mem_filter.mpr ⟨hd0E, decide_eq_true_eq.mpr hd0⟩
            rw [hf] at hm; exact hz0 (List.mem_singleton.mp hm).symm
          · simp only [hz0, hz', ↓reduceIte, false_or, ne_eq, not_false_eq_true, and_true]
            exact ⟨fun h => h.2, fun h => ⟨powerset_subset hE z h, h⟩⟩
      rw [hsw_eq]
      exact ⟨hcal, hd'E⟩
  -- Now lift to hitsChain via swapSet bijection.
  apply Bool.eq_iff_iff.mpr
  unfold hitsChain
  simp only [List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨E, ⟨hE, hcl⟩, hon⟩
    refine ⟨swapSet U d0 d' E, ⟨swapSet_mem_powerset U d0 d' E, (hmem_iff E hE).mp hcl⟩, ?_⟩
    rw [onChain_map_swapVal hU hd0U hd'U hE]; exact hon
  · rintro ⟨D, ⟨hD, hcal⟩, hon⟩
    let E := swapSet U d0 d' D
    have hE : E ∈ powerset U := swapSet_mem_powerset U d0 d' D
    have hswE : swapSet U d0 d' E = D := swapSet_invol hU hd0U hd'U hD
    refine ⟨E, ⟨hE, (hmem_iff E hE).mpr (by rw [hswE]; exact hcal)⟩, ?_⟩
    have := onChain_map_swapVal hU hd0U hd'U hE (π := π)
    rw [hswE] at this; rw [← this]; exact hon

/-- Uniformization of `calX`: given `ValidForb U F X calX` with `X ≠ []`, there exists `d0 ∈ X` such that
    replacing `calX` by `calX' := cloneCalX U X calX d0` preserves `ValidForb`, does not increase
    `β(1-x) μ_d - α_O`, and makes `hElem U calX' d'` uniform (`= hElem U calX d0`) across all `d' ∈ X`
    (with either `calX' = singletons(X)` or every set in `calX'` has size `≥ 2`). -/
theorem uniformize_forb {U : List Nat} (hU : U.Nodup) (hpos : 0 < U.length)
    {F : List Nat → Bool} {X : List Nat} {calX : List Nat → Bool}
    (hv : ValidForb U F X calX) (hXne : X ≠ []) :
    let x := Q.mk' (X.length : Int) U.length hpos
    ∃ d0, d0 ∈ X ∧
      let calX' := cloneCalX U X calX d0
      ValidForb U F X calX' ∧
      (∀ d', d' ∈ X → hElem U calX' d' ≈ hElem U calX d0) ∧
      betaQ * (1 - x) * muD U X calX' - alphaO U X calX' ≤
        betaQ * (1 - x) * muD U X calX - alphaO U X calX ∧
      ((∀ E, E ∈ powerset U → calX' E = true → E.length = 1) ∨
       (∀ E, E ∈ powerset U → calX' E = true → 2 ≤ E.length)) := by
  intro x
  -- Step 1: For every d0, d' ∈ X: hElem U (cloneCalX d0) d' ≈ hElem U calX d0
  have hh_clone : ∀ d0, d0 ∈ X → ∀ d', d' ∈ X → hElem U (cloneCalX U X calX d0) d' ≈ hElem U calX d0 := by
    intro d0 hd0 d' hd'
    have hd0U : d0 ∈ U := powerset_subset hv.hX_pow d0 hd0
    have hd'U : d' ∈ U := powerset_subset hv.hX_pow d' hd'
    have hcv := cloneCalX_valid hU hv hd0
    -- On any chain starting with d', hitting a ValidForb calY equals hitting sliceCalX calY d'.
    have hhit_slice : ∀ (calY : List Nat → Bool), ValidForb U F X calY → ∀ d, d ∈ X →
        ∀ σ, σ ∈ perms (U.erase d) → hitsChain U calY (d :: σ) = hitsChain U (sliceCalX calY d) (d :: σ) := by
      intro calY hvy d hd σ hσ
      have hdU : d ∈ U := powerset_subset hv.hX_pow d hd
      have hπ : (d :: σ) ∈ perms U :=
        (mem_perms_iff U _).mpr ((List.Perm.cons d ((mem_perms_iff _ _).mp hσ)).trans (perm_cons_erase' hdU).symm)
      apply Bool.eq_iff_iff.mpr
      unfold hitsChain sliceCalX
      simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨D, ⟨hD, hcalD⟩, hon⟩
        have hneD := validForb_calX_nonempty hvy hD hcalD
        have hdD : d ∈ D := ((onChain_cons_iff hU hπ hD hneD).mp hon).1
        exact ⟨D, ⟨hD, hcalD, hdD⟩, hon⟩
      · rintro ⟨D, ⟨hD, hcalD, _⟩, hon⟩
        exact ⟨D, ⟨hD, hcalD⟩, hon⟩
    unfold hElem
    have hlen_eq : (U.erase d').length = (U.erase d0).length := by
      rw [length_erase_of_mem' hd'U, length_erase_of_mem' hd0U]
    apply Q_divNat_congr (fact_pos _) (fact_pos _) _ (congrArg fact hlen_eq)
    -- Bijection σ ↦ σ.map (swapVal d0 d') between perms (U.erase d') and perms (U.erase d0).
    have hmap_perm : ∀ σ, σ ∈ perms (U.erase d') → σ.map (swapVal d0 d') ∈ perms (U.erase d0) := by
      intro σ hσ
      have hσp : σ.Perm (U.erase d') := (mem_perms_iff _ _).mp hσ
      have h1 : (d' :: σ).Perm U := (List.Perm.cons d' hσp).trans (perm_cons_erase' hd'U).symm
      have h2 : (d0 :: σ.map (swapVal d0 d')).Perm U := by
        have hsw := (h1.map (swapVal d0 d')).trans (map_swapVal_perm hU hd0U hd'U)
        have hhd : swapVal d0 d' d' = d0 := by unfold swapVal; by_cases h : d' = d0 <;> simp [h]
        simpa [hhd] using hsw
      exact (mem_perms_iff _ _).mpr ((List.perm_cons d0).mp (h2.trans (perm_cons_erase' hd0U)))
    have hmap_inv : ∀ τ, τ ∈ perms (U.erase d0) → τ.map (swapVal d0 d') ∈ perms (U.erase d') := by
      intro τ hτ
      have hτp : τ.Perm (U.erase d0) := (mem_perms_iff _ _).mp hτ
      have h1 : (d0 :: τ).Perm U := (List.Perm.cons d0 hτp).trans (perm_cons_erase' hd0U).symm
      have h2 : (d' :: τ.map (swapVal d0 d')).Perm U := by
        have hsw := (h1.map (swapVal d0 d')).trans (map_swapVal_perm hU hd0U hd'U)
        have hhd : swapVal d0 d' d0 = d' := by unfold swapVal; simp
        simpa [hhd] using hsw
      exact (mem_perms_iff _ _).mpr ((List.perm_cons d').mp (h2.trans (perm_cons_erase' hd'U)))
    refine sumQ_bij (nodup_perms (hU.erase d')) (nodup_perms (hU.erase d0))
      (List.map (swapVal d0 d')) (List.map (swapVal d0 d'))
      hmap_perm hmap_inv (fun σ _ => map_swapVal_invol d0 d' σ) (fun τ _ => map_swapVal_invol d0 d' τ)
      _ _ (fun σ hσ => ?_)
    rw [hhit_slice _ hcv d' hd' σ hσ, hitsChain_clone_slice hU hv hd0 hd']
    have hhd : swapVal d0 d' d' = d0 := by unfold swapVal; by_cases h : d' = d0 <;> simp [h]
    simp only [List.map_cons, hhd]
    rw [hhit_slice calX hv d0 hd0 _ (hmap_perm σ hσ)]
    exact Q.eq_refl _
  -- Step 2: Average of muD U X (cloneCalX d0) over d0 ∈ X equals muD U X calX.
  have hmu_avg : sumQ X (fun d0 => muD U X (cloneCalX U X calX d0)) ≈ Q.ofNat X.length * muD U X calX := by
    unfold muD; simp only [hpos, ↓reduceDIte]
    have h1 : ∀ d0, d0 ∈ X →
        Q.divNat (sumQ X (fun d' => hElem U (cloneCalX U X calX d0) d' * (1 - hElem U (cloneCalX U X calX d0) d'))) U.length hpos ≈
        Q.divNat (Q.ofNat X.length * (hElem U calX d0 * (1 - hElem U calX d0))) U.length hpos := by
      intro d0 hd0
      have hinner : sumQ X (fun d' => hElem U (cloneCalX U X calX d0) d' * (1 - hElem U (cloneCalX U X calX d0) d')) ≈
          Q.ofNat X.length * (hElem U calX d0 * (1 - hElem U calX d0)) :=
        Q.eq_trans (sumQ_congr (fun d' hd' =>
          Q.mul_congr (hh_clone d0 hd0 d' hd') (Q.sub_congr (Q.eq_refl 1) (hh_clone d0 hd0 d' hd'))))
          (sumQ_const X _)
      exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
        (Q.eq_trans (Q.mul_congr hinner (Q.eq_refl _)) (Q.eq_symm (Q.divNat_eq_mul_inv _ _ _)))
    have h2 : sumQ X (fun d0 => Q.divNat (Q.ofNat X.length * (hElem U calX d0 * (1 - hElem U calX d0))) U.length hpos) ≈
        Q.ofNat X.length * Q.divNat (sumQ X (fun d0 => hElem U calX d0 * (1 - hElem U calX d0))) U.length hpos := by
      have s1 := sumQ_congr (xs := X) (fun d0 _ =>
        Q.divNat_eq_mul_inv (Q.ofNat X.length * (hElem U calX d0 * (1 - hElem U calX d0))) U.length hpos)
      have s2 := sumQ_mul_right X (fun d0 => Q.ofNat X.length * (hElem U calX d0 * (1 - hElem U calX d0))) (Q.mk' 1 U.length hpos)
      have s3 := Q.mul_congr (sumQ_mul_left X (Q.ofNat X.length) (fun d0 => hElem U calX d0 * (1 - hElem U calX d0))) (Q.eq_refl (Q.mk' 1 U.length hpos))
      have s4 := Q.mul_assoc (Q.ofNat X.length) (sumQ X (fun d0 => hElem U calX d0 * (1 - hElem U calX d0))) (Q.mk' 1 U.length hpos)
      have s5 := Q.mul_congr (Q.eq_refl (Q.ofNat X.length)) (Q.eq_symm (Q.divNat_eq_mul_inv (sumQ X (fun d0 => hElem U calX d0 * (1 - hElem U calX d0))) U.length hpos))
      exact Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (Q.eq_trans s4 s5)))
    exact Q.eq_trans (sumQ_congr h1) h2
  -- Step 3: Average of alphaO U X (cloneCalX d0) over d0 ∈ X equals alphaO U X calX.
  have halpha_avg : sumQ X (fun d0 => alphaO U X (cloneCalX U X calX d0)) ≈ Q.ofNat X.length * alphaO U X calX := by
    -- Helper: for ANY ValidForb calY, indicator of hitsChain U calY π equals ∑_{d ∈ X} indicator of hitsChain U (sliceCalX calY d) π.
    have hpart_hit : ∀ (calY : List Nat → Bool), ValidForb U F X calY → ∀ π, π ∈ perms U →
        (if hitsChain U calY π then (1 : Q) else 0) ≈
        sumQ X (fun d => if hitsChain U (sliceCalX calY d) π then 1 else 0) := by
      intro calY hvy π hπ
      have hXn : X.Nodup := powerset_nodup_elem hU hv.hX_pow
      cases hhit : hitsChain U calY π with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Q.eq_symm (Q.eq_trans (sumQ_congr (fun d _ => ?_)) (sumQ_zero X))
        have hsf : hitsChain U (sliceCalX calY d) π = false := by
          cases hs : hitsChain U (sliceCalX calY d) π with
          | false => rfl
          | true =>
            exfalso
            unfold hitsChain at hs hhit; unfold sliceCalX at hs
            rcases List.any_eq_true.mp hs with ⟨D, hDf, hon⟩
            rcases List.mem_filter.mp hDf with ⟨hDp, hsc⟩
            simp only [Bool.and_eq_true] at hsc
            have ht : ((powerset U).filter calY).any (fun S => onChain π S) = true :=
              List.any_eq_true.mpr ⟨D, List.mem_filter.mpr ⟨hDp, hsc.1⟩, hon⟩
            rw [ht] at hhit; cases hhit
        simp [hsf]; exact Q.eq_refl 0
      | true =>
        simp only [↓reduceIte]
        unfold hitsChain at hhit
        rcases List.any_eq_true.mp hhit with ⟨D, hDf, honD⟩
        rcases List.mem_filter.mp hDf with ⟨hDp, hcalD⟩
        rcases validForb_calX_unique_elem hvy hDp hcalD with ⟨d, hdX, hdD, _⟩
        -- Only d ∈ X has hitsChain U (sliceCalX calY d) π = true (since calY is an antichain)
        have honly : ∀ d', d' ∈ X →
            (if hitsChain U (sliceCalX calY d') π then (1 : Q) else 0) ≈ (if d' = d then 1 else 0) := by
          intro d' hd'X
          by_cases hdd : d' = d
          · subst hdd
            have ht : hitsChain U (sliceCalX calY d') π = true := by
              unfold hitsChain sliceCalX
              exact List.any_eq_true.mpr ⟨D, List.mem_filter.mpr ⟨hDp, by simp [hcalD, hdD]⟩, honD⟩
            simp [ht]; exact Q.eq_refl 1
          · have hf : hitsChain U (sliceCalX calY d') π = false := by
              cases hs : hitsChain U (sliceCalX calY d') π with
              | false => rfl
              | true =>
                exfalso
                unfold hitsChain sliceCalX at hs
                rcases List.any_eq_true.mp hs with ⟨D', hD'f, honD'⟩
                rcases List.mem_filter.mp hD'f with ⟨hD'p, hsc'⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hsc'
                have hDD' : D = D' := by
                  rcases onChain_comparable hU hπ hDp hD'p honD honD' with hsub | hsub
                  · exact hvy.hcalX_anti D hDp D' hD'p hcalD hsc'.1 ((subsetB_eq_true D D').mpr hsub)
                  · exact (hvy.hcalX_anti D' hD'p D hDp hsc'.1 hcalD ((subsetB_eq_true D' D).mpr hsub)).symm
                subst hDD'
                rcases validForb_calX_unique_elem hvy hDp hcalD with ⟨u, _, _, huniq⟩
                have h1 := huniq d hdX hdD
                have h2 := huniq d' hd'X hsc'.2
                exact hdd (h2.trans h1.symm)
            simp [hf, hdd]; exact Q.eq_refl 0
        exact Q.eq_symm (Q.eq_trans (sumQ_congr honly) (sumQ_indicator_eq_one hXn hdX))
    -- For each d0 ∈ X and d' ∈ X, alphaO of slice (clone d0) d' equals alphaO of slice calX d0.
    have hslice_eq : ∀ d0, d0 ∈ X → ∀ d', d' ∈ X →
        sumQ (perms U) (fun π => if (match π with | y :: _ => !(y ∈ X) | [] => false) &&
            hitsChain U (sliceCalX (cloneCalX U X calX d0) d') π then (1 : Q) else 0) ≈
        sumQ (perms U) (fun π => if (match π with | y :: _ => !(y ∈ X) | [] => false) &&
            hitsChain U (sliceCalX calX d0) π then (1 : Q) else 0) := by
      intro d0 hd0 d' hd'
      have hd0U : d0 ∈ U := powerset_subset hv.hX_pow d0 hd0
      have hd'U : d' ∈ U := powerset_subset hv.hX_pow d' hd'
      refine Q.eq_trans (sumQ_congr (fun π _ => ?_)) (sumQ_perms_transpose hU hd0U hd'U _)
      rw [hitsChain_clone_slice hU hv hd0 hd']
      -- Check that first element outside X is fixed by swapVal d0 d'.
      have hhd_eq : (match π with | y :: _ => !(y ∈ X) | [] => false) =
                    (match π.map (swapVal d0 d') with | y :: _ => !(y ∈ X) | [] => false) := by
        cases π with
        | nil => rfl
        | cons y τ =>
          simp only [List.map_cons]
          by_cases hyX : y ∈ X
          · have hswX : swapVal d0 d' y ∈ X := by
              unfold swapVal; split; exact hd'; split; exact hd0; exact hyX
            simp [hyX, hswX]
          · have hy0 : y ≠ d0 := fun h => hyX (h ▸ hd0)
            have hy' : y ≠ d' := fun h => hyX (h ▸ hd')
            have hsw : swapVal d0 d' y = y := by unfold swapVal; simp [hy0, hy']
            rw [hsw]
      rw [hhd_eq]; exact Q.eq_refl _
    -- Therefore alphaO (cloneCalX d0) ≈ |X| * alphaO (slice calX d0)
    have hclone_alpha : ∀ d0, d0 ∈ X →
        alphaO U X (cloneCalX U X calX d0) ≈
        Q.ofNat X.length * Q.divNat
          (sumQ (perms U) (fun π => if (match π with | y :: _ => !(y ∈ X) | [] => false) &&
            hitsChain U (sliceCalX calX d0) π then 1 else 0)) (fact U.length) (fact_pos _) := by
      intro d0 hd0
      have hcv := cloneCalX_valid hU hv hd0
      unfold alphaO
      have hnum : sumQ (perms U) (fun π => if (match π with | y :: _ => !(y ∈ X) | [] => false) &&
            hitsChain U (cloneCalX U X calX d0) π then (1 : Q) else 0) ≈
          Q.ofNat X.length * sumQ (perms U) (fun π => if (match π with | y :: _ => !(y ∈ X) | [] => false) &&
            hitsChain U (sliceCalX calX d0) π then 1 else 0) := by
        have hstep1 : sumQ (perms U) (fun π => if (match π with | y :: _ => !(y ∈ X) | [] => false) &&
            hitsChain U (cloneCalX U X calX d0) π then (1 : Q) else 0) ≈
            sumQ (perms U) (fun π => sumQ X (fun d' => if (match π with | y :: _ => !(y ∈ X) | [] => false) &&
              hitsChain U (sliceCalX (cloneCalX U X calX d0) d') π then 1 else 0)) := by
          refine sumQ_congr (fun π hπ => ?_)
          cases hb : (match π with | y :: _ => !(y ∈ X) | [] => false) with
          | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact Q.eq_symm (sumQ_zero X)
          | true =>
            simp only [Bool.true_and]
            exact hpart_hit _ hcv π hπ
        exact Q.eq_trans hstep1 (Q.eq_trans (sumQ_swap _ _ _)
          (Q.eq_trans (sumQ_congr (fun d' hd' => hslice_eq d0 hd0 d' hd')) (sumQ_const X _)))
      exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
        (Q.eq_trans (Q.mul_congr hnum (Q.eq_refl _))
          (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.divNat_eq_mul_inv _ _ _)))))
    -- Sum over d0 ∈ X and compare with |X| * alphaO U X calX.
    have hsum_slices : sumQ X (fun d0 => Q.divNat
        (sumQ (perms U) (fun π => if (match π with | y :: _ => !(y ∈ X) | [] => false) &&
          hitsChain U (sliceCalX calX d0) π then 1 else 0)) (fact U.length) (fact_pos _)) ≈
        alphaO U X calX := by
      unfold alphaO
      let g_sl : Nat → Q := fun d0 =>
        sumQ (perms U) (fun π => if (match π with | y :: _ => !(y ∈ X) | [] => false) &&
          hitsChain U (sliceCalX calX d0) π then 1 else 0)
      have hpull := Q.eq_trans (sumQ_congr (xs := X) (fun d0 _ => Q.divNat_eq_mul_inv (g_sl d0) (fact U.length) (fact_pos _)))
        (sumQ_mul_right X g_sl (Q.mk' 1 (fact U.length) (fact_pos _)))
      have hsw := Q.eq_symm (sumQ_swap (perms U) X (fun π d0 =>
        if (match π with | y :: _ => !(y ∈ X) | [] => false) && hitsChain U (sliceCalX calX d0) π then (1 : Q) else 0))
      have hcomb : sumQ (perms U) (fun π => sumQ X (fun d0 =>
          if (match π with | y :: _ => !(y ∈ X) | [] => false) && hitsChain U (sliceCalX calX d0) π then (1 : Q) else 0)) ≈
          sumQ (perms U) (fun π =>
            if (match π with | y :: _ => !(y ∈ X) | [] => false) && hitsChain U calX π then 1 else 0) := by
        refine sumQ_congr (fun π hπ => ?_)
        cases hb : (match π with | y :: _ => !(y ∈ X) | [] => false) with
        | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact sumQ_zero X
        | true => simp only [Bool.true_and]; exact Q.eq_symm (hpart_hit calX hv π hπ)
      exact Q.eq_trans hpull (Q.eq_trans (Q.mul_congr (Q.eq_trans hsw hcomb) (Q.eq_refl _))
        (Q.eq_symm (Q.divNat_eq_mul_inv _ _ _)))
    exact Q.eq_trans (sumQ_congr hclone_alpha)
      (Q.eq_trans (sumQ_mul_left X (Q.ofNat X.length) _) (Q.mul_congr (Q.eq_refl _) hsum_slices))
  -- Step 4: Pick minimizing d0 ∈ X via exists_mem_le_avg.
  let phi := fun d0 => betaQ * (1 - x) * muD U X (cloneCalX U X calX d0) - alphaO U X (cloneCalX U X calX d0)
  rcases exists_mem_le_avg X hXne phi with ⟨d0, hd0, hmin⟩
  have hsum_phi : sumQ X phi ≈ Q.ofNat X.length * (betaQ * (1 - x) * muD U X calX - alphaO U X calX) := by
    have s1 := sumQ_sub X (fun d0 => betaQ * (1 - x) * muD U X (cloneCalX U X calX d0))
      (fun d0 => alphaO U X (cloneCalX U X calX d0))
    have s2 := Q.eq_trans (sumQ_mul_left X (betaQ * (1 - x)) (fun d0 => muD U X (cloneCalX U X calX d0)))
      (Q.mul_congr (Q.eq_refl _) hmu_avg)
    have s3 : (betaQ * (1 - x)) * (Q.ofNat X.length * muD U X calX) ≈
              Q.ofNat X.length * (betaQ * (1 - x) * muD U X calX) :=
      Q.eq_trans (Q.eq_symm (Q.mul_assoc _ (Q.ofNat X.length) _))
        (Q.eq_trans (Q.mul_congr (Q.mul_comm _ (Q.ofNat X.length)) (Q.eq_refl _)) (Q.mul_assoc _ _ _))
    exact Q.eq_trans s1 (Q.eq_trans (Q.sub_congr (Q.eq_trans s2 s3) halpha_avg)
      (Q.eq_symm (Q.mul_sub (Q.ofNat X.length) _ _)))
  have hXpos : (0 : Q) < Q.ofNat X.length := Q.ofNat_pos (by cases X with | nil => exact absurd rfl hXne | cons _ _ => simp)
  have hle_rhs : phi d0 ≤ betaQ * (1 - x) * muD U X calX - alphaO U X calX :=
    Q.le_of_mul_pos_left hXpos (Q.le_congr (Q.eq_refl _) hsum_phi hmin)
  -- Step 5: Either [d0] ∈ calX (singletons case) or [d0] ∉ calX (no-singleton case).
  have hd0U : d0 ∈ U := powerset_subset hv.hX_pow d0 hd0
  have hsing_or_not : (∀ E, E ∈ powerset U → cloneCalX U X calX d0 E = true → E.length = 1) ∨
      (∀ E, E ∈ powerset U → cloneCalX U X calX d0 E = true → 2 ≤ E.length) := by
    have hcv := cloneCalX_valid hU hv hd0
    by_cases hsd0 : calX [d0] = true
    · left
      intro E hE hcE
      rcases validForb_calX_unique_elem hcv hE hcE with ⟨d', hd'X, hd'E, _⟩
      have hd'U : d' ∈ U := powerset_subset hv.hX_pow d' hd'X
      have hsing_d' : cloneCalX U X calX d0 [d'] = true := by
        unfold cloneCalX
        have hf : [d'].filter (fun z => decide (z ∈ X)) = [d'] := by simp [hd'X]
        rw [hf]; dsimp only
        have hfilt : U.filter (fun z => (z == d0) || (decide (z ∈ [d']) && !(z == d'))) = [d0] := by
          apply powerset_ext hU (filter_mem_powerset U _) ((mem_powerset_iff U [d0]).mpr (List.singleton_sublist.mpr hd0U))
          intro z
          simp only [List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            List.mem_singleton, Bool.not_eq_true', beq_eq_false_iff_ne]
          constructor
          · rintro ⟨_, rfl | ⟨rfl, hne⟩⟩
            · rfl
            · exact absurd rfl hne
          · rintro rfl; exact ⟨hd0U, Or.inl rfl⟩
        rw [hfilt]; exact hsd0
      have hsub : subsetB [d'] E = true := (subsetB_eq_true [d'] E).mpr (fun z hz => (List.mem_singleton.mp hz) ▸ hd'E)
      have heq := hcv.hcalX_anti [d'] ((mem_powerset_iff U [d']).mpr (List.singleton_sublist.mpr hd'U)) E hE hsing_d' hcE hsub
      rw [← heq]; rfl
    · right
      intro E hE hcE
      have hneE := validForb_calX_nonempty hcv hE hcE
      rcases validForb_calX_unique_elem hcv hE hcE with ⟨d', hd'X, hd'E, _⟩
      by_cases hlen1 : E.length = 1
      · exfalso
        have hEeq : E = [d'] := by
          cases E with
          | nil => exact absurd rfl hneE
          | cons a as =>
            cases as with
            | nil =>
              have := List.mem_singleton.mp hd'E
              rw [this]
            | cons _ _ => simp only [List.length_cons] at hlen1; omega
        subst hEeq
        unfold cloneCalX at hcE
        have hf : [d'].filter (fun z => decide (z ∈ X)) = [d'] := by simp [hd'X]
        rw [hf] at hcE; dsimp only at hcE
        have hfilt : U.filter (fun z => (z == d0) || (decide (z ∈ [d']) && !(z == d'))) = [d0] := by
          apply powerset_ext hU (filter_mem_powerset U _) ((mem_powerset_iff U [d0]).mpr (List.singleton_sublist.mpr hd0U))
          intro z
          simp only [List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            List.mem_singleton, Bool.not_eq_true', beq_eq_false_iff_ne]
          constructor
          · rintro ⟨_, rfl | ⟨rfl, hne⟩⟩; rfl; exact absurd rfl hne
          · rintro rfl; exact ⟨hd0U, Or.inl rfl⟩
        rw [hfilt] at hcE
        exact hsd0 hcE
      · cases E with
        | nil => exact absurd rfl hneE
        | cons _ rest =>
          cases rest with
          | nil => exact absurd rfl hlen1
          | cons _ _ => simp
  exact ⟨d0, hd0, cloneCalX_valid hU hv hd0, hh_clone d0 hd0, hle_rhs, hsing_or_not⟩

/-! ## Helper Algebraic Lemma for the Finite-`n` Variance Step -/

/-- Exact finite-`n` Jensen step inequality for a single element (`e ∈ A` or `d ∈ X`):
    If `0 < n'`, `n' < n` (so `n ≥ 2`), `1 ≤ m ≤ n`, `g = (1 / (n - 1)) * ∑_{i=1}^m h_i`,
    with `0 ≤ h_i ≤ 1`, then:
    - For `e ∈ A`:
      `(1 / n) * ((m - 1) / (n - 1)) * (1 / (n - 1)) * ∑ h_i(1 - h_i) - g(1 - g) / n
       ≤ - (g / n) * ((n - m) / n) + (g / n) * (m / n) / (n - 1)`.
    - For `d ∈ X` (with `x = |X| / n`, `a = |A| / n`, `m = n - |X| - |A|`):
      `(1 / n) * ((m - 1) / (n - 1)) * (1 / (n - 1)) * ∑ h_i(1 - h_i) - (1 - x) * h(1 - h) / n
       ≤ - (h / n) * (a + x * h) + (h / n) * (m / n) / (n - 1)`. -/
theorem jensen_variance_single_step {α : Type} (O : List α) (h : α → Q)
    (n : Nat) (hn : 2 ≤ n) (hO_pos : 1 ≤ O.length) (_hO_le : O.length ≤ n)
    (hh_bd : ∀ o, o ∈ O → (0 : Q) ≤ h o ∧ h o ≤ 1) :
    let m := O.length
    let h1n : 0 < n := by omega
    let h1nm1 : 0 < n - 1 := by omega
    let g := Q.divNat (sumQ O h) (n - 1) h1nm1
    let childTerm := Q.divNat
      (Q.mk' ((m - 1 : Nat) : Int) (n - 1) h1nm1 *
        Q.divNat (sumQ O (fun o => h o * (1 - h o))) (n - 1) h1nm1) n h1n
    childTerm ≤ Q.divNat (g * (Q.mk' (m : Int) (n - 1) h1nm1 - g)) n h1n := by
  intro m h1n h1nm1 g childTerm
  have hcs := cauchy_schwarz_variance O h
  let S := sumQ O h
  have hsum_nn : (0 : Q) ≤ sumQ O (fun o => h o * (1 - h o)) :=
    sumQ_nonneg (fun o ho => Q.mul_nonneg (hh_bd o ho).1 ((Q.sub_nonneg_iff 1 _).mpr (hh_bd o ho).2))
  -- Step 1: (m - 1) / (n - 1) ≤ m / (n - 1)
  have hm1_le : Q.mk' ((m - 1 : Nat) : Int) (n - 1) h1nm1 ≤ Q.mk' (m : Int) (n - 1) h1nm1 := by
    show ((m - 1 : Nat) : Int) * ((n - 1 : Nat) : Int) ≤ (m : Int) * ((n - 1 : Nat) : Int)
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hdiv_nn : (0 : Q) ≤ Q.divNat (sumQ O (fun o => h o * (1 - h o))) (n - 1) h1nm1 := by
    have h0 : Q.divNat 0 (n - 1) h1nm1 ≈ 0 := by show (0 : Int) * 1 = 0 * ((1 * (n - 1) : Nat) : Int); simp
    exact Q.le_congr h0 (Q.eq_refl _) (Q.divNat_le_divNat (n - 1) h1nm1 hsum_nn)
  have hstep1 : Q.mk' ((m - 1 : Nat) : Int) (n - 1) h1nm1 * Q.divNat (sumQ O (fun o => h o * (1 - h o))) (n - 1) h1nm1 ≤
      Q.mk' (m : Int) (n - 1) h1nm1 * Q.divNat (sumQ O (fun o => h o * (1 - h o))) (n - 1) h1nm1 :=
    Q.mul_le_mul_of_nonneg_right hdiv_nn hm1_le
  -- Step 2: (m / (n - 1)) * (sum / (n - 1)) = (m * sum) / (n - 1)^2 ≤ (S * (m - S)) / (n - 1)^2 = g * (m / (n - 1) - g).
  let inv2 := Q.mk' 1 ((n - 1) * (n - 1)) (Nat.mul_pos h1nm1 h1nm1)
  have hinv2_nn : (0 : Q) ≤ inv2 := (Q.nonneg_iff _).mpr (by change (0 : Int) ≤ 1; omega)
  have hlhs_eq : Q.mk' (m : Int) (n - 1) h1nm1 * Q.divNat (sumQ O (fun o => h o * (1 - h o))) (n - 1) h1nm1 ≈
      (Q.ofNat m * sumQ O (fun o => h o * (1 - h o))) * inv2 := by
    let V := sumQ O (fun o => h o * (1 - h o))
    show ((m : Int) * V.num) * (((1 * V.den) * ((n - 1) * (n - 1)) : Nat) : Int) =
         (((m : Int) * V.num) * 1) * (((n - 1) * (V.den * (n - 1)) : Nat) : Int)
    simp only [Nat.one_mul, Int.mul_one, Int.natCast_mul]; ac_rfl
  have hrhs_eq : g * (Q.mk' (m : Int) (n - 1) h1nm1 - g) ≈ (S * (Q.ofNat m - S)) * inv2 := by
    show (S.num * ((m : Int) * ((S.den * (n - 1) : Nat) : Int) - S.num * ((n - 1 : Nat) : Int))) *
           (((S.den * (1 * S.den)) * ((n - 1) * (n - 1)) : Nat) : Int) =
         ((S.num * ((m : Int) * (S.den : Int) - S.num * 1)) * 1) *
           (((S.den * (n - 1)) * ((n - 1) * (S.den * (n - 1))) : Nat) : Int)
    simp only [Nat.one_mul, Int.mul_one, Int.natCast_mul, Int.mul_sub, Int.sub_mul]
    congr 1 <;> ac_rfl
  have hstep2 : Q.mk' (m : Int) (n - 1) h1nm1 * Q.divNat (sumQ O (fun o => h o * (1 - h o))) (n - 1) h1nm1 ≤
      g * (Q.mk' (m : Int) (n - 1) h1nm1 - g) :=
    Q.le_congr (Q.eq_symm hlhs_eq) (Q.eq_symm hrhs_eq) (Q.mul_le_mul_of_nonneg_right hinv2_nn hcs)
  exact Q.divNat_le_divNat n h1n (Q.le_trans hstep1 hstep2)

/-- Exact finite-`n` algebraic combination step (closing the induction in Lemma 2.1):
    Given `0 < n' < n`, `0 ≤ x`, `0 ≤ a`, `x' = x + a < 1`,
    `0 ≤ gbar ≤ a * (1 - x') * n / (n - 1)` and `gbar ≤ a`,
    `0 ≤ heff ≤ (1 - x') * n / (n - 1)` and `heff ≤ 1`,
    proves:
    `a + (2 - β x') * gbar + x * heff * (1 - β (a + x * heff)) + (1 - x') * evalA x'
     + β * (gbar + x * heff) * (1 - x') / (n - 1) + (1 - x') * (K / n')
     ≤ evalA x + K / n'`. -/
theorem finite_n_algebraic_closure {n np : Nat} (hnp : 0 < np) (hgt : np < n)
    {x a gbar heff : Q}
    (hx0 : (0 : Q) ≤ x) (ha0 : (0 : Q) ≤ a) (hxp1 : x + a ≤ 1)
    (hg0 : (0 : Q) ≤ gbar) (hg_le_a : gbar ≤ a)
    (hg_fin : gbar ≤ a * (1 - (x + a)) + a * Q.divNat (1 - (x + a)) (n - 1) (by omega))
    (hh0 : (0 : Q) ≤ heff) (hh_le1 : heff ≤ 1)
    (hh_fin : heff ≤ (1 - (x + a)) + Q.divNat (1 - (x + a)) (n - 1) (by omega)) :
    let xp := x + a
    let r := 1 - xp
    let err := Q.divNat KErrQ np hnp
    a + ((2 : Q) - betaQ * xp) * gbar + x * heff * (1 - betaQ * (a + x * heff)) +
      r * evalA xp + betaQ * (gbar + x * heff) * Q.divNat r (n - 1) (by omega) + r * err ≤
    evalA x + err := by
  intro xp r err
  have hnm1 : 0 < n - 1 := by omega
  have h1xp_nn : (0 : Q) ≤ r := (Q.sub_nonneg_iff 1 xp).mpr hxp1
  have hx_le_xp : x ≤ xp := Q.le_congr (Q.add_zero x) (Q.eq_refl xp) (Q.add_le_add_left x ha0)
  have h2bxp_nn : (0 : Q) ≤ (2 : Q) - betaQ * xp := by
    have hb : betaQ * xp ≤ betaQ := Q.le_congr (Q.eq_refl _) (Q.mul_one betaQ)
      (Q.mul_le_mul_of_nonneg_left (by decide) hxp1)
    exact (Q.sub_nonneg_iff 2 _).mpr (Q.le_trans hb (by decide : betaQ ≤ 2))
  have h2bxp_le2 : (2 : Q) - betaQ * xp ≤ 2 := by
    have hbxp_nn : (0 : Q) ≤ betaQ * xp := Q.mul_nonneg (by decide) (Q.le_trans hx0 hx_le_xp)
    exact Q.le_congr (Q.eq_refl _) (Q.sub_zero 2) (Q.sub_le_sub (Q.le_refl 2) hbxp_nn)
  -- Truncate gbar and heff
  let g0 := Q.min gbar (a * r)
  let h0 := Q.min heff r
  have hg0_nn : (0 : Q) ≤ g0 := Q.le_min hg0 (Q.mul_nonneg ha0 h1xp_nn)
  have hg0_le : g0 ≤ a * r := Q.min_le_right _ _
  have hh0_nn : (0 : Q) ≤ h0 := Q.le_min hh0 h1xp_nn
  have hh0_le : h0 ≤ r := Q.min_le_right _ _
  -- Bound 1: (2 - β xp) * gbar ≤ (2 - β xp) * (a * r) + 2 * a * (r / (n - 1))
  have hB1 : ((2 : Q) - betaQ * xp) * gbar ≤
      ((2 : Q) - betaQ * xp) * a * r + (2 : Q) * a * Q.divNat r (n - 1) hnm1 := by
    have h1 := Q.mul_le_mul_of_nonneg_left h2bxp_nn hg_fin
    have h2 : ((2 : Q) - betaQ * xp) * (a * r + a * Q.divNat r (n - 1) hnm1) ≈
              ((2 : Q) - betaQ * xp) * a * r + ((2 : Q) - betaQ * xp) * (a * Q.divNat r (n - 1) hnm1) :=
      Q.eq_trans (Q.mul_add _ _ _) (Q.add_congr (Q.eq_symm (Q.mul_assoc _ a r)) (Q.eq_refl _))
    have hdiv_nn : (0 : Q) ≤ a * Q.divNat r (n - 1) hnm1 := by
      have hr0 : (0 : Q) ≤ Q.divNat r (n - 1) hnm1 := by
        have hz : Q.divNat 0 (n - 1) hnm1 ≈ 0 := by show (0 : Int) * 1 = 0 * ((1 * (n - 1) : Nat) : Int); simp
        exact Q.le_congr hz (Q.eq_refl _) (Q.divNat_le_divNat _ hnm1 h1xp_nn)
      exact Q.mul_nonneg ha0 hr0
    have h3 : ((2 : Q) - betaQ * xp) * (a * Q.divNat r (n - 1) hnm1) ≤ (2 : Q) * a * Q.divNat r (n - 1) hnm1 :=
      Q.le_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_assoc 2 a _)) (Q.mul_le_mul_of_nonneg_right hdiv_nn h2bxp_le2)
    exact Q.le_trans (Q.le_congr (Q.eq_refl _) h2 h1) (Q.add_le_add_left _ h3)
  -- Bound 2: x * heff * (1 - β(a + x * heff)) ≤ x * h0 * (1 - β(a + x * h0)) + x * (r / (n - 1))
  have hB2 : x * heff * (1 - betaQ * (a + x * heff)) ≤
      x * h0 * (1 - betaQ * (a + x * h0)) + x * Q.divNat r (n - 1) hnm1 := by
    -- Algebraic identity: f(heff) - f(h0) = x * (heff - h0) * (1 - β*a - β*x*(heff + h0)) ≤ x * (heff - h0)
    have hdiff_nn : (0 : Q) ≤ heff - h0 := (Q.sub_nonneg_iff _ _).mpr (Q.min_le_left _ _)
    have hdiff_le : heff - h0 ≤ Q.divNat r (n - 1) hnm1 := by
      unfold h0 Q.min
      split
      · have h0r : heff - heff ≈ 0 := Q.sub_self heff
        have hr0 : (0 : Q) ≤ Q.divNat r (n - 1) hnm1 := by
          have hz : Q.divNat 0 (n - 1) hnm1 ≈ 0 := by show (0 : Int) * 1 = 0 * ((1 * (n - 1) : Nat) : Int); simp
          exact Q.le_congr hz (Q.eq_refl _) (Q.divNat_le_divNat _ hnm1 h1xp_nn)
        exact Q.le_congr (Q.eq_symm h0r) (Q.eq_refl _) hr0
      · exact Q.sub_le_iff_le_add.mpr (Q.le_congr (Q.eq_refl heff) (Q.add_comm r _) hh_fin)
    have hfac_le1 : 1 - betaQ * a - betaQ * x * (heff + h0) ≤ 1 := by
      have p1 : (0 : Q) ≤ betaQ * a := Q.mul_nonneg (by decide) ha0
      have p2 : (0 : Q) ≤ betaQ * x * (heff + h0) :=
        Q.mul_nonneg (Q.mul_nonneg (by decide) hx0)
          (Q.le_congr (Q.add_zero 0) (Q.eq_refl _) (Q.add_le_add hh0 hh0_nn))
      exact Q.le_trans (Q.le_congr (Q.eq_refl _) (Q.sub_zero _) (Q.sub_le_sub (Q.le_refl _) p2))
        (Q.le_congr (Q.eq_refl _) (Q.sub_zero 1) (Q.sub_le_sub (Q.le_refl 1) p1))
    -- Factor difference f(u) - f(v) = x*(u - v) * (1 - β*a - β*x*(u + v))
    have hident : x * heff * (1 - betaQ * (a + x * heff)) - x * h0 * (1 - betaQ * (a + x * h0)) ≈
        (x * (heff - h0)) * (1 - betaQ * a - betaQ * x * (heff + h0)) := by
      -- Prove via clean Q-ring identity: u*(1 - c - d*u) - v*(1 - c - d*v) ≈ (u - v)*(1 - c - d*(u + v))
      let u := heff; let v := h0; let c := betaQ * a; let d := betaQ * x
      have h1 : ∀ z : Q, x * z * (1 - betaQ * (a + x * z)) ≈ x * (z * (1 - c - d * z)) := by
        intro z
        have hb : 1 - betaQ * (a + x * z) ≈ 1 - c - d * z := by
          have s1 := Q.sub_congr (Q.eq_refl 1) (Q.eq_trans (Q.mul_add betaQ a (x * z))
            (Q.add_congr (Q.eq_refl c) (Q.eq_symm (Q.mul_assoc betaQ x z))))
          have hss : ∀ p q r : Q, p - (q + r) ≈ (p - q) - r := by
            intro p q r
            have hadd : ((p - q) - r) + (q + r) ≈ p :=
              Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm q r))
                (Q.eq_trans (Q.eq_symm (Q.add_assoc ((p - q) - r) r q))
                (Q.eq_trans (Q.add_congr (Q.sub_add_cancel (p - q) r) (Q.eq_refl q)) (Q.sub_add_cancel p q)))
            exact Q.eq_symm (Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ (q + r))) (Q.sub_congr hadd (Q.eq_refl _)))
          exact Q.eq_trans s1 (hss 1 c (d * z))
        exact Q.eq_trans (Q.mul_congr (Q.eq_refl _) hb) (Q.mul_assoc x z _)
      have h2 : u * (1 - c - d * u) - v * (1 - c - d * v) ≈ (u - v) * (1 - c - d * (u + v)) := by
        let k := 1 - c
        -- Expand LHS = k*(u-v) - d*(u^2 - v^2), RHS = k*(u-v) - d*(u-v)*(u+v)
        have hL : u * (k - d * u) - v * (k - d * v) ≈ (u - v) * k - d * (u * u - v * v) := by
          have s1 := Q.sub_congr (Q.mul_sub u k (d * u)) (Q.mul_sub v k (d * v))
          have hsub_sub : ∀ a1 a2 b1 b2 : Q, (a1 - a2) - (b1 - b2) ≈ (a1 - b1) - (a2 - b2) := by
            intro a1 a2 b1 b2
            have ha : ((a1 - b1) - (a2 - b2)) + (b1 - b2) ≈ a1 - a2 := by
              -- Add a2 to both sides? Even simpler: clear denominators directly.
              show (((a1.num * b1.den - b1.num * a1.den) * ((a2.den * b2.den : Nat) : Int) -
                     (a2.num * b2.den - b2.num * a2.den) * ((a1.den * b1.den : Nat) : Int)) * ((b1.den * b2.den : Nat) : Int) +
                    (b1.num * b2.den - b2.num * b1.den) * (((a1.den * b1.den) * (a2.den * b2.den) : Nat) : Int)) *
                    ((a1.den * a2.den : Nat) : Int) =
                   (a1.num * a2.den - a2.num * a1.den) *
                    ((((a1.den * b1.den) * (a2.den * b2.den)) * (b1.den * b2.den) : Nat) : Int)
              simp only [Int.natCast_mul, Int.sub_mul, Int.add_mul]
              have e1 : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) * (↑b1.den * ↑b2.den) * (↑a1.den * ↑a2.den) =
                        a1.num * ↑a2.den * (↑a1.den * ↑b1.den * (↑a2.den * ↑b2.den) * (↑b1.den * ↑b2.den)) := by ac_rfl
              have e2 : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) * (↑b1.den * ↑b2.den) * (↑a1.den * ↑a2.den) =
                        b1.num * ↑b2.den * (↑a1.den * ↑b1.den * (↑a2.den * ↑b2.den)) * (↑a1.den * ↑a2.den) := by ac_rfl
              have e3 : a2.num * ↑b2.den * (↑a1.den * ↑b1.den) * (↑b1.den * ↑b2.den) * (↑a1.den * ↑a2.den) =
                        a2.num * ↑a1.den * (↑a1.den * ↑b1.den * (↑a2.den * ↑b2.den) * (↑b1.den * ↑b2.den)) := by ac_rfl
              have e4 : b2.num * ↑a2.den * (↑a1.den * ↑b1.den) * (↑b1.den * ↑b2.den) * (↑a1.den * ↑a2.den) =
                        b2.num * ↑b1.den * (↑a1.den * ↑b1.den * (↑a2.den * ↑b2.den)) * (↑a1.den * ↑a2.den) := by ac_rfl
              rw [e1, e2, e3, e4]; omega
            exact Q.eq_symm (Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ (b1 - b2))) (Q.sub_congr ha (Q.eq_refl _)))
          have s2 := hsub_sub (u * k) (u * (d * u)) (v * k) (v * (d * v))
          have s3 : u * (d * u) - v * (d * v) ≈ d * (u * u - v * v) := by
            have p1 : u * (d * u) ≈ d * (u * u) :=
              Q.eq_trans (Q.eq_symm (Q.mul_assoc u d u)) (Q.eq_trans (Q.mul_congr (Q.mul_comm u d) (Q.eq_refl u)) (Q.mul_assoc d u u))
            have p2 : v * (d * v) ≈ d * (v * v) :=
              Q.eq_trans (Q.eq_symm (Q.mul_assoc v d v)) (Q.eq_trans (Q.mul_congr (Q.mul_comm v d) (Q.eq_refl v)) (Q.mul_assoc d v v))
            exact Q.eq_trans (Q.sub_congr p1 p2) (Q.eq_symm (Q.mul_sub d (u * u) (v * v)))
          exact Q.eq_trans s1 (Q.eq_trans s2 (Q.sub_congr (Q.eq_symm (Q.sub_mul u v k)) s3))
        have hR : (u - v) * (k - d * (u + v)) ≈ (u - v) * k - d * (u * u - v * v) := by
          have s1 := Q.mul_sub (u - v) k (d * (u + v))
          have hdiffsq : (u - v) * (u + v) ≈ u * u - v * v := by
            have a1 := Q.eq_trans (Q.sub_mul u v (u + v)) (Q.sub_congr (Q.mul_add u u v) (Q.mul_add v u v))
            have a2 : (u * u + u * v) - (u * v + v * v) ≈ u * u - v * v := by
              have hc : (u * u - v * v) + (u * v + v * v) ≈ u * u + u * v :=
                Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm (u * v) (v * v)))
                  (Q.eq_trans (Q.eq_symm (Q.add_assoc (u * u - v * v) (v * v) (u * v)))
                    (Q.add_congr (Q.sub_add_cancel (u * u) (v * v)) (Q.eq_refl (u * v))))
              exact Q.eq_symm (Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ (u * v + v * v))) (Q.sub_congr hc (Q.eq_refl _)))
            exact Q.eq_trans a1 (Q.eq_trans (Q.sub_congr (Q.eq_refl _) (Q.add_congr (Q.mul_comm v u) (Q.eq_refl _))) a2)
          have s2 : (u - v) * (d * (u + v)) ≈ d * (u * u - v * v) :=
            Q.eq_trans (Q.eq_symm (Q.mul_assoc (u - v) d (u + v)))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm (u - v) d) (Q.eq_refl (u + v)))
                (Q.eq_trans (Q.mul_assoc d (u - v) (u + v)) (Q.mul_congr (Q.eq_refl d) hdiffsq)))
          exact Q.eq_trans s1 (Q.sub_congr (Q.eq_refl _) s2)
        exact Q.eq_trans hL (Q.eq_symm hR)
      exact Q.eq_trans (Q.sub_congr (h1 u) (h1 v))
        (Q.eq_trans (Q.eq_symm (Q.mul_sub x _ _))
          (Q.eq_trans (Q.mul_congr (Q.eq_refl x) h2) (Q.eq_symm (Q.mul_assoc x (u - v) _))))
    have hdiff_bound : x * heff * (1 - betaQ * (a + x * heff)) - x * h0 * (1 - betaQ * (a + x * h0)) ≤
        x * Q.divNat r (n - 1) hnm1 := by
      have s1 : (x * (heff - h0)) * (1 - betaQ * a - betaQ * x * (heff + h0)) ≤ x * (heff - h0) :=
        Q.le_congr (Q.eq_refl _) (Q.mul_one _) (Q.mul_le_mul_of_nonneg_left (Q.mul_nonneg hx0 hdiff_nn) hfac_le1)
      have s2 : x * (heff - h0) ≤ x * Q.divNat r (n - 1) hnm1 :=
        Q.mul_le_mul_of_nonneg_left hx0 hdiff_le
      exact Q.le_trans (Q.le_congr (Q.eq_symm hident) (Q.eq_refl _) s1) s2
    exact Q.sub_le_iff_le_add.mp (Q.le_congr (Q.eq_refl _) (Q.eq_refl _) hdiff_bound) |> fun h =>
      Q.le_congr (Q.eq_refl _) (Q.add_comm _ _) h
  -- Bound 3: β * (gbar + x * heff) * (r / (n - 1)) ≤ β * xp * (r / (n - 1))
  have hB3 : betaQ * (gbar + x * heff) * Q.divNat r (n - 1) hnm1 ≤
      betaQ * xp * Q.divNat r (n - 1) hnm1 := by
    have hxh_le : x * heff ≤ x := Q.le_congr (Q.eq_refl _) (Q.mul_one x) (Q.mul_le_mul_of_nonneg_left hx0 hh_le1)
    have hsum_le : gbar + x * heff ≤ xp := Q.le_congr (Q.eq_refl _) (Q.add_comm a x) (Q.add_le_add hg_le_a hxh_le)
    have hr0 : (0 : Q) ≤ Q.divNat r (n - 1) hnm1 := by
      have hz : Q.divNat 0 (n - 1) hnm1 ≈ 0 := by show (0 : Int) * 1 = 0 * ((1 * (n - 1) : Nat) : Int); simp
      exact Q.le_congr hz (Q.eq_refl _) (Q.divNat_le_divNat _ hnm1 h1xp_nn)
    exact Q.mul_le_mul_of_nonneg_right hr0 (Q.mul_le_mul_of_nonneg_left (by decide) hsum_le)
  -- Bound 4: Combine the 3 finite-n error terms:
  -- 2*a*(r/(n-1)) + x*(r/(n-1)) + β*xp*(r/(n-1)) ≤ KErrQ * xp * (r/(n-1)) ≤ xp * err.
  have hB4 : (2 : Q) * a * Q.divNat r (n - 1) hnm1 + x * Q.divNat r (n - 1) hnm1 +
      betaQ * xp * Q.divNat r (n - 1) hnm1 ≤ xp * err := by
    have hr0 : (0 : Q) ≤ Q.divNat r (n - 1) hnm1 := by
      have hz : Q.divNat 0 (n - 1) hnm1 ≈ 0 := by show (0 : Int) * 1 = 0 * ((1 * (n - 1) : Nat) : Int); simp
      exact Q.le_congr hz (Q.eq_refl _) (Q.divNat_le_divNat _ hnm1 h1xp_nn)
    have hx_le2x : x ≤ (2 : Q) * x := Q.le_congr (Q.one_mul x) (Q.eq_refl _)
      (Q.mul_le_mul_of_nonneg_right hx0 (by decide : (1 : Q) ≤ 2))
    have hcoeff_le : (2 : Q) * a + x + betaQ * xp ≤ KErrQ * xp := by
      have h1 : (2 : Q) * a + x ≤ (2 : Q) * xp :=
        Q.le_congr (Q.eq_refl _) (Q.eq_trans (Q.add_comm ((2 : Q) * a) ((2 : Q) * x)) (Q.eq_symm (Q.mul_add 2 x a)))
          (Q.add_le_add_left ((2 : Q) * a) hx_le2x)
      have h2 := Q.add_le_add_right (betaQ * xp) h1
      have h3 : (2 : Q) * xp + betaQ * xp ≈ KErrQ * xp :=
        Q.eq_trans (Q.eq_symm (Q.add_mul 2 betaQ xp)) (Q.mul_congr (Q.eq_symm KErrQ_eq) (Q.eq_refl xp))
      exact Q.le_congr (Q.eq_refl _) h3 h2
    have hfac : (2 : Q) * a * Q.divNat r (n - 1) hnm1 + x * Q.divNat r (n - 1) hnm1 +
        betaQ * xp * Q.divNat r (n - 1) hnm1 ≈
        ((2 : Q) * a + x + betaQ * xp) * Q.divNat r (n - 1) hnm1 :=
      Q.eq_trans (Q.add_congr (Q.eq_symm (Q.add_mul _ _ _)) (Q.eq_refl _)) (Q.eq_symm (Q.add_mul _ _ _))
    have hdiv_le : Q.divNat r (n - 1) hnm1 ≤ Q.mk' 1 np hnp := by
      have h1 : Q.divNat r (n - 1) hnm1 ≤ Q.divNat 1 (n - 1) hnm1 :=
        Q.divNat_le_divNat (n - 1) hnm1 (Q.le_congr (Q.eq_refl _) (Q.sub_zero 1) (Q.sub_le_sub (Q.le_refl 1) (Q.le_trans hx0 hx_le_xp)))
      have h2 : Q.divNat 1 (n - 1) hnm1 ≈ Q.mk' 1 (n - 1) hnm1 := by
        show (1 : Int) * ((n - 1 : Nat) : Int) = 1 * ((1 * (n - 1) : Nat) : Int); simp
      have h3 : Q.mk' 1 (n - 1) hnm1 ≤ Q.mk' 1 np hnp := Q.mk'_le_mk'_of_den_le hnp hnm1 (by omega)
      exact Q.le_trans (Q.le_congr (Q.eq_refl _) h2 h1) h3
    have hKxp_nn : (0 : Q) ≤ KErrQ * xp := Q.mul_nonneg (by decide) (Q.le_trans hx0 hx_le_xp)
    have hprod_eq : (KErrQ * xp) * Q.mk' 1 np hnp ≈ xp * err :=
      Q.eq_trans (Q.mul_congr (Q.mul_comm KErrQ xp) (Q.eq_refl _))
        (Q.eq_trans (Q.mul_assoc xp KErrQ _) (Q.mul_congr (Q.eq_refl xp) (Q.eq_symm (Q.divNat_eq_mul_inv KErrQ np hnp))))
    exact Q.le_trans (Q.le_congr (Q.eq_symm hfac) (Q.eq_refl _) (Q.mul_le_mul_of_nonneg_right hr0 hcoeff_le))
      (Q.le_congr (Q.eq_refl _) hprod_eq (Q.mul_le_mul_of_nonneg_left hKxp_nn hdiv_le))
  -- Bound 5: Apply master_inductive_ineq at (x, xp, h0).
  have hM := master_inductive_ineq hx0 hx_le_xp hxp1 hh0_nn hh0_le
  unfold masterSlack at hM
  have ha_eq : xp - x ≈ a := Q.eq_trans (Q.sub_congr (Q.add_comm x a) (Q.eq_refl x)) (Q.add_sub_cancel a x)
  have hmain_le : a + ((2 : Q) - betaQ * xp) * a * r + x * h0 * (1 - betaQ * (a + x * h0)) + r * evalA xp ≤ evalA x := by
    have hM' := (Q.sub_nonneg_iff _ _).mp hM
    have heq_lhs : (xp - x) + ((2 : Q) - betaQ * xp) * (xp - x) * (1 - xp) +
        x * h0 * (1 - betaQ * (xp - x + x * h0)) + (1 - xp) * evalA xp ≈
        a + ((2 : Q) - betaQ * xp) * a * r + x * h0 * (1 - betaQ * (a + x * h0)) + r * evalA xp :=
      Q.add_congr (Q.add_congr (Q.add_congr ha_eq
        (Q.mul_congr (Q.mul_congr (Q.eq_refl _) ha_eq) (Q.eq_refl r)))
        (Q.mul_congr (Q.eq_refl _) (Q.sub_congr (Q.eq_refl 1) (Q.mul_congr (Q.eq_refl betaQ) (Q.add_congr ha_eq (Q.eq_refl _))))))
        (Q.eq_refl _)
    exact Q.le_congr heq_lhs (Q.eq_refl _) hM'
  -- Bound 6: Combine everything: main + finite-n error + r * err ≤ evalA x + (xp + r) * err ≈ evalA x + err.
  have hxp_r : xp * err + r * err ≈ err :=
    Q.eq_trans (Q.eq_symm (Q.add_mul xp (1 - xp) err))
      (Q.eq_trans (Q.mul_congr (Q.eq_trans (Q.add_comm xp (1 - xp)) (Q.sub_add_cancel 1 xp)) (Q.eq_refl err)) (Q.one_mul err))
  have hsum_all := Q.add_le_add (Q.add_le_add hmain_le hB4) (Q.le_refl (r * err))
  -- Rearrange sum of bounds hB1, hB2, hB3
  let M1 := a + ((2 : Q) - betaQ * xp) * a * r + x * h0 * (1 - betaQ * (a + x * h0)) + r * evalA xp
  let E1 := (2 : Q) * a * Q.divNat r (n - 1) hnm1
  let E2 := x * Q.divNat r (n - 1) hnm1
  let E3 := betaQ * xp * Q.divNat r (n - 1) hnm1
  have hstep_comb : a + ((2 : Q) - betaQ * xp) * gbar + x * heff * (1 - betaQ * (a + x * heff)) +
      r * evalA xp + betaQ * (gbar + x * heff) * Q.divNat r (n - 1) hnm1 + r * err ≤
      (M1 + (E1 + E2 + E3)) + r * err := by
    have h1 := Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.le_refl a) hB1) hB2) (Q.le_refl (r * evalA xp))) hB3) (Q.le_refl (r * err))
    have hrearr : ∀ p1 p2 e1 p3 e2 p4 e3 p5 : Q,
        ((((p1 + (p2 + e1)) + (p3 + e2)) + p4) + e3) + p5 ≈
        ((((p1 + p2) + p3) + p4) + ((e1 + e2) + e3)) + p5 := by
      intro p1 p2 e1 p3 e2 p4 e3 p5
      refine Q.add_congr ?_ (Q.eq_refl p5)
      -- Verify by 6-term associative/commutative rearrangement
      have t1 : (p1 + (p2 + e1)) ≈ (p1 + p2) + e1 := Q.eq_symm (Q.add_assoc p1 p2 e1)
      have t2 : ((p1 + p2) + e1) + (p3 + e2) ≈ ((p1 + p2) + p3) + (e1 + e2) :=
        Q.eq_trans (Q.add_assoc (p1 + p2) e1 (p3 + e2))
          (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.add_assoc e1 p3 e2)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_congr (Q.add_comm e1 p3) (Q.eq_refl e2)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_assoc p3 e1 e2))
            (Q.eq_symm (Q.add_assoc (p1 + p2) p3 (e1 + e2))))))
      have t3 : (((p1 + p2) + p3) + (e1 + e2)) + p4 ≈ (((p1 + p2) + p3) + p4) + (e1 + e2) :=
        Q.eq_trans (Q.add_assoc ((p1 + p2) + p3) (e1 + e2) p4)
          (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm (e1 + e2) p4))
            (Q.eq_symm (Q.add_assoc ((p1 + p2) + p3) p4 (e1 + e2))))
      have t4 := Q.add_assoc (((p1 + p2) + p3) + p4) (e1 + e2) e3
      exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr t1 (Q.eq_refl _)) t2) (Q.eq_refl p4)) t3) (Q.eq_refl e3)) t4
    exact Q.le_congr (Q.eq_refl _) (hrearr a _ E1 _ E2 (r * evalA xp) E3 (r * err)) h1
  exact Q.le_trans hstep_comb (Q.le_congr (Q.eq_refl _)
    (Q.eq_trans (Q.add_assoc (evalA x) (xp * err) (r * err)) (Q.add_congr (Q.eq_refl _) hxp_r)) hsum_all)

end AllLayerDiamond
