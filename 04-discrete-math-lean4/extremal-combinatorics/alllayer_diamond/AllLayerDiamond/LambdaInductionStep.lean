-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import AllLayerDiamond.LambdaInduction

/-!
# Proof of Lemma 2.1: Exact Finite-`n` Inductive Step & Variance-Weighted Bound

Completes the full strong-induction proof of Lemma 2.1 (`lambda_free_variance_induction`)
and its `X = ∅` corollary (`lambda_free_empty_forb`) used directly by Theorem 1.
-/

namespace AllLayerDiamond

/-! ## Helper Combinatorial Identities for the Inductive Step -/

/-- Exact Lubell-weight scaling: `lubellWeight U (insU U o T) ≈ lubellWeight (U.erase o) T * (T.length + 1) / U.length`.
    Equivalently: `(1 / |U|) * lubellWeight (U.erase o) T ≈ (1 / |insU U o T|) * lubellWeight U (insU U o T)`. -/
theorem lubellWeight_insU_step {U : List Nat} (hU : U.Nodup) {o : Nat} (ho : o ∈ U)
    {T : List Nat} (hT : T ∈ powerset (U.erase o)) :
    let hUpos : 0 < U.length := List.length_pos_of_mem ho
    Q.ofNat (insU U o T).length * Q.divNat (lubellWeight (U.erase o) T) U.length hUpos ≈
    lubellWeight U (insU U o T) := by
  intro hUpos
  have hS : insU U o T ∈ powerset U := insU_mem_powerset U o T
  have hlenS : (insU U o T).length = T.length + 1 := length_insU hU ho hT
  have hlenU : (U.erase o).length = U.length - 1 := length_erase_of_mem' ho
  have hS_le : (insU U o T).length ≤ U.length := powerset_length_le hS
  have hstep := choose_step (n := U.length) (k := (insU U o T).length) (by omega) hS_le
  rw [lubellWeight_eq_mk hT, lubellWeight_eq_mk hS]
  have hSub : (insU U o T).length - 1 = T.length := by omega
  rw [hSub] at hstep
  show (((insU U o T).length : Int) * 1) * (choose U.length (insU U o T).length : Int) =
       1 * ((1 * (choose (U.erase o).length T.length * U.length) : Nat) : Int)
  rw [hlenU]
  simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.natCast_mul]
  have := congrArg (fun k : Nat => (k : Int)) hstep
  simp only [Int.natCast_mul] at this
  rw [this, Int.mul_comm]

/-- For a set `S ∈ powerset U` with `1 ≤ S.length`, summing `1 / n * lubellWeight (U.erase o) (S.erase o)`
    over all `o ∈ S` equals `lubellWeight U S`. -/
theorem sum_lubellWeight_erase {U : List Nat} (hU : U.Nodup) (hpos : 0 < U.length)
    {S : List Nat} (hS : S ∈ powerset U) (hne : S ≠ []) :
    sumQ S (fun o => Q.divNat (lubellWeight (U.erase o) (S.erase o)) U.length hpos) ≈
    lubellWeight U S := by
  have hSpos : 0 < S.length := by cases S with | nil => exact absurd rfl hne | cons _ _ => simp
  have hterm : ∀ o, o ∈ S →
      Q.divNat (lubellWeight (U.erase o) (S.erase o)) U.length hpos ≈
      Q.divNat (lubellWeight U S) S.length hSpos := by
    intro o hoS
    have hoU : o ∈ U := powerset_subset hS o hoS
    have hT : S.erase o ∈ powerset (U.erase o) := erase_mem_powerset hU hS o
    have hstep := lubellWeight_insU_step hU hoU hT
    rw [insU_erase hU hoU hS hoS] at hstep
    have h1 : Q.ofNat S.length * Q.divNat (lubellWeight (U.erase o) (S.erase o)) U.length hpos ≈
              Q.ofNat S.length * Q.divNat (lubellWeight U S) S.length hSpos :=
      Q.eq_trans hstep (Q.eq_symm (Q.ofNat_mul_divNat_cancel (lubellWeight U S) S.length hSpos))
    exact Q.eq_of_le_of_le
      (Q.le_of_mul_pos_left (Q.ofNat_pos hSpos) (Q.le_of_eq h1))
      (Q.le_of_mul_pos_left (Q.ofNat_pos hSpos) (Q.le_of_eq (Q.eq_symm h1)))
  exact Q.eq_trans (sumQ_congr hterm)
    (Q.eq_trans (sumQ_const S _) (Q.ofNat_mul_divNat_cancel (lubellWeight U S) S.length hSpos))

/-- Exact partition of `U` into `X ⊔ A_el ⊔ O_el` when `X` and `A_el` are disjoint sublists of `U`. -/
theorem length_partition_three {U X A O : List Nat} (hU : U.Nodup)
    (hX : X ∈ powerset U) (hA : A ∈ powerset U)
    (hdisj : ∀ e, e ∈ A → e ∉ X)
    (hO : O = U.filter (fun z => !(z ∈ X) && !(z ∈ A))) :
    X.length + A.length + O.length = U.length := by
  have hXn := powerset_nodup_elem hU hX
  have hAn := powerset_nodup_elem hU hA
  have hOn : O.Nodup := hO ▸ hU.filter _
  have hnd1 : (X ++ A).Nodup := by
    rw [List.nodup_append]; refine ⟨hXn, hAn, ?_⟩
    intro x hx y hy heq; subst heq; exact hdisj x hy hx
  have hnd2 : ((X ++ A) ++ O).Nodup := by
    rw [List.nodup_append]; refine ⟨hnd1, hOn, ?_⟩
    intro x hx y hy heq; subst heq
    rw [hO] at hy
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hy
    rcases List.mem_append.mp hx with hxX | hxA
    · exact hy.2.1 hxX
    · exact hy.2.2 hxA
  have hperm : ((X ++ A) ++ O).Perm U := by
    rw [perm_ext_iff_of_nodup' hnd2 hU]
    intro z
    rw [hO]
    simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ((hzX | hzA) | ⟨hzU, _, _⟩)
      · exact powerset_subset hX z hzX
      · exact powerset_subset hA z hzA
      · exact hzU
    · intro hzU
      by_cases hzX : z ∈ X
      · exact Or.inl (Or.inl hzX)
      · by_cases hzA : z ∈ A
        · exact Or.inl (Or.inr hzA)
        · exact Or.inr ⟨hzU, hzX, hzA⟩
  have hlen := hperm.length_eq
  rw [List.length_append, List.length_append] at hlen
  exact hlen

/-- Exact `gamma` preservation under element deletion `o ∈ S`:
    if every strict superset of `S` in `F` lies in `C_fam` (so contains `o`), then
    `gamma (U.erase o) (fun T => C_fam (insU U o T)) (S.erase o) ≈ gamma U F S`. -/
theorem gamma_erase_eq {U : List Nat} (hU : U.Nodup) {F C_fam : List Nat → Bool}
    {o : Nat} (ho : o ∈ U) {S : List Nat} (hS : S ∈ powerset U) (hoS : o ∈ S)
    (hsup_eq : ∀ T, T ∈ powerset U → strictSubB S T = true → F T = C_fam T) :
    gamma (U.erase o) (fun T => C_fam (insU U o T)) (S.erase o) ≈ gamma U F S := by
  let Uo := U.erase o
  let So := S.erase o
  have hUo : Uo.Nodup := hU.erase o
  have hSo : So ∈ powerset Uo := erase_mem_powerset hU hS o
  -- Show Uo \ So = U \ S identically.
  have hrest_eq : Uo.filter (fun x => !(x ∈ So)) = U.filter (fun x => !(x ∈ S)) := by
    have hsub1 : (Uo.filter (fun x => !(x ∈ So))).Sublist U :=
      List.filter_sublist.trans (List.erase_sublist)
    apply sublist_ext_of_nodup hU hsub1 List.filter_sublist
    intro z
    simp only [Uo, So, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases hzo : z = o
    · subst hzo
      exact ⟨fun h => absurd h.1 (nodup_not_mem_erase' hU), fun h => absurd hoS h.2⟩
    · rw [mem_erase_of_ne' hzo, mem_erase_of_ne' hzo]
  unfold gamma
  apply Q_divNat_congr (fact_pos _) (fact_pos _) _ (congrArg fact (congrArg List.length hrest_eq))
  rw [hrest_eq]
  refine sumQ_congr (fun π2 hπ2 => ?_)
  -- Show any-hit matches between child and parent.
  have hπ2p : π2.Perm (U.filter (fun x => !(x ∈ S))) := (mem_perms_iff _ _).mp hπ2
  have hSo_π2 : (So ++ π2) ∈ perms Uo := by
    have hnd : (So ++ Uo.filter (fun x => !(x ∈ So))).Nodup := by
      rw [List.nodup_append]; refine ⟨powerset_nodup_elem hUo hSo, hUo.filter _, ?_⟩
      intro x hx y hy heq; subst heq
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
      exact hy.2 hx
    have hUos : (So ++ Uo.filter (fun x => !(x ∈ So))).Perm Uo := by
      rw [perm_ext_iff_of_nodup' hnd hUo]
      intro z; simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro (hz | ⟨hz, _⟩); exact powerset_subset hSo z hz; exact hz
      · intro hz; by_cases h : z ∈ So; exact Or.inl h; exact Or.inr ⟨hz, h⟩
    rw [hrest_eq] at hUos
    exact (mem_perms_iff Uo _).mpr ((List.Perm.append_left So hπ2p).trans hUos)
  have hS_π2 : (S ++ π2) ∈ perms U := by
    have hnd : (S ++ U.filter (fun x => !(x ∈ S))).Nodup := by
      rw [List.nodup_append]; refine ⟨powerset_nodup_elem hU hS, hU.filter _, ?_⟩
      intro x hx y hy heq; subst heq
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
      exact hy.2 hx
    have hUs : (S ++ U.filter (fun x => !(x ∈ S))).Perm U := by
      rw [perm_ext_iff_of_nodup' hnd hU]
      intro z; simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro (hz | ⟨hz, _⟩); exact powerset_subset hS z hz; exact hz
      · intro hz; by_cases h : z ∈ S; exact Or.inl h; exact Or.inr ⟨hz, h⟩
    exact (mem_perms_iff U _).mpr ((List.Perm.append_left S hπ2p).trans hUs)
  have hany_eq : ((powerset Uo).filter (fun T => C_fam (insU U o T) && strictSubB So T)).any
      (fun T => onChain (So ++ π2) T) =
      ((powerset U).filter (fun T => F T && strictSubB S T)).any (fun T => onChain (S ++ π2) T) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true]
    constructor
    · rintro ⟨T', ⟨hT'p, hCT', hst'⟩, hon'⟩
      let T := insU U o T'
      have hTp : T ∈ powerset U := insU_mem_powerset U o T'
      have hst : strictSubB S T = true := by
        have := (strictSubB_insU_iff hU ho hSo hT'p).mpr hst'
        rw [insU_erase hU ho hS hoS] at this; exact this
      have hFT : F T = true := by rw [hsup_eq T hTp hst]; exact hCT'
      -- Show onChain (S ++ π2) T = true from onChain (So ++ π2) T' = true
      have hon : onChain (S ++ π2) T = true := by
        have hSo_len : So.length = S.length - 1 := length_erase_of_mem' hoS
        have hT_len : T.length = T'.length + 1 := length_insU hU ho hT'p
        have hSlt : S.length < T.length := by
          unfold strictSubB at hst; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst; exact hst.2
        have htk1 : (So ++ π2).take T'.length = So ++ π2.take (T'.length - So.length) := by
          rw [List.take_append]
          have hle : So.length ≤ T'.length := by omega
          rw [List.take_of_length_le hle]
        have htk2 : (S ++ π2).take T.length = S ++ π2.take (T.length - S.length) := by
          rw [List.take_append]
          have hle : S.length ≤ T.length := by omega
          rw [List.take_of_length_le hle]
        have hdiff_eq : T'.length - So.length = T.length - S.length := by
          have hposS := List.length_pos_of_mem hoS; omega
        rw [onChain_iff, htk2]
        rw [onChain_iff, htk1, hdiff_eq] at hon'
        intro z hzT
        rcases (mem_insU_iff ho hT'p z).mp hzT with rfl | hzT'
        · exact List.mem_append_left _ hoS
        · rcases List.mem_append.mp (hon' z hzT') with hzSo | hzπ2
          · exact List.mem_append_left _ (List.mem_of_mem_erase hzSo)
          · exact List.mem_append_right _ hzπ2
      exact ⟨T, ⟨hTp, hFT, hst⟩, hon⟩
    · rintro ⟨T, ⟨hTp, hFT, hst⟩, hon⟩
      have hoT : o ∈ T := by
        unfold strictSubB at hst; simp only [Bool.and_eq_true, subsetB_eq_true] at hst
        exact hst.1 o hoS
      let T' := T.erase o
      have hT'p : T' ∈ powerset Uo := erase_mem_powerset hU hTp o
      have hinsT : insU U o T' = T := insU_erase hU ho hTp hoT
      have hCT' : C_fam (insU U o T') = true := by rw [hinsT, ← hsup_eq T hTp hst]; exact hFT
      have hst' : strictSubB So T' = true := by
        rw [← strictSubB_insU_iff hU ho hSo hT'p, insU_erase hU ho hS hoS, hinsT]; exact hst
      have hon' : onChain (So ++ π2) T' = true := by
        have hSo_len : So.length = S.length - 1 := length_erase_of_mem' hoS
        have hT_len : T.length = T'.length + 1 := by rw [← hinsT]; exact length_insU hU ho hT'p
        have hSlt : S.length < T.length := by
          unfold strictSubB at hst; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst; exact hst.2
        have htk1 : (So ++ π2).take T'.length = So ++ π2.take (T'.length - So.length) := by
          rw [List.take_append]; rw [List.take_of_length_le (by omega)]
        have htk2 : (S ++ π2).take T.length = S ++ π2.take (T.length - S.length) := by
          rw [List.take_append]; rw [List.take_of_length_le (by omega)]
        have hdiff_eq : T'.length - So.length = T.length - S.length := by
          have hposS := List.length_pos_of_mem hoS; omega
        rw [onChain_iff, htk1, hdiff_eq]
        rw [onChain_iff, htk2] at hon
        intro z hzT'
        have hzo : z ≠ o := fun h => by subst h; exact absurd (powerset_subset hT'p z hzT') (nodup_not_mem_erase' hU)
        have hzT : z ∈ T := List.mem_of_mem_erase hzT'
        rcases List.mem_append.mp (hon z hzT) with hzS | hzπ2
        · exact List.mem_append_left _ ((mem_erase_of_ne' hzo).mpr hzS)
        · exact List.mem_append_right _ hzπ2
      exact ⟨T', ⟨hT'p, hCT', hst'⟩, hon'⟩
  rw [hany_eq]; exact Q.eq_refl _

/-! ## Main Theorem of Section 2.2: Lemma 2.1 (`lambda_free_variance_induction`) -/

/-- **Lemma 2.1 (Inductive Variance-Weighted Bound for `Λ`-Free Families).**
    For EVERY finite ground set `U` (`U.Nodup`), every `np ≥ 1`, every `Λ`-free family `F`
    on `U` with `∅ ∉ F` and `max_{S ∈ F} |S| ≤ |U| - np`, and every valid forbidden pair `(X, calX)`:
    `lubell U F ≤ evalA x + β * (dFunc U F + (1 - x) * muD U X calX) - alphaO U X calX + K / np`
    where `x = |X| / |U|`, `β = 6/5`, and `K = 16/5`. -/
theorem lambda_free_variance_induction (n : Nat) :
    ∀ (U : List Nat), U.Nodup → U.length = n → ∀ (np : Nat) (hnp : 0 < np),
    ∀ (F : List Nat → Bool), IsLambdaFree U F → F [] = false →
    (∀ S, S ∈ powerset U → F S = true → S.length ≤ U.length - np) →
    ∀ (X : List Nat) (calX : List Nat → Bool), ValidForb U F X calX →
    let x := if h : 0 < U.length then Q.mk' (X.length : Int) U.length h else 0
    lubell U F ≤
      evalA x + betaQ * (dFunc U F + (1 - x) * muD U X calX) - alphaO U X calX +
        Q.divNat KErrQ np hnp := by
  induction n with
  | zero =>
    intro U hU hlen np hnp F _ hno0 _ X calX _
    have hUnil : U = [] := List.eq_nil_of_length_eq_zero hlen
    subst hUnil
    have hl0 : lubell [] F ≈ 0 := by
      unfold lubell powerset; simp [hno0]; exact Q.eq_refl 0
    have ha0 : alphaO [] X calX ≈ 0 := by
      unfold alphaO perms; simp; exact Q.eq_refl 0
    have hmu0 : muD [] X calX = 0 := by unfold muD; simp
    have hd0 : (0 : Q) ≤ dFunc [] F := dFunc_nonneg [] F
    have hA0 : (0 : Q) ≤ evalA 0 := by
      have h1 : (1 : Q) - 0 ≤ evalA 0 := evalA_ge_one_sub 0
      exact Q.le_trans (by decide) h1
    have hK0 : (0 : Q) ≤ Q.divNat KErrQ np hnp := by
      have hz : Q.divNat 0 np hnp ≈ 0 := by show (0 : Int) * 1 = 0 * ((1 * np : Nat) : Int); simp
      exact Q.le_congr hz (Q.eq_refl _) (Q.divNat_le_divNat np hnp (by decide))
    dsimp only
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceDIte]
    have hterm : (0 : Q) ≤ evalA 0 + betaQ * (dFunc [] F + (1 - 0) * 0) - 0 + Q.divNat KErrQ np hnp := by
      have h1 : (0 : Q) ≤ betaQ * (dFunc [] F + (1 - 0) * 0) :=
        Q.mul_nonneg (by decide) (Q.le_congr (Q.add_zero 0) (Q.eq_refl _) (Q.add_le_add hd0 (Q.le_of_eq (Q.eq_symm (Q.mul_zero _)))))
      have h2 : (0 : Q) ≤ evalA 0 + betaQ * (dFunc [] F + (1 - 0) * 0) :=
        Q.le_congr (Q.add_zero 0) (Q.eq_refl _) (Q.add_le_add hA0 h1)
      have h3 : (0 : Q) ≤ evalA 0 + betaQ * (dFunc [] F + (1 - 0) * 0) - 0 :=
        Q.le_congr (Q.eq_refl 0) (Q.eq_symm (Q.sub_zero _)) h2
      exact Q.le_congr (Q.add_zero 0) (Q.eq_refl _) (Q.add_le_add h3 hK0)
    rw [hmu0]
    exact Q.le_congr (Q.eq_symm hl0)
      (Q.add_congr (Q.sub_congr (Q.eq_refl _) (Q.eq_symm ha0)) (Q.eq_refl _)) hterm
  | succ k ih =>
    intro U hU hlen np hnp F hLF hno0 hmax X calX hv
    have hUpos : 0 < U.length := by omega
    have hUne : U ≠ [] := by intro h; rw [h] at hlen; exact Nat.noConfusion hlen
    dsimp only
    simp only [hUpos, ↓reduceDIte]
    let x := Q.mk' (X.length : Int) U.length hUpos
    have hx0 : (0 : Q) ≤ x := (Q.nonneg_iff _).mpr (by change (0 : Int) ≤ (X.length : Int); omega)
    have hx1 : x ≤ 1 := by
      have hXle := powerset_length_le hv.hX_pow
      show (X.length : Int) * 1 ≤ 1 * (U.length : Int); omega
    have h1x_nn : (0 : Q) ≤ 1 - x := (Q.sub_nonneg_iff 1 x).mpr hx1
    have hK_nn : (0 : Q) ≤ Q.divNat KErrQ np hnp := by
      have hz : Q.divNat 0 np hnp ≈ 0 := by show (0 : Int) * 1 = 0 * ((1 * np : Nat) : Int); simp
      exact Q.le_congr hz (Q.eq_refl _) (Q.divNat_le_divNat np hnp (by decide))
    -- BASE CASE: U.length ≤ np → F is empty.
    by_cases hbase : U.length ≤ np
    · have hFempty : ∀ S, S ∈ powerset U → F S = false := by
        intro S hS
        cases hFS : F S with
        | false => rfl
        | true =>
          exfalso
          have hle := hmax S hS hFS
          have hlen0 : S.length = 0 := by omega
          have hSnil : S = [] := List.eq_nil_of_length_eq_zero hlen0
          rw [hSnil] at hFS; rw [hno0] at hFS; cases hFS
      have hl0 : lubell U F ≈ 0 := by
        unfold lubell
        have hempty : (powerset U).filter F = [] := by
          rw [filter_eq_nil_iff']; intro S hS; rw [hFempty S hS]; decide
        rw [hempty]; exact Q.eq_refl 0
      have halpha_le : alphaO U X calX ≤ evalA x :=
        Q.le_trans (alphaO_le_one_sub hU hv.hX_pow hUpos calX) (evalA_ge_one_sub x)
      have hdiff_nn : (0 : Q) ≤ evalA x - alphaO U X calX := (Q.sub_nonneg_iff _ _).mpr halpha_le
      have hbd_nn : (0 : Q) ≤ betaQ * (dFunc U F + (1 - x) * muD U X calX) :=
        Q.mul_nonneg (by decide) (Q.le_congr (Q.add_zero 0) (Q.eq_refl _)
          (Q.add_le_add (dFunc_nonneg U F) (Q.mul_nonneg h1x_nn (muD_nonneg U X calX))))
      have hrearr : (evalA x - alphaO U X calX) + betaQ * (dFunc U F + (1 - x) * muD U X calX) ≈
          evalA x + betaQ * (dFunc U F + (1 - x) * muD U X calX) - alphaO U X calX := by
        have s1 : (evalA x - alphaO U X calX) + betaQ * (dFunc U F + (1 - x) * muD U X calX) + alphaO U X calX ≈
            evalA x + betaQ * (dFunc U F + (1 - x) * muD U X calX) :=
          Q.eq_trans (Q.add_assoc _ _ _)
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm _ _))
            (Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _))
              (Q.add_congr (Q.sub_add_cancel _ _) (Q.eq_refl _))))
        exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ _)) (Q.sub_congr s1 (Q.eq_refl _))
      have htot_nn : (0 : Q) ≤ evalA x + betaQ * (dFunc U F + (1 - x) * muD U X calX) - alphaO U X calX + Q.divNat KErrQ np hnp :=
        Q.le_congr (Q.add_zero 0) (Q.eq_refl _)
          (Q.add_le_add (Q.le_congr (Q.add_zero 0) hrearr (Q.add_le_add hdiff_nn hbd_nn)) hK_nn)
      exact Q.le_congr (Q.eq_symm hl0) (Q.eq_refl _) htot_nn
    · -- INDUCTIVE CASE: np < U.length (so U.length ≥ 2)
      have hgt : np < U.length := by omega
      have hUge2 : 2 ≤ U.length := by omega
      -- Step 1: Uniformize calX (if X = [], calX is already empty so trivially singletons; if X ≠ [], call uniformize_forb)
      have hunif : ∃ (calX' : List Nat → Bool) (isSing : Bool) (hVal : Q),
          ValidForb U F X calX' ∧
          betaQ * (1 - x) * muD U X calX' - alphaO U X calX' ≤
            betaQ * (1 - x) * muD U X calX - alphaO U X calX ∧
          (isSing = true → (∀ E, E ∈ powerset U → calX' E = true → E.length = 1) ∧ muD U X calX' ≈ 0 ∧ alphaO U X calX' ≈ 0) ∧
          (isSing = false → (∀ E, E ∈ powerset U → calX' E = true → 2 ≤ E.length) ∧
            (0 : Q) ≤ hVal ∧ hVal ≤ 1 ∧ (∀ d, d ∈ X → hElem U calX' d ≈ hVal)) ∧
          (isSing = false → X ≠ []) := by
        by_cases hXnil : X = []
        · refine ⟨calX, true, 0, hv, Q.le_refl _, ?_, fun hc => Bool.noConfusion hc, fun hc => Bool.noConfusion hc⟩
          intro _
          have hcal_empty : ∀ E, E ∈ powerset U → calX E = false := by
            intro E hE
            cases hce : calX E with
            | false => rfl
            | true =>
              exfalso
              have h1 := hv.hcalX_inter E hE hce
              rw [hXnil] at h1
              have hfn : E.filter (fun _ => false) = [] := by rw [filter_eq_nil_iff']; intro _ _; decide
              simp only [List.not_mem_nil, decide_false] at h1
              rw [hfn] at h1; simp at h1
          refine ⟨(fun E hE hce => by rw [hcal_empty E hE] at hce; cases hce), ?_, ?_⟩
          · unfold muD; simp only [hXnil, hUpos, ↓reduceDIte]; show (0 : Int) * 1 = 0 * ((1 * U.length : Nat) : Int); simp
          · unfold alphaO
            have hz : sumQ (perms U) (fun π => if (match π with | y :: _ => !(y ∈ X) | [] => false) && hitsChain U calX π then (1 : Q) else 0) ≈ 0 := by
              refine Q.eq_trans (sumQ_congr (fun π _ => ?_)) (sumQ_zero _)
              have hhc : hitsChain U calX π = false := by
                unfold hitsChain
                have hf : (powerset U).filter calX = [] := by
                  rw [filter_eq_nil_iff']; intro E hE; rw [hcal_empty E hE]; decide
                rw [hf]; rfl
              simp [hhc]; exact Q.eq_refl 0
            exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _) (Q.eq_trans (Q.mul_congr hz (Q.eq_refl _)) (Q.zero_mul _))
        · rcases uniformize_forb hU hUpos hv hXnil with ⟨d0, hd0, hcv, hhunif, hle_phi, hcases⟩
          rcases hcases with hsing | hns
          · refine ⟨cloneCalX U X calX d0, true, 0, hcv, hle_phi, ?_, fun hc => Bool.noConfusion hc, fun hc => Bool.noConfusion hc⟩
            intro _
            refine ⟨hsing, ?_, ?_⟩
            · -- Every E ∈ calX' has length 1 → for every d ∈ X, either [d] ∈ calX' (h_d = 1) or not (h_d = 0), so h_d(1 - h_d) = 0.
              have hhd01 : ∀ d, d ∈ X → hElem U (cloneCalX U X calX d0) d * (1 - hElem U (cloneCalX U X calX d0) d) ≈ 0 := by
                intro d hd
                have hdU : d ∈ U := powerset_subset hv.hX_pow d hd
                by_cases hsd : cloneCalX U X calX d0 [d] = true
                · have h1 : hElem U (cloneCalX U X calX d0) d ≈ 1 := by
                    unfold hElem
                    have hall1 : ∀ σ, σ ∈ perms (U.erase d) → hitsChain U (cloneCalX U X calX d0) (d :: σ) = true := by
                      intro σ _
                      unfold hitsChain
                      refine List.any_eq_true.mpr ⟨[d], List.mem_filter.mpr
                        ⟨(mem_powerset_iff U [d]).mpr (List.singleton_sublist.mpr hdU), hsd⟩, ?_⟩
                      unfold onChain; simp
                    have hsum : sumQ (perms (U.erase d)) (fun σ => if hitsChain U (cloneCalX U X calX d0) (d :: σ) then (1 : Q) else 0) ≈ Q.ofNat (fact (U.erase d).length) :=
                      Q.eq_trans (sumQ_congr (fun σ hσ => by rw [hall1 σ hσ]; exact Q.eq_refl 1))
                        (Q.eq_trans (sumQ_const _ 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms]; exact Q.eq_refl _)))
                    have hdiv1 : Q.divNat (Q.ofNat (fact (U.erase d).length)) (fact (U.erase d).length) (fact_pos _) ≈ 1 := by
                      show (fact (U.erase d).length : Int) * 1 = 1 * ((1 * fact (U.erase d).length : Nat) : Int); simp
                    exact Q.eq_trans (Q_divNat_congr (fact_pos _) (fact_pos _) hsum rfl) hdiv1
                  exact Q.eq_trans (Q.mul_congr h1 (Q.eq_trans (Q.sub_congr (Q.eq_refl 1) h1) (Q.sub_self 1))) (Q.mul_zero 1)
                · have h0 : hElem U (cloneCalX U X calX d0) d ≈ 0 := by
                    unfold hElem
                    have hall0 : ∀ σ, σ ∈ perms (U.erase d) → hitsChain U (cloneCalX U X calX d0) (d :: σ) = false := by
                      intro σ hσ
                      have hπ : (d :: σ) ∈ perms U :=
                        (mem_perms_iff U _).mpr ((List.Perm.cons d ((mem_perms_iff _ _).mp hσ)).trans (perm_cons_erase' hdU).symm)
                      cases hb : hitsChain U (cloneCalX U X calX d0) (d :: σ) with
                      | false => rfl
                      | true =>
                        exfalso
                        unfold hitsChain at hb
                        rcases List.any_eq_true.mp hb with ⟨E, hEf, hon⟩
                        rcases List.mem_filter.mp hEf with ⟨hEp, hce⟩
                        have hlen1 := hsing E hEp hce
                        have hneE : E ≠ [] := validForb_calX_nonempty hcv hEp hce
                        have hdE : d ∈ E := ((onChain_cons_iff hU hπ hEp hneE).mp hon).1
                        have hEeq : E = [d] := by
                          cases E with
                          | nil => exact absurd rfl hneE
                          | cons a as =>
                            cases as with
                            | nil => rw [List.mem_singleton.mp hdE]
                            | cons _ _ => simp only [List.length_cons] at hlen1; omega
                        rw [hEeq] at hce; exact hsd hce
                    have hsum : sumQ (perms (U.erase d)) (fun σ => if hitsChain U (cloneCalX U X calX d0) (d :: σ) then (1 : Q) else 0) ≈ 0 :=
                      Q.eq_trans (sumQ_congr (fun σ hσ => by rw [hall0 σ hσ]; exact Q.eq_refl 0)) (sumQ_zero _)
                    exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _) (Q.eq_trans (Q.mul_congr hsum (Q.eq_refl _)) (Q.zero_mul _))
                  exact Q.eq_trans (Q.mul_congr h0 (Q.eq_refl _)) (Q.zero_mul _)
              unfold muD; simp only [hUpos, ↓reduceDIte]
              exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
                (Q.eq_trans (Q.mul_congr (Q.eq_trans (sumQ_congr hhd01) (sumQ_zero X)) (Q.eq_refl _)) (Q.zero_mul _))
            · -- Every E ∈ calX' has length 1 and meets X → no chain starting outside X hits calX'.
              unfold alphaO
              have hall0 : ∀ π, π ∈ perms U →
                  ((match π with | y :: _ => !(y ∈ X) | [] => false) && hitsChain U (cloneCalX U X calX d0) π) = false := by
                intro π hπ
                cases π with
                | nil => rfl
                | cons y σ =>
                  by_cases hyX : y ∈ X
                  · simp [hyX]
                  · simp only [hyX, decide_false, Bool.not_false, Bool.true_and]
                    cases hb : hitsChain U (cloneCalX U X calX d0) (y :: σ) with
                    | false => rfl
                    | true =>
                      exfalso
                      unfold hitsChain at hb
                      rcases List.any_eq_true.mp hb with ⟨E, hEf, hon⟩
                      rcases List.mem_filter.mp hEf with ⟨hEp, hce⟩
                      have hlen1 := hsing E hEp hce
                      have hneE := validForb_calX_nonempty hcv hEp hce
                      have hyE : y ∈ E := ((onChain_cons_iff hU hπ hEp hneE).mp hon).1
                      have hEeq : E = [y] := by
                        cases E with
                        | nil => exact absurd rfl hneE
                        | cons a as =>
                          cases as with
                          | nil => rw [List.mem_singleton.mp hyE]
                          | cons _ _ => simp only [List.length_cons] at hlen1; omega
                      rcases validForb_calX_unique_elem hcv hEp hce with ⟨d', hd'X, hd'E, _⟩
                      rw [hEeq] at hd'E
                      exact hyX ((List.mem_singleton.mp hd'E) ▸ hd'X)
              have hsum : sumQ (perms U) (fun π => if (match π with | y :: _ => !(y ∈ X) | [] => false) && hitsChain U (cloneCalX U X calX d0) π then (1 : Q) else 0) ≈ 0 :=
                Q.eq_trans (sumQ_congr (fun π hπ => by rw [hall0 π hπ]; exact Q.eq_refl 0)) (sumQ_zero _)
              exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _) (Q.eq_trans (Q.mul_congr hsum (Q.eq_refl _)) (Q.zero_mul _))
          · have hbd0 := hElem_bounds U calX d0
            refine ⟨cloneCalX U X calX d0, false, hElem U calX d0, hcv, hle_phi,
              fun hc => Bool.noConfusion hc, fun _ => ⟨hns, hbd0.1, hbd0.2, hhunif⟩, fun _ => hXnil⟩
      rcases hunif with ⟨calX', isSing, hVal, hv', hle_unif, hsing_spec, hns_spec, hns_ne⟩
      -- Reduce goal from calX to uniformized calX'.
      have hred_unif : evalA x + betaQ * (dFunc U F + (1 - x) * muD U X calX') - alphaO U X calX' + Q.divNat KErrQ np hnp ≤
          evalA x + betaQ * (dFunc U F + (1 - x) * muD U X calX) - alphaO U X calX + Q.divNat KErrQ np hnp := by
        have hrew : ∀ (cY : List Nat → Bool),
            evalA x + betaQ * (dFunc U F + (1 - x) * muD U X cY) - alphaO U X cY ≈
            (evalA x + betaQ * dFunc U F) + (betaQ * (1 - x) * muD U X cY - alphaO U X cY) := by
          intro cY
          have h1 : betaQ * (dFunc U F + (1 - x) * muD U X cY) ≈
              betaQ * dFunc U F + betaQ * (1 - x) * muD U X cY :=
            Q.eq_trans (Q.mul_add betaQ _ _) (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_assoc betaQ (1 - x) _)))
          have h2 : ∀ p q r s : Q, (p + (q + r)) - s ≈ (p + q) + (r - s) := by
            intro p q r s
            have ha : ((p + q) + (r - s)) + s ≈ p + (q + r) :=
              Q.eq_trans (Q.add_assoc (p + q) (r - s) s)
                (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.sub_add_cancel r s)) (Q.add_assoc p q r))
            exact Q.eq_symm (Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ s)) (Q.sub_congr ha (Q.eq_refl s)))
          exact Q.eq_trans (Q.sub_congr (Q.add_congr (Q.eq_refl _) h1) (Q.eq_refl _)) (h2 _ _ _ _)
        exact Q.add_le_add_right _ (Q.le_congr (Q.eq_symm (hrew calX')) (Q.eq_symm (hrew calX))
          (Q.add_le_add_left _ hle_unif))
      refine Q.le_trans ?_ hred_unif
      -- From now on, work exclusively with the uniformized `calX'`.
      let A_el := U.filter (fun e => F [e])
      let O_el := U.filter (fun z => !(z ∈ X) && !(z ∈ A_el))
      let X' := U.filter (fun z => decide (z ∈ X) || decide (z ∈ A_el))
      let B_fam : List Nat → Bool := fun S => F S && decide (2 ≤ S.length) && S.any (fun z => decide (z ∈ A_el))
      let C_fam : List Nat → Bool := fun S => F S && decide (2 ≤ S.length) && !(S.any (fun z => decide (z ∈ A_el)))
      have hA_pow : A_el ∈ powerset U := filter_mem_powerset U _
      have hO_pow : O_el ∈ powerset U := filter_mem_powerset U _
      have hX'_pow : X' ∈ powerset U := filter_mem_powerset U _
      have hA_disj_X : ∀ e, e ∈ A_el → e ∉ X := by
        intro e heA
        have heU : e ∈ U := (List.mem_filter.mp heA).1
        have hFe : F [e] = true := (List.mem_filter.mp heA).2
        exact hv'.hF_disj [e] ((mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU)) hFe e (List.mem_cons_self ..)
      have hpart_len : X.length + A_el.length + O_el.length = U.length :=
        length_partition_three hU hv'.hX_pow hA_pow hA_disj_X rfl
      have hX'_len : X'.length = X.length + A_el.length := by
        have hnd : (X ++ A_el).Nodup := by
          rw [List.nodup_append]; refine ⟨powerset_nodup_elem hU hv'.hX_pow, powerset_nodup_elem hU hA_pow, ?_⟩
          intro z hzX w hwA heq; subst heq; exact hA_disj_X z hwA hzX
        have hp : (X ++ A_el).Perm X' := by
          rw [perm_ext_iff_of_nodup' hnd (hU.filter _)]
          intro z; simp only [List.mem_append, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (hzX | hzA)
            · exact ⟨powerset_subset hv'.hX_pow z hzX, Or.inl hzX⟩
            · exact ⟨powerset_subset hA_pow z hzA, Or.inr hzA⟩
          · exact fun h => h.2
        rw [← hp.length_eq, List.length_append]
      -- EDGE CASE: O_el = [] (i.e. 1 - x - a = 0, so X ∪ A_el = U)
      by_cases hOnil : O_el = []
      · -- Every S ∈ F has |S| = 1 (if |S| ≥ 2, S ⊆ A_el contains two singletons in F, violating Λ-freeness)
        have hF_sing : ∀ S, S ∈ powerset U → F S = true → S.length = 1 := by
          intro S hS hFS
          have hSne : S ≠ [] := fun h => by rw [h] at hFS; rw [hno0] at hFS; cases hFS
          have hSsubA : ∀ z, z ∈ S → z ∈ A_el := by
            intro z hzS
            have hzU := powerset_subset hS z hzS
            have hznotX := hv'.hF_disj S hS hFS z hzS
            by_cases hzA : z ∈ A_el
            · exact hzA
            · exfalso
              have hzO : z ∈ O_el := by
                simp only [O_el, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
                exact ⟨hzU, hznotX, hzA⟩
              rw [hOnil] at hzO; exact List.not_mem_nil hzO
          cases hSeq : S with
          | nil => exact absurd hSeq hSne
          | cons e1 rest =>
            cases rest with
            | nil => rfl
            | cons e2 tl =>
              exfalso
              have he1S : e1 ∈ S := by rw [hSeq]; exact List.mem_cons_self ..
              have he2S : e2 ∈ S := by rw [hSeq]; exact List.mem_cons_of_mem e1 (List.mem_cons_self ..)
              have he1ne : e1 ≠ e2 := by
                have hnd := powerset_nodup_elem hU hS; rw [hSeq] at hnd
                rcases List.nodup_cons.mp hnd with ⟨hnot, _⟩
                exact fun h => hnot (h ▸ List.mem_cons_self ..)
              have he1A := hSsubA e1 he1S
              have he2A := hSsubA e2 he2S
              have hFe1 : F [e1] = true := (List.mem_filter.mp he1A).2
              have hFe2 : F [e2] = true := (List.mem_filter.mp he2A).2
              have hp1 : [e1] ∈ powerset U := (mem_powerset_iff U [e1]).mpr (List.singleton_sublist.mpr (powerset_subset hS e1 he1S))
              have hp2 : [e2] ∈ powerset U := (mem_powerset_iff U [e2]).mpr (List.singleton_sublist.mpr (powerset_subset hS e2 he2S))
              have hst1 : strictSubB [e1] S = true := (strict_sub_iff hU hp1 hS).mpr
                ⟨fun z hz => (List.mem_singleton.mp hz) ▸ he1S, fun h => by rw [← h] at hSeq; simp at hSeq⟩
              have hst2 : strictSubB [e2] S = true := (strict_sub_iff hU hp2 hS).mpr
                ⟨fun z hz => (List.mem_singleton.mp hz) ▸ he2S, fun h => by rw [← h] at hSeq; simp at hSeq⟩
              have heq := hLF [e1] hp1 [e2] hp2 S hS hFe1 hFe2 hFS hst1 hst2
              exact he1ne (List.cons.inj heq).1
        -- Therefore lubell U F ≈ A_el.length / U.length = 1 - x ≤ evalA x, AND alphaO U X calX' ≈ 0.
        have hlub_eq : lubell U F ≈ 1 - x := by
          unfold lubell
          have hbij : sumQ ((powerset U).filter F) (fun S => lubellWeight U S) ≈
              sumQ A_el (fun _ => Q.mk' 1 U.length hUpos) := by
            refine sumQ_bij ((nodup_powerset hU).filter F) (powerset_nodup_elem hU hA_pow)
              (fun S => S.headD 0) (fun e => [e]) ?_ ?_ ?_ ?_ _ _ ?_
            · intro S hSf
              rcases List.mem_filter.mp hSf with ⟨hSp, hFS⟩
              have hlen1 := hF_sing S hSp hFS
              cases S with
              | nil => simp at hlen1
              | cons e tl =>
                cases tl with
                | nil => exact List.mem_filter.mpr ⟨powerset_subset hSp e (List.mem_cons_self ..), hFS⟩
                | cons _ _ => simp only [List.length_cons] at hlen1; omega
            · intro e heA
              rcases List.mem_filter.mp heA with ⟨heU, hFe⟩
              exact List.mem_filter.mpr ⟨(mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU), hFe⟩
            · intro S hSf
              rcases List.mem_filter.mp hSf with ⟨hSp, hFS⟩
              have hlen1 := hF_sing S hSp hFS
              cases S with | nil => simp at hlen1 | cons e tl => cases tl with | nil => rfl | cons _ _ => simp only [List.length_cons] at hlen1; omega
            · intro _ _; rfl
            · intro S hSf
              rcases List.mem_filter.mp hSf with ⟨hSp, hFS⟩
              have hlen1 := hF_sing S hSp hFS
              rw [lubellWeight_eq_mk hSp]
              have hch1 : choose U.length 1 = U.length := by
                have hst := choose_step (n := U.length) (k := 1) (Nat.le_refl 1) hUpos
                simp only [Nat.one_mul, Nat.sub_self, choose_zero, Nat.mul_one] at hst; exact hst
              show (1 : Int) * (U.length : Int) = 1 * (choose U.length S.length : Int)
              rw [hlen1, hch1]
          have hA_eq : A_el.length = U.length - X.length := by rw [hOnil] at hpart_len; simp at hpart_len; omega
          have hsum_A : sumQ A_el (fun _ => Q.mk' 1 U.length hUpos) ≈ 1 - x := by
            have h1 := sumQ_const A_el (Q.mk' 1 U.length hUpos)
            have h2 : Q.ofNat A_el.length * Q.mk' 1 U.length hUpos ≈ 1 - x := by
              have hXle := powerset_length_le hv'.hX_pow
              show ((A_el.length : Int) * 1) * ((1 * U.length : Nat) : Int) =
                   (1 * (U.length : Int) - (X.length : Int) * 1) * ((1 * U.length : Nat) : Int)
              rw [hA_eq]; simp only [Nat.one_mul, Int.one_mul, Int.mul_one]
              have : ((U.length - X.length : Nat) : Int) = (U.length : Int) - (X.length : Int) := by omega
              rw [this]
            exact Q.eq_trans h1 h2
          exact Q.eq_trans hbij hsum_A
        have halpha0 : alphaO U X calX' ≈ 0 := by
          unfold alphaO
          have hz : ∀ π, π ∈ perms U →
              ((match π with | y :: _ => !(y ∈ X) | [] => false) && hitsChain U calX' π) = false := by
            intro π hπ
            cases π with
            | nil => rfl
            | cons y σ =>
              by_cases hyX : y ∈ X
              · simp [hyX]
              · simp only [hyX, decide_false, Bool.not_false, Bool.true_and]
                have hyU : y ∈ U := ((mem_perms_iff U _).mp hπ).mem_iff.mp (List.mem_cons_self ..)
                have hyA : y ∈ A_el := by
                  by_cases h : y ∈ A_el
                  · exact h
                  · exfalso
                    have hyO : y ∈ O_el := List.mem_filter.mpr ⟨hyU, by simp [hyX, h]⟩
                    rw [hOnil] at hyO; exact List.not_mem_nil hyO
                have hFy : F [y] = true := (List.mem_filter.mp hyA).2
                cases hb : hitsChain U calX' (y :: σ) with
                | false => rfl
                | true =>
                  exfalso
                  unfold hitsChain at hb
                  rcases List.any_eq_true.mp hb with ⟨D, hDf, hon⟩
                  rcases List.mem_filter.mp hDf with ⟨hDp, hcalD⟩
                  have hneD := validForb_calX_nonempty hv' hDp hcalD
                  have hyD : y ∈ D := ((onChain_cons_iff hU hπ hDp hneD).mp hon).1
                  have hsub : subsetB [y] D = true := (subsetB_eq_true [y] D).mpr (fun z hz => (List.mem_singleton.mp hz) ▸ hyD)
                  have hfalse := hv'.hF_unrel [y] ((mem_powerset_iff U [y]).mpr (List.singleton_sublist.mpr hyU)) hFy D hDp hcalD
                  rw [hsub] at hfalse; cases hfalse
          have hsum : sumQ (perms U) (fun π => if (match π with | y :: _ => !(y ∈ X) | [] => false) && hitsChain U calX' π then (1 : Q) else 0) ≈ 0 :=
            Q.eq_trans (sumQ_congr (fun π hπ => by rw [hz π hπ]; exact Q.eq_refl 0)) (sumQ_zero _)
          exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _) (Q.eq_trans (Q.mul_congr hsum (Q.eq_refl _)) (Q.zero_mul _))
        have hbd_nn : (0 : Q) ≤ betaQ * (dFunc U F + (1 - x) * muD U X calX') :=
          Q.mul_nonneg (by decide) (Q.le_congr (Q.add_zero 0) (Q.eq_refl _)
            (Q.add_le_add (dFunc_nonneg U F) (Q.mul_nonneg h1x_nn (muD_nonneg U X calX'))))
        have h1 : 1 - x ≤ evalA x + betaQ * (dFunc U F + (1 - x) * muD U X calX') :=
          Q.le_trans (evalA_ge_one_sub x) (Q.le_congr (Q.add_zero _) (Q.eq_refl _) (Q.add_le_add_left _ hbd_nn))
        have h2 : 1 - x ≤ evalA x + betaQ * (dFunc U F + (1 - x) * muD U X calX') - 0 + Q.divNat KErrQ np hnp :=
          Q.le_trans (Q.le_congr (Q.eq_refl _) (Q.eq_symm (Q.sub_zero _)) h1)
            (Q.le_congr (Q.add_zero _) (Q.eq_refl _) (Q.add_le_add_left _ hK_nn))
        exact Q.le_congr (Q.eq_symm hlub_eq)
          (Q.add_congr (Q.sub_congr (Q.eq_refl _) (Q.eq_symm halpha0)) (Q.eq_refl _)) h2
      · -- MAIN INDUCTIVE STEP: O_el ≠ [] (so m = O_el.length ≥ 1)
        have hOpos : 1 ≤ O_el.length := by cases hOeq : O_el with | nil => exact absurd hOeq hOnil | cons _ _ => simp
        have hnm1_pos : 0 < U.length - 1 := by omega
        let calX_base : List Nat → Bool := fun S => if isSing then B_fam S else (calX' S || B_fam S)
        let C_child : Nat → List Nat → Bool := fun o T => C_fam (insU U o T)
        let calX_child : Nat → List Nat → Bool := fun o E => calX_base (insU U o E)
        -- Key structural facts about B_fam, C_fam, calX_base.
        have hB_unique_A : ∀ B, B ∈ powerset U → B_fam B = true →
            (B.filter (fun z => decide (z ∈ A_el))).length = 1 := by
          intro B hB hBF
          simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hBF
          rcases hBF with ⟨⟨hFB, hB2⟩, ⟨e, heB, heA⟩⟩
          have heU : e ∈ U := (List.mem_filter.mp heA).1
          have hFe : F [e] = true := (List.mem_filter.mp heA).2
          have hpe : [e] ∈ powerset U := (mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU)
          have hste : strictSubB [e] B = true := (strict_sub_iff hU hpe hB).mpr
            ⟨fun z hz => (List.mem_singleton.mp hz) ▸ heB, fun h => by rw [← h] at hB2; simp at hB2⟩
          -- Any other e' ∈ B ∩ A_el must equal e by Λ-freeness.
          have hfilt : B.filter (fun z => decide (z ∈ A_el)) = [e] := by
            have hsub : (B.filter (fun z => decide (z ∈ A_el))).Sublist U :=
              List.filter_sublist.trans ((mem_powerset_iff U B).mp hB)
            apply sublist_ext_of_nodup hU hsub (List.singleton_sublist.mpr heU)
            intro z
            simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
            constructor
            · rintro ⟨hzB, hzA⟩
              have hzU := (List.mem_filter.mp hzA).1
              have hFz := (List.mem_filter.mp hzA).2
              have hpz : [z] ∈ powerset U := (mem_powerset_iff U [z]).mpr (List.singleton_sublist.mpr hzU)
              have hstz : strictSubB [z] B = true := (strict_sub_iff hU hpz hB).mpr
                ⟨fun w hw => (List.mem_singleton.mp hw) ▸ hzB, fun h => by rw [← h] at hB2; simp at hB2⟩
              exact (List.cons.inj (hLF [z] hpz [e] hpe B hB hFz hFe hFB hstz hste)).1
            · rintro rfl; exact ⟨heB, heA⟩
          rw [hfilt]; rfl
        have hB_anti : IsAntichain U B_fam := by
          intro B1 hB1 B2 hB2 hBF1 hBF2 hsub
          by_cases heq : B1 = B2
          · exact heq
          · exfalso
            have hst12 : strictSubB B1 B2 = true := (strict_sub_iff hU hB1 hB2).mpr ⟨(subsetB_eq_true B1 B2).mp hsub, heq⟩
            simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hBF1 hBF2
            rcases hBF1 with ⟨⟨hFB1, hB1ge2⟩, ⟨e, heB1, heA⟩⟩
            have heU : e ∈ U := (List.mem_filter.mp heA).1
            have hFe : F [e] = true := (List.mem_filter.mp heA).2
            have hpe : [e] ∈ powerset U := (mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU)
            have heB2 : e ∈ B2 := (subsetB_eq_true B1 B2).mp hsub e heB1
            have hste2 : strictSubB [e] B2 = true := (strict_sub_iff hU hpe hB2).mpr
              ⟨fun z hz => (List.mem_singleton.mp hz) ▸ heB2, fun h => by rw [← h] at hBF2; simp at hBF2⟩
            have hB1eq := hLF [e] hpe B1 hB1 B2 hB2 hFe hFB1 hBF2.1.1 hste2 hst12
            rw [← hB1eq] at hB1ge2; simp at hB1ge2
        have hcalX'_disj_A : ∀ D, D ∈ powerset U → calX' D = true → ∀ e, e ∈ A_el → e ∉ D := by
          intro D hD hcD e heA heD
          have heU := (List.mem_filter.mp heA).1
          have hFe := (List.mem_filter.mp heA).2
          have hsub : subsetB [e] D = true := (subsetB_eq_true [e] D).mpr (fun z hz => (List.mem_singleton.mp hz) ▸ heD)
          have hf := hv'.hF_unrel [e] ((mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU)) hFe D hD hcD
          rw [hsub] at hf; cases hf
        have hbase_inter_X' : ∀ E, E ∈ powerset U → calX_base E = true →
            (E.filter (fun z => decide (z ∈ X'))).length = 1 := by
          intro E hE hcb
          have hfilter_X' : ∀ (P : Bool), (E.filter (fun z => decide (z ∈ X')) =
              E.filter (fun z => decide (z ∈ X) || decide (z ∈ A_el))) := by
            intro _
            apply sublist_ext_of_nodup hU (List.filter_sublist.trans ((mem_powerset_iff U E).mp hE))
              (List.filter_sublist.trans ((mem_powerset_iff U E).mp hE))
            intro z; simp only [X', List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨fun ⟨hzE, _, h⟩ => ⟨hzE, h⟩, fun ⟨hzE, h⟩ => ⟨hzE, powerset_subset hE z hzE, h⟩⟩
          rw [hfilter_X' true]
          have hB_case : B_fam E = true → (E.filter (fun z => decide (z ∈ X) || decide (z ∈ A_el))).length = 1 := by
            intro hBE
            have hFE : F E = true := by simp only [B_fam, Bool.and_eq_true] at hBE; exact hBE.1.1
            have heq : E.filter (fun z => decide (z ∈ X) || decide (z ∈ A_el)) = E.filter (fun z => decide (z ∈ A_el)) := by
              apply sublist_ext_of_nodup hU (List.filter_sublist.trans ((mem_powerset_iff U E).mp hE))
                (List.filter_sublist.trans ((mem_powerset_iff U E).mp hE))
              intro z; simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
              exact ⟨fun ⟨hzE, h⟩ => ⟨hzE, h.resolve_left (hv'.hF_disj E hE hFE z hzE)⟩, fun ⟨hzE, hzA⟩ => ⟨hzE, Or.inr hzA⟩⟩
            rw [heq]; exact hB_unique_A E hE hBE
          have hC_case : calX' E = true → (E.filter (fun z => decide (z ∈ X) || decide (z ∈ A_el))).length = 1 := by
            intro hcE
            have heq : E.filter (fun z => decide (z ∈ X) || decide (z ∈ A_el)) = E.filter (fun z => decide (z ∈ X)) := by
              apply sublist_ext_of_nodup hU (List.filter_sublist.trans ((mem_powerset_iff U E).mp hE))
                (List.filter_sublist.trans ((mem_powerset_iff U E).mp hE))
              intro z; simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
              exact ⟨fun ⟨hzE, h⟩ => ⟨hzE, h.resolve_right (fun hzA => hcalX'_disj_A E hE hcE z hzA hzE)⟩,
                     fun ⟨hzE, hzX⟩ => ⟨hzE, Or.inl hzX⟩⟩
            rw [heq]; exact hv'.hcalX_inter E hE hcE
          unfold calX_base at hcb
          cases isSing with
          | true => simp only [↓reduceIte] at hcb; exact hB_case hcb
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hcb
            rcases hcb with hcE | hBE; exact hC_case hcE; exact hB_case hBE
        have hbase_anti : IsAntichain U calX_base := by
          intro E1 hE1 E2 hE2 hc1 hc2 hsub
          unfold calX_base at hc1 hc2
          cases isSing with
          | true => simp only [↓reduceIte] at hc1 hc2; exact hB_anti E1 hE1 E2 hE2 hc1 hc2 hsub
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hc1 hc2
            rcases hc1 with h1X | h1B
            · rcases hc2 with h2X | h2B
              · exact hv'.hcalX_anti E1 hE1 E2 hE2 h1X h2X hsub
              · exfalso
                rcases validForb_calX_unique_elem hv' hE1 h1X with ⟨d, hdX, hdE1, _⟩
                have hdE2 := (subsetB_eq_true E1 E2).mp hsub d hdE1
                have hFE2 : F E2 = true := by simp only [B_fam, Bool.and_eq_true] at h2B; exact h2B.1.1
                exact hv'.hF_disj E2 hE2 hFE2 d hdE2 hdX
            · rcases hc2 with h2X | h2B
              · exfalso
                have hFE1 : F E1 = true := by simp only [B_fam, Bool.and_eq_true] at h1B; exact h1B.1.1
                have hf := hv'.hF_unrel E1 hE1 hFE1 E2 hE2 h2X
                rw [hsub] at hf; cases hf
              · exact hB_anti E1 hE1 E2 hE2 h1B h2B hsub
        -- Apply IH to every child o ∈ O_el.
        have hchild_IH : ∀ (o : Nat) (hoO : o ∈ O_el),
            let Uo := U.erase o
            have hUo_len : Uo.length = k := by
              have hoU := (List.mem_filter.mp hoO).1
              have hlen_er := length_erase_of_mem' hoU
              change (U.erase o).length = k; omega
            have hUo_pos : 0 < Uo.length := by omega
            let x'_fin := Q.mk' (X'.length : Int) Uo.length hUo_pos
            lubell Uo (C_child o) ≤
              evalA x'_fin + betaQ * (dFunc Uo (C_child o) + (1 - x'_fin) * muD Uo X' (calX_child o)) -
                alphaO Uo X' (calX_child o) + Q.divNat KErrQ np hnp := by
          intro o hoO Uo hUo_len hUo_pos x'_fin
          have hoU : o ∈ U := (List.mem_filter.mp hoO).1
          have ho_not_X : o ∉ X := by
            have := (List.mem_filter.mp hoO).2
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this; exact this.1
          have ho_not_A : o ∉ A_el := by
            have := (List.mem_filter.mp hoO).2
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this; exact this.2
          have ho_not_X' : o ∉ X' := by
            intro hm; rcases List.mem_filter.mp hm with ⟨_, h⟩
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h
            rcases h with h1 | h2; exact ho_not_X h1; exact ho_not_A h2
          have hX'_pow_o : X' ∈ powerset Uo := by
            have h := erase_mem_powerset hU hX'_pow o
            rw [List.erase_of_not_mem ho_not_X'] at h; exact h
          have hC_LF : IsLambdaFree Uo (C_child o) := by
            intro T1 hT1 T2 hT2 T3 hT3 hC1 hC2 hC3 hst1 hst2
            have hF1 : F (insU U o T1) = true := by simp only [C_child, C_fam, Bool.and_eq_true] at hC1; exact hC1.1.1
            have hF2 : F (insU U o T2) = true := by simp only [C_child, C_fam, Bool.and_eq_true] at hC2; exact hC2.1.1
            have hF3 : F (insU U o T3) = true := by simp only [C_child, C_fam, Bool.and_eq_true] at hC3; exact hC3.1.1
            have heq := hLF (insU U o T1) (insU_mem_powerset U o T1) (insU U o T2) (insU_mem_powerset U o T2)
              (insU U o T3) (insU_mem_powerset U o T3) hF1 hF2 hF3
              ((strictSubB_insU_iff hU hoU hT1 hT3).mpr hst1) ((strictSubB_insU_iff hU hoU hT2 hT3).mpr hst2)
            have hback := congrArg (fun S => S.erase o) heq
            rw [erase_insU hU hoU hT1, erase_insU hU hoU hT2] at hback; exact hback
          have hC_no0 : C_child o [] = false := by
            cases hc : C_child o [] with
            | false => rfl
            | true =>
              exfalso
              have hlen := length_insU hU hoU ((mem_powerset_iff Uo []).mpr (List.nil_sublist Uo))
              simp only [List.length_nil] at hlen
              simp only [C_child, C_fam, Bool.and_eq_true, decide_eq_true_eq, hlen] at hc
              omega
          have hC_max : ∀ T, T ∈ powerset Uo → C_child o T = true → T.length ≤ Uo.length - np := by
            intro T hT hCT
            have hFT : F (insU U o T) = true := by simp only [C_child, C_fam, Bool.and_eq_true] at hCT; exact hCT.1.1
            have hm := hmax (insU U o T) (insU_mem_powerset U o T) hFT
            rw [length_insU hU hoU hT] at hm; omega
          have hvalid_o : ValidForb Uo (C_child o) X' (calX_child o) := by
            refine ⟨hX'_pow_o, ?_, ?_, ?_, ?_⟩
            · -- IsAntichain
              intro E1 hE1 E2 hE2 hc1 hc2 hsub
              have heq := hbase_anti (insU U o E1) (insU_mem_powerset U o E1) (insU U o E2) (insU_mem_powerset U o E2)
                hc1 hc2 ((subsetB_insU_iff hU hoU hE1 hE2).mpr hsub)
              have hback := congrArg (fun S => S.erase o) heq
              rw [erase_insU hU hoU hE1, erase_insU hU hoU hE2] at hback; exact hback
            · -- |E ∩ X'| = 1
              intro E hE hcE
              have h1 := hbase_inter_X' (insU U o E) (insU_mem_powerset U o E) hcE
              have hfilt_eq : E.filter (fun z => decide (z ∈ X')) = (insU U o E).filter (fun z => decide (z ∈ X')) := by
                have hsub1 : (E.filter (fun z => decide (z ∈ X'))).Sublist U :=
                  List.filter_sublist.trans (((mem_powerset_iff Uo E).mp hE).trans List.erase_sublist)
                have hsub2 : ((insU U o E).filter (fun z => decide (z ∈ X'))).Sublist U :=
                  List.filter_sublist.trans ((mem_powerset_iff U _).mp (insU_mem_powerset U o E))
                apply sublist_ext_of_nodup hU hsub1 hsub2
                intro z
                simp only [List.mem_filter, decide_eq_true_eq, mem_insU_iff hoU hE]
                constructor
                · rintro ⟨hzE, hzX'⟩; exact ⟨Or.inr hzE, hzX'⟩
                · rintro ⟨rfl | hzE, hzX'⟩
                  · exact absurd hzX' ho_not_X'
                  · exact ⟨hzE, hzX'⟩
              rw [hfilt_eq]; exact h1
            · -- C_child disjoint from X'
              intro T hT hCT z hzT hzX'
              have hFT : F (insU U o T) = true := by simp only [C_child, C_fam, Bool.and_eq_true] at hCT; exact hCT.1.1
              have hnoA : ∀ w, w ∈ insU U o T → w ∉ A_el := by
                simp only [C_child, C_fam, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hCT
                exact fun w hw => hCT.2 w hw
              have hzIn : z ∈ insU U o T := (mem_insU_iff hoU hT z).mpr (Or.inr hzT)
              rcases List.mem_filter.mp hzX' with ⟨_, h⟩
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h
              rcases h with hzX | hzA
              · exact hv'.hF_disj (insU U o T) (insU_mem_powerset U o T) hFT z hzIn hzX
              · exact hnoA z hzIn hzA
            · -- C_child unrelated to calX_child
              intro T hT hCT E hE hcE
              cases hsub : subsetB T E with
              | false => rfl
              | true =>
                exfalso
                have hsub_ins := (subsetB_insU_iff hU hoU hT hE).mpr hsub
                have hFT : F (insU U o T) = true := by simp only [C_child, C_fam, Bool.and_eq_true] at hCT; exact hCT.1.1
                have hnoA : ∀ w, w ∈ insU U o T → w ∉ A_el := by
                  simp only [C_child, C_fam, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hCT
                  exact fun w hw => hCT.2 w hw
                have hB_contra : B_fam (insU U o E) = true → False := by
                  intro hBE
                  simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hBE
                  rcases hBE with ⟨⟨hFE, hE2⟩, ⟨e, heE, heA⟩⟩
                  have heU := (List.mem_filter.mp heA).1
                  have hFe := (List.mem_filter.mp heA).2
                  have hpe : [e] ∈ powerset U := (mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU)
                  have hste : strictSubB [e] (insU U o E) = true := (strict_sub_iff hU hpe (insU_mem_powerset U o E)).mpr
                    ⟨fun z hz => (List.mem_singleton.mp hz) ▸ heE, fun h => by rw [← h] at hE2; simp at hE2⟩
                  have hneTE : insU U o T ≠ insU U o E := fun h => hnoA e (h ▸ heE) heA
                  have hstT : strictSubB (insU U o T) (insU U o E) = true :=
                    (strict_sub_iff hU (insU_mem_powerset U o T) (insU_mem_powerset U o E)).mpr
                      ⟨(subsetB_eq_true _ _).mp hsub_ins, hneTE⟩
                  have heq := hLF [e] hpe (insU U o T) (insU_mem_powerset U o T) (insU U o E) (insU_mem_powerset U o E)
                    hFe hFT hFE hste hstT
                  exact hnoA e (heq ▸ List.mem_cons_self ..) heA
                unfold calX_child calX_base at hcE
                cases isSing with
                | true => simp only [↓reduceIte] at hcE; exact hB_contra hcE
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hcE
                  rcases hcE with hcX | hcB
                  · have hf := hv'.hF_unrel (insU U o T) (insU_mem_powerset U o T) hFT (insU U o E) (insU_mem_powerset U o E) hcX
                    rw [hsub_ins] at hf; cases hf
                  · exact hB_contra hcB
          have hIH := ih Uo (hU.erase o) hUo_len np hnp (C_child o) hC_LF hC_no0 hC_max X' (calX_child o) hvalid_o
          dsimp only at hIH
          simp only [hUo_pos, ↓reduceDIte] at hIH
          exact hIH
        -- Define key step parameters: a, xp = x + a, gbar = (1/n) ∑_{e ∈ A_el} gamma U F [e]
        let a := Q.mk' (A_el.length : Int) U.length hUpos
        let xp := x + a
        let r := 1 - xp
        let gbar := Q.divNat (sumQ A_el (fun e => gamma U F [e])) U.length hUpos
        have ha0 : (0 : Q) ≤ a := (Q.nonneg_iff _).mpr (by change (0 : Int) ≤ (A_el.length : Int); omega)
        have hxp_eq : xp ≈ Q.mk' (X'.length : Int) U.length hUpos := by
          show ((X.length : Int) * (U.length : Int) + (A_el.length : Int) * (U.length : Int)) * (U.length : Int) =
               (X'.length : Int) * ((U.length * U.length : Nat) : Int)
          rw [hX'_len, Int.natCast_add, ← Int.add_mul]
          simp only [Int.natCast_mul]; ac_rfl
        have hr_eq : r ≈ Q.mk' (O_el.length : Int) U.length hUpos := by
          have h1 : r ≈ 1 - Q.mk' (X'.length : Int) U.length hUpos := Q.sub_congr (Q.eq_refl 1) hxp_eq
          have h2 : 1 - Q.mk' (X'.length : Int) U.length hUpos ≈ Q.mk' (O_el.length : Int) U.length hUpos := by
            show (1 * (U.length : Int) - (X'.length : Int) * 1) * (U.length : Int) =
                 (O_el.length : Int) * ((1 * U.length : Nat) : Int)
            simp only [Nat.one_mul, Int.one_mul, Int.mul_one]
            have : (U.length : Int) - (X'.length : Int) = (O_el.length : Int) := by omega
            rw [this]
          exact Q.eq_trans h1 h2
        have hxp1 : xp ≤ 1 := by
          have hle : Q.mk' (X'.length : Int) U.length hUpos ≤ 1 := by
            show (X'.length : Int) * 1 ≤ 1 * (U.length : Int); omega
          exact Q.le_congr (Q.eq_symm hxp_eq) (Q.eq_refl 1) hle
        -- STEP A: Exact lubell additivity: lubell U F ≈ a + lubell U B_fam + (1/n) ∑_{o ∈ O_el} lubell (U.erase o) (C_child o)
        have hlub_add : lubell U F ≈ a + lubell U B_fam +
            Q.divNat (sumQ O_el (fun o => lubell (U.erase o) (C_child o))) U.length hUpos := by
          -- Partition (powerset U).filter F into singletons (size 1), B_fam, and C_fam.
          let F1 : List Nat → Bool := fun S => F S && decide (S.length = 1)
          have hF_split1 : lubell U F ≈ lubell U F1 + lubell U (fun S => F S && decide (2 ≤ S.length)) := by
            unfold lubell
            have h1 := Q.eq_symm (sumQ_filter_add ((powerset U).filter F) (fun S => decide (S.length = 1)) (fun S => lubellWeight U S))
            have hf1 : ((powerset U).filter F).filter (fun S => decide (S.length = 1)) = (powerset U).filter F1 := by
              rw [List.filter_filter]; congr 1; funext S; simp [F1, Bool.and_comm]
            have hf2 : ((powerset U).filter F).filter (fun S => !decide (S.length = 1)) =
                (powerset U).filter (fun S => F S && decide (2 ≤ S.length)) := by
              rw [List.filter_filter]
              -- Both filters agree on powerset U since F [] = false.
              have hgen : ∀ (L : List (List Nat)), (∀ S, S ∈ L → F S = true → S ≠ []) →
                  L.filter (fun S => !decide (S.length = 1) && F S) = L.filter (fun S => F S && decide (2 ≤ S.length)) := by
                intro L; induction L with
                | nil => intro _; rfl
                | cons S Ls ihL =>
                  intro hneS
                  have h1 : (!decide (S.length = 1) && F S) = (F S && decide (2 ≤ S.length)) := by
                    cases hFS : F S with
                    | false => simp
                    | true =>
                      have hne := hneS S (List.mem_cons_self ..) hFS
                      have hposS : 1 ≤ S.length := by cases S with | nil => exact absurd rfl hne | cons _ _ => simp
                      by_cases h1 : S.length = 1
                      · simp [h1]
                      · have h2 : 2 ≤ S.length := by omega
                        simp [h1, h2]
                  simp only [List.filter_cons, h1, ihL (fun T hT => hneS T (List.mem_cons_of_mem S hT))]
              exact hgen (powerset U) (fun S _ hFS hnil => by rw [hnil] at hFS; rw [hno0] at hFS; cases hFS)
            rw [hf1, hf2] at h1; exact h1
          have hF_split2 : lubell U (fun S => F S && decide (2 ≤ S.length)) ≈ lubell U B_fam + lubell U C_fam := by
            unfold lubell
            have h1 := Q.eq_symm (sumQ_filter_add ((powerset U).filter (fun S => F S && decide (2 ≤ S.length)))
              (fun S => S.any (fun z => decide (z ∈ A_el))) (fun S => lubellWeight U S))
            have hfB : ((powerset U).filter (fun S => F S && decide (2 ≤ S.length))).filter (fun S => S.any (fun z => decide (z ∈ A_el))) =
                (powerset U).filter B_fam := by
              rw [List.filter_filter]; congr 1; funext S; simp [B_fam, Bool.and_comm]
            have hfC : ((powerset U).filter (fun S => F S && decide (2 ≤ S.length))).filter (fun S => !(S.any (fun z => decide (z ∈ A_el)))) =
                (powerset U).filter C_fam := by
              rw [List.filter_filter]; congr 1; funext S; simp [C_fam, Bool.and_comm]
            rw [hfB, hfC] at h1; exact h1
          -- lubell U F1 ≈ a
          have hF1_eq : lubell U F1 ≈ a := by
            unfold lubell
            have hbij : sumQ ((powerset U).filter F1) (fun S => lubellWeight U S) ≈
                sumQ A_el (fun _ => Q.mk' 1 U.length hUpos) := by
              refine sumQ_bij ((nodup_powerset hU).filter F1) (powerset_nodup_elem hU hA_pow)
                (fun S => S.headD 0) (fun e => [e]) ?_ ?_ ?_ ?_ _ _ ?_
              · intro S hSf
                rcases List.mem_filter.mp hSf with ⟨hSp, hF1S⟩
                simp only [F1, Bool.and_eq_true, decide_eq_true_eq] at hF1S
                cases S with
                | nil => simp at hF1S
                | cons e tl => cases tl with | nil => exact List.mem_filter.mpr ⟨powerset_subset hSp e (List.mem_cons_self ..), hF1S.1⟩ | cons _ _ => simp only [List.length_cons] at hF1S; omega
              · intro e heA
                rcases List.mem_filter.mp heA with ⟨heU, hFe⟩
                exact List.mem_filter.mpr ⟨(mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU), by simp [F1, hFe]⟩
              · intro S hSf
                rcases List.mem_filter.mp hSf with ⟨_, hF1S⟩
                simp only [F1, Bool.and_eq_true, decide_eq_true_eq] at hF1S
                cases S with | nil => simp at hF1S | cons e tl => cases tl with | nil => rfl | cons _ _ => simp only [List.length_cons] at hF1S; omega
              · intro _ _; rfl
              · intro S hSf
                rcases List.mem_filter.mp hSf with ⟨hSp, hF1S⟩
                simp only [F1, Bool.and_eq_true, decide_eq_true_eq] at hF1S
                rw [lubellWeight_eq_mk hSp]
                have hch1 : choose U.length 1 = U.length := by
                  have hst := choose_step (n := U.length) (k := 1) (Nat.le_refl 1) hUpos
                  simp only [Nat.one_mul, Nat.sub_self, choose_zero, Nat.mul_one] at hst; exact hst
                show (1 : Int) * (U.length : Int) = 1 * (choose U.length S.length : Int); rw [hF1S.2, hch1]
            have hconst : sumQ A_el (fun _ => Q.mk' 1 U.length hUpos) ≈ a := by
              refine Q.eq_trans (sumQ_const A_el _) ?_
              show ((A_el.length : Int) * 1) * (U.length : Int) = (A_el.length : Int) * ((1 * U.length : Nat) : Int); simp
            exact Q.eq_trans hbij hconst
          -- lubell U C_fam ≈ (1/n) ∑_{o ∈ O_el} lubell (U.erase o) (C_child o)
          have hC_eq : lubell U C_fam ≈ Q.divNat (sumQ O_el (fun o => lubell (U.erase o) (C_child o))) U.length hUpos := by
            -- Every S ∈ C_fam has S ⊆ O_el and S ≠ [].
            have hC_sub_O : ∀ S, S ∈ powerset U → C_fam S = true → ∀ z, z ∈ S → z ∈ O_el := by
              intro S hS hCS z hzS
              simp only [C_fam, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hCS
              refine List.mem_filter.mpr ⟨powerset_subset hS z hzS, ?_⟩
              have hznotX := hv'.hF_disj S hS hCS.1.1 z hzS
              have hznotA : z ∉ A_el := hCS.2 z hzS
              simp [hznotX, hznotA]
            -- Step 1: Rewrite each lubellWeight U S for S ∈ C_fam as ∑_{o ∈ O_el} (if o ∈ S then (1/n) w(S\o) else 0)
            have hterm : ∀ S, S ∈ (powerset U).filter C_fam →
                lubellWeight U S ≈ sumQ O_el (fun o => if o ∈ S then Q.divNat (lubellWeight (U.erase o) (S.erase o)) U.length hUpos else 0) := by
              intro S hSf
              rcases List.mem_filter.mp hSf with ⟨hSp, hCS⟩
              have hSne : S ≠ [] := by
                simp only [C_fam, Bool.and_eq_true, decide_eq_true_eq] at hCS
                intro h; rw [h] at hCS; simp at hCS
              have hS_perm : S.Perm (O_el.filter (fun o => decide (o ∈ S))) := by
                rw [perm_ext_iff_of_nodup' (powerset_nodup_elem hU hSp) ((powerset_nodup_elem hU hO_pow).filter _)]
                intro z; simp only [List.mem_filter, decide_eq_true_eq]
                exact ⟨fun hz => ⟨hC_sub_O S hSp hCS z hz, hz⟩, fun h => h.2⟩
              exact Q.eq_trans (Q.eq_symm (sum_lubellWeight_erase hU hUpos hSp hSne))
                (Q.eq_trans (sumQ_perm hS_perm _)
                  (Q.eq_trans (sumQ_filter_eq_if O_el (fun o => decide (o ∈ S)) _)
                    (sumQ_congr (fun o _ => by by_cases h : o ∈ S <;> simp [h] <;> exact Q.eq_refl _))))
            -- Step 2: Swap sums over S ∈ C_fam and o ∈ O_el, and biject {S ∈ C_fam : o ∈ S} with (powerset (U.erase o)).filter (C_child o).
            have hswap := sumQ_swap ((powerset U).filter C_fam) O_el
              (fun S o => if o ∈ S then Q.divNat (lubellWeight (U.erase o) (S.erase o)) U.length hUpos else 0)
            have hinner : ∀ o, o ∈ O_el →
                sumQ ((powerset U).filter C_fam) (fun S => if o ∈ S then Q.divNat (lubellWeight (U.erase o) (S.erase o)) U.length hUpos else 0) ≈
                Q.divNat (lubell (U.erase o) (C_child o)) U.length hUpos := by
              intro o hoO
              have hoU := (List.mem_filter.mp hoO).1
              have hfilt : sumQ ((powerset U).filter C_fam) (fun S => if o ∈ S then Q.divNat (lubellWeight (U.erase o) (S.erase o)) U.length hUpos else 0) ≈
                  sumQ (((powerset U).filter C_fam).filter (fun S => decide (o ∈ S)))
                    (fun S => Q.divNat (lubellWeight (U.erase o) (S.erase o)) U.length hUpos) :=
                Q.eq_trans (sumQ_congr (fun S _ => by by_cases h : o ∈ S <;> simp [h] <;> exact Q.eq_refl _))
                  (Q.eq_symm (sumQ_filter_eq_if ((powerset U).filter C_fam) (fun S => decide (o ∈ S))
                    (fun S => Q.divNat (lubellWeight (U.erase o) (S.erase o)) U.length hUpos)))
              have hbij : sumQ (((powerset U).filter C_fam).filter (fun S => decide (o ∈ S)))
                  (fun S => Q.divNat (lubellWeight (U.erase o) (S.erase o)) U.length hUpos) ≈
                  sumQ ((powerset (U.erase o)).filter (C_child o))
                  (fun T => Q.divNat (lubellWeight (U.erase o) T) U.length hUpos) := by
                refine sumQ_bij (((nodup_powerset hU).filter C_fam).filter _)
                  ((nodup_powerset (hU.erase o)).filter (C_child o))
                  (fun S => S.erase o) (insU U o) ?_ ?_ ?_ ?_ _ _ (fun _ _ => Q.eq_refl _)
                · intro S hSf
                  rcases List.mem_filter.mp hSf with ⟨hS1, hoS⟩
                  rcases List.mem_filter.mp hS1 with ⟨hSp, hCS⟩
                  simp only [decide_eq_true_eq] at hoS
                  exact List.mem_filter.mpr ⟨erase_mem_powerset hU hSp o, by unfold C_child; rw [insU_erase hU hoU hSp hoS]; exact hCS⟩
                · intro T hTf
                  rcases List.mem_filter.mp hTf with ⟨hTp, hCT⟩
                  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨insU_mem_powerset U o T, hCT⟩,
                    decide_eq_true_eq.mpr ((mem_insU_iff hoU hTp o).mpr (Or.inl rfl))⟩
                · intro S hSf
                  rcases List.mem_filter.mp hSf with ⟨hS1, hoS⟩
                  rcases List.mem_filter.mp hS1 with ⟨hSp, _⟩
                  exact insU_erase hU hoU hSp (decide_eq_true_eq.mp hoS)
                · intro T hTf
                  exact erase_insU hU hoU (List.mem_filter.mp hTf).1
              have hpull : sumQ ((powerset (U.erase o)).filter (C_child o))
                  (fun T => Q.divNat (lubellWeight (U.erase o) T) U.length hUpos) ≈
                  Q.divNat (lubell (U.erase o) (C_child o)) U.length hUpos :=
                Q.eq_trans (sumQ_congr (fun T _ => Q.divNat_eq_mul_inv (lubellWeight (U.erase o) T) U.length hUpos))
                  (Q.eq_trans (sumQ_mul_right _ _ (Q.mk' 1 U.length hUpos))
                    (Q.eq_symm (Q.divNat_eq_mul_inv (lubell (U.erase o) (C_child o)) U.length hUpos)))
              exact Q.eq_trans hfilt (Q.eq_trans hbij hpull)
            have hpullO : sumQ O_el (fun o => Q.divNat (lubell (U.erase o) (C_child o)) U.length hUpos) ≈
                Q.divNat (sumQ O_el (fun o => lubell (U.erase o) (C_child o))) U.length hUpos :=
              Q.eq_trans (sumQ_congr (fun o _ => Q.divNat_eq_mul_inv (lubell (U.erase o) (C_child o)) U.length hUpos))
                (Q.eq_trans (sumQ_mul_right O_el (fun o => lubell (U.erase o) (C_child o)) (Q.mk' 1 U.length hUpos))
                  (Q.eq_symm (Q.divNat_eq_mul_inv _ U.length hUpos)))
            exact Q.eq_trans (sumQ_congr hterm) (Q.eq_trans hswap (Q.eq_trans (sumQ_congr hinner) hpullO))
          exact Q.eq_trans hF_split1 (Q.eq_trans (Q.add_congr hF1_eq (Q.eq_trans hF_split2 (Q.add_congr (Q.eq_refl _) hC_eq)))
            (Q.eq_symm (Q.add_assoc a (lubell U B_fam) _)))
        -- STEP B: Exact dFunc additivity: dFunc U F ≈ (1/n) ∑_{e ∈ A_el} γ_e(1 - γ_e) + (1/n) ∑_{o ∈ O_el} dFunc (U.erase o) (C_child o)
        have hdFunc_add : dFunc U F ≈
            Q.divNat (sumQ A_el (fun e => gamma U F [e] * (1 - gamma U F [e]))) U.length hUpos +
            Q.divNat (sumQ O_el (fun o => dFunc (U.erase o) (C_child o))) U.length hUpos := by
          -- No B ∈ B_fam has a strict superset in F (by Λ-freeness), and every strict superset of S ∈ C_fam lies in C_fam.
          have hB_no_sup : ∀ B, B ∈ powerset U → B_fam B = true → hasStrictSup U F B = false := by
            intro B hB hBF
            cases hs : hasStrictSup U F B with
            | false => rfl
            | true =>
              exfalso
              unfold hasStrictSup at hs
              rcases List.any_eq_true.mp hs with ⟨T, hTf, hstBT⟩
              rcases List.mem_filter.mp hTf with ⟨hTp, hFT⟩
              simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hBF
              rcases hBF with ⟨⟨hFB, hB2⟩, ⟨e, heB, heA⟩⟩
              have heU := (List.mem_filter.mp heA).1
              have hFe := (List.mem_filter.mp heA).2
              have hpe : [e] ∈ powerset U := (mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU)
              have heT : e ∈ T := ((strict_sub_iff hU hB hTp).mp hstBT).1 e heB
              have hst_eT : strictSubB [e] T = true := (strict_sub_iff hU hpe hTp).mpr
                ⟨fun z hz => (List.mem_singleton.mp hz) ▸ heT, fun h => by
                  have hlt := ((strict_sub_iff hU hB hTp).mp hstBT)
                  have hBlen : B.length < T.length := by unfold strictSubB at hstBT; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstBT; exact hstBT.2
                  rw [← h] at hBlen; simp only [List.length_singleton] at hBlen; omega⟩
              have heq := hLF [e] hpe B hB T hTp hFe hFB hFT hst_eT hstBT
              rw [← heq] at hB2; simp at hB2
          have hC_sup_in_C : ∀ S, S ∈ powerset U → C_fam S = true →
              ∀ T, T ∈ powerset U → strictSubB S T = true → F T = C_fam T := by
            intro S hS hCS T hT hst
            cases hFT : F T with
            | false => simp [C_fam, hFT]
            | true =>
              have hSge2 : 2 ≤ S.length := by simp only [C_fam, Bool.and_eq_true, decide_eq_true_eq] at hCS; exact hCS.1.2
              have hSltT : S.length < T.length := by unfold strictSubB at hst; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst; exact hst.2
              have hTge2 : 2 ≤ T.length := by omega
              have hT_noA : T.any (fun z => decide (z ∈ A_el)) = false := by
                cases ha : T.any (fun z => decide (z ∈ A_el)) with
                | false => rfl
                | true =>
                  exfalso
                  rcases List.any_eq_true.mp ha with ⟨e, heT, heA⟩
                  simp only [decide_eq_true_eq] at heA
                  have heU := (List.mem_filter.mp heA).1
                  have hFe := (List.mem_filter.mp heA).2
                  have hpe : [e] ∈ powerset U := (mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU)
                  have hsteT : strictSubB [e] T = true := (strict_sub_iff hU hpe hT).mpr
                    ⟨fun z hz => (List.mem_singleton.mp hz) ▸ heT, fun h => by rw [← h] at hTge2; simp at hTge2⟩
                  have hFS : F S = true := by simp only [C_fam, Bool.and_eq_true] at hCS; exact hCS.1.1
                  have heq := hLF [e] hpe S hS T hT hFe hFS hFT hsteT hst
                  rw [← heq] at hSge2; simp at hSge2
              simp [C_fam, hFT, hTge2, hT_noA]
          -- Partition (powerset U).filter (fun S => F S && hasStrictSup U F S) into size 1 and size ≥ 2 (which must be in C_fam)
          unfold dFunc
          have hsplit := Q.eq_symm (sumQ_filter_add ((powerset U).filter (fun S => F S && hasStrictSup U F S))
            (fun S => decide (S.length = 1)) (fun S => lubellWeight U S * (gamma U F S * (1 - gamma U F S))))
          -- Part 1: size 1 elements contribute (1/n) ∑_{e ∈ A_el} γ_e (1 - γ_e) (for e ∈ A_el with no strict sup, γ_e = 0)
          have hP1 : sumQ (((powerset U).filter (fun S => F S && hasStrictSup U F S)).filter (fun S => decide (S.length = 1)))
              (fun S => lubellWeight U S * (gamma U F S * (1 - gamma U F S))) ≈
              Q.divNat (sumQ A_el (fun e => gamma U F [e] * (1 - gamma U F [e]))) U.length hUpos := by
            have hA_term : ∀ e, e ∈ A_el →
                (if hasStrictSup U F [e] then Q.mk' 1 U.length hUpos * (gamma U F [e] * (1 - gamma U F [e])) else 0) ≈
                Q.mk' 1 U.length hUpos * (gamma U F [e] * (1 - gamma U F [e])) := by
              intro e _
              cases hs : hasStrictSup U F [e] with
              | true => exact Q.eq_refl _
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                -- No strict superset of [e] in F → gamma U F [e] ≈ 0.
                have hg0 : gamma U F [e] ≈ 0 := by
                  unfold gamma
                  have hf_nil : (powerset U).filter (fun T => F T && strictSubB [e] T) = [] := by
                    rw [filter_eq_nil_iff']
                    intro T hTp
                    cases hFT : F T with
                    | false => simp
                    | true =>
                      cases hst : strictSubB [e] T with
                      | false => simp
                      | true =>
                        exfalso
                        have ht : hasStrictSup U F [e] = true :=
                          List.any_eq_true.mpr ⟨T, List.mem_filter.mpr ⟨hTp, hFT⟩, hst⟩
                        rw [ht] at hs; cases hs
                  rw [hf_nil]
                  have hz : sumQ (perms (U.filter (fun x => !(x ∈ [e]))))
                      (fun π2 => if ([] : List (List Nat)).any (fun T => onChain ([e] ++ π2) T) then (1 : Q) else 0) ≈ 0 :=
                    sumQ_zero _
                  exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _) (Q.eq_trans (Q.mul_congr hz (Q.eq_refl _)) (Q.zero_mul _))
                exact Q.eq_symm (Q.eq_trans (Q.mul_congr (Q.eq_refl _)
                  (Q.eq_trans (Q.mul_congr hg0 (Q.eq_refl _)) (Q.zero_mul _))) (Q.mul_zero _))
            have hbij : sumQ (((powerset U).filter (fun S => F S && hasStrictSup U F S)).filter (fun S => decide (S.length = 1)))
                (fun S => lubellWeight U S * (gamma U F S * (1 - gamma U F S))) ≈
                sumQ (A_el.filter (fun e => hasStrictSup U F [e]))
                  (fun e => Q.mk' 1 U.length hUpos * (gamma U F [e] * (1 - gamma U F [e]))) := by
              refine sumQ_bij (((nodup_powerset hU).filter _).filter _) ((powerset_nodup_elem hU hA_pow).filter _)
                (fun S => S.headD 0) (fun e => [e]) ?_ ?_ ?_ ?_ _ _ ?_
              · intro S hSf
                rcases List.mem_filter.mp hSf with ⟨hS1, hlen1⟩
                rcases List.mem_filter.mp hS1 with ⟨hSp, hFSs⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hFSs hlen1
                cases S with | nil => simp at hlen1 | cons e tl =>
                  cases tl with
                  | nil => exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨powerset_subset hSp e (List.mem_cons_self ..), hFSs.1⟩, hFSs.2⟩
                  | cons _ _ => simp only [List.length_cons] at hlen1; omega
              · intro e hef
                rcases List.mem_filter.mp hef with ⟨heA, hsup⟩
                rcases List.mem_filter.mp heA with ⟨heU, hFe⟩
                exact List.mem_filter.mpr ⟨List.mem_filter.mpr
                  ⟨(mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU), by simp [hFe, hsup]⟩, rfl⟩
              · intro S hSf
                have hlen1 := decide_eq_true_eq.mp (List.mem_filter.mp hSf).2
                cases S with | nil => simp at hlen1 | cons e tl => cases tl with | nil => rfl | cons _ _ => simp only [List.length_cons] at hlen1; omega
              · intro _ _; rfl
              · intro S hSf
                rcases List.mem_filter.mp hSf with ⟨hS1, hlen1⟩
                have hSp := (List.mem_filter.mp hS1).1
                have hl1 := decide_eq_true_eq.mp hlen1
                cases S with | nil => simp at hl1 | cons e tl =>
                  cases tl with
                  | cons _ _ => simp only [List.length_cons] at hl1; omega
                  | nil =>
                    rw [lubellWeight_eq_mk hSp]
                    have hch1 : choose U.length 1 = U.length := by
                      have hst := choose_step (n := U.length) (k := 1) (Nat.le_refl 1) hUpos
                      simp only [Nat.one_mul, Nat.sub_self, choose_zero, Nat.mul_one] at hst; exact hst
                    have hw : Q.mk' 1 (choose U.length ([e] : List Nat).length) (choose_pos (powerset_length_le hSp)) ≈
                        Q.mk' 1 U.length hUpos := by
                      show (1 : Int) * (U.length : Int) = 1 * (choose U.length 1 : Int); rw [hch1]
                    exact Q.mul_congr hw (Q.eq_refl _)
            have hpull : sumQ A_el (fun e => Q.mk' 1 U.length hUpos * (gamma U F [e] * (1 - gamma U F [e]))) ≈
                Q.divNat (sumQ A_el (fun e => gamma U F [e] * (1 - gamma U F [e]))) U.length hUpos :=
              Q.eq_trans (sumQ_mul_left A_el (Q.mk' 1 U.length hUpos) _)
                (Q.eq_trans (Q.mul_comm _ _) (Q.eq_symm (Q.divNat_eq_mul_inv _ U.length hUpos)))
            exact Q.eq_trans hbij (Q.eq_trans (sumQ_filter_eq_if A_el _ _) (Q.eq_trans (sumQ_congr hA_term) hpull))
          -- Part 2: size ≥ 2 elements with strict sup are exactly C_fam elements with strict sup.
          have hP2 : sumQ (((powerset U).filter (fun S => F S && hasStrictSup U F S)).filter (fun S => !decide (S.length = 1)))
              (fun S => lubellWeight U S * (gamma U F S * (1 - gamma U F S))) ≈
              Q.divNat (sumQ O_el (fun o => dFunc (U.erase o) (C_child o))) U.length hUpos := by
            have hfilt_C : ((powerset U).filter (fun S => F S && hasStrictSup U F S)).filter (fun S => !decide (S.length = 1)) =
                (powerset U).filter (fun S => C_fam S && hasStrictSup U F S) := by
              rw [List.filter_filter]
              have hgen : ∀ (L : List (List Nat)), (∀ S, S ∈ L → S ∈ powerset U) →
                  L.filter (fun S => !decide (S.length = 1) && (F S && hasStrictSup U F S)) =
                  L.filter (fun S => C_fam S && hasStrictSup U F S) := by
                intro L; induction L with
                | nil => intro _; rfl
                | cons S Ls ihL =>
                  intro hLp
                  have hSp := hLp S (List.mem_cons_self ..)
                  have heqb : (!decide (S.length = 1) && (F S && hasStrictSup U F S)) = (C_fam S && hasStrictSup U F S) := by
                    cases hFS : F S with
                    | false => simp [C_fam, hFS]
                    | true =>
                      have hne : S ≠ [] := fun h => by rw [h] at hFS; rw [hno0] at hFS; cases hFS
                      have hposS : 1 ≤ S.length := by cases S with | nil => exact absurd rfl hne | cons _ _ => simp
                      by_cases h1 : S.length = 1
                      · simp [C_fam, h1]
                      · have h2 : 2 ≤ S.length := by omega
                        cases hA : S.any (fun z => decide (z ∈ A_el)) with
                        | false => simp [C_fam, hFS, h1, h2, hA]
                        | true =>
                          have hBF : B_fam S = true := by simp [B_fam, hFS, h2, hA]
                          have hns := hB_no_sup S hSp hBF
                          simp [C_fam, hns]
                  simp only [List.filter_cons, heqb, ihL (fun T hT => hLp T (List.mem_cons_of_mem S hT))]
              exact hgen (powerset U) (fun _ h => h)
            rw [hfilt_C]
            have hC_sub_O : ∀ S, S ∈ powerset U → C_fam S = true → ∀ z, z ∈ S → z ∈ O_el := by
              intro S hS hCS z hzS
              simp only [C_fam, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hCS
              refine List.mem_filter.mpr ⟨powerset_subset hS z hzS, ?_⟩
              have hznotX := hv'.hF_disj S hS hCS.1.1 z hzS
              have hznotA : z ∉ A_el := hCS.2 z hzS
              simp [hznotX, hznotA]
            have hterm : ∀ S, S ∈ (powerset U).filter (fun S => C_fam S && hasStrictSup U F S) →
                lubellWeight U S * (gamma U F S * (1 - gamma U F S)) ≈
                sumQ O_el (fun o => if o ∈ S then
                  Q.divNat (lubellWeight (U.erase o) (S.erase o) * (gamma U F S * (1 - gamma U F S))) U.length hUpos else 0) := by
              intro S hSf
              rcases List.mem_filter.mp hSf with ⟨hSp, hCSs⟩
              simp only [Bool.and_eq_true] at hCSs
              have hSne : S ≠ [] := by
                simp only [C_fam, Bool.and_eq_true, decide_eq_true_eq] at hCSs
                intro h; rw [h] at hCSs; simp at hCSs
              have hS_perm : S.Perm (O_el.filter (fun o => decide (o ∈ S))) := by
                rw [perm_ext_iff_of_nodup' (powerset_nodup_elem hU hSp) ((powerset_nodup_elem hU hO_pow).filter _)]
                intro z; simp only [List.mem_filter, decide_eq_true_eq]
                exact ⟨fun hz => ⟨hC_sub_O S hSp hCSs.1 z hz, hz⟩, fun h => h.2⟩
              have hmul := Q.mul_congr (Q.eq_symm (sum_lubellWeight_erase hU hUpos hSp hSne)) (Q.eq_refl (gamma U F S * (1 - gamma U F S)))
              have hdist := Q.eq_symm (sumQ_mul_right S (fun o => Q.divNat (lubellWeight (U.erase o) (S.erase o)) U.length hUpos)
                (gamma U F S * (1 - gamma U F S)))
              have hrepack : ∀ o, o ∈ S →
                  Q.divNat (lubellWeight (U.erase o) (S.erase o)) U.length hUpos * (gamma U F S * (1 - gamma U F S)) ≈
                  Q.divNat (lubellWeight (U.erase o) (S.erase o) * (gamma U F S * (1 - gamma U F S))) U.length hUpos := by
                intro o _
                exact Q.eq_trans (Q.mul_congr (Q.divNat_eq_mul_inv _ U.length hUpos) (Q.eq_refl _))
                  (Q.eq_trans (Q.mul_assoc _ (Q.mk' 1 U.length hUpos) _)
                  (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_comm (Q.mk' 1 U.length hUpos) _))
                  (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ (Q.mk' 1 U.length hUpos)))
                    (Q.eq_symm (Q.divNat_eq_mul_inv _ U.length hUpos)))))
              exact Q.eq_trans hmul (Q.eq_trans hdist (Q.eq_trans (sumQ_congr hrepack)
                (Q.eq_trans (sumQ_perm hS_perm _)
                  (Q.eq_trans (sumQ_filter_eq_if O_el (fun o => decide (o ∈ S)) _)
                    (sumQ_congr (fun o _ => by by_cases h : o ∈ S <;> simp [h] <;> exact Q.eq_refl _))))))
            have hswap := sumQ_swap ((powerset U).filter (fun S => C_fam S && hasStrictSup U F S)) O_el
              (fun S o => if o ∈ S then Q.divNat (lubellWeight (U.erase o) (S.erase o) * (gamma U F S * (1 - gamma U F S))) U.length hUpos else 0)
            have hinner : ∀ o, o ∈ O_el →
                sumQ ((powerset U).filter (fun S => C_fam S && hasStrictSup U F S))
                  (fun S => if o ∈ S then Q.divNat (lubellWeight (U.erase o) (S.erase o) * (gamma U F S * (1 - gamma U F S))) U.length hUpos else 0) ≈
                Q.divNat (dFunc (U.erase o) (C_child o)) U.length hUpos := by
              intro o hoO
              have hoU := (List.mem_filter.mp hoO).1
              have hfilt : sumQ ((powerset U).filter (fun S => C_fam S && hasStrictSup U F S))
                    (fun S => if o ∈ S then Q.divNat (lubellWeight (U.erase o) (S.erase o) * (gamma U F S * (1 - gamma U F S))) U.length hUpos else 0) ≈
                  sumQ (((powerset U).filter (fun S => C_fam S && hasStrictSup U F S)).filter (fun S => decide (o ∈ S)))
                    (fun S => Q.divNat (lubellWeight (U.erase o) (S.erase o) * (gamma U F S * (1 - gamma U F S))) U.length hUpos) :=
                Q.eq_trans (sumQ_congr (fun S _ => by by_cases h : o ∈ S <;> simp [h] <;> exact Q.eq_refl _))
                  (Q.eq_symm (sumQ_filter_eq_if ((powerset U).filter (fun S => C_fam S && hasStrictSup U F S))
                    (fun S => decide (o ∈ S)) _))
              -- Exact equivalence: for S ∈ C_fam with o ∈ S, hasStrictSup U F S = hasStrictSup (U.erase o) (C_child o) (S.erase o).
              have hsup_child : ∀ S, S ∈ powerset U → C_fam S = true → o ∈ S →
                  hasStrictSup U F S = hasStrictSup (U.erase o) (C_child o) (S.erase o) := by
                intro S hSp hCS hoS
                apply Bool.eq_iff_iff.mpr
                unfold hasStrictSup
                simp only [List.any_eq_true, List.mem_filter]
                constructor
                · rintro ⟨T, ⟨hTp, hFT⟩, hst⟩
                  have hoT : o ∈ T := ((strict_sub_iff hU hSp hTp).mp hst).1 o hoS
                  have hCT : C_fam T = true := by rw [← hC_sup_in_C S hSp hCS T hTp hst]; exact hFT
                  refine ⟨T.erase o, ⟨erase_mem_powerset hU hTp o, ?_⟩, ?_⟩
                  · unfold C_child; rw [insU_erase hU hoU hTp hoT]; exact hCT
                  · rw [← strictSubB_insU_iff hU hoU (erase_mem_powerset hU hSp o) (erase_mem_powerset hU hTp o),
                        insU_erase hU hoU hSp hoS, insU_erase hU hoU hTp hoT]; exact hst
                · rintro ⟨T', ⟨hT'p, hCT'⟩, hst'⟩
                  let T := insU U o T'
                  have hTp := insU_mem_powerset U o T'
                  have hst : strictSubB S T = true := by
                    have := (strictSubB_insU_iff hU hoU (erase_mem_powerset hU hSp o) hT'p).mpr hst'
                    rw [insU_erase hU hoU hSp hoS] at this; exact this
                  have hFT : F T = true := by rw [hC_sup_in_C S hSp hCS T hTp hst]; exact hCT'
                  exact ⟨T, ⟨hTp, hFT⟩, hst⟩
              have hbij : sumQ (((powerset U).filter (fun S => C_fam S && hasStrictSup U F S)).filter (fun S => decide (o ∈ S)))
                  (fun S => Q.divNat (lubellWeight (U.erase o) (S.erase o) * (gamma U F S * (1 - gamma U F S))) U.length hUpos) ≈
                  sumQ ((powerset (U.erase o)).filter (fun T => C_child o T && hasStrictSup (U.erase o) (C_child o) T))
                  (fun T => Q.divNat (lubellWeight (U.erase o) T * (gamma (U.erase o) (C_child o) T * (1 - gamma (U.erase o) (C_child o) T))) U.length hUpos) := by
                refine sumQ_bij (((nodup_powerset hU).filter _).filter _)
                  ((nodup_powerset (hU.erase o)).filter _)
                  (fun S => S.erase o) (insU U o) ?_ ?_ ?_ ?_ _ _ ?_
                · intro S hSf
                  rcases List.mem_filter.mp hSf with ⟨hS1, hoS⟩
                  rcases List.mem_filter.mp hS1 with ⟨hSp, hCSs⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCSs hoS
                  refine List.mem_filter.mpr ⟨erase_mem_powerset hU hSp o, ?_⟩
                  simp only [Bool.and_eq_true]
                  exact ⟨by unfold C_child; rw [insU_erase hU hoU hSp hoS]; exact hCSs.1,
                         by rw [← hsup_child S hSp hCSs.1 hoS]; exact hCSs.2⟩
                · intro T hTf
                  rcases List.mem_filter.mp hTf with ⟨hTp, hCTs⟩
                  simp only [Bool.and_eq_true] at hCTs
                  have hoIn : o ∈ insU U o T := (mem_insU_iff hoU hTp o).mpr (Or.inl rfl)
                  have hsup_in : hasStrictSup U F (insU U o T) = true := by
                    rw [hsup_child (insU U o T) (insU_mem_powerset U o T) hCTs.1 hoIn, erase_insU hU hoU hTp]
                    exact hCTs.2
                  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨insU_mem_powerset U o T, Bool.and_eq_true_iff.mpr ⟨hCTs.1, hsup_in⟩⟩,
                    decide_eq_true_eq.mpr hoIn⟩
                · intro S hSf
                  rcases List.mem_filter.mp hSf with ⟨hS1, hoS⟩
                  exact insU_erase hU hoU (List.mem_filter.mp hS1).1 (decide_eq_true_eq.mp hoS)
                · intro T hTf
                  exact erase_insU hU hoU (List.mem_filter.mp hTf).1
                · intro S hSf
                  rcases List.mem_filter.mp hSf with ⟨hS1, hoS⟩
                  rcases List.mem_filter.mp hS1 with ⟨hSp, hCSs⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCSs hoS
                  have hge := Q.eq_symm (gamma_erase_eq hU hoU hSp hoS (hC_sup_in_C S hSp hCSs.1))
                  exact Q_divNat_congr hUpos hUpos
                    (Q.mul_congr (Q.eq_refl _) (Q.mul_congr hge (Q.sub_congr (Q.eq_refl 1) hge))) rfl
              have hpull : sumQ ((powerset (U.erase o)).filter (fun T => C_child o T && hasStrictSup (U.erase o) (C_child o) T))
                  (fun T => Q.divNat (lubellWeight (U.erase o) T * (gamma (U.erase o) (C_child o) T * (1 - gamma (U.erase o) (C_child o) T))) U.length hUpos) ≈
                  Q.divNat (dFunc (U.erase o) (C_child o)) U.length hUpos :=
                Q.eq_trans (sumQ_congr (fun T _ => Q.divNat_eq_mul_inv _ U.length hUpos))
                  (Q.eq_trans (sumQ_mul_right _ _ (Q.mk' 1 U.length hUpos))
                    (Q.eq_symm (Q.divNat_eq_mul_inv (dFunc (U.erase o) (C_child o)) U.length hUpos)))
              exact Q.eq_trans hfilt (Q.eq_trans hbij hpull)
            have hpullO : sumQ O_el (fun o => Q.divNat (dFunc (U.erase o) (C_child o)) U.length hUpos) ≈
                Q.divNat (sumQ O_el (fun o => dFunc (U.erase o) (C_child o))) U.length hUpos :=
              Q.eq_trans (sumQ_congr (fun o _ => Q.divNat_eq_mul_inv (dFunc (U.erase o) (C_child o)) U.length hUpos))
                (Q.eq_trans (sumQ_mul_right O_el (fun o => dFunc (U.erase o) (C_child o)) (Q.mk' 1 U.length hUpos))
                  (Q.eq_symm (Q.divNat_eq_mul_inv _ U.length hUpos)))
            exact Q.eq_trans (sumQ_congr hterm) (Q.eq_trans hswap (Q.eq_trans (sumQ_congr hinner) hpullO))
          exact Q.eq_trans hsplit (Q.add_congr hP1 hP2)
        -- STEP C: Exact two-element decomposition for γ_e (e ∈ A_el) and h_d (d ∈ X, no-singleton case).
        -- Helper: for ANY e ∈ A_el, hitting B_fam on a chain (e :: o :: τ) equals hitting calX_child o on (e :: τ).
        have hhit_child_e : ∀ e, e ∈ A_el → ∀ o, o ∈ O_el → ∀ τ, τ ∈ perms ((U.erase o).erase e) →
            hitsChain U B_fam (e :: o :: τ) = hitsChain (U.erase o) (calX_child o) (e :: τ) := by
          intro e heA o hoO τ hτ
          have heU := (List.mem_filter.mp heA).1
          have hoU := (List.mem_filter.mp hoO).1
          have heo : e ≠ o := by
            have := (List.mem_filter.mp hoO).2
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
            exact fun h => this.2 (h ▸ heA)
          have hτp : τ.Perm ((U.erase o).erase e) := (mem_perms_iff _ _).mp hτ
          have he_in_Uo : e ∈ U.erase o := (mem_erase_of_ne' heo).mpr heU
          have hπo : (e :: τ) ∈ perms (U.erase o) :=
            (mem_perms_iff _ _).mpr ((List.Perm.cons e hτp).trans (perm_cons_erase' he_in_Uo).symm)
          have hπ_full : (o :: e :: τ) ∈ perms U :=
            (mem_perms_iff _ _).mpr ((List.Perm.cons o ((mem_perms_iff _ _).mp hπo)).trans (perm_cons_erase' hoU).symm)
          apply Bool.eq_iff_iff.mpr
          unfold hitsChain
          simp only [List.any_eq_true, List.mem_filter]
          constructor
          · rintro ⟨B, ⟨hBp, hBF⟩, hon⟩
            have hB2 : 2 ≤ B.length := by simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq] at hBF; exact hBF.1.2
            have hon_sw : onChain (o :: e :: τ) B = true := by
              have := onChain_swap12 (π := e :: o :: τ) hB2; unfold swap12 at this; rw [this]; exact hon
            have hneB : B ≠ [] := fun h => by rw [h] at hB2; simp at hB2
            rcases (onChain_cons_iff hU hπ_full hBp hneB).mp hon_sw with ⟨hoB, hon'⟩
            have hBp' := erase_mem_powerset hU hBp o
            have hcb : calX_child o (B.erase o) = true := by
              unfold calX_child calX_base; rw [insU_erase hU hoU hBp hoB]
              cases isSing <;> simp [hBF]
            exact ⟨B.erase o, ⟨hBp', hcb⟩, hon'⟩
          · rintro ⟨E', ⟨hE'p, hcb⟩, hon'⟩
            let E := insU U o E'
            have hEp := insU_mem_powerset U o E'
            have hon_full : onChain (o :: e :: τ) E = true := by
              rw [onChain_cons_insU hU hoU hπo hE'p]; exact hon'
            -- Show e ∈ E (since E' ≠ [] and e is first element of e :: τ)
            have hE'ne : E' ≠ [] := by
              intro hnil; subst hnil
              have h1 := hbase_inter_X' E hEp hcb
              have hEeq : E = [o] := by
                apply powerset_ext hU hEp ((mem_powerset_iff U [o]).mpr (List.singleton_sublist.mpr hoU))
                intro z; rw [mem_insU_iff hoU ((mem_powerset_iff _ []).mpr (List.nil_sublist _)) z]; simp
              have ho_not_X' : o ∉ X' := by
                have := (List.mem_filter.mp hoO).2
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
                intro hm; rcases List.mem_filter.mp hm with ⟨_, h⟩
                simp only [Bool.or_eq_true, decide_eq_true_eq] at h
                rcases h with h1 | h2; exact this.1 h1; exact this.2 h2
              rw [hEeq] at h1; simp [ho_not_X'] at h1
            have heE' : e ∈ E' := ((onChain_cons_iff (hU.erase o) hπo hE'p hE'ne).mp hon').1
            have heE : e ∈ E := (mem_insU_iff hoU hE'p e).mpr (Or.inr heE')
            -- Therefore E cannot be in calX' (since calX' is disjoint from A_el), so E MUST be in B_fam.
            have hBE : B_fam E = true := by
              unfold calX_child calX_base at hcb
              cases isSing with
              | true => simp only [↓reduceIte] at hcb; exact hcb
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hcb
                rcases hcb with hcX | hB
                · exact absurd heE (hcalX'_disj_A E hEp hcX e heA)
                · exact hB
            have hE2 : 2 ≤ E.length := by simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq] at hBE; exact hBE.1.2
            have hon_e : onChain (e :: o :: τ) E = true := by
              have := onChain_swap12 (π := o :: e :: τ) hE2; unfold swap12 at this; rw [this]; exact hon_full
            exact ⟨E, ⟨hEp, hBE⟩, hon_e⟩
        -- Exact identity: for each e ∈ A_el, gamma U F [e] ≈ (1/(n-1)) ∑_{o ∈ O_el} hElem (U.erase o) (calX_child o) e.
        have hgamma_e_avg : ∀ e, e ∈ A_el →
            gamma U F [e] ≈ Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) e)) (U.length - 1) hnm1_pos := by
          intro e heA
          have heU := (List.mem_filter.mp heA).1
          have hUe_len : (U.erase e).length = U.length - 1 := length_erase_of_mem' heU
          have hUrest_eq : U.filter (fun x => !(x ∈ [e])) = U.erase e := by
            apply sublist_ext_of_nodup hU List.filter_sublist List.erase_sublist
            intro z; simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_singleton]
            by_cases hze : z = e
            · subst hze; exact ⟨fun h => absurd rfl h.2, fun h => absurd h (nodup_not_mem_erase' hU)⟩
            · rw [mem_erase_of_ne' hze]; exact ⟨fun h => h.1, fun h => ⟨h, hze⟩⟩
          -- For any σ ∈ perms (U.erase e), hitting F strictly above [e] on (e :: σ) equals hitting B_fam on (e :: σ).
          have hup_eq_B : ∀ σ, σ ∈ perms (U.erase e) →
              ((powerset U).filter (fun T => F T && strictSubB [e] T)).any (fun T => onChain ([e] ++ σ) T) =
              hitsChain U B_fam (e :: σ) := by
            intro σ hσ
            have hπ : (e :: σ) ∈ perms U :=
              (mem_perms_iff U _).mpr ((List.Perm.cons e ((mem_perms_iff _ _).mp hσ)).trans (perm_cons_erase' heU).symm)
            apply Bool.eq_iff_iff.mpr
            unfold hitsChain; simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, List.singleton_append]
            constructor
            · rintro ⟨T, ⟨hTp, hFT, hst⟩, hon⟩
              have hT2 : 2 ≤ T.length := by
                unfold strictSubB at hst; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst; simp at hst; omega
              have heT : e ∈ T := ((strict_sub_iff hU ((mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU)) hTp).mp hst).1 e (List.mem_cons_self ..)
              have hBT : B_fam T = true := by
                simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
                exact ⟨⟨hFT, hT2⟩, ⟨e, heT, heA⟩⟩
              exact ⟨T, ⟨hTp, hBT⟩, hon⟩
            · rintro ⟨B, ⟨hBp, hBF⟩, hon⟩
              have hFB : F B = true := by simp only [B_fam, Bool.and_eq_true] at hBF; exact hBF.1.1
              have hB2 : 2 ≤ B.length := by simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq] at hBF; exact hBF.1.2
              have hneB : B ≠ [] := fun h => by rw [h] at hB2; simp at hB2
              have heB : e ∈ B := ((onChain_cons_iff hU hπ hBp hneB).mp hon).1
              have hst : strictSubB [e] B = true :=
                (strict_sub_iff hU ((mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU)) hBp).mpr
                  ⟨fun z hz => (List.mem_singleton.mp hz) ▸ heB, fun h => by rw [← h] at hB2; simp at hB2⟩
              exact ⟨B, ⟨hBp, hFB, hst⟩, hon⟩
          -- Decompose perms (U.erase e) by first element y ∈ U.erase e; only y ∈ O_el can hit B_fam.
          have hUe_ne : U.erase e ≠ [] := by intro h; rw [h] at hUe_len; simp at hUe_len; omega
          have hdecomp := sumQ_perms_first_elem (hU.erase e) hUe_ne (fun σ => if hitsChain U B_fam (e :: σ) then (1 : Q) else 0)
          have hy_zero : ∀ y, y ∈ U.erase e → y ∉ O_el →
              sumQ (perms ((U.erase e).erase y)) (fun τ => if hitsChain U B_fam (e :: y :: τ) then (1 : Q) else 0) ≈ 0 := by
            intro y hyUe hynotO
            refine Q.eq_trans (sumQ_congr (fun τ hτ => ?_)) (sumQ_zero _)
            have hyU : y ∈ U := List.mem_of_mem_erase hyUe
            have hye : y ≠ e := fun h => by subst h; exact (nodup_not_mem_erase' hU) hyUe
            have hπ : (y :: e :: τ) ∈ perms U := by
              have h1 : (y :: τ).Perm (U.erase e) := (List.Perm.cons y ((mem_perms_iff _ _).mp hτ)).trans (perm_cons_erase' hyUe).symm
              have h2 : (e :: y :: τ).Perm U := (List.Perm.cons e h1).trans (perm_cons_erase' heU).symm
              exact (mem_perms_iff U _).mpr ((List.Perm.swap e y τ).trans h2)
            have hfalse : hitsChain U B_fam (e :: y :: τ) = false := by
              cases hb : hitsChain U B_fam (e :: y :: τ) with
              | false => rfl
              | true =>
                exfalso
                unfold hitsChain at hb
                rcases List.any_eq_true.mp hb with ⟨B, hBf, hon⟩
                rcases List.mem_filter.mp hBf with ⟨hBp, hBF⟩
                have hFB : F B = true := by simp only [B_fam, Bool.and_eq_true] at hBF; exact hBF.1.1
                have hB2 : 2 ≤ B.length := by simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq] at hBF; exact hBF.1.2
                have hneB : B ≠ [] := fun h => by rw [h] at hB2; simp at hB2
                have hon_sw : onChain (y :: e :: τ) B = true := by
                  have := onChain_swap12 (π := e :: y :: τ) hB2; unfold swap12 at this; rw [this]; exact hon
                have hyB : y ∈ B := ((onChain_cons_iff hU hπ hBp hneB).mp hon_sw).1
                have hπ_ey : (e :: y :: τ) ∈ perms U :=
                  (mem_perms_iff U _).mpr ((List.Perm.swap y e τ).trans ((mem_perms_iff U _).mp hπ))
                have heB : e ∈ B := ((onChain_cons_iff hU hπ_ey hBp hneB).mp hon).1
                -- Since y ∉ O_el and y ∈ U, either y ∈ X or y ∈ A_el.
                by_cases hyX : y ∈ X
                · exact hv'.hF_disj B hBp hFB y hyB hyX
                · have hyA : y ∈ A_el := by
                    by_cases h : y ∈ A_el; exact h
                    exact absurd (List.mem_filter.mpr ⟨hyU, by simp [hyX, h]⟩) hynotO
                  -- Both e, y ∈ B ∩ A_el with y ≠ e, contradicting |B ∩ A_el| = 1.
                  have h1 := hB_unique_A B hBp hBF
                  have hnd := (powerset_nodup_elem hU hBp).filter (fun z => decide (z ∈ A_el))
                  have hme : e ∈ B.filter (fun z => decide (z ∈ A_el)) := List.mem_filter.mpr ⟨heB, decide_eq_true_eq.mpr heA⟩
                  have hmy : y ∈ B.filter (fun z => decide (z ∈ A_el)) := List.mem_filter.mpr ⟨hyB, decide_eq_true_eq.mpr hyA⟩
                  cases hf : B.filter (fun z => decide (z ∈ A_el)) with
                  | nil => rw [hf] at h1; simp at h1
                  | cons a rest =>
                    cases rest with
                    | cons _ _ => rw [hf] at h1; simp only [List.length_cons] at h1; omega
                    | nil =>
                      rw [hf] at hme hmy
                      exact hye ((List.mem_singleton.mp hmy).trans (List.mem_singleton.mp hme).symm)
            simp [hfalse]; exact Q.eq_refl 0
          -- Restrict sum over y ∈ U.erase e to y ∈ O_el.
          have hO_perm : O_el.Perm ((U.erase e).filter (fun y => decide (y ∈ O_el))) := by
            rw [perm_ext_iff_of_nodup' (powerset_nodup_elem hU hO_pow) ((hU.erase e).filter _)]
            intro y; simp only [List.mem_filter, decide_eq_true_eq]
            constructor
            · intro hyO
              have hyU := (List.mem_filter.mp hyO).1
              have hye : y ≠ e := by
                have := (List.mem_filter.mp hyO).2
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
                exact fun h => this.2 (h ▸ heA)
              exact ⟨(mem_erase_of_ne' hye).mpr hyU, hyO⟩
            · exact fun h => h.2
          have hrestrict : sumQ (U.erase e) (fun y => sumQ (perms ((U.erase e).erase y)) (fun τ => if hitsChain U B_fam (e :: y :: τ) then (1 : Q) else 0)) ≈
              sumQ O_el (fun o => sumQ (perms ((U.erase o).erase e)) (fun τ => if hitsChain (U.erase o) (calX_child o) (e :: τ) then 1 else 0)) := by
            have s1 : sumQ (U.erase e) (fun y => sumQ (perms ((U.erase e).erase y)) (fun τ => if hitsChain U B_fam (e :: y :: τ) then (1 : Q) else 0)) ≈
                sumQ (U.erase e) (fun y => if y ∈ O_el then sumQ (perms ((U.erase e).erase y)) (fun τ => if hitsChain U B_fam (e :: y :: τ) then 1 else 0) else 0) := by
              refine sumQ_congr (fun y hy => ?_)
              by_cases hyO : y ∈ O_el
              · simp [hyO]; exact Q.eq_refl _
              · simp [hyO]; exact hy_zero y hy hyO
            have s2 : sumQ (U.erase e) (fun y => if y ∈ O_el then sumQ (perms ((U.erase e).erase y)) (fun τ => if hitsChain U B_fam (e :: y :: τ) then (1 : Q) else 0) else 0) ≈
                sumQ ((U.erase e).filter (fun y => decide (y ∈ O_el))) (fun y => sumQ (perms ((U.erase e).erase y)) (fun τ => if hitsChain U B_fam (e :: y :: τ) then 1 else 0)) :=
              Q.eq_trans (sumQ_congr (fun y _ => by by_cases h : y ∈ O_el <;> simp [h] <;> exact Q.eq_refl _))
                (Q.eq_symm (sumQ_filter_eq_if (U.erase e) (fun y => decide (y ∈ O_el))
                  (fun y => sumQ (perms ((U.erase e).erase y)) (fun τ => if hitsChain U B_fam (e :: y :: τ) then 1 else 0))))
            have s3 := Q.eq_symm (sumQ_perm hO_perm
              (fun y => sumQ (perms ((U.erase e).erase y)) (fun τ => if hitsChain U B_fam (e :: y :: τ) then 1 else 0)))
            refine Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (sumQ_congr (fun o hoO => ?_))))
            -- Note (U.erase e).erase o and (U.erase o).erase e are permutations of each other (in fact identical).
            have hperm_eo : ((U.erase e).erase o).Perm ((U.erase o).erase e) := by
              rw [perm_ext_iff_of_nodup' ((hU.erase e).erase o) ((hU.erase o).erase e)]
              intro z
              have heo : e ≠ o := by
                have := (List.mem_filter.mp hoO).2
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
                exact fun h => this.2 (h ▸ heA)
              by_cases hzo : z = o
              · subst hzo; exact ⟨fun h => absurd h (nodup_not_mem_erase' (hU.erase e)), fun h => absurd (List.mem_of_mem_erase h) (nodup_not_mem_erase' hU)⟩
              · by_cases hze : z = e
                · subst hze; exact ⟨fun h => absurd (List.mem_of_mem_erase h) (nodup_not_mem_erase' hU), fun h => absurd h (nodup_not_mem_erase' (hU.erase o))⟩
                · rw [mem_erase_of_ne' hzo, mem_erase_of_ne' hze, mem_erase_of_ne' hze, mem_erase_of_ne' hzo]
            have hpp : (perms ((U.erase e).erase o)).Perm (perms ((U.erase o).erase e)) := by
              rw [perm_ext_iff_of_nodup' (nodup_perms ((hU.erase e).erase o)) (nodup_perms ((hU.erase o).erase e))]
              intro τ; simp only [mem_perms_iff]
              exact ⟨fun h => h.trans hperm_eo, fun h => h.trans hperm_eo.symm⟩
            exact Q.eq_trans (sumQ_perm hpp _)
              (sumQ_congr (fun τ hτ => by rw [hhit_child_e e heA o hoO τ hτ]; exact Q.eq_refl _))
          -- Divide by fact (U.length - 1) = (U.length - 1) * fact (U.length - 2).
          unfold gamma
          have hnum : sumQ (perms (U.filter (fun x => !(x ∈ [e]))))
              (fun π2 => if ((powerset U).filter (fun T => F T && strictSubB [e] T)).any (fun T => onChain ([e] ++ π2) T) then (1 : Q) else 0) ≈
              sumQ O_el (fun o => sumQ (perms ((U.erase o).erase e)) (fun τ => if hitsChain (U.erase o) (calX_child o) (e :: τ) then 1 else 0)) := by
            rw [hUrest_eq]
            exact Q.eq_trans (sumQ_congr (fun σ hσ => by rw [hup_eq_B σ hσ]; exact Q.eq_refl _)) (Q.eq_trans hdecomp hrestrict)
          have hlen_f : (U.filter (fun x => !(x ∈ [e]))).length = U.length - 1 := by rw [hUrest_eq]; exact hUe_len
          have hstep1 := Q_divNat_congr (fact_pos _) (fact_pos (U.length - 1)) hnum (congrArg fact hlen_f)
          -- Match (1 / (n-1)!) * ∑_{o ∈ O_el} N_o ≈ (1 / (n-1)) * ∑_{o ∈ O_el} (N_o / (n-2))
          have hfact_split : fact (U.length - 1) = (U.length - 1) * fact (U.length - 2) := by
            have h1 := fact_eq_mul_pred (m := U.length - 1) (by omega)
            have h2 : U.length - 1 - 1 = U.length - 2 := by omega
            rw [h2] at h1; exact h1
          have hterm_o : ∀ o, o ∈ O_el →
              Q.divNat (sumQ (perms ((U.erase o).erase e)) (fun τ => if hitsChain (U.erase o) (calX_child o) (e :: τ) then (1 : Q) else 0))
                (fact (U.length - 1)) (fact_pos _) ≈
              Q.divNat (hElem (U.erase o) (calX_child o) e) (U.length - 1) hnm1_pos := by
            intro o hoO
            have hoU := (List.mem_filter.mp hoO).1
            have heo : e ≠ o := by
              have := (List.mem_filter.mp hoO).2
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
              exact fun h => this.2 (h ▸ heA)
            have hlen_eo : ((U.erase o).erase e).length = U.length - 2 := by
              have h1 := length_erase_of_mem' hoU
              have h2 := length_erase_of_mem' ((mem_erase_of_ne' heo).mpr heU)
              omega
            unfold hElem
            let S := sumQ (perms ((U.erase o).erase e)) (fun τ => if hitsChain (U.erase o) (calX_child o) (e :: τ) then (1 : Q) else 0)
            show S.num * ((S.den * fact ((U.erase o).erase e).length * (U.length - 1) : Nat) : Int) =
                 S.num * ((S.den * fact (U.length - 1) : Nat) : Int)
            rw [hlen_eo, hfact_split]
            simp only [Int.natCast_mul]; ac_rfl
          have hpull1 : Q.divNat (sumQ O_el (fun o => sumQ (perms ((U.erase o).erase e)) (fun τ => if hitsChain (U.erase o) (calX_child o) (e :: τ) then (1 : Q) else 0)))
              (fact (U.length - 1)) (fact_pos _) ≈
              sumQ O_el (fun o => Q.divNat (sumQ (perms ((U.erase o).erase e)) (fun τ => if hitsChain (U.erase o) (calX_child o) (e :: τ) then (1 : Q) else 0))
                (fact (U.length - 1)) (fact_pos _)) :=
            Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
              (Q.eq_trans (Q.eq_symm (sumQ_mul_right O_el _ _))
                (sumQ_congr (fun o _ => Q.eq_symm (Q.divNat_eq_mul_inv _ _ _))))
          have hpull2 : sumQ O_el (fun o => Q.divNat (hElem (U.erase o) (calX_child o) e) (U.length - 1) hnm1_pos) ≈
              Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) e)) (U.length - 1) hnm1_pos :=
            Q.eq_trans (sumQ_congr (fun o _ => Q.divNat_eq_mul_inv _ _ _))
              (Q.eq_trans (sumQ_mul_right O_el _ _) (Q.eq_symm (Q.divNat_eq_mul_inv _ _ _)))
          exact Q.eq_trans hstep1 (Q.eq_trans hpull1 (Q.eq_trans (sumQ_congr hterm_o) hpull2))
        -- Exact same identity for d ∈ X when isSing = false.
        have hh_d_avg : isSing = false → ∀ d, d ∈ X →
            hElem U calX' d ≈ Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) d)) (U.length - 1) hnm1_pos := by
          intro hns_flag d hdX
          have hge2_all := (hns_spec hns_flag).1
          have hdU : d ∈ U := powerset_subset hv'.hX_pow d hdX
          have hUd_len : (U.erase d).length = U.length - 1 := length_erase_of_mem' hdU
          have hUd_ne : U.erase d ≠ [] := by intro h; rw [h] at hUd_len; simp at hUd_len; omega
          have hhit_child_d : ∀ o, o ∈ O_el → ∀ τ, τ ∈ perms ((U.erase o).erase d) →
              hitsChain U calX' (d :: o :: τ) = hitsChain (U.erase o) (calX_child o) (d :: τ) := by
            intro o hoO τ hτ
            have hoU := (List.mem_filter.mp hoO).1
            have hdo : d ≠ o := by
              have := (List.mem_filter.mp hoO).2
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
              exact fun h => this.1 (h ▸ hdX)
            have hd_in_Uo : d ∈ U.erase o := (mem_erase_of_ne' hdo).mpr hdU
            have hπo : (d :: τ) ∈ perms (U.erase o) :=
              (mem_perms_iff _ _).mpr ((List.Perm.cons d ((mem_perms_iff _ _).mp hτ)).trans (perm_cons_erase' hd_in_Uo).symm)
            have hπ_full : (o :: d :: τ) ∈ perms U :=
              (mem_perms_iff _ _).mpr ((List.Perm.cons o ((mem_perms_iff _ _).mp hπo)).trans (perm_cons_erase' hoU).symm)
            apply Bool.eq_iff_iff.mpr
            unfold hitsChain; simp only [List.any_eq_true, List.mem_filter]
            constructor
            · rintro ⟨D, ⟨hDp, hcD⟩, hon⟩
              have hD2 := hge2_all D hDp hcD
              have hon_sw : onChain (o :: d :: τ) D = true := by
                have := onChain_swap12 (π := d :: o :: τ) hD2; unfold swap12 at this; rw [this]; exact hon
              have hneD : D ≠ [] := fun h => by rw [h] at hD2; simp at hD2
              rcases (onChain_cons_iff hU hπ_full hDp hneD).mp hon_sw with ⟨hoD, hon'⟩
              have hcb : calX_child o (D.erase o) = true := by
                unfold calX_child calX_base; rw [insU_erase hU hoU hDp hoD, hns_flag]; simp [hcD]
              exact ⟨D.erase o, ⟨erase_mem_powerset hU hDp o, hcb⟩, hon'⟩
            · rintro ⟨E', ⟨hE'p, hcb⟩, hon'⟩
              let E := insU U o E'
              have hEp := insU_mem_powerset U o E'
              have hon_full : onChain (o :: d :: τ) E = true := by
                rw [onChain_cons_insU hU hoU hπo hE'p]; exact hon'
              have hE'ne : E' ≠ [] := by
                intro hnil; subst hnil
                have h1 := hbase_inter_X' E hEp hcb
                have hEeq : E = [o] := by
                  apply powerset_ext hU hEp ((mem_powerset_iff U [o]).mpr (List.singleton_sublist.mpr hoU))
                  intro z; rw [mem_insU_iff hoU ((mem_powerset_iff _ []).mpr (List.nil_sublist _)) z]; simp
                have ho_not_X' : o ∉ X' := by
                  have := (List.mem_filter.mp hoO).2
                  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
                  intro hm; rcases List.mem_filter.mp hm with ⟨_, h⟩
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
                  rcases h with h1 | h2; exact this.1 h1; exact this.2 h2
                rw [hEeq] at h1; simp [ho_not_X'] at h1
              have hdE' : d ∈ E' := ((onChain_cons_iff (hU.erase o) hπo hE'p hE'ne).mp hon').1
              have hdE : d ∈ E := (mem_insU_iff hoU hE'p d).mpr (Or.inr hdE')
              have hcE : calX' E = true := by
                unfold calX_child calX_base at hcb
                rw [hns_flag] at hcb; simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hcb
                rcases hcb with hcX | hBE
                · exact hcX
                · exfalso
                  have hFE : F E = true := by simp only [B_fam, Bool.and_eq_true] at hBE; exact hBE.1.1
                  exact hv'.hF_disj E hEp hFE d hdE hdX
              have hE2 := hge2_all E hEp hcE
              have hon_d : onChain (d :: o :: τ) E = true := by
                have := onChain_swap12 (π := o :: d :: τ) hE2; unfold swap12 at this; rw [this]; exact hon_full
              exact ⟨E, ⟨hEp, hcE⟩, hon_d⟩
          have hdecomp := sumQ_perms_first_elem (hU.erase d) hUd_ne (fun σ => if hitsChain U calX' (d :: σ) then (1 : Q) else 0)
          have hy_zero : ∀ y, y ∈ U.erase d → y ∉ O_el →
              sumQ (perms ((U.erase d).erase y)) (fun τ => if hitsChain U calX' (d :: y :: τ) then (1 : Q) else 0) ≈ 0 := by
            intro y hyUd hynotO
            refine Q.eq_trans (sumQ_congr (fun τ hτ => ?_)) (sumQ_zero _)
            have hyU : y ∈ U := List.mem_of_mem_erase hyUd
            have hyd : y ≠ d := fun h => by subst h; exact (nodup_not_mem_erase' hU) hyUd
            have hπ : (y :: d :: τ) ∈ perms U := by
              have h1 : (y :: τ).Perm (U.erase d) := (List.Perm.cons y ((mem_perms_iff _ _).mp hτ)).trans (perm_cons_erase' hyUd).symm
              have h2 : (d :: y :: τ).Perm U := (List.Perm.cons d h1).trans (perm_cons_erase' hdU).symm
              exact (mem_perms_iff U _).mpr ((List.Perm.swap d y τ).trans h2)
            have hfalse : hitsChain U calX' (d :: y :: τ) = false := by
              cases hb : hitsChain U calX' (d :: y :: τ) with
              | false => rfl
              | true =>
                exfalso
                unfold hitsChain at hb
                rcases List.any_eq_true.mp hb with ⟨D, hDf, hon⟩
                rcases List.mem_filter.mp hDf with ⟨hDp, hcD⟩
                have hD2 := hge2_all D hDp hcD
                have hneD : D ≠ [] := fun h => by rw [h] at hD2; simp at hD2
                have hon_sw : onChain (y :: d :: τ) D = true := by
                  have := onChain_swap12 (π := d :: y :: τ) hD2; unfold swap12 at this; rw [this]; exact hon
                have hyD : y ∈ D := ((onChain_cons_iff hU hπ hDp hneD).mp hon_sw).1
                have hπ_dy : (d :: y :: τ) ∈ perms U :=
                  (mem_perms_iff U _).mpr ((List.Perm.swap y d τ).trans ((mem_perms_iff U _).mp hπ))
                have hdD : d ∈ D := ((onChain_cons_iff hU hπ_dy hDp hneD).mp hon).1
                by_cases hyX : y ∈ X
                · rcases validForb_calX_unique_elem hv' hDp hcD with ⟨u, _, _, huniq⟩
                  exact hyd ((huniq y hyX hyD).trans (huniq d hdX hdD).symm)
                · have hyA : y ∈ A_el := by
                    by_cases h : y ∈ A_el; exact h
                    exact absurd (List.mem_filter.mpr ⟨hyU, by simp [hyX, h]⟩) hynotO
                  exact hcalX'_disj_A D hDp hcD y hyA hyD
            simp [hfalse]; exact Q.eq_refl 0
          have hO_perm : O_el.Perm ((U.erase d).filter (fun y => decide (y ∈ O_el))) := by
            rw [perm_ext_iff_of_nodup' (powerset_nodup_elem hU hO_pow) ((hU.erase d).filter _)]
            intro y; simp only [List.mem_filter, decide_eq_true_eq]
            constructor
            · intro hyO
              have hyU := (List.mem_filter.mp hyO).1
              have hyd : y ≠ d := by
                have := (List.mem_filter.mp hyO).2
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
                exact fun h => this.1 (h ▸ hdX)
              exact ⟨(mem_erase_of_ne' hyd).mpr hyU, hyO⟩
            · exact fun h => h.2
          have hrestrict : sumQ (U.erase d) (fun y => sumQ (perms ((U.erase d).erase y)) (fun τ => if hitsChain U calX' (d :: y :: τ) then (1 : Q) else 0)) ≈
              sumQ O_el (fun o => sumQ (perms ((U.erase o).erase d)) (fun τ => if hitsChain (U.erase o) (calX_child o) (d :: τ) then 1 else 0)) := by
            have s1 : sumQ (U.erase d) (fun y => sumQ (perms ((U.erase d).erase y)) (fun τ => if hitsChain U calX' (d :: y :: τ) then (1 : Q) else 0)) ≈
                sumQ (U.erase d) (fun y => if y ∈ O_el then sumQ (perms ((U.erase d).erase y)) (fun τ => if hitsChain U calX' (d :: y :: τ) then 1 else 0) else 0) := by
              refine sumQ_congr (fun y hy => ?_)
              by_cases hyO : y ∈ O_el
              · simp [hyO]; exact Q.eq_refl _
              · simp [hyO]; exact hy_zero y hy hyO
            have s2 : sumQ (U.erase d) (fun y => if y ∈ O_el then sumQ (perms ((U.erase d).erase y)) (fun τ => if hitsChain U calX' (d :: y :: τ) then (1 : Q) else 0) else 0) ≈
                sumQ ((U.erase d).filter (fun y => decide (y ∈ O_el))) (fun y => sumQ (perms ((U.erase d).erase y)) (fun τ => if hitsChain U calX' (d :: y :: τ) then 1 else 0)) :=
              Q.eq_trans (sumQ_congr (fun y _ => by by_cases h : y ∈ O_el <;> simp [h] <;> exact Q.eq_refl _))
                (Q.eq_symm (sumQ_filter_eq_if (U.erase d) (fun y => decide (y ∈ O_el))
                  (fun y => sumQ (perms ((U.erase d).erase y)) (fun τ => if hitsChain U calX' (d :: y :: τ) then 1 else 0))))
            have s3 := Q.eq_symm (sumQ_perm hO_perm
              (fun y => sumQ (perms ((U.erase d).erase y)) (fun τ => if hitsChain U calX' (d :: y :: τ) then 1 else 0)))
            refine Q.eq_trans s1 (Q.eq_trans s2 (Q.eq_trans s3 (sumQ_congr (fun o hoO => ?_))))
            have hperm_do : ((U.erase d).erase o).Perm ((U.erase o).erase d) := by
              rw [perm_ext_iff_of_nodup' ((hU.erase d).erase o) ((hU.erase o).erase d)]
              intro z
              by_cases hzo : z = o
              · subst hzo; exact ⟨fun h => absurd h (nodup_not_mem_erase' (hU.erase d)), fun h => absurd (List.mem_of_mem_erase h) (nodup_not_mem_erase' hU)⟩
              · by_cases hzd : z = d
                · subst hzd; exact ⟨fun h => absurd (List.mem_of_mem_erase h) (nodup_not_mem_erase' hU), fun h => absurd h (nodup_not_mem_erase' (hU.erase o))⟩
                · rw [mem_erase_of_ne' hzo, mem_erase_of_ne' hzd, mem_erase_of_ne' hzd, mem_erase_of_ne' hzo]
            have hpp : (perms ((U.erase d).erase o)).Perm (perms ((U.erase o).erase d)) := by
              rw [perm_ext_iff_of_nodup' (nodup_perms ((hU.erase d).erase o)) (nodup_perms ((hU.erase o).erase d))]
              intro τ; simp only [mem_perms_iff]
              exact ⟨fun h => h.trans hperm_do, fun h => h.trans hperm_do.symm⟩
            exact Q.eq_trans (sumQ_perm hpp _)
              (sumQ_congr (fun τ hτ => by rw [hhit_child_d o hoO τ hτ]; exact Q.eq_refl _))
          unfold hElem
          have hstep1 := Q_divNat_congr (fact_pos _) (fact_pos (U.length - 1)) (Q.eq_trans hdecomp hrestrict) (congrArg fact hUd_len)
          have hfact_split : fact (U.length - 1) = (U.length - 1) * fact (U.length - 2) := by
            have h1 := fact_eq_mul_pred (m := U.length - 1) (by omega)
            have h2 : U.length - 1 - 1 = U.length - 2 := by omega
            rw [h2] at h1; exact h1
          have hterm_o : ∀ o, o ∈ O_el →
              Q.divNat (sumQ (perms ((U.erase o).erase d)) (fun τ => if hitsChain (U.erase o) (calX_child o) (d :: τ) then (1 : Q) else 0))
                (fact (U.length - 1)) (fact_pos _) ≈
              Q.divNat (hElem (U.erase o) (calX_child o) d) (U.length - 1) hnm1_pos := by
            intro o hoO
            have hoU := (List.mem_filter.mp hoO).1
            have hdo : d ≠ o := by
              have := (List.mem_filter.mp hoO).2
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
              exact fun h => this.1 (h ▸ hdX)
            have hlen_do : ((U.erase o).erase d).length = U.length - 2 := by
              have h1 := length_erase_of_mem' hoU
              have h2 := length_erase_of_mem' ((mem_erase_of_ne' hdo).mpr hdU)
              omega
            unfold hElem
            let S := sumQ (perms ((U.erase o).erase d)) (fun τ => if hitsChain (U.erase o) (calX_child o) (d :: τ) then (1 : Q) else 0)
            show S.num * ((S.den * fact ((U.erase o).erase d).length * (U.length - 1) : Nat) : Int) =
                 S.num * ((S.den * fact (U.length - 1) : Nat) : Int)
            rw [hlen_do, hfact_split]; simp only [Int.natCast_mul]; ac_rfl
          have hpull1 : Q.divNat (sumQ O_el (fun o => sumQ (perms ((U.erase o).erase d)) (fun τ => if hitsChain (U.erase o) (calX_child o) (d :: τ) then (1 : Q) else 0)))
              (fact (U.length - 1)) (fact_pos _) ≈
              sumQ O_el (fun o => Q.divNat (sumQ (perms ((U.erase o).erase d)) (fun τ => if hitsChain (U.erase o) (calX_child o) (d :: τ) then (1 : Q) else 0))
                (fact (U.length - 1)) (fact_pos _)) :=
            Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
              (Q.eq_trans (Q.eq_symm (sumQ_mul_right O_el _ _))
                (sumQ_congr (fun o _ => Q.eq_symm (Q.divNat_eq_mul_inv _ _ _))))
          have hpull2 : sumQ O_el (fun o => Q.divNat (hElem (U.erase o) (calX_child o) d) (U.length - 1) hnm1_pos) ≈
              Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) d)) (U.length - 1) hnm1_pos :=
            Q.eq_trans (sumQ_congr (fun o _ => Q.divNat_eq_mul_inv _ _ _))
              (Q.eq_trans (sumQ_mul_right O_el _ _) (Q.eq_symm (Q.divNat_eq_mul_inv _ _ _)))
          exact Q.eq_trans hstep1 (Q.eq_trans hpull1 (Q.eq_trans (sumQ_congr hterm_o) hpull2))
        -- STEP D: Exact child α'_O identity (zero finite-n error)
        -- (1/n) ∑_{o ∈ O_el} alphaO (U.erase o) X' (calX_child o) ≈ (lubell U B_fam - 2 * gbar) + (if isSing then 0 else alphaO U X calX' - x * hVal)
        let heff : Q := if isSing then 0 else hVal
        have halphaO_step : Q.divNat (sumQ O_el (fun o => alphaO (U.erase o) X' (calX_child o))) U.length hUpos ≈
            (lubell U B_fam - (2 : Q) * gbar) + (alphaO U X calX' - x * heff) := by
          -- Step D1: Relate LHS to Pr_{π ∈ perms U}[π = o1 :: o2 :: τ with o1, o2 ∈ O_el and hitsChain U calX_base π].
          have hLHS_eq : Q.divNat (sumQ O_el (fun o => alphaO (U.erase o) X' (calX_child o))) U.length hUpos ≈
              Q.divNat (sumQ (perms U) (fun π =>
                if (match π with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) &&
                   hitsChain U calX_base π then 1 else 0)) (fact U.length) (fact_pos _) := by
            have hfact_n : fact U.length = U.length * fact (U.length - 1) := fact_eq_mul_pred hUpos
            -- Decompose RHS by first element y ∈ U: only y ∈ O_el survives.
            have hdecomp := sumQ_perms_first_elem hU hUne (fun π =>
              if (match π with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) &&
                 hitsChain U calX_base π then (1 : Q) else 0)
            have hfiltO : sumQ U (fun y => sumQ (perms (U.erase y)) (fun σ =>
                  if (match y :: σ with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) &&
                     hitsChain U calX_base (y :: σ) then (1 : Q) else 0)) ≈
                sumQ O_el (fun o => sumQ (perms (U.erase o)) (fun σ =>
                  if (match σ with | o2 :: _ => !(o2 ∈ X') | [] => false) &&
                     hitsChain (U.erase o) (calX_child o) σ then (1 : Q) else 0)) := by
              have s1 : sumQ U (fun y => sumQ (perms (U.erase y)) (fun σ =>
                    if (match y :: σ with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) &&
                       hitsChain U calX_base (y :: σ) then (1 : Q) else 0)) ≈
                  sumQ U (fun y => if y ∈ O_el then sumQ (perms (U.erase y)) (fun σ =>
                    if (match σ with | o2 :: _ => decide (o2 ∈ O_el) | [] => false) &&
                       hitsChain U calX_base (y :: σ) then (1 : Q) else 0) else 0) := by
                refine sumQ_congr (fun y _ => ?_)
                by_cases hyO : y ∈ O_el
                · simp only [hyO, ↓reduceIte]
                  refine sumQ_congr (fun σ _ => ?_)
                  cases σ with
                  | nil => simp; exact Q.eq_refl 0
                  | cons o2 τ => simp [hyO]; exact Q.eq_refl _
                · simp only [hyO, ↓reduceIte]
                  refine Q.eq_trans (sumQ_congr (fun σ _ => ?_)) (sumQ_zero _)
                  cases σ with
                  | nil => simp; exact Q.eq_refl 0
                  | cons o2 τ => simp [hyO]; exact Q.eq_refl 0
              have s2 : sumQ U (fun y => if y ∈ O_el then sumQ (perms (U.erase y)) (fun σ =>
                    if (match σ with | o2 :: _ => decide (o2 ∈ O_el) | [] => false) && hitsChain U calX_base (y :: σ) then (1 : Q) else 0) else 0) ≈
                  sumQ (U.filter (fun y => decide (y ∈ O_el))) (fun y => sumQ (perms (U.erase y)) (fun σ =>
                    if (match σ with | o2 :: _ => decide (o2 ∈ O_el) | [] => false) && hitsChain U calX_base (y :: σ) then (1 : Q) else 0)) :=
                Q.eq_trans (sumQ_congr (fun y _ => by by_cases h : y ∈ O_el <;> simp [h] <;> exact Q.eq_refl _))
                  (Q.eq_symm (sumQ_filter_eq_if U (fun y => decide (y ∈ O_el)) _))
              have hUfiltO : U.filter (fun y => decide (y ∈ O_el)) = O_el := by
                apply powerset_ext hU (filter_mem_powerset U _) hO_pow
                intro z; simp only [List.mem_filter, decide_eq_true_eq]
                exact ⟨fun h => h.2, fun h => ⟨powerset_subset hO_pow z h, h⟩⟩
              rw [hUfiltO] at s2
              refine Q.eq_trans s1 (Q.eq_trans s2 (sumQ_congr (fun o hoO => sumQ_congr (fun σ hσ => ?_))))
              have hoU := (List.mem_filter.mp hoO).1
              have hπ : (o :: σ) ∈ perms U :=
                (mem_perms_iff U _).mpr ((List.Perm.cons o ((mem_perms_iff _ _).mp hσ)).trans (perm_cons_erase' hoU).symm)
              -- Show (match σ with | o2 :: _ => decide (o2 ∈ O_el) | [] => false) = (match σ with | o2 :: _ => !(o2 ∈ X') | [] => false)
              have hhd_eq : (match σ with | o2 :: _ => decide (o2 ∈ O_el) | [] => false) =
                            (match σ with | o2 :: _ => !(o2 ∈ X') | [] => false) := by
                cases σ with
                | nil => rfl
                | cons o2 τ =>
                  have ho2U : o2 ∈ U := List.mem_of_mem_erase (((mem_perms_iff _ _).mp hσ).mem_iff.mp (List.mem_cons_self ..))
                  apply Bool.eq_iff_iff.mpr
                  simp only [O_el, X', List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                    decide_eq_true_eq, decide_eq_false_iff_not, not_and, not_or]
                  exact ⟨fun ⟨_, h1, h2⟩ _ => ⟨h1, h2⟩, fun h => ⟨ho2U, h ho2U⟩⟩
              -- Show hitsChain U calX_base (o :: σ) = hitsChain (U.erase o) (calX_child o) σ.
              have hhit_eq : hitsChain U calX_base (o :: σ) = hitsChain (U.erase o) (calX_child o) σ := by
                apply Bool.eq_iff_iff.mpr
                unfold hitsChain; simp only [List.any_eq_true, List.mem_filter]
                constructor
                · rintro ⟨E, ⟨hEp, hcb⟩, hon⟩
                  have hneE : E ≠ [] := by
                    intro hnil; have h1 := hbase_inter_X' E hEp hcb; rw [hnil] at h1; simp at h1
                  rcases (onChain_cons_iff hU hπ hEp hneE).mp hon with ⟨hoE, hon'⟩
                  exact ⟨E.erase o, ⟨erase_mem_powerset hU hEp o, by unfold calX_child; rw [insU_erase hU hoU hEp hoE]; exact hcb⟩, hon'⟩
                · rintro ⟨E', ⟨hE'p, hcb⟩, hon'⟩
                  exact ⟨insU U o E', ⟨insU_mem_powerset U o E', hcb⟩, by rw [onChain_cons_insU hU hoU hσ hE'p]; exact hon'⟩
              rw [hhd_eq, hhit_eq]; cases σ <;> exact Q.eq_refl _
            -- Now align denominators (1/n) * ∑ (N_o / (n-1)!) = (1/n!) * ∑ N_o.
            have hterm_al : ∀ o, o ∈ O_el →
                Q.divNat (alphaO (U.erase o) X' (calX_child o)) U.length hUpos ≈
                Q.divNat (sumQ (perms (U.erase o)) (fun σ =>
                  if (match σ with | o2 :: _ => !(o2 ∈ X') | [] => false) &&
                     hitsChain (U.erase o) (calX_child o) σ then 1 else 0)) (fact U.length) (fact_pos _) := by
              intro o hoO
              have hlen_o : (U.erase o).length = U.length - 1 := length_erase_of_mem' (List.mem_filter.mp hoO).1
              unfold alphaO
              let S := sumQ (perms (U.erase o)) (fun σ =>
                if (match σ with | o2 :: _ => !(o2 ∈ X') | [] => false) &&
                   hitsChain (U.erase o) (calX_child o) σ then (1 : Q) else 0)
              show S.num * ((S.den * fact U.length : Nat) : Int) =
                   S.num * ((S.den * fact (U.erase o).length * U.length : Nat) : Int)
              rw [hlen_o, hfact_n]; simp only [Int.natCast_mul]; ac_rfl
            have hpullL : Q.divNat (sumQ O_el (fun o => alphaO (U.erase o) X' (calX_child o))) U.length hUpos ≈
                sumQ O_el (fun o => Q.divNat (alphaO (U.erase o) X' (calX_child o)) U.length hUpos) :=
              Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
                (Q.eq_trans (Q.eq_symm (sumQ_mul_right O_el _ _))
                  (sumQ_congr (fun o _ => Q.eq_symm (Q.divNat_eq_mul_inv _ _ _))))
            have hpullR : sumQ O_el (fun o => Q.divNat (sumQ (perms (U.erase o)) (fun σ =>
                  if (match σ with | o2 :: _ => !(o2 ∈ X') | [] => false) &&
                     hitsChain (U.erase o) (calX_child o) σ then 1 else 0)) (fact U.length) (fact_pos _)) ≈
                Q.divNat (sumQ O_el (fun o => sumQ (perms (U.erase o)) (fun σ =>
                  if (match σ with | o2 :: _ => !(o2 ∈ X') | [] => false) &&
                     hitsChain (U.erase o) (calX_child o) σ then 1 else 0))) (fact U.length) (fact_pos _) :=
              Q.eq_trans (sumQ_congr (fun o _ => Q.divNat_eq_mul_inv _ _ _))
                (Q.eq_trans (sumQ_mul_right O_el _ _) (Q.eq_symm (Q.divNat_eq_mul_inv _ _ _)))
            exact Q.eq_trans hpullL (Q.eq_trans (sumQ_congr hterm_al)
              (Q.eq_trans hpullR (Q_divNat_congr (fact_pos _) (fact_pos _) (Q.eq_symm (Q.eq_trans hdecomp hfiltO)) rfl)))
          -- Step D2: For B_fam, Pr[o1, o2 ∈ O_el ∧ hits B_fam] ≈ lubell U B_fam - 2 * gbar (by swap12 involution)
          have hB_OO : Q.divNat (sumQ (perms U) (fun π =>
                if (match π with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) &&
                   hitsChain U B_fam π then 1 else 0)) (fact U.length) (fact_pos _) ≈
              lubell U B_fam - (2 : Q) * gbar := by
            -- Every chain hitting B_fam has (π_1, π_2) in one of 3 disjoint sets: (A_el × O_el), (O_el × A_el), (O_el × O_el).
            have h3way : ∀ π, π ∈ perms U →
                (if hitsChain U B_fam π then (1 : Q) else 0) ≈
                (if (match π with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) && hitsChain U B_fam π then (1 : Q) else 0) +
                ((if (match π with | e :: _ => decide (e ∈ A_el) | _ => false) && hitsChain U B_fam π then (1 : Q) else 0) +
                 (if (match π with | o :: e :: _ => decide (o ∈ O_el) && decide (e ∈ A_el) | _ => false) && hitsChain U B_fam π then (1 : Q) else 0)) := by
              intro π hπ
              cases hb : hitsChain U B_fam π with
              | false =>
                simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                exact Q.eq_symm (Q.eq_trans (Q.add_congr (Q.eq_refl 0) (Q.add_zero 0)) (Q.add_zero 0))
              | true =>
                simp only [Bool.and_true, ↓reduceIte]
                unfold hitsChain at hb
                rcases List.any_eq_true.mp hb with ⟨B, hBf, honB⟩
                rcases List.mem_filter.mp hBf with ⟨hBp, hBF⟩
                have hFB : F B = true := by simp only [B_fam, Bool.and_eq_true] at hBF; exact hBF.1.1
                have hB2 : 2 ≤ B.length := by simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq] at hBF; exact hBF.1.2
                have hπp : π.Perm U := (mem_perms_iff U π).mp hπ
                have hπlen : 2 ≤ π.length := by rw [hπp.length_eq]; exact hUge2
                cases π with
                | nil => simp at hπlen
                | cons x rest =>
                  cases rest with
                  | nil => simp at hπlen
                  | cons y τ =>
                    -- Both x and y belong to B (since |B| ≥ 2 and B lies on x :: y :: τ)
                    have hneB : B ≠ [] := fun h => by rw [h] at hB2; simp at hB2
                    have hxB : x ∈ B := ((onChain_cons_iff hU hπ hBp hneB).mp honB).1
                    have hon_sw : onChain (y :: x :: τ) B = true := by
                      have := onChain_swap12 (π := x :: y :: τ) hB2; unfold swap12 at this; rw [this]; exact honB
                    have hπ_sw : (y :: x :: τ) ∈ perms U :=
                      (mem_perms_iff U _).mpr ((List.Perm.swap x y τ).trans hπp)
                    have hyB : y ∈ B := ((onChain_cons_iff hU hπ_sw hBp hneB).mp hon_sw).1
                    have hxy : x ≠ y := by
                      have hnd := hπp.nodup_iff.mpr hU
                      rcases List.nodup_cons.mp hnd with ⟨hnot, _⟩
                      exact fun h => hnot (h ▸ List.mem_cons_self ..)
                    have hxnotX := hv'.hF_disj B hBp hFB x hxB
                    have hynotX := hv'.hF_disj B hBp hFB y hyB
                    have hxU := powerset_subset hBp x hxB
                    have hyU := powerset_subset hBp y hyB
                    by_cases hxA : x ∈ A_el
                    · have hxnotO : x ∉ O_el := fun hm => by
                        have := (List.mem_filter.mp hm).2; simp [hxA] at this
                      simp only [hxnotO, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hxA, decide_true]
                      exact Q.eq_symm (Q.eq_trans (Q.zero_add _) (Q.add_zero 1))
                    · have hxO : x ∈ O_el := List.mem_filter.mpr ⟨hxU, by simp [hxnotX, hxA]⟩
                      by_cases hyA : y ∈ A_el
                      · have hynotO : y ∉ O_el := fun hm => by
                          have := (List.mem_filter.mp hm).2; simp [hyA] at this
                        simp only [hxO, decide_true, hynotO, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                          hxA, hyA]
                        exact Q.eq_symm (Q.eq_trans (Q.zero_add _) (Q.zero_add 1))
                      · have hyO : y ∈ O_el := List.mem_filter.mpr ⟨hyU, by simp [hynotX, hyA]⟩
                        simp only [hxO, hyO, decide_true, Bool.true_and, ↓reduceIte, hxA, hyA, decide_false, Bool.false_eq_true]
                        exact Q.eq_symm (Q.eq_trans (Q.add_congr (Q.eq_refl 1) (Q.add_zero 0)) (Q.add_zero 1))
            -- Term 2: (1/n!) ∑ [π_1 ∈ A_el ∧ hits B_fam] ≈ gbar.
            have hT2 : Q.divNat (sumQ (perms U) (fun π =>
                  if (match π with | e :: _ => decide (e ∈ A_el) | _ => false) && hitsChain U B_fam π then 1 else 0))
                  (fact U.length) (fact_pos _) ≈ gbar := by
              have hdecomp := sumQ_perms_first_elem hU hUne (fun π =>
                if (match π with | e :: _ => decide (e ∈ A_el) | _ => false) && hitsChain U B_fam π then (1 : Q) else 0)
              have hfiltA : sumQ U (fun e => sumQ (perms (U.erase e)) (fun σ =>
                    if decide (e ∈ A_el) && hitsChain U B_fam (e :: σ) then (1 : Q) else 0)) ≈
                  sumQ A_el (fun e => sumQ (perms (U.erase e)) (fun σ => if hitsChain U B_fam (e :: σ) then 1 else 0)) := by
                have s1 : sumQ U (fun e => sumQ (perms (U.erase e)) (fun σ =>
                      if decide (e ∈ A_el) && hitsChain U B_fam (e :: σ) then (1 : Q) else 0)) ≈
                    sumQ U (fun e => if e ∈ A_el then sumQ (perms (U.erase e)) (fun σ => if hitsChain U B_fam (e :: σ) then 1 else 0) else 0) := by
                  refine sumQ_congr (fun e _ => ?_)
                  by_cases heA : e ∈ A_el <;> simp [heA]
                  · exact Q.eq_refl _
                  · exact sumQ_zero _
                have s2 : sumQ U (fun e => if e ∈ A_el then sumQ (perms (U.erase e)) (fun σ => if hitsChain U B_fam (e :: σ) then (1 : Q) else 0) else 0) ≈
                    sumQ (U.filter (fun e => decide (e ∈ A_el))) (fun e => sumQ (perms (U.erase e)) (fun σ => if hitsChain U B_fam (e :: σ) then (1 : Q) else 0)) :=
                  Q.eq_trans (sumQ_congr (fun e _ => by by_cases h : e ∈ A_el <;> simp [h] <;> exact Q.eq_refl _))
                    (Q.eq_symm (sumQ_filter_eq_if U (fun e => decide (e ∈ A_el)) _))
                have hUA : U.filter (fun e => decide (e ∈ A_el)) = A_el := by
                  apply powerset_ext hU (filter_mem_powerset U _) hA_pow
                  intro z; simp only [List.mem_filter, decide_eq_true_eq]
                  exact ⟨fun h => h.2, fun h => ⟨powerset_subset hA_pow z h, h⟩⟩
                rw [hUA] at s2
                exact Q.eq_trans s1 s2
              have hfact_n : fact U.length = U.length * fact (U.length - 1) := fact_eq_mul_pred hUpos
              -- For each e ∈ A_el, (1 / (n-1)!) * ∑_{σ ∈ perms (U.erase e)} [hits B_fam (e :: σ)] ≈ gamma U F [e].
              have hterm_e : ∀ e, e ∈ A_el →
                  Q.divNat (sumQ (perms (U.erase e)) (fun σ => if hitsChain U B_fam (e :: σ) then (1 : Q) else 0)) (fact U.length) (fact_pos _) ≈
                  Q.divNat (gamma U F [e]) U.length hUpos := by
                intro e heA
                have heU := (List.mem_filter.mp heA).1
                have hUe_len : (U.erase e).length = U.length - 1 := length_erase_of_mem' heU
                have hUrest_eq : U.filter (fun x => !(x ∈ [e])) = U.erase e := by
                  apply sublist_ext_of_nodup hU List.filter_sublist List.erase_sublist
                  intro z; simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_singleton]
                  by_cases hze : z = e
                  · subst hze; exact ⟨fun h => absurd rfl h.2, fun h => absurd h (nodup_not_mem_erase' hU)⟩
                  · rw [mem_erase_of_ne' hze]; exact ⟨fun h => h.1, fun h => ⟨h, hze⟩⟩
                have hup_eq : ∀ σ, σ ∈ perms (U.erase e) →
                    ((powerset U).filter (fun T => F T && strictSubB [e] T)).any (fun T => onChain ([e] ++ σ) T) =
                    hitsChain U B_fam (e :: σ) := by
                  intro σ hσ
                  have hπ : (e :: σ) ∈ perms U :=
                    (mem_perms_iff U _).mpr ((List.Perm.cons e ((mem_perms_iff _ _).mp hσ)).trans (perm_cons_erase' heU).symm)
                  apply Bool.eq_iff_iff.mpr
                  unfold hitsChain; simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, List.singleton_append]
                  constructor
                  · rintro ⟨T, ⟨hTp, hFT, hst⟩, hon⟩
                    have hT2 : 2 ≤ T.length := by
                      unfold strictSubB at hst; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst; simp at hst; omega
                    have heT : e ∈ T := ((strict_sub_iff hU ((mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU)) hTp).mp hst).1 e (List.mem_cons_self ..)
                    exact ⟨T, ⟨hTp, by simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]; exact ⟨⟨hFT, hT2⟩, ⟨e, heT, heA⟩⟩⟩, hon⟩
                  · rintro ⟨B, ⟨hBp, hBF⟩, hon⟩
                    have hFB : F B = true := by simp only [B_fam, Bool.and_eq_true] at hBF; exact hBF.1.1
                    have hB2 : 2 ≤ B.length := by simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq] at hBF; exact hBF.1.2
                    have heB : e ∈ B := ((onChain_cons_iff hU hπ hBp (fun h => by rw [h] at hB2; simp at hB2)).mp hon).1
                    exact ⟨B, ⟨hBp, hFB, (strict_sub_iff hU ((mem_powerset_iff U [e]).mpr (List.singleton_sublist.mpr heU)) hBp).mpr
                      ⟨fun z hz => (List.mem_singleton.mp hz) ▸ heB, fun h => by rw [← h] at hB2; simp at hB2⟩⟩, hon⟩
                have hg_eq : gamma U F [e] ≈ Q.divNat (sumQ (perms (U.erase e)) (fun σ => if hitsChain U B_fam (e :: σ) then 1 else 0))
                    (fact (U.length - 1)) (fact_pos _) := by
                  unfold gamma
                  have hnum : sumQ (perms (U.filter (fun x => !(x ∈ [e]))))
                      (fun π2 => if ((powerset U).filter (fun T => F T && strictSubB [e] T)).any (fun T => onChain ([e] ++ π2) T) then (1 : Q) else 0) ≈
                      sumQ (perms (U.erase e)) (fun σ => if hitsChain U B_fam (e :: σ) then 1 else 0) := by
                    rw [hUrest_eq]; exact sumQ_congr (fun σ hσ => by rw [hup_eq σ hσ]; exact Q.eq_refl _)
                  exact Q_divNat_congr (fact_pos _) (fact_pos _) hnum (congrArg fact (by rw [hUrest_eq]; exact hUe_len))
                have hstep : Q.divNat (sumQ (perms (U.erase e)) (fun σ => if hitsChain U B_fam (e :: σ) then (1 : Q) else 0)) (fact U.length) (fact_pos _) ≈
                    Q.divNat (Q.divNat (sumQ (perms (U.erase e)) (fun σ => if hitsChain U B_fam (e :: σ) then 1 else 0)) (fact (U.length - 1)) (fact_pos _)) U.length hUpos := by
                  let S := sumQ (perms (U.erase e)) (fun σ => if hitsChain U B_fam (e :: σ) then (1 : Q) else 0)
                  show S.num * ((S.den * fact (U.length - 1) * U.length : Nat) : Int) = S.num * ((S.den * fact U.length : Nat) : Int)
                  rw [hfact_n]; simp only [Int.natCast_mul]; ac_rfl
                exact Q.eq_trans hstep (Q_divNat_congr hUpos hUpos (Q.eq_symm hg_eq) rfl)
              have hpull1 : Q.divNat (sumQ A_el (fun e => sumQ (perms (U.erase e)) (fun σ => if hitsChain U B_fam (e :: σ) then (1 : Q) else 0))) (fact U.length) (fact_pos _) ≈
                  sumQ A_el (fun e => Q.divNat (sumQ (perms (U.erase e)) (fun σ => if hitsChain U B_fam (e :: σ) then (1 : Q) else 0)) (fact U.length) (fact_pos _)) :=
                Q.eq_trans (Q.divNat_eq_mul_inv _ _ _) (Q.eq_trans (Q.eq_symm (sumQ_mul_right A_el _ _))
                  (sumQ_congr (fun e _ => Q.eq_symm (Q.divNat_eq_mul_inv _ _ _))))
              have hpull2 : sumQ A_el (fun e => Q.divNat (gamma U F [e]) U.length hUpos) ≈ gbar :=
                Q.eq_trans (sumQ_congr (fun e _ => Q.divNat_eq_mul_inv (gamma U F [e]) U.length hUpos))
                  (Q.eq_trans (sumQ_mul_right A_el _ _) (Q.eq_symm (Q.divNat_eq_mul_inv _ U.length hUpos)))
              exact Q.eq_trans (Q_divNat_congr (fact_pos _) (fact_pos _) (Q.eq_trans hdecomp hfiltA) rfl)
                (Q.eq_trans hpull1 (Q.eq_trans (sumQ_congr hterm_e) hpull2))
            -- Term 3 equals Term 2 by swap12 involution.
            have hT3_eq_T2 : sumQ (perms U) (fun π =>
                  if (match π with | o :: e :: _ => decide (o ∈ O_el) && decide (e ∈ A_el) | _ => false) && hitsChain U B_fam π then (1 : Q) else 0) ≈
                sumQ (perms U) (fun π =>
                  if (match π with | e :: _ => decide (e ∈ A_el) | _ => false) && hitsChain U B_fam π then 1 else 0) := by
              refine Q.eq_trans (Q.eq_symm (sumQ_perms_swap12 hU _)) (sumQ_congr (fun π hπ => ?_))
              -- For π ∈ perms U, swap12 preserves hitsChain U B_fam (every B ∈ B_fam has |B| ≥ 2),
              -- and when hitsChain U B_fam π = true, π_1 ∈ A_el implies π_2 ∈ O_el.
              have hhit_sw : hitsChain U B_fam (swap12 π) = hitsChain U B_fam π := by
                apply Bool.eq_iff_iff.mpr; unfold hitsChain; simp only [List.any_eq_true, List.mem_filter]
                constructor
                · rintro ⟨B, ⟨hBp, hBF⟩, hon⟩
                  have hB2 : 2 ≤ B.length := by simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq] at hBF; exact hBF.1.2
                  rw [onChain_swap12 hB2] at hon; exact ⟨B, ⟨hBp, hBF⟩, hon⟩
                · rintro ⟨B, ⟨hBp, hBF⟩, hon⟩
                  have hB2 : 2 ≤ B.length := by simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq] at hBF; exact hBF.1.2
                  exact ⟨B, ⟨hBp, hBF⟩, by rw [onChain_swap12 hB2]; exact hon⟩
              rw [hhit_sw]
              cases hb : hitsChain U B_fam π with
              | false => simp; exact Q.eq_refl 0
              | true =>
                simp only [Bool.and_true]
                have hπp : π.Perm U := (mem_perms_iff U π).mp hπ
                have hπlen : 2 ≤ π.length := by rw [hπp.length_eq]; exact hUge2
                cases π with
                | nil => simp at hπlen
                | cons e rest =>
                  cases rest with
                  | nil => simp at hπlen
                  | cons y τ =>
                    unfold swap12; dsimp only
                    by_cases heA : e ∈ A_el
                    · -- Show y ∈ O_el (since both e, y ∈ B ∈ B_fam, so y ∉ X and y ∉ A_el)
                      have hyO : y ∈ O_el := by
                        unfold hitsChain at hb
                        rcases List.any_eq_true.mp hb with ⟨B, hBf, honB⟩
                        rcases List.mem_filter.mp hBf with ⟨hBp, hBF⟩
                        have hFB : F B = true := by simp only [B_fam, Bool.and_eq_true] at hBF; exact hBF.1.1
                        have hB2 : 2 ≤ B.length := by simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq] at hBF; exact hBF.1.2
                        have hneB : B ≠ [] := fun h => by rw [h] at hB2; simp at hB2
                        have heB : e ∈ B := ((onChain_cons_iff hU hπ hBp hneB).mp honB).1
                        have hon_sw : onChain (y :: e :: τ) B = true := by
                          have := onChain_swap12 (π := e :: y :: τ) hB2; unfold swap12 at this; rw [this]; exact honB
                        have hπ_sw : (y :: e :: τ) ∈ perms U := (mem_perms_iff U _).mpr ((List.Perm.swap e y τ).trans hπp)
                        have hyB : y ∈ B := ((onChain_cons_iff hU hπ_sw hBp hneB).mp hon_sw).1
                        have hey : e ≠ y := by
                          have hnd := hπp.nodup_iff.mpr hU
                          rcases List.nodup_cons.mp hnd with ⟨hnot, _⟩
                          exact fun h => hnot (h ▸ List.mem_cons_self ..)
                        have hynotX := hv'.hF_disj B hBp hFB y hyB
                        have hynotA : y ∉ A_el := by
                          intro hyA
                          have h1 := hB_unique_A B hBp hBF
                          have hme : e ∈ B.filter (fun z => decide (z ∈ A_el)) := List.mem_filter.mpr ⟨heB, decide_eq_true_eq.mpr heA⟩
                          have hmy : y ∈ B.filter (fun z => decide (z ∈ A_el)) := List.mem_filter.mpr ⟨hyB, decide_eq_true_eq.mpr hyA⟩
                          cases hf : B.filter (fun z => decide (z ∈ A_el)) with
                          | nil => rw [hf] at h1; simp at h1
                          | cons a r1 =>
                            cases r1 with
                            | cons _ _ => rw [hf] at h1; simp only [List.length_cons] at h1; omega
                            | nil => rw [hf] at hme hmy; exact hey ((List.mem_singleton.mp hme).trans (List.mem_singleton.mp hmy).symm)
                        exact List.mem_filter.mpr ⟨powerset_subset hBp y hyB, by simp [hynotX, hynotA]⟩
                      simp [heA, hyO]; exact Q.eq_refl 1
                    · simp [heA]; exact Q.eq_refl 0
            -- Sum h3way over perms U and divide by n!
            have hsum_all := Q.eq_trans (sumQ_congr h3way) (Q.eq_trans (sumQ_add _ _ _) (Q.add_congr (Q.eq_refl _) (sumQ_add _ _ _)))
            have hdiv_all := Q.eq_trans (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) hsum_all rfl)
              (Q.eq_trans (Q.divNat_add _ _ (fact U.length) (fact_pos U.length))
                (Q.add_congr (Q.eq_refl _) (Q.divNat_add _ _ (fact U.length) (fact_pos U.length))))
            have hT3 : Q.divNat (sumQ (perms U) (fun π =>
                  if (match π with | o :: e :: _ => decide (o ∈ O_el) && decide (e ∈ A_el) | _ => false) && hitsChain U B_fam π then 1 else 0))
                  (fact U.length) (fact_pos _) ≈ gbar :=
              Q.eq_trans (Q_divNat_congr (fact_pos _) (fact_pos _) hT3_eq_T2 rfl) hT2
            have h2g : gbar + gbar ≈ (2 : Q) * gbar := by
              show (gbar.num * gbar.den + gbar.num * gbar.den) * ((1 * gbar.den : Nat) : Int) =
                   (2 * gbar.num) * ((gbar.den * gbar.den : Nat) : Int)
              simp only [Nat.one_mul, Int.natCast_mul, Int.add_mul]
              have e1 : gbar.num * ↑gbar.den * ↑gbar.den = gbar.num * (↑gbar.den * ↑gbar.den) := by ac_rfl
              have e2 : 2 * gbar.num * (↑gbar.den * ↑gbar.den) = 2 * (gbar.num * (↑gbar.den * ↑gbar.den)) := by ac_rfl
              rw [e1, e2]; omega
            have hlubB : lubell U B_fam ≈
                Q.divNat (sumQ (perms U) (fun π =>
                  if (match π with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) && hitsChain U B_fam π then 1 else 0)) (fact U.length) (fact_pos _) +
                (2 : Q) * gbar :=
              Q.eq_trans (lubell_antichain_eq_hits hU hB_anti)
                (Q.eq_trans hdiv_all (Q.add_congr (Q.eq_refl _) (Q.eq_trans (Q.add_congr hT2 hT3) h2g)))
            exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ ((2 : Q) * gbar))) (Q.sub_congr (Q.eq_symm hlubB) (Q.eq_refl _))
          -- Step D3: For calX' when isSing = false, Pr[o1, o2 ∈ O_el ∧ hits calX'] ≈ alphaO U X calX' - x * hVal (by swap12)
          cases hisS : isSing with
          | true =>
            have hsp := hsing_spec hisS
            have hheff0 : heff = 0 := by simp [heff, hisS]
            have hcalB_eq : ∀ π, hitsChain U calX_base π = hitsChain U B_fam π := by
              intro π; unfold calX_base; simp [hisS]
            have h2nd0 : alphaO U X calX' - x * heff ≈ 0 := by
              rw [hheff0]
              exact Q.eq_trans (Q.sub_congr hsp.2.2 (Q.mul_zero x)) (Q.sub_self 0)
            exact Q.eq_trans hLHS_eq
              (Q.eq_trans (Q_divNat_congr (fact_pos _) (fact_pos _)
                (sumQ_congr (fun π _ => by rw [hcalB_eq π]; exact Q.eq_refl _)) rfl)
                (Q.eq_trans hB_OO (Q.eq_symm (Q.eq_trans (Q.add_congr (Q.eq_refl _) h2nd0) (Q.add_zero _)))))
          | false =>
            have hns := hns_spec hisS
            have hheff_eq : heff = hVal := by simp [heff, hisS]
            -- Disjointness of hitsChain U calX' and hitsChain U B_fam (since calX_base = calX' ∪ B_fam is an antichain)
            have hdisj_hit : ∀ π, π ∈ perms U →
                (if hitsChain U calX_base π then (1 : Q) else 0) ≈
                (if hitsChain U B_fam π then 1 else 0) + (if hitsChain U calX' π then 1 else 0) := by
              intro π hπ
              have hor : hitsChain U calX_base π = (hitsChain U calX' π || hitsChain U B_fam π) := by
                apply Bool.eq_iff_iff.mpr; unfold hitsChain calX_base
                simp only [hisS, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true, List.mem_filter]
                constructor
                · rintro ⟨E, ⟨hEp, hX | hB⟩, hon⟩
                  · exact Or.inl ⟨E, ⟨hEp, hX⟩, hon⟩
                  · exact Or.inr ⟨E, ⟨hEp, hB⟩, hon⟩
                · rintro (⟨E, ⟨hEp, hX⟩, hon⟩ | ⟨E, ⟨hEp, hB⟩, hon⟩)
                  · exact ⟨E, ⟨hEp, Or.inl hX⟩, hon⟩
                  · exact ⟨E, ⟨hEp, Or.inr hB⟩, hon⟩
              rw [hor]
              cases hx_h : hitsChain U calX' π with
              | false => simp; exact Q.eq_symm (Q.add_zero _)
              | true =>
                have hb_f : hitsChain U B_fam π = false := by
                  cases hb_h : hitsChain U B_fam π with
                  | false => rfl
                  | true =>
                    exfalso
                    unfold hitsChain at hx_h hb_h
                    rcases List.any_eq_true.mp hx_h with ⟨D, hDf, honD⟩
                    rcases List.any_eq_true.mp hb_h with ⟨B, hBf, honB⟩
                    rcases List.mem_filter.mp hDf with ⟨hDp, hcD⟩
                    rcases List.mem_filter.mp hBf with ⟨hBp, hBF⟩
                    have hDcb : calX_base D = true := by unfold calX_base; simp [hisS, hcD]
                    have hBcb : calX_base B = true := by unfold calX_base; simp [hisS, hBF]
                    have hDB : D = B := by
                      rcases onChain_comparable hU hπ hDp hBp honD honB with hsub | hsub
                      · exact hbase_anti D hDp B hBp hDcb hBcb ((subsetB_eq_true D B).mpr hsub)
                      · exact (hbase_anti B hBp D hDp hBcb hDcb ((subsetB_eq_true B D).mpr hsub)).symm
                    subst hDB
                    rcases validForb_calX_unique_elem hv' hDp hcD with ⟨d, hdX, hdD, _⟩
                    have hFD : F D = true := by simp only [B_fam, Bool.and_eq_true] at hBF; exact hBF.1.1
                    exact hv'.hF_disj D hDp hFD d hdD hdX
                simp [hb_f]; exact Q.eq_symm (Q.zero_add 1)
            -- Compute calX' part: Pr[o1, o2 ∈ O_el ∧ hits calX'] ≈ alphaO U X calX' - x * hVal.
            have hX_OO : Q.divNat (sumQ (perms U) (fun π =>
                  if (match π with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) &&
                     hitsChain U calX' π then 1 else 0)) (fact U.length) (fact_pos _) ≈
                alphaO U X calX' - x * hVal := by
              have h2way : ∀ π, π ∈ perms U →
                  (if (match π with | y :: _ => !(y ∈ X) | [] => false) && hitsChain U calX' π then (1 : Q) else 0) ≈
                  (if (match π with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) && hitsChain U calX' π then (1 : Q) else 0) +
                  (if (match π with | o :: d :: _ => decide (o ∈ O_el) && decide (d ∈ X) | _ => false) && hitsChain U calX' π then (1 : Q) else 0) := by
                intro π hπ
                cases hb : hitsChain U calX' π with
                | false => simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact Q.eq_symm (Q.add_zero 0)
                | true =>
                  simp only [Bool.and_true]
                  unfold hitsChain at hb
                  rcases List.any_eq_true.mp hb with ⟨D, hDf, honD⟩
                  rcases List.mem_filter.mp hDf with ⟨hDp, hcD⟩
                  have hD2 := hns.1 D hDp hcD
                  have hneD : D ≠ [] := fun h => by rw [h] at hD2; simp at hD2
                  have hπp : π.Perm U := (mem_perms_iff U π).mp hπ
                  have hπlen : 2 ≤ π.length := by rw [hπp.length_eq]; exact hUge2
                  cases π with
                  | nil => simp at hπlen
                  | cons y rest =>
                    cases rest with
                    | nil => simp at hπlen
                    | cons z τ =>
                      have hyD : y ∈ D := ((onChain_cons_iff hU hπ hDp hneD).mp honD).1
                      have hon_sw : onChain (z :: y :: τ) D = true := by
                        have := onChain_swap12 (π := y :: z :: τ) hD2; unfold swap12 at this; rw [this]; exact honD
                      have hπ_sw : (z :: y :: τ) ∈ perms U := (mem_perms_iff U _).mpr ((List.Perm.swap y z τ).trans hπp)
                      have hzD : z ∈ D := ((onChain_cons_iff hU hπ_sw hDp hneD).mp hon_sw).1
                      have hynotA : y ∉ A_el := fun hyA => hcalX'_disj_A D hDp hcD y hyA hyD
                      have hznotA : z ∉ A_el := fun hzA => hcalX'_disj_A D hDp hcD z hzA hzD
                      by_cases hyX : y ∈ X
                      · have hynotO : y ∉ O_el := fun hm => by have := (List.mem_filter.mp hm).2; simp [hyX] at this
                        simp only [hyX, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hynotO, decide_false, Bool.false_and]
                        exact Q.eq_symm (Q.add_zero 0)
                      · have hyO : y ∈ O_el := List.mem_filter.mpr ⟨powerset_subset hDp y hyD, by simp [hyX, hynotA]⟩
                        by_cases hzX : z ∈ X
                        · have hznotO : z ∉ O_el := fun hm => by have := (List.mem_filter.mp hm).2; simp [hzX] at this
                          simp only [hyX, decide_false, Bool.not_false, ↓reduceIte, hyO, decide_true, hznotO, Bool.true_and, Bool.false_eq_true, hzX]
                          exact Q.eq_symm (Q.zero_add 1)
                        · have hzO : z ∈ O_el := List.mem_filter.mpr ⟨powerset_subset hDp z hzD, by simp [hzX, hznotA]⟩
                          simp only [hyX, decide_false, Bool.not_false, ↓reduceIte, hyO, hzO, decide_true, Bool.true_and, hzX, Bool.false_eq_true]
                          exact Q.eq_symm (Q.add_zero 1)
              -- By swap12, Pr[o ∈ O_el, d ∈ X, hits calX'] ≈ Pr[d ∈ X, hits calX'] ≈ x * hVal.
              have hsw_X : sumQ (perms U) (fun π =>
                    if (match π with | o :: d :: _ => decide (o ∈ O_el) && decide (d ∈ X) | _ => false) && hitsChain U calX' π then (1 : Q) else 0) ≈
                  sumQ (perms U) (fun π =>
                    if (match π with | d :: _ => decide (d ∈ X) | _ => false) && hitsChain U calX' π then 1 else 0) := by
                refine Q.eq_trans (Q.eq_symm (sumQ_perms_swap12 hU _)) (sumQ_congr (fun π hπ => ?_))
                have hhit_sw : hitsChain U calX' (swap12 π) = hitsChain U calX' π := by
                  apply Bool.eq_iff_iff.mpr; unfold hitsChain; simp only [List.any_eq_true, List.mem_filter]
                  constructor
                  · rintro ⟨D, ⟨hDp, hcD⟩, hon⟩
                    rw [onChain_swap12 (hns.1 D hDp hcD)] at hon; exact ⟨D, ⟨hDp, hcD⟩, hon⟩
                  · rintro ⟨D, ⟨hDp, hcD⟩, hon⟩
                    exact ⟨D, ⟨hDp, hcD⟩, by rw [onChain_swap12 (hns.1 D hDp hcD)]; exact hon⟩
                rw [hhit_sw]
                cases hb : hitsChain U calX' π with
                | false => simp; exact Q.eq_refl 0
                | true =>
                  simp only [Bool.and_true]
                  have hπp : π.Perm U := (mem_perms_iff U π).mp hπ
                  have hπlen : 2 ≤ π.length := by rw [hπp.length_eq]; exact hUge2
                  cases π with
                  | nil => simp at hπlen
                  | cons d rest =>
                    cases rest with
                    | nil => simp at hπlen
                    | cons y τ =>
                      unfold swap12; dsimp only
                      by_cases hdX : d ∈ X
                      · have hyO : y ∈ O_el := by
                          unfold hitsChain at hb
                          rcases List.any_eq_true.mp hb with ⟨D, hDf, honD⟩
                          rcases List.mem_filter.mp hDf with ⟨hDp, hcD⟩
                          have hD2 := hns.1 D hDp hcD
                          have hneD : D ≠ [] := fun h => by rw [h] at hD2; simp at hD2
                          have hdD : d ∈ D := ((onChain_cons_iff hU hπ hDp hneD).mp honD).1
                          have hon_sw : onChain (y :: d :: τ) D = true := by
                            have := onChain_swap12 (π := d :: y :: τ) hD2; unfold swap12 at this; rw [this]; exact honD
                          have hπ_sw : (y :: d :: τ) ∈ perms U := (mem_perms_iff U _).mpr ((List.Perm.swap d y τ).trans hπp)
                          have hyD : y ∈ D := ((onChain_cons_iff hU hπ_sw hDp hneD).mp hon_sw).1
                          have hdy : d ≠ y := by
                            have hnd := hπp.nodup_iff.mpr hU
                            rcases List.nodup_cons.mp hnd with ⟨hnot, _⟩
                            exact fun h => hnot (h ▸ List.mem_cons_self ..)
                          have hynotX : y ∉ X := fun hyX => by
                            rcases validForb_calX_unique_elem hv' hDp hcD with ⟨u, _, _, huniq⟩
                            exact hdy ((huniq d hdX hdD).trans (huniq y hyX hyD).symm)
                          have hynotA : y ∉ A_el := fun hyA => hcalX'_disj_A D hDp hcD y hyA hyD
                          exact List.mem_filter.mpr ⟨powerset_subset hDp y hyD, by simp [hynotX, hynotA]⟩
                        simp [hdX, hyO]; exact Q.eq_refl 1
                      · simp [hdX]; exact Q.eq_refl 0
              have hxh_eq : Q.divNat (sumQ (perms U) (fun π =>
                    if (match π with | d :: _ => decide (d ∈ X) | _ => false) && hitsChain U calX' π then 1 else 0))
                    (fact U.length) (fact_pos _) ≈ x * hVal := by
                have hdecomp := sumQ_perms_first_elem hU hUne (fun π =>
                  if (match π with | d :: _ => decide (d ∈ X) | _ => false) && hitsChain U calX' π then (1 : Q) else 0)
                have hfiltX : sumQ U (fun d => sumQ (perms (U.erase d)) (fun σ =>
                      if decide (d ∈ X) && hitsChain U calX' (d :: σ) then (1 : Q) else 0)) ≈
                    sumQ X (fun d => sumQ (perms (U.erase d)) (fun σ => if hitsChain U calX' (d :: σ) then 1 else 0)) := by
                  have s1 : sumQ U (fun d => sumQ (perms (U.erase d)) (fun σ =>
                        if decide (d ∈ X) && hitsChain U calX' (d :: σ) then (1 : Q) else 0)) ≈
                      sumQ U (fun d => if d ∈ X then sumQ (perms (U.erase d)) (fun σ => if hitsChain U calX' (d :: σ) then 1 else 0) else 0) := by
                    refine sumQ_congr (fun d _ => ?_)
                    by_cases hdX : d ∈ X <;> simp [hdX]
                    · exact Q.eq_refl _
                    · exact sumQ_zero _
                  have s2 : sumQ U (fun d => if d ∈ X then sumQ (perms (U.erase d)) (fun σ => if hitsChain U calX' (d :: σ) then (1 : Q) else 0) else 0) ≈
                      sumQ (U.filter (fun d => decide (d ∈ X))) (fun d => sumQ (perms (U.erase d)) (fun σ => if hitsChain U calX' (d :: σ) then (1 : Q) else 0)) :=
                    Q.eq_trans (sumQ_congr (fun d _ => by by_cases h : d ∈ X <;> simp [h] <;> exact Q.eq_refl _))
                      (Q.eq_symm (sumQ_filter_eq_if U (fun d => decide (d ∈ X)) _))
                  have hUX : U.filter (fun d => decide (d ∈ X)) = X := by
                    apply powerset_ext hU (filter_mem_powerset U _) hv'.hX_pow
                    intro z; simp only [List.mem_filter, decide_eq_true_eq]
                    exact ⟨fun h => h.2, fun h => ⟨powerset_subset hv'.hX_pow z h, h⟩⟩
                  rw [hUX] at s2; exact Q.eq_trans s1 s2
                have hfact_n : fact U.length = U.length * fact (U.length - 1) := fact_eq_mul_pred hUpos
                have hterm_d : ∀ d, d ∈ X →
                    Q.divNat (sumQ (perms (U.erase d)) (fun σ => if hitsChain U calX' (d :: σ) then (1 : Q) else 0)) (fact U.length) (fact_pos _) ≈
                    Q.divNat hVal U.length hUpos := by
                  intro d hdX
                  have hdU := powerset_subset hv'.hX_pow d hdX
                  have hlen_d : (U.erase d).length = U.length - 1 := length_erase_of_mem' hdU
                  have h1 : Q.divNat (sumQ (perms (U.erase d)) (fun σ => if hitsChain U calX' (d :: σ) then (1 : Q) else 0)) (fact U.length) (fact_pos _) ≈
                      Q.divNat (hElem U calX' d) U.length hUpos := by
                    unfold hElem
                    let S := sumQ (perms (U.erase d)) (fun σ => if hitsChain U calX' (d :: σ) then (1 : Q) else 0)
                    show S.num * ((S.den * fact (U.erase d).length * U.length : Nat) : Int) = S.num * ((S.den * fact U.length : Nat) : Int)
                    rw [hlen_d, hfact_n]; simp only [Int.natCast_mul]; ac_rfl
                  exact Q.eq_trans h1 (Q_divNat_congr hUpos hUpos (hns.2.2.2 d hdX) rfl)
                have hpull1 : Q.divNat (sumQ X (fun d => sumQ (perms (U.erase d)) (fun σ => if hitsChain U calX' (d :: σ) then (1 : Q) else 0))) (fact U.length) (fact_pos _) ≈
                    sumQ X (fun d => Q.divNat (sumQ (perms (U.erase d)) (fun σ => if hitsChain U calX' (d :: σ) then (1 : Q) else 0)) (fact U.length) (fact_pos _)) :=
                  Q.eq_trans (Q.divNat_eq_mul_inv _ _ _) (Q.eq_trans (Q.eq_symm (sumQ_mul_right X _ _))
                    (sumQ_congr (fun d _ => Q.eq_symm (Q.divNat_eq_mul_inv _ _ _))))
                have hconst_x : sumQ X (fun _ => Q.divNat hVal U.length hUpos) ≈ x * hVal := by
                  refine Q.eq_trans (sumQ_const X _) ?_
                  show ((X.length : Int) * hVal.num) * ((U.length * hVal.den : Nat) : Int) =
                       ((X.length : Int) * hVal.num) * ((1 * (hVal.den * U.length) : Nat) : Int)
                  simp only [Nat.one_mul, Int.natCast_mul]; ac_rfl
                exact Q.eq_trans (Q_divNat_congr (fact_pos _) (fact_pos _) (Q.eq_trans hdecomp hfiltX) rfl)
                  (Q.eq_trans hpull1 (Q.eq_trans (sumQ_congr hterm_d) hconst_x))
              have hsum2 := Q.eq_trans (sumQ_congr h2way) (sumQ_add _ _ _)
              have hdiv2 : alphaO U X calX' ≈
                  Q.divNat (sumQ (perms U) (fun π =>
                    if (match π with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) && hitsChain U calX' π then 1 else 0)) (fact U.length) (fact_pos _) +
                  x * hVal :=
                Q.eq_trans (Q_divNat_congr (fact_pos _) (fact_pos _) hsum2 rfl)
                  (Q.eq_trans (Q.divNat_add _ _ _ _)
                    (Q.add_congr (Q.eq_refl _) (Q.eq_trans (Q_divNat_congr (fact_pos _) (fact_pos _) hsw_X rfl) hxh_eq)))
              exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ (x * hVal))) (Q.sub_congr (Q.eq_symm hdiv2) (Q.eq_refl _))
            -- Combine hB_OO and hX_OO via hdisj_hit.
            have hsplit_OO : sumQ (perms U) (fun π =>
                  if (match π with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) && hitsChain U calX_base π then (1 : Q) else 0) ≈
                sumQ (perms U) (fun π =>
                  if (match π with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) && hitsChain U B_fam π then 1 else 0) +
                sumQ (perms U) (fun π =>
                  if (match π with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) && hitsChain U calX' π then 1 else 0) := by
              refine Q.eq_trans (sumQ_congr (fun π hπ => ?_)) (sumQ_add _ _ _)
              cases hb : (match π with | o1 :: o2 :: _ => decide (o1 ∈ O_el) && decide (o2 ∈ O_el) | _ => false) with
              | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact Q.eq_symm (Q.add_zero 0)
              | true => simp only [Bool.true_and]; exact hdisj_hit π hπ
            rw [hheff_eq]
            exact Q.eq_trans hLHS_eq (Q.eq_trans (Q_divNat_congr (fact_pos _) (fact_pos _) hsplit_OO rfl)
              (Q.eq_trans (Q.divNat_add _ _ _ _) (Q.add_congr hB_OO hX_OO)))
        -- STEP E: Exact Jensen bound on child μ'_d minus parent d_0 and (1 - x) * μ_d.
        have hmu_child_bound :
            Q.divNat (sumQ O_el (fun o =>
              (1 - Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos) * muD (U.erase o) X' (calX_child o))) U.length hUpos -
            Q.divNat (sumQ A_el (fun e => gamma U F [e] * (1 - gamma U F [e]))) U.length hUpos -
            (1 - x) * muD U X calX' ≤
            (-(gbar * xp) + gbar * Q.divNat r (U.length - 1) hnm1_pos) +
            (-(x * heff * (a + x * heff)) + x * heff * Q.divNat r (U.length - 1) hnm1_pos) := by
          -- Notice 1 - x'_fin = (O_el.length - 1) / (U.length - 1).
          have h1xp_fin : 1 - Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos ≈
              Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos := by
            show (1 * ((U.length - 1 : Nat) : Int) - (X'.length : Int) * 1) * ((U.length - 1 : Nat) : Int) =
                 ((O_el.length - 1 : Nat) : Int) * ((1 * (U.length - 1) : Nat) : Int)
            simp only [Nat.one_mul, Int.one_mul, Int.mul_one]
            have : ((U.length - 1 : Nat) : Int) - (X'.length : Int) = ((O_el.length - 1 : Nat) : Int) := by omega
            rw [this]
          -- Split sumQ X' into sumQ X + sumQ A_el.
          have hX'_perm : X'.Perm (X ++ A_el) := by
            have hnd : (X ++ A_el).Nodup := by
              rw [List.nodup_append]; refine ⟨powerset_nodup_elem hU hv'.hX_pow, powerset_nodup_elem hU hA_pow, ?_⟩
              intro z hzX w hwA heq; subst heq; exact hA_disj_X z hwA hzX
            rw [perm_ext_iff_of_nodup' (hU.filter _) hnd]
            intro z; simp only [List.mem_filter, List.mem_append, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨fun h => h.2, fun h => ⟨h.elim (powerset_subset hv'.hX_pow z) (powerset_subset hA_pow z), h⟩⟩
          -- Rewrite child μ'_d sum as sum over A_el + sum over X (each elementwise)
          have hchild_split :
              Q.divNat (sumQ O_el (fun o =>
                (1 - Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos) * muD (U.erase o) X' (calX_child o))) U.length hUpos ≈
              sumQ A_el (fun e => Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) e * (1 - hElem (U.erase o) (calX_child o) e)))
                  (U.length - 1) hnm1_pos) U.length hUpos) +
              sumQ X (fun d => Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) d * (1 - hElem (U.erase o) (calX_child o) d)))
                  (U.length - 1) hnm1_pos) U.length hUpos) := by
            -- Pull out scalar factor, swap O_el with X', split X' = X ++ A_el.
            let cF := Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos
            have ho_eq : ∀ o, o ∈ O_el →
                (1 - Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos) * muD (U.erase o) X' (calX_child o) ≈
                cF * Q.divNat (sumQ X' (fun z => hElem (U.erase o) (calX_child o) z * (1 - hElem (U.erase o) (calX_child o) z)))
                  (U.length - 1) hnm1_pos := by
              intro o hoO
              have hlen_o : (U.erase o).length = U.length - 1 := length_erase_of_mem' (List.mem_filter.mp hoO).1
              have hpos_o : 0 < (U.erase o).length := by omega
              unfold muD; simp only [hpos_o, ↓reduceDIte]
              exact Q.mul_congr h1xp_fin (Q_divNat_congr hpos_o hnm1_pos (Q.eq_refl _) hlen_o)
            -- Swap O_el and X' inside sum.
            have hswap_all : Q.divNat (sumQ O_el (fun o => cF * Q.divNat
                  (sumQ X' (fun z => hElem (U.erase o) (calX_child o) z * (1 - hElem (U.erase o) (calX_child o) z))) (U.length - 1) hnm1_pos)) U.length hUpos ≈
                sumQ X' (fun z => Q.divNat (cF * Q.divNat
                  (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) z * (1 - hElem (U.erase o) (calX_child o) z))) (U.length - 1) hnm1_pos) U.length hUpos) := by
              let f := fun o z => hElem (U.erase o) (calX_child o) z * (1 - hElem (U.erase o) (calX_child o) z)
              let sc := cF * Q.mk' 1 (U.length - 1) hnm1_pos * Q.mk' 1 U.length hUpos
              have hL : Q.divNat (sumQ O_el (fun o => cF * Q.divNat (sumQ X' (f o)) (U.length - 1) hnm1_pos)) U.length hUpos ≈
                  sc * sumQ O_el (fun o => sumQ X' (f o)) := by
                have a1 : ∀ o, o ∈ O_el → cF * Q.divNat (sumQ X' (f o)) (U.length - 1) hnm1_pos ≈
                    (cF * Q.mk' 1 (U.length - 1) hnm1_pos) * sumQ X' (f o) := fun o _ =>
                  Q.eq_trans (Q.mul_congr (Q.eq_refl cF) (Q.divNat_eq_mul_inv _ _ _))
                    (Q.eq_trans (Q.mul_congr (Q.eq_refl cF) (Q.mul_comm _ _)) (Q.eq_symm (Q.mul_assoc cF _ _)))
                exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
                  (Q.eq_trans (Q.mul_congr (Q.eq_trans (sumQ_congr a1) (sumQ_mul_left O_el _ _)) (Q.eq_refl _))
                  (Q.eq_trans (Q.mul_comm _ (Q.mk' 1 U.length hUpos))
                  (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
                    (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)))))
              have hR : sumQ X' (fun z => Q.divNat (cF * Q.divNat (sumQ O_el (fun o => f o z)) (U.length - 1) hnm1_pos) U.length hUpos) ≈
                  sc * sumQ X' (fun z => sumQ O_el (fun o => f o z)) := by
                have a1 : ∀ z, z ∈ X' → Q.divNat (cF * Q.divNat (sumQ O_el (fun o => f o z)) (U.length - 1) hnm1_pos) U.length hUpos ≈
                    sc * sumQ O_el (fun o => f o z) := fun z _ =>
                  Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
                    (Q.eq_trans (Q.mul_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl cF) (Q.divNat_eq_mul_inv _ _ _))
                      (Q.eq_trans (Q.mul_congr (Q.eq_refl cF) (Q.mul_comm _ _)) (Q.eq_symm (Q.mul_assoc cF _ _)))) (Q.eq_refl _))
                    (Q.eq_trans (Q.mul_comm _ (Q.mk' 1 U.length hUpos))
                    (Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
                      (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _)))))
                exact Q.eq_trans (sumQ_congr a1) (sumQ_mul_left X' sc _)
              exact Q.eq_trans hL (Q.eq_trans (Q.mul_congr (Q.eq_refl sc) (sumQ_swap O_el X' f)) (Q.eq_symm hR))
            exact Q.eq_trans (Q_divNat_congr hUpos hUpos (sumQ_congr ho_eq) rfl)
              (Q.eq_trans hswap_all (Q.eq_trans (sumQ_perm hX'_perm _) (Q.eq_trans (sumQ_append X A_el _) (Q.add_comm _ _))))
          -- Bound A_el part using jensen_variance_single_step.
          have hA_part :
              sumQ A_el (fun e => Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) e * (1 - hElem (U.erase o) (calX_child o) e)))
                  (U.length - 1) hnm1_pos) U.length hUpos) -
              Q.divNat (sumQ A_el (fun e => gamma U F [e] * (1 - gamma U F [e]))) U.length hUpos ≤
              -(gbar * xp) + gbar * Q.divNat r (U.length - 1) hnm1_pos := by
            have hpullA : Q.divNat (sumQ A_el (fun e => gamma U F [e] * (1 - gamma U F [e]))) U.length hUpos ≈
                sumQ A_el (fun e => Q.divNat (gamma U F [e] * (1 - gamma U F [e])) U.length hUpos) :=
              Q.eq_trans (Q.divNat_eq_mul_inv _ _ _) (Q.eq_trans (Q.eq_symm (sumQ_mul_right A_el _ _))
                (sumQ_congr (fun e _ => Q.eq_symm (Q.divNat_eq_mul_inv _ _ _))))
            -- Exact identity: (m/(n-1) - 1) ≈ -xp + r/(n-1).
            have hratio_A : Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos - 1 ≈
                (-xp) + Q.divNat r (U.length - 1) hnm1_pos := by
              have h1 : (-xp) + Q.divNat r (U.length - 1) hnm1_pos ≈
                  (-Q.mk' (X'.length : Int) U.length hUpos) + Q.divNat (Q.mk' (O_el.length : Int) U.length hUpos) (U.length - 1) hnm1_pos :=
                Q.add_congr (Q.neg_congr hxp_eq) (Q_divNat_congr hnm1_pos hnm1_pos hr_eq rfl)
              have h2 : Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos - 1 ≈
                  (-Q.mk' (X'.length : Int) U.length hUpos) + Q.divNat (Q.mk' (O_el.length : Int) U.length hUpos) (U.length - 1) hnm1_pos := by
                show ((O_el.length : Int) * 1 - 1 * ((U.length - 1 : Nat) : Int)) * ((U.length * (U.length * (U.length - 1)) : Nat) : Int) =
                     ((-(X'.length : Int)) * ((U.length * (U.length - 1) : Nat) : Int) + (O_el.length : Int) * (U.length : Int)) *
                       (((U.length - 1) * 1 : Nat) : Int)
                simp only [Nat.mul_one, Int.one_mul, Int.mul_one, Int.natCast_mul, Int.sub_mul, Int.add_mul, Int.neg_mul]
                have hX'O : (X'.length : Int) + (O_el.length : Int) = (U.length : Int) := by omega
                have hU1 : ((U.length - 1 : Nat) : Int) = (U.length : Int) - 1 := by omega
                -- Simplify: (O - (U - 1)) * U = -X' * (U - 1) + O
                have hkey : ((O_el.length : Int) - ((U.length - 1 : Nat) : Int)) * (U.length : Int) =
                            -(X'.length : Int) * ((U.length - 1 : Nat) : Int) + (O_el.length : Int) := by
                  have hneg : -(X'.length : Int) * ((U.length : Int) - 1) = -((X'.length : Int) * (U.length : Int)) + (X'.length : Int) := by
                    rw [Int.neg_mul, Int.mul_sub, Int.mul_one, Int.neg_sub]; omega
                  rw [hU1, hneg]; simp only [Int.sub_mul, Int.one_mul]
                  have : (X'.length : Int) * (U.length : Int) + (O_el.length : Int) * (U.length : Int) = (U.length : Int) * (U.length : Int) := by
                    rw [← Int.add_mul, hX'O]
                  omega
                have hL : (O_el.length : Int) * (↑U.length * (↑U.length * ↑(U.length - 1))) -
                          ↑(U.length - 1) * (↑U.length * (↑U.length * ↑(U.length - 1))) =
                          (((O_el.length : Int) - ↑(U.length - 1)) * ↑U.length) * (↑U.length * ↑(U.length - 1)) := by
                  rw [Int.sub_mul, Int.sub_mul]; congr 1 <;> ac_rfl
                have hR : -((X'.length : Int) * (↑U.length * ↑(U.length - 1)) * ↑(U.length - 1)) +
                          (O_el.length : Int) * ↑U.length * ↑(U.length - 1) =
                          (-(X'.length : Int) * ↑(U.length - 1) + (O_el.length : Int)) * (↑U.length * ↑(U.length - 1)) := by
                  rw [Int.add_mul, Int.neg_mul, Int.neg_mul]; congr 1
                  · congr 1; ac_rfl
                  · ac_rfl
                rw [hL, hR, hkey]
              exact Q.eq_trans h2 (Q.eq_symm h1)
            have hper_e : ∀ e, e ∈ A_el →
                Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                  Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) e * (1 - hElem (U.erase o) (calX_child o) e)))
                    (U.length - 1) hnm1_pos) U.length hUpos -
                Q.divNat (gamma U F [e] * (1 - gamma U F [e])) U.length hUpos ≤
                Q.divNat (gamma U F [e]) U.length hUpos * ((-xp) + Q.divNat r (U.length - 1) hnm1_pos) := by
              intro e heA
              have hjen := jensen_variance_single_step O_el (fun o => hElem (U.erase o) (calX_child o) e)
                U.length hUge2 hOpos (powerset_length_le hO_pow) (fun o _ => hElem_bounds _ _ _)
              have hge := hgamma_e_avg e heA
              have hjen' : Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                  Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) e * (1 - hElem (U.erase o) (calX_child o) e)))
                    (U.length - 1) hnm1_pos) U.length hUpos ≤
                  Q.divNat (gamma U F [e] * (Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos - gamma U F [e])) U.length hUpos :=
                Q.le_congr (Q.eq_refl _)
                  (Q_divNat_congr hUpos hUpos (Q.mul_congr (Q.eq_symm hge) (Q.sub_congr (Q.eq_refl _) (Q.eq_symm hge))) rfl) hjen
              have hsub_eq : Q.divNat (gamma U F [e] * (Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos - gamma U F [e])) U.length hUpos -
                  Q.divNat (gamma U F [e] * (1 - gamma U F [e])) U.length hUpos ≈
                  Q.divNat (gamma U F [e]) U.length hUpos * ((-xp) + Q.divNat r (U.length - 1) hnm1_pos) := by
                let g := gamma U F [e]
                let M := Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos
                have hdiff : g * (M - g) - g * (1 - g) ≈ g * (M - 1) := by
                  have h1 : (M - g) - (1 - g) ≈ M - 1 := by
                    have ha : (M - 1) + (1 - g) ≈ M - g := by
                      have s1 : (M - 1) + (1 - g) + g ≈ M :=
                        Q.eq_trans (Q.add_assoc (M - 1) (1 - g) g)
                          (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.sub_add_cancel 1 g)) (Q.sub_add_cancel M 1))
                      exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ g)) (Q.sub_congr s1 (Q.eq_refl g))
                    exact Q.eq_symm (Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ (1 - g))) (Q.sub_congr ha (Q.eq_refl _)))
                  exact Q.eq_trans (Q.eq_symm (Q.mul_sub g (M - g) (1 - g))) (Q.mul_congr (Q.eq_refl g) h1)
                have s1 : Q.divNat (g * (M - g)) U.length hUpos - Q.divNat (g * (1 - g)) U.length hUpos ≈
                    Q.divNat (g * (M - g) - g * (1 - g)) U.length hUpos :=
                  Q.eq_trans (Q.sub_congr (Q.divNat_eq_mul_inv _ _ _) (Q.divNat_eq_mul_inv _ _ _))
                    (Q.eq_trans (Q.eq_symm (Q.sub_mul _ _ _)) (Q.eq_symm (Q.divNat_eq_mul_inv _ _ _)))
                have s2 : Q.divNat (g * (M - 1)) U.length hUpos ≈ Q.divNat g U.length hUpos * (M - 1) :=
                  Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
                    (Q.eq_trans (Q.mul_assoc g (M - 1) (Q.mk' 1 U.length hUpos))
                    (Q.eq_trans (Q.mul_congr (Q.eq_refl g) (Q.mul_comm (M - 1) _))
                    (Q.eq_trans (Q.eq_symm (Q.mul_assoc g _ (M - 1)))
                      (Q.mul_congr (Q.eq_symm (Q.divNat_eq_mul_inv g U.length hUpos)) (Q.eq_refl _)))))
                exact Q.eq_trans s1 (Q.eq_trans (Q_divNat_congr hUpos hUpos hdiff rfl)
                  (Q.eq_trans s2 (Q.mul_congr (Q.eq_refl _) hratio_A)))
              exact Q.le_congr (Q.eq_refl _) hsub_eq (Q.sub_le_sub hjen' (Q.le_refl _))
            have hsumA := sumQ_le_sumQ hper_e
            have hL_eq : sumQ A_el (fun e => Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) e * (1 - hElem (U.erase o) (calX_child o) e)))
                  (U.length - 1) hnm1_pos) U.length hUpos -
                Q.divNat (gamma U F [e] * (1 - gamma U F [e])) U.length hUpos) ≈
                sumQ A_el (fun e => Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                  Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) e * (1 - hElem (U.erase o) (calX_child o) e)))
                    (U.length - 1) hnm1_pos) U.length hUpos) -
                Q.divNat (sumQ A_el (fun e => gamma U F [e] * (1 - gamma U F [e]))) U.length hUpos :=
              Q.eq_trans (sumQ_sub A_el _ _) (Q.sub_congr (Q.eq_refl _) (Q.eq_symm hpullA))
            have hR_eq : sumQ A_el (fun e => Q.divNat (gamma U F [e]) U.length hUpos * ((-xp) + Q.divNat r (U.length - 1) hnm1_pos)) ≈
                -(gbar * xp) + gbar * Q.divNat r (U.length - 1) hnm1_pos := by
              have hgb : sumQ A_el (fun e => Q.divNat (gamma U F [e]) U.length hUpos) ≈ gbar :=
                Q.eq_trans (sumQ_congr (fun e _ => Q.divNat_eq_mul_inv (gamma U F [e]) U.length hUpos))
                  (Q.eq_trans (sumQ_mul_right A_el _ _) (Q.eq_symm (Q.divNat_eq_mul_inv _ U.length hUpos)))
              exact Q.eq_trans (sumQ_mul_right A_el _ _)
                (Q.eq_trans (Q.mul_congr hgb (Q.eq_refl _))
                  (Q.eq_trans (Q.mul_add gbar (-xp) _) (Q.add_congr (Q.mul_neg gbar xp) (Q.eq_refl _))))
            exact Q.le_congr hL_eq hR_eq hsumA
          -- Bound X part (both singletons and no-singleton cases)
          have hX_part :
              sumQ X (fun d => Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) d * (1 - hElem (U.erase o) (calX_child o) d)))
                  (U.length - 1) hnm1_pos) U.length hUpos) -
              (1 - x) * muD U X calX' ≤
              -(x * heff * (a + x * heff)) + x * heff * Q.divNat r (U.length - 1) hnm1_pos := by
            cases hisS : isSing with
            | true =>
              -- Singletons case: calX_base = B_fam, which is disjoint from X, so hElem (U.erase o) (calX_child o) d = 0 for all d ∈ X.
              have hsp := hsing_spec hisS
              have hheff0 : heff = 0 := by simp [heff, hisS]
              have hhd0 : ∀ o, o ∈ O_el → ∀ d, d ∈ X → hElem (U.erase o) (calX_child o) d ≈ 0 := by
                intro o hoO d hdX
                have hoU := (List.mem_filter.mp hoO).1
                have hdU := powerset_subset hv'.hX_pow d hdX
                have hdo : d ≠ o := by
                  have := (List.mem_filter.mp hoO).2
                  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
                  exact fun h => this.1 (h ▸ hdX)
                have hd_in_Uo : d ∈ U.erase o := (mem_erase_of_ne' hdo).mpr hdU
                unfold hElem
                have hall0 : ∀ τ, τ ∈ perms ((U.erase o).erase d) → hitsChain (U.erase o) (calX_child o) (d :: τ) = false := by
                  intro τ hτ
                  have hπo : (d :: τ) ∈ perms (U.erase o) :=
                    (mem_perms_iff _ _).mpr ((List.Perm.cons d ((mem_perms_iff _ _).mp hτ)).trans (perm_cons_erase' hd_in_Uo).symm)
                  cases hb : hitsChain (U.erase o) (calX_child o) (d :: τ) with
                  | false => rfl
                  | true =>
                    exfalso
                    unfold hitsChain at hb
                    rcases List.any_eq_true.mp hb with ⟨E', hE'f, hon'⟩
                    rcases List.mem_filter.mp hE'f with ⟨hE'p, hcb⟩
                    unfold calX_child calX_base at hcb; simp only [hisS, ↓reduceIte] at hcb
                    have hFE : F (insU U o E') = true := by simp only [B_fam, Bool.and_eq_true] at hcb; exact hcb.1.1
                    have hE2 : 2 ≤ (insU U o E').length := by simp only [B_fam, Bool.and_eq_true, decide_eq_true_eq] at hcb; exact hcb.1.2
                    have hE'ne : E' ≠ [] := by
                      intro hnil; rw [length_insU hU hoU hE'p] at hE2; rw [hnil] at hE2; simp at hE2
                    have hdE' : d ∈ E' := ((onChain_cons_iff (hU.erase o) hπo hE'p hE'ne).mp hon').1
                    have hdE : d ∈ insU U o E' := (mem_insU_iff hoU hE'p d).mpr (Or.inr hdE')
                    exact hv'.hF_disj (insU U o E') (insU_mem_powerset U o E') hFE d hdE hdX
                have hz : sumQ (perms ((U.erase o).erase d)) (fun τ => if hitsChain (U.erase o) (calX_child o) (d :: τ) then (1 : Q) else 0) ≈ 0 :=
                  Q.eq_trans (sumQ_congr (fun τ hτ => by rw [hall0 τ hτ]; exact Q.eq_refl 0)) (sumQ_zero _)
                exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _) (Q.eq_trans (Q.mul_congr hz (Q.eq_refl _)) (Q.zero_mul _))
              have hL0 : sumQ X (fun d => Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                  Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) d * (1 - hElem (U.erase o) (calX_child o) d)))
                    (U.length - 1) hnm1_pos) U.length hUpos) ≈ 0 := by
                refine Q.eq_trans (sumQ_congr (fun d hdX => ?_)) (sumQ_zero X)
                have hinner0 : sumQ O_el (fun o => hElem (U.erase o) (calX_child o) d * (1 - hElem (U.erase o) (calX_child o) d)) ≈ 0 :=
                  Q.eq_trans (sumQ_congr (fun o hoO => Q.eq_trans (Q.mul_congr (hhd0 o hoO d hdX) (Q.eq_refl _)) (Q.zero_mul _))) (sumQ_zero O_el)
                have hd1 : Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) d * (1 - hElem (U.erase o) (calX_child o) d))) (U.length - 1) hnm1_pos ≈ 0 :=
                  Q.eq_trans (Q.divNat_eq_mul_inv _ _ _) (Q.eq_trans (Q.mul_congr hinner0 (Q.eq_refl _)) (Q.zero_mul _))
                exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
                  (Q.eq_trans (Q.mul_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl _) hd1) (Q.mul_zero _)) (Q.eq_refl _)) (Q.zero_mul _))
              have hsub0 : sumQ X (fun d => Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                  Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) d * (1 - hElem (U.erase o) (calX_child o) d)))
                    (U.length - 1) hnm1_pos) U.length hUpos) - (1 - x) * muD U X calX' ≈ 0 :=
                Q.eq_trans (Q.sub_congr hL0 (Q.eq_trans (Q.mul_congr (Q.eq_refl (1 - x)) hsp.2.1) (Q.mul_zero _))) (Q.sub_self 0)
              have hR0 : -(x * heff * (a + x * heff)) + x * heff * Q.divNat r (U.length - 1) hnm1_pos ≈ 0 := by
                rw [hheff0]
                have hz1 : x * 0 ≈ 0 := Q.mul_zero x
                have hz2 : -(x * 0 * (a + x * 0)) ≈ 0 :=
                  Q.eq_trans (Q.neg_congr (Q.eq_trans (Q.mul_congr hz1 (Q.eq_refl _)) (Q.zero_mul _))) (by decide)
                have hz3 : x * 0 * Q.divNat r (U.length - 1) hnm1_pos ≈ 0 :=
                  Q.eq_trans (Q.mul_congr hz1 (Q.eq_refl _)) (Q.zero_mul _)
                exact Q.eq_trans (Q.add_congr hz2 hz3) (Q.add_zero 0)
              exact Q.le_of_eq (Q.eq_trans hsub0 (Q.eq_symm hR0))
            | false =>
              -- No-singleton case: uniform hElem U calX' d ≈ hVal.
              have hns := hns_spec hisS
              have hheff_eq : heff = hVal := by simp [heff, hisS]
              rw [hheff_eq]
              -- Exact ratio identity: m/(n-1) - (1 - x) ≈ -a + r/(n-1).
              have hratio_X : Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos - (1 - x) ≈
                  (-a) + Q.divNat r (U.length - 1) hnm1_pos := by
                have h1 : (-a) + Q.divNat r (U.length - 1) hnm1_pos ≈
                    (-a) + Q.divNat (Q.mk' (O_el.length : Int) U.length hUpos) (U.length - 1) hnm1_pos :=
                  Q.add_congr (Q.eq_refl _) (Q_divNat_congr hnm1_pos hnm1_pos hr_eq rfl)
                have h1x_eq : 1 - x ≈ Q.mk' ((U.length - X.length : Nat) : Int) U.length hUpos := by
                  have hXle := powerset_length_le hv'.hX_pow
                  show (1 * (U.length : Int) - (X.length : Int) * 1) * (U.length : Int) =
                       ((U.length - X.length : Nat) : Int) * ((1 * U.length : Nat) : Int)
                  simp only [Nat.one_mul, Int.one_mul, Int.mul_one]
                  have : ((U.length - X.length : Nat) : Int) = (U.length : Int) - (X.length : Int) := by omega
                  rw [this]
                have h2 : Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos - Q.mk' ((U.length - X.length : Nat) : Int) U.length hUpos ≈
                    (-a) + Q.divNat (Q.mk' (O_el.length : Int) U.length hUpos) (U.length - 1) hnm1_pos := by
                  show ((O_el.length : Int) * (U.length : Int) - ((U.length - X.length : Nat) : Int) * ((U.length - 1 : Nat) : Int)) *
                         ((U.length * (U.length * (U.length - 1)) : Nat) : Int) =
                       ((-(A_el.length : Int)) * ((U.length * (U.length - 1) : Nat) : Int) + (O_el.length : Int) * (U.length : Int)) *
                         (((U.length - 1) * U.length : Nat) : Int)
                  simp only [Int.natCast_mul, Int.sub_mul, Int.add_mul, Int.neg_mul]
                  have hXAO : (X.length : Int) + (A_el.length : Int) + (O_el.length : Int) = (U.length : Int) := by omega
                  have hUX : ((U.length - X.length : Nat) : Int) = (A_el.length : Int) + (O_el.length : Int) := by omega
                  have hU1 : ((U.length - 1 : Nat) : Int) = (U.length : Int) - 1 := by omega
                  have hkey : (O_el.length : Int) * (U.length : Int) - ((U.length - X.length : Nat) : Int) * ((U.length - 1 : Nat) : Int) =
                              -(A_el.length : Int) * ((U.length - 1 : Nat) : Int) + (O_el.length : Int) := by
                    have hneg : -(A_el.length : Int) * ((U.length : Int) - 1) = -((A_el.length : Int) * (U.length : Int)) + (A_el.length : Int) := by
                      rw [Int.neg_mul, Int.mul_sub, Int.mul_one, Int.neg_sub]; omega
                    rw [hUX, hU1, hneg]; simp only [Int.add_mul, Int.mul_sub, Int.mul_one]; omega
                  have hL : (O_el.length : Int) * ↑U.length * (↑U.length * (↑U.length * ↑(U.length - 1))) -
                            ↑(U.length - X.length) * ↑(U.length - 1) * (↑U.length * (↑U.length * ↑(U.length - 1))) =
                            ((O_el.length : Int) * ↑U.length - ↑(U.length - X.length) * ↑(U.length - 1)) *
                              (↑U.length * (↑U.length * ↑(U.length - 1))) := by
                    rw [Int.sub_mul]
                  have hR : -((A_el.length : Int) * (↑U.length * ↑(U.length - 1)) * (↑(U.length - 1) * ↑U.length)) +
                            (O_el.length : Int) * ↑U.length * (↑(U.length - 1) * ↑U.length) =
                            (-(A_el.length : Int) * ↑(U.length - 1) + (O_el.length : Int)) *
                              (↑U.length * (↑U.length * ↑(U.length - 1))) := by
                    rw [Int.add_mul, Int.neg_mul, Int.neg_mul]; congr 1
                    · congr 1; ac_rfl
                    · ac_rfl
                  rw [hL, hR, hkey]
                exact Q.eq_trans (Q.sub_congr (Q.eq_refl _) h1x_eq) (Q.eq_trans h2 (Q.eq_symm h1))
              have hper_d : ∀ d, d ∈ X →
                  Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                    Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) d * (1 - hElem (U.erase o) (calX_child o) d)))
                      (U.length - 1) hnm1_pos) U.length hUpos -
                  (1 - x) * Q.divNat (hElem U calX' d * (1 - hElem U calX' d)) U.length hUpos ≤
                  Q.divNat hVal U.length hUpos * ((-(a + x * hVal)) + Q.divNat r (U.length - 1) hnm1_pos) := by
                intro d hdX
                have hjen := jensen_variance_single_step O_el (fun o => hElem (U.erase o) (calX_child o) d)
                  U.length hUge2 hOpos (powerset_length_le hO_pow) (fun o _ => hElem_bounds _ _ _)
                have hhd := Q.eq_trans (Q.eq_symm (hh_d_avg hisS d hdX)) (hns.2.2.2 d hdX)
                have hjen' : Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                    Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) d * (1 - hElem (U.erase o) (calX_child o) d)))
                      (U.length - 1) hnm1_pos) U.length hUpos ≤
                    Q.divNat (hVal * (Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos - hVal)) U.length hUpos :=
                  Q.le_congr (Q.eq_refl _)
                    (Q_divNat_congr hUpos hUpos (Q.mul_congr hhd (Q.sub_congr (Q.eq_refl _) hhd)) rfl) hjen
                have hpar_eq : (1 - x) * Q.divNat (hElem U calX' d * (1 - hElem U calX' d)) U.length hUpos ≈
                    Q.divNat (hVal * ((1 - x) * (1 - hVal))) U.length hUpos := by
                  have hc1 := Q.mul_congr (hns.2.2.2 d hdX) (Q.sub_congr (Q.eq_refl 1) (hns.2.2.2 d hdX))
                  have h1 : (1 - x) * Q.divNat (hVal * (1 - hVal)) U.length hUpos ≈
                            Q.divNat (hVal * ((1 - x) * (1 - hVal))) U.length hUpos := by
                    have a1 := Q.mul_congr (Q.eq_refl (1 - x)) (Q.divNat_eq_mul_inv (hVal * (1 - hVal)) U.length hUpos)
                    have a2 := Q.eq_symm (Q.mul_assoc (1 - x) (hVal * (1 - hVal)) (Q.mk' 1 U.length hUpos))
                    have a3 : (1 - x) * (hVal * (1 - hVal)) ≈ hVal * ((1 - x) * (1 - hVal)) :=
                      Q.eq_trans (Q.eq_symm (Q.mul_assoc (1 - x) hVal (1 - hVal)))
                        (Q.eq_trans (Q.mul_congr (Q.mul_comm (1 - x) hVal) (Q.eq_refl _)) (Q.mul_assoc hVal (1 - x) (1 - hVal)))
                    exact Q.eq_trans a1 (Q.eq_trans a2 (Q.eq_trans (Q.mul_congr a3 (Q.eq_refl _)) (Q.eq_symm (Q.divNat_eq_mul_inv _ U.length hUpos))))
                  exact Q.eq_trans (Q.mul_congr (Q.eq_refl (1 - x)) (Q_divNat_congr hUpos hUpos hc1 rfl)) h1
                have hsub_eq : Q.divNat (hVal * (Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos - hVal)) U.length hUpos -
                    Q.divNat (hVal * ((1 - x) * (1 - hVal))) U.length hUpos ≈
                    Q.divNat hVal U.length hUpos * ((-(a + x * hVal)) + Q.divNat r (U.length - 1) hnm1_pos) := by
                  let M := Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos
                  -- (M - h) - (1 - x)(1 - h) = (M - (1 - x)) - x*h ≈ (-a + r/(n-1)) - x*h = -(a + x*h) + r/(n-1)
                  have hmid : (M - hVal) - (1 - x) * (1 - hVal) ≈ (M - (1 - x)) - x * hVal := by
                    have h1 : (1 - x) * (1 - hVal) ≈ (1 - x) - (hVal - x * hVal) := by
                      have s1 := Q.eq_trans (Q.mul_sub (1 - x) 1 hVal) (Q.sub_congr (Q.mul_one _) (Q.eq_trans (Q.sub_mul 1 x hVal) (Q.sub_congr (Q.one_mul hVal) (Q.eq_refl _))))
                      exact s1
                    have h2 : (M - hVal) - ((1 - x) - (hVal - x * hVal)) ≈ (M - (1 - x)) - x * hVal := by
                      -- Prove by adding ((1-x) - (hVal - x*hVal)) to RHS.
                      have hadd : ((M - (1 - x)) - x * hVal) + ((1 - x) - (hVal - x * hVal)) ≈ M - hVal := by
                        have hc : (((M - (1 - x)) - x * hVal) + ((1 - x) - (hVal - x * hVal))) + hVal ≈ M := by
                          -- Clear denominators? No, 5 lines of add/sub.
                          have p1 : ((1 - x) - (hVal - x * hVal)) + hVal ≈ (1 - x) + x * hVal := by
                            have q1 : ((1 - x) + x * hVal) - hVal ≈ (1 - x) - (hVal - x * hVal) := by
                              have q2 : ((1 - x) - (hVal - x * hVal)) + hVal ≈ (1 - x) + x * hVal := by
                                have r1 : (hVal - x * hVal) + x * hVal ≈ hVal := Q.sub_add_cancel hVal (x * hVal)
                                have r2 : ((1 - x) - (hVal - x * hVal)) + ((hVal - x * hVal) + x * hVal) ≈ (1 - x) + x * hVal :=
                                  Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _)) (Q.add_congr (Q.sub_add_cancel _ _) (Q.eq_refl _))
                                exact Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_symm r1)) r2
                              exact Q.eq_symm (Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ hVal)) (Q.sub_congr q2 (Q.eq_refl hVal)))
                            exact Q.eq_trans (Q.add_congr (Q.eq_symm q1) (Q.eq_refl hVal)) (Q.sub_add_cancel _ hVal)
                          have p2 := Q.eq_trans (Q.add_assoc ((M - (1 - x)) - x * hVal) ((1 - x) - (hVal - x * hVal)) hVal)
                            (Q.add_congr (Q.eq_refl _) p1)
                          have p3 : ((M - (1 - x)) - x * hVal) + ((1 - x) + x * hVal) ≈ M :=
                            Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm (1 - x) (x * hVal)))
                              (Q.eq_trans (Q.eq_symm (Q.add_assoc _ (x * hVal) (1 - x)))
                              (Q.eq_trans (Q.add_congr (Q.sub_add_cancel (M - (1 - x)) (x * hVal)) (Q.eq_refl (1 - x)))
                                (Q.sub_add_cancel M (1 - x))))
                          exact Q.eq_trans p2 p3
                        exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ hVal)) (Q.sub_congr hc (Q.eq_refl hVal))
                      exact Q.eq_symm (Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ _)) (Q.sub_congr hadd (Q.eq_refl _)))
                    exact Q.eq_trans (Q.sub_congr (Q.eq_refl _) h1) h2
                  have hmid2 : ((-a) + Q.divNat r (U.length - 1) hnm1_pos) - x * hVal ≈
                      (-(a + x * hVal)) + Q.divNat r (U.length - 1) hnm1_pos := by
                    let R := Q.divNat r (U.length - 1) hnm1_pos
                    have hadd : ((-(a + x * hVal)) + R) + x * hVal ≈ (-a) + R := by
                      have s1 : (-(a + x * hVal)) + x * hVal ≈ -a := by
                        show ((-(a.num * (x * hVal).den + (x * hVal).num * a.den)) * (x * hVal).den +
                              (x * hVal).num * ((a.den * (x * hVal).den : Nat) : Int)) * a.den =
                             (-a.num) * (((a.den * (x * hVal).den) * (x * hVal).den : Nat) : Int)
                        simp only [Int.natCast_mul, Int.neg_add, Int.add_mul, Int.neg_mul]
                        have e1 : -((x * hVal).num * ↑a.den * ↑(x * hVal).den * ↑a.den) =
                                  -((x * hVal).num * (↑a.den * ↑(x * hVal).den) * ↑a.den) := by
                          congr 1; ac_rfl
                        have e2 : -(a.num * ↑(x * hVal).den * ↑(x * hVal).den * ↑a.den) =
                                  -(a.num * (↑a.den * ↑(x * hVal).den * ↑(x * hVal).den)) := by
                          congr 1; ac_rfl
                        rw [e1, e2]; omega
                      exact Q.eq_trans (Q.add_assoc _ R (x * hVal))
                        (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm R (x * hVal)))
                        (Q.eq_trans (Q.eq_symm (Q.add_assoc _ (x * hVal) R)) (Q.add_congr s1 (Q.eq_refl R))))
                    exact Q.eq_symm (Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ (x * hVal))) (Q.sub_congr hadd (Q.eq_refl _)))
                  have hdiff : hVal * (M - hVal) - hVal * ((1 - x) * (1 - hVal)) ≈
                      hVal * ((-(a + x * hVal)) + Q.divNat r (U.length - 1) hnm1_pos) :=
                    Q.eq_trans (Q.eq_symm (Q.mul_sub hVal _ _))
                      (Q.mul_congr (Q.eq_refl hVal) (Q.eq_trans hmid (Q.eq_trans (Q.sub_congr hratio_X (Q.eq_refl _)) hmid2)))
                  have s1 : Q.divNat (hVal * (M - hVal)) U.length hUpos - Q.divNat (hVal * ((1 - x) * (1 - hVal))) U.length hUpos ≈
                      Q.divNat (hVal * (M - hVal) - hVal * ((1 - x) * (1 - hVal))) U.length hUpos :=
                    Q.eq_trans (Q.sub_congr (Q.divNat_eq_mul_inv _ _ _) (Q.divNat_eq_mul_inv _ _ _))
                      (Q.eq_trans (Q.eq_symm (Q.sub_mul _ _ _)) (Q.eq_symm (Q.divNat_eq_mul_inv _ _ _)))
                  have s2 : Q.divNat (hVal * ((-(a + x * hVal)) + Q.divNat r (U.length - 1) hnm1_pos)) U.length hUpos ≈
                      Q.divNat hVal U.length hUpos * ((-(a + x * hVal)) + Q.divNat r (U.length - 1) hnm1_pos) :=
                    Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
                      (Q.eq_trans (Q.mul_assoc hVal _ _)
                      (Q.eq_trans (Q.mul_congr (Q.eq_refl hVal) (Q.mul_comm _ _))
                      (Q.eq_trans (Q.eq_symm (Q.mul_assoc hVal _ _))
                        (Q.mul_congr (Q.eq_symm (Q.divNat_eq_mul_inv hVal U.length hUpos)) (Q.eq_refl _)))))
                  exact Q.eq_trans s1 (Q.eq_trans (Q_divNat_congr hUpos hUpos hdiff rfl) s2)
                exact Q.le_congr (Q.sub_congr (Q.eq_refl _) (Q.eq_symm hpar_eq)) hsub_eq (Q.sub_le_sub hjen' (Q.le_refl _))
              have hsumX := sumQ_le_sumQ hper_d
              have hmuX : (1 - x) * muD U X calX' ≈
                  sumQ X (fun d => (1 - x) * Q.divNat (hElem U calX' d * (1 - hElem U calX' d)) U.length hUpos) := by
                unfold muD; simp only [hUpos, ↓reduceDIte]
                have s1 : Q.divNat (sumQ X (fun d => hElem U calX' d * (1 - hElem U calX' d))) U.length hUpos ≈
                    sumQ X (fun d => Q.divNat (hElem U calX' d * (1 - hElem U calX' d)) U.length hUpos) :=
                  Q.eq_trans (Q.divNat_eq_mul_inv _ _ _) (Q.eq_trans (Q.eq_symm (sumQ_mul_right X _ _))
                    (sumQ_congr (fun d _ => Q.eq_symm (Q.divNat_eq_mul_inv _ _ _))))
                exact Q.eq_trans (Q.mul_congr (Q.eq_refl (1 - x)) s1) (Q.eq_symm (sumQ_mul_left X (1 - x) _))
              have hL_eq := Q.eq_trans (sumQ_sub X
                  (fun d => Q.divNat (Q.mk' ((O_el.length - 1 : Nat) : Int) (U.length - 1) hnm1_pos *
                    Q.divNat (sumQ O_el (fun o => hElem (U.erase o) (calX_child o) d * (1 - hElem (U.erase o) (calX_child o) d)))
                      (U.length - 1) hnm1_pos) U.length hUpos)
                  (fun d => (1 - x) * Q.divNat (hElem U calX' d * (1 - hElem U calX' d)) U.length hUpos))
                (Q.sub_congr (Q.eq_refl _) (Q.eq_symm hmuX))
              have hxh_const : sumQ X (fun _ => Q.divNat hVal U.length hUpos) ≈ x * hVal := by
                refine Q.eq_trans (sumQ_const X _) ?_
                show ((X.length : Int) * hVal.num) * ((U.length * hVal.den : Nat) : Int) =
                     ((X.length : Int) * hVal.num) * ((1 * (hVal.den * U.length) : Nat) : Int)
                simp only [Nat.one_mul, Int.natCast_mul]; ac_rfl
              have hR_eq : sumQ X (fun _ => Q.divNat hVal U.length hUpos * ((-(a + x * hVal)) + Q.divNat r (U.length - 1) hnm1_pos)) ≈
                  -(x * hVal * (a + x * hVal)) + x * hVal * Q.divNat r (U.length - 1) hnm1_pos :=
                Q.eq_trans (sumQ_mul_right X _ _)
                  (Q.eq_trans (Q.mul_congr hxh_const (Q.eq_refl _))
                    (Q.eq_trans (Q.mul_add (x * hVal) (-(a + x * hVal)) _) (Q.add_congr (Q.mul_neg (x * hVal) (a + x * hVal)) (Q.eq_refl _))))
              exact Q.le_congr hL_eq hR_eq hsumX
          -- Combine hA_part and hX_part using hchild_split.
          have hcomb := Q.add_le_add hA_part hX_part
          have hL_rearr : ∀ p1 p2 q1 q2 : Q, (p1 - q1) + (p2 - q2) ≈ ((p1 + p2) - q1) - q2 := by
            intro p1 p2 q1 q2
            have ha : (((p1 - q1) + (p2 - q2)) + q2) + q1 ≈ p1 + p2 :=
              Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_assoc (p1 - q1) (p2 - q2) q2)
                (Q.add_congr (Q.eq_refl _) (Q.sub_add_cancel p2 q2))) (Q.eq_refl q1))
                (Q.eq_trans (Q.add_assoc (p1 - q1) p2 q1)
                (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm p2 q1))
                (Q.eq_trans (Q.eq_symm (Q.add_assoc (p1 - q1) q1 p2))
                  (Q.add_congr (Q.sub_add_cancel p1 q1) (Q.eq_refl p2)))))
            have hb : ((p1 - q1) + (p2 - q2)) + q2 ≈ (p1 + p2) - q1 :=
              Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ q1)) (Q.sub_congr ha (Q.eq_refl q1))
            exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ q2)) (Q.sub_congr hb (Q.eq_refl q2))
          exact Q.le_congr (Q.eq_trans (hL_rearr _ _ _ _) (Q.sub_congr (Q.sub_congr (Q.eq_symm hchild_split) (Q.eq_refl _)) (Q.eq_refl _)))
            (Q.eq_refl _) hcomb
        -- STEP F: Average child IH over o ∈ O_el, apply A(x'_fin) ≤ A(x'), cancel dFunc/muD/B_fam/alphaO, and close via finite_n_algebraic_closure.
        have hIH_avg : Q.divNat (sumQ O_el (fun o => lubell (U.erase o) (C_child o))) U.length hUpos ≤
            r * evalA xp +
            betaQ * (Q.divNat (sumQ O_el (fun o => dFunc (U.erase o) (C_child o))) U.length hUpos +
                     Q.divNat (sumQ O_el (fun o => (1 - Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos) * muD (U.erase o) X' (calX_child o))) U.length hUpos) -
            Q.divNat (sumQ O_el (fun o => alphaO (U.erase o) X' (calX_child o))) U.length hUpos +
            r * Q.divNat KErrQ np hnp := by
          -- First bound each o ∈ O_el by replacing evalA x'_fin ≤ evalA xp (since xp ≤ x'_fin)
          have hxp_le_fin : xp ≤ Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos :=
            Q.le_congr (Q.eq_symm hxp_eq) (Q.eq_refl _) (Q.mk'_le_mk'_of_den_le hnm1_pos hUpos (by omega))
          have hA_fin_le : evalA (Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos) ≤ evalA xp :=
            evalA_antitone hxp_le_fin
          have hper_o : ∀ o, o ∈ O_el →
              lubell (U.erase o) (C_child o) ≤
              evalA xp + betaQ * (dFunc (U.erase o) (C_child o) +
                (1 - Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos) * muD (U.erase o) X' (calX_child o)) -
                alphaO (U.erase o) X' (calX_child o) + Q.divNat KErrQ np hnp := by
            intro o hoO
            have hIH := hchild_IH o hoO
            have hlen_o : (U.erase o).length = U.length - 1 := length_erase_of_mem' (List.mem_filter.mp hoO).1
            have hUo_pos : 0 < (U.erase o).length := by omega
            have hxf_eq : Q.mk' (X'.length : Int) (U.erase o).length hUo_pos ≈ Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos := by
              show (X'.length : Int) * ((U.length - 1 : Nat) : Int) = (X'.length : Int) * ((U.erase o).length : Int)
              rw [hlen_o]
            have hA_o : evalA (Q.mk' (X'.length : Int) (U.erase o).length hUo_pos) ≤ evalA xp :=
              Q.le_trans (evalA_antitone (Q.le_of_eq (Q.eq_symm hxf_eq))) hA_fin_le
            have hmu_eq : (1 - Q.mk' (X'.length : Int) (U.erase o).length hUo_pos) * muD (U.erase o) X' (calX_child o) ≈
                (1 - Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos) * muD (U.erase o) X' (calX_child o) :=
              Q.mul_congr (Q.sub_congr (Q.eq_refl 1) hxf_eq) (Q.eq_refl _)
            exact Q.le_trans hIH (Q.add_le_add_right _ (Q.sub_le_sub
              (Q.add_le_add hA_o (Q.le_of_eq (Q.mul_congr (Q.eq_refl betaQ) (Q.add_congr (Q.eq_refl _) hmu_eq)))) (Q.le_refl _)))
          have hsum_le := Q.divNat_le_divNat U.length hUpos (sumQ_le_sumQ hper_o)
          -- Distribute (1/n) * sumQ O_el over the RHS.
          have hconst_r : ∀ c : Q, Q.divNat (sumQ O_el (fun _ => c)) U.length hUpos ≈ r * c := by
            intro c
            have s1 : Q.divNat (sumQ O_el (fun _ => c)) U.length hUpos ≈ (Q.ofNat O_el.length * Q.mk' 1 U.length hUpos) * c :=
              Q.eq_trans (Q.divNat_eq_mul_inv _ U.length hUpos)
                (Q.eq_trans (Q.mul_congr (sumQ_const O_el c) (Q.eq_refl _))
                (Q.eq_trans (Q.mul_assoc (Q.ofNat O_el.length) c _)
                (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_comm c _))
                  (Q.eq_symm (Q.mul_assoc (Q.ofNat O_el.length) _ c)))))
            have s2 : Q.ofNat O_el.length * Q.mk' 1 U.length hUpos ≈ r :=
              Q.eq_trans (by show ((O_el.length : Int) * 1) * (U.length : Int) = (O_el.length : Int) * ((1 * U.length : Nat) : Int); simp) (Q.eq_symm hr_eq)
            exact Q.eq_trans s1 (Q.mul_congr s2 (Q.eq_refl c))
          have hdist_div : ∀ a b : Q, Q.divNat (a - b) U.length hUpos ≈ Q.divNat a U.length hUpos - Q.divNat b U.length hUpos := fun a b =>
            Q.eq_trans (Q.divNat_eq_mul_inv _ U.length hUpos) (Q.eq_trans (Q.sub_mul a b _) (Q.sub_congr (Q.eq_symm (Q.divNat_eq_mul_inv a U.length hUpos)) (Q.eq_symm (Q.divNat_eq_mul_inv b U.length hUpos))))
          have hdist_mul : ∀ c a : Q, Q.divNat (c * a) U.length hUpos ≈ c * Q.divNat a U.length hUpos := fun c a =>
            Q.eq_trans (Q.divNat_eq_mul_inv _ U.length hUpos) (Q.eq_trans (Q.mul_assoc c a _) (Q.mul_congr (Q.eq_refl c) (Q.eq_symm (Q.divNat_eq_mul_inv a U.length hUpos))))
          have hR_eq : Q.divNat (sumQ O_el (fun o =>
                evalA xp + betaQ * (dFunc (U.erase o) (C_child o) +
                  (1 - Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos) * muD (U.erase o) X' (calX_child o)) -
                  alphaO (U.erase o) X' (calX_child o) + Q.divNat KErrQ np hnp)) U.length hUpos ≈
              r * evalA xp +
              betaQ * (Q.divNat (sumQ O_el (fun o => dFunc (U.erase o) (C_child o))) U.length hUpos +
                       Q.divNat (sumQ O_el (fun o => (1 - Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos) * muD (U.erase o) X' (calX_child o))) U.length hUpos) -
              Q.divNat (sumQ O_el (fun o => alphaO (U.erase o) X' (calX_child o))) U.length hUpos +
              r * Q.divNat KErrQ np hnp :=
            Q.eq_trans (Q_divNat_congr hUpos hUpos (sumQ_add O_el _ _) rfl)
              (Q.eq_trans (Q.divNat_add _ _ U.length hUpos) (Q.add_congr
                (Q.eq_trans (Q_divNat_congr hUpos hUpos (sumQ_sub O_el _ _) rfl)
                  (Q.eq_trans (hdist_div _ _) (Q.sub_congr
                    (Q.eq_trans (Q_divNat_congr hUpos hUpos (sumQ_add O_el _ _) rfl)
                      (Q.eq_trans (Q.divNat_add _ _ U.length hUpos) (Q.add_congr (hconst_r (evalA xp))
                        (Q.eq_trans (Q_divNat_congr hUpos hUpos (sumQ_mul_left O_el betaQ _) rfl)
                          (Q.eq_trans (hdist_mul betaQ _) (Q.mul_congr (Q.eq_refl betaQ)
                            (Q.eq_trans (Q_divNat_congr hUpos hUpos (sumQ_add O_el _ _) rfl)
                              (Q.divNat_add _ _ U.length hUpos))))))))
                    (Q.eq_refl _))))
                (hconst_r (Q.divNat KErrQ np hnp))))
          exact Q.le_congr (Q.eq_refl _) hR_eq hsum_le
        -- STEP G: Verify gbar and heff hypotheses for finite_n_algebraic_closure.
        have hgb_nn : (0 : Q) ≤ gbar := by
          have hz : Q.divNat 0 U.length hUpos ≈ 0 := by show (0 : Int) * 1 = 0 * ((1 * U.length : Nat) : Int); simp
          exact Q.le_congr hz (Q.eq_refl _) (Q.divNat_le_divNat U.length hUpos (sumQ_nonneg (fun e _ => (gamma_bounds U F [e]).1)))
        have hgb_le_a : gbar ≤ a := by
          have hs := sumQ_le_sumQ (xs := A_el) (fun e _ => (gamma_bounds U F [e]).2)
          have h1 : Q.divNat (sumQ A_el (fun _ => (1 : Q))) U.length hUpos ≈ a := by
            have hc := Q.eq_trans (sumQ_const A_el 1) (Q.mul_one _)
            exact Q.eq_trans (Q_divNat_congr hUpos hUpos hc rfl) (Q.eq_symm (Q.mk'_eq_ofNat_div A_el.length U.length hUpos))
          exact Q.le_congr (Q.eq_refl _) h1 (Q.divNat_le_divNat U.length hUpos hs)
        have hmnm1_eq : Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos ≈ r + Q.divNat r (U.length - 1) hnm1_pos := by
          have h1 : r + Q.divNat r (U.length - 1) hnm1_pos ≈
              Q.mk' (O_el.length : Int) U.length hUpos + Q.divNat (Q.mk' (O_el.length : Int) U.length hUpos) (U.length - 1) hnm1_pos :=
            Q.add_congr hr_eq (Q_divNat_congr hnm1_pos hnm1_pos hr_eq rfl)
          have h2 : Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos ≈
              Q.mk' (O_el.length : Int) U.length hUpos + Q.divNat (Q.mk' (O_el.length : Int) U.length hUpos) (U.length - 1) hnm1_pos := by
            show (O_el.length : Int) * ((U.length * (U.length * (U.length - 1)) : Nat) : Int) =
                 ((O_el.length : Int) * ((U.length * (U.length - 1) : Nat) : Int) + (O_el.length : Int) * (U.length : Int)) *
                   ((U.length - 1 : Nat) : Int)
            simp only [Int.natCast_mul, Int.add_mul]
            have hU1 : ((U.length - 1 : Nat) : Int) + 1 = (U.length : Int) := by omega
            calc (O_el.length : Int) * (↑U.length * (↑U.length * ↑(U.length - 1)))
                = (O_el.length : Int) * (↑(U.length - 1) + 1) * (↑U.length * ↑(U.length - 1)) := by rw [hU1]; ac_rfl
              _ = (O_el.length : Int) * (↑U.length * ↑(U.length - 1)) * ↑(U.length - 1) +
                  (O_el.length : Int) * ↑U.length * ↑(U.length - 1) := by
                    rw [Int.mul_add, Int.mul_one, Int.add_mul]; congr 1 <;> ac_rfl
          exact Q.eq_trans h2 (Q.eq_symm h1)
        have hgb_fin : gbar ≤ a * r + a * Q.divNat r (U.length - 1) hnm1_pos := by
          have hge_le : ∀ e, e ∈ A_el → gamma U F [e] ≤ Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos := by
            intro e heA
            have hs := sumQ_le_sumQ (xs := O_el) (fun o _ => (hElem_bounds (U.erase o) (calX_child o) e).2)
            have hc : Q.divNat (sumQ O_el (fun _ => (1 : Q))) (U.length - 1) hnm1_pos ≈
                Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos :=
              Q.eq_trans (Q_divNat_congr hnm1_pos hnm1_pos (Q.eq_trans (sumQ_const O_el 1) (Q.mul_one _)) rfl)
                (Q.eq_symm (Q.mk'_eq_ofNat_div O_el.length (U.length - 1) hnm1_pos))
            exact Q.le_congr (Q.eq_symm (hgamma_e_avg e heA)) hc (Q.divNat_le_divNat _ hnm1_pos hs)
          have hsum := Q.divNat_le_divNat U.length hUpos (sumQ_le_sumQ hge_le)
          have hrhs : Q.divNat (sumQ A_el (fun _ => Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos)) U.length hUpos ≈
              a * r + a * Q.divNat r (U.length - 1) hnm1_pos := by
            have h1 : Q.divNat (Q.ofNat A_el.length * Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos) U.length hUpos ≈
                a * Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos := by
              show ((A_el.length : Int) * (O_el.length : Int)) * ((U.length * (U.length - 1) : Nat) : Int) =
                   ((A_el.length : Int) * (O_el.length : Int)) * (((1 * (U.length - 1)) * U.length : Nat) : Int)
              simp only [Nat.one_mul, Int.natCast_mul]; ac_rfl
            exact Q.eq_trans (Q_divNat_congr hUpos hUpos (sumQ_const A_el _) rfl)
              (Q.eq_trans h1 (Q.eq_trans (Q.mul_congr (Q.eq_refl a) hmnm1_eq) (Q.mul_add a r _)))
          exact Q.le_congr (Q.eq_refl _) hrhs hsum
        have hheff_nn : (0 : Q) ≤ heff := by
          unfold heff; cases hisS : isSing with
          | true => exact Q.le_refl 0
          | false => exact (hns_spec hisS).2.1
        have hheff_le1 : heff ≤ 1 := by
          unfold heff; cases hisS : isSing with
          | true => simp only [↓reduceIte]; decide
          | false => exact (hns_spec hisS).2.2.1
        have hheff_fin : heff ≤ r + Q.divNat r (U.length - 1) hnm1_pos := by
          unfold heff; cases hisS : isSing with
          | true =>
            have hr0 : (0 : Q) ≤ r := (Q.sub_nonneg_iff 1 xp).mpr hxp1
            have hd0 : (0 : Q) ≤ Q.divNat r (U.length - 1) hnm1_pos := by
              have hz : Q.divNat 0 (U.length - 1) hnm1_pos ≈ 0 := by show (0 : Int) * 1 = 0 * ((1 * (U.length - 1) : Nat) : Int); simp
              exact Q.le_congr hz (Q.eq_refl _) (Q.divNat_le_divNat _ hnm1_pos hr0)
            exact Q.le_congr (Q.add_zero 0) (Q.eq_refl _) (Q.add_le_add hr0 hd0)
          | false =>
            -- Case split on X; the nil case is excluded by `hns_ne hisS`.
            cases hXeq : X with
            | nil => exact absurd hXeq (hns_ne hisS)
            | cons d0 ds =>
              have hd0X : d0 ∈ X := by rw [hXeq]; exact List.mem_cons_self ..
              have hhd := Q.eq_trans (Q.eq_symm ((hns_spec hisS).2.2.2 d0 hd0X)) (hh_d_avg hisS d0 hd0X)
              have hs := sumQ_le_sumQ (xs := O_el) (fun o _ => (hElem_bounds (U.erase o) (calX_child o) d0).2)
              have hc : Q.divNat (sumQ O_el (fun _ => (1 : Q))) (U.length - 1) hnm1_pos ≈
                  Q.mk' (O_el.length : Int) (U.length - 1) hnm1_pos :=
                Q.eq_trans (Q_divNat_congr hnm1_pos hnm1_pos (Q.eq_trans (sumQ_const O_el 1) (Q.mul_one _)) rfl)
                  (Q.eq_symm (Q.mk'_eq_ofNat_div O_el.length (U.length - 1) hnm1_pos))
              exact Q.le_congr (Q.eq_symm hhd) (Q.eq_trans hc hmnm1_eq) (Q.divNat_le_divNat _ hnm1_pos hs)
        -- STEP H: Combine hlub_add, hIH_avg, hdFunc_add, halphaO_step, hmu_child_bound, and finite_n_algebraic_closure.
        have hclose := finite_n_algebraic_closure hnp hgt hx0 ha0 hxp1 hgb_nn hgb_le_a hgb_fin hheff_nn hheff_le1 hheff_fin
        -- Combine:
        -- lubell U F ≈ a + lubell U B_fam + avg_child_lubell
        -- ≤ a + lubell U B_fam + [r * A(xp) + β*(dFunc U F - d0 + child_mu) - ((lubell U B_fam - 2*gbar) + (alphaO - x*heff)) + r * err]
        -- = β*(dFunc U F + (1-x)*muD) - alphaO + [a + 2*gbar + x*heff + r*A(xp) + β*(child_mu - d0 - (1-x)*muD) + r*err]
        -- ≤ β*(dFunc U F + (1-x)*muD) - alphaO + [a + (2 - β*xp)*gbar + x*heff*(1 - β*(a + x*heff)) + r*A(xp) + β*(gbar + x*heff)*(r/(n-1)) + r*err]
        -- ≤ β*(dFunc U F + (1-x)*muD) - alphaO + evalA x + err.
        let D_child := Q.divNat (sumQ O_el (fun o => dFunc (U.erase o) (C_child o))) U.length hUpos
        let D0 := Q.divNat (sumQ A_el (fun e => gamma U F [e] * (1 - gamma U F [e]))) U.length hUpos
        let M_child := Q.divNat (sumQ O_el (fun o => (1 - Q.mk' (X'.length : Int) (U.length - 1) hnm1_pos) * muD (U.erase o) X' (calX_child o))) U.length hUpos
        let A_child := Q.divNat (sumQ O_el (fun o => alphaO (U.erase o) X' (calX_child o))) U.length hUpos
        let err := Q.divNat KErrQ np hnp
        have hD_child_eq : D_child ≈ dFunc U F - D0 :=
          Q.eq_trans (Q.eq_symm (Q.add_sub_cancel D_child D0))
            (Q.sub_congr (Q.eq_trans (Q.add_comm D_child D0) (Q.eq_symm hdFunc_add)) (Q.eq_refl D0))
        -- Bound D_child + M_child ≤ (dFunc U F + (1 - x) * muD U X calX') + ((-(gbar * xp) + gbar * r/(n-1)) + (-(x * heff * (a + x * heff)) + x * heff * r/(n-1)))
        have hDM_le : D_child + M_child ≤
            (dFunc U F + (1 - x) * muD U X calX') +
            ((-(gbar * xp) + gbar * Q.divNat r (U.length - 1) hnm1_pos) +
             (-(x * heff * (a + x * heff)) + x * heff * Q.divNat r (U.length - 1) hnm1_pos)) := by
          have h1 := Q.add_le_add_left (dFunc U F + (1 - x) * muD U X calX') hmu_child_bound
          have hL : (dFunc U F + (1 - x) * muD U X calX') + ((M_child - D0) - (1 - x) * muD U X calX') ≈ D_child + M_child := by
            have s1 : (dFunc U F + (1 - x) * muD U X calX') + ((M_child - D0) - (1 - x) * muD U X calX') ≈ dFunc U F + (M_child - D0) :=
              Q.eq_trans (Q.add_assoc (dFunc U F) ((1 - x) * muD U X calX') _)
                (Q.add_congr (Q.eq_refl _) (Q.eq_trans (Q.add_comm _ _) (Q.sub_add_cancel (M_child - D0) _)))
            have s2 : dFunc U F + (M_child - D0) ≈ (dFunc U F - D0) + M_child := by
              have ha : (dFunc U F + (M_child - D0)) + D0 ≈ dFunc U F + M_child :=
                Q.eq_trans (Q.add_assoc _ _ D0) (Q.add_congr (Q.eq_refl _) (Q.sub_add_cancel M_child D0))
              have hb : ((dFunc U F - D0) + M_child) + D0 ≈ dFunc U F + M_child :=
                Q.eq_trans (Q.add_assoc _ M_child D0)
                  (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm M_child D0))
                  (Q.eq_trans (Q.eq_symm (Q.add_assoc _ D0 M_child)) (Q.add_congr (Q.sub_add_cancel _ D0) (Q.eq_refl M_child))))
              exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ D0))
                (Q.eq_trans (Q.sub_congr (Q.eq_trans ha (Q.eq_symm hb)) (Q.eq_refl D0)) (Q.add_sub_cancel _ D0))
            exact Q.eq_trans s1 (Q.eq_trans s2 (Q.add_congr (Q.eq_symm hD_child_eq) (Q.eq_refl M_child)))
          exact Q.le_congr hL (Q.eq_refl _) h1
        -- Put hIH_avg + hDM_le + halphaO_step together and compare with hclose.
        have hstep1 : lubell U F ≤
            a + lubell U B_fam +
            (r * evalA xp + betaQ * ((dFunc U F + (1 - x) * muD U X calX') +
              ((-(gbar * xp) + gbar * Q.divNat r (U.length - 1) hnm1_pos) +
               (-(x * heff * (a + x * heff)) + x * heff * Q.divNat r (U.length - 1) hnm1_pos))) -
              ((lubell U B_fam - (2 : Q) * gbar) + (alphaO U X calX' - x * heff)) + r * err) := by
          have h1 := Q.le_congr (Q.eq_symm hlub_add) (Q.eq_refl _) (Q.add_le_add_left (a + lubell U B_fam) hIH_avg)
          have h2 := Q.add_le_add_left (a + lubell U B_fam)
            (Q.add_le_add_right (r * err) (Q.sub_le_sub
              (Q.add_le_add_left (r * evalA xp) (Q.mul_le_mul_of_nonneg_left (show (0 : Q) ≤ betaQ by decide) hDM_le))
              (Q.le_of_eq (Q.eq_symm halphaO_step))))
          exact Q.le_trans h1 h2
        -- Algebraic cancellation identity: RHS of hstep1 ≈ (LHS of hclose) + betaQ * (dFunc U F + (1 - x) * muD U X calX') - alphaO U X calX'.
        have hcancel :
            a + lubell U B_fam +
            (r * evalA xp + betaQ * ((dFunc U F + (1 - x) * muD U X calX') +
              ((-(gbar * xp) + gbar * Q.divNat r (U.length - 1) hnm1_pos) +
               (-(x * heff * (a + x * heff)) + x * heff * Q.divNat r (U.length - 1) hnm1_pos))) -
              ((lubell U B_fam - (2 : Q) * gbar) + (alphaO U X calX' - x * heff)) + r * err) ≈
            (a + ((2 : Q) - betaQ * xp) * gbar + x * heff * (1 - betaQ * (a + x * heff)) +
              r * evalA xp + betaQ * (gbar + x * heff) * Q.divNat r (U.length - 1) hnm1_pos + r * err) +
            (betaQ * (dFunc U F + (1 - x) * muD U X calX') - alphaO U X calX') := by
          -- Clean modular cancellation of lubell U B_fam, betaQ * (dFunc + (1-x)*muD), alphaO, gbar, x*heff.
          let V1 := betaQ * (dFunc U F + (1 - x) * muD U X calX')
          let B := lubell U B_fam
          let al := alphaO U X calX'
          let rn := Q.divNat r (U.length - 1) hnm1_pos
          let xh := x * heff
          -- Step 1: Expand betaQ * (-(gbar*xp) + gbar*rn + (-(xh*(a+xh)) + xh*rn))
          have hβ_exp : betaQ * (((dFunc U F + (1 - x) * muD U X calX') +
              ((-(gbar * xp) + gbar * rn) + (-(xh * (a + xh)) + xh * rn)))) ≈
              V1 + ((-(betaQ * xp * gbar) + -(betaQ * (xh * (a + xh)))) + betaQ * (gbar + xh) * rn) := by
            have s1 := Q.mul_add betaQ (dFunc U F + (1 - x) * muD U X calX')
              ((-(gbar * xp) + gbar * rn) + (-(xh * (a + xh)) + xh * rn))
            have s2 := Q.mul_add betaQ (-(gbar * xp) + gbar * rn) (-(xh * (a + xh)) + xh * rn)
            have s3 := Q.mul_add betaQ (-(gbar * xp)) (gbar * rn)
            have s4 := Q.mul_add betaQ (-(xh * (a + xh))) (xh * rn)
            have p1 : betaQ * (-(gbar * xp)) ≈ -(betaQ * xp * gbar) :=
              Q.eq_trans (Q.mul_neg betaQ (gbar * xp))
                (Q.neg_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl betaQ) (Q.mul_comm gbar xp)) (Q.eq_symm (Q.mul_assoc betaQ xp gbar))))
            have p2 : betaQ * (-(xh * (a + xh))) ≈ -(betaQ * (xh * (a + xh))) := Q.mul_neg betaQ _
            have p3 : betaQ * (gbar * rn) + betaQ * (xh * rn) ≈ betaQ * (gbar + xh) * rn :=
              Q.eq_trans (Q.add_congr (Q.eq_symm (Q.mul_assoc betaQ gbar rn)) (Q.eq_symm (Q.mul_assoc betaQ xh rn)))
                (Q.eq_trans (Q.eq_symm (Q.add_mul (betaQ * gbar) (betaQ * xh) rn))
                  (Q.mul_congr (Q.eq_symm (Q.mul_add betaQ gbar xh)) (Q.eq_refl rn)))
            have hre4 : ∀ u1 u2 v1 v2 : Q, (u1 + u2) + (v1 + v2) ≈ (u1 + v1) + (u2 + v2) := by
              intro u1 u2 v1 v2
              exact Q.eq_trans (Q.add_assoc u1 u2 (v1 + v2))
                (Q.eq_trans (Q.add_congr (Q.eq_refl u1) (Q.eq_symm (Q.add_assoc u2 v1 v2)))
                (Q.eq_trans (Q.add_congr (Q.eq_refl u1) (Q.add_congr (Q.add_comm u2 v1) (Q.eq_refl v2)))
                (Q.eq_trans (Q.add_congr (Q.eq_refl u1) (Q.add_assoc v1 u2 v2))
                  (Q.eq_symm (Q.add_assoc u1 v1 (u2 + v2))))))
            exact Q.eq_trans s1 (Q.add_congr (Q.eq_refl V1)
              (Q.eq_trans s2 (Q.eq_trans (Q.add_congr s3 s4)
                (Q.eq_trans (hre4 _ _ _ _) (Q.add_congr (Q.add_congr p1 p2) p3)))))
          -- Step 2: Combine (2 * gbar) + -(betaQ * xp * gbar) ≈ (2 - betaQ * xp) * gbar
          have hg_comb : (2 : Q) * gbar + -(betaQ * xp * gbar) ≈ ((2 : Q) - betaQ * xp) * gbar :=
            Q.eq_trans (Q.eq_symm (Q.sub_eq_add_neg _ _)) (Q.eq_symm (Q.sub_mul 2 (betaQ * xp) gbar))
          -- Step 3: Combine xh + -(betaQ * (xh * (a + xh))) ≈ xh * (1 - betaQ * (a + xh))
          have hh_comb : xh + -(betaQ * (xh * (a + xh))) ≈ xh * (1 - betaQ * (a + xh)) := by
            have s1 : betaQ * (xh * (a + xh)) ≈ xh * (betaQ * (a + xh)) :=
              Q.eq_trans (Q.eq_symm (Q.mul_assoc betaQ xh (a + xh)))
                (Q.eq_trans (Q.mul_congr (Q.mul_comm betaQ xh) (Q.eq_refl _)) (Q.mul_assoc xh betaQ (a + xh)))
            exact Q.eq_trans (Q.add_congr (Q.eq_symm (Q.mul_one xh)) (Q.neg_congr s1))
              (Q.eq_trans (Q.eq_symm (Q.sub_eq_add_neg _ _)) (Q.eq_symm (Q.mul_sub xh 1 (betaQ * (a + xh)))))
          -- Step 4: Cancel B and rearrange remaining terms via add/sub.
          -- Show: (a + B) + ((rA + (V1 + ((ng + nh) + brn)) - ((B - g2) + (al - xh))) + re)
          --     ≈ (a + (g2 + ng) + (xh + nh) + rA + brn + re) + (V1 - al).
          -- Prove this general 10-variable Q-linear identity by adding ((B - g2) + (al - xh)) + al to both sides?
          -- Even cleaner: prove general linear identity `∀ a B rA V1 ng nh brn g2 al xh re : Q` by `Q.sub_add_cancel`.
          have hlin : ∀ (a0 B0 rA0 V0 ng0 nh0 brn0 g20 al0 xh0 re0 : Q),
              (a0 + B0) + (((rA0 + (V0 + ((ng0 + nh0) + brn0))) - ((B0 - g20) + (al0 - xh0))) + re0) ≈
              ((((((a0 + (g20 + ng0)) + (xh0 + nh0)) + rA0) + brn0) + re0) + (V0 - al0)) := by
            intro a0 B0 rA0 V0 ng0 nh0 brn0 g20 al0 xh0 re0
            -- Add (B0 - g20) + (al0 - xh0) to both sides.
            let S := (B0 - g20) + (al0 - xh0)
            have hL_add : ((a0 + B0) + (((rA0 + (V0 + ((ng0 + nh0) + brn0))) - S) + re0)) + S ≈
                ((a0 + B0) + (rA0 + (V0 + ((ng0 + nh0) + brn0)))) + re0 := by
              have t1 : (((rA0 + (V0 + ((ng0 + nh0) + brn0))) - S) + re0) + S ≈
                        (rA0 + (V0 + ((ng0 + nh0) + brn0))) + re0 :=
                Q.eq_trans (Q.add_assoc _ re0 S)
                  (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm re0 S))
                  (Q.eq_trans (Q.eq_symm (Q.add_assoc _ S re0))
                    (Q.add_congr (Q.sub_add_cancel _ S) (Q.eq_refl re0))))
              exact Q.eq_trans (Q.add_assoc (a0 + B0) _ S)
                (Q.eq_trans (Q.add_congr (Q.eq_refl (a0 + B0)) t1) (Q.eq_symm (Q.add_assoc (a0 + B0) _ re0)))
            have hR_add : ((((((a0 + (g20 + ng0)) + (xh0 + nh0)) + rA0) + brn0) + re0) + (V0 - al0)) + S ≈
                ((a0 + B0) + (rA0 + (V0 + ((ng0 + nh0) + brn0)))) + re0 := by
              -- First absorb (al0 - xh0) with (V0 - al0) + xh0 → V0, and (B0 - g20) with g20 → B0.
              have hS_V : (V0 - al0) + S ≈ (B0 - g20) + (V0 - xh0) := by
                have p1 : (V0 - al0) + (al0 - xh0) ≈ V0 - xh0 := by
                  have pa : ((V0 - al0) + (al0 - xh0)) + xh0 ≈ V0 :=
                    Q.eq_trans (Q.add_assoc (V0 - al0) (al0 - xh0) xh0)
                      (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.sub_add_cancel al0 xh0)) (Q.sub_add_cancel V0 al0))
                  exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ xh0)) (Q.sub_congr pa (Q.eq_refl xh0))
                exact Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm (B0 - g20) (al0 - xh0)))
                  (Q.eq_trans (Q.eq_symm (Q.add_assoc (V0 - al0) (al0 - xh0) (B0 - g20)))
                  (Q.eq_trans (Q.add_congr p1 (Q.eq_refl (B0 - g20))) (Q.add_comm (V0 - xh0) (B0 - g20))))
              -- Now absorb (B0 - g20) into g20 + ng0 → B0 + ng0, and (V0 - xh0) into xh0 + nh0 → V0 + nh0.
              have h1 : (g20 + ng0) + (B0 - g20) ≈ B0 + ng0 :=
                Q.eq_trans (Q.add_comm (g20 + ng0) (B0 - g20))
                  (Q.eq_trans (Q.eq_symm (Q.add_assoc (B0 - g20) g20 ng0)) (Q.add_congr (Q.sub_add_cancel B0 g20) (Q.eq_refl ng0)))
              have h2 : (xh0 + nh0) + (V0 - xh0) ≈ V0 + nh0 :=
                Q.eq_trans (Q.add_comm (xh0 + nh0) (V0 - xh0))
                  (Q.eq_trans (Q.eq_symm (Q.add_assoc (V0 - xh0) xh0 nh0)) (Q.add_congr (Q.sub_add_cancel V0 xh0) (Q.eq_refl nh0)))
              -- Step-by-step associate S into the inner sums:
              have hR1 : ((((((a0 + (g20 + ng0)) + (xh0 + nh0)) + rA0) + brn0) + re0) + (V0 - al0)) + S ≈
                  (((((a0 + (g20 + ng0)) + (xh0 + nh0)) + rA0) + brn0) + ((B0 - g20) + (V0 - xh0))) + re0 :=
                Q.eq_trans (Q.add_assoc _ (V0 - al0) S)
                  (Q.eq_trans (Q.add_congr (Q.eq_refl _) hS_V)
                  (Q.eq_trans (Q.add_assoc _ re0 _)
                  (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm re0 _))
                    (Q.eq_symm (Q.add_assoc _ _ re0)))))
              have hR2 : ((((a0 + (g20 + ng0)) + (xh0 + nh0)) + rA0) + brn0) + ((B0 - g20) + (V0 - xh0)) ≈
                  (a0 + B0) + (rA0 + (V0 + ((ng0 + nh0) + brn0))) := by
                -- Rearrange pure sums to pair (g20+ng0)+(B0-g20) and (xh0+nh0)+(V0-xh0).
                have swap4 : ∀ p q r s : Q, (p + q) + (r + s) ≈ (p + r) + (q + s) := fun p q r s =>
                  Q.eq_trans (Q.add_assoc p q (r + s))
                    (Q.eq_trans (Q.add_congr (Q.eq_refl p) (Q.eq_symm (Q.add_assoc q r s)))
                    (Q.eq_trans (Q.add_congr (Q.eq_refl p) (Q.add_congr (Q.add_comm q r) (Q.eq_refl s)))
                    (Q.eq_trans (Q.add_congr (Q.eq_refl p) (Q.add_assoc r q s))
                      (Q.eq_symm (Q.add_assoc p r (q + s))))))
                have q1 : ((((a0 + (g20 + ng0)) + (xh0 + nh0)) + rA0) + brn0) + ((B0 - g20) + (V0 - xh0)) ≈
                          (((a0 + (g20 + ng0)) + (xh0 + nh0)) + ((B0 - g20) + (V0 - xh0))) + (rA0 + brn0) :=
                  Q.eq_trans (Q.add_congr (Q.add_assoc _ rA0 brn0) (Q.eq_refl _))
                    (Q.eq_trans (Q.add_assoc _ (rA0 + brn0) _)
                    (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm (rA0 + brn0) _))
                      (Q.eq_symm (Q.add_assoc _ _ (rA0 + brn0)))))
                have q2 : ((a0 + (g20 + ng0)) + (xh0 + nh0)) + ((B0 - g20) + (V0 - xh0)) ≈
                          ((a0 + B0) + ng0) + (V0 + nh0) :=
                  Q.eq_trans (swap4 (a0 + (g20 + ng0)) (xh0 + nh0) (B0 - g20) (V0 - xh0))
                    (Q.add_congr (Q.eq_trans (Q.add_assoc a0 (g20 + ng0) (B0 - g20))
                      (Q.eq_trans (Q.add_congr (Q.eq_refl a0) h1) (Q.eq_symm (Q.add_assoc a0 B0 ng0)))) h2)
                have q3 : (((a0 + B0) + ng0) + (V0 + nh0)) + (rA0 + brn0) ≈
                          (a0 + B0) + (rA0 + (V0 + ((ng0 + nh0) + brn0))) :=
                  Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_assoc (a0 + B0) ng0 (V0 + nh0))
                    (Q.add_congr (Q.eq_refl (a0 + B0))
                      (Q.eq_trans (Q.eq_symm (Q.add_assoc ng0 V0 nh0))
                      (Q.eq_trans (Q.add_congr (Q.add_comm ng0 V0) (Q.eq_refl nh0)) (Q.add_assoc V0 ng0 nh0))))) (Q.eq_refl _))
                    (Q.eq_trans (Q.add_assoc (a0 + B0) (V0 + (ng0 + nh0)) (rA0 + brn0))
                      (Q.add_congr (Q.eq_refl (a0 + B0))
                        (Q.eq_trans (Q.add_comm (V0 + (ng0 + nh0)) (rA0 + brn0))
                        (Q.eq_trans (Q.add_assoc rA0 brn0 (V0 + (ng0 + nh0)))
                          (Q.add_congr (Q.eq_refl rA0)
                            (Q.eq_trans (Q.add_comm brn0 (V0 + (ng0 + nh0)))
                              (Q.add_assoc V0 (ng0 + nh0) brn0)))))))
                exact Q.eq_trans q1 (Q.eq_trans (Q.add_congr q2 (Q.eq_refl _)) q3)
              exact Q.eq_trans hR1 (Q.add_congr hR2 (Q.eq_refl re0))
            exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ S))
              (Q.eq_trans (Q.sub_congr (Q.eq_trans hL_add (Q.eq_symm hR_add)) (Q.eq_refl S)) (Q.add_sub_cancel _ S))
          have hsub1 := Q.add_congr (Q.eq_refl (a + B))
            (Q.add_congr (Q.sub_congr (Q.add_congr (Q.eq_refl (r * evalA xp)) hβ_exp) (Q.eq_refl ((B - (2 : Q) * gbar) + (al - xh)))) (Q.eq_refl (r * err)))
          have hsub2 := hlin a B (r * evalA xp) V1 (-(betaQ * xp * gbar)) (-(betaQ * (xh * (a + xh))))
            (betaQ * (gbar + xh) * rn) ((2 : Q) * gbar) al xh (r * err)
          have hsub3 : (((((a + ((2 : Q) * gbar + -(betaQ * xp * gbar))) + (xh + -(betaQ * (xh * (a + xh))))) +
                r * evalA xp) + betaQ * (gbar + xh) * rn) + r * err) + (V1 - al) ≈
              (a + ((2 : Q) - betaQ * xp) * gbar + xh * (1 - betaQ * (a + xh)) +
                r * evalA xp + betaQ * (gbar + xh) * rn + r * err) + (V1 - al) :=
            Q.add_congr (Q.add_congr (Q.add_congr (Q.add_congr (Q.add_congr
              (Q.add_congr (Q.eq_refl a) hg_comb) hh_comb) (Q.eq_refl _)) (Q.eq_refl _)) (Q.eq_refl _)) (Q.eq_refl _)
          exact Q.eq_trans hsub1 (Q.eq_trans hsub2 hsub3)
        -- Finish by adding (V1 - al) to hclose and rearranging (evalA x + err) + (V1 - al) ≈ evalA x + V1 - al + err.
        have hfinal_rearr : (evalA x + err) + (betaQ * (dFunc U F + (1 - x) * muD U X calX') - alphaO U X calX') ≈
            evalA x + betaQ * (dFunc U F + (1 - x) * muD U X calX') - alphaO U X calX' + err := by
          let V1 := betaQ * (dFunc U F + (1 - x) * muD U X calX')
          let al := alphaO U X calX'
          have hadd : ((evalA x + err) + (V1 - al)) + al ≈ (evalA x + V1) + err :=
            Q.eq_trans (Q.add_assoc (evalA x + err) (V1 - al) al)
              (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.sub_add_cancel V1 al))
              (Q.eq_trans (Q.add_assoc (evalA x) err V1)
              (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm err V1)) (Q.eq_symm (Q.add_assoc (evalA x) V1 err)))))
          have hadd2 : ((evalA x + V1 - al) + err) + al ≈ (evalA x + V1) + err :=
            Q.eq_trans (Q.add_assoc _ err al)
              (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm err al))
              (Q.eq_trans (Q.eq_symm (Q.add_assoc _ al err)) (Q.add_congr (Q.sub_add_cancel _ al) (Q.eq_refl err))))
          exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ al))
            (Q.eq_trans (Q.sub_congr (Q.eq_trans hadd (Q.eq_symm hadd2)) (Q.eq_refl al)) (Q.add_sub_cancel _ al))
        exact Q.le_trans (Q.le_congr (Q.eq_refl _) hcancel hstep1)
          (Q.le_congr (Q.eq_refl _) hfinal_rearr (Q.add_le_add_right _ hclose))

/-- **Corollary (`X = ∅`):** For EVERY `Λ`-free family `F` on `U` (`U.Nodup`) with `∅ ∉ F`
    and `∀ S ∈ F, |S| ≤ |U| - np` (`np ≥ 1`):
    `lubell U F ≤ A0Q + β * dFunc U F + KErrQ / np`. -/
theorem lambda_free_empty_forb {U : List Nat} (hU : U.Nodup) {np : Nat} (hnp : 0 < np)
    {F : List Nat → Bool} (hLF : IsLambdaFree U F) (hno0 : F [] = false)
    (hmax : ∀ S, S ∈ powerset U → F S = true → S.length ≤ U.length - np) :
    lubell U F ≤ A0Q + betaQ * dFunc U F + Q.divNat KErrQ np hnp := by
  have hv0 : ValidForb U F [] (fun _ => false) := by
    refine ⟨(mem_powerset_iff U []).mpr (List.nil_sublist U), ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ _ _ _ hm; exact List.not_mem_nil hm
    · intro _ _ _ _ _ h; cases h
  have h1 := lambda_free_variance_induction U.length U hU rfl np hnp F hLF hno0 hmax [] (fun _ => false) hv0
  dsimp only at h1
  have hmu0 : muD U [] (fun _ => false) ≈ 0 := by
    unfold muD
    split
    · show (0 : Int) * 1 = 0 * ((1 * U.length : Nat) : Int); simp
    · exact Q.eq_refl 0
  have ha0 : alphaO U [] (fun _ => false) ≈ 0 := by
    unfold alphaO
    have hz : sumQ (perms U) (fun π => if (match π with | y :: _ => !(y ∈ ([] : List Nat)) | [] => false) &&
        hitsChain U (fun _ => false) π then (1 : Q) else 0) ≈ 0 := by
      refine Q.eq_trans (sumQ_congr (fun π _ => ?_)) (sumQ_zero _)
      have hh : hitsChain U (fun _ => false) π = false := by
        unfold hitsChain
        have hf : (powerset U).filter (fun _ => false) = [] := by rw [filter_eq_nil_iff']; intro _ _; decide
        rw [hf]; rfl
      simp [hh]; exact Q.eq_refl 0
    exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _) (Q.eq_trans (Q.mul_congr hz (Q.eq_refl _)) (Q.zero_mul _))
  have hx0 : (if h : 0 < U.length then Q.mk' (([] : List Nat).length : Int) U.length h else 0) ≈ 0 := by
    split
    · show (0 : Int) * 1 = 0 * (U.length : Int); simp
    · exact Q.eq_refl 0
  have hA0 : evalA (if h : 0 < U.length then Q.mk' (([] : List Nat).length : Int) U.length h else 0) ≈ A0Q := by
    split
    · rename_i hpos
      have hle : Q.mk' (([] : List Nat).length : Int) U.length hpos ≤ x0Q := by
        show (0 : Int) * 4 ≤ 1 * (U.length : Int); omega
      unfold evalA; simp only [hle, ↓reduceIte]
      have hz : Q.mk' (([] : List Nat).length : Int) U.length hpos ≈ 0 := by
        show (0 : Int) * 1 = 0 * (U.length : Int); simp
      have hleft : evalALeft (Q.mk' (([] : List Nat).length : Int) U.length hpos) ≈ evalALeft 0 := by
        unfold evalALeft
        have hd : x0Q - Q.mk' (([] : List Nat).length : Int) U.length hpos ≈ x0Q - 0 := Q.sub_congr (Q.eq_refl x0Q) hz
        exact Q.add_congr (Q.add_congr (Q.add_congr (Q.sub_congr (Q.eq_refl 1) hz)
          (Q.mul_congr (Q.eq_refl c1Q) hd))
          (Q.mul_congr (Q.eq_refl c2Q) (Q.mul_congr hd hd)))
          (Q.mul_congr (Q.eq_refl c3Q) (Q.mul_congr hd (Q.mul_congr hd hd)))
      exact Q.eq_trans hleft evalA_zero
    · exact evalA_zero
  have hrhs_eq :
      evalA (if h : 0 < U.length then Q.mk' (([] : List Nat).length : Int) U.length h else 0) +
        betaQ * (dFunc U F + (1 - (if h : 0 < U.length then Q.mk' (([] : List Nat).length : Int) U.length h else 0)) *
          muD U [] (fun _ => false)) - alphaO U [] (fun _ => false) + Q.divNat KErrQ np hnp ≈
      A0Q + betaQ * dFunc U F + Q.divNat KErrQ np hnp := by
    have h1 := Q.eq_trans (Q.mul_congr (Q.eq_refl (1 - (if h : 0 < U.length then Q.mk' (([] : List Nat).length : Int) U.length h else 0))) hmu0) (Q.mul_zero _)
    have h2 := Q.eq_trans (Q.add_congr (Q.eq_refl (dFunc U F)) h1) (Q.add_zero (dFunc U F))
    exact Q.add_congr (Q.eq_trans (Q.sub_congr (Q.add_congr hA0 (Q.mul_congr (Q.eq_refl betaQ) h2)) ha0) (Q.sub_zero _)) (Q.eq_refl _)
  exact Q.le_congr (Q.eq_refl _) hrhs_eq h1

end AllLayerDiamond
