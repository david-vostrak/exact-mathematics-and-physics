/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

AllLayerDiamond.MainTheorem:
  General all-layer diamond-free (Q₂-free) Boolean lattice upper bound:
    1. 3-antichain partition F = A ⊔ B ⊔ C and exact chain-independence identities
    2. Upward Λ-free shift inequality U_+ ≥ -K / np via `lambda_free_empty_forb`
    3. Complementation duality yielding the downward shift inequality U_- ≥ -K / np
    4. Outer dual closure combining U_+, U_-, `outer_atom_slacks`, and `outer_dual_nonneg`
    5. Main Theorem 1A (band-restricted Lubell bound) and Main Theorem 1B
       (UNRESTRICTED all-layer cardinality bound for every finite n ≥ 1):
         |F| ≤ (8765765483 / 4000000000 + 46 / n) * choose n (n / 2),
       improving the Grósz–Methuku–Tompkins (2018) bound (3 + √2) / 2.
-/
import AllLayerDiamond.LambdaInductionStep

namespace AllLayerDiamond

/-! ## Basic Set Operations & Complementation Duality on `powerset U` -/

/-- Whether `S` has a strict subset in `F`. -/
def hasStrictSub (U : List Nat) (F : List Nat → Bool) (S : List Nat) : Bool :=
  ((powerset U).filter F).any (fun T => strictSubB T S)

/-- Complement of `S` inside `U`, preserving the canonical sublist order of `U`. -/
def complU (U S : List Nat) : List Nat :=
  U.filter (fun z => !(z ∈ S))

/-- Union of `A` and `T` inside `U`, preserving the canonical sublist order of `U`. -/
def unionU (U A T : List Nat) : List Nat :=
  U.filter (fun z => decide (z ∈ A) || decide (z ∈ T))

/-- Difference `S \ A` preserving sublist order. -/
def diffU (S A : List Nat) : List Nat :=
  S.filter (fun z => !(z ∈ A))

theorem complU_mem_powerset (U S : List Nat) : complU U S ∈ powerset U :=
  filter_mem_powerset U _

theorem unionU_mem_powerset (U A T : List Nat) : unionU U A T ∈ powerset U :=
  filter_mem_powerset U _

theorem mem_complU_iff {U S : List Nat} (z : Nat) :
    z ∈ complU U S ↔ z ∈ U ∧ z ∉ S := by
  simp only [complU, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

theorem complU_complU {U S : List Nat} (hU : U.Nodup) (hS : S ∈ powerset U) :
    complU U (complU U S) = S := by
  apply powerset_ext hU (complU_mem_powerset U _) hS
  intro z
  simp only [mem_complU_iff]
  constructor
  · rintro ⟨hzU, hnot⟩
    by_cases h : z ∈ S
    · exact h
    · exact absurd ⟨hzU, h⟩ hnot
  · intro hzS
    exact ⟨powerset_subset hS z hzS, fun h => h.2 hzS⟩

theorem length_complU {U S : List Nat} (hU : U.Nodup) (hS : S ∈ powerset U) :
    (complU U S).length = U.length - S.length := by
  have hSn : S.Nodup := powerset_nodup_elem hU hS
  have hCn : (complU U S).Nodup := hU.filter _
  have hnd : (S ++ complU U S).Nodup := by
    rw [List.nodup_append]; refine ⟨hSn, hCn, ?_⟩
    intro x hxS y hyC heq; subst heq
    exact ((mem_complU_iff x).mp hyC).2 hxS
  have hp : (S ++ complU U S).Perm U := by
    rw [perm_ext_iff_of_nodup' hnd hU]
    intro z; simp only [List.mem_append, mem_complU_iff]
    constructor
    · rintro (h | h); exact powerset_subset hS z h; exact h.1
    · intro hzU; by_cases h : z ∈ S; exact Or.inl h; exact Or.inr ⟨hzU, h⟩
  have hlen := hp.length_eq
  rw [List.length_append] at hlen
  omega

theorem lubellWeight_complU {U S : List Nat} (hU : U.Nodup) (hS : S ∈ powerset U) :
    lubellWeight U (complU U S) ≈ lubellWeight U S := by
  have hC := complU_mem_powerset U S
  rw [lubellWeight_eq_mk hC, lubellWeight_eq_mk hS]
  have hlen := length_complU hU hS
  have hsym := choose_symm (powerset_length_le hS)
  show (1 : Int) * (choose U.length S.length : Int) = 1 * (choose U.length (complU U S).length : Int)
  rw [hlen, hsym]

theorem subsetB_complU_iff {U S T : List Nat}
    (hS : S ∈ powerset U) :
    subsetB (complU U T) (complU U S) = subsetB S T := by
  apply Bool.eq_iff_iff.mpr
  simp only [subsetB_eq_true, mem_complU_iff]
  constructor
  · intro h z hzS
    by_cases hzT : z ∈ T
    · exact hzT
    · exact absurd hzS (h z ⟨powerset_subset hS z hzS, hzT⟩).2
  · intro h z ⟨hzU, hznotT⟩
    exact ⟨hzU, fun hzS => hznotT (h z hzS)⟩

theorem strictSubB_complU_iff {U S T : List Nat} (hU : U.Nodup)
    (hS : S ∈ powerset U) (hT : T ∈ powerset U) :
    strictSubB (complU U T) (complU U S) = strictSubB S T := by
  have hlenS := length_complU hU hS
  have hlenT := length_complU hU hT
  have hSle := powerset_length_le hS
  have hTle := powerset_length_le hT
  unfold strictSubB
  rw [subsetB_complU_iff hS, hlenS, hlenT]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)

theorem mem_unionU_iff {U A T : List Nat} (hA : A ∈ powerset U) (hT : T ∈ powerset (complU U A)) (z : Nat) :
    z ∈ unionU U A T ↔ z ∈ A ∨ z ∈ T := by
  simp only [unionU, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro (hzA | hzT)
    · exact ⟨powerset_subset hA z hzA, Or.inl hzA⟩
    · exact ⟨((mem_complU_iff z).mp (powerset_subset hT z hzT)).1, Or.inr hzT⟩

theorem diffU_mem_powerset {U A S : List Nat} (hS : S ∈ powerset U) :
    diffU S A ∈ powerset (complU U A) := by
  rw [mem_powerset_iff]
  exact List.Sublist.filter (fun z => !(z ∈ A)) ((mem_powerset_iff U S).mp hS)

theorem diffU_unionU {U A T : List Nat} (hU : U.Nodup) (hA : A ∈ powerset U) (hT : T ∈ powerset (complU U A)) :
    diffU (unionU U A T) A = T := by
  apply powerset_ext (hU.filter _) (diffU_mem_powerset (unionU_mem_powerset U A T)) hT
  intro z
  simp only [diffU, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, mem_unionU_iff hA hT]
  constructor
  · rintro ⟨hzA | hzT, hznotA⟩
    · exact absurd hzA hznotA
    · exact hzT
  · intro hzT
    exact ⟨Or.inr hzT, ((mem_complU_iff z).mp (powerset_subset hT z hzT)).2⟩

theorem unionU_diffU {U A S : List Nat} (hU : U.Nodup) (hA : A ∈ powerset U) (hS : S ∈ powerset U)
    (hsub : subsetB A S = true) :
    unionU U A (diffU S A) = S := by
  apply powerset_ext hU (unionU_mem_powerset U A _) hS
  intro z
  rw [mem_unionU_iff hA (diffU_mem_powerset hS)]
  simp only [diffU, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro (hzA | ⟨hzS, _⟩)
    · exact (subsetB_eq_true A S).mp hsub z hzA
    · exact hzS
  · intro hzS
    by_cases hzA : z ∈ A; exact Or.inl hzA; exact Or.inr ⟨hzS, hzA⟩

theorem length_unionU {U A T : List Nat} (hU : U.Nodup) (hA : A ∈ powerset U) (hT : T ∈ powerset (complU U A)) :
    (unionU U A T).length = A.length + T.length := by
  have hnd : (A ++ T).Nodup := by
    rw [List.nodup_append]
    refine ⟨powerset_nodup_elem hU hA, powerset_nodup_elem (hU.filter _) hT, ?_⟩
    intro x hxA y hyT heq; subst heq
    exact ((mem_complU_iff x).mp (powerset_subset hT x hyT)).2 hxA
  have hnd2 : (unionU U A T).Nodup := hU.filter _
  have hp : (A ++ T).Perm (unionU U A T) := by
    rw [perm_ext_iff_of_nodup' hnd hnd2]
    intro z; rw [List.mem_append, mem_unionU_iff hA hT]
  rw [← hp.length_eq, List.length_append]

theorem subsetB_unionU_iff {U A T1 T2 : List Nat} (hA : A ∈ powerset U)
    (hT1 : T1 ∈ powerset (complU U A)) (hT2 : T2 ∈ powerset (complU U A)) :
    subsetB (unionU U A T1) (unionU U A T2) = subsetB T1 T2 := by
  apply Bool.eq_iff_iff.mpr
  simp only [subsetB_eq_true, mem_unionU_iff hA hT1, mem_unionU_iff hA hT2]
  constructor
  · intro h z hz1
    have hznotA : z ∉ A := ((mem_complU_iff z).mp (powerset_subset hT1 z hz1)).2
    rcases h z (Or.inr hz1) with hzA | hz2
    · exact absurd hzA hznotA
    · exact hz2
  · intro h z hz
    rcases hz with hzA | hz1
    · exact Or.inl hzA
    · exact Or.inr (h z hz1)

theorem strictSubB_unionU_iff {U A T1 T2 : List Nat} (hU : U.Nodup) (hA : A ∈ powerset U)
    (hT1 : T1 ∈ powerset (complU U A)) (hT2 : T2 ∈ powerset (complU U A)) :
    strictSubB (unionU U A T1) (unionU U A T2) = strictSubB T1 T2 := by
  unfold strictSubB
  rw [subsetB_unionU_iff hA hT1 hT2, length_unionU hU hA hT1, length_unionU hU hA hT2]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)

theorem mem_powerset_of_subsetB {U A B : List Nat} (hU : U.Nodup)
    (hA : A ∈ powerset U) (hB : B ∈ powerset U) (hsub : subsetB A B = true) :
    A ∈ powerset B := by
  rw [mem_powerset_iff]
  have hAs := (mem_powerset_iff U A).mp hA
  have hBs := (mem_powerset_iff U B).mp hB
  have hAeq : A = B.filter (fun z => decide (z ∈ A)) := by
    apply sublist_ext_of_nodup hU hAs (List.filter_sublist.trans hBs)
    intro z; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hzA => ⟨(subsetB_eq_true A B).mp hsub z hzA, hzA⟩, fun h => h.2⟩
  rw [hAeq]; exact List.filter_sublist

theorem onChain_append_unionU {U A T π1 π2 : List Nat} (hU : U.Nodup)
    (hA : A ∈ powerset U) (hT : T ∈ powerset (complU U A))
    (hπ1 : π1.Perm A) :
    onChain (π1 ++ π2) (unionU U A T) = onChain π2 T := by
  have hlenU := length_unionU hU hA hT
  have hlen1 : π1.length = A.length := hπ1.length_eq
  have htake : (π1 ++ π2).take (unionU U A T).length = π1 ++ π2.take T.length := by
    rw [hlenU, ← hlen1, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  apply Bool.eq_iff_iff.mpr
  rw [onChain_iff, onChain_iff, htake]
  constructor
  · intro h z hzT
    have hz := h z ((mem_unionU_iff hA hT z).mpr (Or.inr hzT))
    rcases List.mem_append.mp hz with hz1 | hz2
    · exact absurd (hπ1.mem_iff.mp hz1) ((mem_complU_iff z).mp (powerset_subset hT z hzT)).2
    · exact hz2
  · intro h z hzU
    rcases (mem_unionU_iff hA hT z).mp hzU with hzA | hzT
    · exact List.mem_append.mpr (Or.inl (hπ1.mem_iff.mpr hzA))
    · exact List.mem_append.mpr (Or.inr (h z hzT))

theorem onChain_append_sub {A B π1 π2 : List Nat}
    (hπ1 : π1.Perm B) (hsub : A.length ≤ B.length) :
    onChain (π1 ++ π2) A = onChain π1 A := by
  unfold onChain
  have hle : A.length ≤ π1.length := by rw [hπ1.length_eq]; exact hsub
  rw [List.take_append_of_le_length hle]

/-- Multinomial Lubell weight identity:
    `lubellWeight U A * lubellWeight (U \ A) (B \ A) ≈ lubellWeight U B * lubellWeight B A`
    for `A ⊆ B ⊆ U`. -/
theorem lubellWeight_mul_split {U A B : List Nat} (hU : U.Nodup)
    (hA : A ∈ powerset U) (hB : B ∈ powerset U) (hsub : subsetB A B = true) :
    lubellWeight U A * lubellWeight (complU U A) (diffU B A) ≈
    lubellWeight U B * lubellWeight B A := by
  have hD : diffU B A ∈ powerset (complU U A) := diffU_mem_powerset hB
  have hAB : A ∈ powerset B := mem_powerset_of_subsetB hU hA hB hsub
  rw [lubellWeight_eq_mk hA, lubellWeight_eq_mk hD, lubellWeight_eq_mk hB, lubellWeight_eq_mk hAB]
  have hlenC : (complU U A).length = U.length - A.length := length_complU hU hA
  have hlenB : B.length = A.length + (diffU B A).length := by
    have h1 := length_unionU hU hA hD
    rw [unionU_diffU hU hA hB hsub] at h1; exact h1
  have hAB_le : A.length ≤ B.length := by omega
  have hBU_le : B.length ≤ U.length := powerset_length_le hB
  have hAU_le : A.length ≤ U.length := powerset_length_le hA
  have hDU_le : (diffU B A).length ≤ (complU U A).length := powerset_length_le hD
  have hfact_eq : choose U.length A.length * choose (complU U A).length (diffU B A).length =
      choose U.length B.length * choose B.length A.length := by
    have h1 := choose_mul_fact hAU_le
    have h2 := choose_mul_fact hDU_le
    have h3 := choose_mul_fact hBU_le
    have h4 := choose_mul_fact hAB_le
    have hD_eq : (diffU B A).length = B.length - A.length := by omega
    have hRest_eq : (complU U A).length - (diffU B A).length = U.length - B.length := by omega
    have h2' : choose (complU U A).length (diffU B A).length * (fact (B.length - A.length) * fact (U.length - B.length)) =
               fact (U.length - A.length) := by
      rw [← hD_eq, ← hRest_eq, ← hlenC]; exact h2
    let M := fact A.length * fact (B.length - A.length) * fact (U.length - B.length) * fact (U.length - A.length) * fact B.length
    have hMpos : 0 < M :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)) (fact_pos _)) (fact_pos _)
    have hL : (choose U.length A.length * choose (complU U A).length (diffU B A).length) * M =
              fact U.length * fact (U.length - A.length) * fact B.length := by
      calc (choose U.length A.length * choose (complU U A).length (diffU B A).length) * M
          = (choose U.length A.length * (fact A.length * fact (U.length - A.length))) *
            (choose (complU U A).length (diffU B A).length * (fact (B.length - A.length) * fact (U.length - B.length))) *
            fact B.length := by dsimp only [M]; ac_rfl
        _ = fact U.length * fact (U.length - A.length) * fact B.length := by rw [h1, h2']
    have hR : (choose U.length B.length * choose B.length A.length) * M =
              fact U.length * fact (U.length - A.length) * fact B.length := by
      calc (choose U.length B.length * choose B.length A.length) * M
          = (choose U.length B.length * (fact B.length * fact (U.length - B.length))) *
            (choose B.length A.length * (fact A.length * fact (B.length - A.length))) *
            fact (U.length - A.length) := by dsimp only [M]; ac_rfl
        _ = fact U.length * fact B.length * fact (U.length - A.length) := by rw [h3, h4]
        _ = fact U.length * fact (U.length - A.length) * fact B.length := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_right hMpos (hL.trans hR.symm)
  show (1 * 1 : Int) * ((choose U.length B.length * choose B.length A.length : Nat) : Int) =
       (1 * 1 : Int) * ((choose U.length A.length * choose (complU U A).length (diffU B A).length : Nat) : Int)
  rw [hfact_eq]

/-! ## 3-Antichain Partition `F = A ⊔ B ⊔ C` & Chain Atoms -/

/-- Minimal elements of `F`. -/
def famA (U : List Nat) (F : List Nat → Bool) (S : List Nat) : Bool :=
  F S && !(hasStrictSub U F S)

/-- Middle elements of `F` (having both a strict subset and a strict superset in `F`). -/
def famB (U : List Nat) (F : List Nat → Bool) (S : List Nat) : Bool :=
  F S && hasStrictSub U F S && hasStrictSup U F S

/-- Non-minimal maximal elements of `F`. -/
def famC (U : List Nat) (F : List Nat → Bool) (S : List Nat) : Bool :=
  F S && hasStrictSub U F S && !(hasStrictSup U F S)

theorem famA_antichain {U : List Nat} (hU : U.Nodup) (F : List Nat → Bool) :
    IsAntichain U (famA U F) := by
  intro S hS T hT hAS hAT hsub
  by_cases hEq : S = T
  · exact hEq
  · exfalso
    simp only [famA, Bool.and_eq_true, Bool.not_eq_true'] at hAS hAT
    have hst : strictSubB S T = true := (strict_sub_iff hU hS hT).mpr ⟨(subsetB_eq_true S T).mp hsub, hEq⟩
    have ht : hasStrictSub U F T = true :=
      List.any_eq_true.mpr ⟨S, List.mem_filter.mpr ⟨hS, hAS.1⟩, hst⟩
    rw [ht] at hAT; exact Bool.noConfusion hAT.2

theorem famC_antichain {U : List Nat} (hU : U.Nodup) (F : List Nat → Bool) :
    IsAntichain U (famC U F) := by
  intro S hS T hT hCS hCT hsub
  by_cases hEq : S = T
  · exact hEq
  · exfalso
    simp only [famC, Bool.and_eq_true, Bool.not_eq_true'] at hCS hCT
    have hst : strictSubB S T = true := (strict_sub_iff hU hS hT).mpr ⟨(subsetB_eq_true S T).mp hsub, hEq⟩
    have ht : hasStrictSup U F S = true :=
      List.any_eq_true.mpr ⟨T, List.mem_filter.mpr ⟨hT, hCT.1.1⟩, hst⟩
    rw [ht] at hCS; exact Bool.noConfusion hCS.2

theorem famB_antichain {U : List Nat} (hU : U.Nodup) {F : List Nat → Bool} (hQ2 : IsQ2Free U F) :
    IsAntichain U (famB U F) := by
  intro B1 hB1 B2 hB2 h1 h2 hsub
  by_cases hEq : B1 = B2
  · exact hEq
  · exfalso
    simp only [famB, Bool.and_eq_true] at h1 h2
    rcases List.any_eq_true.mp h1.1.2 with ⟨A, hAf, hstAB1⟩
    rcases List.mem_filter.mp hAf with ⟨hAp, hFA⟩
    rcases List.any_eq_true.mp h2.2 with ⟨C, hCf, hstB2C⟩
    rcases List.mem_filter.mp hCf with ⟨hCp, hFC⟩
    have hstB1B2 : strictSubB B1 B2 = true :=
      (strict_sub_iff hU hB1 hB2).mpr ⟨(subsetB_eq_true B1 B2).mp hsub, hEq⟩
    have hstAB2 : strictSubB A B2 = true :=
      (strict_sub_iff hU hAp hB2).mpr
        ⟨fun z hz => ((strict_sub_iff hU hB1 hB2).mp hstB1B2).1 z (((strict_sub_iff hU hAp hB1).mp hstAB1).1 z hz),
         fun heq => by
           have l1 : A.length < B1.length := by unfold strictSubB at hstAB1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstAB1; exact hstAB1.2
           have l2 : B1.length < B2.length := by unfold strictSubB at hstB1B2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstB1B2; exact hstB1B2.2
           rw [heq] at l1; omega⟩
    have hstB1C : strictSubB B1 C = true :=
      (strict_sub_iff hU hB1 hCp).mpr
        ⟨fun z hz => ((strict_sub_iff hU hB2 hCp).mp hstB2C).1 z (((strict_sub_iff hU hB1 hB2).mp hstB1B2).1 z hz),
         fun heq => by
           have l1 : B1.length < B2.length := by unfold strictSubB at hstB1B2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstB1B2; exact hstB1B2.2
           have l2 : B2.length < C.length := by unfold strictSubB at hstB2C; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstB2C; exact hstB2C.2
           rw [heq] at l1; omega⟩
    exact hEq (hQ2 A hAp B1 hB1 B2 hB2 C hCp hFA h1.1.1 h2.1.1 hFC hstAB1 hstAB2 hstB1C hstB2C)

theorem lubell_three_partition (U : List Nat) (F : List Nat → Bool) :
    lubell U F ≈ lubell U (famA U F) + lubell U (famB U F) + lubell U (famC U F) := by
  unfold lubell
  have h1 := Q.eq_symm (sumQ_filter_add ((powerset U).filter F) (fun S => !(hasStrictSub U F S)) (fun S => lubellWeight U S))
  have hfA : ((powerset U).filter F).filter (fun S => !(hasStrictSub U F S)) = (powerset U).filter (famA U F) := by
    rw [List.filter_filter]; congr 1; funext S; simp [famA, Bool.and_comm]
  have hfBC : ((powerset U).filter F).filter (fun S => !(!(hasStrictSub U F S))) =
      (powerset U).filter (fun S => F S && hasStrictSub U F S) := by
    rw [List.filter_filter]; congr 1; funext S; simp [Bool.and_comm]
  rw [hfA, hfBC] at h1
  have h2 := Q.eq_symm (sumQ_filter_add ((powerset U).filter (fun S => F S && hasStrictSub U F S))
    (fun S => hasStrictSup U F S) (fun S => lubellWeight U S))
  have hfB : ((powerset U).filter (fun S => F S && hasStrictSub U F S)).filter (fun S => hasStrictSup U F S) =
      (powerset U).filter (famB U F) := by
    rw [List.filter_filter]; congr 1; funext S; simp [famB, Bool.and_comm]
  have hfC : ((powerset U).filter (fun S => F S && hasStrictSub U F S)).filter (fun S => !(hasStrictSup U F S)) =
      (powerset U).filter (famC U F) := by
    rw [List.filter_filter]; congr 1; funext S; simp [famC, Bool.and_comm]
  rw [hfB, hfC] at h2
  exact Q.eq_trans h1 (Q.eq_trans (Q.add_congr (Q.eq_refl _) h2) (Q.eq_symm (Q.add_assoc _ _ _)))

/-- Atom probabilities over maximal chains `π ∈ perms U` avoiding `famB`. -/
def p000 (U : List Nat) (F : List Nat → Bool) : Q :=
  Q.divNat (sumQ (perms U) (fun π =>
    if !(hitsChain U (famA U F) π) && !(hitsChain U (famB U F) π) && !(hitsChain U (famC U F) π) then 1 else 0))
    (fact U.length) (fact_pos _)

def p100 (U : List Nat) (F : List Nat → Bool) : Q :=
  Q.divNat (sumQ (perms U) (fun π =>
    if hitsChain U (famA U F) π && !(hitsChain U (famB U F) π) && !(hitsChain U (famC U F) π) then 1 else 0))
    (fact U.length) (fact_pos _)

def p001 (U : List Nat) (F : List Nat → Bool) : Q :=
  Q.divNat (sumQ (perms U) (fun π =>
    if !(hitsChain U (famA U F) π) && !(hitsChain U (famB U F) π) && hitsChain U (famC U F) π then 1 else 0))
    (fact U.length) (fact_pos _)

def p101 (U : List Nat) (F : List Nat → Bool) : Q :=
  Q.divNat (sumQ (perms U) (fun π =>
    if hitsChain U (famA U F) π && !(hitsChain U (famB U F) π) && hitsChain U (famC U F) π then 1 else 0))
    (fact U.length) (fact_pos _)

/-- Lower conditional hit probability `α(B)` for `B ∈ famB U F`:
    fraction of `π1 ∈ perms B` hitting some `A ∈ famA U F` strictly below `B`. -/
def alphaB (U : List Nat) (F : List Nat → Bool) (B : List Nat) : Q :=
  let Alow := (powerset U).filter (fun A => famA U F A && strictSubB A B)
  Q.divNat (sumQ (perms B) (fun π1 => if Alow.any (fun A => onChain π1 A) then 1 else 0))
    (fact B.length) (fact_pos _)

theorem p_atom_nonneg (U : List Nat) (F : List Nat → Bool) :
    (0 : Q) ≤ p000 U F ∧ (0 : Q) ≤ p100 U F ∧ (0 : Q) ≤ p001 U F ∧ (0 : Q) ≤ p101 U F := by
  have hgen : ∀ (pred : List Nat → Bool),
      (0 : Q) ≤ Q.divNat (sumQ (perms U) (fun π => if pred π then 1 else 0)) (fact U.length) (fact_pos _) := by
    intro pred
    have h0 : Q.divNat 0 (fact U.length) (fact_pos _) ≈ 0 := by
      show (0 : Int) * 1 = 0 * ((1 * fact U.length : Nat) : Int); simp
    exact Q.le_congr h0 (Q.eq_refl _)
      (Q.divNat_le_divNat _ (fact_pos _) (sumQ_nonneg (fun _ _ => by split <;> decide)))
  exact ⟨hgen _, hgen _, hgen _, hgen _⟩

theorem alphaB_bounds (U : List Nat) (F : List Nat → Bool) (B : List Nat) :
    (0 : Q) ≤ alphaB U F B ∧ alphaB U F B ≤ 1 := by
  unfold alphaB
  have h0 : (0 : Q) ≤ sumQ (perms B) (fun π1 => if ((powerset U).filter (fun A => famA U F A && strictSubB A B)).any (fun A => onChain π1 A) then 1 else 0) :=
    sumQ_nonneg (fun _ _ => by split <;> decide)
  have h1 : sumQ (perms B) (fun π1 => if ((powerset U).filter (fun A => famA U F A && strictSubB A B)).any (fun A => onChain π1 A) then 1 else 0) ≤
      Q.ofNat (fact B.length) :=
    Q.le_congr (Q.eq_refl _)
      (Q.eq_trans (sumQ_const (perms B) 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms]; exact Q.eq_refl _)))
      (sumQ_le_sumQ (fun _ _ => by split <;> decide))
  have hd0 : Q.divNat 0 (fact B.length) (fact_pos _) ≈ 0 := by show (0 : Int) * 1 = 0 * ((1 * fact B.length : Nat) : Int); simp
  have hd1 : Q.divNat (Q.ofNat (fact B.length)) (fact B.length) (fact_pos _) ≈ 1 := by
    show (fact B.length : Int) * 1 = 1 * ((1 * fact B.length : Nat) : Int); simp
  exact ⟨Q.le_congr hd0 (Q.eq_refl _) (Q.divNat_le_divNat _ (fact_pos _) h0),
         Q.le_congr (Q.eq_refl _) hd1 (Q.divNat_le_divNat _ (fact_pos _) h1)⟩

/-- On any chain `π = π1 ++ π2` hitting `B ∈ famB`, hitting `famA` depends ONLY on `π1`
    and equals hitting `{A ∈ famA : A ⊂ B}` on `π1`. -/
theorem hitsA_on_B_chain {U B π1 π2 : List Nat} (hU : U.Nodup) {F : List Nat → Bool}
    (hB : B ∈ powerset U) (hBF : famB U F B = true)
    (hπ1 : π1 ∈ perms B) (hπ2 : π2 ∈ perms (complU U B)) :
    hitsChain U (famA U F) (π1 ++ π2) =
    ((powerset U).filter (fun A => famA U F A && strictSubB A B)).any (fun A => onChain π1 A) := by
  have hp1 : π1.Perm B := (mem_perms_iff B π1).mp hπ1
  have hp2 : π2.Perm (complU U B) := (mem_perms_iff _ π2).mp hπ2
  have hπU : (π1 ++ π2) ∈ perms U := by
    have hnd : (B ++ complU U B).Nodup := by
      rw [List.nodup_append]; refine ⟨powerset_nodup_elem hU hB, hU.filter _, ?_⟩
      intro x hx y hy heq; subst heq; exact ((mem_complU_iff x).mp hy).2 hx
    have hpU : (B ++ complU U B).Perm U := by
      rw [perm_ext_iff_of_nodup' hnd hU]
      intro z; simp only [List.mem_append, mem_complU_iff]
      constructor
      · rintro (h | h); exact powerset_subset hB z h; exact h.1
      · intro hzU; by_cases h : z ∈ B; exact Or.inl h; exact Or.inr ⟨hzU, h⟩
    exact (mem_perms_iff U _).mpr ((hp1.append hp2).trans hpU)
  have honB : onChain (π1 ++ π2) B = true :=
    (onChain_perm_take hU hπU hB).mpr (by rw [← hp1.length_eq, List.take_left]; exact hp1)
  simp only [famB, Bool.and_eq_true] at hBF
  apply Bool.eq_iff_iff.mpr
  unfold hitsChain
  simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨A, ⟨hAp, hAF⟩, honA⟩
    have hAnotB : A ≠ B := by
      intro heq; subst heq
      simp only [famA, Bool.and_eq_true, Bool.not_eq_true'] at hAF
      rw [hBF.1.2] at hAF; exact Bool.noConfusion hAF.2
    have hstAB : strictSubB A B = true := by
      rcases onChain_comparable hU hπU hAp hB honA honB with hsub | hsub
      · exact (strict_sub_iff hU hAp hB).mpr ⟨hsub, hAnotB⟩
      · exfalso
        have hstBA : strictSubB B A = true := (strict_sub_iff hU hB hAp).mpr ⟨hsub, fun h => hAnotB h.symm⟩
        have ht : hasStrictSub U F A = true :=
          List.any_eq_true.mpr ⟨B, List.mem_filter.mpr ⟨hB, hBF.1.1⟩, hstBA⟩
        simp only [famA, Bool.and_eq_true, Bool.not_eq_true'] at hAF
        rw [ht] at hAF; exact Bool.noConfusion hAF.2
    have hlen : A.length ≤ B.length := by
      unfold strictSubB at hstAB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstAB; omega
    rw [onChain_append_sub hp1 hlen] at honA
    exact ⟨A, ⟨hAp, hAF, hstAB⟩, honA⟩
  · rintro ⟨A, ⟨hAp, hAF, hstAB⟩, honA⟩
    have hlen : A.length ≤ B.length := by
      unfold strictSubB at hstAB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstAB; omega
    exact ⟨A, ⟨hAp, hAF⟩, by rw [onChain_append_sub hp1 hlen]; exact honA⟩

/-- On any chain `π = π1 ++ π2` hitting `B ∈ famB` (for `Q₂`-free `F`), hitting `famC` depends
    ONLY on `π2` and equals hitting `{T ∈ F : B ⊂ T}` on `B ++ π2`. -/
theorem hitsC_on_B_chain {U B π1 π2 : List Nat} (hU : U.Nodup) {F : List Nat → Bool}
    (hQ2 : IsQ2Free U F) (hB : B ∈ powerset U) (hBF : famB U F B = true)
    (hπ1 : π1 ∈ perms B) (hπ2 : π2 ∈ perms (complU U B)) :
    hitsChain U (famC U F) (π1 ++ π2) =
    ((powerset U).filter (fun T => F T && strictSubB B T)).any (fun T => onChain (B ++ π2) T) := by
  have hp1 : π1.Perm B := (mem_perms_iff B π1).mp hπ1
  have hp2 : π2.Perm (complU U B) := (mem_perms_iff _ π2).mp hπ2
  have hπU : (π1 ++ π2) ∈ perms U := by
    have hnd : (B ++ complU U B).Nodup := by
      rw [List.nodup_append]; refine ⟨powerset_nodup_elem hU hB, hU.filter _, ?_⟩
      intro x hx y hy heq; subst heq; exact ((mem_complU_iff x).mp hy).2 hx
    have hpU : (B ++ complU U B).Perm U := by
      rw [perm_ext_iff_of_nodup' hnd hU]
      intro z; simp only [List.mem_append, mem_complU_iff]
      constructor
      · rintro (h | h); exact powerset_subset hB z h; exact h.1
      · intro hzU; by_cases h : z ∈ B; exact Or.inl h; exact Or.inr ⟨hzU, h⟩
    exact (mem_perms_iff U _).mpr ((hp1.append hp2).trans hpU)
  have honB : onChain (π1 ++ π2) B = true :=
    (onChain_perm_take hU hπU hB).mpr (by rw [← hp1.length_eq, List.take_left]; exact hp1)
  simp only [famB, Bool.and_eq_true] at hBF
  -- Helper: for any T ∈ powerset U with B ⊆ T, onChain (π1 ++ π2) T = onChain (B ++ π2) T.
  have hon_above : ∀ T, T ∈ powerset U → subsetB B T = true →
      onChain (π1 ++ π2) T = onChain (B ++ π2) T := by
    intro T hTp hsub
    have hTd : T = unionU U B (diffU T B) := (unionU_diffU hU hB hTp hsub).symm
    have hD : diffU T B ∈ powerset (complU U B) := diffU_mem_powerset hTp
    have h1 := onChain_append_unionU (π2 := π2) hU hB hD hp1
    have h2 := onChain_append_unionU (π2 := π2) hU hB hD (List.Perm.refl B)
    rw [← hTd] at h1 h2
    exact h1.trans h2.symm
  apply Bool.eq_iff_iff.mpr
  unfold hitsChain
  simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨C, ⟨hCp, hCF⟩, honC⟩
    have hCnotB : C ≠ B := by
      intro heq; subst heq
      simp only [famC, Bool.and_eq_true, Bool.not_eq_true'] at hCF
      rw [hBF.2] at hCF; exact Bool.noConfusion hCF.2
    have hstBC : strictSubB B C = true := by
      rcases onChain_comparable hU hπU hB hCp honB honC with hsub | hsub
      · exact (strict_sub_iff hU hB hCp).mpr ⟨hsub, fun h => hCnotB h.symm⟩
      · exfalso
        have hstCB : strictSubB C B = true := (strict_sub_iff hU hCp hB).mpr ⟨hsub, hCnotB⟩
        have ht : hasStrictSup U F C = true :=
          List.any_eq_true.mpr ⟨B, List.mem_filter.mpr ⟨hB, hBF.1.1⟩, hstCB⟩
        simp only [famC, Bool.and_eq_true, Bool.not_eq_true'] at hCF
        rw [ht] at hCF; exact Bool.noConfusion hCF.2
    have hsub : subsetB B C = true := by unfold strictSubB at hstBC; simp only [Bool.and_eq_true] at hstBC; exact hstBC.1
    rw [hon_above C hCp hsub] at honC
    simp only [famC, Bool.and_eq_true] at hCF
    exact ⟨C, ⟨hCp, hCF.1.1, hstBC⟩, honC⟩
  · rintro ⟨T, ⟨hTp, hFT, hstBT⟩, honT⟩
    -- Every strict superset T ∈ F of B ∈ famB MUST lie in famC (by famB_antichain).
    have hCT : famC U F T = true := by
      have hsub_T : hasStrictSub U F T = true :=
        List.any_eq_true.mpr ⟨B, List.mem_filter.mpr ⟨hB, hBF.1.1⟩, hstBT⟩
      have hno_sup : hasStrictSup U F T = false := by
        cases hs : hasStrictSup U F T with
        | false => rfl
        | true =>
          exfalso
          have hBT : famB U F T = true := by simp [famB, hFT, hsub_T, hs]
          have hsub : subsetB B T = true := by unfold strictSubB at hstBT; simp only [Bool.and_eq_true] at hstBT; exact hstBT.1
          have hEq := famB_antichain hU hQ2 B hB T hTp (by simp [famB, hBF.1.1, hBF.1.2, hBF.2]) hBT hsub
          exact ((strict_sub_iff hU hB hTp).mp hstBT).2 hEq
      simp [famC, hFT, hsub_T, hno_sup]
    have hsub : subsetB B T = true := by unfold strictSubB at hstBT; simp only [Bool.and_eq_true] at hstBT; exact hstBT.1
    exact ⟨T, ⟨hTp, hCT⟩, by rw [hon_above T hTp hsub]; exact honT⟩

/-- **Chain-Independence Factorization for any `B ∈ famB`:**
    For any `g1 g2 : Bool → Q`, averaging `g1 (hitsA π) * g2 (hitsC π)` over all chains `π`
    hitting `B` factorizes as `lubellWeight U B * avg(g1) * avg(g2)`. -/
theorem prefix_split_indep {U B : List Nat} (hU : U.Nodup) {F : List Nat → Bool}
    (hQ2 : IsQ2Free U F) (hB : B ∈ powerset U) (hBF : famB U F B = true)
    (g1 g2 : Bool → Q) :
    let Alow := (powerset U).filter (fun A => famA U F A && strictSubB A B)
    let Fup := (powerset U).filter (fun T => F T && strictSubB B T)
    let avg1 := Q.divNat (sumQ (perms B) (fun π1 => g1 (Alow.any (fun A => onChain π1 A)))) (fact B.length) (fact_pos _)
    let avg2 := Q.divNat (sumQ (perms (complU U B)) (fun π2 => g2 (Fup.any (fun T => onChain (B ++ π2) T)))) (fact (complU U B).length) (fact_pos _)
    Q.divNat (sumQ ((perms U).filter (fun π => onChain π B))
      (fun π => g1 (hitsChain U (famA U F) π) * g2 (hitsChain U (famC U F) π))) (fact U.length) (fact_pos _) ≈
    lubellWeight U B * (avg1 * avg2) := by
  intro Alow Fup avg1 avg2
  have hsplit := sumQ_perms_prefix_split hU hB (fun π => g1 (hitsChain U (famA U F) π) * g2 (hitsChain U (famC U F) π))
  have hrew : sumQ (perms B) (fun π1 => sumQ (perms (complU U B)) (fun π2 =>
        g1 (hitsChain U (famA U F) (π1 ++ π2)) * g2 (hitsChain U (famC U F) (π1 ++ π2)))) ≈
      sumQ (perms B) (fun π1 => g1 (Alow.any (fun A => onChain π1 A))) *
      sumQ (perms (complU U B)) (fun π2 => g2 (Fup.any (fun T => onChain (B ++ π2) T))) := by
    have hinner : ∀ π1, π1 ∈ perms B →
        sumQ (perms (complU U B)) (fun π2 => g1 (hitsChain U (famA U F) (π1 ++ π2)) * g2 (hitsChain U (famC U F) (π1 ++ π2))) ≈
        g1 (Alow.any (fun A => onChain π1 A)) * sumQ (perms (complU U B)) (fun π2 => g2 (Fup.any (fun T => onChain (B ++ π2) T))) := by
      intro π1 hπ1
      refine Q.eq_trans (sumQ_congr (fun π2 hπ2 => ?_)) (sumQ_mul_left _ _ _)
      rw [hitsA_on_B_chain hU hB hBF hπ1 hπ2, hitsC_on_B_chain hU hQ2 hB hBF hπ1 hπ2]
      exact Q.eq_refl _
    exact Q.eq_trans (sumQ_congr hinner) (sumQ_mul_right _ _ _)
  let S1 := sumQ (perms B) (fun π1 => g1 (Alow.any (fun A => onChain π1 A)))
  let S2 := sumQ (perms (complU U B)) (fun π2 => g2 (Fup.any (fun T => onChain (B ++ π2) T)))
  have hden : Q.divNat (S1 * S2) (fact U.length) (fact_pos _) ≈ lubellWeight U B * (avg1 * avg2) := by
    rw [lubellWeight_eq_mk hB]
    have hch := choose_mul_fact (powerset_length_le hB)
    have hlenC := length_complU hU hB
    have hch' : choose U.length B.length * (fact B.length * fact (complU U B).length) = fact U.length := by
      rw [hlenC]; exact hch
    show (S1.num * S2.num) * ((choose U.length B.length * ((S1.den * fact B.length) * (S2.den * fact (complU U B).length)) : Nat) : Int) =
         (1 * (S1.num * S2.num)) * (((S1.den * S2.den) * fact U.length : Nat) : Int)
    rw [← hch']
    simp only [Int.one_mul, Int.natCast_mul]
    ac_rfl
  exact Q.eq_trans (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) (Q.eq_trans hsplit hrew) rfl) hden

/-- Summing any chain functional `f` over chains hitting an antichain `M` decomposes cleanly
    as `∑_{S ∈ M} ∑_{π : onChain π S} f π`. -/
theorem sumQ_hitsAntichain_decomp {U : List Nat} (hU : U.Nodup) {M : List Nat → Bool}
    (hM : IsAntichain U M) (f : List Nat → Q) :
    sumQ (perms U) (fun π => if hitsChain U M π then f π else 0) ≈
    sumQ ((powerset U).filter M) (fun S => sumQ ((perms U).filter (fun π => onChain π S)) f) := by
  have hterm : ∀ π, π ∈ perms U →
      (if hitsChain U M π then f π else 0) ≈
      sumQ ((powerset U).filter M) (fun S => if onChain π S then f π else 0) := by
    intro π hπ
    have hfilt := sumQ_filter_eq_if ((powerset U).filter M) (fun S => onChain π S) (fun _ => f π)
    let hits := ((powerset U).filter M).filter (fun S => onChain π S)
    have hnd : hits.Nodup := ((nodup_powerset hU).filter M).filter _
    cases hh : hits with
    | nil =>
      have hfalse : hitsChain U M π = false := by
        unfold hitsChain
        cases hb : ((powerset U).filter M).any (fun S => onChain π S) with
        | false => rfl
        | true =>
          rcases List.any_eq_true.mp hb with ⟨S, hS, hon⟩
          have hmem : S ∈ hits := List.mem_filter.mpr ⟨hS, hon⟩
          rw [hh] at hmem; exact absurd hmem List.not_mem_nil
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have h0 : sumQ hits (fun _ => f π) = 0 := by rw [hh]; rfl
      exact Q.eq_trans (by rw [← h0]; exact Q.eq_refl _) hfilt
    | cons S rest =>
      have htrue : hitsChain U M π = true := by
        unfold hitsChain
        have hS : S ∈ hits := by rw [hh]; exact List.mem_cons_self ..
        rcases List.mem_filter.mp hS with ⟨hSM, hon⟩
        exact List.any_eq_true.mpr ⟨S, hSM, hon⟩
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons T ts =>
          exfalso
          have hS : S ∈ hits := by rw [hh]; exact List.mem_cons_self ..
          have hT : T ∈ hits := by rw [hh]; exact List.mem_cons_of_mem S (List.mem_cons_self ..)
          rcases List.mem_filter.mp hS with ⟨hS1, honS⟩
          rcases List.mem_filter.mp hT with ⟨hT1, honT⟩
          rcases List.mem_filter.mp hS1 with ⟨hSp, hSM⟩
          rcases List.mem_filter.mp hT1 with ⟨hTp, hTM⟩
          have hST : S = T := by
            rcases onChain_comparable hU hπ hSp hTp honS honT with hsub | hsub
            · exact hM S hSp T hTp hSM hTM ((subsetB_eq_true S T).mpr hsub)
            · exact (hM T hTp S hSp hTM hSM ((subsetB_eq_true T S).mpr hsub)).symm
          rw [hh] at hnd
          rcases List.nodup_cons.mp hnd with ⟨hSnot, _⟩
          exact hSnot (hST ▸ List.mem_cons_self ..)
      simp only [htrue, ↓reduceIte]
      have h1 : f π ≈ sumQ hits (fun _ => f π) := by
        rw [hh, hrest]; simp only [sumQ_cons, sumQ_nil]; exact Q.eq_symm (Q.add_zero (f π))
      exact Q.eq_trans h1 hfilt
  have hswap := sumQ_swap (perms U) ((powerset U).filter M) (fun π S => if onChain π S then f π else 0)
  have hinner : ∀ S, S ∈ (powerset U).filter M →
      sumQ (perms U) (fun π => if onChain π S then f π else 0) ≈
      sumQ ((perms U).filter (fun π => onChain π S)) f :=
    fun S _ => Q.eq_symm (sumQ_filter_eq_if (perms U) (fun π => onChain π S) f)
  exact Q.eq_trans (sumQ_congr hterm) (Q.eq_trans hswap (sumQ_congr hinner))

/-- Exact atom decomposition identities for any `Q₂`-free family `F` on `U`:
    1. `p000 + p100 + p001 + p101 + lubell U (famB U F) ≈ 1`
    2. `lubell U (famA U F) ≈ p100 + p101 + ∑_{B ∈ famB} w_B * α(B)`
    3. `lubell U (famC U F) ≈ p001 + p101 + ∑_{B ∈ famB} w_B * γ(B)`
    4. `lubell U F ≈ p100 + p001 + 2*p101 + ∑_{B ∈ famB} w_B * (1 + α(B) + γ(B))`. -/
theorem atom_identities {U : List Nat} (hU : U.Nodup) {F : List Nat → Bool} (hQ2 : IsQ2Free U F) :
    (p000 U F + p100 U F + p001 U F + p101 U F + lubell U (famB U F) ≈ 1) ∧
    (lubell U (famA U F) ≈ p100 U F + p101 U F +
      sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B)) ∧
    (lubell U (famC U F) ≈ p001 U F + p101 U F +
      sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * gamma U F B)) ∧
    (lubell U F ≈ p100 U F + p001 U F + (2 : Q) * p101 U F +
      sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (1 + alphaB U F B + gamma U F B))) := by
  have hA_anti := famA_antichain hU F
  have hB_anti := famB_antichain hU hQ2
  have hC_anti := famC_antichain hU F
  have hdiv_sum : ∀ (xs : List (List Nat)) (f : List Nat → Q),
      Q.divNat (sumQ xs f) (fact U.length) (fact_pos _) ≈
      sumQ xs (fun x => Q.divNat (f x) (fact U.length) (fact_pos _)) := by
    intro xs f
    exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
      (Q.eq_trans (Q.eq_symm (sumQ_mul_right xs f _))
        (sumQ_congr (fun x _ => Q.eq_symm (Q.divNat_eq_mul_inv (f x) _ _))))
  -- Identity 1: sum of 4 atoms + lubell B ≈ 1
  have hId1 : p000 U F + p100 U F + p001 U F + p101 U F + lubell U (famB U F) ≈ 1 := by
    have hpt : ∀ π, π ∈ perms U →
        (if !(hitsChain U (famA U F) π) && !(hitsChain U (famB U F) π) && !(hitsChain U (famC U F) π) then (1 : Q) else 0) +
        (if hitsChain U (famA U F) π && !(hitsChain U (famB U F) π) && !(hitsChain U (famC U F) π) then (1 : Q) else 0) +
        (if !(hitsChain U (famA U F) π) && !(hitsChain U (famB U F) π) && hitsChain U (famC U F) π then (1 : Q) else 0) +
        (if hitsChain U (famA U F) π && !(hitsChain U (famB U F) π) && hitsChain U (famC U F) π then (1 : Q) else 0) +
        (if hitsChain U (famB U F) π then (1 : Q) else 0) ≈ 1 := by
      intro π _
      cases hitsChain U (famA U F) π <;> cases hitsChain U (famB U F) π <;> cases hitsChain U (famC U F) π <;> decide
    have hsum1 : sumQ (perms U) (fun _ => (1 : Q)) ≈ Q.ofNat (fact U.length) :=
      Q.eq_trans (sumQ_const _ 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms]; exact Q.eq_refl _))
    have hdiv1 : Q.divNat (Q.ofNat (fact U.length)) (fact U.length) (fact_pos _) ≈ 1 := by
      show (fact U.length : Int) * 1 = 1 * ((1 * fact U.length : Nat) : Int); simp
    have hdiv_comb : p000 U F + p100 U F + p001 U F + p101 U F +
        Q.divNat (sumQ (perms U) (fun π => if hitsChain U (famB U F) π then 1 else 0)) (fact U.length) (fact_pos _) ≈ 1 := by
      unfold p000 p100 p001 p101
      have hs : sumQ (perms U) (fun π => if !(hitsChain U (famA U F) π) && !(hitsChain U (famB U F) π) && !(hitsChain U (famC U F) π) then (1 : Q) else 0) +
          sumQ (perms U) (fun π => if hitsChain U (famA U F) π && !(hitsChain U (famB U F) π) && !(hitsChain U (famC U F) π) then (1 : Q) else 0) +
          sumQ (perms U) (fun π => if !(hitsChain U (famA U F) π) && !(hitsChain U (famB U F) π) && hitsChain U (famC U F) π then (1 : Q) else 0) +
          sumQ (perms U) (fun π => if hitsChain U (famA U F) π && !(hitsChain U (famB U F) π) && hitsChain U (famC U F) π then (1 : Q) else 0) +
          sumQ (perms U) (fun π => if hitsChain U (famB U F) π then (1 : Q) else 0) ≈ Q.ofNat (fact U.length) :=
        Q.eq_trans (Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_symm (sumQ_add _ _ _)) (Q.eq_refl _)) (Q.eq_symm (sumQ_add _ _ _))) (Q.eq_refl _)) (Q.eq_symm (sumQ_add _ _ _))) (Q.eq_refl _)) (Q.eq_symm (sumQ_add _ _ _)))
          (Q.eq_trans (sumQ_congr hpt) hsum1)
      exact Q.eq_trans
        (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr
          (Q.eq_symm (Q.divNat_add _ _ (fact U.length) (fact_pos U.length))) (Q.eq_refl _))
          (Q.eq_symm (Q.divNat_add _ _ (fact U.length) (fact_pos U.length)))) (Q.eq_refl _))
          (Q.eq_symm (Q.divNat_add _ _ (fact U.length) (fact_pos U.length)))) (Q.eq_refl _))
        (Q.eq_trans (Q.eq_symm (Q.divNat_add _ _ (fact U.length) (fact_pos U.length)))
          (Q.eq_trans (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) hs rfl) hdiv1))
    exact Q.eq_trans (Q.add_congr (Q.eq_refl _) (lubell_antichain_eq_hits hU hB_anti)) hdiv_comb
  -- Identity 2: lubell A ≈ p100 + p101 + ∑_{B ∈ famB} w_B * α(B)
  have hId2 : lubell U (famA U F) ≈ p100 U F + p101 U F +
      sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B) := by
    have hpt : ∀ π, π ∈ perms U →
        (if hitsChain U (famA U F) π then (1 : Q) else 0) ≈
        ((if hitsChain U (famA U F) π && !(hitsChain U (famB U F) π) && !(hitsChain U (famC U F) π) then (1 : Q) else 0) +
         (if hitsChain U (famA U F) π && !(hitsChain U (famB U F) π) && hitsChain U (famC U F) π then (1 : Q) else 0)) +
        (if hitsChain U (famB U F) π then (if hitsChain U (famA U F) π then (1 : Q) else 0) else 0) := by
      intro π _
      cases hitsChain U (famA U F) π <;> cases hitsChain U (famB U F) π <;> cases hitsChain U (famC U F) π <;> decide
    have hBA : Q.divNat (sumQ (perms U) (fun π => if hitsChain U (famB U F) π then (if hitsChain U (famA U F) π then (1 : Q) else 0) else 0))
          (fact U.length) (fact_pos _) ≈
        sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B) := by
      have hd := sumQ_hitsAntichain_decomp hU hB_anti (fun π => if hitsChain U (famA U F) π then (1 : Q) else 0)
      refine Q.eq_trans (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) hd rfl)
        (Q.eq_trans (hdiv_sum _ _) (sumQ_congr (fun B hBf => ?_)))
      rcases List.mem_filter.mp hBf with ⟨hBp, hBF⟩
      have hfac := prefix_split_indep hU hQ2 hBp hBF (fun b => if b then (1 : Q) else 0) (fun _ => (1 : Q))
      have hmul1 : sumQ ((perms U).filter (fun π => onChain π B)) (fun π => if hitsChain U (famA U F) π then (1 : Q) else 0) ≈
          sumQ ((perms U).filter (fun π => onChain π B)) (fun π => (if hitsChain U (famA U F) π then (1 : Q) else 0) * (1 : Q)) :=
        sumQ_congr (fun π _ => Q.eq_symm (Q.mul_one _))
      have havg2 : Q.divNat (sumQ (perms (complU U B)) (fun _ => (1 : Q))) (fact (complU U B).length) (fact_pos _) ≈ 1 := by
        have h1 : sumQ (perms (complU U B)) (fun _ => (1 : Q)) ≈ Q.ofNat (fact (complU U B).length) :=
          Q.eq_trans (sumQ_const _ 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms]; exact Q.eq_refl _))
        have h2 : Q.divNat (Q.ofNat (fact (complU U B).length)) (fact (complU U B).length) (fact_pos _) ≈ 1 := by
          show (fact (complU U B).length : Int) * 1 = 1 * ((1 * fact (complU U B).length : Nat) : Int); simp
        exact Q.eq_trans (Q_divNat_congr (fact_pos _) (fact_pos _) h1 rfl) h2
      exact Q.eq_trans (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) hmul1 rfl)
        (Q.eq_trans hfac (Q.mul_congr (Q.eq_refl (lubellWeight U B))
          (Q.eq_trans (Q.mul_congr (Q.eq_refl (alphaB U F B)) havg2) (Q.mul_one _))))
    have hs := Q.eq_trans (sumQ_congr hpt) (Q.eq_trans (sumQ_add _ _ _) (Q.add_congr (sumQ_add _ _ _) (Q.eq_refl _)))
    have hd := Q.eq_trans (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) hs rfl)
      (Q.eq_trans (Q.divNat_add _ _ (fact U.length) (fact_pos U.length))
        (Q.add_congr (Q.divNat_add _ _ (fact U.length) (fact_pos U.length)) hBA))
    exact Q.eq_trans (lubell_antichain_eq_hits hU hA_anti) hd
  -- Identity 3: lubell C ≈ p001 + p101 + ∑_{B ∈ famB} w_B * γ(B)
  have hId3 : lubell U (famC U F) ≈ p001 U F + p101 U F +
      sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * gamma U F B) := by
    have hpt : ∀ π, π ∈ perms U →
        (if hitsChain U (famC U F) π then (1 : Q) else 0) ≈
        ((if !(hitsChain U (famA U F) π) && !(hitsChain U (famB U F) π) && hitsChain U (famC U F) π then (1 : Q) else 0) +
         (if hitsChain U (famA U F) π && !(hitsChain U (famB U F) π) && hitsChain U (famC U F) π then (1 : Q) else 0)) +
        (if hitsChain U (famB U F) π then (if hitsChain U (famC U F) π then (1 : Q) else 0) else 0) := by
      intro π _
      cases hitsChain U (famA U F) π <;> cases hitsChain U (famB U F) π <;> cases hitsChain U (famC U F) π <;> decide
    have hBC : Q.divNat (sumQ (perms U) (fun π => if hitsChain U (famB U F) π then (if hitsChain U (famC U F) π then (1 : Q) else 0) else 0))
          (fact U.length) (fact_pos _) ≈
        sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * gamma U F B) := by
      have hd := sumQ_hitsAntichain_decomp hU hB_anti (fun π => if hitsChain U (famC U F) π then (1 : Q) else 0)
      refine Q.eq_trans (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) hd rfl)
        (Q.eq_trans (hdiv_sum _ _) (sumQ_congr (fun B hBf => ?_)))
      rcases List.mem_filter.mp hBf with ⟨hBp, hBF⟩
      have hfac := prefix_split_indep hU hQ2 hBp hBF (fun _ => (1 : Q)) (fun b => if b then (1 : Q) else 0)
      have hmul1 : sumQ ((perms U).filter (fun π => onChain π B)) (fun π => if hitsChain U (famC U F) π then (1 : Q) else 0) ≈
          sumQ ((perms U).filter (fun π => onChain π B)) (fun π => (1 : Q) * (if hitsChain U (famC U F) π then (1 : Q) else 0)) :=
        sumQ_congr (fun π _ => Q.eq_symm (Q.one_mul _))
      have havg1 : Q.divNat (sumQ (perms B) (fun _ => (1 : Q))) (fact B.length) (fact_pos _) ≈ 1 := by
        have h1 : sumQ (perms B) (fun _ => (1 : Q)) ≈ Q.ofNat (fact B.length) :=
          Q.eq_trans (sumQ_const _ 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms]; exact Q.eq_refl _))
        have h2 : Q.divNat (Q.ofNat (fact B.length)) (fact B.length) (fact_pos _) ≈ 1 := by
          show (fact B.length : Int) * 1 = 1 * ((1 * fact B.length : Nat) : Int); simp
        exact Q.eq_trans (Q_divNat_congr (fact_pos _) (fact_pos _) h1 rfl) h2
      exact Q.eq_trans (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) hmul1 rfl)
        (Q.eq_trans hfac (Q.mul_congr (Q.eq_refl (lubellWeight U B))
          (Q.eq_trans (Q.mul_congr havg1 (Q.eq_refl (gamma U F B))) (Q.one_mul _))))
    have hs := Q.eq_trans (sumQ_congr hpt) (Q.eq_trans (sumQ_add _ _ _) (Q.add_congr (sumQ_add _ _ _) (Q.eq_refl _)))
    have hd := Q.eq_trans (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) hs rfl)
      (Q.eq_trans (Q.divNat_add _ _ (fact U.length) (fact_pos U.length))
        (Q.add_congr (Q.divNat_add _ _ (fact U.length) (fact_pos U.length)) hBC))
    exact Q.eq_trans (lubell_antichain_eq_hits hU hC_anti) hd
  -- Identity 4: lubell F = lubell A + lubell B + lubell C
  have hId4 : lubell U F ≈ p100 U F + p001 U F + (2 : Q) * p101 U F +
      sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (1 + alphaB U F B + gamma U F B)) := by
    have hsumB : lubell U (famB U F) +
        sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B) +
        sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * gamma U F B) ≈
        sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (1 + alphaB U F B + gamma U F B)) := by
      unfold lubell
      have h1 : sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B) +
          sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B) +
          sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * gamma U F B) ≈
          sumQ ((powerset U).filter (famB U F)) (fun B => (lubellWeight U B + lubellWeight U B * alphaB U F B) + lubellWeight U B * gamma U F B) :=
        Q.eq_trans (Q.add_congr (Q.eq_symm (sumQ_add _ _ _)) (Q.eq_refl _)) (Q.eq_symm (sumQ_add _ _ _))
      refine Q.eq_trans h1 (sumQ_congr (fun B _ => ?_))
      have s1 : lubellWeight U B + lubellWeight U B * alphaB U F B ≈ lubellWeight U B * (1 + alphaB U F B) :=
        Q.eq_trans (Q.add_congr (Q.eq_symm (Q.mul_one _)) (Q.eq_refl _)) (Q.eq_symm (Q.mul_add _ 1 _))
      exact Q.eq_trans (Q.add_congr s1 (Q.eq_refl _)) (Q.eq_symm (Q.mul_add _ (1 + alphaB U F B) _))
    have h2p : p101 U F + p101 U F ≈ (2 : Q) * p101 U F := by
      let p := p101 U F
      show (p.num * p.den + p.num * p.den) * ((1 * p.den : Nat) : Int) = (2 * p.num) * ((p.den * p.den : Nat) : Int)
      simp only [Nat.one_mul, Int.natCast_mul, Int.add_mul]
      have e1 : p.num * ↑p.den * ↑p.den = p.num * (↑p.den * ↑p.den) := by ac_rfl
      have e2 : 2 * p.num * (↑p.den * ↑p.den) = 2 * (p.num * (↑p.den * ↑p.den)) := by ac_rfl
      rw [e1, e2]; omega
    have hrearr : ∀ a1 a2 b1 b2 c1 c2 : Q,
        ((a1 + a2 + b1) + b2) + (c1 + a2 + c2) ≈ (a1 + c1 + (a2 + a2)) + (b2 + b1 + c2) := by
      intro a1 a2 b1 b2 c1 c2
      -- Pure addition rearrangement (4 swap steps)
      have swap4 : ∀ x1 x2 y1 y2 : Q, (x1 + x2) + (y1 + y2) ≈ (x1 + y1) + (x2 + y2) := fun x1 x2 y1 y2 =>
        Q.eq_trans (Q.add_assoc x1 x2 (y1 + y2))
          (Q.eq_trans (Q.add_congr (Q.eq_refl x1) (Q.eq_symm (Q.add_assoc x2 y1 y2)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl x1) (Q.add_congr (Q.add_comm x2 y1) (Q.eq_refl y2)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl x1) (Q.add_assoc y1 x2 y2))
            (Q.eq_symm (Q.add_assoc x1 y1 (x2 + y2))))))
      have s1 : (a1 + a2 + b1) + b2 ≈ (a1 + a2) + (b2 + b1) :=
        Q.eq_trans (Q.add_assoc (a1 + a2) b1 b2) (Q.add_congr (Q.eq_refl _) (Q.add_comm b1 b2))
      have s2 : ((a1 + a2) + (b2 + b1)) + ((c1 + a2) + c2) ≈ ((a1 + a2) + (c1 + a2)) + ((b2 + b1) + c2) :=
        swap4 (a1 + a2) (b2 + b1) (c1 + a2) c2
      have s3 : (a1 + a2) + (c1 + a2) ≈ (a1 + c1) + (a2 + a2) := swap4 a1 a2 c1 a2
      exact Q.eq_trans (Q.add_congr s1 (Q.eq_refl _)) (Q.eq_trans s2 (Q.add_congr s3 (Q.eq_refl _)))
    have hstep := Q.eq_trans (lubell_three_partition U F)
      (Q.add_congr (Q.add_congr hId2 (Q.eq_refl _)) hId3)
    exact Q.eq_trans hstep (Q.eq_trans (hrearr _ _ _ _ _ _)
      (Q.add_congr (Q.add_congr (Q.eq_refl _) h2p) hsumB))
  exact ⟨hId1, hId2, hId3, hId4⟩

/-! ## Upward `Λ`-Free Shift Inequality `U_+ ≥ -K / np` -/

/-- Shifted upward family `F_A^+` on `U \ A` for a minimal element `A ∈ famA U F`. -/
def famUp (U : List Nat) (F : List Nat → Bool) (A T : List Nat) : Bool :=
  !(T == []) && F (unionU U A T)

theorem famUp_isLambdaFree {U A : List Nat} (hU : U.Nodup) {F : List Nat → Bool}
    (hQ2 : IsQ2Free U F) (hA : A ∈ powerset U) (hFA : F A = true) :
    IsLambdaFree (complU U A) (famUp U F A) := by
  intro T1 hT1 T2 hT2 T3 hT3 h1 h2 h3 hst1 hst2
  simp only [famUp, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h1 h2 h3
  have h1ne : T1 ≠ [] := h1.1
  have h2ne : T2 ≠ [] := h2.1
  have hlen1 : 0 < T1.length := by cases T1 with | nil => exact absurd rfl h1ne | cons _ _ => simp
  have hlen2 : 0 < T2.length := by cases T2 with | nil => exact absurd rfl h2ne | cons _ _ => simp
  have hstA1 : strictSubB A (unionU U A T1) = true := by
    unfold strictSubB
    rw [length_unionU hU hA hT1]
    simp only [Bool.and_eq_true, subsetB_eq_true, decide_eq_true_eq]
    exact ⟨fun z hzA => (mem_unionU_iff hA hT1 z).mpr (Or.inl hzA), by omega⟩
  have hstA2 : strictSubB A (unionU U A T2) = true := by
    unfold strictSubB
    rw [length_unionU hU hA hT2]
    simp only [Bool.and_eq_true, subsetB_eq_true, decide_eq_true_eq]
    exact ⟨fun z hzA => (mem_unionU_iff hA hT2 z).mpr (Or.inl hzA), by omega⟩
  have hst13 : strictSubB (unionU U A T1) (unionU U A T3) = true := by
    rw [strictSubB_unionU_iff hU hA hT1 hT3]; exact hst1
  have hst23 : strictSubB (unionU U A T2) (unionU U A T3) = true := by
    rw [strictSubB_unionU_iff hU hA hT2 hT3]; exact hst2
  have heq := hQ2 A hA (unionU U A T1) (unionU_mem_powerset U A T1)
    (unionU U A T2) (unionU_mem_powerset U A T2) (unionU U A T3) (unionU_mem_powerset U A T3)
    hFA h1.2 h2.2 h3.2 hstA1 hstA2 hst13 hst23
  have hback := congrArg (fun S => diffU S A) heq
  rw [diffU_unionU hU hA hT1, diffU_unionU hU hA hT2] at hback
  exact hback

/-- Exact upward Lubell averaging identity over `A ∈ famA U F`:
    `∑_{A ∈ famA} w_A * lubell (U \ A) (famUp A) ≈ p101 + ∑_{B ∈ famB} w_B * (α_B + α_B * γ_B)`. -/
theorem sum_A_lubell_famUp {U : List Nat} (hU : U.Nodup) {F : List Nat → Bool} (hQ2 : IsQ2Free U F) :
    sumQ ((powerset U).filter (famA U F)) (fun A => lubellWeight U A * lubell (complU U A) (famUp U F A)) ≈
    p101 U F + sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B + alphaB U F B * gamma U F B)) := by
  have hA_anti := famA_antichain hU F
  have hB_anti := famB_antichain hU hQ2
  have hC_anti := famC_antichain hU F
  have hdiv_sum : ∀ (xs : List (List Nat)) (f : List Nat → Q),
      Q.divNat (sumQ xs f) (fact U.length) (fact_pos _) ≈
      sumQ xs (fun x => Q.divNat (f x) (fact U.length) (fact_pos _)) := by
    intro xs f
    exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
      (Q.eq_trans (Q.eq_symm (sumQ_mul_right xs f _))
        (sumQ_congr (fun x _ => Q.eq_symm (Q.divNat_eq_mul_inv (f x) _ _))))
  -- Step 1: For each A ∈ famA, w_A * lubell (U\A) (famUp A) ≈ (1/|U|!) ∑_{π : onChain π A} ([hitsB π] + [hitsC π]).
  have hper_A : ∀ A, A ∈ (powerset U).filter (famA U F) →
      lubellWeight U A * lubell (complU U A) (famUp U F A) ≈
      Q.divNat (sumQ ((perms U).filter (fun π => onChain π A))
        (fun π => (if hitsChain U (famB U F) π then (1 : Q) else 0) + (if hitsChain U (famC U F) π then (1 : Q) else 0)))
        (fact U.length) (fact_pos _) := by
    intro A hAf
    rcases List.mem_filter.mp hAf with ⟨hAp, hAF⟩
    have havg := lubell_eq_chain_avg (hU.filter (fun z => !(z ∈ A))) (famUp U F A)
    -- Show: for every π1 ∈ perms A and π2 ∈ perms (complU U A),
    -- |{T ∈ famUp A : onChain π2 T}| = [hitsB (π1 ++ π2)] + [hitsC (π1 ++ π2)].
    have hcnt_eq : ∀ π1, π1 ∈ perms A → ∀ π2, π2 ∈ perms (complU U A) →
        Q.ofNat (((powerset (complU U A)).filter (famUp U F A)).filter (fun T => onChain π2 T)).length ≈
        (if hitsChain U (famB U F) (π1 ++ π2) then (1 : Q) else 0) +
        (if hitsChain U (famC U F) (π1 ++ π2) then (1 : Q) else 0) := by
      intro π1 hπ1 π2 hπ2
      have hp1 : π1.Perm A := (mem_perms_iff A π1).mp hπ1
      have hp2 : π2.Perm (complU U A) := (mem_perms_iff _ π2).mp hπ2
      have hπU : (π1 ++ π2) ∈ perms U := by
        have hnd : (A ++ complU U A).Nodup := by
          rw [List.nodup_append]; refine ⟨powerset_nodup_elem hU hAp, hU.filter _, ?_⟩
          intro x hx y hy heq; subst heq; exact ((mem_complU_iff x).mp hy).2 hx
        have hpU : (A ++ complU U A).Perm U := by
          rw [perm_ext_iff_of_nodup' hnd hU]
          intro z; simp only [List.mem_append, mem_complU_iff]
          constructor
          · rintro (h | h); exact powerset_subset hAp z h; exact h.1
          · intro hzU; by_cases h : z ∈ A; exact Or.inl h; exact Or.inr ⟨hzU, h⟩
        exact (mem_perms_iff U _).mpr ((hp1.append hp2).trans hpU)
      have honA : onChain (π1 ++ π2) A = true :=
        (onChain_perm_take hU hπU hAp).mpr (by rw [← hp1.length_eq, List.take_left]; exact hp1)
      -- Rewrite LHS count as sumQ of 1s, then biject with {S ∈ F : A ⊂ S ∧ onChain (π1 ++ π2) S},
      -- which splits cleanly into {B ∈ famB : onChain (π1 ++ π2) B} ⊔ {C ∈ famC : onChain (π1 ++ π2) C}.
      let L_up := ((powerset (complU U A)).filter (famUp U F A)).filter (fun T => onChain π2 T)
      let L_B := ((powerset U).filter (famB U F)).filter (fun S => onChain (π1 ++ π2) S)
      let L_C := ((powerset U).filter (famC U F)).filter (fun S => onChain (π1 ++ π2) S)
      have hnd_up : L_up.Nodup := ((nodup_powerset (hU.filter _)).filter _).filter _
      have hnd_BC : (L_B ++ L_C).Nodup := by
        rw [List.nodup_append]
        refine ⟨((nodup_powerset hU).filter _).filter _, ((nodup_powerset hU).filter _).filter _, ?_⟩
        intro S hSB T hTC heq; subst heq
        have hB := (List.mem_filter.mp (List.mem_filter.mp hSB).1).2
        have hC := (List.mem_filter.mp (List.mem_filter.mp hTC).1).2
        simp only [famB, famC, Bool.and_eq_true, Bool.not_eq_true'] at hB hC
        rw [hB.2] at hC; exact Bool.noConfusion hC.2
      have hperm_up : (L_up.map (unionU U A)).Perm (L_B ++ L_C) := by
        have hnd_map : (L_up.map (unionU U A)).Nodup := by
          have hgen : ∀ (L : List (List Nat)), L.Nodup → (∀ T, T ∈ L → T ∈ powerset (complU U A)) → (L.map (unionU U A)).Nodup := by
            intro L; induction L with
            | nil => intro _ _; exact List.nodup_nil
            | cons T Ts ihL =>
              intro hndL hmemL
              rcases List.nodup_cons.mp hndL with ⟨hnot, hTs⟩
              refine List.nodup_cons.mpr ⟨?_, ihL hTs (fun x hx => hmemL x (List.mem_cons_of_mem T hx))⟩
              intro hm; rcases List.mem_map.mp hm with ⟨T', hT', heq⟩
              have hb := congrArg (fun S => diffU S A) heq
              rw [diffU_unionU hU hAp (hmemL T' (List.mem_cons_of_mem T hT')),
                  diffU_unionU hU hAp (hmemL T (List.mem_cons_self ..))] at hb
              exact hnot (hb ▸ hT')
          exact hgen L_up hnd_up (fun T hT => (List.mem_filter.mp (List.mem_filter.mp hT).1).1)
        rw [perm_ext_iff_of_nodup' hnd_map hnd_BC]
        intro S
        constructor
        · intro hm
          rcases List.mem_map.mp hm with ⟨T, hT, rfl⟩
          rcases List.mem_filter.mp hT with ⟨hT1, honT⟩
          rcases List.mem_filter.mp hT1 with ⟨hTp, hupT⟩
          simp only [famUp, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hupT
          have honS : onChain (π1 ++ π2) (unionU U A T) = true := by
            rw [onChain_append_unionU hU hAp hTp hp1]; exact honT
          have hTpos : 0 < T.length := by cases T with | nil => exact absurd rfl hupT.1 | cons _ _ => simp
          have hstAS : strictSubB A (unionU U A T) = true := by
            unfold strictSubB; rw [length_unionU hU hAp hTp]
            simp only [Bool.and_eq_true, subsetB_eq_true, decide_eq_true_eq]
            exact ⟨fun z hzA => (mem_unionU_iff hAp hTp z).mpr (Or.inl hzA), by omega⟩
          have hFA : F A = true := by simp only [famA, Bool.and_eq_true] at hAF; exact hAF.1
          have hsubS : hasStrictSub U F (unionU U A T) = true :=
            List.any_eq_true.mpr ⟨A, List.mem_filter.mpr ⟨hAp, hFA⟩, hstAS⟩
          rw [List.mem_append]
          cases hsup : hasStrictSup U F (unionU U A T) with
          | true =>
            exact Or.inl (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨unionU_mem_powerset U A T, by simp [famB, hupT.2, hsubS, hsup]⟩, honS⟩)
          | false =>
            exact Or.inr (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨unionU_mem_powerset U A T, by simp [famC, hupT.2, hsubS, hsup]⟩, honS⟩)
        · intro hm
          -- S ∈ L_B ∨ S ∈ L_C → S ∈ F, hasStrictSub S, onChain (π1 ++ π2) S → A ⊂ S.
          have hS_info : S ∈ powerset U ∧ F S = true ∧ hasStrictSub U F S = true ∧ onChain (π1 ++ π2) S = true := by
            rcases List.mem_append.mp hm with hB | hC
            · rcases List.mem_filter.mp hB with ⟨h1, hon⟩
              rcases List.mem_filter.mp h1 with ⟨hSp, hBF⟩
              simp only [famB, Bool.and_eq_true] at hBF
              exact ⟨hSp, hBF.1.1, hBF.1.2, hon⟩
            · rcases List.mem_filter.mp hC with ⟨h1, hon⟩
              rcases List.mem_filter.mp h1 with ⟨hSp, hCF⟩
              simp only [famC, Bool.and_eq_true] at hCF
              exact ⟨hSp, hCF.1.1, hCF.1.2, hon⟩
          rcases hS_info with ⟨hSp, hFS, hsubS, honS⟩
          have hAneS : A ≠ S := by
            intro heq; subst heq
            simp only [famA, Bool.and_eq_true, Bool.not_eq_true'] at hAF
            rw [hsubS] at hAF; exact Bool.noConfusion hAF.2
          have hstAS : strictSubB A S = true := by
            rcases onChain_comparable hU hπU hAp hSp honA honS with hsub | hsub
            · exact (strict_sub_iff hU hAp hSp).mpr ⟨hsub, hAneS⟩
            · exfalso
              have hstSA : strictSubB S A = true := (strict_sub_iff hU hSp hAp).mpr ⟨hsub, fun h => hAneS h.symm⟩
              have ht : hasStrictSub U F A = true :=
                List.any_eq_true.mpr ⟨S, List.mem_filter.mpr ⟨hSp, hFS⟩, hstSA⟩
              simp only [famA, Bool.and_eq_true, Bool.not_eq_true'] at hAF
              rw [ht] at hAF; exact Bool.noConfusion hAF.2
          have hsubAS : subsetB A S = true := by unfold strictSubB at hstAS; simp only [Bool.and_eq_true] at hstAS; exact hstAS.1
          let T := diffU S A
          have hTp : T ∈ powerset (complU U A) := diffU_mem_powerset hSp
          have hUeq : unionU U A T = S := unionU_diffU hU hAp hSp hsubAS
          have hTne : T ≠ [] := by
            intro hnil
            have hlen := length_unionU hU hAp hTp
            rw [hUeq, hnil, List.length_nil] at hlen
            have hlt : A.length < S.length := by unfold strictSubB at hstAS; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstAS; exact hstAS.2
            omega
          have honT : onChain π2 T = true := by
            rw [← onChain_append_unionU hU hAp hTp hp1, hUeq]; exact honS
          have hTmem : T ∈ L_up :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hTp, by simp [famUp, hTne, hUeq, hFS]⟩, honT⟩
          exact List.mem_map.mpr ⟨T, hTmem, hUeq⟩
      have hlen_eq : L_up.length = L_B.length + L_C.length := by
        have hp := hperm_up.length_eq
        rw [List.length_map, List.length_append] at hp; exact hp
      -- For any antichain M, |{S ∈ M : onChain π S}| = if hitsChain U M π then 1 else 0.
      have hanti_cnt : ∀ (M : List Nat → Bool), IsAntichain U M →
          Q.ofNat (((powerset U).filter M).filter (fun S => onChain (π1 ++ π2) S)).length ≈
          (if hitsChain U M (π1 ++ π2) then (1 : Q) else 0) := by
        intro M hM
        let hs := ((powerset U).filter M).filter (fun S => onChain (π1 ++ π2) S)
        have hnd : hs.Nodup := ((nodup_powerset hU).filter M).filter _
        cases h : hs with
        | nil =>
          have hf : hitsChain U M (π1 ++ π2) = false := by
            unfold hitsChain
            cases hb : ((powerset U).filter M).any (fun S => onChain (π1 ++ π2) S) with
            | false => rfl
            | true =>
              rcases List.any_eq_true.mp hb with ⟨S, hS, hon⟩
              have hm : S ∈ hs := List.mem_filter.mpr ⟨hS, hon⟩
              rw [h] at hm; exact absurd hm List.not_mem_nil
          change Q.ofNat hs.length ≈ if hitsChain U M (π1 ++ π2) = true then (1 : Q) else 0
          rw [h]; simp [hf]; exact Q.eq_refl 0
        | cons S rest =>
          have ht : hitsChain U M (π1 ++ π2) = true := by
            unfold hitsChain
            have hS : S ∈ hs := by rw [h]; exact List.mem_cons_self ..
            rcases List.mem_filter.mp hS with ⟨hSM, hon⟩
            exact List.any_eq_true.mpr ⟨S, hSM, hon⟩
          have hrest : rest = [] := by
            cases rest with
            | nil => rfl
            | cons T ts =>
              exfalso
              have hS : S ∈ hs := by rw [h]; exact List.mem_cons_self ..
              have hT : T ∈ hs := by rw [h]; exact List.mem_cons_of_mem S (List.mem_cons_self ..)
              rcases List.mem_filter.mp hS with ⟨hS1, honS⟩
              rcases List.mem_filter.mp hT with ⟨hT1, honT⟩
              rcases List.mem_filter.mp hS1 with ⟨hSp, hSM⟩
              rcases List.mem_filter.mp hT1 with ⟨hTp, hTM⟩
              have hST : S = T := by
                rcases onChain_comparable hU hπU hSp hTp honS honT with hsub | hsub
                · exact hM S hSp T hTp hSM hTM ((subsetB_eq_true S T).mpr hsub)
                · exact (hM T hTp S hSp hTM hSM ((subsetB_eq_true T S).mpr hsub)).symm
              rw [h] at hnd; rcases List.nodup_cons.mp hnd with ⟨hn, _⟩
              exact hn (hST ▸ List.mem_cons_self ..)
          change Q.ofNat hs.length ≈ if hitsChain U M (π1 ++ π2) = true then (1 : Q) else 0
          rw [h, hrest]; simp [ht]; exact Q.eq_refl 1
      rw [hlen_eq]
      exact Q.eq_trans (Q.ofNat_add L_B.length L_C.length) (Q.add_congr (hanti_cnt (famB U F) hB_anti) (hanti_cnt (famC U F) hC_anti))
    -- Now combine havg with sumQ_perms_prefix_split hU hAp.
    have hsplit := sumQ_perms_prefix_split hU hAp (fun π =>
      (if hitsChain U (famB U F) π then (1 : Q) else 0) + (if hitsChain U (famC U F) π then (1 : Q) else 0))
    let S_up := sumQ (perms (complU U A)) (fun π2 =>
      Q.ofNat (((powerset (complU U A)).filter (famUp U F A)).filter (fun T => onChain π2 T)).length)
    have hsum_eq : sumQ ((perms U).filter (fun π => onChain π A))
          (fun π => (if hitsChain U (famB U F) π then (1 : Q) else 0) + (if hitsChain U (famC U F) π then (1 : Q) else 0)) ≈
        Q.ofNat (fact A.length) * S_up := by
      have hinner : ∀ π1, π1 ∈ perms A →
          sumQ (perms (complU U A)) (fun π2 =>
            (if hitsChain U (famB U F) (π1 ++ π2) then (1 : Q) else 0) + (if hitsChain U (famC U F) (π1 ++ π2) then (1 : Q) else 0)) ≈ S_up :=
        fun π1 hπ1 => sumQ_congr (fun π2 hπ2 => Q.eq_symm (hcnt_eq π1 hπ1 π2 hπ2))
      exact Q.eq_trans hsplit (Q.eq_trans (sumQ_congr hinner) (Q.eq_trans (sumQ_const (perms A) S_up) (by rw [length_perms]; exact Q.eq_refl _)))
    have hden : lubellWeight U A * Q.divNat S_up (fact (complU U A).length) (fact_pos _) ≈
        Q.divNat (Q.ofNat (fact A.length) * S_up) (fact U.length) (fact_pos _) := by
      rw [lubellWeight_eq_mk hAp]
      have hch := choose_mul_fact (powerset_length_le hAp)
      have hlenC := length_complU hU hAp
      have hch' : choose U.length A.length * fact (complU U A).length * fact A.length = fact U.length := by
        rw [hlenC]
        calc choose U.length A.length * fact (U.length - A.length) * fact A.length
            = choose U.length A.length * (fact A.length * fact (U.length - A.length)) := by ac_rfl
          _ = fact U.length := hch
      show (1 * S_up.num) * (((1 * S_up.den) * fact U.length : Nat) : Int) =
           ((fact A.length : Int) * S_up.num) * ((choose U.length A.length * (S_up.den * fact (complU U A).length) : Nat) : Int)
      rw [← hch']
      simp only [Nat.one_mul, Int.one_mul, Int.natCast_mul]
      ac_rfl
    exact Q.eq_trans (Q.mul_congr (Q.eq_refl _) havg)
      (Q.eq_trans hden (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) (Q.eq_symm hsum_eq) rfl))
  -- Step 2: Sum hper_A over A ∈ famA and recombine via sumQ_hitsAntichain_decomp.
  have hsumA : sumQ ((powerset U).filter (famA U F)) (fun A => lubellWeight U A * lubell (complU U A) (famUp U F A)) ≈
      Q.divNat (sumQ (perms U) (fun π =>
        if hitsChain U (famA U F) π then ((if hitsChain U (famB U F) π then (1 : Q) else 0) + (if hitsChain U (famC U F) π then (1 : Q) else 0)) else 0))
        (fact U.length) (fact_pos _) :=
    Q.eq_trans (sumQ_congr hper_A)
      (Q.eq_trans (Q.eq_symm (hdiv_sum _ _))
        (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) (Q.eq_symm (sumQ_hitsAntichain_decomp hU hA_anti _)) rfl))
  -- Step 3: Split by hitsB = false (gives p101) vs hitsB = true (gives ∑_B w_B (α_B + α_B γ_B)).
  have hpt : ∀ π, π ∈ perms U →
      (if hitsChain U (famA U F) π then ((if hitsChain U (famB U F) π then (1 : Q) else 0) + (if hitsChain U (famC U F) π then (1 : Q) else 0)) else 0) ≈
      (if hitsChain U (famA U F) π && !(hitsChain U (famB U F) π) && hitsChain U (famC U F) π then (1 : Q) else 0) +
      (if hitsChain U (famB U F) π then
        ((if hitsChain U (famA U F) π then (1 : Q) else 0) * ((1 : Q) + (if hitsChain U (famC U F) π then (1 : Q) else 0))) else 0) := by
    intro π _
    cases hitsChain U (famA U F) π <;> cases hitsChain U (famB U F) π <;> cases hitsChain U (famC U F) π <;> decide
  have hBpart : Q.divNat (sumQ (perms U) (fun π =>
        if hitsChain U (famB U F) π then
          ((if hitsChain U (famA U F) π then (1 : Q) else 0) * ((1 : Q) + (if hitsChain U (famC U F) π then (1 : Q) else 0))) else 0))
        (fact U.length) (fact_pos _) ≈
      sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B + alphaB U F B * gamma U F B)) := by
    have hd := sumQ_hitsAntichain_decomp hU hB_anti
      (fun π => (if hitsChain U (famA U F) π then (1 : Q) else 0) * ((1 : Q) + (if hitsChain U (famC U F) π then (1 : Q) else 0)))
    refine Q.eq_trans (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) hd rfl)
      (Q.eq_trans (hdiv_sum _ _) (sumQ_congr (fun B hBf => ?_)))
    rcases List.mem_filter.mp hBf with ⟨hBp, hBF⟩
    have hfac := prefix_split_indep hU hQ2 hBp hBF (fun b => if b then (1 : Q) else 0) (fun b => (1 : Q) + (if b then (1 : Q) else 0))
    have havg2 : Q.divNat (sumQ (perms (complU U B)) (fun π2 => (1 : Q) + (if ((powerset U).filter (fun T => F T && strictSubB B T)).any (fun T => onChain (B ++ π2) T) then (1 : Q) else 0)))
          (fact (complU U B).length) (fact_pos _) ≈ 1 + gamma U F B := by
      have h1 := sumQ_add (perms (complU U B)) (fun _ => (1 : Q))
        (fun π2 => if ((powerset U).filter (fun T => F T && strictSubB B T)).any (fun T => onChain (B ++ π2) T) then (1 : Q) else 0)
      have hc1 : Q.divNat (sumQ (perms (complU U B)) (fun _ => (1 : Q))) (fact (complU U B).length) (fact_pos _) ≈ 1 := by
        have s1 : sumQ (perms (complU U B)) (fun _ => (1 : Q)) ≈ Q.ofNat (fact (complU U B).length) :=
          Q.eq_trans (sumQ_const _ 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms]; exact Q.eq_refl _))
        have s2 : Q.divNat (Q.ofNat (fact (complU U B).length)) (fact (complU U B).length) (fact_pos _) ≈ 1 := by
          show (fact (complU U B).length : Int) * 1 = 1 * ((1 * fact (complU U B).length : Nat) : Int); simp
        exact Q.eq_trans (Q_divNat_congr (fact_pos _) (fact_pos _) s1 rfl) s2
      exact Q.eq_trans (Q_divNat_congr (fact_pos _) (fact_pos _) h1 rfl)
        (Q.eq_trans (Q.divNat_add _ _ _ _) (Q.add_congr hc1 (Q.eq_refl (gamma U F B))))
    have hmul : alphaB U F B * (1 + gamma U F B) ≈ alphaB U F B + alphaB U F B * gamma U F B :=
      Q.eq_trans (Q.mul_add (alphaB U F B) 1 (gamma U F B)) (Q.add_congr (Q.mul_one _) (Q.eq_refl _))
    exact Q.eq_trans hfac (Q.mul_congr (Q.eq_refl (lubellWeight U B))
      (Q.eq_trans (Q.mul_congr (Q.eq_refl (alphaB U F B)) havg2) hmul))
  exact Q.eq_trans hsumA
    (Q.eq_trans (Q_divNat_congr (fact_pos U.length) (fact_pos U.length) (Q.eq_trans (sumQ_congr hpt) (sumQ_add _ _ _)) rfl)
      (Q.eq_trans (Q.divNat_add _ _ (fact U.length) (fact_pos U.length)) (Q.add_congr (Q.eq_refl (p101 U F)) hBpart)))

/-- Exact upward variance averaging identity over `A ∈ famA U F`:
    `∑_{A ∈ famA} w_A * dFunc (U \ A) (famUp A) ≈ ∑_{B ∈ famB} w_B * α_B * γ_B * (1 - γ_B)`. -/
theorem sum_A_dFunc_famUp {U : List Nat} (hU : U.Nodup) {F : List Nat → Bool} (_hQ2 : IsQ2Free U F) :
    sumQ ((powerset U).filter (famA U F)) (fun A => lubellWeight U A * dFunc (complU U A) (famUp U F A)) ≈
    sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B * (gamma U F B * (1 - gamma U F B)))) := by
  have hA_anti := famA_antichain hU F
  -- Helper 1: For A ∈ famA and B ∈ famB with A ⊂ B, gamma (U\A) (famUp A) (B\A) ≈ gamma U F B.
  have hgamma_shift : ∀ A, A ∈ powerset U → ∀ B, B ∈ powerset U → strictSubB A B = true →
      gamma (complU U A) (famUp U F A) (diffU B A) ≈ gamma U F B := by
    intro A hAp B hBp hstAB
    have hsubAB : subsetB A B = true := by unfold strictSubB at hstAB; simp only [Bool.and_eq_true] at hstAB; exact hstAB.1
    have hD : diffU B A ∈ powerset (complU U A) := diffU_mem_powerset hBp
    have hUrest_eq : (complU U A).filter (fun z => !(z ∈ diffU B A)) = complU U B := by
      apply sublist_ext_of_nodup hU (List.filter_sublist.trans List.filter_sublist) List.filter_sublist
      intro z
      simp only [diffU, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨⟨hzU, hznotA⟩, hnot⟩
        exact ⟨hzU, fun hzB => hnot ⟨hzB, hznotA⟩⟩
      · rintro ⟨hzU, hznotB⟩
        exact ⟨⟨hzU, fun hzA => hznotB ((subsetB_eq_true A B).mp hsubAB z hzA)⟩, fun h => hznotB h.1⟩
    unfold gamma
    refine Q_divNat_congr (fact_pos _) (fact_pos _) ?_ (congrArg fact (congrArg List.length hUrest_eq))
    rw [hUrest_eq]
    refine sumQ_congr (fun π2 hπ2 => ?_)
    have hhit_eq :
        ((powerset (complU U A)).filter (fun T => famUp U F A T && strictSubB (diffU B A) T)).any (fun T => onChain (diffU B A ++ π2) T) =
        ((powerset U).filter (fun C => F C && strictSubB B C)).any (fun C => onChain (B ++ π2) C) := by
      have hBA_perm : (A ++ diffU B A).Perm B := by
        have hnd : (A ++ diffU B A).Nodup := by
          rw [List.nodup_append]; refine ⟨powerset_nodup_elem hU hAp, (powerset_nodup_elem hU hBp).filter _, ?_⟩
          intro x hx y hy heq; subst heq; simp only [diffU, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy; exact hy.2 hx
        rw [perm_ext_iff_of_nodup' hnd (powerset_nodup_elem hU hBp)]
        intro z; simp only [List.mem_append, diffU, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · rintro (hzA | ⟨hzB, _⟩); exact (subsetB_eq_true A B).mp hsubAB z hzA; exact hzB
        · intro hzB; by_cases hzA : z ∈ A; exact Or.inl hzA; exact Or.inr ⟨hzB, hzA⟩
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true]
      constructor
      · rintro ⟨T, ⟨hTp, hupT, hstDT⟩, honT⟩
        simp only [famUp, Bool.and_eq_true] at hupT
        have hstBC : strictSubB B (unionU U A T) = true := by
          have h1 := strictSubB_unionU_iff hU hAp hD hTp
          rw [unionU_diffU hU hAp hBp hsubAB] at h1; rw [h1]; exact hstDT
        have honC : onChain (B ++ π2) (unionU U A T) = true := by
          have hsubB : subsetB B (unionU U A T) = true := by unfold strictSubB at hstBC; simp only [Bool.and_eq_true] at hstBC; exact hstBC.1
          have hC_eq : unionU U A T = unionU U B (diffU (unionU U A T) B) := (unionU_diffU hU hBp (unionU_mem_powerset U A T) hsubB).symm
          -- Direct via onChain_append_unionU with π1 = A ++ diffU B A (a perm of B).
          have hlenD : (diffU B A).length ≤ T.length := by unfold strictSubB at hstDT; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstDT; omega
          have htake_eq : ((A ++ diffU B A) ++ π2).take (unionU U A T).length = A ++ (diffU B A ++ π2).take T.length := by
            rw [List.append_assoc, length_unionU hU hAp hTp, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          have hon_app : onChain ((A ++ diffU B A) ++ π2) (unionU U A T) = true := by
            rw [onChain_iff, htake_eq]
            intro z hz
            rcases (mem_unionU_iff hAp hTp z).mp hz with hzA | hzT
            · exact List.mem_append.mpr (Or.inl hzA)
            · exact List.mem_append.mpr (Or.inr ((onChain_iff _ _).mp honT z hzT))
          -- Now replace prefix A ++ diffU B A by B (same length, same elements).
          have hperm_take : ((A ++ diffU B A) ++ π2).take (unionU U A T).length |>.Perm ((B ++ π2).take (unionU U A T).length) := by
            have hle : B.length ≤ (unionU U A T).length := by unfold strictSubB at hstBC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstBC; omega
            have h1 : ((A ++ diffU B A) ++ π2).take (unionU U A T).length = (A ++ diffU B A) ++ π2.take ((unionU U A T).length - B.length) := by
              rw [List.take_append, List.take_of_length_le (by rw [hBA_perm.length_eq]; exact hle), hBA_perm.length_eq]
            have h2 : (B ++ π2).take (unionU U A T).length = B ++ π2.take ((unionU U A T).length - B.length) := by
              rw [List.take_append, List.take_of_length_le hle]
            rw [h1, h2]
            exact hBA_perm.append (List.Perm.refl _)
          rw [onChain_iff]; intro z hz
          exact hperm_take.mem_iff.mp ((onChain_iff _ _).mp hon_app z hz)
        exact ⟨unionU U A T, ⟨unionU_mem_powerset U A T, hupT.2, hstBC⟩, honC⟩
      · rintro ⟨C, ⟨hCp, hFC, hstBC⟩, honC⟩
        have hsubBC : subsetB B C = true := by unfold strictSubB at hstBC; simp only [Bool.and_eq_true] at hstBC; exact hstBC.1
        have hsubAC : subsetB A C = true := (subsetB_eq_true A C).mpr (fun z hz => (subsetB_eq_true B C).mp hsubBC z ((subsetB_eq_true A B).mp hsubAB z hz))
        let T := diffU C A
        have hTp : T ∈ powerset (complU U A) := diffU_mem_powerset hCp
        have hUeq : unionU U A T = C := unionU_diffU hU hAp hCp hsubAC
        have hstDT : strictSubB (diffU B A) T = true := by
          rw [← strictSubB_unionU_iff hU hAp hD hTp, unionU_diffU hU hAp hBp hsubAB, hUeq]; exact hstBC
        have hTne : T ≠ [] := by
          intro hnil; rw [hnil] at hstDT; unfold strictSubB at hstDT; simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_nil] at hstDT; omega
        have honT : onChain (diffU B A ++ π2) T = true := by
          have hperm_take : ((B ++ π2).take C.length).Perm (((A ++ diffU B A) ++ π2).take C.length) := by
            have hle : B.length ≤ C.length := by unfold strictSubB at hstBC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstBC; omega
            have h1 : (B ++ π2).take C.length = B ++ π2.take (C.length - B.length) := by
              rw [List.take_append, List.take_of_length_le hle]
            have h2 : ((A ++ diffU B A) ++ π2).take C.length = (A ++ diffU B A) ++ π2.take (C.length - B.length) := by
              rw [List.take_append, List.take_of_length_le (by rw [hBA_perm.length_eq]; exact hle), hBA_perm.length_eq]
            rw [h1, h2]
            exact hBA_perm.symm.append (List.Perm.refl _)
          have htake_eq : ((A ++ diffU B A) ++ π2).take C.length = A ++ (diffU B A ++ π2).take T.length := by
            rw [List.append_assoc, ← hUeq, length_unionU hU hAp hTp, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          rw [onChain_iff]; intro z hzT
          have hzC : z ∈ C := by rw [← hUeq]; exact (mem_unionU_iff hAp hTp z).mpr (Or.inr hzT)
          have hz1 := hperm_take.mem_iff.mp ((onChain_iff _ _).mp honC z hzC)
          rw [htake_eq] at hz1
          rcases List.mem_append.mp hz1 with hzA | hz2
          · exact absurd hzA ((mem_complU_iff z).mp (powerset_subset hTp z hzT)).2
          · exact hz2
        exact ⟨T, ⟨hTp, by simp [famUp, hTne, hUeq, hFC], hstDT⟩, honT⟩
    rw [hhit_eq]; exact Q.eq_refl _
  -- Helper 2: For each A ∈ famA, w_A * dFunc (U\A) (famUp A) ≈ ∑_{B ∈ famB} (if A ⊂ B then w_U(B) * w_B(A) * γ_B(1 - γ_B) else 0).
  have hper_A : ∀ A, A ∈ (powerset U).filter (famA U F) →
      lubellWeight U A * dFunc (complU U A) (famUp U F A) ≈
      sumQ ((powerset U).filter (famB U F)) (fun B =>
        if strictSubB A B then lubellWeight U B * lubellWeight B A * (gamma U F B * (1 - gamma U F B)) else 0) := by
    intro A hAf
    rcases List.mem_filter.mp hAf with ⟨hAp, hAF⟩
    have hFA : F A = true := by simp only [famA, Bool.and_eq_true] at hAF; exact hAF.1
    unfold dFunc
    have hmul := Q.eq_symm (sumQ_mul_left ((powerset (complU U A)).filter (fun T => famUp U F A T && hasStrictSup (complU U A) (famUp U F A) T))
      (lubellWeight U A) (fun T => lubellWeight (complU U A) T * (gamma (complU U A) (famUp U F A) T * (1 - gamma (complU U A) (famUp U F A) T))))
    -- Biject {T ∈ famUp A : hasStrictSup T} with {B ∈ famB : A ⊂ B} via T ↦ unionU U A T.
    have hbij : sumQ ((powerset (complU U A)).filter (fun T => famUp U F A T && hasStrictSup (complU U A) (famUp U F A) T))
          (fun T => lubellWeight U A * (lubellWeight (complU U A) T * (gamma (complU U A) (famUp U F A) T * (1 - gamma (complU U A) (famUp U F A) T)))) ≈
        sumQ (((powerset U).filter (famB U F)).filter (fun B => strictSubB A B))
          (fun B => lubellWeight U B * lubellWeight B A * (gamma U F B * (1 - gamma U F B))) := by
      refine sumQ_bij ((nodup_powerset (hU.filter _)).filter _) (((nodup_powerset hU).filter _).filter _)
        (unionU U A) (fun B => diffU B A) ?_ ?_ ?_ ?_ _ _ ?_
      · intro T hTf
        rcases List.mem_filter.mp hTf with ⟨hTp, h1⟩
        simp only [Bool.and_eq_true, famUp, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
        have hTpos : 0 < T.length := by cases T with | nil => exact absurd rfl h1.1.1 | cons _ _ => simp
        have hstAB : strictSubB A (unionU U A T) = true := by
          unfold strictSubB; rw [length_unionU hU hAp hTp]
          simp only [Bool.and_eq_true, subsetB_eq_true, decide_eq_true_eq]
          exact ⟨fun z hzA => (mem_unionU_iff hAp hTp z).mpr (Or.inl hzA), by omega⟩
        have hsubB : hasStrictSub U F (unionU U A T) = true :=
          List.any_eq_true.mpr ⟨A, List.mem_filter.mpr ⟨hAp, hFA⟩, hstAB⟩
        have hsupB : hasStrictSup U F (unionU U A T) = true := by
          unfold hasStrictSup at h1 ⊢
          rcases List.any_eq_true.mp h1.2 with ⟨T2, hT2f, hstT⟩
          rcases List.mem_filter.mp hT2f with ⟨hT2p, hup2⟩
          simp only [famUp, Bool.and_eq_true] at hup2
          exact List.any_eq_true.mpr ⟨unionU U A T2, List.mem_filter.mpr ⟨unionU_mem_powerset U A T2, hup2.2⟩,
            by rw [strictSubB_unionU_iff hU hAp hTp hT2p]; exact hstT⟩
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨unionU_mem_powerset U A T, by simp [famB, h1.1.2, hsubB, hsupB]⟩, hstAB⟩
      · intro B hBf
        rcases List.mem_filter.mp hBf with ⟨hB1, hstAB⟩
        rcases List.mem_filter.mp hB1 with ⟨hBp, hBF⟩
        simp only [famB, Bool.and_eq_true] at hBF
        have hsubAB : subsetB A B = true := by unfold strictSubB at hstAB; simp only [Bool.and_eq_true] at hstAB; exact hstAB.1
        have hD : diffU B A ∈ powerset (complU U A) := diffU_mem_powerset hBp
        have hUeq : unionU U A (diffU B A) = B := unionU_diffU hU hAp hBp hsubAB
        have hDne : diffU B A ≠ [] := by
          intro hnil; have hl := length_unionU hU hAp hD; rw [hUeq, hnil, List.length_nil] at hl
          have hlt : A.length < B.length := by unfold strictSubB at hstAB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstAB; exact hstAB.2
          omega
        have hsupD : hasStrictSup (complU U A) (famUp U F A) (diffU B A) = true := by
          rcases List.any_eq_true.mp hBF.2 with ⟨C, hCf, hstBC⟩
          rcases List.mem_filter.mp hCf with ⟨hCp, hFC⟩
          have hsubBC : subsetB B C = true := by unfold strictSubB at hstBC; simp only [Bool.and_eq_true] at hstBC; exact hstBC.1
          have hsubAC : subsetB A C = true := (subsetB_eq_true A C).mpr (fun z hz => (subsetB_eq_true B C).mp hsubBC z ((subsetB_eq_true A B).mp hsubAB z hz))
          have hDC : diffU C A ∈ powerset (complU U A) := diffU_mem_powerset hCp
          have hUC : unionU U A (diffU C A) = C := unionU_diffU hU hAp hCp hsubAC
          have hstDC : strictSubB (diffU B A) (diffU C A) = true := by
            rw [← strictSubB_unionU_iff hU hAp hD hDC, hUeq, hUC]; exact hstBC
          have hDCne : diffU C A ≠ [] := by
            intro hnil; rw [hnil] at hstDC; unfold strictSubB at hstDC; simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_nil] at hstDC; omega
          exact List.any_eq_true.mpr ⟨diffU C A, List.mem_filter.mpr ⟨hDC, by simp [famUp, hDCne, hUC, hFC]⟩, hstDC⟩
        exact List.mem_filter.mpr ⟨hD, by simp [famUp, hDne, hUeq, hBF.1.1, hsupD]⟩
      · intro T hTf; exact diffU_unionU hU hAp (List.mem_filter.mp hTf).1
      · intro B hBf
        rcases List.mem_filter.mp hBf with ⟨hB1, hstAB⟩
        have hsubAB : subsetB A B = true := by unfold strictSubB at hstAB; simp only [Bool.and_eq_true] at hstAB; exact hstAB.1
        exact unionU_diffU hU hAp (List.mem_filter.mp hB1).1 hsubAB
      · intro T hTf
        rcases List.mem_filter.mp hTf with ⟨hTp, h1⟩
        simp only [Bool.and_eq_true, famUp, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
        have hTpos : 0 < T.length := by cases T with | nil => exact absurd rfl h1.1.1 | cons _ _ => simp
        let B := unionU U A T
        have hBp : B ∈ powerset U := unionU_mem_powerset U A T
        have hstAB : strictSubB A B = true := by
          unfold strictSubB; rw [length_unionU hU hAp hTp]
          simp only [Bool.and_eq_true, subsetB_eq_true, decide_eq_true_eq]
          exact ⟨fun z hzA => (mem_unionU_iff hAp hTp z).mpr (Or.inl hzA), by omega⟩
        have hsubAB : subsetB A B = true := by unfold strictSubB at hstAB; simp only [Bool.and_eq_true] at hstAB; exact hstAB.1
        have hTeq : diffU B A = T := diffU_unionU hU hAp hTp
        have hw := lubellWeight_mul_split hU hAp hBp hsubAB
        rw [hTeq] at hw
        have hg := hgamma_shift A hAp B hBp hstAB
        rw [hTeq] at hg
        exact Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
          (Q.mul_congr hw (Q.mul_congr hg (Q.sub_congr (Q.eq_refl 1) hg)))
    exact Q.eq_trans hmul (Q.eq_trans hbij (sumQ_filter_eq_if ((powerset U).filter (famB U F)) (fun B => strictSubB A B) _))
  -- Step 3: Swap sum over A ∈ famA and B ∈ famB, then evaluate ∑_{A ∈ famA, A ⊂ B} w_B(A) ≈ alphaB U F B.
  have hswap := sumQ_swap ((powerset U).filter (famA U F)) ((powerset U).filter (famB U F))
    (fun A B => if strictSubB A B then lubellWeight U B * lubellWeight B A * (gamma U F B * (1 - gamma U F B)) else 0)
  have hinner : ∀ B, B ∈ (powerset U).filter (famB U F) →
      sumQ ((powerset U).filter (famA U F)) (fun A => if strictSubB A B then lubellWeight U B * lubellWeight B A * (gamma U F B * (1 - gamma U F B)) else 0) ≈
      lubellWeight U B * (alphaB U F B * (gamma U F B * (1 - gamma U F B))) := by
    intro B hBf
    rcases List.mem_filter.mp hBf with ⟨hBp, hBF⟩
    have hfilt := Q.eq_symm (sumQ_filter_eq_if ((powerset U).filter (famA U F)) (fun A => strictSubB A B)
      (fun A => lubellWeight U B * lubellWeight B A * (gamma U F B * (1 - gamma U F B))))
    have hfactor : sumQ (((powerset U).filter (famA U F)).filter (fun A => strictSubB A B))
          (fun A => lubellWeight U B * lubellWeight B A * (gamma U F B * (1 - gamma U F B))) ≈
        lubellWeight U B * (sumQ (((powerset U).filter (famA U F)).filter (fun A => strictSubB A B)) (fun A => lubellWeight B A) *
          (gamma U F B * (1 - gamma U F B))) := by
      have s1 : sumQ (((powerset U).filter (famA U F)).filter (fun A => strictSubB A B))
            (fun A => lubellWeight U B * lubellWeight B A * (gamma U F B * (1 - gamma U F B))) ≈
          sumQ (((powerset U).filter (famA U F)).filter (fun A => strictSubB A B))
            (fun A => lubellWeight U B * (lubellWeight B A * (gamma U F B * (1 - gamma U F B)))) :=
        sumQ_congr (fun A _ => Q.mul_assoc _ _ _)
      exact Q.eq_trans s1 (Q.eq_trans (sumQ_mul_left _ _ _)
        (Q.mul_congr (Q.eq_refl _) (sumQ_mul_right _ _ _)))
    -- Prove ∑_{A ∈ famA, A ⊂ B} lubellWeight B A ≈ alphaB U F B via lubell_antichain_eq_hits on B.
    let famA_B : List Nat → Bool := fun A => famA U F A && strictSubB A B
    have hBnd : B.Nodup := powerset_nodup_elem hU hBp
    have hanti_B : IsAntichain B famA_B := by
      intro A1 hA1 A2 hA2 h1 h2 hsub
      have hA1U : A1 ∈ powerset U := (mem_powerset_iff U A1).mpr (((mem_powerset_iff B A1).mp hA1).trans ((mem_powerset_iff U B).mp hBp))
      have hA2U : A2 ∈ powerset U := (mem_powerset_iff U A2).mpr (((mem_powerset_iff B A2).mp hA2).trans ((mem_powerset_iff U B).mp hBp))
      simp only [famA_B, Bool.and_eq_true] at h1 h2
      exact hA_anti A1 hA1U A2 hA2U h1.1 h2.1 hsub
    have hlist_perm : (((powerset U).filter (famA U F)).filter (fun A => strictSubB A B)).Perm ((powerset B).filter famA_B) := by
      rw [perm_ext_iff_of_nodup' (((nodup_powerset hU).filter _).filter _) ((nodup_powerset hBnd).filter _)]
      intro A; simp only [List.mem_filter, famA_B, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨hAp, hAF⟩, hstAB⟩
        have hsub : subsetB A B = true := by unfold strictSubB at hstAB; simp only [Bool.and_eq_true] at hstAB; exact hstAB.1
        exact ⟨mem_powerset_of_subsetB hU hAp hBp hsub, hAF, hstAB⟩
      · rintro ⟨hAB, hAF, hstAB⟩
        have hAU : A ∈ powerset U := (mem_powerset_iff U A).mpr (((mem_powerset_iff B A).mp hAB).trans ((mem_powerset_iff U B).mp hBp))
        exact ⟨⟨hAU, hAF⟩, hstAB⟩
    have halpha_eq : lubell B famA_B ≈ alphaB U F B := by
      refine Q.eq_trans (lubell_antichain_eq_hits hBnd hanti_B) (Q_divNat_congr (fact_pos B.length) (fact_pos B.length) (sumQ_congr (fun π1 _ => ?_)) rfl)
      have hhit : hitsChain B famA_B π1 = ((powerset U).filter famA_B).any (fun A => onChain π1 A) := by
        apply Bool.eq_iff_iff.mpr; unfold hitsChain
        simp only [List.any_eq_true, List.mem_filter, famA_B, Bool.and_eq_true]
        constructor
        · rintro ⟨A, ⟨hAB, hAF, hstAB⟩, hon⟩
          have hAU : A ∈ powerset U := (mem_powerset_iff U A).mpr (((mem_powerset_iff B A).mp hAB).trans ((mem_powerset_iff U B).mp hBp))
          exact ⟨A, ⟨hAU, hAF, hstAB⟩, hon⟩
        · rintro ⟨A, ⟨hAU, hAF, hstAB⟩, hon⟩
          have hsub : subsetB A B = true := by unfold strictSubB at hstAB; simp only [Bool.and_eq_true] at hstAB; exact hstAB.1
          exact ⟨A, ⟨mem_powerset_of_subsetB hU hAU hBp hsub, hAF, hstAB⟩, hon⟩
      rw [hhit]; exact Q.eq_refl _
    exact Q.eq_trans hfilt (Q.eq_trans hfactor
      (Q.mul_congr (Q.eq_refl (lubellWeight U B))
        (Q.mul_congr (Q.eq_trans (sumQ_perm hlist_perm _) halpha_eq) (Q.eq_refl _))))
  exact Q.eq_trans (sumQ_congr hper_A) (Q.eq_trans hswap (sumQ_congr hinner))

/-- **Upward Shift Inequality (`U_+ ≥ -K / np`):**
    For every `Q₂`-free family `F` on `U` (`U.Nodup`) with `∀ S ∈ F, |S| ≤ |U| - np` (`np ≥ 1`):
    `0 ≤ A0Q * p100 + (A0Q - 1) * p101 + ∑_{B ∈ famB} w_B * α_B * ((A0Q - 1 - γ_B) + β γ_B (1 - γ_B)) + K / np`. -/
theorem upward_shift_bound {U : List Nat} (hU : U.Nodup) {np : Nat} (hnp : 0 < np)
    {F : List Nat → Bool} (hQ2 : IsQ2Free U F)
    (hmax : ∀ S, S ∈ powerset U → F S = true → S.length ≤ U.length - np) :
    (0 : Q) ≤ A0Q * p100 U F + (A0Q - 1) * p101 U F +
      sumQ ((powerset U).filter (famB U F))
        (fun B => lubellWeight U B * (alphaB U F B * ((A0Q - 1 - gamma U F B) + betaQ * (gamma U F B * (1 - gamma U F B))))) +
      Q.divNat KErrQ np hnp := by
  have hA_anti := famA_antichain hU F
  -- Apply `lambda_free_empty_forb` to each A ∈ famA and weight by lubellWeight U A ≥ 0.
  have hper_A : ∀ A, A ∈ (powerset U).filter (famA U F) →
      lubellWeight U A * lubell (complU U A) (famUp U F A) ≤
      lubellWeight U A * (A0Q + betaQ * dFunc (complU U A) (famUp U F A) + Q.divNat KErrQ np hnp) := by
    intro A hAf
    rcases List.mem_filter.mp hAf with ⟨hAp, hAF⟩
    have hFA : F A = true := by simp only [famA, Bool.and_eq_true] at hAF; exact hAF.1
    have hLF := famUp_isLambdaFree hU hQ2 hAp hFA
    have hno0 : famUp U F A [] = false := rfl
    have hmax_A : ∀ T, T ∈ powerset (complU U A) → famUp U F A T = true → T.length ≤ (complU U A).length - np := by
      intro T hTp hupT
      simp only [famUp, Bool.and_eq_true] at hupT
      have hm := hmax (unionU U A T) (unionU_mem_powerset U A T) hupT.2
      rw [length_unionU hU hAp hTp] at hm
      rw [length_complU hU hAp]; omega
    have hbd := lambda_free_empty_forb (hU.filter (fun z => !(z ∈ A))) hnp hLF hno0 hmax_A
    have hw_nn : (0 : Q) ≤ lubellWeight U A := by
      rw [lubellWeight_eq_mk hAp]
      exact (Q.nonneg_iff _).mpr (by change (0 : Int) ≤ 1; omega)
    exact Q.mul_le_mul_of_nonneg_left hw_nn hbd
  have hsum := sumQ_le_sumQ hper_A
  -- Expand RHS of hsum: A0Q * lubell A + betaQ * ∑ w_A dFunc + lubell A * (K / np)
  have hRHS_eq : sumQ ((powerset U).filter (famA U F))
        (fun A => lubellWeight U A * (A0Q + betaQ * dFunc (complU U A) (famUp U F A) + Q.divNat KErrQ np hnp)) ≈
      A0Q * lubell U (famA U F) +
      betaQ * sumQ ((powerset U).filter (famA U F)) (fun A => lubellWeight U A * dFunc (complU U A) (famUp U F A)) +
      lubell U (famA U F) * Q.divNat KErrQ np hnp := by
    have s1 : sumQ ((powerset U).filter (famA U F))
          (fun A => lubellWeight U A * (A0Q + betaQ * dFunc (complU U A) (famUp U F A) + Q.divNat KErrQ np hnp)) ≈
        sumQ ((powerset U).filter (famA U F))
          (fun A => (lubellWeight U A * A0Q + betaQ * (lubellWeight U A * dFunc (complU U A) (famUp U F A))) +
                    lubellWeight U A * Q.divNat KErrQ np hnp) := by
      refine sumQ_congr (fun A _ => ?_)
      have m1 := Q.mul_add (lubellWeight U A) (A0Q + betaQ * dFunc (complU U A) (famUp U F A)) (Q.divNat KErrQ np hnp)
      have m2 := Q.mul_add (lubellWeight U A) A0Q (betaQ * dFunc (complU U A) (famUp U F A))
      have m3 : lubellWeight U A * (betaQ * dFunc (complU U A) (famUp U F A)) ≈
                betaQ * (lubellWeight U A * dFunc (complU U A) (famUp U F A)) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc _ betaQ _))
          (Q.eq_trans (Q.mul_congr (Q.mul_comm _ betaQ) (Q.eq_refl _)) (Q.mul_assoc betaQ _ _))
      exact Q.eq_trans m1 (Q.add_congr (Q.eq_trans m2 (Q.add_congr (Q.eq_refl _) m3)) (Q.eq_refl _))
    exact Q.eq_trans s1 (Q.eq_trans (sumQ_add _ _ _)
      (Q.add_congr (Q.eq_trans (sumQ_add _ _ _)
        (Q.add_congr (Q.eq_trans (sumQ_mul_right _ _ A0Q) (Q.mul_comm _ A0Q)) (sumQ_mul_left _ betaQ _)))
        (sumQ_mul_right _ _ _)))
  -- Bound lubell A * (K / np) ≤ K / np using LYM (lubell A ≤ 1).
  have hK_nn : (0 : Q) ≤ Q.divNat KErrQ np hnp := by
    have hz : Q.divNat 0 np hnp ≈ 0 := by show (0 : Int) * 1 = 0 * ((1 * np : Nat) : Int); simp
    exact Q.le_congr hz (Q.eq_refl _) (Q.divNat_le_divNat np hnp (show (0 : Q) ≤ KErrQ by decide))
  have hlym_err : lubell U (famA U F) * Q.divNat KErrQ np hnp ≤ Q.divNat KErrQ np hnp :=
    Q.le_congr (Q.eq_refl _) (Q.one_mul _) (Q.mul_le_mul_of_nonneg_right hK_nn (lym_antichain hU hA_anti))
  -- Substitute sum_A_lubell_famUp, atom_identities.2.1 (lubell A), and sum_A_dFunc_famUp.
  have hatoms := atom_identities hU hQ2
  have hL_eq := sum_A_lubell_famUp hU hQ2
  have hD_eq := sum_A_dFunc_famUp hU hQ2
  have hstep : p101 U F + sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B + alphaB U F B * gamma U F B)) ≤
      A0Q * (p100 U F + p101 U F + sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B)) +
      betaQ * sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B * (gamma U F B * (1 - gamma U F B)))) +
      Q.divNat KErrQ np hnp := by
    have h1 := Q.le_trans (Q.le_congr hL_eq hRHS_eq hsum)
      (Q.add_le_add_left _ hlym_err)
    exact Q.le_congr (Q.eq_refl _)
      (Q.add_congr (Q.add_congr (Q.mul_congr (Q.eq_refl A0Q) hatoms.2.1) (Q.mul_congr (Q.eq_refl betaQ) hD_eq)) (Q.eq_refl _)) h1
  -- Subtract LHS from RHS and simplify term-by-term.
  have hsub := (Q.sub_nonneg_iff _ _).mpr hstep
  have hdiff_eq :
      (A0Q * (p100 U F + p101 U F + sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B)) +
       betaQ * sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B * (gamma U F B * (1 - gamma U F B)))) +
       Q.divNat KErrQ np hnp) -
      (p101 U F + sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B + alphaB U F B * gamma U F B))) ≈
      A0Q * p100 U F + (A0Q - 1) * p101 U F +
      sumQ ((powerset U).filter (famB U F))
        (fun B => lubellWeight U B * (alphaB U F B * ((A0Q - 1 - gamma U F B) + betaQ * (gamma U F B * (1 - gamma U F B))))) +
      Q.divNat KErrQ np hnp := by
    -- Prove by adding LHS to the target.
    have hB_comb :
        sumQ ((powerset U).filter (famB U F))
          (fun B => lubellWeight U B * (alphaB U F B * ((A0Q - 1 - gamma U F B) + betaQ * (gamma U F B * (1 - gamma U F B))))) +
        sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B + alphaB U F B * gamma U F B)) ≈
        A0Q * sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B) +
        betaQ * sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B * (gamma U F B * (1 - gamma U F B)))) := by
      have hL := Q.eq_symm (sumQ_add ((powerset U).filter (famB U F))
        (fun B => lubellWeight U B * (alphaB U F B * ((A0Q - 1 - gamma U F B) + betaQ * (gamma U F B * (1 - gamma U F B)))))
        (fun B => lubellWeight U B * (alphaB U F B + alphaB U F B * gamma U F B)))
      have hR := Q.eq_trans
        (Q.add_congr
          (Q.eq_symm (sumQ_mul_left ((powerset U).filter (famB U F)) A0Q (fun B => lubellWeight U B * alphaB U F B)))
          (Q.eq_symm (sumQ_mul_left ((powerset U).filter (famB U F)) betaQ (fun B => lubellWeight U B * (alphaB U F B * (gamma U F B * (1 - gamma U F B)))))))
        (Q.eq_symm (sumQ_add ((powerset U).filter (famB U F))
          (fun B => A0Q * (lubellWeight U B * alphaB U F B))
          (fun B => betaQ * (lubellWeight U B * (alphaB U F B * (gamma U F B * (1 - gamma U F B)))))))
      refine Q.eq_trans hL (Q.eq_trans (sumQ_congr (fun B _ => ?_)) (Q.eq_symm hR))
      let w := lubellWeight U B
      let a := alphaB U F B
      let g := gamma U F B
      -- w * (a * ((A0 - 1 - g) + β g (1 - g))) + w * (a + a*g) ≈ A0 * (w * a) + β * (w * (a * (g*(1-g))))
      have hinner : a * ((A0Q - 1 - g) + betaQ * (g * (1 - g))) + (a + a * g) ≈
          A0Q * a + betaQ * (a * (g * (1 - g))) := by
        have p1 : (A0Q - 1 - g) + (1 + g) ≈ A0Q :=
          Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm 1 g))
            (Q.eq_trans (Q.eq_symm (Q.add_assoc (A0Q - 1 - g) g 1))
              (Q.eq_trans (Q.add_congr (Q.sub_add_cancel (A0Q - 1) g) (Q.eq_refl 1)) (Q.sub_add_cancel A0Q 1)))
        have p2 : a + a * g ≈ a * (1 + g) :=
          Q.eq_trans (Q.add_congr (Q.eq_symm (Q.mul_one a)) (Q.eq_refl _)) (Q.eq_symm (Q.mul_add a 1 g))
        have p3 : a * ((A0Q - 1 - g) + betaQ * (g * (1 - g))) + a * (1 + g) ≈
            a * A0Q + a * (betaQ * (g * (1 - g))) :=
          Q.eq_trans (Q.add_congr (Q.mul_add a (A0Q - 1 - g) _) (Q.eq_refl _))
            (Q.eq_trans (Q.add_assoc (a * (A0Q - 1 - g)) _ (a * (1 + g)))
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm _ (a * (1 + g))))
            (Q.eq_trans (Q.eq_symm (Q.add_assoc (a * (A0Q - 1 - g)) (a * (1 + g)) _))
              (Q.add_congr (Q.eq_trans (Q.eq_symm (Q.mul_add a (A0Q - 1 - g) (1 + g))) (Q.mul_congr (Q.eq_refl a) p1)) (Q.eq_refl _)))))
        have p4 : a * (betaQ * (g * (1 - g))) ≈ betaQ * (a * (g * (1 - g))) :=
          Q.eq_trans (Q.eq_symm (Q.mul_assoc a betaQ _))
            (Q.eq_trans (Q.mul_congr (Q.mul_comm a betaQ) (Q.eq_refl _)) (Q.mul_assoc betaQ a _))
        exact Q.eq_trans (Q.add_congr (Q.eq_refl _) p2) (Q.eq_trans p3 (Q.add_congr (Q.mul_comm a A0Q) p4))
      have w1 : w * (a * ((A0Q - 1 - g) + betaQ * (g * (1 - g)))) + w * (a + a * g) ≈
                w * (A0Q * a + betaQ * (a * (g * (1 - g)))) :=
        Q.eq_trans (Q.eq_symm (Q.mul_add w _ _)) (Q.mul_congr (Q.eq_refl w) hinner)
      have w2 : w * (A0Q * a) ≈ A0Q * (w * a) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc w A0Q a)) (Q.eq_trans (Q.mul_congr (Q.mul_comm w A0Q) (Q.eq_refl a)) (Q.mul_assoc A0Q w a))
      have w3 : w * (betaQ * (a * (g * (1 - g)))) ≈ betaQ * (w * (a * (g * (1 - g)))) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc w betaQ _)) (Q.eq_trans (Q.mul_congr (Q.mul_comm w betaQ) (Q.eq_refl _)) (Q.mul_assoc betaQ w _))
      exact Q.eq_trans w1 (Q.eq_trans (Q.mul_add w _ _) (Q.add_congr w2 w3))
    have h101 : (A0Q - 1) * p101 U F + p101 U F ≈ A0Q * p101 U F :=
      Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.one_mul _)))
        (Q.eq_trans (Q.eq_symm (Q.add_mul (A0Q - 1) 1 _)) (Q.mul_congr (Q.sub_add_cancel A0Q 1) (Q.eq_refl _)))
    let X1 := A0Q * p100 U F
    let X2 := (A0Q - 1) * p101 U F
    let X3 := sumQ ((powerset U).filter (famB U F))
      (fun B => lubellWeight U B * (alphaB U F B * ((A0Q - 1 - gamma U F B) + betaQ * (gamma U F B * (1 - gamma U F B)))))
    let E := Q.divNat KErrQ np hnp
    let Y1 := p101 U F
    let Y2 := sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B + alphaB U F B * gamma U F B))
    have hadd : (X1 + X2 + X3 + E) + (Y1 + Y2) ≈
        A0Q * (p100 U F + p101 U F + sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B)) +
        betaQ * sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B * (gamma U F B * (1 - gamma U F B)))) + E := by
      have swap4 : ∀ u1 u2 v1 v2 : Q, (u1 + u2) + (v1 + v2) ≈ (u1 + v1) + (u2 + v2) := fun u1 u2 v1 v2 =>
        Q.eq_trans (Q.add_assoc u1 u2 (v1 + v2))
          (Q.eq_trans (Q.add_congr (Q.eq_refl u1) (Q.eq_symm (Q.add_assoc u2 v1 v2)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl u1) (Q.add_congr (Q.add_comm u2 v1) (Q.eq_refl v2)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl u1) (Q.add_assoc v1 u2 v2))
            (Q.eq_symm (Q.add_assoc u1 v1 (u2 + v2))))))
      have s1 : (X1 + X2 + X3 + E) + (Y1 + Y2) ≈ ((X1 + X2 + X3) + (Y1 + Y2)) + E :=
        Q.eq_trans (Q.add_assoc (X1 + X2 + X3) E (Y1 + Y2))
          (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm E (Y1 + Y2)))
            (Q.eq_symm (Q.add_assoc (X1 + X2 + X3) (Y1 + Y2) E)))
      have s2 : (X1 + X2 + X3) + (Y1 + Y2) ≈ (X1 + (X2 + Y1)) + (X3 + Y2) :=
        Q.eq_trans (swap4 (X1 + X2) X3 Y1 Y2) (Q.add_congr (Q.add_assoc X1 X2 Y1) (Q.eq_refl _))
      have s3 : (X1 + A0Q * p101 U F) + (A0Q * sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B) +
          betaQ * sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B * (gamma U F B * (1 - gamma U F B))))) ≈
          A0Q * (p100 U F + p101 U F + sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B)) +
          betaQ * sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * (alphaB U F B * (gamma U F B * (1 - gamma U F B)))) := by
        have m1 : X1 + A0Q * p101 U F ≈ A0Q * (p100 U F + p101 U F) := Q.eq_symm (Q.mul_add A0Q _ _)
        have m2 : A0Q * (p100 U F + p101 U F) + A0Q * sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B) ≈
                  A0Q * (p100 U F + p101 U F + sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * alphaB U F B)) :=
          Q.eq_symm (Q.mul_add A0Q _ _)
        exact Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _)) (Q.add_congr (Q.eq_trans (Q.add_congr m1 (Q.eq_refl _)) m2) (Q.eq_refl _))
      exact Q.eq_trans s1 (Q.add_congr (Q.eq_trans s2 (Q.eq_trans (Q.add_congr (Q.add_congr (Q.eq_refl X1) h101) hB_comb) s3)) (Q.eq_refl E))
    exact Q.eq_symm (Q.eq_trans (Q.eq_symm (Q.add_sub_cancel (X1 + X2 + X3 + E) (Y1 + Y2)))
      (Q.sub_congr hadd (Q.eq_refl (Y1 + Y2))))
  exact Q.le_congr (Q.eq_refl 0) hdiff_eq hsub

/-! ## Complementation Duality & Downward Shift Inequality `U_- ≥ -K / np` -/

/-- Complemented family `F^c(S) := F(U \ S)`. -/
def famCompl (U : List Nat) (F : List Nat → Bool) (S : List Nat) : Bool :=
  F (complU U S)

theorem famCompl_isQ2Free {U : List Nat} (hU : U.Nodup) {F : List Nat → Bool}
    (hQ2 : IsQ2Free U F) : IsQ2Free U (famCompl U F) := by
  intro A hA B1 hB1 B2 hB2 C hC hFA hFB1 hFB2 hFC hst1 hst2 hst3 hst4
  have h1 : strictSubB (complU U C) (complU U B1) = true := by rw [strictSubB_complU_iff hU hB1 hC]; exact hst3
  have h2 : strictSubB (complU U C) (complU U B2) = true := by rw [strictSubB_complU_iff hU hB2 hC]; exact hst4
  have h3 : strictSubB (complU U B1) (complU U A) = true := by rw [strictSubB_complU_iff hU hA hB1]; exact hst1
  have h4 : strictSubB (complU U B2) (complU U A) = true := by rw [strictSubB_complU_iff hU hA hB2]; exact hst2
  have heq := hQ2 (complU U C) (complU_mem_powerset U C)
    (complU U B1) (complU_mem_powerset U B1) (complU U B2) (complU_mem_powerset U B2)
    (complU U A) (complU_mem_powerset U A) hFC hFB1 hFB2 hFA h1 h2 h3 h4
  have hback := congrArg (complU U) heq
  rw [complU_complU hU hB1, complU_complU hU hB2] at hback
  exact hback

/-- Predicate stating that a family `F` on `U` has no isolated sets. -/
def NoIsolated (U : List Nat) (F : List Nat → Bool) : Prop :=
  ∀ S, S ∈ powerset U → F S = true → hasStrictSub U F S = true ∨ hasStrictSup U F S = true

/-- **Downward Shift Inequality (`U_- ≥ -K / np`) for families with no isolated sets:**
    Obtained directly from `upward_shift_bound` applied to the complemented family `famCompl U F`. -/
theorem downward_shift_bound {U : List Nat} (hU : U.Nodup) {np : Nat} (hnp : 0 < np)
    {F : List Nat → Bool} (hQ2 : IsQ2Free U F) (hNoIso : NoIsolated U F)
    (hmin : ∀ S, S ∈ powerset U → F S = true → np ≤ S.length) :
    (0 : Q) ≤ A0Q * p001 U F + (A0Q - 1) * p101 U F +
      sumQ ((powerset U).filter (famB U F))
        (fun B => lubellWeight U B * (gamma U F B * ((A0Q - 1 - alphaB U F B) + betaQ * (alphaB U F B * (1 - alphaB U F B))))) +
      Q.divNat KErrQ np hnp := by
  let Fc := famCompl U F
  have hQ2c : IsQ2Free U Fc := famCompl_isQ2Free hU hQ2
  have hmax_c : ∀ S, S ∈ powerset U → Fc S = true → S.length ≤ U.length - np := by
    intro S hSp hFcS
    have hm := hmin (complU U S) (complU_mem_powerset U S) hFcS
    rw [length_complU hU hSp] at hm
    have hSle := powerset_length_le hSp
    omega
  have hup := upward_shift_bound hU hnp hQ2c hmax_c
  -- Exact complementation identities for hasStrictSub / hasStrictSup / famA / famB / famC.
  have hsub_compl : ∀ S, S ∈ powerset U → hasStrictSub U Fc (complU U S) = hasStrictSup U F S := by
    intro S hSp
    apply Bool.eq_iff_iff.mpr; unfold hasStrictSub hasStrictSup
    simp only [List.any_eq_true, List.mem_filter]
    constructor
    · rintro ⟨T, ⟨hTp, hFcT⟩, hst⟩
      have hst' : strictSubB S (complU U T) = true := by
        rw [← strictSubB_complU_iff hU hSp (complU_mem_powerset U T), complU_complU hU hTp]; exact hst
      exact ⟨complU U T, ⟨complU_mem_powerset U T, hFcT⟩, hst'⟩
    · rintro ⟨T, ⟨hTp, hFT⟩, hst⟩
      exact ⟨complU U T, ⟨complU_mem_powerset U T, by simp [Fc, famCompl, complU_complU hU hTp, hFT]⟩,
        by rw [strictSubB_complU_iff hU hSp hTp]; exact hst⟩
  have hsup_compl : ∀ S, S ∈ powerset U → hasStrictSup U Fc (complU U S) = hasStrictSub U F S := by
    intro S hSp
    apply Bool.eq_iff_iff.mpr; unfold hasStrictSup hasStrictSub
    simp only [List.any_eq_true, List.mem_filter]
    constructor
    · rintro ⟨T, ⟨hTp, hFcT⟩, hst⟩
      have hst' : strictSubB (complU U T) S = true := by
        rw [← strictSubB_complU_iff hU (complU_mem_powerset U T) hSp, complU_complU hU hTp]; exact hst
      exact ⟨complU U T, ⟨complU_mem_powerset U T, hFcT⟩, hst'⟩
    · rintro ⟨T, ⟨hTp, hFT⟩, hst⟩
      exact ⟨complU U T, ⟨complU_mem_powerset U T, by simp [Fc, famCompl, complU_complU hU hTp, hFT]⟩,
        by rw [strictSubB_complU_iff hU hTp hSp]; exact hst⟩
  have hfamA_c : ∀ S, S ∈ powerset U → famA U Fc (complU U S) = famC U F S := by
    intro S hSp
    unfold famA famC; rw [hsub_compl S hSp]
    have hFc_eq : Fc (complU U S) = F S := by simp [Fc, famCompl, complU_complU hU hSp]
    rw [hFc_eq]
    cases hFS : F S with
    | false => simp
    | true =>
      cases hsup : hasStrictSup U F S with
      | true => simp
      | false =>
        have hsub : hasStrictSub U F S = true := by
          rcases hNoIso S hSp hFS with h1 | h2
          · exact h1
          · rw [hsup] at h2; cases h2
        simp [hsub]
  have hfamB_c : ∀ S, S ∈ powerset U → famB U Fc (complU U S) = famB U F S := by
    intro S hSp
    unfold famB; rw [hsub_compl S hSp, hsup_compl S hSp]
    have hFc_eq : Fc (complU U S) = F S := by simp [Fc, famCompl, complU_complU hU hSp]
    rw [hFc_eq]; cases F S <;> cases hasStrictSub U F S <;> cases hasStrictSup U F S <;> rfl
  have hfamC_c : ∀ S, S ∈ powerset U → famC U Fc (complU U S) = famA U F S := by
    intro S hSp
    unfold famC famA; rw [hsub_compl S hSp, hsup_compl S hSp]
    have hFc_eq : Fc (complU U S) = F S := by simp [Fc, famCompl, complU_complU hU hSp]
    rw [hFc_eq]
    cases hFS : F S with
    | false => simp
    | true =>
      cases hsub : hasStrictSub U F S with
      | true => simp
      | false =>
        have hsup : hasStrictSup U F S = true := by
          rcases hNoIso S hSp hFS with h1 | h2
          · rw [hsub] at h1; cases h1
          · exact h2
        simp [hsup]
  -- Chain reversal identities: hitsChain U (famX Fc) π.reverse = hitsChain U (famY F) π.
  have hhit_rev : ∀ (M1 M2 : List Nat → Bool),
      (∀ S, S ∈ powerset U → M1 (complU U S) = M2 S) →
      ∀ π, π ∈ perms U → hitsChain U M1 π.reverse = hitsChain U M2 π := by
    intro M1 M2 hM π hπ
    apply Bool.eq_iff_iff.mpr; unfold hitsChain
    simp only [List.any_eq_true, List.mem_filter]
    constructor
    · rintro ⟨T, ⟨hTp, h1T⟩, hon⟩
      have hM2 : M2 (complU U T) = true := by rw [← hM (complU U T) (complU_mem_powerset U T), complU_complU hU hTp]; exact h1T
      have hon' : onChain π (complU U T) = true := by
        have h1 := onChain_reverse_compl hU hπ (complU_mem_powerset U T)
        change onChain π.reverse (complU U (complU U T)) = onChain π (complU U T) at h1
        rw [complU_complU hU hTp] at h1; rw [← h1]; exact hon
      exact ⟨complU U T, ⟨complU_mem_powerset U T, hM2⟩, hon'⟩
    · rintro ⟨S, ⟨hSp, h2S⟩, hon⟩
      have hon' : onChain π.reverse (complU U S) = true := by
        have h1 := onChain_reverse_compl hU hπ hSp
        change onChain π.reverse (complU U S) = onChain π S at h1
        rw [h1]; exact hon
      exact ⟨complU U S, ⟨complU_mem_powerset U S, by rw [hM S hSp]; exact h2S⟩, hon'⟩
  -- Deduce p100 Fc ≈ p001 F and p101 Fc ≈ p101 F via sumQ_perms_reverse.
  have hp100_c : p100 U Fc ≈ p001 U F := by
    unfold p100 p001
    refine Q_divNat_congr (fact_pos U.length) (fact_pos U.length) ?_ rfl
    refine Q.eq_trans (Q.eq_symm (sumQ_perms_reverse hU _)) (sumQ_congr (fun π hπ => ?_))
    rw [hhit_rev _ _ hfamA_c π hπ, hhit_rev _ _ hfamB_c π hπ, hhit_rev _ _ hfamC_c π hπ]
    cases hitsChain U (famA U F) π <;> cases hitsChain U (famB U F) π <;> cases hitsChain U (famC U F) π <;> decide
  have hp101_c : p101 U Fc ≈ p101 U F := by
    unfold p101
    refine Q_divNat_congr (fact_pos U.length) (fact_pos U.length) ?_ rfl
    refine Q.eq_trans (Q.eq_symm (sumQ_perms_reverse hU _)) (sumQ_congr (fun π hπ => ?_))
    rw [hhit_rev _ _ hfamA_c π hπ, hhit_rev _ _ hfamB_c π hπ, hhit_rev _ _ hfamC_c π hπ]
    cases hitsChain U (famA U F) π <;> cases hitsChain U (famB U F) π <;> cases hitsChain U (famC U F) π <;> decide
  -- For every B ∈ famB U F: alphaB U Fc (complU U B) ≈ gamma U F B and gamma U Fc (complU U B) ≈ alphaB U F B.
  have halpha_c : ∀ B, B ∈ powerset U → famB U F B = true → alphaB U Fc (complU U B) ≈ gamma U F B := by
    intro B hBp hBF
    let Bc := complU U B
    have hBc_nd : Bc.Nodup := hU.filter _
    unfold alphaB gamma
    refine Q_divNat_congr (fact_pos Bc.length) (fact_pos Bc.length) ?_ rfl
    refine Q.eq_trans (Q.eq_symm (sumQ_perms_reverse hBc_nd _)) (sumQ_congr (fun π2 hπ2 => ?_))
    have hπ2p : π2.Perm Bc := (mem_perms_iff Bc π2).mp hπ2
    have hπU : (B ++ π2) ∈ perms U := by
      have hnd : (B ++ Bc).Nodup := by
        rw [List.nodup_append]; refine ⟨powerset_nodup_elem hU hBp, hBc_nd, ?_⟩
        intro x hx y hy heq; subst heq; exact ((mem_complU_iff x).mp hy).2 hx
      have hpU : (B ++ Bc).Perm U := by
        rw [perm_ext_iff_of_nodup' hnd hU]
        intro z; simp only [List.mem_append, Bc, mem_complU_iff]
        constructor
        · rintro (h | h); exact powerset_subset hBp z h; exact h.1
        · intro hzU; by_cases h : z ∈ B; exact Or.inl h; exact Or.inr ⟨hzU, h⟩
      exact (mem_perms_iff U _).mpr (((List.Perm.refl B).append hπ2p).trans hpU)
    have hhit :
        ((powerset U).filter (fun A => famA U Fc A && strictSubB A Bc)).any (fun A => onChain π2.reverse A) =
        ((powerset U).filter (fun T => F T && strictSubB B T)).any (fun T => onChain (B ++ π2) T) := by
      -- Note: (B ++ π2).reverse = π2.reverse ++ B.reverse.
      have hrev_app : (B ++ π2).reverse = π2.reverse ++ B.reverse := List.reverse_append
      have hBc_c : complU U Bc = B := complU_complU hU hBp
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true]
      constructor
      · rintro ⟨A, ⟨hAp, hAFc, hstABc⟩, honA⟩
        have hCA : famC U F (complU U A) = true := by
          rw [← hfamA_c (complU U A) (complU_mem_powerset U A), complU_complU hU hAp]; exact hAFc
        have hFC : F (complU U A) = true := by simp only [famC, Bool.and_eq_true] at hCA; exact hCA.1.1
        have hstB : strictSubB B (complU U A) = true := by
          rw [← strictSubB_complU_iff hU hBp (complU_mem_powerset U A), complU_complU hU hAp]; exact hstABc
        have hlenA : A.length ≤ Bc.length := by
          unfold strictSubB at hstABc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstABc; omega
        have hon_full : onChain (B ++ π2).reverse A = true := by
          rw [hrev_app, onChain_append_sub ((List.reverse_perm π2).trans hπ2p) hlenA]; exact honA
        have hon_c : onChain (B ++ π2) (complU U A) = true := by
          have h1 := onChain_reverse_compl hU hπU (complU_mem_powerset U A)
          change onChain (B ++ π2).reverse (complU U (complU U A)) = onChain (B ++ π2) (complU U A) at h1
          rw [complU_complU hU hAp] at h1; rw [← h1]; exact hon_full
        exact ⟨complU U A, ⟨complU_mem_powerset U A, hFC, hstB⟩, hon_c⟩
      · rintro ⟨T, ⟨hTp, hFT, hstBT⟩, honT⟩
        -- Since B ∈ famB and B ⊂ T in F, T MUST lie in famC U F (by famB_antichain).
        have hCT : famC U F T = true := by
          have hFB : F B = true := by simp only [famB, Bool.and_eq_true] at hBF; exact hBF.1.1
          have hsubT : hasStrictSub U F T = true := List.any_eq_true.mpr ⟨B, List.mem_filter.mpr ⟨hBp, hFB⟩, hstBT⟩
          have hnosupT : hasStrictSup U F T = false := by
            cases hs : hasStrictSup U F T with
            | false => rfl
            | true =>
              exfalso
              have hBT : famB U F T = true := by simp [famB, hFT, hsubT, hs]
              have hsub : subsetB B T = true := by unfold strictSubB at hstBT; simp only [Bool.and_eq_true] at hstBT; exact hstBT.1
              have hEq := famB_antichain hU hQ2 B hBp T hTp hBF hBT hsub
              exact ((strict_sub_iff hU hBp hTp).mp hstBT).2 hEq
          simp [famC, hFT, hsubT, hnosupT]
        have hAFc : famA U Fc (complU U T) = true := by rw [hfamA_c T hTp]; exact hCT
        have hstTc : strictSubB (complU U T) Bc = true := by rw [strictSubB_complU_iff hU hBp hTp]; exact hstBT
        have hlenTc : (complU U T).length ≤ Bc.length := by
          unfold strictSubB at hstTc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstTc; omega
        have hon_rev : onChain (B ++ π2).reverse (complU U T) = true := by
          have h1 := onChain_reverse_compl hU hπU hTp
          change onChain (B ++ π2).reverse (complU U T) = onChain (B ++ π2) T at h1
          rw [h1]; exact honT
        rw [hrev_app, onChain_append_sub ((List.reverse_perm π2).trans hπ2p) hlenTc] at hon_rev
        exact ⟨complU U T, ⟨complU_mem_powerset U T, hAFc, hstTc⟩, hon_rev⟩
    rw [hhit]; exact Q.eq_refl _
  have hgamma_c : ∀ B, B ∈ powerset U → famB U F B = true → gamma U Fc (complU U B) ≈ alphaB U F B := by
    intro B hBp hBF
    let Bc := complU U B
    have hB_nd : B.Nodup := powerset_nodup_elem hU hBp
    have hUrest_eq : U.filter (fun z => !(z ∈ Bc)) = B := complU_complU hU hBp
    unfold gamma alphaB
    refine Q_divNat_congr (fact_pos _) (fact_pos B.length) ?_ (congrArg fact (congrArg List.length hUrest_eq))
    rw [hUrest_eq]
    refine Q.eq_trans (Q.eq_symm (sumQ_perms_reverse hB_nd _)) (sumQ_congr (fun π1 hπ1 => ?_))
    have hπ1p : π1.Perm B := (mem_perms_iff B π1).mp hπ1
    have hπU : (Bc ++ π1.reverse) ∈ perms U := by
      have hnd : (Bc ++ B).Nodup := by
        rw [List.nodup_append]; refine ⟨hU.filter _, hB_nd, ?_⟩
        intro x hx y hy heq; subst heq; exact ((mem_complU_iff x).mp hx).2 hy
      have hpU : (Bc ++ B).Perm U := by
        rw [perm_ext_iff_of_nodup' hnd hU]
        intro z; simp only [List.mem_append, Bc, mem_complU_iff]
        constructor
        · rintro (h | h); exact h.1; exact powerset_subset hBp z h
        · intro hzU; by_cases h : z ∈ B; exact Or.inr h; exact Or.inl ⟨hzU, h⟩
      exact (mem_perms_iff U _).mpr (((List.Perm.refl Bc).append ((List.reverse_perm π1).trans hπ1p)).trans hpU)
    have hrev_app : (Bc ++ π1.reverse).reverse = π1 ++ Bc.reverse := by
      rw [List.reverse_append, List.reverse_reverse]
    have hhit :
        ((powerset U).filter (fun T => Fc T && strictSubB Bc T)).any (fun T => onChain (Bc ++ π1.reverse) T) =
        ((powerset U).filter (fun A => famA U F A && strictSubB A B)).any (fun A => onChain π1 A) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true]
      constructor
      · rintro ⟨T, ⟨hTp, hFcT, hstBcT⟩, honT⟩
        have hstAT : strictSubB (complU U T) B = true := by
          rw [← strictSubB_complU_iff hU (complU_mem_powerset U T) hBp, complU_complU hU hTp]; exact hstBcT
        -- Since complU U T ⊂ B ∈ famB in F, complU U T MUST lie in famA U F (by famB_antichain).
        have hAT : famA U F (complU U T) = true := by
          have hFTc : F (complU U T) = true := hFcT
          have hFB : F B = true := by simp only [famB, Bool.and_eq_true] at hBF; exact hBF.1.1
          have hsupT : hasStrictSup U F (complU U T) = true :=
            List.any_eq_true.mpr ⟨B, List.mem_filter.mpr ⟨hBp, hFB⟩, hstAT⟩
          have hnosubT : hasStrictSub U F (complU U T) = false := by
            cases hs : hasStrictSub U F (complU U T) with
            | false => rfl
            | true =>
              exfalso
              have hBT : famB U F (complU U T) = true := by simp [famB, hFTc, hs, hsupT]
              have hsub : subsetB (complU U T) B = true := by unfold strictSubB at hstAT; simp only [Bool.and_eq_true] at hstAT; exact hstAT.1
              have hEq := famB_antichain hU hQ2 (complU U T) (complU_mem_powerset U T) B hBp hBT hBF hsub
              exact ((strict_sub_iff hU (complU_mem_powerset U T) hBp).mp hstAT).2 hEq
          simp [famA, hFTc, hnosubT]
        have hlenA : (complU U T).length ≤ B.length := by
          unfold strictSubB at hstAT; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstAT; omega
        have hon_rev : onChain (Bc ++ π1.reverse).reverse (complU U T) = true := by
          have h1 := onChain_reverse_compl hU hπU hTp
          change onChain (Bc ++ π1.reverse).reverse (complU U T) = onChain (Bc ++ π1.reverse) T at h1
          rw [h1]; exact honT
        rw [hrev_app, onChain_append_sub hπ1p hlenA] at hon_rev
        exact ⟨complU U T, ⟨complU_mem_powerset U T, hAT, hstAT⟩, hon_rev⟩
      · rintro ⟨A, ⟨hAp, hAF, hstAB⟩, honA⟩
        have hFA : F A = true := by simp only [famA, Bool.and_eq_true] at hAF; exact hAF.1
        have hFcAc : Fc (complU U A) = true := by simp [Fc, famCompl, complU_complU hU hAp, hFA]
        have hstBc : strictSubB Bc (complU U A) = true := by rw [strictSubB_complU_iff hU hAp hBp]; exact hstAB
        have hlenA : A.length ≤ B.length := by
          unfold strictSubB at hstAB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstAB; omega
        have hon_rev : onChain (Bc ++ π1.reverse).reverse A = true := by
          rw [hrev_app, onChain_append_sub hπ1p hlenA]; exact honA
        have hon_T : onChain (Bc ++ π1.reverse) (complU U A) = true := by
          have h1 := onChain_reverse_compl hU hπU (complU_mem_powerset U A)
          change onChain (Bc ++ π1.reverse).reverse (complU U (complU U A)) = onChain (Bc ++ π1.reverse) (complU U A) at h1
          rw [complU_complU hU hAp] at h1; rw [← h1]; exact hon_rev
        exact ⟨complU U A, ⟨complU_mem_powerset U A, hFcAc, hstBc⟩, hon_T⟩
    rw [hhit]; exact Q.eq_refl _
  -- Biject the B-sum of Fc with the B-sum of F via complU U.
  have hBsum_c :
      sumQ ((powerset U).filter (famB U Fc))
        (fun B => lubellWeight U B * (alphaB U Fc B * ((A0Q - 1 - gamma U Fc B) + betaQ * (gamma U Fc B * (1 - gamma U Fc B))))) ≈
      sumQ ((powerset U).filter (famB U F))
        (fun B => lubellWeight U B * (gamma U F B * ((A0Q - 1 - alphaB U F B) + betaQ * (alphaB U F B * (1 - alphaB U F B))))) := by
    refine Q.eq_symm (sumQ_bij ((nodup_powerset hU).filter _) ((nodup_powerset hU).filter _)
      (complU U) (complU U) ?_ ?_ ?_ ?_ _ _ ?_)
    · intro B hBf
      rcases List.mem_filter.mp hBf with ⟨hBp, hBF⟩
      exact List.mem_filter.mpr ⟨complU_mem_powerset U B, by rw [hfamB_c B hBp]; exact hBF⟩
    · intro B hBf
      rcases List.mem_filter.mp hBf with ⟨hBp, hBFc⟩
      exact List.mem_filter.mpr ⟨complU_mem_powerset U B, by rw [← hfamB_c (complU U B) (complU_mem_powerset U B), complU_complU hU hBp]; exact hBFc⟩
    · intro B hBf; exact complU_complU hU (List.mem_filter.mp hBf).1
    · intro B hBf; exact complU_complU hU (List.mem_filter.mp hBf).1
    · intro B hBf
      rcases List.mem_filter.mp hBf with ⟨hBp, hBF⟩
      have hw := Q.eq_symm (lubellWeight_complU hU hBp)
      have ha := Q.eq_symm (halpha_c B hBp hBF)
      have hg := Q.eq_symm (hgamma_c B hBp hBF)
      exact Q.mul_congr hw (Q.mul_congr ha
        (Q.add_congr (Q.sub_congr (Q.eq_refl (A0Q - 1)) hg)
          (Q.mul_congr (Q.eq_refl betaQ) (Q.mul_congr hg (Q.sub_congr (Q.eq_refl 1) hg)))))
  exact Q.le_congr (Q.eq_refl 0)
    (Q.add_congr (Q.add_congr (Q.add_congr (Q.mul_congr (Q.eq_refl A0Q) hp100_c)
      (Q.mul_congr (Q.eq_refl (A0Q - 1)) hp101_c)) hBsum_c) (Q.eq_refl _)) hup

/-! ## Outer Dual Closure & Main Band-Restricted Lubell Theorem (Theorem 1A) -/

/-- Stronger form of Theorem 1A for families with no isolated sets:
    `cStarQ * p000 U F ≤ (cStarQ + cErrBandQ / np) - lubell U F`. -/
theorem alllayer_q2_free_lubell_noIso {U : List Nat} (hU : U.Nodup) {np : Nat} (hnp : 0 < np)
    {F : List Nat → Bool} (hQ2 : IsQ2Free U F) (hNoIso : NoIsolated U F)
    (hband : ∀ S, S ∈ powerset U → F S = true → np ≤ S.length ∧ S.length ≤ U.length - np) :
    cStarQ * p000 U F ≤ (cStarQ + Q.divNat cErrBandQ np hnp) - lubell U F := by
  have hatoms := atom_identities hU hQ2
  have hUplus := upward_shift_bound hU hnp hQ2 (fun S hS hFS => (hband S hS hFS).2)
  have hUminus := downward_shift_bound hU hnp hQ2 hNoIso (fun S hS hFS => (hband S hS hFS).1)
  have hslacks := outer_atom_slacks
  have hpnn := p_atom_nonneg U F
  have hlam1_nn : (0 : Q) ≤ lam1Q := by decide
  -- Define U_+ and U_- expressions explicitly:
  let Up := A0Q * p100 U F + (A0Q - 1) * p101 U F +
      sumQ ((powerset U).filter (famB U F))
        (fun B => lubellWeight U B * (alphaB U F B * ((A0Q - 1 - gamma U F B) + betaQ * (gamma U F B * (1 - gamma U F B))))) +
      Q.divNat KErrQ np hnp
  let Um := A0Q * p001 U F + (A0Q - 1) * p101 U F +
      sumQ ((powerset U).filter (famB U F))
        (fun B => lubellWeight U B * (gamma U F B * ((A0Q - 1 - alphaB U F B) + betaQ * (alphaB U F B * (1 - alphaB U F B))))) +
      Q.divNat KErrQ np hnp
  -- Nonnegativity of every slack term on the outer dual RHS.
  have ht100 : (0 : Q) ≤ (cStarQ - 1 - lam1Q * A0Q) * p100 U F := Q.mul_nonneg hslacks.2.1 hpnn.2.1
  have ht001 : (0 : Q) ≤ (cStarQ - 1 - lam1Q * A0Q) * p001 U F := Q.mul_nonneg hslacks.2.1 hpnn.2.2.1
  have ht101 : (0 : Q) ≤ (cStarQ - 2 - (2 : Q) * lam1Q * (A0Q - 1)) * p101 U F :=
    Q.le_of_eq (Q.eq_symm (Q.eq_trans (Q.mul_congr hslacks.2.2 (Q.eq_refl _)) (Q.zero_mul _)))
  have htB : (0 : Q) ≤ sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * outerPoly (alphaB U F B) (gamma U F B)) := by
    refine sumQ_nonneg (fun B hBf => ?_)
    have hBp := (List.mem_filter.mp hBf).1
    have hw_nn : (0 : Q) ≤ lubellWeight U B := by
      rw [lubellWeight_eq_mk hBp]; exact (Q.nonneg_iff _).mpr (by change (0 : Int) ≤ 1; omega)
    have ha := alphaB_bounds U F B
    have hg := gamma_bounds U F B
    exact Q.mul_nonneg hw_nn (outer_dual_nonneg ha.1 ha.2 hg.1 hg.2)
  have htUp : (0 : Q) ≤ lam1Q * Up := Q.mul_nonneg hlam1_nn hUplus
  have htUm : (0 : Q) ≤ lam1Q * Um := Q.mul_nonneg hlam1_nn hUminus
  -- Sum of all nonnegative slack terms is ≥ 0, so cStarQ * p000 ≤ cStarQ * p000 + (sum of slacks).
  have hall_nn : (0 : Q) ≤ ((cStarQ - 1 - lam1Q * A0Q) * p100 U F + (cStarQ - 1 - lam1Q * A0Q) * p001 U F) +
      ((cStarQ - 2 - (2 : Q) * lam1Q * (A0Q - 1)) * p101 U F +
        (sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * outerPoly (alphaB U F B) (gamma U F B)) +
          (lam1Q * Up + lam1Q * Um))) := by
    have add_nn : ∀ a b : Q, (0 : Q) ≤ a → (0 : Q) ≤ b → (0 : Q) ≤ a + b := fun a b ha hb =>
      Q.le_congr (Q.add_zero 0) (Q.eq_refl _) (Q.add_le_add ha hb)
    exact add_nn _ _ (add_nn _ _ ht100 ht001) (add_nn _ _ ht101 (add_nn _ _ htB (add_nn _ _ htUp htUm)))
  have hge_p000 : cStarQ * p000 U F ≤
      cStarQ * p000 U F +
      (((cStarQ - 1 - lam1Q * A0Q) * p100 U F + (cStarQ - 1 - lam1Q * A0Q) * p001 U F) +
       ((cStarQ - 2 - (2 : Q) * lam1Q * (A0Q - 1)) * p101 U F +
         (sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * outerPoly (alphaB U F B) (gamma U F B)) +
           (lam1Q * Up + lam1Q * Um)))) :=
    Q.le_congr (Q.add_zero _) (Q.eq_refl _) (Q.add_le_add_left _ hall_nn)
  -- Prove the EXACT outer dual identity:
  -- RHS of hge_p000 ≈ (cStarQ + Q.divNat cErrBandQ np hnp) - lubell U F.
  have hdual_id :
      cStarQ * p000 U F +
      (((cStarQ - 1 - lam1Q * A0Q) * p100 U F + (cStarQ - 1 - lam1Q * A0Q) * p001 U F) +
       ((cStarQ - 2 - (2 : Q) * lam1Q * (A0Q - 1)) * p101 U F +
         (sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * outerPoly (alphaB U F B) (gamma U F B)) +
           (lam1Q * Up + lam1Q * Um)))) ≈
      (cStarQ + Q.divNat cErrBandQ np hnp) - lubell U F := by
    -- Prove by adding lubell U F to LHS and showing it equals cStarQ * 1 + cErrBandQ / np.
    -- Step 1: Expand lam1Q * Up + lam1Q * Um
    let Bu := sumQ ((powerset U).filter (famB U F))
      (fun B => lubellWeight U B * (alphaB U F B * ((A0Q - 1 - gamma U F B) + betaQ * (gamma U F B * (1 - gamma U F B)))))
    let Bd := sumQ ((powerset U).filter (famB U F))
      (fun B => lubellWeight U B * (gamma U F B * ((A0Q - 1 - alphaB U F B) + betaQ * (alphaB U F B * (1 - alphaB U F B)))))
    let Bo := sumQ ((powerset U).filter (famB U F))
      (fun B => lubellWeight U B * outerPoly (alphaB U F B) (gamma U F B))
    let Bf := sumQ ((powerset U).filter (famB U F))
      (fun B => lubellWeight U B * (1 + alphaB U F B + gamma U F B))
    -- B-sum cancellation: Bo + Bf + lam1Q * Bu + lam1Q * Bd ≈ cStarQ * lubell U (famB U F).
    have hB_cancel : Bo + (lam1Q * Bu + lam1Q * Bd) + Bf ≈ cStarQ * lubell U (famB U F) := by
      have h1 : lam1Q * Bu + lam1Q * Bd ≈ sumQ ((powerset U).filter (famB U F)) (fun B =>
          lubellWeight U B * (lam1Q * (alphaB U F B * ((A0Q - 1 - gamma U F B) + betaQ * (gamma U F B * (1 - gamma U F B)))) +
                              lam1Q * (gamma U F B * ((A0Q - 1 - alphaB U F B) + betaQ * (alphaB U F B * (1 - alphaB U F B)))))) := by
        have p1 := Q.eq_symm (sumQ_mul_left ((powerset U).filter (famB U F)) lam1Q
          (fun B => lubellWeight U B * (alphaB U F B * ((A0Q - 1 - gamma U F B) + betaQ * (gamma U F B * (1 - gamma U F B))))))
        have p2 := Q.eq_symm (sumQ_mul_left ((powerset U).filter (famB U F)) lam1Q
          (fun B => lubellWeight U B * (gamma U F B * ((A0Q - 1 - alphaB U F B) + betaQ * (alphaB U F B * (1 - alphaB U F B))))))
        refine Q.eq_trans (Q.add_congr p1 p2) (Q.eq_trans (Q.eq_symm (sumQ_add _ _ _)) (sumQ_congr (fun B _ => ?_)))
        have sw : ∀ x y z : Q, x * (y * z) ≈ y * (x * z) := fun x y z =>
          Q.eq_trans (Q.eq_symm (Q.mul_assoc x y z)) (Q.eq_trans (Q.mul_congr (Q.mul_comm x y) (Q.eq_refl z)) (Q.mul_assoc y x z))
        exact Q.eq_trans (Q.add_congr (sw _ _ _) (sw _ _ _)) (Q.eq_symm (Q.mul_add (lubellWeight U B) _ _))
      have h2 : Bo + (lam1Q * Bu + lam1Q * Bd) + Bf ≈
          sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * cStarQ) := by
        have s1 : Bo + (lam1Q * Bu + lam1Q * Bd) + Bf ≈
            sumQ ((powerset U).filter (famB U F)) (fun B =>
              (lubellWeight U B * outerPoly (alphaB U F B) (gamma U F B) +
               lubellWeight U B * (lam1Q * (alphaB U F B * ((A0Q - 1 - gamma U F B) + betaQ * (gamma U F B * (1 - gamma U F B)))) +
                                   lam1Q * (gamma U F B * ((A0Q - 1 - alphaB U F B) + betaQ * (alphaB U F B * (1 - alphaB U F B)))))) +
              lubellWeight U B * (1 + alphaB U F B + gamma U F B)) :=
          Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_refl Bo) h1) (Q.eq_symm (sumQ_add _ _ _))) (Q.eq_refl Bf))
            (Q.eq_symm (sumQ_add _ _ _))
        refine Q.eq_trans s1 (sumQ_congr (fun B _ => ?_))
        let w := lubellWeight U B
        let a := alphaB U F B
        let g := gamma U F B
        let tU := lam1Q * (a * ((A0Q - 1 - g) + betaQ * (g * (1 - g))))
        let tD := lam1Q * (g * ((A0Q - 1 - a) + betaQ * (a * (1 - a))))
        -- outerPoly a g = (cStarQ - (1 + a + g)) - lam1Q * (up + dn).
        have hop : (outerPoly a g + (tU + tD)) + (1 + a + g) ≈ cStarQ := by
          unfold outerPoly
          have hdist : lam1Q * (a * ((A0Q - 1 - g) + betaQ * (g * (1 - g))) + g * ((A0Q - 1 - a) + betaQ * (a * (1 - a)))) ≈ tU + tD :=
            Q.mul_add lam1Q _ _
          have h1 : ((cStarQ - (1 + a + g)) - lam1Q * (a * ((A0Q - 1 - g) + betaQ * (g * (1 - g))) + g * ((A0Q - 1 - a) + betaQ * (a * (1 - a))))) + (tU + tD) ≈
              cStarQ - (1 + a + g) :=
            Q.eq_trans (Q.add_congr (Q.sub_congr (Q.eq_refl _) hdist) (Q.eq_refl _)) (Q.sub_add_cancel (cStarQ - (1 + a + g)) (tU + tD))
          exact Q.eq_trans (Q.add_congr h1 (Q.eq_refl _)) (Q.sub_add_cancel cStarQ (1 + a + g))
        exact Q.eq_trans (Q.add_congr (Q.eq_symm (Q.mul_add w _ _)) (Q.eq_refl _))
          (Q.eq_trans (Q.eq_symm (Q.mul_add w _ _)) (Q.mul_congr (Q.eq_refl w) hop))
      have h3 : sumQ ((powerset U).filter (famB U F)) (fun B => lubellWeight U B * cStarQ) ≈ cStarQ * lubell U (famB U F) :=
        Q.eq_trans (sumQ_mul_right _ _ cStarQ) (Q.mul_comm _ cStarQ)
      exact Q.eq_trans h2 h3
    -- Step 2: Error term: lam1Q * (K/np) + lam1Q * (K/np) ≈ cErrBandQ / np.
    have herr_eq : lam1Q * Q.divNat KErrQ np hnp + lam1Q * Q.divNat KErrQ np hnp ≈ Q.divNat cErrBandQ np hnp := by
      have h1 : lam1Q * Q.divNat KErrQ np hnp + lam1Q * Q.divNat KErrQ np hnp ≈
          ((2 : Q) * lam1Q * KErrQ) * Q.mk' 1 np hnp := by
        have m1 := Q.eq_trans (Q.mul_congr (Q.eq_refl lam1Q) (Q.divNat_eq_mul_inv KErrQ np hnp))
          (Q.eq_symm (Q.mul_assoc lam1Q KErrQ (Q.mk' 1 np hnp)))
        have s2 : lam1Q * KErrQ + lam1Q * KErrQ ≈ (2 : Q) * lam1Q * KErrQ := by decide
        exact Q.eq_trans (Q.add_congr m1 m1) (Q.eq_trans (Q.eq_symm (Q.add_mul _ _ _)) (Q.mul_congr s2 (Q.eq_refl _)))
      exact Q.eq_trans h1 (Q.eq_trans (Q.mul_congr (Q.eq_symm cErrBandQ_eq) (Q.eq_refl _)) (Q.eq_symm (Q.divNat_eq_mul_inv cErrBandQ np hnp)))
    -- Step 3: Scalar atom cancellations.
    have hc100 : (cStarQ - 1 - lam1Q * A0Q) * p100 U F + lam1Q * (A0Q * p100 U F) + p100 U F ≈ cStarQ * p100 U F := by
      have s1 : lam1Q * (A0Q * p100 U F) ≈ (lam1Q * A0Q) * p100 U F := Q.eq_symm (Q.mul_assoc lam1Q A0Q _)
      have s2 : (cStarQ - 1 - lam1Q * A0Q) * p100 U F + (lam1Q * A0Q) * p100 U F ≈ (cStarQ - 1) * p100 U F :=
        Q.eq_trans (Q.eq_symm (Q.add_mul _ _ _)) (Q.mul_congr (Q.sub_add_cancel (cStarQ - 1) (lam1Q * A0Q)) (Q.eq_refl _))
      have s3 : (cStarQ - 1) * p100 U F + p100 U F ≈ cStarQ * p100 U F :=
        Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.one_mul _)))
          (Q.eq_trans (Q.eq_symm (Q.add_mul (cStarQ - 1) 1 _)) (Q.mul_congr (Q.sub_add_cancel cStarQ 1) (Q.eq_refl _)))
      exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_refl _) s1) s2) (Q.eq_refl _)) s3
    have hc001 : (cStarQ - 1 - lam1Q * A0Q) * p001 U F + lam1Q * (A0Q * p001 U F) + p001 U F ≈ cStarQ * p001 U F := by
      have s1 : lam1Q * (A0Q * p001 U F) ≈ (lam1Q * A0Q) * p001 U F := Q.eq_symm (Q.mul_assoc lam1Q A0Q _)
      have s2 : (cStarQ - 1 - lam1Q * A0Q) * p001 U F + (lam1Q * A0Q) * p001 U F ≈ (cStarQ - 1) * p001 U F :=
        Q.eq_trans (Q.eq_symm (Q.add_mul _ _ _)) (Q.mul_congr (Q.sub_add_cancel (cStarQ - 1) (lam1Q * A0Q)) (Q.eq_refl _))
      have s3 : (cStarQ - 1) * p001 U F + p001 U F ≈ cStarQ * p001 U F :=
        Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.one_mul _)))
          (Q.eq_trans (Q.eq_symm (Q.add_mul (cStarQ - 1) 1 _)) (Q.mul_congr (Q.sub_add_cancel cStarQ 1) (Q.eq_refl _)))
      exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_refl _) s1) s2) (Q.eq_refl _)) s3
    have hc101 : (cStarQ - 2 - (2 : Q) * lam1Q * (A0Q - 1)) * p101 U F +
        (lam1Q * ((A0Q - 1) * p101 U F) + lam1Q * ((A0Q - 1) * p101 U F)) + (2 : Q) * p101 U F ≈ cStarQ * p101 U F := by
      have h2l : lam1Q * (A0Q - 1) + lam1Q * (A0Q - 1) ≈ (2 : Q) * lam1Q * (A0Q - 1) := by decide
      have s1 : lam1Q * ((A0Q - 1) * p101 U F) + lam1Q * ((A0Q - 1) * p101 U F) ≈ ((2 : Q) * lam1Q * (A0Q - 1)) * p101 U F :=
        Q.eq_trans (Q.add_congr (Q.eq_symm (Q.mul_assoc lam1Q (A0Q - 1) _)) (Q.eq_symm (Q.mul_assoc lam1Q (A0Q - 1) _)))
          (Q.eq_trans (Q.eq_symm (Q.add_mul _ _ _)) (Q.mul_congr h2l (Q.eq_refl _)))
      have s2 : (cStarQ - 2 - (2 : Q) * lam1Q * (A0Q - 1)) * p101 U F + ((2 : Q) * lam1Q * (A0Q - 1)) * p101 U F ≈
          (cStarQ - 2) * p101 U F :=
        Q.eq_trans (Q.eq_symm (Q.add_mul _ _ _)) (Q.mul_congr (Q.sub_add_cancel (cStarQ - 2) _) (Q.eq_refl _))
      have s3 : (cStarQ - 2) * p101 U F + (2 : Q) * p101 U F ≈ cStarQ * p101 U F :=
        Q.eq_trans (Q.eq_symm (Q.add_mul (cStarQ - 2) 2 _)) (Q.mul_congr (Q.sub_add_cancel cStarQ 2) (Q.eq_refl _))
      exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_refl _) s1) s2) (Q.eq_refl _)) s3
    -- Step 4: Expand lam1Q * Up and lam1Q * Um into 4 additive pieces each.
    have hUp_exp : lam1Q * Up ≈ ((lam1Q * (A0Q * p100 U F) + lam1Q * ((A0Q - 1) * p101 U F)) + lam1Q * Bu) + lam1Q * Q.divNat KErrQ np hnp :=
      Q.eq_trans (Q.mul_add lam1Q _ _) (Q.add_congr (Q.eq_trans (Q.mul_add lam1Q _ _) (Q.add_congr (Q.mul_add lam1Q _ _) (Q.eq_refl _))) (Q.eq_refl _))
    have hUm_exp : lam1Q * Um ≈ ((lam1Q * (A0Q * p001 U F) + lam1Q * ((A0Q - 1) * p101 U F)) + lam1Q * Bd) + lam1Q * Q.divNat KErrQ np hnp :=
      Q.eq_trans (Q.mul_add lam1Q _ _) (Q.add_congr (Q.eq_trans (Q.mul_add lam1Q _ _) (Q.add_congr (Q.mul_add lam1Q _ _) (Q.eq_refl _))) (Q.eq_refl _))
    -- Step 5: Pure additive rearrangement combining all 16 terms into:
    -- (cStarQ * p000 + cStarQ * p100 + cStarQ * p001 + cStarQ * p101 + cStarQ * lubell B) + cErrBandQ / np.
    have hrearr16 : ∀ (z0 z100 z001 z101 bo u1 u2 ub ue m1 m2 mb me f1 f2 f3 fb : Q),
        (z0 + ((z100 + z001) + (z101 + (bo + ((((u1 + u2) + ub) + ue) + (((m1 + m2) + mb) + me)))))) + (((f1 + f2) + f3) + fb) ≈
        ((((z0 + (z100 + u1 + f1)) + (z001 + m1 + f2)) + (z101 + (u2 + m2) + f3)) + (bo + (ub + mb) + fb)) + (ue + me) := by
      intro z0 z100 z001 z101 bo u1 u2 ub ue m1 m2 mb me f1 f2 f3 fb
      have swap4 : ∀ a b c d : Q, (a + b) + (c + d) ≈ (a + c) + (b + d) := fun a b c d =>
        Q.eq_trans (Q.add_assoc a b (c + d))
          (Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.eq_symm (Q.add_assoc b c d)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.add_congr (Q.add_comm b c) (Q.eq_refl d)))
          (Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.add_assoc c b d))
            (Q.eq_symm (Q.add_assoc a c (b + d))))))
      -- Combine u and m first:
      have hUM : (((u1 + u2) + ub) + ue) + (((m1 + m2) + mb) + me) ≈
          (((u1 + m1) + (u2 + m2)) + (ub + mb)) + (ue + me) :=
        Q.eq_trans (swap4 ((u1 + u2) + ub) ue ((m1 + m2) + mb) me)
          (Q.add_congr (Q.eq_trans (swap4 (u1 + u2) ub (m1 + m2) mb) (Q.add_congr (swap4 u1 u2 m1 m2) (Q.eq_refl _))) (Q.eq_refl _))
      -- Combine bo with (ub + mb) and pull (ue + me) to the right:
      have hB1 : bo + ((((u1 + m1) + (u2 + m2)) + (ub + mb)) + (ue + me)) ≈
          (((u1 + m1) + (u2 + m2)) + (bo + (ub + mb))) + (ue + me) :=
        Q.eq_trans (Q.eq_symm (Q.add_assoc bo _ (ue + me)))
          (Q.add_congr (Q.eq_trans (Q.add_comm bo _) (Q.eq_trans (Q.add_assoc _ (ub + mb) bo)
            (Q.add_congr (Q.eq_refl _) (Q.add_comm (ub + mb) bo)))) (Q.eq_refl _))
      -- Combine z101 with (u2 + m2):
      have hB2 : z101 + ((((u1 + m1) + (u2 + m2)) + (bo + (ub + mb))) + (ue + me)) ≈
          (((u1 + m1) + (z101 + (u2 + m2))) + (bo + (ub + mb))) + (ue + me) :=
        Q.eq_trans (Q.eq_symm (Q.add_assoc z101 _ (ue + me)))
          (Q.add_congr (Q.eq_trans (Q.eq_symm (Q.add_assoc z101 _ (bo + (ub + mb))))
            (Q.add_congr (Q.eq_trans (Q.add_comm z101 _) (Q.eq_trans (Q.add_assoc (u1 + m1) (u2 + m2) z101)
              (Q.add_congr (Q.eq_refl _) (Q.add_comm (u2 + m2) z101)))) (Q.eq_refl _))) (Q.eq_refl _))
      -- Combine (z100 + z001) with (u1 + m1):
      have hB3 : (z100 + z001) + ((((u1 + m1) + (z101 + (u2 + m2))) + (bo + (ub + mb))) + (ue + me)) ≈
          ((((z100 + u1) + (z001 + m1)) + (z101 + (u2 + m2))) + (bo + (ub + mb))) + (ue + me) :=
        Q.eq_trans (Q.eq_symm (Q.add_assoc (z100 + z001) _ (ue + me)))
          (Q.add_congr (Q.eq_trans (Q.eq_symm (Q.add_assoc (z100 + z001) _ (bo + (ub + mb))))
            (Q.add_congr (Q.eq_trans (Q.eq_symm (Q.add_assoc (z100 + z001) (u1 + m1) _))
              (Q.add_congr (swap4 z100 z001 u1 m1) (Q.eq_refl _))) (Q.eq_refl _))) (Q.eq_refl _))
      -- Combine z0:
      have hB4 : z0 + (((((z100 + u1) + (z001 + m1)) + (z101 + (u2 + m2))) + (bo + (ub + mb))) + (ue + me)) ≈
          (((((z0 + (z100 + u1)) + (z001 + m1)) + (z101 + (u2 + m2))) + (bo + (ub + mb))) + (ue + me)) :=
        Q.eq_trans (Q.eq_symm (Q.add_assoc z0 _ (ue + me)))
          (Q.add_congr (Q.eq_trans (Q.eq_symm (Q.add_assoc z0 _ (bo + (ub + mb))))
            (Q.add_congr (Q.eq_trans (Q.eq_symm (Q.add_assoc z0 _ (z101 + (u2 + m2))))
              (Q.add_congr (Q.eq_symm (Q.add_assoc z0 (z100 + u1) (z001 + m1))) (Q.eq_refl _))) (Q.eq_refl _))) (Q.eq_refl _))
      -- Now pair with (((f1 + f2) + f3) + fb) and move (ue + me) to the far right:
      have hF_pair : (((((z0 + (z100 + u1)) + (z001 + m1)) + (z101 + (u2 + m2))) + (bo + (ub + mb))) + (ue + me)) +
          (((f1 + f2) + f3) + fb) ≈
          ((((z0 + (z100 + u1 + f1)) + (z001 + m1 + f2)) + (z101 + (u2 + m2) + f3)) + (bo + (ub + mb) + fb)) + (ue + me) := by
        have p1 : (((((z0 + (z100 + u1)) + (z001 + m1)) + (z101 + (u2 + m2))) + (bo + (ub + mb))) + (ue + me)) +
            (((f1 + f2) + f3) + fb) ≈
            (((((z0 + (z100 + u1)) + (z001 + m1)) + (z101 + (u2 + m2))) + (bo + (ub + mb))) + (((f1 + f2) + f3) + fb)) + (ue + me) :=
          Q.eq_trans (Q.add_assoc _ (ue + me) _)
            (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm (ue + me) _)) (Q.eq_symm (Q.add_assoc _ _ (ue + me))))
        have p2 := swap4 (((z0 + (z100 + u1)) + (z001 + m1)) + (z101 + (u2 + m2))) (bo + (ub + mb)) ((f1 + f2) + f3) fb
        have p3 := swap4 ((z0 + (z100 + u1)) + (z001 + m1)) (z101 + (u2 + m2)) (f1 + f2) f3
        have p4 := swap4 (z0 + (z100 + u1)) (z001 + m1) f1 f2
        have p5 := Q.add_assoc z0 (z100 + u1) f1
        exact Q.eq_trans p1 (Q.add_congr (Q.eq_trans p2 (Q.add_congr (Q.eq_trans p3 (Q.add_congr (Q.eq_trans p4 (Q.add_congr p5 (Q.eq_refl _))) (Q.eq_refl _))) (Q.eq_refl _))) (Q.eq_refl _))
      exact Q.eq_trans (Q.add_congr (Q.add_congr (Q.eq_refl z0)
        (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.eq_trans (Q.add_congr (Q.eq_refl z101)
          (Q.eq_trans (Q.add_congr (Q.eq_refl bo) hUM) hB1)) hB2)) hB3)) (Q.eq_refl _))
        (Q.eq_trans (Q.add_congr hB4 (Q.eq_refl _)) hF_pair)
    have hadd_L :
        (cStarQ * p000 U F +
         (((cStarQ - 1 - lam1Q * A0Q) * p100 U F + (cStarQ - 1 - lam1Q * A0Q) * p001 U F) +
          ((cStarQ - 2 - (2 : Q) * lam1Q * (A0Q - 1)) * p101 U F +
            (Bo + (lam1Q * Up + lam1Q * Um))))) + lubell U F ≈
        cStarQ + Q.divNat cErrBandQ np hnp := by
      have s1 := Q.add_congr (Q.add_congr (Q.eq_refl (cStarQ * p000 U F))
        (Q.add_congr (Q.eq_refl ((cStarQ - 1 - lam1Q * A0Q) * p100 U F + (cStarQ - 1 - lam1Q * A0Q) * p001 U F))
          (Q.add_congr (Q.eq_refl ((cStarQ - 2 - (2 : Q) * lam1Q * (A0Q - 1)) * p101 U F))
            (Q.add_congr (Q.eq_refl Bo) (Q.add_congr hUp_exp hUm_exp))))) hatoms.2.2.2
      have s2 := hrearr16 (cStarQ * p000 U F) ((cStarQ - 1 - lam1Q * A0Q) * p100 U F) ((cStarQ - 1 - lam1Q * A0Q) * p001 U F)
        ((cStarQ - 2 - (2 : Q) * lam1Q * (A0Q - 1)) * p101 U F) Bo
        (lam1Q * (A0Q * p100 U F)) (lam1Q * ((A0Q - 1) * p101 U F)) (lam1Q * Bu) (lam1Q * Q.divNat KErrQ np hnp)
        (lam1Q * (A0Q * p001 U F)) (lam1Q * ((A0Q - 1) * p101 U F)) (lam1Q * Bd) (lam1Q * Q.divNat KErrQ np hnp)
        (p100 U F) (p001 U F) ((2 : Q) * p101 U F) Bf
      have s3 : ((((cStarQ * p000 U F + cStarQ * p100 U F) + cStarQ * p001 U F) + cStarQ * p101 U F) + cStarQ * lubell U (famB U F)) ≈ cStarQ :=
        Q.eq_trans
          (Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr
            (Q.eq_symm (Q.mul_add cStarQ (p000 U F) (p100 U F))) (Q.eq_refl _)) (Q.eq_symm (Q.mul_add cStarQ _ (p001 U F)))) (Q.eq_refl _))
            (Q.eq_symm (Q.mul_add cStarQ _ (p101 U F)))) (Q.eq_refl _)) (Q.eq_symm (Q.mul_add cStarQ _ (lubell U (famB U F)))))
          (Q.eq_trans (Q.mul_congr (Q.eq_refl cStarQ) hatoms.1) (Q.mul_one cStarQ))
      exact Q.eq_trans s1 (Q.eq_trans s2
        (Q.add_congr (Q.eq_trans (Q.add_congr (Q.add_congr (Q.add_congr (Q.add_congr (Q.eq_refl _) hc100) hc001) hc101) hB_cancel) s3) herr_eq))
    exact Q.eq_trans (Q.eq_symm (Q.add_sub_cancel _ (lubell U F))) (Q.sub_congr hadd_L (Q.eq_refl (lubell U F)))
  exact Q.le_congr (Q.eq_refl _) hdual_id hge_p000

/-- **MAIN THEOREM 1A (Band-Restricted All-Layer Lubell Bound):**
    For EVERY finite ground set `U` (`U.Nodup`), EVERY `np ≥ 1`, and EVERY `Q₂`-free family `F`
    on `U` supported on layers `np ≤ |S| ≤ |U| - np`:
    `lubell U F ≤ 8765765483 / 4000000000 + 67403 / (15625 * np)`. -/
theorem alllayer_q2_free_lubell_band_bound {U : List Nat} (hU : U.Nodup) {np : Nat} (hnp : 0 < np)
    {F : List Nat → Bool} (hQ2 : IsQ2Free U F)
    (hband : ∀ S, S ∈ powerset U → F S = true → np ≤ S.length ∧ S.length ≤ U.length - np) :
    lubell U F ≤ cStarQ + Q.divNat cErrBandQ np hnp := by
  let famIso : List Nat → Bool := fun S => F S && !(hasStrictSub U F S) && !(hasStrictSup U F S)
  let famNI : List Nat → Bool := fun S => F S && (hasStrictSub U F S || hasStrictSup U F S)
  -- Step 1: lubell U F ≈ lubell U famNI + lubell U famIso
  have hlub_split : lubell U F ≈ lubell U famNI + lubell U famIso := by
    unfold lubell
    have h1 := Q.eq_symm (sumQ_filter_add ((powerset U).filter F) (fun S => hasStrictSub U F S || hasStrictSup U F S) (fun S => lubellWeight U S))
    have hf1 : ((powerset U).filter F).filter (fun S => hasStrictSub U F S || hasStrictSup U F S) = (powerset U).filter famNI := by
      rw [List.filter_filter]; congr 1; funext S; simp [famNI, Bool.and_comm]
    have hf2 : ((powerset U).filter F).filter (fun S => !(hasStrictSub U F S || hasStrictSup U F S)) = (powerset U).filter famIso := by
      rw [List.filter_filter]; congr 1; funext S; dsimp only [famIso]
      cases F S <;> cases hasStrictSub U F S <;> cases hasStrictSup U F S <;> rfl
    rw [hf1, hf2] at h1; exact h1
  -- Step 2: famNI is Q₂-free, satisfies hband, and has NoIsolated U famNI.
  have hNI_Q2 : IsQ2Free U famNI := by
    intro A hA B1 hB1 B2 hB2 C hC h1 h2 h3 h4 hst1 hst2 hst3 hst4
    simp only [famNI, Bool.and_eq_true] at h1 h2 h3 h4
    exact hQ2 A hA B1 hB1 B2 hB2 C hC h1.1 h2.1 h3.1 h4.1 hst1 hst2 hst3 hst4
  have hNI_band : ∀ S, S ∈ powerset U → famNI S = true → np ≤ S.length ∧ S.length ≤ U.length - np := by
    intro S hS hNI; simp only [famNI, Bool.and_eq_true] at hNI; exact hband S hS hNI.1
  have hNI_noIso : NoIsolated U famNI := by
    intro S hSp hNI
    simp only [famNI, Bool.and_eq_true, Bool.or_eq_true] at hNI
    rcases hNI.2 with hsub | hsup
    · left
      rcases List.any_eq_true.mp hsub with ⟨T, hTf, hstTS⟩
      rcases List.mem_filter.mp hTf with ⟨hTp, hFT⟩
      have hsupT : hasStrictSup U F T = true :=
        List.any_eq_true.mpr ⟨S, List.mem_filter.mpr ⟨hSp, hNI.1⟩, hstTS⟩
      exact List.any_eq_true.mpr ⟨T, List.mem_filter.mpr ⟨hTp, by simp [famNI, hFT, hsupT]⟩, hstTS⟩
    · right
      rcases List.any_eq_true.mp hsup with ⟨T, hTf, hstST⟩
      rcases List.mem_filter.mp hTf with ⟨hTp, hFT⟩
      have hsubT : hasStrictSub U F T = true :=
        List.any_eq_true.mpr ⟨S, List.mem_filter.mpr ⟨hSp, hNI.1⟩, hstST⟩
      exact List.any_eq_true.mpr ⟨T, List.mem_filter.mpr ⟨hTp, by simp [famNI, hFT, hsubT]⟩, hstST⟩
  -- Step 3: famIso is an antichain, and every chain hitting famIso avoids famA/famB/famC of famNI.
  have hIso_anti : IsAntichain U famIso := by
    intro S hS T hT hIS hIT hsub
    by_cases hEq : S = T
    · exact hEq
    · exfalso
      simp only [famIso, Bool.and_eq_true, Bool.not_eq_true'] at hIS hIT
      have hst := (strict_sub_iff hU hS hT).mpr ⟨(subsetB_eq_true S T).mp hsub, hEq⟩
      have ht : hasStrictSup U F S = true := List.any_eq_true.mpr ⟨T, List.mem_filter.mpr ⟨hT, hIT.1.1⟩, hst⟩
      rw [ht] at hIS; exact Bool.noConfusion hIS.2
  have hIso_le_p000 : lubell U famIso ≤ p000 U famNI := by
    have hhit_le : ∀ π, π ∈ perms U →
        (if hitsChain U famIso π then (1 : Q) else 0) ≤
        (if !(hitsChain U (famA U famNI) π) && !(hitsChain U (famB U famNI) π) && !(hitsChain U (famC U famNI) π) then (1 : Q) else 0) := by
      intro π hπ
      cases hi : hitsChain U famIso π with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> decide
      | true =>
        -- If π hits some S ∈ famIso, then π CANNOT hit any T ∈ famNI.
        have hno_NI : ∀ (M : List Nat → Bool), (∀ T, M T = true → famNI T = true) → hitsChain U M π = false := by
          intro M hM
          cases hm : hitsChain U M π with
          | false => rfl
          | true =>
            exfalso
            rcases List.any_eq_true.mp hi with ⟨S, hSf, honS⟩
            rcases List.mem_filter.mp hSf with ⟨hSp, hIS⟩
            rcases List.any_eq_true.mp hm with ⟨T, hTf, honT⟩
            rcases List.mem_filter.mp hTf with ⟨hTp, hMT⟩
            have hNIT := hM T hMT
            simp only [famIso, Bool.and_eq_true, Bool.not_eq_true'] at hIS
            simp only [famNI, Bool.and_eq_true, Bool.or_eq_true] at hNIT
            have hSneT : S ≠ T := by
              intro heq; subst heq
              rcases hNIT.2 with h1 | h2
              · rw [h1] at hIS; exact Bool.noConfusion hIS.1.2
              · rw [h2] at hIS; exact Bool.noConfusion hIS.2
            rcases onChain_comparable hU hπ hSp hTp honS honT with hsub | hsub
            · have hst := (strict_sub_iff hU hSp hTp).mpr ⟨hsub, hSneT⟩
              have ht : hasStrictSup U F S = true := List.any_eq_true.mpr ⟨T, List.mem_filter.mpr ⟨hTp, hNIT.1⟩, hst⟩
              rw [ht] at hIS; exact Bool.noConfusion hIS.2
            · have hst := (strict_sub_iff hU hTp hSp).mpr ⟨hsub, fun h => hSneT h.symm⟩
              have ht : hasStrictSub U F S = true := List.any_eq_true.mpr ⟨T, List.mem_filter.mpr ⟨hTp, hNIT.1⟩, hst⟩
              rw [ht] at hIS; exact Bool.noConfusion hIS.1.2
        have hA0 := hno_NI (famA U famNI) (fun T h => by simp only [famA, Bool.and_eq_true] at h; exact h.1)
        have hB0 := hno_NI (famB U famNI) (fun T h => by simp only [famB, Bool.and_eq_true] at h; exact h.1.1)
        have hC0 := hno_NI (famC U famNI) (fun T h => by simp only [famC, Bool.and_eq_true] at h; exact h.1.1)
        simp only [hA0, hB0, hC0, Bool.not_false, Bool.and_self, ↓reduceIte]
        exact Q.le_refl 1
    exact Q.le_congr (Q.eq_symm (lubell_antichain_eq_hits hU hIso_anti)) (Q.eq_refl _)
      (Q.divNat_le_divNat _ (fact_pos U.length) (sumQ_le_sumQ hhit_le))
  -- Step 4: Combine alllayer_q2_free_lubell_noIso with lubell famIso ≤ p000 ≤ cStarQ * p000.
  have hmain := alllayer_q2_free_lubell_noIso hU hnp hNI_Q2 hNI_noIso hNI_band
  have hp000_nn : (0 : Q) ≤ p000 U famNI := (p_atom_nonneg U famNI).1
  have hc1 : (1 : Q) ≤ cStarQ := by decide
  have hle_cStar : lubell U famIso ≤ cStarQ * p000 U famNI :=
    Q.le_trans hIso_le_p000 (Q.le_congr (Q.one_mul _) (Q.eq_refl _) (Q.mul_le_mul_of_nonneg_right hp000_nn hc1))
  have hstep := Q.add_le_add_left (lubell U famNI) (Q.le_trans hle_cStar hmain)
  have hR : lubell U famNI + ((cStarQ + Q.divNat cErrBandQ np hnp) - lubell U famNI) ≈ cStarQ + Q.divNat cErrBandQ np hnp :=
    Q.eq_trans (Q.add_comm _ _) (Q.sub_add_cancel _ _)
  exact Q.le_congr (Q.eq_symm hlub_split) hR hstep

/-! ## Unrestricted All-Layer Cardinality Bound (Theorem 1B) & GMT Comparison Corollary -/

/-- Exact count of subsets in `powerset U` of size `< m`: `sumChoose U.length m`. -/
theorem count_powerset_lt {U : List Nat} (_hU : U.Nodup) (m : Nat) :
    ((powerset U).filter (fun S => decide (S.length < m))).length = sumChoose U.length m := by
  induction m with
  | zero =>
    have hf : (powerset U).filter (fun S => decide (S.length < 0)) = [] := by
      rw [filter_eq_nil_iff']; intro S _; simp
    rw [hf]; rfl
  | succ m ih =>
    rw [sumChoose_succ, ← ih]
    -- Partition {S ∈ powerset U : |S| < m + 1} into {S : |S| < m} and {S : |S| = m}.
    have hsplit : ((powerset U).filter (fun S => decide (S.length < m + 1))).length =
        ((powerset U).filter (fun S => decide (S.length < m))).length +
        ((powerset U).filter (fun S => S.length == m)).length := by
      have hgen : ∀ (L : List (List Nat)),
          (L.filter (fun S => decide (S.length < m + 1))).length =
          (L.filter (fun S => decide (S.length < m))).length +
          (L.filter (fun S => S.length == m)).length := by
        intro L; induction L with
        | nil => rfl
        | cons S Ls ihL =>
          by_cases hlt : S.length < m
          · have h1 : S.length < m + 1 := by omega
            have h2 : (S.length == m) = false := beq_false_of_ne (by omega)
            simp only [List.filter_cons, h1, hlt, h2, decide_true, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
          · by_cases heq : S.length = m
            · have h1 : S.length < m + 1 := by omega
              have h2 : (S.length == m) = true := beq_iff_eq.mpr heq
              simp only [List.filter_cons, h1, hlt, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
            · have h1 : ¬(S.length < m + 1) := by omega
              have h2 : (S.length == m) = false := beq_false_of_ne heq
              simp only [List.filter_cons, h1, hlt, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ihL
      exact hgen (powerset U)
    rw [hsplit, count_powerset_size U m]

/-- **MAIN THEOREM 1B (UNRESTRICTED All-Layer Diamond-Free Cardinality Bound):**
    For EVERY finite `n ≥ 1` and EVERY weak-`Q₂`-free (diamond-free) family `F ⊆ 2^{[n]}`
    across ALL layers `0 ≤ |S| ≤ n` (ZERO layer restriction):
    `|F| ≤ (8765765483 / 4000000000 + 46 / n) * choose n (n / 2)`. -/
theorem alllayer_q2_free_card_bound {n : Nat} (hn : 0 < n) {F : List Nat → Bool}
    (hQ2 : IsQ2Free (List.range n) F) :
    Q.ofNat ((powerset (List.range n)).filter F).length ≤
    (cStarQ + Q.mk' 46 n hn) * Q.ofNat (choose n (n / 2)) := by
  let U := List.range n
  have hU : U.Nodup := nodup_range' n
  have hUlen : U.length = n := List.length_range
  by_cases h12 : 12 ≤ n
  · -- Large n (n ≥ 12): set np = n / 4, split F into middle band [np, n - np] + low/high tails.
    let np := n / 4
    have hnp : 0 < np := by omega
    let F_mid : List Nat → Bool := fun S => F S && decide (np ≤ S.length) && decide (S.length ≤ n - np)
    let F_low : List Nat → Bool := fun S => F S && decide (S.length < np)
    let F_high : List Nat → Bool := fun S => F S && decide (n - np < S.length)
    -- Cardinality split: |F| ≤ |F_mid| + |F_low| + |F_high|
    have hcard_split : ((powerset U).filter F).length ≤
        ((powerset U).filter F_mid).length + ((powerset U).filter F_low).length + ((powerset U).filter F_high).length := by
      have hgen : ∀ (L : List (List Nat)),
          (L.filter F).length ≤ (L.filter F_mid).length + (L.filter F_low).length + (L.filter F_high).length := by
        intro L; induction L with
        | nil => simp
        | cons S Ls ihL =>
          cases hFS : F S with
          | false => simp [F_mid, F_low, F_high, hFS]; exact ihL
          | true =>
            by_cases hlt : S.length < np
            · have h1 : ¬(np ≤ S.length) := by omega
              have h2 : ¬(n - np < S.length) := by omega
              simp only [List.filter_cons, hFS, F_mid, F_low, F_high, hlt, h1, h2, decide_true, decide_false,
                Bool.and_false, Bool.false_and, Bool.and_true, ↓reduceIte, Bool.false_eq_true, List.length_cons] at ihL ⊢
              omega
            · by_cases hgt : n - np < S.length
              · have h1 : ¬(S.length ≤ n - np) := by omega
                simp only [List.filter_cons, hFS, F_mid, F_low, F_high, hlt, hgt, h1, decide_true, decide_false,
                  Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true, List.length_cons] at ihL ⊢
                omega
              · have h1 : np ≤ S.length := by omega
                have h2 : S.length ≤ n - np := by omega
                simp only [List.filter_cons, hFS, F_mid, F_low, F_high, hlt, hgt, h1, h2, decide_true, decide_false,
                  Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true, List.length_cons] at ihL ⊢
                omega
      exact hgen (powerset U)
    -- Bound 1: Middle band via Theorem 1A + Sperner bridge (`card_le_lubell_mul_mid`).
    have hmid_Q2 : IsQ2Free U F_mid := by
      intro A hA B1 hB1 B2 hB2 C hC h1 h2 h3 h4 hst1 hst2 hst3 hst4
      simp only [F_mid, Bool.and_eq_true] at h1 h2 h3 h4
      exact hQ2 A hA B1 hB1 B2 hB2 C hC h1.1.1 h2.1.1 h3.1.1 h4.1.1 hst1 hst2 hst3 hst4
    have hmid_band : ∀ S, S ∈ powerset U → F_mid S = true → np ≤ S.length ∧ S.length ≤ U.length - np := by
      intro S _ hM
      simp only [F_mid, Bool.and_eq_true, decide_eq_true_eq] at hM
      rw [hUlen]; exact ⟨hM.1.2, hM.2⟩
    have hlub_mid := alllayer_q2_free_lubell_band_bound hU hnp hmid_Q2 hmid_band
    have hcard_mid : Q.ofNat ((powerset U).filter F_mid).length ≤
        (cStarQ + Q.divNat cErrBandQ np hnp) * Q.ofNat (choose n (n / 2)) := by
      have h1 := card_le_lubell_mul_mid (U := U) F_mid
      rw [hUlen] at h1
      exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_right (Q.ofNat_nonneg _) hlub_mid)
    -- Bound 2: Low tail ≤ sumChoose n np
    have hlow_le : ((powerset U).filter F_low).length ≤ sumChoose n np := by
      have h1 : ((powerset U).filter F_low).length ≤ ((powerset U).filter (fun S => decide (S.length < np))).length := by
        have hgen : ∀ (L : List (List Nat)), (L.filter F_low).length ≤ (L.filter (fun S => decide (S.length < np))).length := by
          intro L; induction L with
          | nil => simp
          | cons S Ls ihL =>
            simp only [List.filter_cons, F_low] at ihL ⊢
            cases F S <;> cases decide (S.length < np) <;> simp <;> omega
        exact hgen (powerset U)
      rw [count_powerset_lt hU np, hUlen] at h1; exact h1
    -- Bound 3: High tail ≤ sumChoose n np via complU bijection.
    have hhigh_le : ((powerset U).filter F_high).length ≤ sumChoose n np := by
      have h1 : ((powerset U).filter F_high).length ≤ ((powerset U).filter (fun S => decide (n - np < S.length))).length := by
        have hgen : ∀ (L : List (List Nat)), (L.filter F_high).length ≤ (L.filter (fun S => decide (n - np < S.length))).length := by
          intro L; induction L with
          | nil => simp
          | cons S Ls ihL =>
            simp only [List.filter_cons, F_high] at ihL ⊢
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
          rw [hUlen] at hlen hSle
          exact List.mem_filter.mpr ⟨complU_mem_powerset U S, decide_eq_true_eq.mpr (by omega)⟩
        · intro hTf
          rcases List.mem_filter.mp hTf with ⟨hTp, hlt⟩
          simp only [decide_eq_true_eq] at hlt
          have hlen := length_complU hU hTp
          have hTle := powerset_length_le hTp
          rw [hUlen] at hlen hTle
          exact List.mem_map.mpr ⟨complU U T,
            List.mem_filter.mpr ⟨complU_mem_powerset U T, decide_eq_true_eq.mpr (by omega)⟩,
            complU_complU hU hTp⟩
      have hlen_eq : ((powerset U).filter (fun S => decide (n - np < S.length))).length = sumChoose n np := by
        have hp := hperm.length_eq
        rw [List.length_map, count_powerset_lt hU np, hUlen] at hp; exact hp
      omega
    -- Combine tails via binomial_tail_bound.
    have htail_le : Q.ofNat (((powerset U).filter F_low).length + ((powerset U).filter F_high).length) ≤
        Q.mk' 24 n hn * Q.ofNat (choose n (n / 2)) := by
      have hnat : ((powerset U).filter F_low).length + ((powerset U).filter F_high).length ≤ 2 * sumChoose n np := by omega
      have hbt := binomial_tail_bound h12
      have hmul : (((powerset U).filter F_low).length + ((powerset U).filter F_high).length) * n ≤ 24 * choose n (n / 2) := by
        calc (((powerset U).filter F_low).length + ((powerset U).filter F_high).length) * n
            ≤ (2 * sumChoose n np) * n := Nat.mul_le_mul_right n hnat
          _ = 2 * n * sumChoose n np := by ac_rfl
          _ ≤ 24 * choose n (n / 2) := hbt
      show (((((powerset U).filter F_low).length + ((powerset U).filter F_high).length : Nat) : Int)) * ((n * 1 : Nat) : Int) ≤
           (24 * (choose n (n / 2) : Int)) * 1
      simp only [Nat.mul_one, Int.mul_one]
      have := Int.ofNat_le.mpr hmul
      simp only [Int.natCast_mul] at this
      exact this
    -- Error consolidation: cErrBandQ / np + 24 / n ≤ 46 / n (since 5 * (n / 4) ≥ n for n ≥ 12 and 5 * 67403 ≤ 22 * 15625).
    have herr_le : cStarQ + Q.divNat cErrBandQ np hnp + Q.mk' 24 n hn ≤ cStarQ + Q.mk' 46 n hn := by
      have hsub : Q.divNat cErrBandQ np hnp ≤ Q.mk' 22 n hn := by
        show (67403 : Int) * (n : Int) ≤ 22 * ((15625 * np : Nat) : Int)
        have h5 : n ≤ 5 * np := by omega
        have : (67403 : Int) * (n : Int) ≤ 67403 * (5 * (np : Int)) := by omega
        simp only [Int.natCast_mul]; omega
      have h22_24 : Q.mk' 22 n hn + Q.mk' 24 n hn ≈ Q.mk' 46 n hn := by
        show ((22 : Int) * (n : Int) + 24 * (n : Int)) * (n : Int) = 46 * ((n * n : Nat) : Int)
        simp only [Int.natCast_mul, ← Int.add_mul, Int.mul_assoc]; omega
      exact Q.le_congr (Q.eq_symm (Q.add_assoc cStarQ _ _)) (Q.add_congr (Q.eq_refl cStarQ) h22_24)
        (Q.add_le_add_left cStarQ (Q.add_le_add_right (Q.mk' 24 n hn) hsub))
    -- Final assembly.
    have hsum_nat : Q.ofNat ((powerset U).filter F).length ≤
        Q.ofNat ((powerset U).filter F_mid).length +
        Q.ofNat (((powerset U).filter F_low).length + ((powerset U).filter F_high).length) := by
      have h1 : Q.ofNat ((powerset U).filter F).length ≤
          Q.ofNat (((powerset U).filter F_mid).length + (((powerset U).filter F_low).length + ((powerset U).filter F_high).length)) := by
        show (((powerset U).filter F).length : Int) * 1 ≤
             ((((powerset U).filter F_mid).length + (((powerset U).filter F_low).length + ((powerset U).filter F_high).length) : Nat) : Int) * 1
        omega
      exact Q.le_congr (Q.eq_refl _) (Q.ofNat_add _ _) h1
    have hsum_bd := Q.le_trans hsum_nat (Q.add_le_add hcard_mid htail_le)
    exact Q.le_trans (Q.le_congr (Q.eq_refl _) (Q.eq_symm (Q.add_mul _ _ _)) hsum_bd)
      (Q.mul_le_mul_of_nonneg_right (Q.ofNat_nonneg _) herr_le)
  · -- Small n (1 ≤ n ≤ 11): |F| ≤ 2^n ≤ (2 + 46/n) * choose n (n/2) ≤ (cStarQ + 46/n) * choose n (n/2).
    have hn11 : n ≤ 11 := by omega
    have hsmall := small_n_two_pow_bound hn hn11
    have hcard_le : ((powerset U).filter F).length ≤ 2 ^ n := by
      have h1 := List.length_filter_le F (powerset U)
      rw [powerset_length, hUlen] at h1; exact h1
    have h2_le : Q.ofNat ((powerset U).filter F).length ≤ ((2 : Q) + Q.mk' 46 n hn) * Q.ofNat (choose n (n / 2)) := by
      have hmul : ((powerset U).filter F).length * n ≤ (2 * n + 46) * choose n (n / 2) := by
        calc ((powerset U).filter F).length * n
            ≤ 2 ^ n * n := Nat.mul_le_mul_right n hcard_le
          _ = n * 2 ^ n := Nat.mul_comm _ _
          _ ≤ (2 * n + 46) * choose n (n / 2) := hsmall
      show (((powerset U).filter F).length : Int) * (((1 * n) * 1 : Nat) : Int) ≤
           ((2 * (n : Int) + 46 * 1) * (choose n (n / 2) : Int)) * 1
      simp only [Nat.one_mul, Nat.mul_one, Int.mul_one]
      have := Int.ofNat_le.mpr hmul
      simp only [Int.natCast_mul, Int.natCast_add] at this
      exact this
    have hc2 : (2 : Q) ≤ cStarQ := by decide
    exact Q.le_trans h2_le (Q.mul_le_mul_of_nonneg_right (Q.ofNat_nonneg _) (Q.add_le_add_right _ hc2))

/-- Corollary: bundles the unrestricted all-layer cardinality upper bound
    with the pure-integer proof that `C* = 8765765483 / 4000000000 < 2.19145` and
    improves the constant `(3 + √2) / 2` of Grósz–Methuku–Tompkins (2018). -/
theorem alllayer_beats_gmt_record :
    (∀ (n : Nat) (hn : 0 < n) (F : List Nat → Bool),
      IsQ2Free (List.range n) F →
      Q.ofNat ((powerset (List.range n)).filter F).length ≤
        (cStarQ + Q.mk' 46 n hn) * Q.ofNat (choose n (n / 2))) ∧
    cStarQ < Q.mk' 219145 100000 (by decide) ∧
    (0 : Q) < (2 : Q) * cStarQ - 3 ∧
    ((2 : Q) * cStarQ - 3) * ((2 : Q) * cStarQ - 3) < 2 :=
  ⟨fun _ hn _ hQ2 => alllayer_q2_free_card_bound hn hQ2,
   cStar_lt_2_19145, cStar_beats_gmt_exact.1, cStar_beats_gmt_exact.2⟩

end AllLayerDiamond

