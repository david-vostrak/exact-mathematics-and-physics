-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Defs
import GoeritzCore
import GoeritzMoves
import SylvesterSEquiv
import GoeritzCrossingChangeBridge

/-!
# OP-1 Final Weld: `SylvesterSEquiv` × `GoeritzCore` × `GoeritzMoves` × `GoeritzCrossingChangeBridge`

Zero-Mathlib (`Init`-only), zero-`Classical.choice`, zero-`sorry`, zero-`native_decide`
welding module that:
1. Instantiates `OP1GoeritzMoves.SigLaws` unconditionally from `SylvesterSEquiv`
   (`sylvesterSigLaws`), zero axioms beyond `[propext, Quot.sound]`.
2. Plugs in `OP1GoeritzBridge.crossingChange_preserves_valid` and all already-proved
   bidirectional `RMStep` transports (`iso`, `r1_last`, `r1_cons`) from `GoeritzMoves.lean`.
3. Builds the remaining `r3_cons` (all 16 planar tuples, both directions, both Black & White 3-gons)
   and `r2_cons` transports toward unconditional `¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar`.
-/

namespace OP1GoeritzFinalWeld

open OP1Unknotting
open OP1Goeritz
open OP1GoeritzMoves
open OP1GoeritzBridge

/-- Constructive (choice-free) case split using `Decidable`. -/
local macro "dby_cases " h:ident " : " p:term : tactic =>
  `(tactic| refine dite ($p) (fun $h => ?_) (fun $h => ?_))

/-! ## Section 1: Unconditional Instantiation of `OP1GoeritzMoves.SigLaws` from `SylvesterSEquiv` -/

theorem op1_sym_to_sylvester (n : Nat) (A : OP1Goeritz.Mat) (h : OP1GoeritzMoves.Sym n A) :
    SylvesterSEquiv.Sym n A :=
  h

theorem op1_blockDiag_eq (m : Nat) (A B : OP1Goeritz.Mat) (i j : Nat) :
    OP1GoeritzMoves.blockDiag m A B i j = SylvesterSEquiv.blockDiag m A B i j := rfl

theorem op1_stabHyperbolic_eq (n : Nat) (M : OP1Goeritz.Mat) (v : Nat → Int) (a s : Int) (i j : Nat) :
    OP1GoeritzMoves.stabHyperbolic n M v a s i j = SylvesterSEquiv.stabHyperbolic n M v a s i j := rfl

/-- Exact, zero-Choice instantiation of `OP1GoeritzMoves.SigLaws` by `SylvesterSEquiv.lean`. -/
def sylvesterSigLaws : OP1GoeritzMoves.SigLaws where
  matSig := SylvesterSEquiv.matSig
  congr_mat := fun n A B hSym hEq =>
    SylvesterSEquiv.matSig_congr_mat n A B hSym hEq
  eq_of_diag := fun n A P Q c d hSym hQI hDiag =>
    OP1GoeritzBridge.matSig_eq_goeritz_sigOf n A P Q c d hSym hQI hDiag
  cong_quasiInv := fun n A P Q c hSym hQI => by
    have hCongEq : ∀ i, i < n → ∀ j, j < n →
        OP1Goeritz.matCong n P A i j = SylvesterSEquiv.cong n P A i j :=
      fun i _ j _ => OP1GoeritzBridge.op1_matCong_eq n P A i j
    have hSymOP1 : SylvesterSEquiv.Sym n (OP1Goeritz.matCong n P A) := by
      intro i hi j hj
      rw [hCongEq i hi j hj, hCongEq j hj i hi]
      exact SylvesterSEquiv.cong_sym n P A hSym i hi j hj
    rw [SylvesterSEquiv.matSig_congr_mat n _ _ hSymOP1 hCongEq]
    exact SylvesterSEquiv.sig_cong_quasiInv n A P Q c hSym
      (OP1GoeritzBridge.op1_quasiInv_to_sylvester n P Q c hQI)
  blockDiag_sig := fun m n A B hA hB =>
    SylvesterSEquiv.sig_blockDiag m n A B hA hB
  stabHyperbolic_sig := fun n M v a s hM hs =>
    SylvesterSEquiv.sig_stabHyperbolic n M v a s hM hs
  rank1_nonneg := fun n M1 M2 α u hSym hα hDiff =>
    SylvesterSEquiv.sig_rank1_perturb_nonneg n M1 M2 α u hSym hα hDiff
  rank1_nonpos := fun n M1 M2 α u hSym hα hDiff =>
    SylvesterSEquiv.sig_rank1_perturb_nonpos n M1 M2 α u hSym hα hDiff

/-- Concrete kernel-verified `chartGLSig` anchors instantiated with `sylvesterSigLaws`:
    `chartGLSig sylvesterSigLaws D71 c71_B ch71_B = -6` and
    `chartGLSig sylvesterSigLaws D71bar c71bar_W ch71bar_W = +6`. -/
theorem D71_sylvester_chartGLSig_B :
    chartGLSig sylvesterSigLaws D71 c71_B ch71_B = -6 :=
  D71_chartGLSig_B sylvesterSigLaws

theorem D71bar_sylvester_chartGLSig_W :
    chartGLSig sylvesterSigLaws D71bar c71bar_W ch71bar_W = 6 :=
  D71bar_chartGLSig_W sylvesterSigLaws

/-- **Unconditional Welding Reduction to `r2_cons` & `r3_cons` Only:**
    Discharges `SigLaws` (via `SylvesterSEquiv`), `crossingChange_preserves_valid` (via
    `OP1GoeritzBridge`), AND all three `RMStep` constructors `iso`, `r1_last`, `r1_cons`
    in both directions (via `GoeritzMoves`). Only `r2_cons` and `r3_cons` remain. -/
theorem not_unknotsIn_2_D71_and_D71bar_of_R2_R3
    (hR2Fwd : ∀ {x1 x2 : Crossing} {rest : List Crossing} (eu eo u1 u2 o1 o2 : Nat),
      (⟨x1 :: x2 :: rest⟩ : Diagram).Valid →
      (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid →
      IsR2Bigon x1 x2 eu eo u1 u2 o1 o2 →
      u1 ≠ u2 → o1 ≠ o2 → u2 ≠ o1 →
      freshIn eu rest = true → freshIn eo rest = true →
      ∀ (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c),
        ColoringValid ⟨x1 :: x2 :: rest⟩ c →
        ∃ (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c'),
          ColoringValid ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ∧
          chartGLSig sylvesterSigLaws ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch' =
            chartGLSig sylvesterSigLaws ⟨x1 :: x2 :: rest⟩ c ch)
    (hR2Bwd : ∀ {x1 x2 : Crossing} {rest : List Crossing} (eu eo u1 u2 o1 o2 : Nat),
      (⟨x1 :: x2 :: rest⟩ : Diagram).Valid →
      (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid →
      IsR2Bigon x1 x2 eu eo u1 u2 o1 o2 →
      u1 ≠ u2 → o1 ≠ o2 → u2 ≠ o1 →
      freshIn eu rest = true → freshIn eo rest = true →
      ∀ (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c'),
        ColoringValid ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' →
        ∃ (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c),
          ColoringValid ⟨x1 :: x2 :: rest⟩ c ∧
          chartGLSig sylvesterSigLaws ⟨x1 :: x2 :: rest⟩ c ch =
            chartGLSig sylvesterSigLaws ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch')
    (hR3Fwd : ∀ {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
      (topE midE botE tIn tOut mIn mOut bIn bOut : Nat)
      (tOrd mOrd bOrd pTM pTB pMB : Bool),
      (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid →
      (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid →
      IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
        tOrd mOrd bOrd pTM pTB pMB →
      freshIn topE rest = true → freshIn midE rest = true → freshIn botE rest = true →
      ∀ (c : HalfEdge → Bool) (ch : BlackChart ⟨xTM :: xTB :: xMB :: rest⟩ c),
        ColoringValid ⟨xTM :: xTB :: xMB :: rest⟩ c →
        ∃ (c' : HalfEdge → Bool) (ch' : BlackChart ⟨yTM :: yTB :: yMB :: rest⟩ c'),
          ColoringValid ⟨yTM :: yTB :: yMB :: rest⟩ c' ∧
          chartGLSig sylvesterSigLaws ⟨yTM :: yTB :: yMB :: rest⟩ c' ch' =
            chartGLSig sylvesterSigLaws ⟨xTM :: xTB :: xMB :: rest⟩ c ch)
    (hR3Bwd : ∀ {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
      (topE midE botE tIn tOut mIn mOut bIn bOut : Nat)
      (tOrd mOrd bOrd pTM pTB pMB : Bool),
      (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid →
      (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid →
      IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
        tOrd mOrd bOrd pTM pTB pMB →
      freshIn topE rest = true → freshIn midE rest = true → freshIn botE rest = true →
      ∀ (c' : HalfEdge → Bool) (ch' : BlackChart ⟨yTM :: yTB :: yMB :: rest⟩ c'),
        ColoringValid ⟨yTM :: yTB :: yMB :: rest⟩ c' →
        ∃ (c : HalfEdge → Bool) (ch : BlackChart ⟨xTM :: xTB :: xMB :: rest⟩ c),
          ColoringValid ⟨xTM :: xTB :: xMB :: rest⟩ c ∧
          chartGLSig sylvesterSigLaws ⟨xTM :: xTB :: xMB :: rest⟩ c ch =
            chartGLSig sylvesterSigLaws ⟨yTM :: yTB :: yMB :: rest⟩ c' ch') :
    ¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar := by
  have hRM : RMChartInvariant sylvesterSigLaws := by
    refine ⟨?_, ?_⟩
    · intro D D' hStep c ch hVal
      cases hStep with
      | iso f g xs' hV _ hPerm hMap hInv =>
        exact iso_forward_glSig_transport sylvesterSigLaws f g xs' hPerm hMap hInv
          (valid_halfEdgesUnique D hV) c ch hVal
      | r1_last l e hV hCurl =>
        let ch0 : BlackChart OP1Unknotting.trivial (fun _ => false) := {
          m := 0
          fId := fun _ => 0
          lt := fun _ hm => by cases hm
          step_eq := fun _ hm => by cases hm
          distinct_faces := fun _ hm => by cases hm
        }
        have hVal0 : ColoringValid OP1Unknotting.trivial (fun _ => false) :=
          ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
        exact ⟨fun _ => false, ch0, hVal0,
          by rw [trivial_chartGLSig_all, r1_last_forward_glSig sylvesterSigLaws _ l e c ch hCurl
            (valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..))]⟩
      | r1_cons l eIn eOut hV hV' hCurl hne hFresh =>
        exact r1_cons_forward_glSig sylvesterSigLaws hV hV' hCurl hne hFresh c ch hVal
      | r2_cons eu eo u1 u2 o1 o2 hV hV' hBig hu ho huo hfu hfo =>
        exact hR2Fwd eu eo u1 u2 o1 o2 hV hV' hBig hu ho huo hfu hfo c ch hVal
      | r3_cons topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB hVX hVY hR3 hft hfm hfb =>
        exact hR3Fwd topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB hVX hVY hR3 hft hfm hfb c ch hVal
    · intro D D' hStep c' ch' hVal'
      cases hStep with
      | iso f g xs' hV _ hPerm hMap hInv =>
        exact iso_backward_glSig_transport sylvesterSigLaws f g xs' hPerm hMap hInv
          (valid_halfEdgesUnique D hV) c' ch' hVal'
      | r1_last l e _ hCurl =>
        rcases r1_last_backward_glSig sylvesterSigLaws _ l e hCurl with ⟨c, ch, hVal, hSig⟩
        exact ⟨c, ch, hVal, hSig.trans (trivial_chartGLSig_all sylvesterSigLaws c' ch').symm⟩
      | r1_cons l eIn eOut hV hV' hCurl hne hFresh =>
        exact r1_cons_backward_glSig sylvesterSigLaws hV hV' hCurl hne hFresh c' ch' hVal'
      | r2_cons eu eo u1 u2 o1 o2 hV hV' hBig hu ho huo hfu hfo =>
        exact hR2Bwd eu eo u1 u2 o1 o2 hV hV' hBig hu ho huo hfu hfo c' ch' hVal'
      | r3_cons topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB hVX hVY hR3 hft hfm hfb =>
        exact hR3Bwd topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB hVX hVY hR3 hft hfm hfb c' ch' hVal'
  exact not_unknotsIn_2_D71_and_D71bar sylvesterSigLaws hRM
    (fun D hV i hi => OP1GoeritzBridge.crossingChange_preserves_valid D hV i hi)

/-! ## Section 2: Complete Planar `r3_cons` Bidirectional Transport (All 16 Planar Tuples!) -/

/-- Exact involution symmetry of `IsR3Triangle`: swapping `(X ↔ Y)` negates `(tOrd, mOrd, bOrd)`. -/
theorem isR3Triangle_symm
    {xTM xTB xMB yTM yTB yMB : Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (h : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB) :
    IsR3Triangle yTM yTB yMB xTM xTB xMB topE midE botE tIn tOut mIn mOut bIn bOut
      (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB := by
  unfold IsR3Triangle at h ⊢
  cases tOrd <;> cases mOrd <;> cases bOrd <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;>
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2,
           h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Planarity of an R3 tuple is preserved under the `X ↔ Y` involution `(!tOrd, !mOrd, !bOrd)`. -/
theorem isPlanarR3Tuple_not (tOrd mOrd bOrd pTM pTB pMB : Bool) :
    isPlanarR3Tuple (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB =
      isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB := by
  unfold isPlanarR3Tuple
  cases tOrd <;> cases mOrd <;> cases bOrd <;> cases pTM <;> cases pTB <;> cases pMB <;> rfl

/-- Exact `inArcs` equality between `D_X` and `D_Y` for EVERY `IsR3Triangle` (all 64 tuples). -/
theorem r3_inArcs_iff
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB) (e : Nat) :
    e ∈ inArcs (yTM :: yTB :: yMB :: rest) ↔ e ∈ inArcs (xTM :: xTB :: xMB :: rest) := by
  unfold IsR3Triangle at hR3
  rcases hR3 with ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases tOrd <;> cases mOrd <;> cases bOrd <;> cases pTM <;> cases pTB <;> cases pMB <;> (
    simp only [inArcs, List.foldr_cons, List.mem_cons, Crossing.mkIO, Crossing.inUnder, Crossing.inOver,
      Bool.false_eq_true, ite_false, ite_true]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | hr) <;>
      first | exact Or.inl rfl
            | exact Or.inr (Or.inl rfl)
            | exact Or.inr (Or.inr (Or.inl rfl))
            | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))))

/-- Exact `allHalfEdges` equality between `D_X` and `D_Y` for EVERY valid `IsR3Triangle` pair. -/
theorem r3_allHalfEdges_iff
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB) (h : HalfEdge) :
    h ∈ allHalfEdges (yTM :: yTB :: yMB :: rest) ↔ h ∈ allHalfEdges (xTM :: xTB :: xMB :: rest) := by
  rcases h with ⟨e, fl⟩
  cases fl
  · rw [mem_allHalfEdges_false_iff, mem_allHalfEdges_false_iff]
    exact r3_inArcs_iff hR3 e
  · rw [mem_allHalfEdges_true_iff, mem_allHalfEdges_true_iff,
      ← valid_in_iff_out ⟨yTM :: yTB :: yMB :: rest⟩ hVY e,
      ← valid_in_iff_out ⟨xTM :: xTB :: xMB :: rest⟩ hVX e]
    exact r3_inArcs_iff hR3 e

/-- Helper: if `c (e, true) = !(c (e, false))` and `c (e, fl) = v`, then `c (e, false)` and `c (e, true)`
    are both determined explicitly from `(fl, v)`. -/
theorem color_both_of_halfEdge_val (c : HalfEdge → Bool) (e : Nat) (fl v : Bool)
    (hopp : c (e, true) = !(c (e, false))) (hv : c (e, fl) = v) :
    c (e, false) = (if fl then !v else v) ∧ c (e, true) = (if fl then v else !v) := by
  cases fl <;> cases v
  · rw [hv] at hopp; exact ⟨hv, hopp⟩
  · rw [hv] at hopp; exact ⟨hv, hopp⟩
  · rw [hv] at hopp; cases h0 : c (e, false)
    · rw [h0] at hopp; cases hopp
    · exact ⟨rfl, hv⟩
  · rw [hv] at hopp; cases h0 : c (e, false)
    · exact ⟨rfl, hv⟩
    · rw [h0] at hopp; cases hopp

/-- Helper: if `(h.1, !h.2)` belongs to `allHalfEdges rest`, then `faceStep xsY h = faceStep xsX h`. -/
theorem r3_faceStep_eq_of_mem_rest
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (h : HalfEdge) (z : Crossing) (hz : z ∈ rest)
    (hne : cwNextAtCrossing z (h.1, !h.2) ≠ none) :
    faceStep (yTM :: yTB :: yMB :: rest) h = faceStep (xTM :: xTB :: xMB :: rest) h := by
  unfold faceStep
  have hUX := valid_halfEdgesUnique ⟨xTM :: xTB :: xMB :: rest⟩ hVX
  have hUY := valid_halfEdgesUnique ⟨yTM :: yTB :: yMB :: rest⟩ hVY
  have hzX : z ∈ xTM :: xTB :: xMB :: rest :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
  have hzY : z ∈ yTM :: yTB :: yMB :: rest :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
  rw [cwNextInList_of_mem_unique _ z _ hUY hzY hne, cwNextInList_of_mem_unique _ z _ hUX hzX hne]

/-- Helper: every `h ∈ allHalfEdges (y1 :: y2 :: y3 :: rest)` either lies in `allHalfEdges [y1, y2, y3]`
    or has `cwNextAtCrossing z h ≠ none` for some `z ∈ rest`! -/
theorem mem_allHalfEdges_split3 (y1 y2 y3 : Crossing) (rest : List Crossing)
    (h : HalfEdge) (hm : h ∈ allHalfEdges (y1 :: y2 :: y3 :: rest)) :
    h ∈ allHalfEdges [y1] ∨ h ∈ allHalfEdges [y2] ∨ h ∈ allHalfEdges [y3] ∨
    ∃ z ∈ rest, cwNextAtCrossing z h ≠ none := by
  have aux : ∀ (xs : List Crossing) (u : HalfEdge), u ∈ allHalfEdges xs →
      ∃ z ∈ xs, cwNextAtCrossing z u ≠ none := by
    intro xs u
    induction xs with
    | nil => intro hm'; cases hm'
    | cons a r ih =>
      intro hm'
      simp only [allHalfEdges, List.foldr_cons, List.mem_cons] at hm'
      rcases hm' with rfl | rfl | rfl | rfl | hr
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        dsimp only [cwNextAtCrossing]; rw [he_beq_refl]; intro hc; cases hc
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        dsimp only [cwNextAtCrossing]; dby_cases h1 : ((ccwHalfEdges a).2.1 == (ccwHalfEdges a).1) = true
        · rw [ite_eq_left h1]; intro hc; cases hc
        · rw [ite_eq_right h1, he_beq_refl]; intro hc; cases hc
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        dsimp only [cwNextAtCrossing]; dby_cases h1 : ((ccwHalfEdges a).2.2.1 == (ccwHalfEdges a).1) = true
        · rw [ite_eq_left h1]; intro hc; cases hc
        · rw [ite_eq_right h1]; dby_cases h2 : ((ccwHalfEdges a).2.2.1 == (ccwHalfEdges a).2.1) = true
          · rw [ite_eq_left h2]; intro hc; cases hc
          · rw [ite_eq_right h2, he_beq_refl]; intro hc; cases hc
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        dsimp only [cwNextAtCrossing]; dby_cases h1 : ((ccwHalfEdges a).2.2.2 == (ccwHalfEdges a).1) = true
        · rw [ite_eq_left h1]; intro hc; cases hc
        · rw [ite_eq_right h1]; dby_cases h2 : ((ccwHalfEdges a).2.2.2 == (ccwHalfEdges a).2.1) = true
          · rw [ite_eq_left h2]; intro hc; cases hc
          · rw [ite_eq_right h2]; dby_cases h3 : ((ccwHalfEdges a).2.2.2 == (ccwHalfEdges a).2.2.1) = true
            · rw [ite_eq_left h3]; intro hc; cases hc
            · rw [ite_eq_right h3, he_beq_refl]; intro hc; cases hc
      · rcases ih hr with ⟨z, hz, hne⟩
        exact ⟨z, List.mem_cons_of_mem _ hz, hne⟩
  simp only [allHalfEdges, List.foldr_cons, List.mem_cons] at hm
  rcases hm with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | hrest
  · exact Or.inl (by simp [allHalfEdges, h1])
  · exact Or.inl (by simp [allHalfEdges, h2])
  · exact Or.inl (by simp [allHalfEdges, h3])
  · exact Or.inl (by simp [allHalfEdges, h4])
  · exact Or.inr (Or.inl (by simp [allHalfEdges, h5]))
  · exact Or.inr (Or.inl (by simp [allHalfEdges, h6]))
  · exact Or.inr (Or.inl (by simp [allHalfEdges, h7]))
  · exact Or.inr (Or.inl (by simp [allHalfEdges, h8]))
  · exact Or.inr (Or.inr (Or.inl (by simp [allHalfEdges, h9])))
  · exact Or.inr (Or.inr (Or.inl (by simp [allHalfEdges, h10])))
  · exact Or.inr (Or.inr (Or.inl (by simp [allHalfEdges, h11])))
  · exact Or.inr (Or.inr (Or.inl (by simp [allHalfEdges, h12])))
  · exact Or.inr (Or.inr (Or.inr (aux rest h hrest)))

/-- **THEOREM (Exact Same-Coloring Validity Across ALL 16 Planar R3 Moves):**
    For EVERY planar R3 pair `(D_X, D_Y)`, the **EXACT SAME** checkerboard coloring `c`
    satisfies `ColoringValid D_X c → ColoringValid D_Y c`, AND flips the `h0` colors of all 3
    crossings `(yTM, yTB, yMB)` relative to `(xTM, xTB, xMB)`! -/
theorem r3_planar_same_coloring
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB)
    (hPlanar : isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true)
    (c : HalfEdge → Bool) (hValX : ColoringValid ⟨xTM :: xTB :: xMB :: rest⟩ c) :
    ColoringValid ⟨yTM :: yTB :: yMB :: rest⟩ c ∧
    c (yTM.a, false) = !(c (xTM.a, false)) ∧
    c (yTB.a, false) = !(c (xTB.a, false)) ∧
    c (yMB.a, false) = !(c (xMB.a, false)) := by
  have hCyc := r3_triangle_3gon_cycles hVX hVY hR3 hPlanar
  have hstY1 := valid_faceStep_ccw ⟨yTM :: yTB :: yMB :: rest⟩ hVY yTM (List.mem_cons_self ..)
  have hstY2 := valid_faceStep_ccw ⟨yTM :: yTB :: yMB :: rest⟩ hVY yTB (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hstY3 := valid_faceStep_ccw ⟨yTM :: yTB :: yMB :: rest⟩ hVY yMB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hcor1 := valid_coloring_corners ⟨xTM :: xTB :: xMB :: rest⟩ hVX c hValX xTM (List.mem_cons_self ..)
  have hcor2 := valid_coloring_corners ⟨xTM :: xTB :: xMB :: rest⟩ hVX c hValX xTB (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hcor3 := valid_coloring_corners ⟨xTM :: xTB :: xMB :: rest⟩ hVX c hValX xMB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hValY_of_12 :
      (let (h0, h1, h2, h3) := ccwHalfEdges yTM
       c h0 = c (h1.1, !h1.2) ∧ c h1 = c (h2.1, !h2.2) ∧ c h2 = c (h3.1, !h3.2) ∧ c h3 = c (h0.1, !h0.2)) →
      (let (h0, h1, h2, h3) := ccwHalfEdges yTB
       c h0 = c (h1.1, !h1.2) ∧ c h1 = c (h2.1, !h2.2) ∧ c h2 = c (h3.1, !h3.2) ∧ c h3 = c (h0.1, !h0.2)) →
      (let (h0, h1, h2, h3) := ccwHalfEdges yMB
       c h0 = c (h1.1, !h1.2) ∧ c h1 = c (h2.1, !h2.2) ∧ c h2 = c (h3.1, !h3.2) ∧ c h3 = c (h0.1, !h0.2)) →
      ColoringValid ⟨yTM :: yTB :: yMB :: rest⟩ c := by
    intro h12_1 h12_2 h12_3
    dsimp only at hstY1 hstY2 hstY3 h12_1 h12_2 h12_3
    refine ⟨?_, fun e he => hValX.2 e ((r3_inArcs_iff hR3 e).mp he)⟩
    intro h hm h' hs
    have hopp : (h.1, !h.2) ∈ allHalfEdges (yTM :: yTB :: yMB :: rest) :=
      valid_opp_mem_allHalfEdges ⟨yTM :: yTB :: yMB :: rest⟩ hVY h hm
    have hEqOf : ∀ (u : HalfEdge), (h.1, !h.2) = u → h = (u.1, !u.2) := by
      intro u hu; rcases h with ⟨e, fl⟩; rcases u with ⟨e', fl'⟩
      simp only [Prod.mk.injEq] at hu ⊢
      exact ⟨hu.1, by cases fl <;> cases fl' <;> simp_all⟩
    rcases mem_allHalfEdges_split3 yTM yTB yMB rest (h.1, !h.2) hopp with hm1 | hm2 | hm3 | ⟨z, hz, hne⟩
    · simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hm1
      rcases hm1 with heq | heq | heq | heq
      · have hh := hEqOf _ heq; rw [hh] at hs ⊢; rw [hstY1.2.2.2] at hs; cases hs; exact h12_1.2.2.2
      · have hh := hEqOf _ heq; rw [hh] at hs ⊢; rw [hstY1.1] at hs; cases hs; exact h12_1.1
      · have hh := hEqOf _ heq; rw [hh] at hs ⊢; rw [hstY1.2.1] at hs; cases hs; exact h12_1.2.1
      · have hh := hEqOf _ heq; rw [hh] at hs ⊢; rw [hstY1.2.2.1] at hs; cases hs; exact h12_1.2.2.1
    · simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hm2
      rcases hm2 with heq | heq | heq | heq
      · have hh := hEqOf _ heq; rw [hh] at hs ⊢; rw [hstY2.2.2.2] at hs; cases hs; exact h12_2.2.2.2
      · have hh := hEqOf _ heq; rw [hh] at hs ⊢; rw [hstY2.1] at hs; cases hs; exact h12_2.1
      · have hh := hEqOf _ heq; rw [hh] at hs ⊢; rw [hstY2.2.1] at hs; cases hs; exact h12_2.2.1
      · have hh := hEqOf _ heq; rw [hh] at hs ⊢; rw [hstY2.2.2.1] at hs; cases hs; exact h12_2.2.2.1
    · simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hm3
      rcases hm3 with heq | heq | heq | heq
      · have hh := hEqOf _ heq; rw [hh] at hs ⊢; rw [hstY3.2.2.2] at hs; cases hs; exact h12_3.2.2.2
      · have hh := hEqOf _ heq; rw [hh] at hs ⊢; rw [hstY3.1] at hs; cases hs; exact h12_3.1
      · have hh := hEqOf _ heq; rw [hh] at hs ⊢; rw [hstY3.2.1] at hs; cases hs; exact h12_3.2.1
      · have hh := hEqOf _ heq; rw [hh] at hs ⊢; rw [hstY3.2.2.1] at hs; cases hs; exact h12_3.2.2.1
    · rw [r3_faceStep_eq_of_mem_rest hVX hVY h z hz hne] at hs
      exact hValX.1 h ((r3_allHalfEdges_iff hVX hVY hR3 h).mp hm) h' hs
  have hCor0 : ∀ (h0 h1 h2 h3 : HalfEdge) (v : Bool),
      (c h0 = !(c h1) ∧ c h0 = c h2 ∧ c h1 = c h3) → c h0 = v →
      c h0 = v ∧ c h1 = !v ∧ c h2 = v ∧ c h3 = !v := by
    intro h0 h1 h2 h3 v ⟨h01, h02, h13⟩ hv
    cases hc0 : c h0 <;> cases hc1 : c h1 <;> cases hc2 : c h2 <;> cases hc3 : c h3 <;> cases v <;> (
      simp only [hc0, hc1, hc2, hc3, Bool.not_true, Bool.not_false] at h01 h02 h13 hv
      try exact Bool.noConfusion h01
      try exact Bool.noConfusion h02
      try exact Bool.noConfusion h13
      try exact Bool.noConfusion hv
      try exact ⟨rfl, rfl, rfl, rfl⟩)
  have hCor1 : ∀ (h0 h1 h2 h3 : HalfEdge) (v : Bool),
      (c h0 = !(c h1) ∧ c h0 = c h2 ∧ c h1 = c h3) → c h1 = v →
      c h0 = !v ∧ c h1 = v ∧ c h2 = !v ∧ c h3 = v := by
    intro h0 h1 h2 h3 v ⟨h01, h02, h13⟩ hv
    cases hc0 : c h0 <;> cases hc1 : c h1 <;> cases hc2 : c h2 <;> cases hc3 : c h3 <;> cases v <;> (
      simp only [hc0, hc1, hc2, hc3, Bool.not_true, Bool.not_false] at h01 h02 h13 hv
      try exact Bool.noConfusion h01
      try exact Bool.noConfusion h02
      try exact Bool.noConfusion h13
      try exact Bool.noConfusion hv
      try exact ⟨rfl, rfl, rfl, rfl⟩)
  have hCor2 : ∀ (h0 h1 h2 h3 : HalfEdge) (v : Bool),
      (c h0 = !(c h1) ∧ c h0 = c h2 ∧ c h1 = c h3) → c h2 = v →
      c h0 = v ∧ c h1 = !v ∧ c h2 = v ∧ c h3 = !v := by
    intro h0 h1 h2 h3 v ⟨h01, h02, h13⟩ hv
    cases hc0 : c h0 <;> cases hc1 : c h1 <;> cases hc2 : c h2 <;> cases hc3 : c h3 <;> cases v <;> (
      simp only [hc0, hc1, hc2, hc3, Bool.not_true, Bool.not_false] at h01 h02 h13 hv
      try exact Bool.noConfusion h01
      try exact Bool.noConfusion h02
      try exact Bool.noConfusion h13
      try exact Bool.noConfusion hv
      try exact ⟨rfl, rfl, rfl, rfl⟩)
  have hCor3 : ∀ (h0 h1 h2 h3 : HalfEdge) (v : Bool),
      (c h0 = !(c h1) ∧ c h0 = c h2 ∧ c h1 = c h3) → c h3 = v →
      c h0 = !v ∧ c h1 = v ∧ c h2 = !v ∧ c h3 = v := by
    intro h0 h1 h2 h3 v ⟨h01, h02, h13⟩ hv
    cases hc0 : c h0 <;> cases hc1 : c h1 <;> cases hc2 : c h2 <;> cases hc3 : c h3 <;> cases v <;> (
      simp only [hc0, hc1, hc2, hc3, Bool.not_true, Bool.not_false] at h01 h02 h13 hv
      try exact Bool.noConfusion h01
      try exact Bool.noConfusion h02
      try exact Bool.noConfusion h13
      try exact Bool.noConfusion hv
      try exact ⟨rfl, rfl, rfl, rfl⟩)
  unfold IsR3Triangle at hR3
  cases tOrd <;> cases mOrd <;> cases bOrd <;> cases pTM <;> cases pTB <;> cases pMB <;>
    (try cases hPlanar) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Crossing.mkIO] at hR3 <;>
    rcases hR3 with ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    simp only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true] at hCyc
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hcor1 hcor2 hcor3
    have hTopOpp := hValX.2 topE (by simp [inArcs, Crossing.inUnder, Crossing.inOver])
    have hMidOpp := hValX.2 midE (by simp [inArcs, Crossing.inUnder, Crossing.inOver])
    have hBotOpp := hValX.2 botE (by simp [inArcs, Crossing.inUnder, Crossing.inOver])
    have htInOpp := hValX.2 tIn (by simp [inArcs, Crossing.inUnder, Crossing.inOver])
    have hmInOpp := hValX.2 mIn (by simp [inArcs, Crossing.inUnder, Crossing.inOver])
    have hbInOpp := hValX.2 bIn (by simp [inArcs, Crossing.inUnder, Crossing.inOver])
    have htOutOpp := hValX.2 tOut ((valid_in_iff_out _ hVX tOut).mpr (by simp [outArcs, Crossing.outUnder, Crossing.outOver]))
    have hmOutOpp := hValX.2 mOut ((valid_in_iff_out _ hVX mOut).mpr (by simp [outArcs, Crossing.outUnder, Crossing.outOver]))
    have hbOutOpp := hValX.2 bOut ((valid_in_iff_out _ hVX bOut).mpr (by simp [outArcs, Crossing.outUnder, Crossing.outOver]))
    cases hTF : c (topE, false) <;> (
      rw [hTF] at hTopOpp
      try dsimp only [Bool.not_true, Bool.not_false] at hTopOpp
      have hTT := hTopOpp
      first
      | (have ⟨hs1, hs2, _⟩ := hCyc.1 True.intro
         have hcMid := (hValX.1 _ (valid_mem_allHalfEdges_of_inArc _ hVX topE (by simp [inArcs, Crossing.inUnder, Crossing.inOver]) _) _ hs1).trans (by first | exact hTF | exact hTT)
         have hcBot := (hValX.1 _ (valid_mem_allHalfEdges_of_inArc _ hVX midE (by simp [inArcs, Crossing.inUnder, Crossing.inOver]) _) _ hs2).trans hcMid
         have hM := color_both_of_halfEdge_val c midE _ _ hMidOpp hcMid
         have hB := color_both_of_halfEdge_val c botE _ _ hBotOpp hcBot
         try dsimp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hM hB
         have hMF := hM.1; have hMT := hM.2; have hBF := hB.1; have hBT := hB.2
         first | have h1 := hCor0 _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h1 := hCor1 _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h1 := hCor2 _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h1 := hCor3 _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
         first | have h2 := hCor0 _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h2 := hCor1 _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h2 := hCor2 _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h2 := hCor3 _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
         first | have h3 := hCor0 _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h3 := hCor1 _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h3 := hCor2 _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h3 := hCor3 _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
         try dsimp only [Bool.not_true, Bool.not_false] at h1 h2 h3
         have htI := color_both_of_halfEdge_val c tIn _ _ htInOpp (by first | exact h1.1 | exact h1.2.1 | exact h1.2.2.1 | exact h1.2.2.2 | exact h2.1 | exact h2.2.1 | exact h2.2.2.1 | exact h2.2.2.2 | exact h3.1 | exact h3.2.1 | exact h3.2.2.1 | exact h3.2.2.2)
         have hmI := color_both_of_halfEdge_val c mIn _ _ hmInOpp (by first | exact h1.1 | exact h1.2.1 | exact h1.2.2.1 | exact h1.2.2.2 | exact h2.1 | exact h2.2.1 | exact h2.2.2.1 | exact h2.2.2.2 | exact h3.1 | exact h3.2.1 | exact h3.2.2.1 | exact h3.2.2.2)
         have hbI := color_both_of_halfEdge_val c bIn _ _ hbInOpp (by first | exact h1.1 | exact h1.2.1 | exact h1.2.2.1 | exact h1.2.2.2 | exact h2.1 | exact h2.2.1 | exact h2.2.2.1 | exact h2.2.2.2 | exact h3.1 | exact h3.2.1 | exact h3.2.2.1 | exact h3.2.2.2)
         have htO := color_both_of_halfEdge_val c tOut _ _ htOutOpp (by first | exact h1.1 | exact h1.2.1 | exact h1.2.2.1 | exact h1.2.2.2 | exact h2.1 | exact h2.2.1 | exact h2.2.2.1 | exact h2.2.2.2 | exact h3.1 | exact h3.2.1 | exact h3.2.2.1 | exact h3.2.2.2)
         have hmO := color_both_of_halfEdge_val c mOut _ _ hmOutOpp (by first | exact h1.1 | exact h1.2.1 | exact h1.2.2.1 | exact h1.2.2.2 | exact h2.1 | exact h2.2.1 | exact h2.2.2.1 | exact h2.2.2.2 | exact h3.1 | exact h3.2.1 | exact h3.2.2.1 | exact h3.2.2.2)
         have hbO := color_both_of_halfEdge_val c bOut _ _ hbOutOpp (by first | exact h1.1 | exact h1.2.1 | exact h1.2.2.1 | exact h1.2.2.2 | exact h2.1 | exact h2.2.1 | exact h2.2.2.1 | exact h2.2.2.2 | exact h3.1 | exact h3.2.1 | exact h3.2.2.1 | exact h3.2.2.2)
         refine ⟨hValY_of_12 ?_ ?_ ?_, ?_, ?_, ?_⟩ <;> (
           simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true,
             hTF, hTT, hMF, hMT, hBF, hBT, htI.1, htI.2, hmI.1, hmI.2, hbI.1, hbI.2, htO.1, htO.2, hmO.1, hmO.2, hbO.1, hbO.2]
           try decide))
      | (have ⟨hs1, hs2, _⟩ := hCyc.2 True.intro
         have hcBot := (hValX.1 _ (valid_mem_allHalfEdges_of_inArc _ hVX topE (by simp [inArcs, Crossing.inUnder, Crossing.inOver]) _) _ hs1).trans (by first | exact hTF | exact hTT)
         have hcMid := (hValX.1 _ (valid_mem_allHalfEdges_of_inArc _ hVX botE (by simp [inArcs, Crossing.inUnder, Crossing.inOver]) _) _ hs2).trans hcBot
         have hM := color_both_of_halfEdge_val c midE _ _ hMidOpp hcMid
         have hB := color_both_of_halfEdge_val c botE _ _ hBotOpp hcBot
         try dsimp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hM hB
         have hMF := hM.1; have hMT := hM.2; have hBF := hB.1; have hBT := hB.2
         first | have h1 := hCor0 _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h1 := hCor1 _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h1 := hCor2 _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h1 := hCor3 _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
         first | have h2 := hCor0 _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h2 := hCor1 _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h2 := hCor2 _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h2 := hCor3 _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
         first | have h3 := hCor0 _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h3 := hCor1 _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h3 := hCor2 _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h3 := hCor3 _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
         try dsimp only [Bool.not_true, Bool.not_false] at h1 h2 h3
         have htI := color_both_of_halfEdge_val c tIn _ _ htInOpp (by first | exact h1.1 | exact h1.2.1 | exact h1.2.2.1 | exact h1.2.2.2 | exact h2.1 | exact h2.2.1 | exact h2.2.2.1 | exact h2.2.2.2 | exact h3.1 | exact h3.2.1 | exact h3.2.2.1 | exact h3.2.2.2)
         have hmI := color_both_of_halfEdge_val c mIn _ _ hmInOpp (by first | exact h1.1 | exact h1.2.1 | exact h1.2.2.1 | exact h1.2.2.2 | exact h2.1 | exact h2.2.1 | exact h2.2.2.1 | exact h2.2.2.2 | exact h3.1 | exact h3.2.1 | exact h3.2.2.1 | exact h3.2.2.2)
         have hbI := color_both_of_halfEdge_val c bIn _ _ hbInOpp (by first | exact h1.1 | exact h1.2.1 | exact h1.2.2.1 | exact h1.2.2.2 | exact h2.1 | exact h2.2.1 | exact h2.2.2.1 | exact h2.2.2.2 | exact h3.1 | exact h3.2.1 | exact h3.2.2.1 | exact h3.2.2.2)
         have htO := color_both_of_halfEdge_val c tOut _ _ htOutOpp (by first | exact h1.1 | exact h1.2.1 | exact h1.2.2.1 | exact h1.2.2.2 | exact h2.1 | exact h2.2.1 | exact h2.2.2.1 | exact h2.2.2.2 | exact h3.1 | exact h3.2.1 | exact h3.2.2.1 | exact h3.2.2.2)
         have hmO := color_both_of_halfEdge_val c mOut _ _ hmOutOpp (by first | exact h1.1 | exact h1.2.1 | exact h1.2.2.1 | exact h1.2.2.2 | exact h2.1 | exact h2.2.1 | exact h2.2.2.1 | exact h2.2.2.2 | exact h3.1 | exact h3.2.1 | exact h3.2.2.1 | exact h3.2.2.2)
         have hbO := color_both_of_halfEdge_val c bOut _ _ hbOutOpp (by first | exact h1.1 | exact h1.2.1 | exact h1.2.2.1 | exact h1.2.2.2 | exact h2.1 | exact h2.2.1 | exact h2.2.2.1 | exact h2.2.2.2 | exact h3.1 | exact h3.2.1 | exact h3.2.2.1 | exact h3.2.2.2)
         refine ⟨hValY_of_12 ?_ ?_ ?_, ?_, ?_, ?_⟩ <;> (
           simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true,
             hTF, hTT, hMF, hMT, hBF, hBT, htI.1, htI.2, hmI.1, hmI.2, hbI.1, hbI.2, htO.1, htO.2, hmO.1, hmO.2, hbO.1, hbO.2]
           try decide)))

/-- Boolean predicate testing whether an arc label is one of the 3 internal R3 edges. -/
def isInt3 (topE midE botE e : Nat) : Bool :=
  (e == topE) || (e == midE) || (e == botE)

theorem isInt3_eq_true_iff (topE midE botE e : Nat) :
    isInt3 topE midE botE e = true ↔ e = topE ∨ e = midE ∨ e = botE := by
  unfold isInt3
  simp only [Bool.or_eq_true]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl (nat_eq_of_beq_pure e topE h)
    · exact Or.inr (Or.inl (nat_eq_of_beq_pure e midE h))
    · exact Or.inr (Or.inr (nat_eq_of_beq_pure e botE h))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl (nat_beq_refl_pure _))
    · exact Or.inl (Or.inr (nat_beq_refl_pure _))
    · exact Or.inr (nat_beq_refl_pure _)

theorem isInt3_eq_false_iff (topE midE botE e : Nat) :
    isInt3 topE midE botE e = false ↔ e ≠ topE ∧ e ≠ midE ∧ e ≠ botE := by
  constructor
  · intro hf
    refine ⟨?_, ?_, ?_⟩ <;> (intro he; have ht := (isInt3_eq_true_iff topE midE botE e).mpr (by first | exact Or.inl he | exact Or.inr (Or.inl he) | exact Or.inr (Or.inr he)); rw [hf] at ht; cases ht)
  · rintro ⟨h1, h2, h3⟩
    cases h : isInt3 topE midE botE e
    · rfl
    · rcases (isInt3_eq_true_iff topE midE botE e).mp h with rfl | rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact absurd rfl h3

/-- Helper: extracting pairwise distinctness of the first 6 elements of a `nodupNat` list. -/
theorem nodupNat_6_ne (a1 a2 a3 a4 a5 a6 : Nat) (l : List Nat)
    (hnd : nodupNat (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l) = true) :
    a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a1 ≠ a5 ∧ a1 ≠ a6 ∧
    a2 ≠ a3 ∧ a2 ≠ a4 ∧ a2 ≠ a5 ∧ a2 ≠ a6 ∧
    a3 ≠ a4 ∧ a3 ≠ a5 ∧ a3 ≠ a6 ∧
    a4 ≠ a5 ∧ a4 ≠ a6 ∧ a5 ≠ a6 := by
  have ⟨h1, r1⟩ := (nodupNat_cons_iff a1 _).mp hnd
  have ⟨h2, r2⟩ := (nodupNat_cons_iff a2 _).mp r1
  have ⟨h3, r3⟩ := (nodupNat_cons_iff a3 _).mp r2
  have ⟨h4, r4⟩ := (nodupNat_cons_iff a4 _).mp r3
  have ⟨h5, _⟩ := (nodupNat_cons_iff a5 _).mp r4
  refine ⟨fun h => h1 (h ▸ List.mem_cons_self ..),
          fun h => h1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          fun h => h1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
          fun h => h1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))),
          fun h => h1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))),
          fun h => h2 (h ▸ List.mem_cons_self ..),
          fun h => h2 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          fun h => h2 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
          fun h => h2 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))),
          fun h => h3 (h ▸ List.mem_cons_self ..),
          fun h => h3 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          fun h => h3 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
          fun h => h4 (h ▸ List.mem_cons_self ..),
          fun h => h4 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          fun h => h5 (h ▸ List.mem_cons_self ..)⟩

theorem mkIO_inUnder (iu ou io oo : Nat) (p : Bool) : (Crossing.mkIO iu ou io oo p).inUnder = iu := by cases p <;> rfl
theorem mkIO_outUnder (iu ou io oo : Nat) (p : Bool) : (Crossing.mkIO iu ou io oo p).outUnder = ou := by cases p <;> rfl
theorem mkIO_inOver (iu ou io oo : Nat) (p : Bool) : (Crossing.mkIO iu ou io oo p).inOver = io := by cases p <;> rfl
theorem mkIO_outOver (iu ou io oo : Nat) (p : Bool) : (Crossing.mkIO iu ou io oo p).outOver = oo := by cases p <;> rfl

/-- Helper: all 6 exterior arcs `{tIn, tOut, mIn, mOut, bIn, bOut}` have `isInt3 = false` (8 cases only!). -/
theorem r3_ext_arcs_not_int
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB) :
    isInt3 topE midE botE tIn = false ∧ isInt3 topE midE botE tOut = false ∧
    isInt3 topE midE botE mIn = false ∧ isInt3 topE midE botE mOut = false ∧
    isInt3 topE midE botE bIn = false ∧ isInt3 topE midE botE bOut = false := by
  have ⟨hni, hno, _⟩ := valid_nodup_in_out hVX
  unfold IsR3Triangle at hR3
  cases tOrd <;> cases mOrd <;> cases bOrd <;> (
    simp only [Bool.false_eq_true, ite_false, ite_true] at hR3
    rcases hR3 with ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [inArcs, outArcs, List.foldr_cons, mkIO_inUnder, mkIO_inOver,
      mkIO_outUnder, mkIO_outOver] at hni hno
    have hi := nodupNat_6_ne _ _ _ _ _ _ _ hni
    have ho := nodupNat_6_ne _ _ _ _ _ _ _ hno
    refine ⟨(isInt3_eq_false_iff ..).mpr ⟨?_, ?_, ?_⟩, (isInt3_eq_false_iff ..).mpr ⟨?_, ?_, ?_⟩,
            (isInt3_eq_false_iff ..).mpr ⟨?_, ?_, ?_⟩, (isInt3_eq_false_iff ..).mpr ⟨?_, ?_, ?_⟩,
            (isInt3_eq_false_iff ..).mpr ⟨?_, ?_, ?_⟩, (isInt3_eq_false_iff ..).mpr ⟨?_, ?_, ?_⟩⟩ <;>
      first | exact hi.1 | exact hi.2.1 | exact hi.2.2.1 | exact hi.2.2.2.1 | exact hi.2.2.2.2.1
            | exact hi.2.2.2.2.2.1 | exact hi.2.2.2.2.2.2.1 | exact hi.2.2.2.2.2.2.2.1 | exact hi.2.2.2.2.2.2.2.2.1
            | exact hi.2.2.2.2.2.2.2.2.2.1 | exact hi.2.2.2.2.2.2.2.2.2.2.1 | exact hi.2.2.2.2.2.2.2.2.2.2.2.1
            | exact hi.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            | exact hi.1.symm | exact hi.2.1.symm | exact hi.2.2.1.symm | exact hi.2.2.2.1.symm | exact hi.2.2.2.2.1.symm
            | exact hi.2.2.2.2.2.1.symm | exact hi.2.2.2.2.2.2.1.symm | exact hi.2.2.2.2.2.2.2.1.symm | exact hi.2.2.2.2.2.2.2.2.1.symm
            | exact hi.2.2.2.2.2.2.2.2.2.1.symm | exact hi.2.2.2.2.2.2.2.2.2.2.1.symm | exact hi.2.2.2.2.2.2.2.2.2.2.2.1.symm
            | exact hi.2.2.2.2.2.2.2.2.2.2.2.2.1.symm | exact hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm | exact hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
            | exact ho.1 | exact ho.2.1 | exact ho.2.2.1 | exact ho.2.2.2.1 | exact ho.2.2.2.2.1
            | exact ho.2.2.2.2.2.1 | exact ho.2.2.2.2.2.2.1 | exact ho.2.2.2.2.2.2.2.1 | exact ho.2.2.2.2.2.2.2.2.1
            | exact ho.2.2.2.2.2.2.2.2.2.1 | exact ho.2.2.2.2.2.2.2.2.2.2.1 | exact ho.2.2.2.2.2.2.2.2.2.2.2.1
            | exact ho.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact ho.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            | exact ho.1.symm | exact ho.2.1.symm | exact ho.2.2.1.symm | exact ho.2.2.2.1.symm | exact ho.2.2.2.2.1.symm
            | exact ho.2.2.2.2.2.1.symm | exact ho.2.2.2.2.2.2.1.symm | exact ho.2.2.2.2.2.2.2.1.symm | exact ho.2.2.2.2.2.2.2.2.1.symm
            | exact ho.2.2.2.2.2.2.2.2.2.1.symm | exact ho.2.2.2.2.2.2.2.2.2.2.1.symm | exact ho.2.2.2.2.2.2.2.2.2.2.2.1.symm
            | exact ho.2.2.2.2.2.2.2.2.2.2.2.2.1.symm | exact ho.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm | exact ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm)

set_option maxHeartbeats 600000 in
/-- **THEOREM (Planar R3 Exterior Step Transport `X → Y` — ALL 16 Planar Cases):**
    Every exterior `faceStep` in `D_X` (length 1 or 2 through the tangle) lifts to `FaceReach` in `D_Y`! -/
theorem r3_planar_ext_step
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB)
    (hPlanar : isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true)
    (hFT : freshIn topE rest = true) (hFM : freshIn midE rest = true) (hFB : freshIn botE rest = true) :
    ∀ a b : HalfEdge, a ∈ allHalfEdges (xTM :: xTB :: xMB :: rest) →
      isInt3 topE midE botE a.1 = false →
      faceStep (xTM :: xTB :: xMB :: rest) a = some b →
      (isInt3 topE midE botE b.1 = false ∧ FaceReach (yTM :: yTB :: yMB :: rest) a b) ∨
      (isInt3 topE midE botE b.1 = true ∧
        ∃ d : HalfEdge, faceStep (xTM :: xTB :: xMB :: rest) b = some d ∧
          isInt3 topE midE botE d.1 = false ∧ FaceReach (yTM :: yTB :: yMB :: rest) a d) := by
  have hExtNe := r3_ext_arcs_not_int hVX hR3
  have hstX1 := valid_faceStep_ccw ⟨xTM :: xTB :: xMB :: rest⟩ hVX xTM (List.mem_cons_self ..)
  have hstX2 := valid_faceStep_ccw ⟨xTM :: xTB :: xMB :: rest⟩ hVX xTB (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hstX3 := valid_faceStep_ccw ⟨xTM :: xTB :: xMB :: rest⟩ hVX xMB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hstY1 := valid_faceStep_ccw ⟨yTM :: yTB :: yMB :: rest⟩ hVY yTM (List.mem_cons_self ..)
  have hstY2 := valid_faceStep_ccw ⟨yTM :: yTB :: yMB :: rest⟩ hVY yTB (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hstY3 := valid_faceStep_ccw ⟨yTM :: yTB :: yMB :: rest⟩ hVY yMB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hIntT : isInt3 topE midE botE topE = true := (isInt3_eq_true_iff ..).mpr (Or.inl rfl)
  have hIntM : isInt3 topE midE botE midE = true := (isInt3_eq_true_iff ..).mpr (Or.inr (Or.inl rfl))
  have hIntB : isInt3 topE midE botE botE = true := (isInt3_eq_true_iff ..).mpr (Or.inr (Or.inr rfl))
  have hRestCase : ∀ a b : HalfEdge, faceStep (xTM :: xTB :: xMB :: rest) a = some b →
      (∃ z ∈ rest, cwNextAtCrossing z (a.1, !a.2) ≠ none) →
      isInt3 topE midE botE b.1 = false ∧ FaceReach (yTM :: yTB :: yMB :: rest) a b := by
    rintro a b hs ⟨z, hz, hne⟩
    have hEq := r3_faceStep_eq_of_mem_rest hVX hVY a z hz hne
    have hUX := valid_halfEdgesUnique ⟨xTM :: xTB :: xMB :: rest⟩ hVX
    have hzX : z ∈ xTM :: xTB :: xMB :: rest :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    have hcw : cwNextAtCrossing z (a.1, !a.2) = some b := by
      unfold faceStep at hs
      rw [cwNextInList_of_mem_unique _ z _ hUX hzX hne] at hs; exact hs
    have hbMem : b ∈ allHalfEdges rest :=
      mem_allHalfEdges_of_mem_xs hz b (cwNextAtCrossing_mem_allHalfEdges z (a.1, !a.2) b hcw)
    refine ⟨(isInt3_eq_false_iff ..).mpr ⟨freshIn_not_mem_allHalfEdges topE rest hFT b hbMem,
              freshIn_not_mem_allHalfEdges midE rest hFM b hbMem,
              freshIn_not_mem_allHalfEdges botE rest hFB b hbMem⟩,
            FaceReach.step (hEq.trans hs) (FaceReach.refl b)⟩
  have hEqOfOpp : ∀ (a u : HalfEdge), (a.1, !a.2) = u → a = (u.1, !u.2) := by
    intro ⟨e, fl⟩ ⟨e', fl'⟩ hu; simp only [Prod.mk.injEq] at hu ⊢
    exact ⟨hu.1, by cases fl <;> cases fl' <;> simp_all⟩
  unfold IsR3Triangle at hR3
  cases tOrd <;> cases mOrd <;> cases bOrd <;> cases pTM <;> cases pTB <;> cases pMB <;>
    (try cases hPlanar) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Crossing.mkIO] at hR3 <;>
    rcases hR3 with ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at hstX1 hstX2 hstX3 hstY1 hstY2 hstY3
    intro a b haMem haExt hs
    have hopp := valid_opp_mem_allHalfEdges _ hVX a haMem
    rcases mem_allHalfEdges_split3 _ _ _ rest (a.1, !a.2) hopp with hm1 | hm2 | hm3 | hrest
    · simp only [allHalfEdges, ccwHalfEdges, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, ite_false, ite_true] at hm1
      rcases hm1 with heq | heq | heq | heq <;> (
        have haEq := hEqOfOpp a _ heq; rw [haEq] at haExt hs ⊢
        simp only [Bool.not_true, Bool.not_false] at haExt hs ⊢
        try (rw [hIntT] at haExt; cases haExt)
        try (rw [hIntM] at haExt; cases haExt)
        try (rw [hIntB] at haExt; cases haExt)
        try (first | rw [hstX1.1] at hs | rw [hstX1.2.1] at hs | rw [hstX1.2.2.1] at hs | rw [hstX1.2.2.2] at hs)
        try cases hs
        try first
          | exact Or.inl ⟨by first | exact hExtNe.1 | exact hExtNe.2.1 | exact hExtNe.2.2.1 | exact hExtNe.2.2.2.1 | exact hExtNe.2.2.2.2.1 | exact hExtNe.2.2.2.2.2,
              FaceReach.step (by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2)
                (FaceReach.step (by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2)
                  (FaceReach.refl _))⟩
          | exact Or.inr ⟨by first | exact hIntT | exact hIntM | exact hIntB, _,
              by first | exact hstX1.1 | exact hstX1.2.1 | exact hstX1.2.2.1 | exact hstX1.2.2.2 | exact hstX2.1 | exact hstX2.2.1 | exact hstX2.2.2.1 | exact hstX2.2.2.2 | exact hstX3.1 | exact hstX3.2.1 | exact hstX3.2.2.1 | exact hstX3.2.2.2,
              by first | exact hExtNe.1 | exact hExtNe.2.1 | exact hExtNe.2.2.1 | exact hExtNe.2.2.2.1 | exact hExtNe.2.2.2.2.1 | exact hExtNe.2.2.2.2.2,
              FaceReach.step (by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2)
                (FaceReach.refl _)⟩)
    · simp only [allHalfEdges, ccwHalfEdges, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, ite_false, ite_true] at hm2
      rcases hm2 with heq | heq | heq | heq <;> (
        have haEq := hEqOfOpp a _ heq; rw [haEq] at haExt hs ⊢
        simp only [Bool.not_true, Bool.not_false] at haExt hs ⊢
        try (rw [hIntT] at haExt; cases haExt)
        try (rw [hIntM] at haExt; cases haExt)
        try (rw [hIntB] at haExt; cases haExt)
        try (first | rw [hstX2.1] at hs | rw [hstX2.2.1] at hs | rw [hstX2.2.2.1] at hs | rw [hstX2.2.2.2] at hs)
        try cases hs
        try first
          | exact Or.inl ⟨by first | exact hExtNe.1 | exact hExtNe.2.1 | exact hExtNe.2.2.1 | exact hExtNe.2.2.2.1 | exact hExtNe.2.2.2.2.1 | exact hExtNe.2.2.2.2.2,
              FaceReach.step (by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2)
                (FaceReach.step (by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2)
                  (FaceReach.refl _))⟩
          | exact Or.inr ⟨by first | exact hIntT | exact hIntM | exact hIntB, _,
              by first | exact hstX1.1 | exact hstX1.2.1 | exact hstX1.2.2.1 | exact hstX1.2.2.2 | exact hstX2.1 | exact hstX2.2.1 | exact hstX2.2.2.1 | exact hstX2.2.2.2 | exact hstX3.1 | exact hstX3.2.1 | exact hstX3.2.2.1 | exact hstX3.2.2.2,
              by first | exact hExtNe.1 | exact hExtNe.2.1 | exact hExtNe.2.2.1 | exact hExtNe.2.2.2.1 | exact hExtNe.2.2.2.2.1 | exact hExtNe.2.2.2.2.2,
              FaceReach.step (by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2)
                (FaceReach.refl _)⟩)
    · simp only [allHalfEdges, ccwHalfEdges, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, ite_false, ite_true] at hm3
      rcases hm3 with heq | heq | heq | heq <;> (
        have haEq := hEqOfOpp a _ heq; rw [haEq] at haExt hs ⊢
        simp only [Bool.not_true, Bool.not_false] at haExt hs ⊢
        try (rw [hIntT] at haExt; cases haExt)
        try (rw [hIntM] at haExt; cases haExt)
        try (rw [hIntB] at haExt; cases haExt)
        try (first | rw [hstX3.1] at hs | rw [hstX3.2.1] at hs | rw [hstX3.2.2.1] at hs | rw [hstX3.2.2.2] at hs)
        try cases hs
        try first
          | exact Or.inl ⟨by first | exact hExtNe.1 | exact hExtNe.2.1 | exact hExtNe.2.2.1 | exact hExtNe.2.2.2.1 | exact hExtNe.2.2.2.2.1 | exact hExtNe.2.2.2.2.2,
              FaceReach.step (by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2)
                (FaceReach.step (by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2)
                  (FaceReach.refl _))⟩
          | exact Or.inr ⟨by first | exact hIntT | exact hIntM | exact hIntB, _,
              by first | exact hstX1.1 | exact hstX1.2.1 | exact hstX1.2.2.1 | exact hstX1.2.2.2 | exact hstX2.1 | exact hstX2.2.1 | exact hstX2.2.2.1 | exact hstX2.2.2.2 | exact hstX3.1 | exact hstX3.2.1 | exact hstX3.2.2.1 | exact hstX3.2.2.2,
              by first | exact hExtNe.1 | exact hExtNe.2.1 | exact hExtNe.2.2.1 | exact hExtNe.2.2.2.1 | exact hExtNe.2.2.2.2.1 | exact hExtNe.2.2.2.2.2,
              FaceReach.step (by first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2)
                (FaceReach.refl _)⟩)
    · exact Or.inl (hRestCase a b hs hrest)

/-- **THEOREM (Exact Exterior `FaceReach` Equivalence Across ALL 16 Planar R3 Moves):** -/
theorem r3_planar_ext_faceReach
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB)
    (hPlanar : isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true)
    (hFT : freshIn topE rest = true) (hFM : freshIn midE rest = true) (hFB : freshIn botE rest = true) :
    ∀ {h₁ h₂ : HalfEdge}, h₁ ∈ allHalfEdges (xTM :: xTB :: xMB :: rest) →
      isInt3 topE midE botE h₁.1 = false → isInt3 topE midE botE h₂.1 = false →
      FaceReach (xTM :: xTB :: xMB :: rest) h₁ h₂ →
      FaceReach (yTM :: yTB :: yMB :: rest) h₁ h₂ := by
  have hStep := r3_planar_ext_step hVX hVY hR3 hPlanar hFT hFM hFB
  have aux : ∀ {u z : HalfEdge}, FaceReach (xTM :: xTB :: xMB :: rest) u z →
      u ∈ allHalfEdges (xTM :: xTB :: xMB :: rest) → isInt3 topE midE botE z.1 = false →
      (isInt3 topE midE botE u.1 = false → FaceReach (yTM :: yTB :: yMB :: rest) u z) ∧
      (∀ a, a ∈ allHalfEdges (xTM :: xTB :: xMB :: rest) → isInt3 topE midE botE a.1 = false →
        faceStep (xTM :: xTB :: xMB :: rest) a = some u → FaceReach (yTM :: yTB :: yMB :: rest) a z) := by
    intro u z hr
    induction hr with
    | refl u =>
      intro _ hzExt
      refine ⟨fun _ => FaceReach.refl u, fun a haMem haExt hs => ?_⟩
      rcases hStep a u haMem haExt hs with ⟨_, hYau⟩ | ⟨huInt, _⟩
      · exact hYau
      · rw [huInt] at hzExt; cases hzExt
    | @step u b z hs hbz ih =>
      intro hmU hzExt
      have ⟨ih1, ih2⟩ := ih (faceStep_mem_allHalfEdges _ u b hs) hzExt
      have hState1 : isInt3 topE midE botE u.1 = false → FaceReach (yTM :: yTB :: yMB :: rest) u z := by
        intro huExt
        rcases hStep u b hmU huExt hs with ⟨hbExt, hYub⟩ | ⟨_, _, _, _, _⟩
        · exact hYub.trans (ih1 hbExt)
        · exact ih2 u hmU huExt hs
      refine ⟨hState1, fun a haMem haExt hsa => ?_⟩
      rcases hStep a u haMem haExt hsa with ⟨huExt, hYau⟩ | ⟨_, d, hud, hdExt, hYad⟩
      · exact hYau.trans (hState1 huExt)
      · rw [hud] at hs; cases hs
        exact hYad.trans (ih1 hdExt)
  intro h₁ h₂ hm₁ he₁ he₂ hr
  exact (aux hr hm₁ he₂).1 he₁

set_option maxHeartbeats 600000 in
/-- **THEOREM (Planar R3 Exact Y-Δ Face Bridge — ALL 16 Planar Cases):**
    In `D_Y`, the three internal half-edges `(hTopX, hMidX, hBotX)` each have unique exterior
    `pre/nxt` neighbors with `faceStep xsX pre = some nxt`, and when `c hTopX = true`,
    `(xTM, xTB, xMB)` pair `{hTopX, hMidX, hBotX}` with `{preB/nxtB}`, `{preM/nxtM}`, `{preT/nxtT}`,
    while `(yTM, yTB, yMB)` pair `(M, T)`, `(B, T)`, `(B, M)` respectively. -/
theorem r3_planar_y_delta_bridge
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB)
    (hPlanar : isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true) :
    let s := xor (xor tOrd mOrd) pTM
    let hTopX : HalfEdge := (topE, xor tOrd (!s))
    let hMidX : HalfEdge := (midE, xor mOrd s)
    let hBotX : HalfEdge := (botE, xor bOrd (!s))
    let xsX := xTM :: xTB :: xMB :: rest
    let xsY := yTM :: yTB :: yMB :: rest
    ∃ preT nxtT preM nxtM preB nxtB : HalfEdge,
      faceStep xsY preT = some hTopX ∧ faceStep xsY hTopX = some nxtT ∧ faceStep xsX preT = some nxtT ∧
      faceStep xsY preM = some hMidX ∧ faceStep xsY hMidX = some nxtM ∧ faceStep xsX preM = some nxtM ∧
      faceStep xsY preB = some hBotX ∧ faceStep xsY hBotX = some nxtB ∧ faceStep xsX preB = some nxtB ∧
      isInt3 topE midE botE preT.1 = false ∧ isInt3 topE midE botE nxtT.1 = false ∧
      isInt3 topE midE botE preM.1 = false ∧ isInt3 topE midE botE nxtM.1 = false ∧
      isInt3 topE midE botE preB.1 = false ∧ isInt3 topE midE botE nxtB.1 = false ∧
      preT ∈ allHalfEdges xsX ∧ nxtT ∈ allHalfEdges xsX ∧
      preM ∈ allHalfEdges xsX ∧ nxtM ∈ allHalfEdges xsX ∧
      preB ∈ allHalfEdges xsX ∧ nxtB ∈ allHalfEdges xsX ∧
      ∀ (c : HalfEdge → Bool), ColoringValid ⟨xsX⟩ c → c hTopX = true →
        let pairOf (x : Crossing) : HalfEdge × HalfEdge :=
          let (h0, h1, h2, h3) := ccwHalfEdges x
          if c h0 then (h0, h2) else (h1, h3)
        let in0 (u : HalfEdge) : Prop := u = hTopX ∨ u = hMidX ∨ u = hBotX
        let inT (u : HalfEdge) : Prop := u = hTopX ∨ u = preT ∨ u = nxtT
        let inM (u : HalfEdge) : Prop := u = hMidX ∨ u = preM ∨ u = nxtM
        let inB (u : HalfEdge) : Prop := u = hBotX ∨ u = preB ∨ u = nxtB
        ((in0 (pairOf xTM).1 ∧ ((pairOf xTM).2 = preB ∨ (pairOf xTM).2 = nxtB)) ∨
         (in0 (pairOf xTM).2 ∧ ((pairOf xTM).1 = preB ∨ (pairOf xTM).1 = nxtB))) ∧
        ((in0 (pairOf xTB).1 ∧ ((pairOf xTB).2 = preM ∨ (pairOf xTB).2 = nxtM)) ∨
         (in0 (pairOf xTB).2 ∧ ((pairOf xTB).1 = preM ∨ (pairOf xTB).1 = nxtM))) ∧
        ((in0 (pairOf xMB).1 ∧ ((pairOf xMB).2 = preT ∨ (pairOf xMB).2 = nxtT)) ∨
         (in0 (pairOf xMB).2 ∧ ((pairOf xMB).1 = preT ∨ (pairOf xMB).1 = nxtT))) ∧
        ((inM (pairOf yTM).1 ∧ inT (pairOf yTM).2) ∨ (inT (pairOf yTM).1 ∧ inM (pairOf yTM).2)) ∧
        ((inB (pairOf yTB).1 ∧ inT (pairOf yTB).2) ∨ (inT (pairOf yTB).1 ∧ inB (pairOf yTB).2)) ∧
        ((inB (pairOf yMB).1 ∧ inM (pairOf yMB).2) ∨ (inM (pairOf yMB).1 ∧ inB (pairOf yMB).2)) := by
  have hExtNe := r3_ext_arcs_not_int hVX hR3
  have hstX1 := valid_faceStep_ccw ⟨xTM :: xTB :: xMB :: rest⟩ hVX xTM (List.mem_cons_self ..)
  have hstX2 := valid_faceStep_ccw ⟨xTM :: xTB :: xMB :: rest⟩ hVX xTB (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hstX3 := valid_faceStep_ccw ⟨xTM :: xTB :: xMB :: rest⟩ hVX xMB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hstY1 := valid_faceStep_ccw ⟨yTM :: yTB :: yMB :: rest⟩ hVY yTM (List.mem_cons_self ..)
  have hstY2 := valid_faceStep_ccw ⟨yTM :: yTB :: yMB :: rest⟩ hVY yTB (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hstY3 := valid_faceStep_ccw ⟨yTM :: yTB :: yMB :: rest⟩ hVY yMB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hCyc := r3_triangle_3gon_cycles hVX hVY hR3 hPlanar
  have hSameAll : ∀ (c : HalfEdge → Bool), ColoringValid ⟨xTM :: xTB :: xMB :: rest⟩ c →
      c (yTM.a, false) = !(c (xTM.a, false)) ∧
      c (yTB.a, false) = !(c (xTB.a, false)) ∧
      c (yMB.a, false) = !(c (xMB.a, false)) := fun c hc =>
    (r3_planar_same_coloring hVX hVY hR3 hPlanar c hc).2
  have hCor0 : ∀ (c : HalfEdge → Bool) (h0 h1 h2 h3 : HalfEdge) (v : Bool),
      (c h0 = !(c h1) ∧ c h0 = c h2 ∧ c h1 = c h3) → c h0 = v →
      c h0 = v ∧ c h1 = !v ∧ c h2 = v ∧ c h3 = !v := by
    intro c h0 h1 h2 h3 v ⟨h01, h02, h13⟩ hv
    cases hc0 : c h0 <;> cases hc1 : c h1 <;> cases hc2 : c h2 <;> cases hc3 : c h3 <;> cases v <;> (
      simp only [hc0, hc1, hc2, hc3, Bool.not_true, Bool.not_false] at h01 h02 h13 hv
      try exact Bool.noConfusion h01
      try exact Bool.noConfusion h02
      try exact Bool.noConfusion h13
      try exact Bool.noConfusion hv
      try exact ⟨rfl, rfl, rfl, rfl⟩)
  have hCor1 : ∀ (c : HalfEdge → Bool) (h0 h1 h2 h3 : HalfEdge) (v : Bool),
      (c h0 = !(c h1) ∧ c h0 = c h2 ∧ c h1 = c h3) → c h1 = v →
      c h0 = !v ∧ c h1 = v ∧ c h2 = !v ∧ c h3 = v := by
    intro c h0 h1 h2 h3 v ⟨h01, h02, h13⟩ hv
    cases hc0 : c h0 <;> cases hc1 : c h1 <;> cases hc2 : c h2 <;> cases hc3 : c h3 <;> cases v <;> (
      simp only [hc0, hc1, hc2, hc3, Bool.not_true, Bool.not_false] at h01 h02 h13 hv
      try exact Bool.noConfusion h01
      try exact Bool.noConfusion h02
      try exact Bool.noConfusion h13
      try exact Bool.noConfusion hv
      try exact ⟨rfl, rfl, rfl, rfl⟩)
  have hCor2 : ∀ (c : HalfEdge → Bool) (h0 h1 h2 h3 : HalfEdge) (v : Bool),
      (c h0 = !(c h1) ∧ c h0 = c h2 ∧ c h1 = c h3) → c h2 = v →
      c h0 = v ∧ c h1 = !v ∧ c h2 = v ∧ c h3 = !v := by
    intro c h0 h1 h2 h3 v ⟨h01, h02, h13⟩ hv
    cases hc0 : c h0 <;> cases hc1 : c h1 <;> cases hc2 : c h2 <;> cases hc3 : c h3 <;> cases v <;> (
      simp only [hc0, hc1, hc2, hc3, Bool.not_true, Bool.not_false] at h01 h02 h13 hv
      try exact Bool.noConfusion h01
      try exact Bool.noConfusion h02
      try exact Bool.noConfusion h13
      try exact Bool.noConfusion hv
      try exact ⟨rfl, rfl, rfl, rfl⟩)
  have hCor3 : ∀ (c : HalfEdge → Bool) (h0 h1 h2 h3 : HalfEdge) (v : Bool),
      (c h0 = !(c h1) ∧ c h0 = c h2 ∧ c h1 = c h3) → c h3 = v →
      c h0 = !v ∧ c h1 = v ∧ c h2 = !v ∧ c h3 = v := by
    intro c h0 h1 h2 h3 v ⟨h01, h02, h13⟩ hv
    cases hc0 : c h0 <;> cases hc1 : c h1 <;> cases hc2 : c h2 <;> cases hc3 : c h3 <;> cases v <;> (
      simp only [hc0, hc1, hc2, hc3, Bool.not_true, Bool.not_false] at h01 h02 h13 hv
      try exact Bool.noConfusion h01
      try exact Bool.noConfusion h02
      try exact Bool.noConfusion h13
      try exact Bool.noConfusion hv
      try exact ⟨rfl, rfl, rfl, rfl⟩)
  unfold IsR3Triangle at hR3
  cases tOrd <;> cases mOrd <;> cases bOrd <;> cases pTM <;> cases pTB <;> cases pMB <;>
    (try cases hPlanar) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Crossing.mkIO] at hR3 <;>
    rcases hR3 with ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at hstX1 hstX2 hstX3 hstY1 hstY2 hstY3
    simp only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true] at hCyc ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 6
    · first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2
    · first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2
    · first | exact hstX1.1 | exact hstX1.2.1 | exact hstX1.2.2.1 | exact hstX1.2.2.2 | exact hstX2.1 | exact hstX2.2.1 | exact hstX2.2.2.1 | exact hstX2.2.2.2 | exact hstX3.1 | exact hstX3.2.1 | exact hstX3.2.2.1 | exact hstX3.2.2.2
    · first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2
    · first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2
    · first | exact hstX1.1 | exact hstX1.2.1 | exact hstX1.2.2.1 | exact hstX1.2.2.2 | exact hstX2.1 | exact hstX2.2.1 | exact hstX2.2.2.1 | exact hstX2.2.2.2 | exact hstX3.1 | exact hstX3.2.1 | exact hstX3.2.2.1 | exact hstX3.2.2.2
    · first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2
    · first | exact hstY1.1 | exact hstY1.2.1 | exact hstY1.2.2.1 | exact hstY1.2.2.2 | exact hstY2.1 | exact hstY2.2.1 | exact hstY2.2.2.1 | exact hstY2.2.2.2 | exact hstY3.1 | exact hstY3.2.1 | exact hstY3.2.2.1 | exact hstY3.2.2.2
    · first | exact hstX1.1 | exact hstX1.2.1 | exact hstX1.2.2.1 | exact hstX1.2.2.2 | exact hstX2.1 | exact hstX2.2.1 | exact hstX2.2.2.1 | exact hstX2.2.2.2 | exact hstX3.1 | exact hstX3.2.1 | exact hstX3.2.2.1 | exact hstX3.2.2.2
    · first | exact hExtNe.1 | exact hExtNe.2.1 | exact hExtNe.2.2.1 | exact hExtNe.2.2.2.1 | exact hExtNe.2.2.2.2.1 | exact hExtNe.2.2.2.2.2
    · first | exact hExtNe.1 | exact hExtNe.2.1 | exact hExtNe.2.2.1 | exact hExtNe.2.2.2.1 | exact hExtNe.2.2.2.2.1 | exact hExtNe.2.2.2.2.2
    · first | exact hExtNe.1 | exact hExtNe.2.1 | exact hExtNe.2.2.1 | exact hExtNe.2.2.2.1 | exact hExtNe.2.2.2.2.1 | exact hExtNe.2.2.2.2.2
    · first | exact hExtNe.1 | exact hExtNe.2.1 | exact hExtNe.2.2.1 | exact hExtNe.2.2.2.1 | exact hExtNe.2.2.2.2.1 | exact hExtNe.2.2.2.2.2
    · first | exact hExtNe.1 | exact hExtNe.2.1 | exact hExtNe.2.2.1 | exact hExtNe.2.2.2.1 | exact hExtNe.2.2.2.2.1 | exact hExtNe.2.2.2.2.2
    · first | exact hExtNe.1 | exact hExtNe.2.1 | exact hExtNe.2.2.1 | exact hExtNe.2.2.2.1 | exact hExtNe.2.2.2.2.1 | exact hExtNe.2.2.2.2.2
    · exact valid_mem_allHalfEdges_of_inArc _ hVX _ (by first | (simp [inArcs, Crossing.inUnder, Crossing.inOver]; done) | (apply (valid_in_iff_out _ hVX _).mpr; simp [outArcs, Crossing.outUnder, Crossing.outOver])) _
    · exact valid_mem_allHalfEdges_of_inArc _ hVX _ (by first | (simp [inArcs, Crossing.inUnder, Crossing.inOver]; done) | (apply (valid_in_iff_out _ hVX _).mpr; simp [outArcs, Crossing.outUnder, Crossing.outOver])) _
    · exact valid_mem_allHalfEdges_of_inArc _ hVX _ (by first | (simp [inArcs, Crossing.inUnder, Crossing.inOver]; done) | (apply (valid_in_iff_out _ hVX _).mpr; simp [outArcs, Crossing.outUnder, Crossing.outOver])) _
    · exact valid_mem_allHalfEdges_of_inArc _ hVX _ (by first | (simp [inArcs, Crossing.inUnder, Crossing.inOver]; done) | (apply (valid_in_iff_out _ hVX _).mpr; simp [outArcs, Crossing.outUnder, Crossing.outOver])) _
    · exact valid_mem_allHalfEdges_of_inArc _ hVX _ (by first | (simp [inArcs, Crossing.inUnder, Crossing.inOver]; done) | (apply (valid_in_iff_out _ hVX _).mpr; simp [outArcs, Crossing.outUnder, Crossing.outOver])) _
    · exact valid_mem_allHalfEdges_of_inArc _ hVX _ (by first | (simp [inArcs, Crossing.inUnder, Crossing.inOver]; done) | (apply (valid_in_iff_out _ hVX _).mpr; simp [outArcs, Crossing.outUnder, Crossing.outOver])) _
    · intro c hValX hcTop
      have hcor1 := valid_coloring_corners _ hVX c hValX _ (List.mem_cons_self ..)
      have hcor2 := valid_coloring_corners _ hVX c hValX _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hcor3 := valid_coloring_corners _ hVX c hValX _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hcor1 hcor2 hcor3
      have hTopOpp := hValX.2 topE (by simp [inArcs, Crossing.inUnder, Crossing.inOver])
      have hMidOpp := hValX.2 midE (by simp [inArcs, Crossing.inUnder, Crossing.inOver])
      have hBotOpp := hValX.2 botE (by simp [inArcs, Crossing.inUnder, Crossing.inOver])
      have ⟨hTF, hTT⟩ := color_both_of_halfEdge_true c topE _ hTopOpp hcTop
      have hFlips := hSameAll c hValX
      first
      | (have ⟨hs1, hs2, _⟩ := hCyc.1 True.intro
         have hcMid := (hValX.1 _ (valid_mem_allHalfEdges_of_inArc _ hVX topE (by simp [inArcs, Crossing.inUnder, Crossing.inOver]) _) _ hs1).trans hcTop
         have hcBot := (hValX.1 _ (valid_mem_allHalfEdges_of_inArc _ hVX midE (by simp [inArcs, Crossing.inUnder, Crossing.inOver]) _) _ hs2).trans hcMid
         have ⟨hMF, hMT⟩ := color_both_of_halfEdge_true c midE _ hMidOpp hcMid
         have ⟨hBF, hBT⟩ := color_both_of_halfEdge_true c botE _ hBotOpp hcBot
         try dsimp only [Bool.not_true, Bool.not_false] at hTF hTT hMF hMT hBF hBT
         first | have h1 := hCor0 c _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h1 := hCor1 c _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h1 := hCor2 c _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h1 := hCor3 c _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
         first | have h2 := hCor0 c _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h2 := hCor1 c _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h2 := hCor2 c _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h2 := hCor3 c _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
         first | have h3 := hCor0 c _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h3 := hCor1 c _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h3 := hCor2 c _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h3 := hCor3 c _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
         try dsimp only [Bool.not_true, Bool.not_false] at h1 h2 h3
         have hy1 := hFlips.1; rw [h1.1] at hy1
         try dsimp only [Bool.not_true, Bool.not_false] at hy1
         simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true,
           h1.1, h2.1, h3.1, hy1, Bool.not_true, Bool.not_false]
         exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)
      | (have ⟨hs1, hs2, _⟩ := hCyc.2 True.intro
         have hcBot := (hValX.1 _ (valid_mem_allHalfEdges_of_inArc _ hVX topE (by simp [inArcs, Crossing.inUnder, Crossing.inOver]) _) _ hs1).trans hcTop
         have hcMid := (hValX.1 _ (valid_mem_allHalfEdges_of_inArc _ hVX botE (by simp [inArcs, Crossing.inUnder, Crossing.inOver]) _) _ hs2).trans hcBot
         have ⟨hMF, hMT⟩ := color_both_of_halfEdge_true c midE _ hMidOpp hcMid
         have ⟨hBF, hBT⟩ := color_both_of_halfEdge_true c botE _ hBotOpp hcBot
         try dsimp only [Bool.not_true, Bool.not_false] at hTF hTT hMF hMT hBF hBT
         first | have h1 := hCor0 c _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h1 := hCor1 c _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h1 := hCor2 c _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h1 := hCor3 c _ _ _ _ _ hcor1 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
         first | have h2 := hCor0 c _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h2 := hCor1 c _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h2 := hCor2 c _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h2 := hCor3 c _ _ _ _ _ hcor2 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
         first | have h3 := hCor0 c _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h3 := hCor1 c _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h3 := hCor2 c _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
               | have h3 := hCor3 c _ _ _ _ _ hcor3 (by first | exact hTF | exact hTT | exact hMF | exact hMT | exact hBF | exact hBT)
         try dsimp only [Bool.not_true, Bool.not_false] at h1 h2 h3
         have hy1 := hFlips.1; rw [h1.1] at hy1
         try dsimp only [Bool.not_true, Bool.not_false] at hy1
         simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true,
           h1.1, h2.1, h3.1, hy1, Bool.not_true, Bool.not_false]
         exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)

/-! ### 2.3 Face-Step Injectivity & Complete Planar `r3_cons` Bidirectional Chart Transport -/

theorem cwNextAtCrossing_inj (x : Crossing) (hDist : CrossingDistinctIO x)
    {u₁ u₂ v : HalfEdge} (h1 : cwNextAtCrossing x u₁ = some v) (h2 : cwNextAtCrossing x u₂ = some v) :
    u₁ = u₂ := by
  rcases x with ⟨a, b, c, d, pos⟩
  rcases hDist with ⟨hin, hout⟩
  cases pos <;> simp only [Crossing.inUnder, Crossing.inOver, Crossing.outUnder, Crossing.outOver,
    Bool.false_eq_true, ite_false, ite_true] at hin hout
  · rw [cwNextAtCrossing_pos_false] at h1 h2
    dby_cases p1 : (u₁ == (a, false)) = true
    · rw [ite_eq_left p1] at h1; cases h1
      have hu1 : u₁ = (a, false) := eq_of_beq p1
      dby_cases q1 : (u₂ == (a, false)) = true
      · exact hu1.trans (eq_of_beq q1).symm
      · rw [ite_eq_right q1] at h2
        dby_cases q2 : (u₂ == (b, false)) = true
        · rw [ite_eq_left q2] at h2; cases h2
        · rw [ite_eq_right q2] at h2
          dby_cases q3 : (u₂ == (c, true)) = true
          · rw [ite_eq_left q3] at h2; cases h2
          · rw [ite_eq_right q3] at h2
            dby_cases q4 : (u₂ == (d, true)) = true
            · rw [ite_eq_left q4] at h2; cases h2; exact False.elim (hout rfl)
            · rw [ite_eq_right q4] at h2; cases h2
    · rw [ite_eq_right p1] at h1
      dby_cases p2 : (u₁ == (b, false)) = true
      · rw [ite_eq_left p2] at h1; cases h1
        have hu1 : u₁ = (b, false) := eq_of_beq p2
        dby_cases q1 : (u₂ == (a, false)) = true
        · rw [ite_eq_left q1] at h2; cases h2
        · rw [ite_eq_right q1] at h2
          dby_cases q2 : (u₂ == (b, false)) = true
          · exact hu1.trans (eq_of_beq q2).symm
          · rw [ite_eq_right q2] at h2
            dby_cases q3 : (u₂ == (c, true)) = true
            · rw [ite_eq_left q3] at h2; cases h2; exact False.elim (hin rfl)
            · rw [ite_eq_right q3] at h2
              dby_cases q4 : (u₂ == (d, true)) = true
              · rw [ite_eq_left q4] at h2; cases h2
              · rw [ite_eq_right q4] at h2; cases h2
      · rw [ite_eq_right p2] at h1
        dby_cases p3 : (u₁ == (c, true)) = true
        · rw [ite_eq_left p3] at h1; cases h1
          have hu1 : u₁ = (c, true) := eq_of_beq p3
          dby_cases q1 : (u₂ == (a, false)) = true
          · rw [ite_eq_left q1] at h2; cases h2
          · rw [ite_eq_right q1] at h2
            dby_cases q2 : (u₂ == (b, false)) = true
            · rw [ite_eq_left q2] at h2; cases h2; exact False.elim (hin rfl)
            · rw [ite_eq_right q2] at h2
              dby_cases q3 : (u₂ == (c, true)) = true
              · exact hu1.trans (eq_of_beq q3).symm
              · rw [ite_eq_right q3] at h2
                dby_cases q4 : (u₂ == (d, true)) = true
                · rw [ite_eq_left q4] at h2; cases h2
                · rw [ite_eq_right q4] at h2; cases h2
        · rw [ite_eq_right p3] at h1
          dby_cases p4 : (u₁ == (d, true)) = true
          · rw [ite_eq_left p4] at h1; cases h1
            have hu1 : u₁ = (d, true) := eq_of_beq p4
            dby_cases q1 : (u₂ == (a, false)) = true
            · rw [ite_eq_left q1] at h2; cases h2; exact False.elim (hout rfl)
            · rw [ite_eq_right q1] at h2
              dby_cases q2 : (u₂ == (b, false)) = true
              · rw [ite_eq_left q2] at h2; cases h2
              · rw [ite_eq_right q2] at h2
                dby_cases q3 : (u₂ == (c, true)) = true
                · rw [ite_eq_left q3] at h2; cases h2
                · rw [ite_eq_right q3] at h2
                  dby_cases q4 : (u₂ == (d, true)) = true
                  · exact hu1.trans (eq_of_beq q4).symm
                  · rw [ite_eq_right q4] at h2; cases h2
          · rw [ite_eq_right p4] at h1; cases h1
  · rw [cwNextAtCrossing_pos_true] at h1 h2
    dby_cases p1 : (u₁ == (a, false)) = true
    · rw [ite_eq_left p1] at h1; cases h1
      have hu1 : u₁ = (a, false) := eq_of_beq p1
      dby_cases q1 : (u₂ == (a, false)) = true
      · exact hu1.trans (eq_of_beq q1).symm
      · rw [ite_eq_right q1] at h2
        dby_cases q2 : (u₂ == (b, true)) = true
        · rw [ite_eq_left q2] at h2; cases h2; exact False.elim (hin rfl)
        · rw [ite_eq_right q2] at h2
          dby_cases q3 : (u₂ == (c, true)) = true
          · rw [ite_eq_left q3] at h2; cases h2
          · rw [ite_eq_right q3] at h2
            dby_cases q4 : (u₂ == (d, false)) = true
            · rw [ite_eq_left q4] at h2; cases h2
            · rw [ite_eq_right q4] at h2; cases h2
    · rw [ite_eq_right p1] at h1
      dby_cases p2 : (u₁ == (b, true)) = true
      · rw [ite_eq_left p2] at h1; cases h1
        have hu1 : u₁ = (b, true) := eq_of_beq p2
        dby_cases q1 : (u₂ == (a, false)) = true
        · rw [ite_eq_left q1] at h2; cases h2; exact False.elim (hin rfl)
        · rw [ite_eq_right q1] at h2
          dby_cases q2 : (u₂ == (b, true)) = true
          · exact hu1.trans (eq_of_beq q2).symm
          · rw [ite_eq_right q2] at h2
            dby_cases q3 : (u₂ == (c, true)) = true
            · rw [ite_eq_left q3] at h2; cases h2
            · rw [ite_eq_right q3] at h2
              dby_cases q4 : (u₂ == (d, false)) = true
              · rw [ite_eq_left q4] at h2; cases h2
              · rw [ite_eq_right q4] at h2; cases h2
      · rw [ite_eq_right p2] at h1
        dby_cases p3 : (u₁ == (c, true)) = true
        · rw [ite_eq_left p3] at h1; cases h1
          have hu1 : u₁ = (c, true) := eq_of_beq p3
          dby_cases q1 : (u₂ == (a, false)) = true
          · rw [ite_eq_left q1] at h2; cases h2
          · rw [ite_eq_right q1] at h2
            dby_cases q2 : (u₂ == (b, true)) = true
            · rw [ite_eq_left q2] at h2; cases h2
            · rw [ite_eq_right q2] at h2
              dby_cases q3 : (u₂ == (c, true)) = true
              · exact hu1.trans (eq_of_beq q3).symm
              · rw [ite_eq_right q3] at h2
                dby_cases q4 : (u₂ == (d, false)) = true
                · rw [ite_eq_left q4] at h2; cases h2; exact False.elim (hout rfl)
                · rw [ite_eq_right q4] at h2; cases h2
        · rw [ite_eq_right p3] at h1
          dby_cases p4 : (u₁ == (d, false)) = true
          · rw [ite_eq_left p4] at h1; cases h1
            have hu1 : u₁ = (d, false) := eq_of_beq p4
            dby_cases q1 : (u₂ == (a, false)) = true
            · rw [ite_eq_left q1] at h2; cases h2
            · rw [ite_eq_right q1] at h2
              dby_cases q2 : (u₂ == (b, true)) = true
              · rw [ite_eq_left q2] at h2; cases h2
              · rw [ite_eq_right q2] at h2
                dby_cases q3 : (u₂ == (c, true)) = true
                · rw [ite_eq_left q3] at h2; cases h2; exact False.elim (hout rfl)
                · rw [ite_eq_right q3] at h2
                  dby_cases q4 : (u₂ == (d, false)) = true
                  · exact hu1.trans (eq_of_beq q4).symm
                  · rw [ite_eq_right q4] at h2; cases h2
          · rw [ite_eq_right p4] at h1; cases h1

theorem cwNextInList_mem_allHalfEdges : ∀ (xs : List Crossing) (u v : HalfEdge),
    cwNextInList xs u = some v → v ∈ allHalfEdges xs
  | [], _, _, h => by cases h
  | x :: rest, u, v, h => by
    unfold cwNextInList at h
    cases hx : cwNextAtCrossing x u with
    | some nxt =>
      rw [hx] at h; cases h
      have hm := cwNextAtCrossing_mem_allHalfEdges x u v hx
      simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | none =>
      rw [hx] at h
      simp only [allHalfEdges, List.foldr_cons, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (cwNextInList_mem_allHalfEdges rest u v h))))

theorem mem_allHalfEdges_iff_in_out : ∀ (xs : List Crossing) (h : HalfEdge),
    h ∈ allHalfEdges xs ↔ (if h.2 then h.1 ∈ outArcs xs else h.1 ∈ inArcs xs)
  | [], ⟨e, fl⟩ => by cases fl <;> simp [allHalfEdges, inArcs, outArcs]
  | x :: rest, ⟨e, fl⟩ => by
    have ih := mem_allHalfEdges_iff_in_out rest ⟨e, fl⟩
    rcases x with ⟨a, b, c, d, pos⟩
    cases pos <;> cases fl <;>
      simp only [allHalfEdges, ccwHalfEdges, inArcs, outArcs, Crossing.inUnder, Crossing.inOver,
        Crossing.outUnder, Crossing.outOver, List.foldr_cons, List.mem_cons,
        Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, Prod.mk.injEq, and_true, and_false, false_or] at ih ⊢
    all_goals
      first
      | exact ⟨fun h => by rcases h with h1 | h2 | hr; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (ih.mp hr)),
               fun h => by rcases h with h1 | h2 | hr; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (ih.mpr hr))⟩
      | exact ⟨fun h => by rcases h with h1 | h2 | hr; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr (ih.mp hr)),
               fun h => by rcases h with h1 | h2 | hr; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr (ih.mpr hr))⟩

theorem cwNextInList_inj : ∀ (xs : List Crossing),
    nodupNat (inArcs xs) = true → nodupNat (outArcs xs) = true →
    ∀ {u₁ u₂ v : HalfEdge}, cwNextInList xs u₁ = some v → cwNextInList xs u₂ = some v → u₁ = u₂
  | [], _, _, _, _, _, h1, _ => by cases h1
  | x :: rest, hni, hno, u₁, u₂, v, h1, h2 => by
    simp only [inArcs, outArcs, List.foldr_cons, nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at hni hno
    rcases hni with ⟨hni1, hni2, hniR⟩
    rcases hno with ⟨hno1, hno2, hnoR⟩
    have hDist : CrossingDistinctIO x := by
      refine ⟨fun heq => ?_, fun heq => ?_⟩
      · have hmem : x.inUnder ∈ x.inOver :: inArcs rest := by rw [heq]; exact List.mem_cons_self ..
        have hc := List.contains_iff_mem.mpr hmem
        dsimp only [inArcs] at hc; rw [hc] at hni1; cases hni1
      · have hmem : x.outUnder ∈ x.outOver :: outArcs rest := by rw [heq]; exact List.mem_cons_self ..
        have hc := List.contains_iff_mem.mpr hmem
        dsimp only [outArcs] at hc; rw [hc] at hno1; cases hno1
    have hDisj : ∀ w, w ∈ allHalfEdges [x] → w ∈ allHalfEdges rest → False := by
      intro ⟨e, fl⟩ hmx hmr
      have hmx' := (mem_allHalfEdges_iff_in_out [x] (e, fl)).mp hmx
      have hmr' := (mem_allHalfEdges_iff_in_out rest (e, fl)).mp hmr
      cases fl <;> simp only [inArcs, outArcs, List.foldr_cons, List.foldr_nil, List.mem_cons,
        List.not_mem_nil, or_false, Bool.false_eq_true, ite_false, ite_true] at hmx' hmr'
      · rcases hmx' with rfl | rfl
        · rw [List.contains_iff_mem.mpr (List.mem_cons_of_mem _ hmr')] at hni1; cases hni1
        · rw [List.contains_iff_mem.mpr hmr'] at hni2; cases hni2
      · rcases hmx' with rfl | rfl
        · rw [List.contains_iff_mem.mpr (List.mem_cons_of_mem _ hmr')] at hno1; cases hno1
        · rw [List.contains_iff_mem.mpr hmr'] at hno2; cases hno2
    unfold cwNextInList at h1 h2
    cases hx1 : cwNextAtCrossing x u₁ with
    | some v1 =>
      rw [hx1] at h1; cases h1
      cases hx2 : cwNextAtCrossing x u₂ with
      | some v2 =>
        rw [hx2] at h2; cases h2
        exact cwNextAtCrossing_inj x hDist hx1 hx2
      | none =>
        rw [hx2] at h2
        exact False.elim (hDisj v (cwNextAtCrossing_mem_allHalfEdges x u₁ v hx1)
          (cwNextInList_mem_allHalfEdges rest u₂ v h2))
    | none =>
      rw [hx1] at h1
      cases hx2 : cwNextAtCrossing x u₂ with
      | some v2 =>
        rw [hx2] at h2; cases h2
        exact False.elim (hDisj v (cwNextAtCrossing_mem_allHalfEdges x u₂ v hx2)
          (cwNextInList_mem_allHalfEdges rest u₁ v h1))
      | none =>
        rw [hx2] at h2
        exact cwNextInList_inj rest hniR hnoR h1 h2

/-- **THEOREM (`faceStep` Injectivity on Valid Diagrams):** -/
theorem valid_faceStep_inj (D : Diagram) (hV : D.Valid) {h₁ h₂ h' : HalfEdge}
    (hs1 : faceStep D.xs h₁ = some h') (hs2 : faceStep D.xs h₂ = some h') : h₁ = h₂ := by
  rcases D with ⟨xs⟩
  cases xs with
  | nil => cases hs1
  | cons x0 rest =>
    have hV' := hV
    simp only [Diagram.Valid, Diagram.isValid, Bool.and_eq_true] at hV'
    have hOpp := cwNextInList_inj (x0 :: rest) hV'.1.1.1.1 hV'.1.1.1.2 hs1 hs2
    rcases h₁ with ⟨e1, f1⟩; rcases h₂ with ⟨e2, f2⟩
    injection hOpp with he hf
    subst he
    cases f1 <;> cases f2 <;> (try simp only [Bool.not_true, Bool.not_false] at hf) <;> try cases hf <;> rfl

/-- Helper: if `η₁² = η₂² = η₃² = 1` and `ε = η₁ + η₂ + η₃` satisfies `ε² = 1`, then
    `ε * η₂ * η₃ = -η₁`, `ε * η₁ * η₃ = -η₂`, and `ε * η₁ * η₂ = -η₃`. -/
theorem y_delta_sign_triple (η₁ η₂ η₃ : Int)
    (h1 : η₁ * η₁ = 1) (h2 : η₂ * η₂ = 1) (h3 : η₃ * η₃ = 1)
    (hs : (η₁ + η₂ + η₃) * (η₁ + η₂ + η₃) = 1) :
    (η₁ + η₂ + η₃) * η₂ * η₃ = -η₁ ∧
    (η₁ + η₂ + η₃) * η₁ * η₃ = -η₂ ∧
    (η₁ + η₂ + η₃) * η₁ * η₂ = -η₃ := by
  have hpm : ∀ x : Int, x * x = 1 → x = 1 ∨ x = -1 := by
    intro x hx
    have h0 : (x - 1) * (x + 1) = 0 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul, hx]; omega
    rcases Int.mul_eq_zero.mp h0 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases hpm η₁ h1 with rfl | rfl <;>
  rcases hpm η₂ h2 with rfl | rfl <;>
  rcases hpm η₃ h3 with rfl | rfl <;>
    (try (exfalso; omega)) <;> decide

/-- Helper: if `c` is valid on `D_X` and `c hTopX = c hMidX = c hBotX = true`, then any internal
    Black half-edge of `(topE, midE, botE)` is one of `hTopX, hMidX, hBotX`. -/
theorem r3_int_black_mem {topE midE botE : Nat} {fT fM fB : Bool} (c : HalfEdge → Bool)
    (hOppT : c (topE, true) = !(c (topE, false)))
    (hOppM : c (midE, true) = !(c (midE, false)))
    (hOppB : c (botE, true) = !(c (botE, false)))
    (hcT : c (topE, fT) = true) (hcM : c (midE, fM) = true) (hcB : c (botE, fB) = true)
    (h : HalfEdge) (hint : isInt3 topE midE botE h.1 = true) (hch : c h = true) :
    h = (topE, fT) ∨ h = (midE, fM) ∨ h = (botE, fB) := by
  rcases h with ⟨e, fl⟩
  rcases (isInt3_eq_true_iff topE midE botE e).mp hint with rfl | rfl | rfl
  · left
    have ⟨hF, hT⟩ := color_both_of_halfEdge_true c e fT hOppT hcT
    cases fl <;> cases fT <;> simp only [Bool.not_true, Bool.not_false] at hF hT <;>
      first | rfl | (rw [hF] at hch; cases hch) | (rw [hT] at hch; cases hch)
  · right; left
    have ⟨hF, hT⟩ := color_both_of_halfEdge_true c e fM hOppM hcM
    cases fl <;> cases fM <;> simp only [Bool.not_true, Bool.not_false] at hF hT <;>
      first | rfl | (rw [hF] at hch; cases hch) | (rw [hT] at hch; cases hch)
  · right; right
    have ⟨hF, hT⟩ := color_both_of_halfEdge_true c e fB hOppB hcB
    cases fl <;> cases fB <;> simp only [Bool.not_true, Bool.not_false] at hF hT <;>
      first | rfl | (rw [hF] at hch; cases hch) | (rw [hT] at hch; cases hch)

/-- **THEOREM (Planar `r3_cons` Forward — Black 3-Gon Case, ALL 16 Planar Tuples):**
    Eliminates the Black 3-gon face `b0` (`ch'.m = ch.m - 1`), constructs the exact exterior
    `BlackChart D_Y c`, and proves `chartGLSig sylvesterSigLaws D_Y c ch' = chartGLSig sylvesterSigLaws D_X c ch`! -/
theorem r3_cons_planar_black_glSig
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB)
    (hFT : freshIn topE rest = true) (hFM : freshIn midE rest = true) (hFB : freshIn botE rest = true)
    (hPlanar : isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨xTM :: xTB :: xMB :: rest⟩ c)
    (hValX : ColoringValid ⟨xTM :: xTB :: xMB :: rest⟩ c)
    (hcTop : c (topE, xor tOrd (!(xor (xor tOrd mOrd) pTM))) = true) :
    ∃ ch' : BlackChart ⟨yTM :: yTB :: yMB :: rest⟩ c,
      ColoringValid ⟨yTM :: yTB :: yMB :: rest⟩ c ∧
      ch'.m = ch.m - 1 ∧
      (∀ h, isInt3 topE midE botE h.1 = false →
        ch'.fId h = swapIdx (ch.fId (topE, xor tOrd (!(xor (xor tOrd mOrd) pTM)))) (ch.m - 1) (ch.fId h)) ∧
      chartGLSig sylvesterSigLaws ⟨yTM :: yTB :: yMB :: rest⟩ c ch' =
        chartGLSig sylvesterSigLaws ⟨xTM :: xTB :: xMB :: rest⟩ c ch := by
  let xsX := xTM :: xTB :: xMB :: rest
  let xsY := yTM :: yTB :: yMB :: rest
  let s := xor (xor tOrd mOrd) pTM
  let hTopX : HalfEdge := (topE, xor tOrd (!s))
  let hMidX : HalfEdge := (midE, xor mOrd s)
  let hBotX : HalfEdge := (botE, xor bOrd (!s))
  have ⟨hValY, hFlips⟩ := r3_planar_same_coloring hVX hVY hR3 hPlanar c hValX
  have hLoc := r3_triangle_local_structure hVX hVY hR3 hPlanar
  have hCyc := hLoc.1
  have hLocal := hLoc.2 c c hValX hcTop hFlips.1 hFlips.2.1 hFlips.2.2
  have hTopIn : topE ∈ inArcs xsX := by
    have h := hR3
    unfold IsR3Triangle at h
    cases tOrd <;> cases pTM <;> cases pTB <;> simp only [Bool.false_eq_true, ite_false, ite_true, Crossing.mkIO] at h <;>
      rcases h with ⟨_, _, _, rfl, rfl, rfl, _, _, _⟩ <;> simp [xsX, inArcs, Crossing.inUnder, Crossing.inOver]
  have hMidIn : midE ∈ inArcs xsX := by
    have h := hR3
    unfold IsR3Triangle at h
    cases mOrd <;> cases pTM <;> cases pMB <;> simp only [Bool.false_eq_true, ite_false, ite_true, Crossing.mkIO] at h <;>
      rcases h with ⟨_, _, _, rfl, rfl, rfl, _, _, _⟩ <;> simp [xsX, inArcs, Crossing.inUnder, Crossing.inOver]
  have hBotIn : botE ∈ inArcs xsX := by
    have h := hR3
    unfold IsR3Triangle at h
    cases bOrd <;> cases pTB <;> cases pMB <;> simp only [Bool.false_eq_true, ite_false, ite_true, Crossing.mkIO] at h <;>
      rcases h with ⟨_, _, _, rfl, rfl, rfl, _, _, _⟩ <;> simp [xsX, inArcs, Crossing.inUnder, Crossing.inOver]
  have hTopMemX : hTopX ∈ allHalfEdges xsX := valid_mem_allHalfEdges_of_inArc ⟨xsX⟩ hVX topE hTopIn hTopX.2
  have hMidMemX : hMidX ∈ allHalfEdges xsX := valid_mem_allHalfEdges_of_inArc ⟨xsX⟩ hVX midE hMidIn hMidX.2
  have hBotMemX : hBotX ∈ allHalfEdges xsX := valid_mem_allHalfEdges_of_inArc ⟨xsX⟩ hVX botE hBotIn hBotX.2
  have h3gonSteps : (c hMidX = true ∧ c hBotX = true) ∧
      (ch.fId hMidX = ch.fId hTopX ∧ ch.fId hBotX = ch.fId hTopX) ∧
      (∀ {h : HalfEdge}, FaceReach xsX hTopX h → h = hTopX ∨ h = hMidX ∨ h = hBotX) := by
    have hIsol : ∀ (hs1 : faceStep xsX hTopX = some hMidX ∧ faceStep xsX hMidX = some hBotX ∧ faceStep xsX hBotX = some hTopX),
        ∀ {a b : HalfEdge}, FaceReach xsX a b → (a = hTopX ∨ a = hMidX ∨ a = hBotX) → (b = hTopX ∨ b = hMidX ∨ b = hBotX) := by
      intro ⟨s1, s2, s3⟩ a b hr
      induction hr with
      | refl _ => exact id
      | @step p q r hs _ ih =>
        rintro (rfl | rfl | rfl)
        · rw [s1] at hs; cases hs; exact ih (Or.inr (Or.inl rfl))
        · rw [s2] at hs; cases hs; exact ih (Or.inr (Or.inr rfl))
        · rw [s3] at hs; cases hs; exact ih (Or.inl rfl)
    have hIsol' : ∀ (hs1 : faceStep xsX hTopX = some hBotX ∧ faceStep xsX hBotX = some hMidX ∧ faceStep xsX hMidX = some hTopX),
        ∀ {a b : HalfEdge}, FaceReach xsX a b → (a = hTopX ∨ a = hMidX ∨ a = hBotX) → (b = hTopX ∨ b = hMidX ∨ b = hBotX) := by
      intro ⟨s1, s2, s3⟩ a b hr
      induction hr with
      | refl _ => exact id
      | @step p q r hs _ ih =>
        rintro (rfl | rfl | rfl)
        · rw [s1] at hs; cases hs; exact ih (Or.inr (Or.inr rfl))
        · rw [s3] at hs; cases hs; exact ih (Or.inl rfl)
        · rw [s2] at hs; cases hs; exact ih (Or.inr (Or.inl rfl))
    cases hs : s
    · have ⟨s1, s2, s3, _⟩ := hCyc.1 hs
      have hcM : c hMidX = true := (hValX.1 hTopX hTopMemX hMidX s1).trans hcTop
      have hcB : c hBotX = true := (hValX.1 hMidX hMidMemX hBotX s2).trans hcM
      have hfM : ch.fId hMidX = ch.fId hTopX := ch.step_eq hTopX hTopMemX hMidX s1 hcTop
      have hfB : ch.fId hBotX = ch.fId hTopX := (ch.step_eq hMidX hMidMemX hBotX s2 hcM).trans hfM
      exact ⟨⟨hcM, hcB⟩, ⟨hfM, hfB⟩, fun hr => hIsol ⟨s1, s2, s3⟩ hr (Or.inl rfl)⟩
    · have ⟨s1, s2, s3, _⟩ := hCyc.2 hs
      have hcB : c hBotX = true := (hValX.1 hTopX hTopMemX hBotX s1).trans hcTop
      have hcM : c hMidX = true := (hValX.1 hBotX hBotMemX hMidX s2).trans hcB
      have hfB : ch.fId hBotX = ch.fId hTopX := ch.step_eq hTopX hTopMemX hBotX s1 hcTop
      have hfM : ch.fId hMidX = ch.fId hTopX := (ch.step_eq hBotX hBotMemX hMidX s2 hcB).trans hfB
      exact ⟨⟨hcM, hcB⟩, ⟨hfM, hfB⟩, fun hr => hIsol' ⟨s1, s2, s3⟩ hr (Or.inl rfl)⟩
  rcases h3gonSteps with ⟨⟨hcMid, hcBot⟩, ⟨hfMid, hfBot⟩, h3gonIsol⟩
  rcases r3_planar_y_delta_bridge hVX hVY hR3 hPlanar with
    ⟨preT, nxtT, preM, nxtM, preB, nxtB,
     hYpT, hYnT, hXpT, hYpM, hYnM, hXpM, hYpB, hYnB, hXpB,
     hePreT, heNxtT, hePreM, heNxtM, hePreB, heNxtB,
     hmPreT, hmNxtT, hmPreM, hmNxtM, hmPreB, hmNxtB, hPairFn⟩
  have hPair := hPairFn c hValX hcTop
  have hMemIff := r3_allHalfEdges_iff hVX hVY hR3
  have hcPreT : c preT = true := by
    have := hValY.1 preT ((hMemIff preT).mpr hmPreT) hTopX hYpT
    rw [hcTop] at this; exact this.symm
  have hcNxtT : c nxtT = true := (hValX.1 preT hmPreT nxtT hXpT).trans hcPreT
  have hcPreM : c preM = true := by
    have := hValY.1 preM ((hMemIff preM).mpr hmPreM) hMidX hYpM
    rw [hcMid] at this; exact this.symm
  have hcNxtM : c nxtM = true := (hValX.1 preM hmPreM nxtM hXpM).trans hcPreM
  have hcPreB : c preB = true := by
    have := hValY.1 preB ((hMemIff preB).mpr hmPreB) hBotX hYpB
    rw [hcBot] at this; exact this.symm
  have hcNxtB : c nxtB = true := (hValX.1 preB hmPreB nxtB hXpB).trans hcPreB
  let b0 := ch.fId hTopX
  have hb0Lt : b0 < ch.m := ch.lt hTopX hTopMemX hcTop
  have hExtNeB0 : ∀ h ∈ allHalfEdges xsX, isInt3 topE midE botE h.1 = false → c h = true → ch.fId h ≠ b0 := by
    intro h hm he hc hEq
    have hr := ch.distinct_faces hTopX hTopMemX h hm hcTop hc hEq.symm
    rcases h3gonIsol hr with rfl | rfl | rfl
    · rw [(isInt3_eq_true_iff topE midE botE topE).mpr (Or.inl rfl)] at he; cases he
    · rw [(isInt3_eq_true_iff topE midE botE midE).mpr (Or.inr (Or.inl rfl))] at he; cases he
    · rw [(isInt3_eq_true_iff topE midE botE botE).mpr (Or.inr (Or.inr rfl))] at he; cases he
  have hPreTLt : ch.fId preT < ch.m := ch.lt preT hmPreT hcPreT
  have hPreTNe0 : ch.fId preT ≠ b0 := hExtNeB0 preT hmPreT hePreT hcPreT
  have hmGe2 : 2 ≤ ch.m := by omega
  let n := ch.m - 1
  have hmn : ch.m = n + 1 := by omega
  let sw : Nat → Nat := swapIdx b0 n
  have hSwLt : ∀ x, x < ch.m → x ≠ b0 → sw x < n := by
    intro x hlt hne
    unfold sw swapIdx
    dby_cases h : x = n
    · rw [ite_eq_right hne, ite_eq_left h]; omega
    · rw [ite_eq_right hne, ite_eq_right h]; omega
  have hReachXY : ∀ h₁ h₂, h₁ ∈ allHalfEdges xsX →
      isInt3 topE midE botE h₁.1 = false → isInt3 topE midE botE h₂.1 = false →
      FaceReach xsX h₁ h₂ → FaceReach xsY h₁ h₂ := fun _ _ =>
    r3_planar_ext_faceReach hVX hVY hR3 hPlanar hFT hFM hFB
  have hReachYX : ∀ h₁ h₂, h₁ ∈ allHalfEdges xsY →
      isInt3 topE midE botE h₁.1 = false → isInt3 topE midE botE h₂.1 = false →
      FaceReach xsY h₁ h₂ → FaceReach xsX h₁ h₂ := fun _ _ =>
    r3_planar_ext_faceReach hVY hVX (isR3Triangle_symm hR3)
      (by rw [isPlanarR3Tuple_not]; exact hPlanar) hFT hFM hFB
  let projY (h : HalfEdge) : HalfEdge :=
    if isInt3 topE midE botE h.1 then (faceStep xsY h).getD h else h
  have hIntBlack : ∀ h, isInt3 topE midE botE h.1 = true → c h = true →
      h = hTopX ∨ h = hMidX ∨ h = hBotX :=
    r3_int_black_mem c (hValX.2 topE hTopIn) (hValX.2 midE hMidIn) (hValX.2 botE hBotIn) hcTop hcMid hcBot
  have hProjSpec : ∀ h ∈ allHalfEdges xsY, c h = true →
      projY h ∈ allHalfEdges xsX ∧ isInt3 topE midE botE (projY h).1 = false ∧
      c (projY h) = true ∧ FaceReach xsY h (projY h) := by
    intro h hm hch
    dsimp only [projY]
    cases hi : isInt3 topE midE botE h.1
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨(hMemIff h).mp hm, hi, hch, FaceReach.refl h⟩
    · simp only [ite_true]
      rcases hIntBlack h hi hch with rfl | rfl | rfl
      · rw [hYnT]; exact ⟨hmNxtT, heNxtT, hcNxtT, FaceReach.step hYnT (FaceReach.refl _)⟩
      · rw [hYnM]; exact ⟨hmNxtM, heNxtM, hcNxtM, FaceReach.step hYnM (FaceReach.refl _)⟩
      · rw [hYnB]; exact ⟨hmNxtB, heNxtB, hcNxtB, FaceReach.step hYnB (FaceReach.refl _)⟩
  let ch' : BlackChart ⟨xsY⟩ c :=
    { m := n
      fId := fun h => sw (ch.fId (projY h))
      lt := fun h hm hch => by
        have ⟨hmX, heX, hcX, _⟩ := hProjSpec h hm hch
        exact hSwLt _ (ch.lt _ hmX hcX) (hExtNeB0 _ hmX heX hcX)
      step_eq := fun h hm h' hs hch => by
        apply congrArg sw
        have hch' : c h' = true := (hValY.1 h hm h' hs).trans hch
        cases hi : isInt3 topE midE botE h.1
        · cases hi' : isInt3 topE midE botE h'.1
          ·
            dsimp only [projY]
            rw [hi, hi']; simp only [Bool.false_eq_true, ite_false]
            have hrX := hReachYX h h' hm hi hi' (FaceReach.step hs (FaceReach.refl h'))
            exact blackChart_faceReach hValX ch ((hMemIff h).mp hm) hch hrX
          ·
            dsimp only [projY]
            rw [hi, hi']; simp only [Bool.false_eq_true, ite_false, ite_true]
            rcases hIntBlack h' hi' hch' with rfl | rfl | rfl
            · have hEq := valid_faceStep_inj ⟨xsY⟩ hVY hs hYpT
              rw [hEq, hYnT]; exact ch.step_eq preT hmPreT nxtT hXpT hcPreT
            · have hEq := valid_faceStep_inj ⟨xsY⟩ hVY hs hYpM
              rw [hEq, hYnM]; exact ch.step_eq preM hmPreM nxtM hXpM hcPreM
            · have hEq := valid_faceStep_inj ⟨xsY⟩ hVY hs hYpB
              rw [hEq, hYnB]; exact ch.step_eq preB hmPreB nxtB hXpB hcPreB
        ·
          dsimp only [projY]
          rcases hIntBlack h hi hch with rfl | rfl | rfl
          · rw [hYnT] at hs; cases hs
            rw [hi, heNxtT, hYnT]; rfl
          · rw [hYnM] at hs; cases hs
            rw [hi, heNxtM, hYnM]; rfl
          · rw [hYnB] at hs; cases hs
            rw [hi, heNxtB, hYnB]; rfl
      distinct_faces := fun h₁ hm₁ h₂ hm₂ hc₁ hc₂ hEq => by
        have hEq' : ch.fId (projY h₁) = ch.fId (projY h₂) := by
          have := congrArg sw hEq
          dsimp only [sw] at this
          rw [swapIdx_involutive, swapIdx_involutive] at this
          exact this
        have ⟨hm1X, he1X, hc1X, hr1Y⟩ := hProjSpec h₁ hm₁ hc₁
        have hPre2 : ∃ p₂ : HalfEdge, p₂ ∈ allHalfEdges xsX ∧ isInt3 topE midE botE p₂.1 = false ∧
            c p₂ = true ∧ ch.fId p₂ = ch.fId (projY h₂) ∧ FaceReach xsY p₂ h₂ := by
          cases hi2 : isInt3 topE midE botE h₂.1
          · refine ⟨h₂, (hMemIff h₂).mp hm₂, hi2, hc₂, ?_, FaceReach.refl h₂⟩
            dsimp only [projY]; rw [hi2]; rfl
          · rcases hIntBlack h₂ hi2 hc₂ with rfl | rfl | rfl
            · refine ⟨preT, hmPreT, hePreT, hcPreT, ?_, FaceReach.step hYpT (FaceReach.refl _)⟩
              dsimp only [projY]; rw [hi2, hYnT]; exact (ch.step_eq preT hmPreT nxtT hXpT hcPreT).symm
            · refine ⟨preM, hmPreM, hePreM, hcPreM, ?_, FaceReach.step hYpM (FaceReach.refl _)⟩
              dsimp only [projY]; rw [hi2, hYnM]; exact (ch.step_eq preM hmPreM nxtM hXpM hcPreM).symm
            · refine ⟨preB, hmPreB, hePreB, hcPreB, ?_, FaceReach.step hYpB (FaceReach.refl _)⟩
              dsimp only [projY]; rw [hi2, hYnB]; exact (ch.step_eq preB hmPreB nxtB hXpB hcPreB).symm
        rcases hPre2 with ⟨p₂, hm2X, he2X, hc2X, hfid2, hr2Y⟩
        have hrX : FaceReach xsX (projY h₁) p₂ :=
          ch.distinct_faces (projY h₁) hm1X p₂ hm2X hc1X hc2X (hEq'.trans hfid2.symm)
        have hrMidY : FaceReach xsY (projY h₁) p₂ :=
          hReachXY (projY h₁) p₂ hm1X he1X he2X hrX
        exact hr1Y.trans (hrMidY.trans hr2Y) }
  refine ⟨ch', hValY, rfl, ?_, ?_⟩
  · intro h he; dsimp only [ch', projY]; rw [he]; rfl
  · let b1 := sw (ch.fId preB)
    let b2 := sw (ch.fId preM)
    let b3 := sw (ch.fId preT)
    have hb1Lt : b1 < n := hSwLt _ (ch.lt preB hmPreB hcPreB) (hExtNeB0 preB hmPreB hePreB hcPreB)
    have hb2Lt : b2 < n := hSwLt _ (ch.lt preM hmPreM hcPreM) (hExtNeB0 preM hmPreM hePreM hcPreM)
    have hb3Lt : b3 < n := hSwLt _ (ch.lt preT hmPreT hcPreT) (hExtNeB0 preT hmPreT hePreT hcPreT)
    have hSwB0 : sw b0 = n := by dsimp only [sw, swapIdx]; rw [ite_eq_left rfl]
    have hfNxtT : ch.fId nxtT = ch.fId preT := ch.step_eq preT hmPreT nxtT hXpT hcPreT
    have hfNxtM : ch.fId nxtM = ch.fId preM := ch.step_eq preM hmPreM nxtM hXpM hcPreM
    have hfNxtB : ch.fId nxtB = ch.fId preB := ch.step_eq preB hmPreB nxtB hXpB hcPreB
    have hf'Top : ch'.fId hTopX = b3 := by
      dsimp only [ch', projY, b3]
      rw [(isInt3_eq_true_iff topE midE botE topE).mpr (Or.inl rfl), hYnT]
      exact congrArg sw hfNxtT
    have hf'Mid : ch'.fId hMidX = b2 := by
      dsimp only [ch', projY, b2]
      rw [(isInt3_eq_true_iff topE midE botE midE).mpr (Or.inr (Or.inl rfl)), hYnM]
      exact congrArg sw hfNxtM
    have hf'Bot : ch'.fId hBotX = b1 := by
      dsimp only [ch', projY, b1]
      rw [(isInt3_eq_true_iff topE midE botE botE).mpr (Or.inr (Or.inr rfl)), hYnB]
      exact congrArg sw hfNxtB
    have hf'Ext : ∀ h, isInt3 topE midE botE h.1 = false → ch'.fId h = sw (ch.fId h) := by
      intro h he; dsimp only [ch', projY]; rw [he]; rfl
    let A_rest : Mat := chartGoeritzList c (fun h => sw (ch.fId h)) rest
    have hArestSym : Sym n A_rest := fun i _ j _ => chartGoeritzList_symm c _ rest i j
    have hRestNotN : ∀ y ∈ rest,
        (chartCrossingPair c (fun h => sw (ch.fId h)) y).1 ≠ n ∧
        (chartCrossingPair c (fun h => sw (ch.fId h)) y).2 ≠ n := by
      intro y hy
      have hcor := valid_coloring_corners ⟨xsX⟩ hVX c hValX y
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
      have hNotN : ∀ h ∈ allHalfEdges [y], c h = true → sw (ch.fId h) ≠ n := by
        intro h hm hc
        have hmR : h ∈ allHalfEdges rest := mem_allHalfEdges_of_mem_xs hy h hm
        have hmX : h ∈ allHalfEdges xsX := mem_allHalfEdges_of_mem_xs
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))) h hm
        have he : isInt3 topE midE botE h.1 = false := (isInt3_eq_false_iff ..).mpr
          ⟨freshIn_not_mem_allHalfEdges topE rest hFT h hmR,
           freshIn_not_mem_allHalfEdges midE rest hFM h hmR,
           freshIn_not_mem_allHalfEdges botE rest hFB h hmR⟩
        have hlt := hSwLt _ (ch.lt h hmX hc) (hExtNeB0 h hmX he hc)
        omega
      dsimp only [chartCrossingPair]
      cases hc0 : c (ccwHalfEdges y).1
      · have hc1 : c (ccwHalfEdges y).2.1 = true := by
          have h1' : c (ccwHalfEdges y).1 = !(c (ccwHalfEdges y).2.1) := hcor.1
          rw [hc0] at h1'; cases h : c (ccwHalfEdges y).2.1; rw [h] at h1'; cases h1'; rfl
        have hc3 : c (ccwHalfEdges y).2.2.2 = true := hcor.2.2.symm.trans hc1
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨hNotN _ (by simp [allHalfEdges]) hc1, hNotN _ (by simp [allHalfEdges]) hc3⟩
      · have hc2 : c (ccwHalfEdges y).2.2.1 = true := hcor.2.1.symm.trans hc0
        simp only [ite_true]
        exact ⟨hNotN _ (by simp [allHalfEdges]) hc0, hNotN _ (by simp [allHalfEdges]) hc2⟩
    have ⟨hZeroR, hZeroC⟩ := chartGoeritzList_zero_row_col c (fun h => sw (ch.fId h)) n rest hRestNotN
    have hRestEqY : ∀ i j, chartGoeritzList c ch'.fId rest i j = A_rest i j := by
      intro i j
      apply chartGoeritzList_congr_black c c ch'.fId (fun h => sw (ch.fId h)) rest _ i j
      intro y hy
      have hExtY : ∀ h ∈ allHalfEdges [y], isInt3 topE midE botE h.1 = false := fun h hm =>
        have hmR : h ∈ allHalfEdges rest := mem_allHalfEdges_of_mem_xs hy h hm
        (isInt3_eq_false_iff ..).mpr
          ⟨freshIn_not_mem_allHalfEdges topE rest hFT h hmR,
           freshIn_not_mem_allHalfEdges midE rest hFM h hmR,
           freshIn_not_mem_allHalfEdges botE rest hFB h hmR⟩
      rcases y with ⟨ya, yb, yc, yd, ypos⟩
      cases ypos <;>
        exact ⟨rfl,
          fun _ => ⟨hf'Ext _ (hExtY _ (by simp [allHalfEdges, ccwHalfEdges])), hf'Ext _ (hExtY _ (by simp [allHalfEdges, ccwHalfEdges]))⟩,
          fun _ => ⟨hf'Ext _ (hExtY _ (by simp [allHalfEdges, ccwHalfEdges])), hf'Ext _ (hExtY _ (by simp [allHalfEdges, ccwHalfEdges]))⟩⟩
    rcases hLocal with ⟨h1sq, h2sq, h3sq, hSumSq, _, hyTMeta, hyTBeta, hyMBeta, hMuDiff⟩
    have ⟨hS1, hS2, hS3⟩ := y_delta_sign_triple (eta xTM c) (eta xTB c) (eta xMB c) h1sq h2sq h3sq hSumSq
    have hYD := r3_y_delta_glSig_eq sylvesterSigLaws n b1 b2 b3
      (eta xTM c) (eta xTB c) (eta xMB c) A_rest
      (muTerm xTM c + muTerm xTB c + muTerm xMB c)
      (muTerm yTM c + muTerm yTB c + muTerm yMB c)
      (muTotal ⟨rest⟩ c)
      hb1Lt hb2Lt hb3Lt h1sq h2sq h3sq hSumSq hMuDiff hArestSym hZeroR hZeroC
    have hSwX := matSig_swap sylvesterSigLaws ch.m b0 n (chartGoeritz ⟨xsX⟩ c ch)
      (chartGoeritz_sym _ c ch) hb0Lt (by omega)
    have hSymSwX : Sym (n + 1) (fun i j => chartGoeritz ⟨xsX⟩ c ch (sw i) (sw j)) := by
      intro i hi j hj
      exact chartGoeritz_sym _ c ch (sw i) (by unfold sw swapIdx; dby_cases h1 : i = b0; rw [ite_eq_left h1]; omega; dby_cases h2 : i = n; rw [ite_eq_right h1, ite_eq_left h2]; omega; rw [ite_eq_right h1, ite_eq_right h2]; omega)
        (sw j) (by unfold sw swapIdx; dby_cases h1 : j = b0; rw [ite_eq_left h1]; omega; dby_cases h2 : j = n; rw [ite_eq_right h1, ite_eq_left h2]; omega; rw [ite_eq_right h1, ite_eq_right h2]; omega)
    have hCrossSwap : ∀ (u v : Nat) (e : Int) (i j : Nat),
        crossingMatEntry u v e i j = crossingMatEntry v u e i j := by
      intro u v e i j
      rw [crossingMatEntry_as_rank1, crossingMatEntry_as_rank1]
      have hneg : ∀ a b c d : Int, e * ((a - b) * (c - d)) = e * ((b - a) * (d - c)) := by
        intro a b c d
        have h1 : a - b = -(b - a) := by omega
        have h2 : c - d = -(d - c) := by omega
        rw [h1, h2, Int.neg_mul_neg]
      exact hneg _ _ _ _
    have hPairEntryX : ∀ (x : Crossing) (b : Nat) (e : Int) (pre nxt : HalfEdge),
        ch.fId nxt = ch.fId pre → sw (ch.fId pre) = b →
        (let p := let (h0, h1, h2, h3) := ccwHalfEdges x; if c h0 then (h0, h2) else (h1, h3)
         ((p.1 = hTopX ∨ p.1 = hMidX ∨ p.1 = hBotX) ∧ (p.2 = pre ∨ p.2 = nxt)) ∨
         ((p.2 = hTopX ∨ p.2 = hMidX ∨ p.2 = hBotX) ∧ (p.1 = pre ∨ p.1 = nxt))) →
        ∀ i j, crossingMatEntry (chartCrossingPair c (fun h => sw (ch.fId h)) x).1
            (chartCrossingPair c (fun h => sw (ch.fId h)) x).2 e i j =
          crossingMatEntry n b e i j := by
      intro x b e pre nxt hfn hsb hp i j
      have hmap : chartCrossingPair c (fun h => sw (ch.fId h)) x =
          (sw (ch.fId (let (h0, h1, h2, h3) := ccwHalfEdges x; if c h0 then (h0, h2) else (h1, h3)).1),
           sw (ch.fId (let (h0, h1, h2, h3) := ccwHalfEdges x; if c h0 then (h0, h2) else (h1, h3)).2)) := by
        dsimp only [chartCrossingPair]; cases c (ccwHalfEdges x).1 <;> rfl
      rw [hmap]
      have h0eq : ∀ u, (u = hTopX ∨ u = hMidX ∨ u = hBotX) → sw (ch.fId u) = n := by
        rintro u (rfl | rfl | rfl)
        · exact hSwB0
        · rw [hfMid]; exact hSwB0
        · rw [hfBot]; exact hSwB0
      have hbeq : ∀ u, (u = pre ∨ u = nxt) → sw (ch.fId u) = b := by
        rintro u (rfl | rfl); exact hsb; rw [hfn]; exact hsb
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h0eq _ h1, hbeq _ h2]
      · rw [h0eq _ h1, hbeq _ h2, hCrossSwap]
    have hPairEntryY : ∀ (y : Crossing) (u v : Nat) (e : Int)
        (hU hV : HalfEdge → Prop),
        (∀ w, hU w → ch'.fId w = u) → (∀ w, hV w → ch'.fId w = v) →
        (let p := let (h0, h1, h2, h3) := ccwHalfEdges y; if c h0 then (h0, h2) else (h1, h3)
         (hU p.1 ∧ hV p.2) ∨ (hV p.1 ∧ hU p.2)) →
        ∀ i j, crossingMatEntry (chartCrossingPair c ch'.fId y).1
            (chartCrossingPair c ch'.fId y).2 e i j =
          crossingMatEntry u v e i j := by
      intro y u v e hU hV hu hv hp i j
      have hmap : chartCrossingPair c ch'.fId y =
          (ch'.fId (let (h0, h1, h2, h3) := ccwHalfEdges y; if c h0 then (h0, h2) else (h1, h3)).1,
           ch'.fId (let (h0, h1, h2, h3) := ccwHalfEdges y; if c h0 then (h0, h2) else (h1, h3)).2) := by
        dsimp only [chartCrossingPair]; cases c (ccwHalfEdges y).1 <;> rfl
      rw [hmap]
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hu _ h1, hv _ h2]
      · rw [hv _ h1, hu _ h2, hCrossSwap]
    have hInT : ∀ w, (w = hTopX ∨ w = preT ∨ w = nxtT) → ch'.fId w = b3 := by
      rintro w (rfl | rfl | rfl)
      · exact hf'Top
      · exact hf'Ext w hePreT
      · rw [hf'Ext w heNxtT, hfNxtT]
    have hInM : ∀ w, (w = hMidX ∨ w = preM ∨ w = nxtM) → ch'.fId w = b2 := by
      rintro w (rfl | rfl | rfl)
      · exact hf'Mid
      · exact hf'Ext w hePreM
      · rw [hf'Ext w heNxtM, hfNxtM]
    have hInB : ∀ w, (w = hBotX ∨ w = preB ∨ w = nxtB) → ch'.fId w = b1 := by
      rintro w (rfl | rfl | rfl)
      · exact hf'Bot
      · exact hf'Ext w hePreB
      · rw [hf'Ext w heNxtB, hfNxtB]
    have hEqX : ∀ i, i < n + 1 → ∀ j, j < n + 1 →
        chartGoeritz ⟨xsX⟩ c ch (sw i) (sw j) =
          A_rest i j + (crossingMatEntry n b1 (eta xTM c) i j +
            (crossingMatEntry n b2 (eta xTB c) i j + crossingMatEntry n b3 (eta xMB c) i j)) := by
      intro i _ j _
      show chartGoeritzList c ch.fId xsX (sw i) (sw j) = _
      rw [← chartGoeritzList_swapIdx c ch.fId b0 n xsX]
      simp only [xsX, chartGoeritzList]
      rw [hPairEntryX xTM b1 (eta xTM c) preB nxtB hfNxtB rfl hPair.1 i j,
          hPairEntryX xTB b2 (eta xTB c) preM nxtM hfNxtM rfl hPair.2.1 i j,
          hPairEntryX xMB b3 (eta xMB c) preT nxtT hfNxtT rfl hPair.2.2.1 i j]
      change crossingMatEntry n b1 (eta xTM c) i j +
        (crossingMatEntry n b2 (eta xTB c) i j +
          (crossingMatEntry n b3 (eta xMB c) i j + A_rest i j)) = _
      omega
    have hEqY : ∀ i, i < n → ∀ j, j < n →
        chartGoeritz ⟨xsY⟩ c ch' i j =
          A_rest i j + (crossingMatEntry b1 b2 ((eta xTM c + eta xTB c + eta xMB c) * eta xTM c * eta xTB c) i j +
            (crossingMatEntry b1 b3 ((eta xTM c + eta xTB c + eta xMB c) * eta xTM c * eta xMB c) i j +
             crossingMatEntry b2 b3 ((eta xTM c + eta xTB c + eta xMB c) * eta xTB c * eta xMB c) i j)) := by
      intro i _ j _
      show chartGoeritzList c ch'.fId xsY i j = _
      simp only [xsY, chartGoeritzList]
      rw [hRestEqY i j,
          hPairEntryY yTM b2 b3 (eta yTM c) _ _ hInM hInT hPair.2.2.2.1 i j,
          hPairEntryY yTB b1 b3 (eta yTB c) _ _ hInB hInT hPair.2.2.2.2.1 i j,
          hPairEntryY yMB b1 b2 (eta yMB c) _ _ hInB hInM hPair.2.2.2.2.2 i j,
          hyTMeta, hyTBeta, hyMBeta, ← hS1, ← hS2, ← hS3]
      omega
    have hMuX : muTotal ⟨xsX⟩ c = (muTerm xTM c + muTerm xTB c + muTerm xMB c) + muTotal ⟨rest⟩ c := by
      simp only [xsX, muTotal_cons]; omega
    have hMuY : muTotal ⟨xsY⟩ c = (muTerm yTM c + muTerm yTB c + muTerm yMB c) + muTotal ⟨rest⟩ c := by
      simp only [xsY, muTotal_cons]; omega
    unfold chartGLSig
    rw [← hSwX, hmn, sylvesterSigLaws.congr_mat (n + 1) _ _ hSymSwX hEqX, hMuX, hMuY,
      sylvesterSigLaws.congr_mat n _ _ (chartGoeritz_sym _ c ch') hEqY]
    exact hYD.symm

/-- **THEOREM (Planar `r3_cons` Forward — White 3-Gon Case, ALL 16 Planar Tuples):**
    When the `X` 3-gon is White, the `Y` 3-gon is Black. Inserts the new 3-gon face at index `ch.m`
    (`ch'.m = ch.m + 1`) and invokes `r3_cons_planar_black_glSig` in reverse (`Y → X`)! -/
theorem r3_cons_planar_white_glSig
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB)
    (hFT : freshIn topE rest = true) (hFM : freshIn midE rest = true) (hFB : freshIn botE rest = true)
    (hPlanar : isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨xTM :: xTB :: xMB :: rest⟩ c)
    (hValX : ColoringValid ⟨xTM :: xTB :: xMB :: rest⟩ c)
    (hcTopW : c (topE, xor tOrd (!(xor (xor tOrd mOrd) pTM))) = false) :
    ∃ ch' : BlackChart ⟨yTM :: yTB :: yMB :: rest⟩ c,
      ColoringValid ⟨yTM :: yTB :: yMB :: rest⟩ c ∧
      chartGLSig sylvesterSigLaws ⟨yTM :: yTB :: yMB :: rest⟩ c ch' =
        chartGLSig sylvesterSigLaws ⟨xTM :: xTB :: xMB :: rest⟩ c ch := by
  let xsX := xTM :: xTB :: xMB :: rest
  let xsY := yTM :: yTB :: yMB :: rest
  let s := xor (xor tOrd mOrd) pTM
  let hTopX : HalfEdge := (topE, xor tOrd (!s))
  let hMidX : HalfEdge := (midE, xor mOrd s)
  let hBotX : HalfEdge := (botE, xor bOrd (!s))
  let hTopY : HalfEdge := (topE, !hTopX.2)
  let hMidY : HalfEdge := (midE, !hMidX.2)
  let hBotY : HalfEdge := (botE, !hBotX.2)
  have ⟨hValY, _⟩ := r3_planar_same_coloring hVX hVY hR3 hPlanar c hValX
  have hCyc := r3_triangle_3gon_cycles hVX hVY hR3 hPlanar
  have hMemIff := r3_allHalfEdges_iff hVX hVY hR3
  have hTopIn : topE ∈ inArcs xsX := by
    have h := hR3; unfold IsR3Triangle at h
    cases tOrd <;> cases pTM <;> cases pTB <;> simp only [Bool.false_eq_true, ite_false, ite_true, Crossing.mkIO] at h <;>
      rcases h with ⟨_, _, _, rfl, rfl, rfl, _, _, _⟩ <;> simp [xsX, inArcs, Crossing.inUnder, Crossing.inOver]
  have hMidIn : midE ∈ inArcs xsX := by
    have h := hR3; unfold IsR3Triangle at h
    cases mOrd <;> cases pTM <;> cases pMB <;> simp only [Bool.false_eq_true, ite_false, ite_true, Crossing.mkIO] at h <;>
      rcases h with ⟨_, _, _, rfl, rfl, rfl, _, _, _⟩ <;> simp [xsX, inArcs, Crossing.inUnder, Crossing.inOver]
  have hBotIn : botE ∈ inArcs xsX := by
    have h := hR3; unfold IsR3Triangle at h
    cases bOrd <;> cases pTB <;> cases pMB <;> simp only [Bool.false_eq_true, ite_false, ite_true, Crossing.mkIO] at h <;>
      rcases h with ⟨_, _, _, rfl, rfl, rfl, _, _, _⟩ <;> simp [xsX, inArcs, Crossing.inUnder, Crossing.inOver]
  have hcTopY : c hTopY = true := by
    have hOpp := hValX.2 topE hTopIn
    change c (topE, xor tOrd (!s)) = false at hcTopW
    dsimp only [hTopY, hTopX]
    cases hf : xor tOrd (!s) <;> rw [hf] at hcTopW
    · simp only [Bool.not_false]
      rw [hOpp, hcTopW]; rfl
    · simp only [Bool.not_true]
      rw [hcTopW] at hOpp; cases h0 : c (topE, false); rw [h0] at hOpp; cases hOpp; rfl
  have hTopMemY : hTopY ∈ allHalfEdges xsY := (hMemIff hTopY).mpr (valid_mem_allHalfEdges_of_inArc ⟨xsX⟩ hVX topE hTopIn hTopY.2)
  have hMidMemY : hMidY ∈ allHalfEdges xsY := (hMemIff hMidY).mpr (valid_mem_allHalfEdges_of_inArc ⟨xsX⟩ hVX midE hMidIn hMidY.2)
  have hBotMemY : hBotY ∈ allHalfEdges xsY := (hMemIff hBotY).mpr (valid_mem_allHalfEdges_of_inArc ⟨xsX⟩ hVX botE hBotIn hBotY.2)
  have hY3gon : c hMidY = true ∧ c hBotY = true ∧
      (∀ u v, (u = hTopY ∨ u = hMidY ∨ u = hBotY) → (v = hTopY ∨ v = hMidY ∨ v = hBotY) → FaceReach xsY u v) ∧
      (∀ u v, (u = hTopY ∨ u = hMidY ∨ u = hBotY) → faceStep xsY u = some v → (v = hTopY ∨ v = hMidY ∨ v = hBotY)) ∧
      (∀ u v, (v = hTopY ∨ v = hMidY ∨ v = hBotY) → faceStep xsY u = some v → (u = hTopY ∨ u = hMidY ∨ u = hBotY)) := by
    cases hs : s
    · have ⟨_, _, _, y1, y2, y3⟩ := hCyc.1 hs
      have hcM : c hMidY = true := (hValY.1 hTopY hTopMemY hMidY y1).trans hcTopY
      have hcB : c hBotY = true := (hValY.1 hMidY hMidMemY hBotY y2).trans hcM
      refine ⟨hcM, hcB, ?_, ?_, ?_⟩
      · rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl)
        · exact FaceReach.refl _
        · exact FaceReach.step y1 (FaceReach.refl _)
        · exact FaceReach.step y1 (FaceReach.step y2 (FaceReach.refl _))
        · exact FaceReach.step y2 (FaceReach.step y3 (FaceReach.refl _))
        · exact FaceReach.refl _
        · exact FaceReach.step y2 (FaceReach.refl _)
        · exact FaceReach.step y3 (FaceReach.refl _)
        · exact FaceReach.step y3 (FaceReach.step y1 (FaceReach.refl _))
        · exact FaceReach.refl _
      · rintro u v (rfl | rfl | rfl) hst
        · rw [y1] at hst; cases hst; exact Or.inr (Or.inl rfl)
        · rw [y2] at hst; cases hst; exact Or.inr (Or.inr rfl)
        · rw [y3] at hst; cases hst; exact Or.inl rfl
      · rintro u v (rfl | rfl | rfl) hst
        · exact Or.inr (Or.inr (valid_faceStep_inj ⟨xsY⟩ hVY hst y3))
        · exact Or.inl (valid_faceStep_inj ⟨xsY⟩ hVY hst y1)
        · exact Or.inr (Or.inl (valid_faceStep_inj ⟨xsY⟩ hVY hst y2))
    · have ⟨_, _, _, y1, y2, y3⟩ := hCyc.2 hs
      have hcB : c hBotY = true := (hValY.1 hTopY hTopMemY hBotY y1).trans hcTopY
      have hcM : c hMidY = true := (hValY.1 hBotY hBotMemY hMidY y2).trans hcB
      refine ⟨hcM, hcB, ?_, ?_, ?_⟩
      · rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl)
        · exact FaceReach.refl _
        · exact FaceReach.step y1 (FaceReach.step y2 (FaceReach.refl _))
        · exact FaceReach.step y1 (FaceReach.refl _)
        · exact FaceReach.step y3 (FaceReach.refl _)
        · exact FaceReach.refl _
        · exact FaceReach.step y3 (FaceReach.step y1 (FaceReach.refl _))
        · exact FaceReach.step y2 (FaceReach.step y3 (FaceReach.refl _))
        · exact FaceReach.step y2 (FaceReach.refl _)
        · exact FaceReach.refl _
      · rintro u v (rfl | rfl | rfl) hst
        · rw [y1] at hst; cases hst; exact Or.inr (Or.inr rfl)
        · rw [y3] at hst; cases hst; exact Or.inl rfl
        · rw [y2] at hst; cases hst; exact Or.inr (Or.inl rfl)
      · rintro u v (rfl | rfl | rfl) hst
        · exact Or.inr (Or.inl (valid_faceStep_inj ⟨xsY⟩ hVY hst y3))
        · exact Or.inr (Or.inr (valid_faceStep_inj ⟨xsY⟩ hVY hst y2))
        · exact Or.inl (valid_faceStep_inj ⟨xsY⟩ hVY hst y1)
  rcases hY3gon with ⟨hcMidY, hcBotY, hY3Reach, hY3StepF, hY3StepB⟩
  have hIntBlackY : ∀ h, isInt3 topE midE botE h.1 = true → c h = true →
      h = hTopY ∨ h = hMidY ∨ h = hBotY :=
    r3_int_black_mem c (hValX.2 topE hTopIn) (hValX.2 midE hMidIn) (hValX.2 botE hBotIn) hcTopY hcMidY hcBotY
  have hReachXY : ∀ h₁ h₂, h₁ ∈ allHalfEdges xsX →
      isInt3 topE midE botE h₁.1 = false → isInt3 topE midE botE h₂.1 = false →
      FaceReach xsX h₁ h₂ → FaceReach xsY h₁ h₂ := fun _ _ =>
    r3_planar_ext_faceReach hVX hVY hR3 hPlanar hFT hFM hFB
  have hReachYX : ∀ h₁ h₂, h₁ ∈ allHalfEdges xsY →
      isInt3 topE midE botE h₁.1 = false → isInt3 topE midE botE h₂.1 = false →
      FaceReach xsY h₁ h₂ → FaceReach xsX h₁ h₂ := fun _ _ =>
    r3_planar_ext_faceReach hVY hVX (isR3Triangle_symm hR3)
      (by rw [isPlanarR3Tuple_not]; exact hPlanar) hFT hFM hFB
  let ch' : BlackChart ⟨xsY⟩ c :=
    { m := ch.m + 1
      fId := fun h => if isInt3 topE midE botE h.1 then ch.m else ch.fId h
      lt := fun h hm hch => by
        cases hi : isInt3 topE midE botE h.1
        · simp only [Bool.false_eq_true, ite_false]
          have hlt := ch.lt h ((hMemIff h).mp hm) hch; omega
        · simp only [ite_true]; omega
      step_eq := fun h hm h' hs hch => by
        have hch' : c h' = true := (hValY.1 h hm h' hs).trans hch
        cases hi : isInt3 topE midE botE h.1
        · cases hi' : isInt3 topE midE botE h'.1
          · simp only [Bool.false_eq_true, ite_false]
            exact blackChart_faceReach hValX ch ((hMemIff h).mp hm) hch
              (hReachYX h h' hm hi hi' (FaceReach.step hs (FaceReach.refl h')))
          ·
            rcases hY3StepB h h' (hIntBlackY h' hi' hch') hs with rfl | rfl | rfl
            · rw [(isInt3_eq_true_iff topE midE botE topE).mpr (Or.inl rfl)] at hi; cases hi
            · rw [(isInt3_eq_true_iff topE midE botE midE).mpr (Or.inr (Or.inl rfl))] at hi; cases hi
            · rw [(isInt3_eq_true_iff topE midE botE botE).mpr (Or.inr (Or.inr rfl))] at hi; cases hi
        ·
          rcases hY3StepF h h' (hIntBlackY h hi hch) hs with rfl | rfl | rfl
          · rw [(isInt3_eq_true_iff topE midE botE topE).mpr (Or.inl rfl)]; rfl
          · rw [(isInt3_eq_true_iff topE midE botE midE).mpr (Or.inr (Or.inl rfl))]; rfl
          · rw [(isInt3_eq_true_iff topE midE botE botE).mpr (Or.inr (Or.inr rfl))]; rfl
      distinct_faces := fun h₁ hm₁ h₂ hm₂ hc₁ hc₂ hEq => by
        cases hi1 : isInt3 topE midE botE h₁.1 <;> cases hi2 : isInt3 topE midE botE h₂.1
        · simp only [hi1, hi2, Bool.false_eq_true, ite_false] at hEq
          exact hReachXY h₁ h₂ ((hMemIff h₁).mp hm₁) hi1 hi2
            (ch.distinct_faces h₁ ((hMemIff h₁).mp hm₁) h₂ ((hMemIff h₂).mp hm₂) hc₁ hc₂ hEq)
        · simp only [hi1, hi2, Bool.false_eq_true, ite_false, ite_true] at hEq
          have hlt := ch.lt h₁ ((hMemIff h₁).mp hm₁) hc₁; exact False.elim (by omega)
        · simp only [hi1, hi2, Bool.false_eq_true, ite_false, ite_true] at hEq
          have hlt := ch.lt h₂ ((hMemIff h₂).mp hm₂) hc₂; exact False.elim (by omega)
        · exact hY3Reach h₁ h₂ (hIntBlackY h₁ hi1 hc₁) (hIntBlackY h₂ hi2 hc₂) }
  have hTopYEq : (topE, xor (!tOrd) (!(xor (xor (!tOrd) (!mOrd)) pTM))) = hTopY := by
    dsimp only [hTopY, hTopX, s]
    cases tOrd <;> cases mOrd <;> cases pTM <;> rfl
  have hcTopY' : c (topE, xor (!tOrd) (!(xor (xor (!tOrd) (!mOrd)) pTM))) = true := by
    rw [hTopYEq]; exact hcTopY
  rcases r3_cons_planar_black_glSig hVY hVX (isR3Triangle_symm hR3) hFT hFM hFB
    (by rw [isPlanarR3Tuple_not]; exact hPlanar) c ch' hValY hcTopY' with
    ⟨chX, _, hmX, hfExtX, hSigEq⟩
  have hmXEq : chX.m = ch.m := by dsimp only [ch'] at hmX; omega
  have hSwapSelf : ∀ x, swapIdx (ch'.fId (topE, xor (!tOrd) (!(xor (xor (!tOrd) (!mOrd)) pTM))))
      (ch'.m - 1) x = x := by
    intro x
    have h1 : ch'.fId (topE, xor (!tOrd) (!(xor (xor (!tOrd) (!mOrd)) pTM))) = ch.m := by
      dsimp only [ch']; rw [(isInt3_eq_true_iff topE midE botE topE).mpr (Or.inl rfl)]; rfl
    have h2 : ch'.m - 1 = ch.m := by dsimp only [ch']; omega
    rw [h1, h2]; unfold swapIdx
    dby_cases h : x = ch.m
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h, ite_eq_right h]
  have hChXEq : chartGLSig sylvesterSigLaws ⟨xsX⟩ c chX = chartGLSig sylvesterSigLaws ⟨xsX⟩ c ch := by
    unfold chartGLSig
    rw [hmXEq]
    have hMat : ∀ i, i < ch.m → ∀ j, j < ch.m →
        chartGoeritz ⟨xsX⟩ c chX i j = chartGoeritz ⟨xsX⟩ c ch i j := by
      intro i _ j _
      apply chartGoeritzList_congr_black c c chX.fId ch.fId xsX _ i j
      intro x hx
      have hcor := valid_coloring_corners ⟨xsX⟩ hVX c hValX x hx
      have hEqOfBlack : ∀ h ∈ allHalfEdges [x], c h = true → chX.fId h = ch.fId h := by
        intro h hm hch
        cases hi : isInt3 topE midE botE h.1
        · rw [hfExtX h hi, hSwapSelf]
          dsimp only [ch']; rw [hi]; rfl
        ·
          have hhmX := mem_allHalfEdges_of_mem_xs hx h hm
          rcases valid_faceStep_total ⟨xsX⟩ hVX h hhmX with ⟨h', hst⟩
          have hch' : c h' = true := (hValX.1 h hhmX h' hst).trans hch
          have hEqStep : chX.fId h = chX.fId h' := (chX.step_eq h hhmX h' hst hch).symm
          have hEqStep0 : ch.fId h = ch.fId h' := (ch.step_eq h hhmX h' hst hch).symm
          have hExtH' : isInt3 topE midE botE h'.1 = false := by
            rcases r3_planar_y_delta_bridge hVY hVX (isR3Triangle_symm hR3)
              (by rw [isPlanarR3Tuple_not]; exact hPlanar) with
              ⟨_, nxtT', _, nxtM', _, nxtB',
               _, hXnT', _, _, hXnM', _, _, hXnB', _,
               _, heNT', _, heNM', _, heNB', _⟩
            have hMidYEq : (midE, xor (!mOrd) (xor (xor (!tOrd) (!mOrd)) pTM)) = hMidY := by
              dsimp only [hMidY, hMidX, s]; cases tOrd <;> cases mOrd <;> cases pTM <;> rfl
            have hBotYEq : (botE, xor (!bOrd) (!(xor (xor (!tOrd) (!mOrd)) pTM))) = hBotY := by
              dsimp only [hBotY, hBotX, s]; cases tOrd <;> cases mOrd <;> cases bOrd <;> cases pTM <;> rfl
            rw [hTopYEq] at hXnT'; rw [hMidYEq] at hXnM'; rw [hBotYEq] at hXnB'
            rcases hIntBlackY h hi hch with rfl | rfl | rfl
            · rw [hXnT'] at hst; cases hst; exact heNT'
            · rw [hXnM'] at hst; cases hst; exact heNM'
            · rw [hXnB'] at hst; cases hst; exact heNB'
          rw [hEqStep, hEqStep0, hfExtX h' hExtH', hSwapSelf]
          dsimp only [ch']; rw [hExtH']; rfl
      rcases x with ⟨xa, xb, xc, xd, xpos⟩
      cases xpos
      · simp only [ccwHalfEdges, Bool.false_eq_true, ite_false] at hcor ⊢
        refine ⟨True.intro, fun hc0 => ?_, fun hc0 => ?_⟩
        · exact ⟨hEqOfBlack _ (by simp [allHalfEdges, ccwHalfEdges]) hc0,
            hEqOfBlack _ (by simp [allHalfEdges, ccwHalfEdges]) (hcor.2.1.symm.trans hc0)⟩
        · have hc1 : c (xb, false) = true := by
            have h1' := hcor.1; rw [hc0] at h1'; cases h : c (xb, false); rw [h] at h1'; cases h1'; rfl
          exact ⟨hEqOfBlack _ (by simp [allHalfEdges, ccwHalfEdges]) hc1,
            hEqOfBlack _ (by simp [allHalfEdges, ccwHalfEdges]) (hcor.2.2.symm.trans hc1)⟩
      · simp only [ccwHalfEdges, ite_true] at hcor ⊢
        refine ⟨True.intro, fun hc0 => ?_, fun hc0 => ?_⟩
        · exact ⟨hEqOfBlack _ (by simp [allHalfEdges, ccwHalfEdges]) hc0,
            hEqOfBlack _ (by simp [allHalfEdges, ccwHalfEdges]) (hcor.2.1.symm.trans hc0)⟩
        · have hc1 : c (xb, true) = true := by
            have h1' := hcor.1; rw [hc0] at h1'; cases h : c (xb, true); rw [h] at h1'; cases h1'; rfl
          exact ⟨hEqOfBlack _ (by simp [allHalfEdges, ccwHalfEdges]) hc1,
            hEqOfBlack _ (by simp [allHalfEdges, ccwHalfEdges]) (hcor.2.2.symm.trans hc1)⟩
    rw [sylvesterSigLaws.congr_mat ch.m _ _ (by rw [← hmXEq]; exact chartGoeritz_sym _ c chX) hMat]
  exact ⟨ch', hValY, hSigEq.symm.trans hChXEq⟩

/-- **THEOREM (Complete Planar `r3_cons` Forward Transport — ALL 16 Planar Tuples, Both Colors):** -/
theorem r3_cons_planar_forward_glSig
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB)
    (hFT : freshIn topE rest = true) (hFM : freshIn midE rest = true) (hFB : freshIn botE rest = true)
    (hPlanar : isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨xTM :: xTB :: xMB :: rest⟩ c)
    (hValX : ColoringValid ⟨xTM :: xTB :: xMB :: rest⟩ c) :
    ∃ (c' : HalfEdge → Bool) (ch' : BlackChart ⟨yTM :: yTB :: yMB :: rest⟩ c'),
      ColoringValid ⟨yTM :: yTB :: yMB :: rest⟩ c' ∧
      chartGLSig sylvesterSigLaws ⟨yTM :: yTB :: yMB :: rest⟩ c' ch' =
        chartGLSig sylvesterSigLaws ⟨xTM :: xTB :: xMB :: rest⟩ c ch := by
  cases hc : c (topE, xor tOrd (!(xor (xor tOrd mOrd) pTM)))
  · rcases r3_cons_planar_white_glSig hVX hVY hR3 hFT hFM hFB hPlanar c ch hValX hc with ⟨ch', hValY, hEq⟩
    exact ⟨c, ch', hValY, hEq⟩
  · rcases r3_cons_planar_black_glSig hVX hVY hR3 hFT hFM hFB hPlanar c ch hValX hc with ⟨ch', hValY, _, _, hEq⟩
    exact ⟨c, ch', hValY, hEq⟩

/-- **THEOREM (Complete Planar `r3_cons` Backward Transport — ALL 16 Planar Tuples, Both Colors):** -/
theorem r3_cons_planar_backward_glSig
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB)
    (hFT : freshIn topE rest = true) (hFM : freshIn midE rest = true) (hFB : freshIn botE rest = true)
    (hPlanar : isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true)
    (c' : HalfEdge → Bool) (ch' : BlackChart ⟨yTM :: yTB :: yMB :: rest⟩ c')
    (hValY : ColoringValid ⟨yTM :: yTB :: yMB :: rest⟩ c') :
    ∃ (c : HalfEdge → Bool) (ch : BlackChart ⟨xTM :: xTB :: xMB :: rest⟩ c),
      ColoringValid ⟨xTM :: xTB :: xMB :: rest⟩ c ∧
      chartGLSig sylvesterSigLaws ⟨xTM :: xTB :: xMB :: rest⟩ c ch =
        chartGLSig sylvesterSigLaws ⟨yTM :: yTB :: yMB :: rest⟩ c' ch' :=
  r3_cons_planar_forward_glSig hVY hVX (isR3Triangle_symm hR3) hFT hFM hFB
    (by rw [isPlanarR3Tuple_not]; exact hPlanar) c' ch' hValY

/-! ## Section 3: Zero-Choice Finite-Permutation Cycle-Count & Single-Transposition Engine -/

section PermCycles

set_option linter.unusedSectionVars false

variable {α : Type} [BEq α] [LawfulBEq α]

/-- Duplicate-free list predicate (self-contained, zero Mathlib). -/
def NoDupList : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDupList xs

/-- `f` is a bijection on the finite duplicate-free carrier list `L`. -/
def IsBijOn (f : α → α) (L : List α) : Prop :=
  NoDupList L ∧ (∀ x ∈ L, f x ∈ L) ∧ (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y)

/-- `k`-fold iterate of `f`. -/
def iter (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

theorem iter_succ_right (f : α → α) : ∀ (k : Nat) (x : α), iter f (k + 1) x = f (iter f k x)
  | 0, _ => rfl
  | k + 1, x => iter_succ_right f k (f x)

theorem iter_add (f : α → α) : ∀ (a b : Nat) (x : α), iter f (a + b) x = iter f b (iter f a x)
  | 0, b, x => by rw [Nat.zero_add]; rfl
  | a + 1, b, x => by rw [Nat.succ_add]; exact iter_add f a b (f x)

theorem iter_mem {f : α → α} {L : List α} (hBij : IsBijOn f L) :
    ∀ (k : Nat) {x : α}, x ∈ L → iter f k x ∈ L
  | 0, _, hx => hx
  | k + 1, _, hx => iter_mem hBij k (hBij.2.1 _ hx)

theorem iter_inj {f : α → α} {L : List α} (hBij : IsBijOn f L) :
    ∀ (k : Nat) {x y : α}, x ∈ L → y ∈ L → iter f k x = iter f k y → x = y
  | 0, _, _, _, _, heq => heq
  | k + 1, _, _, hx, hy, heq =>
    hBij.2.2 _ hx _ hy (iter_inj hBij k (hBij.2.1 _ hx) (hBij.2.1 _ hy) heq)

/-- Remove the first occurrence of `a` from a list. -/
def eraseOne (a : α) : List α → List α
  | [] => []
  | x :: xs => if x == a then xs else x :: eraseOne a xs

theorem eraseOne_mem_of_ne (a b : α) : ∀ (L : List α), b ∈ L → b ≠ a → b ∈ eraseOne a L
  | [], hb, _ => by cases hb
  | x :: xs, hb, hne => by
    unfold eraseOne
    cases hxa : (x == a)
    · simp only [Bool.false_eq_true, ite_false]
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (eraseOne_mem_of_ne a b xs hmem hne)
    · simp only [ite_true]
      have hEq : x = a := eq_of_beq hxa
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact False.elim (hne hEq)
      · exact hmem

theorem eraseOne_sub (a : α) : ∀ (L : List α) (y : α), y ∈ eraseOne a L → y ∈ L
  | [], _, hy => by cases hy
  | x :: xs, y, hy => by
    unfold eraseOne at hy
    cases hxa : (x == a)
    · simp only [hxa, Bool.false_eq_true, ite_false] at hy
      rcases List.mem_cons.mp hy with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (eraseOne_sub a xs y hr)
    · simp only [hxa, ite_true] at hy
      exact List.mem_cons_of_mem x hy

theorem eraseOne_nodup (a : α) : ∀ (L : List α), NoDupList L → NoDupList (eraseOne a L)
  | [], _ => True.intro
  | x :: xs, ⟨hnot, hnd⟩ => by
    unfold eraseOne
    cases hxa : (x == a)
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨fun hm => hnot (eraseOne_sub a xs x hm), eraseOne_nodup a xs hnd⟩
    · simp only [ite_true]; exact hnd

theorem eraseOne_length (a : α) : ∀ (L : List α), a ∈ L → (eraseOne a L).length + 1 = L.length
  | [], ha => by cases ha
  | x :: xs, ha => by
    unfold eraseOne
    cases hxa : (x == a)
    · simp only [Bool.false_eq_true, ite_false, List.length_cons]
      have hne : x ≠ a := fun h => by rw [h, beq_self_eq_true] at hxa; cases hxa
      rcases List.mem_cons.mp ha with rfl | hr
      · exact False.elim (hne rfl)
      · have ih := eraseOne_length a xs hr; omega
    · simp only [ite_true, List.length_cons]

theorem nodup_length_le : ∀ (A B : List α), NoDupList A → NoDupList B → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: as, B, ⟨hnot, hndA⟩, hndB, hsub => by
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ eraseOne a B := fun x hx =>
      eraseOne_mem_of_ne a x B (hsub x (List.mem_cons_of_mem a hx)) (fun hEq => hnot (hEq ▸ hx))
    have ih := nodup_length_le as (eraseOne a B) hndA (eraseOne_nodup a B hndB) hsub'
    have hlen := eraseOne_length a B haB
    simp only [List.length_cons]; omega

/-- Computable duplicate detector (zero Choice!). -/
def hasDup : List α → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDup xs

theorem nodup_of_hasDup_false : ∀ (L : List α), hasDup L = false → NoDupList L
  | [], _ => True.intro
  | x :: xs, h => by
    simp only [hasDup, Bool.or_eq_false_iff] at h
    exact ⟨(fun hm => by rw [List.contains_iff_mem.mpr hm] at h; exact Bool.noConfusion h.1),
      nodup_of_hasDup_false xs h.2⟩

/-- Build `[x, f x, ..., f^[k-1] x]`. -/
def iterList (f : α → α) (x : α) : Nat → List α
  | 0 => []
  | k + 1 => x :: iterList f (f x) k

theorem iterList_length (f : α → α) : ∀ (k : Nat) (x : α), (iterList f x k).length = k
  | 0, _ => rfl
  | k + 1, x => by simp only [iterList, List.length_cons, iterList_length f k (f x)]

theorem iterList_mem_iff (f : α → α) : ∀ (k : Nat) (x y : α),
    y ∈ iterList f x k ↔ ∃ i, i < k ∧ y = iter f i x
  | 0, _, _ => ⟨(fun h => by cases h), (fun ⟨_, hi, _⟩ => False.elim (Nat.not_lt_zero _ hi))⟩
  | k + 1, x, y => by
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with rfl | hr
      · exact ⟨0, Nat.zero_lt_succ k, rfl⟩
      · rcases (iterList_mem_iff f k (f x) y).mp hr with ⟨i, hi, rfl⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact List.mem_cons_self ..
      | succ i' =>
        exact List.mem_cons_of_mem x ((iterList_mem_iff f k (f x) _).mpr ⟨i', Nat.lt_of_succ_lt_succ hi, rfl⟩)

theorem iterList_hasDup_true (f : α → α) : ∀ (k : Nat) (x : α),
    hasDup (iterList f x k) = true →
    ∃ i j, i < j ∧ j < k ∧ iter f i x = iter f j x
  | 0, _, h => by cases h
  | k + 1, x, h => by
    simp only [iterList, hasDup, Bool.or_eq_true] at h
    rcases h with hmem | hrec
    · rcases (iterList_mem_iff f k (f x) x).mp (List.contains_iff_mem.mp hmem) with ⟨j, hj, heq⟩
      exact ⟨0, j + 1, Nat.zero_lt_succ j, Nat.succ_lt_succ hj, heq⟩
    · rcases iterList_hasDup_true f k (f x) hrec with ⟨i, j, hij, hjk, heq⟩
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hjk, heq⟩

/-- Constructive Pigeonhole Period Theorem (zero Choice!): every `x ∈ L` returns to itself in `1..L.length` steps. -/
theorem bij_has_period {f : α → α} {L : List α} (hBij : IsBijOn f L) {x : α} (hx : x ∈ L) :
    ∃ p, 1 ≤ p ∧ p ≤ L.length ∧ iter f p x = x := by
  cases hd : hasDup (iterList f x (L.length + 1))
  · have hnd := nodup_of_hasDup_false _ hd
    have hsub : ∀ y ∈ iterList f x (L.length + 1), y ∈ L := fun y hy => by
      rcases (iterList_mem_iff f (L.length + 1) x y).mp hy with ⟨i, _, rfl⟩
      exact iter_mem hBij i hx
    have hle := nodup_length_le _ L hnd hBij.1 hsub
    rw [iterList_length] at hle
    exact False.elim (Nat.not_succ_le_self L.length hle)
  · rcases iterList_hasDup_true f (L.length + 1) x hd with ⟨i, j, hij, hjk, heq⟩
    have hadd : iter f j x = iter f i (iter f (j - i) x) := by
      rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hij)]
    rw [hadd] at heq
    have hEq := iter_inj hBij i hx (iter_mem hBij (j - i) hx) heq
    exact ⟨j - i, Nat.sub_pos_of_lt hij, Nat.le_trans (Nat.sub_le j i) (Nat.le_of_lt_succ hjk), hEq.symm⟩

/-- Exact orbit tracer matching `Defs.traceFaceAux` on total bijections. -/
def orbitList (f : α → α) (start : α) : Nat → α → List α → List α
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
    let nxt := f cur
    if nxt == start then acc
    else orbitList f start fuel nxt (nxt :: acc)

/-- Minimum positive return time `p ≥ 1` of `x` under `f`. -/
def firstReturn (f : α → α) (start : α) : Nat → α → Nat
  | 0, _ => 0
  | fuel + 1, cur =>
    if f cur == start then 1
    else 1 + firstReturn f start fuel (f cur)

theorem firstReturn_spec (f : α → α) (start : α) :
    ∀ (fuel : Nat) (cur : α) (m : Nat), m < fuel → iter f (m + 1) cur = start →
      let r := firstReturn f start fuel cur
      1 ≤ r ∧ r ≤ m + 1 ∧ iter f r cur = start ∧ (∀ k, 1 ≤ k → k < r → iter f k cur ≠ start)
  | 0, _, m, hm, _ => False.elim (by omega)
  | fuel + 1, cur, m, hm, hhit => by
    unfold firstReturn
    cases h1 : (f cur == start)
    · simp only [Bool.false_eq_true, ite_false]
      have hne1 : f cur ≠ start := fun h => by rw [h, beq_self_eq_true] at h1; cases h1
      cases m with
      | zero => exact False.elim (hne1 hhit)
      | succ m' =>
        have ⟨hge, hle, hret, hmin⟩ := firstReturn_spec f start fuel (f cur) m' (by omega) hhit
        refine ⟨by omega, by omega, by rw [Nat.add_comm]; exact hret, fun k hk1 hkl => ?_⟩
        cases k with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 hk1)
        | succ k' =>
          cases k' with
          | zero => exact hne1
          | succ k'' => exact hmin (k'' + 1) (by omega) (by omega)
    · simp only [ite_true]
      exact ⟨by omega, by omega, eq_of_beq h1, fun k hk1 hkl => False.elim (by omega)⟩

theorem orbitList_exact (f : α → α) (start : α) :
    ∀ (fuel : Nat) (cur : α) (acc : List α) (r : Nat),
      r ≤ fuel → 1 ≤ r → iter f r cur = start →
      (∀ k, 1 ≤ k → k < r → iter f k cur ≠ start) →
      ∀ y, y ∈ orbitList f start fuel cur acc ↔ y ∈ acc ∨ ∃ k, 1 ≤ k ∧ k < r ∧ y = iter f k cur
  | 0, _, _, r, hrf, hr1, _, _, _ => False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans hr1 hrf))
  | fuel + 1, cur, acc, r, hrf, hr1, hret, hmin, y => by
    unfold orbitList; dsimp only
    cases h1 : (f cur == start)
    · simp only [Bool.false_eq_true, ite_false]
      have hne1 : f cur ≠ start := fun h => by rw [h, beq_self_eq_true] at h1; cases h1
      have hr2 : 2 ≤ r := by
        cases r with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 hr1)
        | succ r' =>
          cases r' with
          | zero => exact False.elim (hne1 hret)
          | succ r'' => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r''))
      have ih := orbitList_exact f start fuel (f cur) (f cur :: acc) (r - 1)
        (Nat.sub_le_of_le_add hrf)
        (Nat.le_sub_of_add_le hr2)
        (by have hsub : (r - 1) + 1 = r := Nat.sub_add_cancel hr1
            change iter f ((r - 1) + 1) cur = start; rw [hsub]; exact hret)
        (fun k hk1 hkl => hmin (k + 1) (Nat.le_trans hk1 (Nat.le_succ k))
          (by have := Nat.add_lt_add_right hkl 1; rw [Nat.sub_add_cancel hr1] at this; exact this)) y
      rw [ih]
      constructor
      · rintro (hm | ⟨k, hk1, hkl, rfl⟩)
        · rcases List.mem_cons.mp hm with rfl | hacc
          · exact Or.inr ⟨1, Nat.le_refl 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hr2, rfl⟩
          · exact Or.inl hacc
        · exact Or.inr ⟨k + 1, Nat.le_trans hk1 (Nat.le_succ k),
            by have := Nat.add_lt_add_right hkl 1; rw [Nat.sub_add_cancel hr1] at this; exact this, rfl⟩
      · rintro (hacc | ⟨k, hk1, hkl, rfl⟩)
        · exact Or.inl (List.mem_cons_of_mem _ hacc)
        · cases k with
          | zero => exact False.elim (Nat.not_succ_le_zero 0 hk1)
          | succ k' =>
            cases k' with
            | zero => exact Or.inl (List.mem_cons_self ..)
            | succ k'' => exact Or.inr ⟨k'' + 1, Nat.succ_le_succ (Nat.zero_le k''),
                Nat.lt_sub_of_add_lt hkl, rfl⟩
    · simp only [ite_true]
      have hrEq1 : r = 1 := by
        dby_cases h : r = 1
        · exact h
        · exact False.elim (hmin 1 (Nat.le_refl 1) (Nat.lt_of_le_of_ne hr1 (fun h' => h h'.symm)) (eq_of_beq h1))
      exact ⟨fun hm => Or.inl hm, fun h => by rcases h with hm | ⟨k, hk1, hkl, _⟩; exact hm; rw [hrEq1] at hkl; exact False.elim (Nat.not_lt_of_ge hk1 hkl)⟩

/-- Exact orbit reachability relation. -/
def OrbitReach (f : α → α) (a b : α) : Prop := ∃ k, iter f k a = b

theorem orbitReach_refl (f : α → α) (a : α) : OrbitReach f a a := ⟨0, rfl⟩

theorem orbitReach_trans {f : α → α} {a b c : α} (h1 : OrbitReach f a b) (h2 : OrbitReach f b c) :
    OrbitReach f a c := by
  rcases h1 with ⟨k1, rfl⟩; rcases h2 with ⟨k2, rfl⟩
  exact ⟨k1 + k2, iter_add f k1 k2 a⟩

theorem orbitReach_symm {f : α → α} {L : List α} (hBij : IsBijOn f L) {a b : α}
    (ha : a ∈ L) (hab : OrbitReach f a b) : OrbitReach f b a := by
  rcases bij_has_period hBij ha with ⟨p, hp1, _, hper⟩
  rcases hab with ⟨k, rfl⟩
  have hmod : ∀ q : Nat, iter f (q * p) a = a := by
    intro q; induction q with
    | zero => rw [Nat.zero_mul]; rfl
    | succ q' ih => rw [Nat.succ_mul, iter_add, ih, hper]
  let q := k / p + 1
  have hle : k ≤ q * p := by
    dsimp only [q]
    have hdiv := Nat.div_add_mod k p
    have hlt := Nat.mod_lt k (by omega : 0 < p)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / p) p]; omega
  refine ⟨q * p - k, ?_⟩
  rw [← iter_add, Nat.add_sub_cancel' hle, hmod q]

theorem orbitList_mem_iff_reach {f : α → α} {L : List α} (hBij : IsBijOn f L)
    {fuel : Nat} (hfuel : L.length ≤ fuel) {x : α} (hx : x ∈ L) (y : α) :
    y ∈ orbitList f x fuel x [x] ↔ OrbitReach f x y := by
  rcases bij_has_period hBij hx with ⟨p, hp1, hple, hper⟩
  have hspec := firstReturn_spec f x (L.length + 1) x (p - 1) (by omega)
    (by rw [Nat.sub_add_cancel hp1]; exact hper)
  rcases hspec with ⟨hr1, hrle, hret, hmin⟩
  have hex := orbitList_exact f x fuel x [x] (firstReturn f x (L.length + 1) x)
    (by omega) hr1 hret hmin y
  rw [hex]
  constructor
  · rintro (hm | ⟨k, _, _, rfl⟩)
    · rcases List.mem_cons.mp hm with rfl | hnil
      · exact ⟨0, rfl⟩
      · cases hnil
    · exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    let r := firstReturn f x (L.length + 1) x
    have hmod : iter f k x = iter f (k % r) x := by
      have hdiv : k = r * (k / r) + k % r := (Nat.div_add_mod k r).symm
      have hmul : ∀ q : Nat, iter f (r * q) x = x := by
        intro q; induction q with
        | zero => rw [Nat.mul_zero]; rfl
        | succ q' ih => rw [Nat.mul_succ, iter_add, ih, hret]
      have hstep : iter f k x = iter f (r * (k / r) + k % r) x := congrArg (fun n => iter f n x) hdiv
      rw [hstep, iter_add, hmul]
    rw [hmod]
    have hlt : k % r < r := Nat.mod_lt k (by omega)
    cases hm : k % r with
    | zero => exact Or.inl (List.mem_cons_self ..)
    | succ m => exact Or.inr ⟨m + 1, by omega, by omega, rfl⟩

/-- Exact cycle-counting loop matching `Defs.countFacesAux`. -/
def cycCountAux (f : α → α) (fuel : Nat) : List α → List α → Nat → Nat
  | [], _, cnt => cnt
  | h :: rest, vis, cnt =>
    if vis.contains h then cycCountAux f fuel rest vis cnt
    else
      let cyc := orbitList f h fuel h [h]
      cycCountAux f fuel rest (cyc ++ vis) (cnt + 1)

/-- Number of disjoint cycles of `f` on `L`. -/
def cycCount (f : α → α) (L : List α) : Nat :=
  cycCountAux f (L.length + 1) L [] 0

theorem cycCountAux_add (f : α → α) (fuel : Nat) :
    ∀ (xs vis : List α) (cnt k : Nat),
      cycCountAux f fuel xs vis (cnt + k) = cycCountAux f fuel xs vis cnt + k
  | [], _, _, _ => rfl
  | h :: rest, vis, cnt, k => by
    unfold cycCountAux
    cases vis.contains h
    · simp only [Bool.false_eq_true, ite_false]
      rw [Nat.add_right_comm, cycCountAux_add f fuel rest _ (cnt + 1) k]
    · simp only [ite_true]
      exact cycCountAux_add f fuel rest vis cnt k

theorem cycCountAux_vis_ext (f : α → α) (fuel : Nat) :
    ∀ (xs vis₁ vis₂ : List α) (cnt : Nat),
      (∀ y, y ∈ vis₁ ↔ y ∈ vis₂) →
      cycCountAux f fuel xs vis₁ cnt = cycCountAux f fuel xs vis₂ cnt
  | [], _, _, _, _ => rfl
  | h :: rest, vis₁, vis₂, cnt, hext => by
    unfold cycCountAux
    have hcon : vis₁.contains h = vis₂.contains h := by
      cases hc1 : vis₁.contains h <;> cases hc2 : vis₂.contains h
      · rfl
      · have hm := (hext h).mpr (List.contains_iff_mem.mp hc2)
        rw [List.contains_iff_mem.mpr hm] at hc1; cases hc1
      · have hm := (hext h).mp (List.contains_iff_mem.mp hc1)
        rw [List.contains_iff_mem.mpr hm] at hc2; cases hc2
      · rfl
    rw [hcon]
    cases vis₂.contains h
    · simp only [Bool.false_eq_true, ite_false]
      apply cycCountAux_vis_ext f fuel rest _ _ (cnt + 1)
      intro y; simp only [List.mem_append, hext y]
    · simp only [ite_true]
      exact cycCountAux_vis_ext f fuel rest vis₁ vis₂ cnt hext

theorem cycCountAux_fuel_eq {f : α → α} {L : List α} (hBij : IsBijOn f L)
    {fuel₁ fuel₂ : Nat} (hf1 : L.length ≤ fuel₁) (hf2 : L.length ≤ fuel₂) :
    ∀ (xs vis : List α) (cnt : Nat), (∀ x ∈ xs, x ∈ L) →
      cycCountAux f fuel₁ xs vis cnt = cycCountAux f fuel₂ xs vis cnt
  | [], _, _, _ => rfl
  | h :: rest, vis, cnt, hsub => by
    unfold cycCountAux
    have hh : h ∈ L := hsub h (List.mem_cons_self ..)
    have hr : ∀ x ∈ rest, x ∈ L := fun x hx => hsub x (List.mem_cons_of_mem h hx)
    cases vis.contains h
    · simp only [Bool.false_eq_true, ite_false]
      rw [cycCountAux_fuel_eq hBij hf1 hf2 rest _ (cnt + 1) hr]
      apply cycCountAux_vis_ext f fuel₂ rest _ _ (cnt + 1)
      intro y
      simp only [List.mem_append, orbitList_mem_iff_reach hBij hf1 hh, orbitList_mem_iff_reach hBij hf2 hh]
    · simp only [ite_true]
      exact cycCountAux_fuel_eq hBij hf1 hf2 rest vis cnt hr

theorem cycCountAux_swap_cons {f : α → α} {L : List α} (hBij : IsBijOn f L)
    {fuel : Nat} (hfuel : L.length ≤ fuel) (a b : α) (ha : a ∈ L) (hb : b ∈ L)
    (rest vis : List α) (cnt : Nat) :
    cycCountAux f fuel (a :: b :: rest) vis cnt = cycCountAux f fuel (b :: a :: rest) vis cnt := by
  unfold cycCountAux
  cases hva : vis.contains a <;> cases hvb : vis.contains b
  · simp only [Bool.false_eq_true, ite_false]
    unfold cycCountAux
    have hOrbA := orbitList_mem_iff_reach hBij hfuel ha
    have hOrbB := orbitList_mem_iff_reach hBij hfuel hb
    cases hab : (orbitList f a fuel a [a]).contains b
    ·
      have hba : (orbitList f b fuel b [b]).contains a = false := by
        cases h : (orbitList f b fuel b [b]).contains a
        · rfl
        · have hr : OrbitReach f b a := (hOrbB a).mp (List.contains_iff_mem.mp h)
          have hr' : OrbitReach f a b := orbitReach_symm hBij hb hr
          rw [List.contains_iff_mem.mpr ((hOrbA b).mpr hr')] at hab; cases hab
      have hc1 : (orbitList f a fuel a [a] ++ vis).contains b = false := by
        cases h : (orbitList f a fuel a [a] ++ vis).contains b
        · rfl
        · rcases List.mem_append.mp (List.contains_iff_mem.mp h) with h1 | h2
          · rw [List.contains_iff_mem.mpr h1] at hab; cases hab
          · rw [List.contains_iff_mem.mpr h2] at hvb; cases hvb
      have hc2 : (orbitList f b fuel b [b] ++ vis).contains a = false := by
        cases h : (orbitList f b fuel b [b] ++ vis).contains a
        · rfl
        · rcases List.mem_append.mp (List.contains_iff_mem.mp h) with h1 | h2
          · rw [List.contains_iff_mem.mpr h1] at hba; cases hba
          · rw [List.contains_iff_mem.mpr h2] at hva; cases hva
      rw [hc1, hc2]; simp only [Bool.false_eq_true, ite_false]
      apply cycCountAux_vis_ext f fuel rest _ _ (cnt + 1 + 1)
      intro y; simp only [List.mem_append]
      exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3),
             fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)⟩
    ·
      have hrAB : OrbitReach f a b := (hOrbA b).mp (List.contains_iff_mem.mp hab)
      have hrBA : OrbitReach f b a := orbitReach_symm hBij ha hrAB
      have hc1 : (orbitList f a fuel a [a] ++ vis).contains b = true :=
        List.contains_iff_mem.mpr (List.mem_append_left _ ((hOrbA b).mpr hrAB))
      have hc2 : (orbitList f b fuel b [b] ++ vis).contains a = true :=
        List.contains_iff_mem.mpr (List.mem_append_left _ ((hOrbB a).mpr hrBA))
      rw [hc1, hc2]; simp only [ite_true]
      apply cycCountAux_vis_ext f fuel rest _ _ (cnt + 1)
      intro y; simp only [List.mem_append, hOrbA y, hOrbB y]
      exact ⟨fun h => by rcases h with h1 | h2; exact Or.inl (orbitReach_trans hrBA h1); exact Or.inr h2,
             fun h => by rcases h with h1 | h2; exact Or.inl (orbitReach_trans hrAB h1); exact Or.inr h2⟩
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    unfold cycCountAux
    have hc1 : (orbitList f a fuel a [a] ++ vis).contains b = true :=
      List.contains_iff_mem.mpr (List.mem_append_right _ (List.contains_iff_mem.mp hvb))
    rw [hc1, hva]; simp only [Bool.false_eq_true, ite_false, ite_true]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    unfold cycCountAux
    have hc2 : (orbitList f b fuel b [b] ++ vis).contains a = true :=
      List.contains_iff_mem.mpr (List.mem_append_right _ (List.contains_iff_mem.mp hva))
    rw [hc2, hvb]; simp only [Bool.false_eq_true, ite_false, ite_true]
  · simp only [ite_true]
    unfold cycCountAux
    rw [hva, hvb]; simp only [ite_true]

theorem listPerm_mem {L₁ L₂ : List α} (hp : ListPerm L₁ L₂) : ∀ x, x ∈ L₁ ↔ x ∈ L₂ := by
  induction hp with
  | nil => intro _; exact Iff.rfl
  | cons a _ ih => intro x; simp only [List.mem_cons, ih x]
  | swap a b l =>
    intro x; simp only [List.mem_cons]
    exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3),
           fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)⟩
  | trans _ _ ih1 ih2 => intro x; exact (ih1 x).trans (ih2 x)

theorem listPerm_length {L₁ L₂ : List α} (hp : ListPerm L₁ L₂) : L₁.length = L₂.length := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]
  | swap _ _ _ => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem cycCountAux_perm {f : α → α} {L : List α} (hBij : IsBijOn f L)
    {fuel : Nat} (hfuel : L.length ≤ fuel) {xs₁ xs₂ : List α} (hp : ListPerm xs₁ xs₂) :
    ∀ (vis : List α) (cnt : Nat), (∀ x ∈ xs₁, x ∈ L) →
      cycCountAux f fuel xs₁ vis cnt = cycCountAux f fuel xs₂ vis cnt := by
  induction hp with
  | nil => intro _ _ _; rfl
  | cons a hp' ih =>
    intro vis cnt hsub
    unfold cycCountAux
    have hsub' : ∀ x ∈ _, x ∈ L := fun x hx => hsub x (List.mem_cons_of_mem a hx)
    cases vis.contains a
    · simp only [Bool.false_eq_true, ite_false]; exact ih _ (cnt + 1) hsub'
    · simp only [ite_true]; exact ih vis cnt hsub'
  | swap a b rest =>
    intro vis cnt hsub
    exact cycCountAux_swap_cons hBij hfuel b a
      (hsub b (List.mem_cons_self ..)) (hsub a (List.mem_cons_of_mem b (List.mem_cons_self ..))) rest vis cnt
  | trans hp1 hp2 ih1 ih2 =>
    intro vis cnt hsub
    have hsub2 : ∀ x ∈ _, x ∈ L := fun x hx => hsub x ((listPerm_mem hp1 x).mpr hx)
    exact (ih1 vis cnt hsub).trans (ih2 vis cnt hsub2)

/-- **THEOREM (`cycCount` Permutation Invariance):** -/
theorem cycCount_perm {f : α → α} {L₁ L₂ : List α} (hBij : IsBijOn f L₁) (hp : ListPerm L₁ L₂) :
    cycCount f L₁ = cycCount f L₂ := by
  unfold cycCount
  rw [listPerm_length hp]
  exact cycCountAux_perm hBij (by rw [← listPerm_length hp]; omega) hp [] 0 (fun _ h => h)

/-- Helper: partition a list by a Boolean predicate via `ListPerm` (`L ~ L.filter p ++ L.filter (!p)`). -/
theorem listPerm_filter_split (p : α → Bool) : ∀ (L : List α),
    ListPerm L (L.filter p ++ L.filter (fun x => !p x))
  | [] => ListPerm.nil
  | x :: xs => by
    have ih := listPerm_filter_split p xs
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      have hPush : ∀ (A B : List α), ListPerm (x :: (A ++ B)) (A ++ x :: B) := by
        intro A B; induction A with
        | nil => exact ListPerm.refl _
        | cons a as iha => exact ListPerm.trans (ListPerm.swap a x (as ++ B)) (ListPerm.cons a iha)
      exact ListPerm.trans (ListPerm.cons x ih) (hPush _ _)
    · simp only [List.filter_cons, hpx, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, List.cons_append]
      exact ListPerm.cons x ih

/-- Helper: if every `x ∈ xs` is already in `vis`, `cycCountAux` adds `0`. -/
theorem cycCountAux_all_vis (f : α → α) (fuel : Nat) :
    ∀ (xs vis : List α) (cnt : Nat), (∀ x ∈ xs, x ∈ vis) →
      cycCountAux f fuel xs vis cnt = cnt
  | [], _, _, _ => rfl
  | h :: rest, vis, cnt, hall => by
    unfold cycCountAux
    rw [List.contains_iff_mem.mpr (hall h (List.mem_cons_self ..))]
    simp only [ite_true]
    exact cycCountAux_all_vis f fuel rest vis cnt (fun x hx => hall x (List.mem_cons_of_mem h hx))

/-- Helper: if `vis` is disjoint from all orbits starting in `xs`, `vis` can be dropped. -/
theorem cycCountAux_vis_disj {f : α → α} {L : List α} (hBij : IsBijOn f L)
    {fuel : Nat} (hfuel : L.length ≤ fuel) :
    ∀ (xs vis₁ vis₂ : List α) (cnt : Nat),
      (∀ x ∈ xs, x ∈ L) →
      (∀ x ∈ xs, ∀ y ∈ vis₂, ¬ OrbitReach f x y) →
      cycCountAux f fuel xs (vis₁ ++ vis₂) cnt = cycCountAux f fuel xs vis₁ cnt
  | [], _, _, _, _, _ => rfl
  | h :: rest, vis₁, vis₂, cnt, hsub, hdisj => by
    unfold cycCountAux
    have hnot2 : h ∉ vis₂ := fun hm => hdisj h (List.mem_cons_self ..) h hm (orbitReach_refl f h)
    have hcon : (vis₁ ++ vis₂).contains h = vis₁.contains h := by
      cases h1 : (vis₁ ++ vis₂).contains h <;> cases h2 : vis₁.contains h
      · rfl
      · rw [List.contains_iff_mem.mpr (List.mem_append_left _ (List.contains_iff_mem.mp h2))] at h1; cases h1
      · rcases List.mem_append.mp (List.contains_iff_mem.mp h1) with ha | hb
        · rw [List.contains_iff_mem.mpr ha] at h2; cases h2
        · exact False.elim (hnot2 hb)
      · rfl
    rw [hcon]
    have hsub' : ∀ x ∈ rest, x ∈ L := fun x hx => hsub x (List.mem_cons_of_mem h hx)
    have hdisj' : ∀ x ∈ rest, ∀ y ∈ vis₂, ¬ OrbitReach f x y :=
      fun x hx => hdisj x (List.mem_cons_of_mem h hx)
    cases vis₁.contains h
    · simp only [Bool.false_eq_true, ite_false]
      rw [← List.append_assoc]
      exact cycCountAux_vis_disj hBij hfuel rest _ vis₂ (cnt + 1) hsub' hdisj'
    · simp only [ite_true]
      exact cycCountAux_vis_disj hBij hfuel rest vis₁ vis₂ cnt hsub' hdisj'

/-- **THEOREM (Peeling One Orbit from `cycCount`):**
    If `a ∈ L` and `R = L.filter (fun x => !(orbitList f a (L.length + 1) a [a]).contains x)`,
    then `IsBijOn f R` and `cycCount f L = 1 + cycCount f R`! -/
theorem cycCount_peel_orbit {f : α → α} {L : List α} (hBij : IsBijOn f L) {a : α} (ha : a ∈ L) :
    let orb := orbitList f a (L.length + 1) a [a]
    let R := L.filter (fun x => !orb.contains x)
    IsBijOn f R ∧ cycCount f L = 1 + cycCount f R := by
  intro orb R
  have hOrb := orbitList_mem_iff_reach hBij (by omega : L.length ≤ L.length + 1) ha
  have hFilterNoDup : ∀ (p : α → Bool) (xs : List α), NoDupList xs → NoDupList (xs.filter p) := by
    intro p xs; induction xs with
    | nil => intro _; exact True.intro
    | cons x rest ih =>
      rintro ⟨hnot, hnd⟩
      simp only [List.filter_cons]
      cases p x
      · simp only [Bool.false_eq_true, ite_false]; exact ih hnd
      · simp only [ite_true]
        exact ⟨fun hm => hnot (List.mem_filter.mp hm).1, ih hnd⟩
  have hRBij : IsBijOn f R := by
    refine ⟨hFilterNoDup _ L hBij.1, ?_, fun x hx y hy hEq =>
      hBij.2.2 x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hEq⟩
    intro x hx
    have ⟨hxL, hxNot⟩ := List.mem_filter.mp hx
    simp only [Bool.not_eq_true'] at hxNot
    apply List.mem_filter.mpr
    refine ⟨hBij.2.1 x hxL, ?_⟩
    cases h : orb.contains (f x)
    · rfl
    · have hr : OrbitReach f a (f x) := (hOrb (f x)).mp (List.contains_iff_mem.mp h)
      have hr' : OrbitReach f a x := orbitReach_trans hr (orbitReach_symm hBij hxL ⟨1, rfl⟩)
      rw [List.contains_iff_mem.mpr ((hOrb x).mpr hr')] at hxNot; cases hxNot
  refine ⟨hRBij, ?_⟩
  let C := L.filter (fun x => orb.contains x)
  have hPerm : ListPerm L (C ++ R) := listPerm_filter_split (fun x => orb.contains x) L
  have haC : a ∈ C := List.mem_filter.mpr ⟨ha, List.contains_iff_mem.mpr ((hOrb a).mpr (orbitReach_refl f a))⟩
  have hPermA : ∃ C', ListPerm C (a :: C') := by
    have aux : ∀ (xs : List α), a ∈ xs → ∃ xs', ListPerm xs (a :: xs') := by
      intro xs; induction xs with
      | nil => intro h; cases h
      | cons x rest ih =>
        intro hm
        rcases List.mem_cons.mp hm with rfl | hr
        · exact ⟨rest, ListPerm.refl _⟩
        · rcases ih hr with ⟨rest', hp'⟩
          exact ⟨x :: rest', ListPerm.trans (ListPerm.cons x hp') (ListPerm.swap a x rest')⟩
    exact aux C haC
  rcases hPermA with ⟨C', hpC⟩
  have hPermApp : ∀ (A₁ A₂ B : List α), ListPerm A₁ A₂ → ListPerm (A₁ ++ B) (A₂ ++ B) := by
    intro A₁ A₂ B hp; induction hp with
    | nil => exact ListPerm.refl _
    | cons x _ ih => exact ListPerm.cons x ih
    | swap x y l => exact ListPerm.swap x y (l ++ B)
    | trans _ _ ih1 ih2 => exact ListPerm.trans ih1 ih2
  have hPermAll : ListPerm L (a :: (C' ++ R)) := ListPerm.trans hPerm (hPermApp C (a :: C') R hpC)
  have hFuelL : L.length ≤ L.length + 1 := by omega
  have hRLe : R.length ≤ L.length := by
    have := nodup_length_le R L hRBij.1 hBij.1 (fun x hx => (List.mem_filter.mp hx).1)
    exact this
  calc cycCount f L
      = cycCountAux f (L.length + 1) (a :: (C' ++ R)) [] 0 :=
          cycCountAux_perm hBij hFuelL hPermAll [] 0 (fun _ h => h)
    _ = cycCountAux f (L.length + 1) (C' ++ R) (orb ++ []) 1 := by rfl
    _ = cycCountAux f (L.length + 1) R (orb ++ []) 1 := by
          have hAllC' : ∀ x ∈ C', x ∈ orb ++ [] := fun x hx =>
            List.mem_append_left _ (List.contains_iff_mem.mp (List.mem_filter.mp ((listPerm_mem hpC x).mpr (List.mem_cons_of_mem a hx))).2)
          have auxApp : ∀ (A B vis : List α) (cnt : Nat), (∀ x ∈ A, x ∈ vis) →
              cycCountAux f (L.length + 1) (A ++ B) vis cnt = cycCountAux f (L.length + 1) B vis cnt := by
            intro A B vis cnt hall; induction A with
            | nil => rfl
            | cons x xs iha =>
              rw [List.cons_append]
              change (if vis.contains x then cycCountAux f (L.length + 1) (xs ++ B) vis cnt else _) = _
              rw [List.contains_iff_mem.mpr (hall x (List.mem_cons_self ..))]
              simp only [ite_true]
              exact iha (fun y hy => hall y (List.mem_cons_of_mem x hy))
          exact auxApp C' R (orb ++ []) 1 hAllC'
    _ = cycCountAux f (L.length + 1) R [] 1 := by
          have hDisj : ∀ x ∈ R, ∀ y ∈ orb, ¬ OrbitReach f x y := by
            intro x hx y hy hr
            have ⟨hxL, hxNot⟩ := List.mem_filter.mp hx
            simp only [Bool.not_eq_true'] at hxNot
            have hax : OrbitReach f a x := orbitReach_trans ((hOrb y).mp hy) (orbitReach_symm hBij hxL hr)
            rw [List.contains_iff_mem.mpr ((hOrb x).mpr hax)] at hxNot; cases hxNot
          have h := cycCountAux_vis_disj hBij hFuelL R [] orb 1
            (fun x hx => (List.mem_filter.mp hx).1) hDisj
          rw [List.nil_append] at h; rw [List.append_nil]; exact h
    _ = cycCountAux f (L.length + 1) R [] 0 + 1 := cycCountAux_add f (L.length + 1) R [] 0 1
    _ = 1 + cycCount f R := by
          unfold cycCount
          rw [cycCountAux_fuel_eq hRBij (by omega : R.length ≤ L.length + 1) (by omega : R.length ≤ R.length + 1) R [] 0 (fun _ h => h)]
          omega

/-- Swap the outputs of `f` at two points `a, b`. -/
def swapOut (f : α → α) (a b : α) (x : α) : α :=
  if x == a then f b else if x == b then f a else f x

theorem swapOut_involutive (f : α → α) (a b x : α) :
    swapOut (swapOut f a b) a b x = f x := by
  unfold swapOut
  cases ha : (x == a) <;> cases hb : (x == b)
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [Bool.false_eq_true, ite_false, ite_true, beq_self_eq_true]
    rw [eq_of_beq hb]
  · simp only [Bool.false_eq_true, ite_false, ite_true, beq_self_eq_true]
    have h1 : x = a := eq_of_beq ha
    subst h1
    have hne : (b == x) = false := by
      cases h : (b == x)
      · rfl
      · rw [eq_of_beq h, beq_self_eq_true] at hb; cases hb
    rw [hne]; simp only [Bool.false_eq_true, ite_false]
  · have h1 : x = a := eq_of_beq ha; have h2 : x = b := eq_of_beq hb
    subst h1; subst h2; simp only [ite_true, beq_self_eq_true]

theorem swapOut_isBijOn {f : α → α} {L : List α} (hBij : IsBijOn f L)
    {a b : α} (ha : a ∈ L) (hb : b ∈ L) : IsBijOn (swapOut f a b) L := by
  refine ⟨hBij.1, fun x hx => ?_, fun x hx y hy hEq => ?_⟩
  · unfold swapOut
    cases x == a <;> cases x == b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact hBij.2.1 x hx
    · exact hBij.2.1 a ha
    · exact hBij.2.1 b hb
    · exact hBij.2.1 b hb
  · unfold swapOut at hEq
    cases hxa : (x == a) <;> cases hxb : (x == b) <;> cases hya : (y == a) <;> cases hyb : (y == b) <;>
      simp only [hxa, hxb, hya, hyb, Bool.false_eq_true, ite_false, ite_true] at hEq
    · exact hBij.2.2 x hx y hy hEq
    · have := hBij.2.2 x hx a ha hEq; rw [this, beq_self_eq_true] at hxa; cases hxa
    · have := hBij.2.2 x hx b hb hEq; rw [this, beq_self_eq_true] at hxb; cases hxb
    · have := hBij.2.2 x hx b hb hEq; rw [this, beq_self_eq_true] at hxb; cases hxb
    · have := hBij.2.2 a ha y hy hEq; rw [← this, beq_self_eq_true] at hya; cases hya
    · exact (eq_of_beq hxb).trans (eq_of_beq hyb).symm
    · have hEqAB := hBij.2.2 a ha b hb hEq
      exact (eq_of_beq hxb).trans (hEqAB.symm.trans (eq_of_beq hya).symm)
    · exact (eq_of_beq hxb).trans (eq_of_beq hyb).symm
    · have := hBij.2.2 b hb y hy hEq; rw [← this, beq_self_eq_true] at hyb; cases hyb
    · have hEqBA := hBij.2.2 b hb a ha hEq
      exact (eq_of_beq hxa).trans (hEqBA.symm.trans (eq_of_beq hyb).symm)
    · exact (eq_of_beq hxa).trans (eq_of_beq hya).symm
    · exact (eq_of_beq hxa).trans (eq_of_beq hya).symm
    · have := hBij.2.2 b hb y hy hEq; rw [← this, beq_self_eq_true] at hyb; cases hyb
    · exact (eq_of_beq hxb).trans (eq_of_beq hyb).symm
    · exact (eq_of_beq hxa).trans (eq_of_beq hya).symm
    · exact (eq_of_beq hxa).trans (eq_of_beq hya).symm

/-- Helper: `cycCount` depends only on `f`'s values on `L`. -/
theorem cycCount_congr_on {f g : α → α} {L : List α} (hBij : IsBijOn f L)
    (hEq : ∀ x ∈ L, f x = g x) : cycCount f L = cycCount g L := by
  have hOrbEq : ∀ (fuel : Nat) (start cur : α) (acc : List α),
      cur ∈ L → orbitList f start fuel cur acc = orbitList g start fuel cur acc := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _; rfl
    | succ fuel' ih =>
      intro start cur acc hcur
      unfold orbitList; dsimp only
      rw [hEq cur hcur]
      cases h : (g cur == start)
      · simp only [Bool.false_eq_true, ite_false]
        exact ih start (g cur) (g cur :: acc) (by rw [← hEq cur hcur]; exact hBij.2.1 cur hcur)
      · simp only [ite_true]
  have hAuxEq : ∀ (xs vis : List α) (cnt : Nat), (∀ x ∈ xs, x ∈ L) →
      cycCountAux f (L.length + 1) xs vis cnt = cycCountAux g (L.length + 1) xs vis cnt := by
    intro xs; induction xs with
    | nil => intro _ _ _; rfl
    | cons x rest ih =>
      intro vis cnt hsub
      unfold cycCountAux
      cases vis.contains x
      · simp only [Bool.false_eq_true, ite_false]
        rw [hOrbEq (L.length + 1) x x [x] (hsub x (List.mem_cons_self ..))]
        exact ih _ (cnt + 1) (fun y hy => hsub y (List.mem_cons_of_mem x hy))
      · simp only [ite_true]
        exact ih vis cnt (fun y hy => hsub y (List.mem_cons_of_mem x hy))
  exact hAuxEq L [] 0 (fun _ h => h)

/-- **THEOREM (Single-Transposition Cycle-Count — Disjoint Cycles Merge, `-1`):**
    Swapping outputs at `a, b ∈ L` in DIFFERENT cycles of `f` decreases `cycCount` by `1`! -/
theorem cycCount_swapOut_diff {f : α → α} {L : List α} (hBij : IsBijOn f L)
    {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hDiff : ¬ OrbitReach f a b) :
    cycCount (swapOut f a b) L + 1 = cycCount f L := by
  let g := swapOut f a b
  have hGBij : IsBijOn g L := swapOut_isBijOn hBij ha hb
  have habNe : a ≠ b := fun h => hDiff (h ▸ orbitReach_refl f a)
  have hStepNe : ∀ z, z ≠ a → z ≠ b → g z = f z := by
    intro z hza hzb; unfold g swapOut
    have h1 : (z == a) = false := by cases h : (z == a); rfl; exact False.elim (hza (eq_of_beq h))
    have h2 : (z == b) = false := by cases h : (z == b); rfl; exact False.elim (hzb (eq_of_beq h))
    rw [h1, h2]; rfl
  have hGa : g a = f b := by unfold g swapOut; rw [beq_self_eq_true]; rfl
  have hGb : g b = f a := by
    unfold g swapOut
    have h1 : (b == a) = false := by cases h : (b == a); rfl; exact False.elim (habNe (eq_of_beq h).symm)
    rw [h1, beq_self_eq_true]; rfl
  have hOrbG_iff : ∀ y, OrbitReach g a y ↔ OrbitReach f a y ∨ OrbitReach f b y := by
    intro y
    constructor
    · rintro ⟨k, rfl⟩
      have aux : ∀ m, OrbitReach f a (iter g m a) ∨ OrbitReach f b (iter g m a) := by
        intro m; induction m with
        | zero => exact Or.inl (orbitReach_refl f a)
        | succ m' ih =>
          rw [iter_succ_right]
          cases hza : (iter g m' a == a)
          · have hzaNe : iter g m' a ≠ a := fun h => by rw [h, beq_self_eq_true] at hza; cases hza
            cases hzb : (iter g m' a == b)
            · have hzbNe : iter g m' a ≠ b := fun h => by rw [h, beq_self_eq_true] at hzb; cases hzb
              rw [hStepNe (iter g m' a) hzaNe hzbNe]
              rcases ih with h1 | h2
              · exact Or.inl (orbitReach_trans h1 ⟨1, rfl⟩)
              · exact Or.inr (orbitReach_trans h2 ⟨1, rfl⟩)
            · rw [eq_of_beq hzb, hGb]; exact Or.inl ⟨1, rfl⟩
          · rw [eq_of_beq hza, hGa]; exact Or.inr ⟨1, rfl⟩
      exact aux k
    ·
      rcases bij_has_period hBij ha with ⟨pa, hpa1, _, hperA⟩
      rcases bij_has_period hBij hb with ⟨pb, hpb1, _, hperB⟩
      have hminA := firstReturn_spec f a (L.length + 1) a (pa - 1) (by omega)
        (by rw [Nat.sub_add_cancel hpa1]; exact hperA)
      have hminB := firstReturn_spec f b (L.length + 1) b (pb - 1) (by omega)
        (by rw [Nat.sub_add_cancel hpb1]; exact hperB)
      let ra := firstReturn f a (L.length + 1) a
      let rb := firstReturn f b (L.length + 1) b
      have hGpathB : ∀ m, 1 ≤ m → m ≤ rb → iter g m a = iter f m b := by
        intro m hm1 hmle; induction m with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 hm1)
        | succ m' ih =>
          cases m' with
          | zero => exact hGa
          | succ m'' =>
            have hprev := ih (by omega) (by omega)
            rw [iter_succ_right g (m'' + 1) a, hprev, iter_succ_right f (m'' + 1) b]
            have hneA : iter f (m'' + 1) b ≠ a := fun hEq =>
              hDiff (orbitReach_symm hBij hb ⟨m'' + 1, hEq⟩)
            have hneB : iter f (m'' + 1) b ≠ b := hminB.2.2.2 (m'' + 1) (by omega) (by omega)
            exact hStepNe _ hneA hneB
      have hGpathA : ∀ m, 1 ≤ m → m ≤ ra → iter g m b = iter f m a := by
        intro m hm1 hmle; induction m with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 hm1)
        | succ m' ih =>
          cases m' with
          | zero => exact hGb
          | succ m'' =>
            have hprev := ih (by omega) (by omega)
            rw [iter_succ_right g (m'' + 1) b, hprev, iter_succ_right f (m'' + 1) a]
            have hneB : iter f (m'' + 1) a ≠ b := fun hEq => hDiff ⟨m'' + 1, hEq⟩
            have hneA : iter f (m'' + 1) a ≠ a := hminA.2.2.2 (m'' + 1) (by omega) (by omega)
            exact hStepNe _ hneA hneB
      have hAB_g : OrbitReach g a b := ⟨rb, (hGpathB rb hminB.1 (Nat.le_refl rb)).trans hminB.2.2.1⟩
      rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      ·
        have hmod : iter f k a = iter f (k % ra) a := by
          have hdiv : k = ra * (k / ra) + k % ra := (Nat.div_add_mod k ra).symm
          have hmul : ∀ q, iter f (ra * q) a = a := by
            intro q; induction q with
            | zero => rw [Nat.mul_zero]; rfl
            | succ q' ih => rw [Nat.mul_succ, iter_add, ih, hminA.2.2.1]
          have hstep : iter f k a = iter f (ra * (k / ra) + k % ra) a := congrArg (fun n => iter f n a) hdiv
          rw [hstep, iter_add, hmul]
        rw [hmod]
        have hlt : k % ra < ra := Nat.mod_lt k (by omega)
        cases hm : k % ra with
        | zero => exact orbitReach_refl g a
        | succ m => exact orbitReach_trans hAB_g ⟨m + 1, hGpathA (m + 1) (by omega) (by omega)⟩
      · have hmod : iter f k b = iter f (k % rb) b := by
          have hdiv : k = rb * (k / rb) + k % rb := (Nat.div_add_mod k rb).symm
          have hmul : ∀ q, iter f (rb * q) b = b := by
            intro q; induction q with
            | zero => rw [Nat.mul_zero]; rfl
            | succ q' ih => rw [Nat.mul_succ, iter_add, ih, hminB.2.2.1]
          have hstep : iter f k b = iter f (rb * (k / rb) + k % rb) b := congrArg (fun n => iter f n b) hdiv
          rw [hstep, iter_add, hmul]
        rw [hmod]
        have hlt : k % rb < rb := Nat.mod_lt k (by omega)
        cases hm : k % rb with
        | zero => exact hAB_g
        | succ m => exact ⟨m + 1, hGpathB (m + 1) (by omega) (by omega)⟩
  have ⟨hR1Bij, hCyc1⟩ := cycCount_peel_orbit hBij ha
  let orbA := orbitList f a (L.length + 1) a [a]
  let R1 := L.filter (fun x => !orbA.contains x)
  have hOrbA := orbitList_mem_iff_reach hBij (by omega : L.length ≤ L.length + 1) ha
  have hbR1 : b ∈ R1 := by
    apply List.mem_filter.mpr
    refine ⟨hb, ?_⟩
    cases h : orbA.contains b
    · rfl
    · exact False.elim (hDiff ((hOrbA b).mp (List.contains_iff_mem.mp h)))
  have ⟨hR2Bij, hCyc2⟩ := cycCount_peel_orbit hR1Bij hbR1
  let orbB := orbitList f b (R1.length + 1) b [b]
  let R2 := R1.filter (fun x => !orbB.contains x)
  have ⟨hRGBij, hCycG⟩ := cycCount_peel_orbit hGBij ha
  let orbG := orbitList g a (L.length + 1) a [a]
  let RG := L.filter (fun x => !orbG.contains x)
  have hOrbB := orbitList_mem_iff_reach hR1Bij (by omega : R1.length ≤ R1.length + 1) hbR1
  have hOrbG := orbitList_mem_iff_reach hGBij (by omega : L.length ≤ L.length + 1) ha
  have hR2EqRG : R2 = RG := by
    dsimp only [R2, R1, RG]
    rw [List.filter_filter]
    have hPred : ∀ x ∈ L, ((!orbB.contains x) && (!orbA.contains x)) = (!orbG.contains x) := by
      intro x _
      have hiffB : orbB.contains x = true ↔ OrbitReach f b x :=
        ⟨fun h => (hOrbB x).mp (List.contains_iff_mem.mp h),
         fun h => List.contains_iff_mem.mpr ((hOrbB x).mpr h)⟩
      have hiffA : orbA.contains x = true ↔ OrbitReach f a x :=
        ⟨fun h => (hOrbA x).mp (List.contains_iff_mem.mp h),
         fun h => List.contains_iff_mem.mpr ((hOrbA x).mpr h)⟩
      have hiffG : orbG.contains x = true ↔ OrbitReach f a x ∨ OrbitReach f b x :=
        ⟨fun h => (hOrbG_iff x).mp ((hOrbG x).mp (List.contains_iff_mem.mp h)),
         fun h => List.contains_iff_mem.mpr ((hOrbG x).mpr ((hOrbG_iff x).mpr h))⟩
      cases h1 : orbB.contains x <;> cases h2 : orbA.contains x <;> cases h3 : orbG.contains x
      · rfl
      · rcases hiffG.mp h3 with hr | hr
        · rw [hiffA.mpr hr] at h2; cases h2
        · rw [hiffB.mpr hr] at h1; cases h1
      · rw [hiffG.mpr (Or.inl (hiffA.mp h2))] at h3; cases h3
      · rfl
      · rw [hiffG.mpr (Or.inr (hiffB.mp h1))] at h3; cases h3
      · rfl
      · rw [hiffG.mpr (Or.inl (hiffA.mp h2))] at h3; cases h3
      · rfl
    have auxFilt : ∀ (p q : α → Bool) (xs : List α), (∀ x ∈ xs, p x = q x) → xs.filter p = xs.filter q := by
      intro p q xs; induction xs with
      | nil => intro _; rfl
      | cons x rest ih =>
        intro hpq
        simp only [List.filter_cons, hpq x (List.mem_cons_self ..)]
        cases q x <;> simp only [Bool.false_eq_true, ite_false, ite_true]
        · exact ih (fun y hy => hpq y (List.mem_cons_of_mem x hy))
        · exact congrArg (x :: ·) (ih (fun y hy => hpq y (List.mem_cons_of_mem x hy)))
    exact auxFilt _ _ L hPred
  have hCongr : cycCount f RG = cycCount g RG := by
    apply cycCount_congr_on (hR2EqRG ▸ hR2Bij)
    intro x hx
    have ⟨_, hxNot⟩ := List.mem_filter.mp hx
    simp only [Bool.not_eq_true'] at hxNot
    have hneA : x ≠ a := fun h => by
      subst h
      have := List.contains_iff_mem.mpr ((hOrbG x).mpr (orbitReach_refl g x))
      rw [this] at hxNot; cases hxNot
    have hneB : x ≠ b := fun h => by
      subst h
      have := List.contains_iff_mem.mpr ((hOrbG x).mpr ((hOrbG_iff x).mpr (Or.inr (orbitReach_refl f x))))
      rw [this] at hxNot; cases hxNot
    exact (hStepNe x hneA hneB).symm
  dsimp only [R2, R1, RG, orbA, orbB, orbG] at hR2EqRG hCongr
  rw [hCycG, hCyc1, hCyc2, hR2EqRG, hCongr]; omega

/-- **THEOREM (Single-Transposition Cycle-Count — Same Cycle Splits, `+1`):**
    Swapping outputs at DISTINCT `a ≠ b ∈ L` in the SAME cycle of `f` INCREASES `cycCount` by `1`! -/
theorem cycCount_swapOut_same {f : α → α} {L : List α} (hBij : IsBijOn f L)
    {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) (hSame : OrbitReach f a b) :
    cycCount f L + 1 = cycCount (swapOut f a b) L := by
  let g := swapOut f a b
  have hGBij : IsBijOn g L := swapOut_isBijOn hBij ha hb
  have hDiffG : ¬ OrbitReach g a b := by
    rcases bij_has_period hBij ha with ⟨pa, hpa1, hpaLe, hperA⟩
    have hminA := firstReturn_spec f a (L.length + 1) a (pa - 1)
      (Nat.lt_of_le_of_lt (Nat.sub_le pa 1) (Nat.lt_succ_of_le hpaLe))
      (by rw [Nat.sub_add_cancel hpa1]; exact hperA)
    let ra := firstReturn f a (L.length + 1) a
    rcases hSame with ⟨k0, hk0⟩
    have hmod : iter f k0 a = iter f (k0 % ra) a := by
      have hdiv : k0 = ra * (k0 / ra) + k0 % ra := (Nat.div_add_mod k0 ra).symm
      have hmul : ∀ q, iter f (ra * q) a = a := by
        intro q; induction q with
        | zero => rw [Nat.mul_zero]; rfl
        | succ q' ih => rw [Nat.mul_succ, iter_add, ih, hminA.2.2.1]
      have hstep : iter f k0 a = iter f (ra * (k0 / ra) + k0 % ra) a := congrArg (fun n => iter f n a) hdiv
      rw [hstep, iter_add, hmul]
    let k := k0 % ra
    have hkLt : k < ra := Nat.mod_lt k0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hminA.1)
    have hkEq : iter f k a = b := hmod.symm.trans hk0
    have hk1 : 1 ≤ k := by
      cases hk : k with
      | zero => rw [hk] at hkEq; exact False.elim (hne hkEq)
      | succ m' => exact Nat.succ_le_succ (Nat.zero_le m')
    have hStepNe : ∀ z, z ≠ a → z ≠ b → g z = f z := by
      intro z hza hzb; unfold g swapOut
      have h1 : (z == a) = false := by cases h : (z == a); rfl; exact False.elim (hza (eq_of_beq h))
      have h2 : (z == b) = false := by cases h : (z == b); rfl; exact False.elim (hzb (eq_of_beq h))
      rw [h1, h2]; rfl
    have hGa : g a = f b := by unfold g swapOut; rw [beq_self_eq_true]; rfl
    let p := ra - k
    have hp1 : 1 ≤ p := Nat.sub_pos_of_lt hkLt
    have hGWalk : ∀ m, 1 ≤ m → m ≤ p → iter g m a = iter f (k + m) a := by
      intro m hm1 hmle; induction m with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 hm1)
      | succ m' ih =>
        cases m' with
        | zero =>
          change g a = iter f (k + 1) a
          rw [hGa, iter_succ_right, hkEq]
        | succ m'' =>
          have hprev := ih (Nat.succ_le_succ (Nat.zero_le m'')) (Nat.le_trans (Nat.le_succ _) hmle)
          have hStepR : iter f (k + (m'' + 1 + 1)) a = f (iter f (k + (m'' + 1)) a) := by
            have hEqN : k + (m'' + 1 + 1) = (k + (m'' + 1)) + 1 := (Nat.add_assoc k (m'' + 1) 1).symm
            rw [hEqN, iter_succ_right]
          rw [iter_succ_right g (m'' + 1) a, hprev, hStepR]
          have hKmLt : k + (m'' + 1) < ra := by
            have hle1 : k + (m'' + 1 + 1) ≤ ra := by
              have h := Nat.add_le_add_left hmle k
              rw [Nat.add_sub_cancel' (Nat.le_of_lt hkLt)] at h; exact h
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self (m'' + 1)) k) hle1
          have hneA : iter f (k + (m'' + 1)) a ≠ a :=
            hminA.2.2.2 (k + (m'' + 1)) (Nat.le_trans hk1 (Nat.le_add_right k _)) hKmLt
          have hneB : iter f (k + (m'' + 1)) a ≠ b := by
            intro hEq
            rw [← hkEq] at hEq
            have hadd : iter f (k + (m'' + 1)) a = iter f k (iter f (m'' + 1) a) := by
              rw [← iter_add, Nat.add_comm]
            rw [hadd] at hEq
            have := iter_inj hBij k (iter_mem hBij (m'' + 1) ha) ha hEq
            exact hminA.2.2.2 (m'' + 1) (Nat.succ_le_succ (Nat.zero_le m''))
              (Nat.lt_of_le_of_lt (Nat.le_add_left (m'' + 1) k) hKmLt) this
          exact hStepNe _ hneA hneB
    have hGPer : iter g p a = a := by
      rw [hGWalk p hp1 (Nat.le_refl p), Nat.add_sub_cancel' (Nat.le_of_lt hkLt), hminA.2.2.1]
    rintro ⟨m, hm⟩
    have hmodG : iter g m a = iter g (m % p) a := by
      have hdiv : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
      have hmul : ∀ q, iter g (p * q) a = a := by
        intro q; induction q with
        | zero => rw [Nat.mul_zero]; rfl
        | succ q' ih => rw [Nat.mul_succ, iter_add, ih, hGPer]
      have hstep : iter g m a = iter g (p * (m / p) + m % p) a := congrArg (fun n => iter g n a) hdiv
      rw [hstep, iter_add, hmul]
    rw [hmodG] at hm
    have hlt : m % p < p := Nat.mod_lt m (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hp1)
    cases hmr : m % p with
    | zero => rw [hmr] at hm; exact hne hm
    | succ m' =>
      rw [hmr] at hm
      have hm'Lt : m' + 1 < p := hmr ▸ hlt
      rw [hGWalk (m' + 1) (Nat.succ_le_succ (Nat.zero_le m')) (Nat.le_of_lt hm'Lt), ← hkEq] at hm
      have hadd : iter f (k + (m' + 1)) a = iter f k (iter f (m' + 1) a) := by
        rw [← iter_add, Nat.add_comm]
      rw [hadd] at hm
      have := iter_inj hBij k (iter_mem hBij (m' + 1) ha) ha hm
      exact hminA.2.2.2 (m' + 1) (Nat.succ_le_succ (Nat.zero_le m'))
        (Nat.lt_of_lt_of_le hm'Lt (Nat.sub_le ra k)) this
  have hDiff := cycCount_swapOut_diff hGBij ha hb hDiffG
  have hBack : cycCount (swapOut g a b) L = cycCount f L :=
    cycCount_congr_on (swapOut_isBijOn hGBij ha hb) (fun x _ => swapOut_involutive f a b x)
  rw [hBack] at hDiff; exact hDiff

/-- **THEOREM (`cycCount` Invariance Under Bijective Conjugation):** -/
theorem cycCount_map_bij {β : Type} [BEq β] [LawfulBEq β]
    {f : α → α} {g : β → β} {L : List α} (φ : α → β)
    (hBij : IsBijOn f L)
    (hInj : ∀ x ∈ L, ∀ y ∈ L, φ x = φ y → x = y)
    (hConj : ∀ x ∈ L, φ (f x) = g (φ x)) :
    cycCount f L = cycCount g (L.map φ) := by
  have hMapMem : ∀ y, y ∈ L.map φ ↔ ∃ x ∈ L, φ x = y := fun _ => List.mem_map
  have hMapNoDup : ∀ xs : List α, NoDupList xs → (∀ x ∈ xs, ∀ y ∈ xs, φ x = φ y → x = y) →
      NoDupList (xs.map φ) := by
    intro xs; induction xs with
    | nil => intro _ _; exact True.intro
    | cons x rest ih =>
      rintro ⟨hnot, hnd⟩ hinj
      refine ⟨fun hm => ?_, ih hnd (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
      rcases List.mem_map.mp hm with ⟨y, hy, hEq⟩
      exact hnot ((hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hEq) ▸ hy)
  have hOrbMap : ∀ (fuel : Nat) (start cur : α) (acc : List α),
      start ∈ L → cur ∈ L →
      (orbitList f start fuel cur acc).map φ = orbitList g (φ start) fuel (φ cur) (acc.map φ) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ _; rfl
    | succ fuel' ih =>
      intro start cur acc hst hcur
      unfold orbitList; dsimp only
      rw [← hConj cur hcur]
      have hbeq : (φ (f cur) == φ start) = (f cur == start) := by
        cases h1 : (φ (f cur) == φ start) <;> cases h2 : (f cur == start)
        · rfl
        · rw [eq_of_beq h2, beq_self_eq_true] at h1; cases h1
        · have := hInj (f cur) (hBij.2.1 cur hcur) start hst (eq_of_beq h1)
          rw [this, beq_self_eq_true] at h2; cases h2
        · rfl
      rw [hbeq]
      cases h : (f cur == start)
      · simp only [Bool.false_eq_true, ite_false]
        exact ih start (f cur) (f cur :: acc) hst (hBij.2.1 cur hcur)
      · simp only [ite_true]
  have hAuxMap : ∀ (fuel : Nat) (xs vis : List α) (cnt : Nat),
      (∀ x ∈ xs, x ∈ L) → (∀ x ∈ vis, x ∈ L) →
      cycCountAux f fuel xs vis cnt = cycCountAux g fuel (xs.map φ) (vis.map φ) cnt := by
    intro fuel xs; induction xs with
    | nil => intro _ _ _ _; rfl
    | cons x rest ih =>
      intro vis cnt hsub hvis
      simp only [List.map_cons]
      unfold cycCountAux; dsimp only
      have hx : x ∈ L := hsub x (List.mem_cons_self ..)
      have hcon : (vis.map φ).contains (φ x) = vis.contains x := by
        cases h1 : (vis.map φ).contains (φ x) <;> cases h2 : vis.contains x
        · rfl
        · rw [List.contains_iff_mem.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp h2))] at h1; cases h1
        · rcases List.mem_map.mp (List.contains_iff_mem.mp h1) with ⟨y, hy, hEq⟩
          have := hInj y (hvis y hy) x hx hEq
          rw [List.contains_iff_mem.mpr (this ▸ hy)] at h2; cases h2
        · rfl
      rw [hcon]
      cases vis.contains x
      · simp only [Bool.false_eq_true, ite_false]
        have hOrbM := hOrbMap fuel x x [x] hx hx
        simp only [List.map_cons, List.map_nil] at hOrbM
        rw [← hOrbM, ← List.map_append]
        have hOrbSub : ∀ z ∈ orbitList f x fuel x [x], z ∈ L := by
          have aux : ∀ (k : Nat) (st cu : α) (ac : List α), cu ∈ L → (∀ w ∈ ac, w ∈ L) →
              ∀ z ∈ orbitList f st k cu ac, z ∈ L := by
            intro k; induction k with
            | zero => intro _ _ _ _ hac _ hz; exact hac _ hz
            | succ k' ihk =>
              intro st cu ac hcu hac z hz
              unfold orbitList at hz; dsimp only at hz
              cases h : (f cu == st)
              · rw [h] at hz; simp only [Bool.false_eq_true, ite_false] at hz
                exact ihk st (f cu) (f cu :: ac) (hBij.2.1 cu hcu)
                  (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw'; exact hBij.2.1 cu hcu; exact hac w hw') z hz
              · rw [h] at hz; simp only [ite_true] at hz; exact hac z hz
          exact aux fuel x x [x] hx (fun w hw => by rcases List.mem_cons.mp hw with rfl | hn; exact hx; cases hn)
        exact ih _ (cnt + 1) (fun y hy => hsub y (List.mem_cons_of_mem x hy))
          (fun y hy => by rcases List.mem_append.mp hy with h1 | h2; exact hOrbSub y h1; exact hvis y h2)
      · simp only [ite_true]
        exact ih vis cnt (fun y hy => hsub y (List.mem_cons_of_mem x hy)) hvis
  unfold cycCount
  rw [List.length_map]
  exact hAuxMap (L.length + 1) L [] 0 (fun _ h => h) (fun _ h => by cases h)

/-- **THEOREM (Induced Return-Map Cycle-Count Theorem — 1 Deleted Cycle):**
    Peeling 1 pure-deleted cycle `orb(b0)` and contracting the remaining deleted vertices onto
    `A = L.filter p` via the induced bijection `fA` satisfies `cycCount f L = 1 + cycCount fA A`! -/
theorem cycCount_induce_1 {f fA : α → α} {L : List α} (p : α → Bool)
    (hBij : IsBijOn f L) (hBijA : IsBijOn fA (L.filter p))
    {b0 : α} (hb0 : b0 ∈ L)
    (hB0Disj : ∀ a ∈ L.filter p, ¬ OrbitReach f b0 a)
    (hCover : ∀ x ∈ L, ¬ OrbitReach f b0 x → ∃ a ∈ L.filter p, OrbitReach f a x)
    (hOrbEq : ∀ a₁ ∈ L.filter p, ∀ a₂ ∈ L.filter p, OrbitReach f a₁ a₂ ↔ OrbitReach fA a₁ a₂) :
    cycCount f L = 1 + cycCount fA (L.filter p) := by
  let A := L.filter p
  have ⟨hRBij, hPeel⟩ := cycCount_peel_orbit hBij hb0
  let orb0 := orbitList f b0 (L.length + 1) b0 [b0]
  let R := L.filter (fun x => !orb0.contains x)
  have hOrb0 := orbitList_mem_iff_reach hBij (by omega : L.length ≤ L.length + 1) hb0
  have hFiltR : R.filter p = A := by
    dsimp only [R, A]
    rw [List.filter_filter]
    have auxFilt : ∀ (q1 q2 : α → Bool) (xs : List α), (∀ x ∈ xs, q1 x = q2 x) → xs.filter q1 = xs.filter q2 := by
      intro q1 q2 xs; induction xs with
      | nil => intro _; rfl
      | cons x rest ih =>
        intro hq
        simp only [List.filter_cons, hq x (List.mem_cons_self ..)]
        cases q2 x <;> simp only [Bool.false_eq_true, ite_false, ite_true]
        · exact ih (fun y hy => hq y (List.mem_cons_of_mem x hy))
        · exact congrArg (x :: ·) (ih (fun y hy => hq y (List.mem_cons_of_mem x hy)))
    apply auxFilt _ _ L
    intro x hx
    cases hpx : p x
    · rfl
    · simp only [Bool.true_and]
      cases h0 : orb0.contains x
      · rfl
      · exact False.elim (hB0Disj x (List.mem_filter.mpr ⟨hx, hpx⟩) ((hOrb0 x).mp (List.contains_iff_mem.mp h0)))
  let B' := R.filter (fun x => !p x)
  have hPermR : ListPerm R (A ++ B') := by
    have hp := listPerm_filter_split p R
    rw [hFiltR] at hp; exact hp
  have hRMem : ∀ x ∈ A, x ∈ R := fun x hx => by
    rw [← hFiltR] at hx; exact (List.mem_filter.mp hx).1
  have hDropB' : ∀ (xs visF : List α) (cnt : Nat),
      (∀ x ∈ xs, x ∈ R) →
      (∀ u ∈ visF, ∀ v, OrbitReach f u v → v ∈ visF) →
      (∀ b ∈ B', b ∈ visF ∨ ∃ x ∈ xs, OrbitReach f x b) →
      cycCountAux f (R.length + 1) (xs ++ B') visF cnt = cycCountAux f (R.length + 1) xs visF cnt := by
    intro xs; induction xs with
    | nil =>
      intro visF cnt _ _ hcov
      rw [List.nil_append]
      exact cycCountAux_all_vis f (R.length + 1) B' visF cnt (fun b hb => by
        rcases hcov b hb with hv | ⟨x, hx, _⟩; exact hv; cases hx)
    | cons x rest ih =>
      intro visF cnt hsub hcl hcov
      rw [List.cons_append]
      change (if visF.contains x then cycCountAux f (R.length + 1) (rest ++ B') visF cnt else _) =
        (if visF.contains x then cycCountAux f (R.length + 1) rest visF cnt else _)
      have hxR : x ∈ R := hsub x (List.mem_cons_self ..)
      have hsub' : ∀ y ∈ rest, y ∈ R := fun y hy => hsub y (List.mem_cons_of_mem x hy)
      cases hvx : visF.contains x
      · simp only [Bool.false_eq_true, ite_false]
        have hOrbX := orbitList_mem_iff_reach hRBij (by omega : R.length ≤ R.length + 1) hxR
        apply ih (orbitList f x (R.length + 1) x [x] ++ visF) (cnt + 1) hsub'
        · intro u hu v huv
          rcases List.mem_append.mp hu with h1 | h2
          · exact List.mem_append_left _ ((hOrbX v).mpr (orbitReach_trans ((hOrbX u).mp h1) huv))
          · exact List.mem_append_right _ (hcl u h2 v huv)
        · intro b hb
          rcases hcov b hb with hv | ⟨y, hy, hry⟩
          · exact Or.inl (List.mem_append_right _ hv)
          · rcases List.mem_cons.mp hy with rfl | hyr
            · exact Or.inl (List.mem_append_left _ ((hOrbX b).mpr hry))
            · exact Or.inr ⟨y, hyr, hry⟩
      · simp only [ite_true]
        apply ih visF cnt hsub' hcl
        intro b hb
        rcases hcov b hb with hv | ⟨y, hy, hry⟩
        · exact Or.inl hv
        · rcases List.mem_cons.mp hy with rfl | hyr
          · exact Or.inl (hcl y (List.contains_iff_mem.mp hvx) b hry)
          · exact Or.inr ⟨y, hyr, hry⟩
  have hMatchA : ∀ (xs visF visA : List α) (cnt : Nat),
      (∀ x ∈ xs, x ∈ A) →
      (∀ a ∈ A, a ∈ visF ↔ a ∈ visA) →
      cycCountAux f (R.length + 1) xs visF cnt = cycCountAux fA (A.length + 1) xs visA cnt := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _; rfl
    | cons x rest ih =>
      intro visF visA cnt hsub heq
      unfold cycCountAux
      have hxA : x ∈ A := hsub x (List.mem_cons_self ..)
      have hxR : x ∈ R := hRMem x hxA
      have hcon : visF.contains x = visA.contains x := by
        cases h1 : visF.contains x <;> cases h2 : visA.contains x
        · rfl
        · rw [List.contains_iff_mem.mpr ((heq x hxA).mpr (List.contains_iff_mem.mp h2))] at h1; cases h1
        · rw [List.contains_iff_mem.mpr ((heq x hxA).mp (List.contains_iff_mem.mp h1))] at h2; cases h2
        · rfl
      rw [hcon]
      have hsub' : ∀ y ∈ rest, y ∈ A := fun y hy => hsub y (List.mem_cons_of_mem x hy)
      cases visA.contains x
      · simp only [Bool.false_eq_true, ite_false]
        apply ih _ _ (cnt + 1) hsub'
        intro a ha
        simp only [List.mem_append, heq a ha,
          orbitList_mem_iff_reach hRBij (by omega : R.length ≤ R.length + 1) hxR a,
          orbitList_mem_iff_reach hBijA (by omega : A.length ≤ A.length + 1) hxA a,
          hOrbEq x hxA a ha]
      · simp only [ite_true]
        exact ih visF visA cnt hsub' heq
  have hCoverB' : ∀ b ∈ B', b ∈ ([] : List α) ∨ ∃ a ∈ A, OrbitReach f a b := by
    intro b hb
    have hbR : b ∈ R := (List.mem_filter.mp hb).1
    have ⟨hbL, hbNot0⟩ := List.mem_filter.mp hbR
    simp only [Bool.not_eq_true'] at hbNot0
    have hNotR : ¬ OrbitReach f b0 b := fun hr => by
      rw [List.contains_iff_mem.mpr ((hOrb0 b).mpr hr)] at hbNot0; cases hbNot0
    exact Or.inr (hCover b hbL hNotR)
  have hCycR : cycCount f R = cycCount fA A := by
    calc cycCount f R
        = cycCountAux f (R.length + 1) (A ++ B') [] 0 :=
            cycCountAux_perm hRBij (by omega : R.length ≤ R.length + 1) hPermR [] 0 (fun _ h => h)
      _ = cycCountAux f (R.length + 1) A [] 0 :=
            hDropB' A [] 0 hRMem (fun _ h => by cases h) hCoverB'
      _ = cycCount fA A :=
            hMatchA A [] [] 0 (fun _ h => h) (fun _ _ => Iff.rfl)
  rw [hPeel, hCycR]

end PermCycles

/-! ### 3.1 Exact Bridge from `Defs.faceCount` & `FaceReach` to `cycCount` & `OrbitReach` -/

/-- Totalized `faceStep` on a diagram `D`. -/
def faceFn (xs : List Crossing) (h : HalfEdge) : HalfEdge :=
  (faceStep xs h).getD h

theorem nodup_allHalfEdges_of_valid (D : Diagram) (hV : D.Valid) :
    NoDupList (allHalfEdges D.xs) := by
  let rec aux : ∀ (xs : List Crossing),
      nodupNat (inArcs xs) = true → nodupNat (outArcs xs) = true → NoDupList (allHalfEdges xs)
    | [], _, _ => True.intro
    | x :: rest, hni, hno => by
      simp only [inArcs, outArcs, List.foldr_cons, nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at hni hno
      rcases hni with ⟨hni1, hni2, hniR⟩
      rcases hno with ⟨hno1, hno2, hnoR⟩
      have hRest := aux rest hniR hnoR
      have hNotIn : ∀ e, (inArcs rest).contains e = false → (e, false) ∉ allHalfEdges rest := fun e hc hm => by
        have := (mem_allHalfEdges_iff_in_out rest (e, false)).mp hm
        simp only [Bool.false_eq_true, ite_false] at this
        rw [List.contains_iff_mem.mpr this] at hc; cases hc
      have hNotOut : ∀ e, (outArcs rest).contains e = false → (e, true) ∉ allHalfEdges rest := fun e hc hm => by
        have := (mem_allHalfEdges_iff_in_out rest (e, true)).mp hm
        simp only [ite_true] at this
        rw [List.contains_iff_mem.mpr this] at hc; cases hc
      have hInNe : x.inUnder ≠ x.inOver := fun heq => by
        have hm : x.inUnder ∈ x.inOver :: inArcs rest := heq ▸ List.mem_cons_self ..
        have hc := List.contains_iff_mem.mpr hm; dsimp only [inArcs] at hc; rw [hc] at hni1; cases hni1
      have hOutNe : x.outUnder ≠ x.outOver := fun heq => by
        have hm : x.outUnder ∈ x.outOver :: outArcs rest := heq ▸ List.mem_cons_self ..
        have hc := List.contains_iff_mem.mpr hm; dsimp only [outArcs] at hc; rw [hc] at hno1; cases hno1
      have hni1R : (inArcs rest).contains x.inUnder = false := by
        cases h : (inArcs rest).contains x.inUnder
        · rfl
        · have hc := List.contains_iff_mem.mpr (List.mem_cons_of_mem x.inOver (List.contains_iff_mem.mp h))
          dsimp only [inArcs] at hc; rw [hc] at hni1; cases hni1
      have hno1R : (outArcs rest).contains x.outUnder = false := by
        cases h : (outArcs rest).contains x.outUnder
        · rfl
        · have hc := List.contains_iff_mem.mpr (List.mem_cons_of_mem x.outOver (List.contains_iff_mem.mp h))
          dsimp only [outArcs] at hc; rw [hc] at hno1; cases hno1
      rcases x with ⟨a, b, c, d, pos⟩
      cases pos <;>
        simp only [allHalfEdges, ccwHalfEdges, Crossing.inUnder, Crossing.inOver,
          Crossing.outUnder, Crossing.outOver, List.foldr_cons,
          Bool.false_eq_true, ite_false, ite_true] at hInNe hOutNe hni1R hni2 hno1R hno2 ⊢
      · refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, hRest⟩
        · rcases List.mem_cons.mp hm with h1 | h2
          · exact hInNe (Prod.mk.inj h1).1
          · rcases List.mem_cons.mp h2 with h3 | h4
            · exact Bool.noConfusion (Prod.mk.inj h3).2
            · rcases List.mem_cons.mp h4 with h5 | h6
              · exact Bool.noConfusion (Prod.mk.inj h5).2
              · exact hNotIn a hni1R h6
        · rcases List.mem_cons.mp hm with h1 | h2
          · exact Bool.noConfusion (Prod.mk.inj h1).2
          · rcases List.mem_cons.mp h2 with h3 | h4
            · exact Bool.noConfusion (Prod.mk.inj h3).2
            · exact hNotIn b hni2 h4
        · rcases List.mem_cons.mp hm with h1 | h2
          · exact hOutNe (Prod.mk.inj h1).1
          · exact hNotOut c hno1R h2
        · exact hNotOut d hno2 hm
      · refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, hRest⟩
        · rcases List.mem_cons.mp hm with h1 | h2
          · exact Bool.noConfusion (Prod.mk.inj h1).2
          · rcases List.mem_cons.mp h2 with h3 | h4
            · exact Bool.noConfusion (Prod.mk.inj h3).2
            · rcases List.mem_cons.mp h4 with h5 | h6
              · exact hInNe (Prod.mk.inj h5).1
              · exact hNotIn a hni1R h6
        · rcases List.mem_cons.mp hm with h1 | h2
          · exact hOutNe (Prod.mk.inj h1).1.symm
          · rcases List.mem_cons.mp h2 with h3 | h4
            · exact Bool.noConfusion (Prod.mk.inj h3).2
            · exact hNotOut b hno2 h4
        · rcases List.mem_cons.mp hm with h1 | h2
          · exact Bool.noConfusion (Prod.mk.inj h1).2
          · exact hNotOut c hno1R h2
        · exact hNotIn d hni2 hm
  rcases D with ⟨xs⟩
  cases xs with
  | nil => exact True.intro
  | cons x0 rest =>
    have hV' := hV
    simp only [Diagram.Valid, Diagram.isValid, Bool.and_eq_true] at hV'
    exact aux (x0 :: rest) hV'.1.1.1.1 hV'.1.1.1.2

theorem valid_faceFn_isBijOn (D : Diagram) (hV : D.Valid) :
    IsBijOn (faceFn D.xs) (allHalfEdges D.xs) := by
  refine ⟨nodup_allHalfEdges_of_valid D hV, fun h hm => ?_, fun h₁ hm₁ h₂ hm₂ hEq => ?_⟩
  · rcases valid_faceStep_total D hV h hm with ⟨h', hs⟩
    unfold faceFn; rw [hs]; exact faceStep_mem_allHalfEdges D.xs h h' hs
  · rcases valid_faceStep_total D hV h₁ hm₁ with ⟨h1', hs1⟩
    rcases valid_faceStep_total D hV h₂ hm₂ with ⟨h2', hs2⟩
    unfold faceFn at hEq; rw [hs1, hs2] at hEq
    dsimp only [Option.getD] at hEq
    exact valid_faceStep_inj D hV hs1 (hEq ▸ hs2)

theorem faceCount_eq_cycCount (D : Diagram) (hV : D.Valid) :
    faceCount D = cycCount (faceFn D.xs) (allHalfEdges D.xs) := by
  have hTrace : ∀ (fuel : Nat) (st cur : HalfEdge) (acc : List HalfEdge),
      cur ∈ allHalfEdges D.xs →
      traceFaceAux D.xs st fuel cur acc = orbitList (faceFn D.xs) st fuel cur acc := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _; rfl
    | succ fuel' ih =>
      intro st cur acc hcur
      unfold traceFaceAux orbitList
      rcases valid_faceStep_total D hV cur hcur with ⟨nxt, hs⟩
      have hf : faceFn D.xs cur = nxt := by unfold faceFn; rw [hs]; rfl
      rw [hs, hf]; dsimp only
      cases h : (nxt == st)
      · simp only [Bool.false_eq_true, ite_false]
        exact ih st nxt (nxt :: acc) (faceStep_mem_allHalfEdges D.xs cur nxt hs)
      · simp only [ite_true]
  have hCount : ∀ (xs vis : List HalfEdge) (cnt : Nat),
      (∀ h ∈ xs, h ∈ allHalfEdges D.xs) →
      countFacesAux D.xs ((allHalfEdges D.xs).length + 1) xs vis cnt =
        cycCountAux (faceFn D.xs) ((allHalfEdges D.xs).length + 1) xs vis cnt := by
    intro xs; induction xs with
    | nil => intro _ _ _; rfl
    | cons h rest ih =>
      intro vis cnt hsub
      unfold countFacesAux cycCountAux
      cases vis.contains h
      · simp only [Bool.false_eq_true, ite_false]
        rw [hTrace _ h h [h] (hsub h (List.mem_cons_self ..))]
        exact ih _ (cnt + 1) (fun x hx => hsub x (List.mem_cons_of_mem h hx))
      · simp only [ite_true]
        exact ih vis cnt (fun x hx => hsub x (List.mem_cons_of_mem h hx))
  exact hCount (allHalfEdges D.xs) [] 0 (fun _ h => h)

theorem orbitReach_iff_faceReach (D : Diagram) (hV : D.Valid) {h₁ h₂ : HalfEdge}
    (hm₁ : h₁ ∈ allHalfEdges D.xs) :
    OrbitReach (faceFn D.xs) h₁ h₂ ↔ FaceReach D.xs h₁ h₂ := by
  constructor
  · rintro ⟨k, rfl⟩
    have aux : ∀ (m : Nat) (u : HalfEdge), u ∈ allHalfEdges D.xs → FaceReach D.xs u (iter (faceFn D.xs) m u) := by
      intro m; induction m with
      | zero => intro u _; exact FaceReach.refl u
      | succ m' ih =>
        intro u hu
        rcases valid_faceStep_total D hV u hu with ⟨v, hs⟩
        have hf : faceFn D.xs u = v := by unfold faceFn; rw [hs]; rfl
        change FaceReach D.xs u (iter (faceFn D.xs) m' (faceFn D.xs u))
        rw [hf]
        exact FaceReach.step hs (ih v (faceStep_mem_allHalfEdges D.xs u v hs))
    exact aux k h₁ hm₁
  · intro hr
    induction hr with
    | refl _ => exact orbitReach_refl _ _
    | @step a b c hs _ ih =>
      have hf : faceFn D.xs a = b := by unfold faceFn; rw [hs]; rfl
      have hmb : b ∈ allHalfEdges D.xs := faceStep_mem_allHalfEdges D.xs a b hs
      exact orbitReach_trans ⟨1, hf⟩ (ih hmb)

/-! ## Section 4: `r2_cons` Label Bijection & Master Reduction Theorem (Planar R3 Discharged!) -/

/-- `r2_cons` always has nonempty `rest` (since `u2 ∈ outArcs = inArcs` cannot match `{u1, o1, eu, eo}`). -/
theorem r2_rest_nonempty {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (huNe : u1 ≠ u2) (hu2o1 : u2 ≠ o1) : rest ≠ [] := by
  have hV' := hV
  simp only [Diagram.Valid, Diagram.isValid, Bool.and_eq_true] at hV'
  have hno := hV'.1.1.1.2
  have hIO := valid_in_iff_out ⟨x1 :: x2 :: rest⟩ hV u2
  rcases hBig with ⟨_, _, huCases, hoCases, _, _⟩
  have hu2Out : u2 ∈ outArcs (x1 :: x2 :: rest) := by
    simp only [outArcs, List.foldr_cons, List.mem_cons]
    rcases huCases with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inl h.symm
  have hu2In : u2 ∈ inArcs (x1 :: x2 :: rest) := hIO.mpr hu2Out
  have hu2Ne : u2 ≠ eu ∧ u2 ≠ eo := by
    simp only [outArcs, List.foldr_cons, nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at hno
    rcases hno with ⟨h1, h2, h3, h4, _⟩
    have hNeOf : ∀ (a b : Nat) (l : List Nat), (b :: l).contains a = false → a ≠ b := fun a b l hc heq => by
      have hm : a ∈ b :: l := heq ▸ List.mem_cons_self ..
      rw [List.contains_iff_mem.mpr hm] at hc; cases hc
    rcases huCases with ⟨_, h1ou, _, h2ou⟩ | ⟨_, h2ou, _, h1ou⟩ <;>
    rcases hoCases with ⟨_, h1oo, _, h2oo⟩ | ⟨_, h2oo, _, h1oo⟩
    · refine ⟨?_, ?_⟩
      · intro h; rw [h1ou, h2ou, h] at h1
        have hm : eu ∈ x1.outOver :: eu :: x2.outOver :: outArcs rest :=
          List.mem_cons_of_mem _ (List.mem_cons_self ..)
        dsimp only [outArcs] at hm; rw [List.contains_iff_mem.mpr hm] at h1; cases h1
      · intro h; rw [h1oo, h2ou, h] at h2
        have hm : eo ∈ eo :: x2.outOver :: outArcs rest := List.mem_cons_self ..
        dsimp only [outArcs] at hm; rw [List.contains_iff_mem.mpr hm] at h2; cases h2
    · refine ⟨?_, ?_⟩
      · intro h; rw [h1ou, h2ou, h] at h1
        have hm : eu ∈ x1.outOver :: eu :: x2.outOver :: outArcs rest :=
          List.mem_cons_of_mem _ (List.mem_cons_self ..)
        dsimp only [outArcs] at hm; rw [List.contains_iff_mem.mpr hm] at h1; cases h1
      · rw [h2ou, h2oo] at h3; exact hNeOf u2 eo _ h3
    · refine ⟨?_, ?_⟩
      · intro h; rw [h1ou, h2ou, h] at h1
        have hm : eu ∈ x1.outOver :: eu :: x2.outOver :: outArcs rest :=
          List.mem_cons_of_mem _ (List.mem_cons_self ..)
        dsimp only [outArcs] at hm; rw [List.contains_iff_mem.mpr hm] at h1; cases h1
      · rw [h1ou, h1oo] at h1; exact hNeOf u2 eo _ h1
    · refine ⟨?_, ?_⟩
      · intro h; rw [h1ou, h2ou, h] at h1
        have hm : eu ∈ x1.outOver :: eu :: x2.outOver :: outArcs rest :=
          List.mem_cons_of_mem _ (List.mem_cons_self ..)
        dsimp only [outArcs] at hm; rw [List.contains_iff_mem.mpr hm] at h1; cases h1
      · intro h; rw [h1ou, h2oo, h] at h1
        have hm : eo ∈ x1.outOver :: x2.outUnder :: eo :: outArcs rest :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        dsimp only [outArcs] at hm; rw [List.contains_iff_mem.mpr hm] at h1; cases h1
  simp only [inArcs, List.foldr_cons, List.mem_cons] at hu2In
  have hu2Rest : u2 ∈ inArcs rest := by
    rcases huCases with ⟨h1iu, _, h2iu, _⟩ | ⟨h2iu, _, h1iu, _⟩ <;>
    rcases hoCases with ⟨h1io, _, h2io, _⟩ | ⟨h2io, _, h1io, _⟩ <;>
      rw [h1iu, h2iu, h1io, h2io] at hu2In
    all_goals
      rcases hu2In with h | h | h | h | hr
      · first | exact False.elim (huNe h.symm) | exact False.elim (hu2o1 h) | exact False.elim (hu2Ne.1 h) | exact False.elim (hu2Ne.2 h)
      · first | exact False.elim (huNe h.symm) | exact False.elim (hu2o1 h) | exact False.elim (hu2Ne.1 h) | exact False.elim (hu2Ne.2 h)
      · first | exact False.elim (huNe h.symm) | exact False.elim (hu2o1 h) | exact False.elim (hu2Ne.1 h) | exact False.elim (hu2Ne.2 h)
      · first | exact False.elim (huNe h.symm) | exact False.elim (hu2o1 h) | exact False.elim (hu2Ne.1 h) | exact False.elim (hu2Ne.2 h)
      · exact hr
  intro hnil; rw [hnil] at hu2Rest; cases hu2Rest

/-- **MASTER REDUCTION THEOREM (Planar R3 100% DISCHARGED!):**
    Welds `SylvesterSEquiv` (`sylvesterSigLaws`), `OP1GoeritzBridge.crossingChange_preserves_valid`,
    `iso`, `r1_last`, `r1_cons` (both directions), AND our newly proved complete bidirectional
    planar `r3_cons` (`r3_cons_planar_forward_glSig` & `r3_cons_planar_backward_glSig`)!
    Reduces `¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar` strictly to:
    1. `r2_cons` (forward + backward), and
    2. `r3_valid_implies_planar` (`D_X.Valid ∧ D_Y.Valid ∧ IsR3Triangle ... → isPlanarR3Tuple = true`). -/
theorem not_unknotsIn_2_D71_and_D71bar_of_R2_and_planarR3
    (hR2F : ∀ {x1 x2 : Crossing} {rest : List Crossing} (eu eo u1 u2 o1 o2 : Nat),
      (⟨x1 :: x2 :: rest⟩ : Diagram).Valid →
      (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid →
      IsR2Bigon x1 x2 eu eo u1 u2 o1 o2 → u1 ≠ u2 → o1 ≠ o2 → u2 ≠ o1 →
      freshIn eu rest = true → freshIn eo rest = true →
      ∀ (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c),
        ColoringValid ⟨x1 :: x2 :: rest⟩ c →
        ∃ (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c'),
          ColoringValid ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ∧
          chartGLSig sylvesterSigLaws ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch' =
            chartGLSig sylvesterSigLaws ⟨x1 :: x2 :: rest⟩ c ch)
    (hR2B : ∀ {x1 x2 : Crossing} {rest : List Crossing} (eu eo u1 u2 o1 o2 : Nat),
      (⟨x1 :: x2 :: rest⟩ : Diagram).Valid →
      (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid →
      IsR2Bigon x1 x2 eu eo u1 u2 o1 o2 → u1 ≠ u2 → o1 ≠ o2 → u2 ≠ o1 →
      freshIn eu rest = true → freshIn eo rest = true →
      ∀ (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c'),
        ColoringValid ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' →
        ∃ (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c),
          ColoringValid ⟨x1 :: x2 :: rest⟩ c ∧
          chartGLSig sylvesterSigLaws ⟨x1 :: x2 :: rest⟩ c ch =
            chartGLSig sylvesterSigLaws ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch')
    (hR3Planar : ∀ {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
      (topE midE botE tIn tOut mIn mOut bIn bOut : Nat) (tOrd mOrd bOrd pTM pTB pMB : Bool),
      (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid →
      (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid →
      IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
        tOrd mOrd bOrd pTM pTB pMB →
      freshIn topE rest = true → freshIn midE rest = true → freshIn botE rest = true →
      isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true) :
    ¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar :=
  not_unknotsIn_2_D71_and_D71bar_of_R2_R3 hR2F hR2B
    (fun topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB
      hVX hVY hR3 hFT hFM hFB c ch hValX =>
      r3_cons_planar_forward_glSig hVX hVY hR3 hFT hFM hFB
        (hR3Planar topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB
          hVX hVY hR3 hFT hFM hFB) c ch hValX)
    (fun topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB
      hVX hVY hR3 hFT hFM hFB c' ch' hValY =>
      r3_cons_planar_backward_glSig hVX hVY hR3 hFT hFM hFB
        (hR3Planar topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB
          hVX hVY hR3 hFT hFM hFB) c' ch' hValY)

#print axioms sylvesterSigLaws
#print axioms D71_sylvester_chartGLSig_B
#print axioms D71bar_sylvester_chartGLSig_W
#print axioms not_unknotsIn_2_D71_and_D71bar_of_R2_R3
#print axioms isR3Triangle_symm
#print axioms r3_planar_same_coloring
#print axioms r3_ext_arcs_not_int
#print axioms r3_planar_ext_step
#print axioms r3_planar_ext_faceReach
#print axioms r3_planar_y_delta_bridge
#print axioms valid_faceStep_inj
#print axioms r3_cons_planar_forward_glSig
#print axioms r3_cons_planar_backward_glSig
#print axioms nodup_length_le
#print axioms iterList_mem_iff
#print axioms iterList_hasDup_true
#print axioms bij_has_period
#print axioms firstReturn_spec
#print axioms orbitList_exact
#print axioms orbitReach_symm
#print axioms orbitList_mem_iff_reach
#print axioms cycCountAux_swap_cons
#print axioms cycCountAux_perm
#print axioms cycCount_peel_orbit
#print axioms cycCount_swapOut_diff
#print axioms cycCount_swapOut_same
#print axioms cycCount_map_bij
#print axioms cycCount_induce_1
#print axioms faceCount_eq_cycCount
#print axioms orbitReach_iff_faceReach
#print axioms r2_rest_nonempty
#print axioms not_unknotsIn_2_D71_and_D71bar_of_R2_and_planarR3

end OP1GoeritzFinalWeld
