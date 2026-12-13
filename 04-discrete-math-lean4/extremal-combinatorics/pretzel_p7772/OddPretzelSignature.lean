-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Defs
import GoeritzCore
import GoeritzMoves
import GoeritzFinalWeld
import GoeritzR2Transport
import GoeritzR3Planar
import GoeritzCrossingChangeBridge

/-!
# Choice-Free Lean 4 Exact Signature Lower Bound for the Prime Pretzel Knot `P(7, 7, 7, 2)`

Self-contained, zero-Mathlib (`Init`-only), zero-`Classical.choice`, zero-`sorry`,
zero-`native_decide` Lean 4 (`v4.34.1`) certification of:

  `¬ UnknotsIn 9 DP7772 ∧ ¬ UnknotsIn 9 DP7772bar`

inside the exact oriented planar-diagram model (`Defs.lean` + `GoeritzFinalWeld.lean` +
`GoeritzR2Transport.lean` + `GoeritzR3Planar.lean`).

Model lower bound `¬ UnknotsIn 9` for both `DP7772` and `DP7772bar`. Classically,
`u(P(7,7,7,2)) = 10` by Murasugi's signature bound and Baader's crossing change
(sharpening Sebastian Baader's remark `u ≥ 8` in Brittenham–Hermiller `arXiv:2506.24088`,
Section 4); the upper bound and the connected-sum bound `u(P(7,7,7,2) # mirror) ≤ 17`
are not formalised here.
-/

namespace OddPretzelSignature

open OP1Unknotting
open OP1Goeritz
open OP1GoeritzMoves
open OP1GoeritzFinalWeld
open OP1GoeritzR2Transport
open OP1GoeritzR3Planar
open OP1GoeritzBridge

/-- Standard 23-crossing reduced special-alternating diagram of the prime pretzel knot `P(7, 7, 7, 2)`. -/
def DP7772 : Diagram :=
⟨[
  ⟨1, 2, 14, 0, false⟩,
  ⟨3, 4, 2, 1, false⟩,
  ⟨5, 6, 4, 3, false⟩,
  ⟨7, 8, 6, 5, false⟩,
  ⟨9, 10, 8, 7, false⟩,
  ⟨11, 12, 10, 9, false⟩,
  ⟨13, 27, 12, 11, false⟩,
  ⟨28, 14, 15, 16, false⟩,
  ⟨16, 15, 17, 18, false⟩,
  ⟨18, 17, 19, 20, false⟩,
  ⟨20, 19, 21, 22, false⟩,
  ⟨22, 21, 23, 24, false⟩,
  ⟨24, 23, 25, 26, false⟩,
  ⟨26, 25, 27, 41, false⟩,
  ⟨29, 30, 42, 28, false⟩,
  ⟨31, 32, 30, 29, false⟩,
  ⟨33, 34, 32, 31, false⟩,
  ⟨35, 36, 34, 33, false⟩,
  ⟨37, 38, 36, 35, false⟩,
  ⟨39, 40, 38, 37, false⟩,
  ⟨41, 45, 40, 39, false⟩,
  ⟨0, 42, 43, 44, false⟩,
  ⟨44, 43, 45, 13, false⟩
]⟩

/-- Mirror diagram `mirrorDiagram DP7772` representing `P(-7, -7, -7, -2)`. -/
def DP7772bar : Diagram := mirrorDiagram DP7772

theorem DP7772_valid : DP7772.Valid := by decide
theorem DP7772bar_valid : DP7772bar.Valid := by decide

def cP7772_falseSet : List Nat := [2, 4, 6, 8, 10, 12, 14, 15, 17, 19, 21, 23, 25, 27, 30, 32, 34, 36, 38, 40, 42, 43, 45]
def cP7772 : HalfEdge → Bool := fun h => if h.2 then !(cP7772_falseSet.contains h.1) else (cP7772_falseSet.contains h.1)

def cP7772bar_falseSet : List Nat := [2, 4, 6, 8, 10, 12, 14, 15, 17, 19, 21, 23, 25, 27, 30, 32, 34, 36, 38, 40, 42, 43, 45]
def cP7772bar : HalfEdge → Bool := fun h => if h.2 then !(cP7772bar_falseSet.contains h.1) else (cP7772bar_falseSet.contains h.1)

theorem DP7772_c_valid : ColoringValid DP7772 cP7772 :=
  checkColoringValid_sound DP7772 cP7772 rfl

theorem DP7772bar_c_valid : ColoringValid DP7772bar cP7772bar :=
  checkColoringValid_sound DP7772bar cP7772bar rfl

def mat4Pbar : Mat := fun i j =>
  match i, j with
  | 0, 0 => 1
  | 1, 0 => 1 | 1, 1 => 2
  | 2, 0 => 9 | 2, 1 => 7 | 2, 2 => 11
  | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 1
  | _, _ => 0

def mat4Qbar : Mat := fun i j =>
  match i, j with
  | 0, 0 => 22
  | 1, 0 => -11 | 1, 1 => 11
  | 2, 0 => -11 | 2, 1 => -7 | 2, 2 => 2
  | 3, 1 => -4 | 3, 2 => -2 | 3, 3 => 22
  | _, _ => 0

def mat4P : Mat := mat4Pbar
def mat4Q : Mat := mat4Qbar

def diag4P : Nat → Int
  | 0 => -14
  | 1 => -22
  | 2 => -1001
  | _ => 0

def diag4Pbar : Nat → Int
  | 0 => 14
  | 1 => 22
  | 2 => 1001
  | _ => 0

theorem mat4bar_quasiInv : QuasiInv 4 mat4Pbar mat4Qbar 22 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact checkMatEq_sound 4 (matMul 4 mat4Qbar mat4Pbar) (fun i j => if i = j then 22 else 0) rfl
  · exact checkMatEq_sound 4 (matMul 4 mat4Pbar mat4Qbar) (fun i j => if i = j then 22 else 0) rfl

theorem mat4_quasiInv : QuasiInv 4 mat4P mat4Q 22 := mat4bar_quasiInv

theorem DP7772_glSig_exact :
    ColoringValid DP7772 cP7772 ∧
    (blackFacesOf DP7772 cP7772).length = 4 ∧
    muTotal DP7772 cP7772 = -23 ∧
    QuasiInv 4 mat4P mat4Q 22 ∧
    Diagonalizes 4 (goeritzMatrix DP7772 cP7772) mat4P diag4P ∧
    sigOf 4 diag4P - muTotal DP7772 cP7772 = 20 := by
  refine ⟨DP7772_c_valid, rfl, rfl, mat4_quasiInv, ?_, rfl⟩
  exact checkMatEq_sound 4 (matCong 4 mat4P (goeritzMatrix DP7772 cP7772)) (matDiag diag4P) rfl

theorem DP7772bar_glSig_exact :
    ColoringValid DP7772bar cP7772bar ∧
    (blackFacesOf DP7772bar cP7772bar).length = 4 ∧
    muTotal DP7772bar cP7772bar = 23 ∧
    QuasiInv 4 mat4Pbar mat4Qbar 22 ∧
    Diagonalizes 4 (goeritzMatrix DP7772bar cP7772bar) mat4Pbar diag4Pbar ∧
    sigOf 4 diag4Pbar - muTotal DP7772bar cP7772bar = -20 := by
  refine ⟨DP7772bar_c_valid, rfl, rfl, mat4bar_quasiInv, ?_, rfl⟩
  exact checkMatEq_sound 4 (matCong 4 mat4Pbar (goeritzMatrix DP7772bar cP7772bar)) (matDiag diag4Pbar) rfl

def chP7772 : BlackChart DP7772 cP7772 :=
  checkBlackChart_sound DP7772 cP7772 4 (blackFaceIdx (blackFacesOf DP7772 cP7772)) rfl

def chP7772bar : BlackChart DP7772bar cP7772bar :=
  checkBlackChart_sound DP7772bar cP7772bar 4 (blackFaceIdx (blackFacesOf DP7772bar cP7772bar)) rfl

theorem DP7772_chartGLSig (S : SigLaws) : chartGLSig S DP7772 cP7772 chP7772 = 20 := by
  unfold chartGLSig
  have hD := DP7772_glSig_exact
  have hEq : ∀ i, i < 4 → ∀ j, j < 4 →
      chartGoeritz DP7772 cP7772 chP7772 i j = goeritzMatrix DP7772 cP7772 i j :=
    fun i _ j _ => chartGoeritzList_eq_goeritzMatOf (blackFacesOf DP7772 cP7772) cP7772 DP7772.xs i j
  have hSym : Sym 4 (chartGoeritz DP7772 cP7772 chP7772) := chartGoeritz_sym DP7772 cP7772 chP7772
  have hSymG : Sym 4 (goeritzMatrix DP7772 cP7772) := fun i _ j _ => goeritzMatrix_symm DP7772 cP7772 i j
  rw [show chP7772.m = 4 from rfl,
    S.congr_mat 4 _ _ hSym hEq,
    S.eq_of_diag 4 (goeritzMatrix DP7772 cP7772) mat4P mat4Q 22 diag4P
      hSymG hD.2.2.2.1 hD.2.2.2.2.1]
  exact hD.2.2.2.2.2

theorem DP7772bar_chartGLSig (S : SigLaws) : chartGLSig S DP7772bar cP7772bar chP7772bar = -20 := by
  unfold chartGLSig
  have hD := DP7772bar_glSig_exact
  have hEq : ∀ i, i < 4 → ∀ j, j < 4 →
      chartGoeritz DP7772bar cP7772bar chP7772bar i j = goeritzMatrix DP7772bar cP7772bar i j :=
    fun i _ j _ => chartGoeritzList_eq_goeritzMatOf (blackFacesOf DP7772bar cP7772bar) cP7772bar DP7772bar.xs i j
  have hSym : Sym 4 (chartGoeritz DP7772bar cP7772bar chP7772bar) := chartGoeritz_sym DP7772bar cP7772bar chP7772bar
  have hSymG : Sym 4 (goeritzMatrix DP7772bar cP7772bar) := fun i _ j _ => goeritzMatrix_symm DP7772bar cP7772bar i j
  rw [show chP7772bar.m = 4 from rfl,
    S.congr_mat 4 _ _ hSym hEq,
    S.eq_of_diag 4 (goeritzMatrix DP7772bar cP7772bar) mat4Pbar mat4Qbar 22 diag4Pbar
      hSymG hD.2.2.2.1 hD.2.2.2.2.1]
  exact hD.2.2.2.2.2

/-- Full unconditional `RMChartInvariant sylvesterSigLaws` assembled from Paper 21's verified modules. -/
theorem rmChartInvariant_unconditional : RMChartInvariant sylvesterSigLaws := by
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
      exact r2_cons_forward_glSig eu eo u1 u2 o1 o2 hV hV' hBig hu ho huo hfu hfo c ch hVal
    | r3_cons topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB hVX hVY hR3 hft hfm hfb =>
      exact r3_cons_planar_forward_glSig hVX hVY hR3 hft hfm hfb
        (r3_valid_implies_planar topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB
          hVX hVY hR3 hft hfm hfb) c ch hVal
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
      exact r2_cons_backward_glSig eu eo u1 u2 o1 o2 hV hV' hBig hu ho huo hfu hfo c' ch' hVal'
    | r3_cons topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB hVX hVY hR3 hft hfm hfb =>
      exact r3_cons_planar_backward_glSig hVX hVY hR3 hft hfm hfb
        (r3_valid_implies_planar topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB
          hVX hVY hR3 hft hfm hfb) c' ch' hVal'

/-- **Exact Diagram-Model Lower Bound for `P(7, 7, 7, 2)` and its Mirror (`u_model ≥ 10`):**
    Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`. -/
theorem not_unknotsIn_9_DP7772_and_DP7772bar :
    ¬ UnknotsIn 9 DP7772 ∧ ¬ UnknotsIn 9 DP7772bar := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, hreach⟩
    have ⟨hlo, hhi⟩ := reach_chartGLSig_bound sylvesterSigLaws rmChartInvariant_unconditional
      crossingChange_preserves_valid DP7772_valid hreach cP7772 chP7772 DP7772_c_valid
    rw [DP7772_chartGLSig sylvesterSigLaws] at hlo hhi
    omega
  · rintro ⟨j, hj, hreach⟩
    have ⟨hlo, hhi⟩ := reach_chartGLSig_bound sylvesterSigLaws rmChartInvariant_unconditional
      crossingChange_preserves_valid DP7772bar_valid hreach cP7772bar chP7772bar DP7772bar_c_valid
    rw [DP7772bar_chartGLSig sylvesterSigLaws] at hlo hhi
    omega

#print axioms DP7772_valid
#print axioms DP7772bar_valid
#print axioms DP7772_chartGLSig
#print axioms DP7772bar_chartGLSig
#print axioms not_unknotsIn_9_DP7772_and_DP7772bar

end OddPretzelSignature
