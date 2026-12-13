-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import UpperBound
import GoeritzFinalWeld
import GoeritzR2Transport
import GoeritzR3Planar

/-!
# Machine-Checked Verification, in the Oriented Planar-Diagram Model, of the Brittenham–Hermiller Non-Additivity

Machine-checked verification, in the oriented planar-diagram model, of the Brittenham–Hermiller
non-additivity: `u ≤ 5` for `7_1 # 7_1bar` and `¬ UnknotsIn 2` for both summands.

Self-contained, zero-Mathlib (`Init`-only), zero-`Classical.choice`, zero-`sorry`,
zero-`native_decide` (`Lean.ofReduceBool`-free) Lean 4 (`v4.34.1`) verification of:

1. **Diagram-Model Lower Bounds (Gordon–Litherland / Goeritz Checkerboard Signature Route):**
   - `¬ UnknotsIn 2 D71` (model statement: `u_model(D71) ≥ 3` inside the oriented planar-diagram model)
   - `¬ UnknotsIn 2 D71bar` (model statement: `u_model(D71bar) ≥ 3` inside the oriented planar-diagram model)
2. **Diagram-Model Upper Bounds (from frozen `UpperBound.lean`):**
   - `UnknotsIn 3 D71` (model statement: `u_model(D71) ≤ 3`, hence `u_model(D71) = 3` in the diagram model)
   - `UnknotsIn 3 D71bar` (model statement: `u_model(D71bar) ≤ 3`, hence `u_model(D71bar) = 3` in the diagram model)
   - `UnknotsIn 5 (connSum D71 D71bar)` (model statement: `u_model(connSum D71 D71bar) ≤ 5` in the diagram model)
3. **Two-Sided Brittenham–Hermiller Non-Additivity in the Oriented Planar-Diagram Model:**
   `u_model(connSum D71 D71bar) ≤ 5 < 3 + 3 = u_model(D71) + u_model(D71bar)`.

## Transfer Caveat to Topological Knots in `S³`
All theorems proved in this development are statements inside the explicit oriented planar-diagram
model defined in `Defs.lean` (`Diagram.Valid`, `RMStep`, `RMEquiv`, `Reach`, `UnknotsIn`).
Transferring these diagram-model bounds to topological knots in `S³` (i.e., reading `¬ UnknotsIn 2`
as `u(7_1) ≥ 3` and `u(\overline{7_1}) ≥ 3`, and reading `UnknotsIn` as topological upper bounds)
requires:
- completeness of `RMStep` (argued informally, including the `u2 ≠ o1` side condition in `r2_cons`)
  and Reidemeister's theorem equating ambient isotopy in `S³` with diagrammatic `RMEquiv`; and
- faithfulness/soundness of each `RMStep` constructor and the diagram encodings `D71`, `D71bar`,
  and `connSum`.
Neither Reidemeister's theorem nor `RMStep` completeness is formalized inside Lean.

## Proof Architecture (Zero Extra Hypotheses Inside the Diagram Model)
- `Defs.lean`: Oriented planar diagram model (`Diagram.Valid`, `RMStep`, `RMEquiv`, `Reach`, `UnknotsIn`).
- `UpperBound.lean`: Kernel-replayed 5-crossing-change unknotting certificate for `connSum D71 D71bar`.
- `SylvesterSEquiv.lean`: Zero-Choice Sylvester inertia, Lagrange diagonalization, quasi-inverse
  congruence, hyperbolic stabilization, and rank-1 perturbation bounds (`0 ≤ Δσ ≤ 2`).
- `GoeritzCrossingChangeBridge.lean`: Crossing-change validity preservation
  (`crossingChange_preserves_valid`).
- `GoeritzCore.lean` & `GoeritzMoves.lean`: Checkerboard 2-coloring, Goeritz matrix, Gordon–Litherland
  signature `chartGLSig`, exact concrete evaluations `σ(D71) = -6` and `σ(D71bar) = +6`, crossing-change
  2-Lipschitz bound (`|Δσ| ≤ 2`), and complete chart transport for `iso`, `r1_last`, `r1_cons` plus
  local algebraic cancellations for `r2_cons` (hyperbolic 2-gon) and `r3_cons` (Y-Δ star-triangle).
- `GoeritzFinalWeld.lean`: `SigLaws` instantiation from `SylvesterSEquiv`, complete bidirectional
  planar `r3_cons` chart transport (all 16 planar tuples, Black & White 3-gons), and the zero-Choice
  finite-permutation cycle-count & single-transposition engine.
- `GoeritzR2Transport.lean`: Complete bidirectional `r2_cons` transport across all 8 `IsR2Bigon`
  orientations and all 3 topological regimes (`o2 ≠ u1`, `o2 = u1` parallel, `o2 = u1` antiparallel).
- `GoeritzR3Planar.lean`: Complete proof of `r3_valid_implies_planar` (all 48 non-planar R3 tuples
  contradict `D_X.Valid ∧ D_Y.Valid` via the ribbon-graph Euler inequality + 1-component connectivity).
-/

namespace OP1GoeritzUnconditional

open OP1Unknotting
open OP1GoeritzFinalWeld
open OP1GoeritzR2Transport
open OP1GoeritzR3Planar

/-- Diagram-model lower-bound theorem (`¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar`, i.e.,
    `u_model ≥ 3` for both summands inside the oriented planar-diagram model).
    Proved with zero extra hypotheses inside the model, zero `Classical.choice`, zero `sorry`,
    zero `native_decide`, and zero Mathlib. Transfer to topological knots in `S³` requires
    `RMStep` completeness (argued informally, including `u2 ≠ o1`) and Reidemeister's theorem. -/
theorem not_unknotsIn_2_D71_and_D71bar_unconditional :
    ¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar :=
  not_unknotsIn_2_D71_and_D71bar_of_R2_and_planarR3
    (fun _ _ _ _ _ _ => r2_cons_forward_glSig _ _ _ _ _ _)
    (fun _ _ _ _ _ _ => r2_cons_backward_glSig _ _ _ _ _ _)
    r3_valid_implies_planar

/-- Diagram-model lower bound `¬ UnknotsIn 2 D71` (`u_model(D71) ≥ 3` in the diagram model). -/
theorem not_unknotsIn_2_D71 : ¬ UnknotsIn 2 D71 :=
  not_unknotsIn_2_D71_and_D71bar_unconditional.1

/-- Diagram-model lower bound `¬ UnknotsIn 2 D71bar` (`u_model(D71bar) ≥ 3` in the diagram model). -/
theorem not_unknotsIn_2_D71bar : ¬ UnknotsIn 2 D71bar :=
  not_unknotsIn_2_D71_and_D71bar_unconditional.2

/-- Machine-checked verification, in the oriented planar-diagram model, of the Brittenham–Hermiller
    non-additivity: `u_model ≤ 5` for `connSum D71 D71bar` and `UnknotsIn 3 ∧ ¬ UnknotsIn 2`
    (`u_model = 3`) for both summands `D71` and `D71bar`.
    Transfer to topological knots in `S³` requires `RMStep` completeness (argued informally,
    including `u2 ≠ o1`) and Reidemeister's theorem. -/
theorem unknotting_number_nonadditivity_unconditional :
    UnknotsIn 5 (connSum D71 D71bar) ∧
    UnknotsIn 3 D71 ∧ ¬ UnknotsIn 2 D71 ∧
    UnknotsIn 3 D71bar ∧ ¬ UnknotsIn 2 D71bar :=
  ⟨unknotting_7_1_connSum_mirror_le_5,
   unknotting_7_1_le_3, not_unknotsIn_2_D71,
   unknotting_7_1_mirror_le_3, not_unknotsIn_2_D71bar⟩

/-- Existential form of unknotting-number non-additivity in the oriented planar-diagram model:
    there exist valid 1-component planar knot diagrams `D₁, D₂` with diagram-model unknotting
    numbers `k₁, k₂` (`UnknotsIn kᵢ Dᵢ ∧ ¬ UnknotsIn (kᵢ - 1) Dᵢ`) such that
    `UnknotsIn (k₁ + k₂ - 1) (connSum D₁ D₂)`. -/
theorem exists_unknotting_nonadditive_pair :
    ∃ (D₁ D₂ : Diagram) (k₁ k₂ : Nat),
      D₁.Valid ∧ D₂.Valid ∧ (connSum D₁ D₂).Valid ∧
      UnknotsIn k₁ D₁ ∧ ¬ UnknotsIn (k₁ - 1) D₁ ∧
      UnknotsIn k₂ D₂ ∧ ¬ UnknotsIn (k₂ - 1) D₂ ∧
      UnknotsIn (k₁ + k₂ - 1) (connSum D₁ D₂) :=
  ⟨D71, D71bar, 3, 3,
   D71_valid, D71bar_valid, connSum_D71_D71bar_valid,
   unknotting_7_1_le_3, not_unknotsIn_2_D71,
   unknotting_7_1_mirror_le_3, not_unknotsIn_2_D71bar,
   unknotting_7_1_connSum_mirror_le_5⟩

/-! ### Complete Kernel Axiom Audit (`#print axioms`) -/
#print axioms not_unknotsIn_2_D71_and_D71bar_unconditional
#print axioms not_unknotsIn_2_D71
#print axioms not_unknotsIn_2_D71bar
#print axioms unknotting_number_nonadditivity_unconditional
#print axioms exists_unknotting_nonadditive_pair

end OP1GoeritzUnconditional
