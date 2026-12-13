-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Regularity.Rat
import Regularity.Graph
import Regularity.Szemeredi
import Regularity.TriangleRemoval
import Regularity.Roth3AP

/-!
# Full Axiom Audit — Zero Mathlib, Zero `Real`, Zero `Classical.choice`, Zero `sorry`, Zero `native_decide`

Every main theorem in the Szemerédi Regularity → Triangle Counting →
Triangle Removal → Roth's 3-AP Theorem chain depends strictly on the
standard constructive Lean 4 kernel axioms `[propext, Quot.sound]`.
-/

#print axioms Regularity.Q.weighted_variance_decomp
#print axioms Regularity.Q.weighted_variance_exact
#print axioms Regularity.Q.weighted_sq_ge
#print axioms Regularity.Q.weighted_sq_ge_add_mem
#print axioms Regularity.Q.lt_ceilNat
#print axioms Regularity.isEpsRegularBool_iff
#print axioms Regularity.energy_refinement_ge
#print axioms Regularity.energy_increment_of_irregular_pair
#print axioms Regularity.diag_sq_refinement_le
#print axioms Regularity.szemeredi_regularity_lemma
#print axioms Regularity.szemeredi_regularity_balanced
#print axioms Regularity.orderedTriangles_eq_six_mul_unordered
#print axioms Regularity.triangle_counting_lemma
#print axioms Regularity.triangleRemovalDelta_pos
#print axioms Regularity.triangle_removal_lemma
#print axioms Regularity.rs_triangle_must_be_trivial
#print axioms Regularity.rs_triangles_le_of_3ap_free
#print axioms Regularity.rs_removal_lower_bound
#print axioms Regularity.roth_3ap_theorem
#print axioms Regularity.roth_3ap_constructive_witness
