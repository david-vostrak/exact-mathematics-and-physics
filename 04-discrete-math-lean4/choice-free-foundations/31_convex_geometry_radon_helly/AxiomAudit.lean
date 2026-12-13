/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  AxiomAudit.lean
  Kernel axiom audit across all headline theorems of ConvexGeom.
  Verifies zero Classical.choice, zero sorryAx, zero Lean.ofReduceBool,
  and zero Lean.trustCompiler.
-/
import ConvexGeom

-- Exact rational field and finite choice
#print axioms ConvexGeom.Q.fin_choice

-- Constructive linear algebra and affine dependence
#print axioms ConvexGeom.Vec.exists_nonzero_kernel_all_mn
#print axioms ConvexGeom.Vec.exists_nonzero_affine_dep_ge
#print axioms ConvexGeom.Vec.exists_nonzero_affine_dep_all_d

-- Convexity, convex hulls, and halfspaces
#print axioms ConvexGeom.isConvex_closed_under_convComb_support
#print axioms ConvexGeom.isConvex_closed_under_convComb
#print axioms ConvexGeom.inConvHull_subset_of_isConvex
#print axioms ConvexGeom.isConvex_halfspace_le
#print axioms ConvexGeom.isConvex_halfspace_ge
#print axioms ConvexGeom.isConvex_inConvHull

-- Universal Radon's Theorem (all d : Nat)
#print axioms ConvexGeom.radon_theorem_ge
#print axioms ConvexGeom.radon_theorem_all_d
#print axioms ConvexGeom.radon_disjoint_convHull_intersection_all_d

-- Universal Caratheodory's Theorem (all d : Nat)
#print axioms ConvexGeom.caratheodory_reduce_step
#print axioms ConvexGeom.caratheodory_theorem_all_d
#print axioms ConvexGeom.caratheodory_set_all_d
#print axioms ConvexGeom.caratheodory_exact_d_plus_1

-- Universal Helly's Theorem (all d : Nat)
#print axioms ConvexGeom.helly_theorem_all_d
#print axioms ConvexGeom.helly_theorem_any_nonempty
#print axioms ConvexGeom.helly_halfspaces_all_d

-- Discrete Centerpoint Criterion & Universal Kirchberger's Theorem
#print axioms ConvexGeom.pigeonhole_heavy_d_plus_1
#print axioms ConvexGeom.centerpoint_helly_corollary_all_d
#print axioms ConvexGeom.heavy_halfspaces_centerpoint_all_d
#print axioms ConvexGeom.kirchberger_theorem_all_d

-- Farkas Lemma, Rational LP Weak & Strong Duality, and Convex-Hull Separation
#print axioms ConvexGeom.lp_weak_duality_all_mn
#print axioms ConvexGeom.lp_weak_duality_eq_form_all_mn
#print axioms ConvexGeom.lp_complementary_slackness_optimal
#print axioms ConvexGeom.farkas_ineq_soundness_all_mn
#print axioms ConvexGeom.farkas_eq_soundness_all_mn
#print axioms ConvexGeom.separating_hyperplane_not_in_convHull
#print axioms ConvexGeom.farkas_ineq_complete_all_mn
#print axioms ConvexGeom.lp_strong_duality_all_mn
#print axioms ConvexGeom.convex_hull_separation_all_d
