/-
SPDX-License-Identifier: Apache-2.0

Complete Zero-Axiom Audit for Theory 1 (Feit-Higman Octagon Algebra + Universal L_p/S_p HDX).
Every single theorem printed below must report:
  does not depend on any axioms
(0 Classical.choice, 0 propext, 0 Quot.sound, 0 sorryAx, 0 Lean.ofReduceBool).
-/

import Theory1

-- Track A: Symbolic Feit-Higman Algebra & GO(s, t) 7x7 M-Matrix in Z[alpha]
#print axioms Theory1.Core.za_minimal_poly
#print axioms Theory1.FeitHigmanAlgebra.polygon_edge_handshake
#print axioms Theory1.FeitHigmanAlgebra.gq_edge_handshake
#print axioms Theory1.FeitHigmanAlgebra.gh_edge_handshake
#print axioms Theory1.FeitHigmanAlgebra.go_edge_handshake
#print axioms Theory1.FeitHigmanAlgebra.gq_point_shell_sum
#print axioms Theory1.FeitHigmanAlgebra.go_point_shell_sum
#print axioms Theory1.FeitHigmanAlgebra.go24_exact_counts
#print axioms Theory1.FeitHigmanAlgebra.go_alpha_inverses_exact
#print axioms Theory1.FeitHigmanAlgebra.go_m_matrix_7x7_exact
#print axioms Theory1.FeitHigmanAlgebra.go_x8_reciprocal_sin2_pi16
#print axioms Theory1.FeitHigmanAlgebra.reshetnyak_ellipse_cancellation
#print axioms Theory1.FeitHigmanAlgebra.gq_delta_asym_cancellation

-- Track B: Universal p-Uniformly Convex (L_p & Schatten S_p) HDX Theorems
#print axioms Theory1.UniformConvexHDX.z_weighted_tri_2
#print axioms Theory1.UniformConvexHDX.z_weighted_tri_4
#print axioms Theory1.UniformConvexHDX.ratLine2Metric
#print axioms Theory1.UniformConvexHDX.ratLine4Metric
#print axioms Theory1.UniformConvexHDX.z_l4_sharp_sos_identity
#print axioms Theory1.UniformConvexHDX.z_l4_sharp_barycenter_bound
#print axioms Theory1.UniformConvexHDX.q_nonlinear_garland_identity
#print axioms Theory1.UniformConvexHDX.q_2step_energy_contraction
#print axioms Theory1.UniformConvexHDX.q_multiplicative_poincare_transfer
#print axioms Theory1.UniformConvexHDX.q_barycentric_le_pairwise_var
#print axioms Theory1.UniformConvexHDX.q_unif_convex_barycentric_trickling_down
#print axioms Theory1.UniformConvexHDX.exists_ratio_pow_lt
#print axioms Theory1.UniformConvexHDX.q_unif_convex_harmonic_rigidity
#print axioms Theory1.UniformConvexHDX.q_barycentric_variance_decay

-- Track B: Explicit First-Principles Instantiations (K_n^{(2)}, Delta_4 in L_4, K_{m,m,m}^{(2)} in L_p/S_p)
#print axioms Theory1.ExplicitInstantiations.complete2Complex_link_q_poincare
#print axioms Theory1.ExplicitInstantiations.complete2Complex_global_q_poincare_sharp
#print axioms Theory1.ExplicitInstantiations.complete2Complex_q_harmonic_rigidity
#print axioms Theory1.ExplicitInstantiations.delta4_l4_barycentric_gap_55_over_87808
#print axioms Theory1.ExplicitInstantiations.kmm_2unif_convex_sum_bound
#print axioms Theory1.ExplicitInstantiations.tripartite2Complex_2unif_convex_link_poincare
#print axioms Theory1.ExplicitInstantiations.tripartite2Complex_2unif_convex_harmonic_rigidity
#print axioms Theory1.ExplicitInstantiations.tripartite2Complex_p74_barycentric_gap_4_over_2303
