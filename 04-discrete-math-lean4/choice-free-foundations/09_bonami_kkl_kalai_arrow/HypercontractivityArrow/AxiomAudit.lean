-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import HypercontractivityArrow.KKLTalagrand

/-!
# Axiom Audit for All Universal Theorems (Theorems 1–5)

Prints exact kernel axioms for every headline theorem across all five pillars
to certify:
- 0 `Classical.choice`
- 0 `sorryAx`
- 0 `Lean.ofReduceBool` / `native_decide`
-/

-- Theorem 1: Walsh-Fourier Algebra, Parseval, Plancherel, Influence & Poincare
#print axioms HypercontractivityArrow.DyadicTree.invFourier_fourier
#print axioms HypercontractivityArrow.DyadicTree.fourier_coeff_eq_inner
#print axioms HypercontractivityArrow.DyadicTree.plancherel_all_n
#print axioms HypercontractivityArrow.DyadicTree.parseval_all_n
#print axioms HypercontractivityArrow.DyadicTree.total_influence_eq_fourier_degree
#print axioms HypercontractivityArrow.DyadicTree.hypercube_poincare_all_n
#print axioms HypercontractivityArrow.DyadicTree.hypercube_poincare_eq_iff_deg_le_one

-- Theorem 2: Bonami (2, 4)-Hypercontractivity (General Rational & Sharp Squared Endpoint)
#print axioms HypercontractivityArrow.bonami_2_4_hypercontractivity_all_n
#print axioms HypercontractivityArrow.bonami_sharp_squared_hypercontractivity_all_n

-- Theorem 3: Degree-d Bonami Lemma, Paley-Zygmund Anticoncentration & Small-Set Expansion
#print axioms HypercontractivityArrow.bonami_degree_d_l4_bound
#print axioms HypercontractivityArrow.bonami_paley_zygmund_all_n_d
#print axioms HypercontractivityArrow.bonami_paley_zygmund_threshold_all_n_d
#print axioms HypercontractivityArrow.hypercube_small_set_expansion_all_n

-- Theorem 4: Kalai's Quantitative Arrow's Impossibility Theorem & Sharpness Witnesses
#print axioms HypercontractivityArrow.dictator_iff_weight1_eq_one
#print axioms HypercontractivityArrow.kalai_three_rule_formula_all_n
#print axioms HypercontractivityArrow.kalai_arrow_formula_all_n
#print axioms HypercontractivityArrow.kalai_arrow_fourier_formula_all_n
#print axioms HypercontractivityArrow.kalai_quantitative_condorcet_gap_strong
#print axioms HypercontractivityArrow.kalai_quantitative_condorcet_gap
#print axioms HypercontractivityArrow.kalai_arrow_impossibility_all_n
#print axioms HypercontractivityArrow.kalai_arrow_unanimous_dictator_all_n
#print axioms HypercontractivityArrow.maj3_sharp_kalai
#print axioms HypercontractivityArrow.parity3_sharp_kalai

-- Theorem 5: Universal Choice-Free KKL / Talagrand Hypercontractive Influence Bounds
#print axioms HypercontractivityArrow.ternary_hypercontractive_stab_bound_all_n
#print axioms HypercontractivityArrow.coord_hypercontractive_influence_bound
#print axioms HypercontractivityArrow.sum_stab_deriv_eq_talagrandSum
#print axioms HypercontractivityArrow.sum_inf_eq_totalInfluence
#print axioms HypercontractivityArrow.talagrand_upper_envelope_all_n
#print axioms HypercontractivityArrow.talagrand_l15_squared_bound_all_n
#print axioms HypercontractivityArrow.talagrand_cauchy_schwarz_cube_all_n
#print axioms HypercontractivityArrow.variance_le_deg_split_all_n_d
#print axioms HypercontractivityArrow.kkl_universal_polynomial_bound_all_n_d
#print axioms HypercontractivityArrow.kkl_polynomial_bound_of_low_influence
#print axioms HypercontractivityArrow.talagrand_kkl_total_influence_lower_bound_all_n_d
#print axioms HypercontractivityArrow.kkl_max_influence_lower_bound_all_n_d
#print axioms HypercontractivityArrow.kkl_witness_dictator3
#print axioms HypercontractivityArrow.kkl_witness_maj3
#print axioms HypercontractivityArrow.kkl_witness_parity3
#print axioms HypercontractivityArrow.kkl_witness_tribes4
