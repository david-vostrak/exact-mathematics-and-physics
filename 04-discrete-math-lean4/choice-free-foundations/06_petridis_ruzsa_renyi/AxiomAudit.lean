-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AxiomAudit.lean

  Exhaustive kernel axiom verification for all exported theorems in the
  Init-only Additive Combinatorics & Rényi-Ruzsa Barrier formalization.
-/
import AdditiveCombinatorics

-- Part I: Core FinSet & Constructive Machinery
#print axioms AddComb.FSet.card_le_card_of_inj
#print axioms AddComb.FSet.cauchy_schwarz_nat
#print axioms AddComb.FSet.weighted_cauchy_schwarz_nat
#print axioms AddComb.FSet.exists_min_ratio_nonempty_subset

-- Part I: Three Core Pillars of Additive Combinatorics (ALL Finite Abelian Groups G)
#print axioms AddComb.ruzsa_triangle_inequality
#print axioms AddComb.ruzsa_triangle_sumset
#print axioms AddComb.petridis_lemma
#print axioms AddComb.petridis_iterated
#print axioms AddComb.plunnecke_ruzsa_iterated_subset
#print axioms AddComb.plunnecke_ruzsa_k_B
#print axioms AddComb.plunnecke_ruzsa_k_B_sub_l_B

-- Part I: Exact Additive Energy & Cauchy-Schwarz Theory
#print axioms AddComb.additive_energy_cauchy_schwarz
#print axioms AddComb.diff_energy_cauchy_schwarz
#print axioms AddComb.addEnergy_eq_diffEnergy
#print axioms AddComb.addEnergy_eq_inner_diff
#print axioms AddComb.additive_energy_symm_bound
#print axioms AddComb.plunnecke_ruzsa_energy_lower_bound

-- Part II: Universal Rényi-2 Convolution Calculus & Tsallis-2 / Barrier Theorems
#print axioms AddComb.diffConv_mass
#print axioms AddComb.renyi2_conv_subadd
#print axioms AddComb.renyi2_conv_contraction_left
#print axioms AddComb.renyi2_conv_contraction_right
#print axioms AddComb.renyi2_truncated_triangle
#print axioms AddComb.renyi2_triangle_of_H2_le
#print axioms AddComb.renyi2_universal_sqrt_bound
#print axioms AddComb.tsallis2_spectral_identity
#print axioms AddComb.tsallis2_spectral_kernel
#print axioms AddComb.tsallis2_to_renyi2_amgm_bound
#print axioms AddComb.flat_spectrum_unnorm_triangle
#print axioms AddComb.renyi2_triangle_z2_direct
#print axioms AddComb.renyi_inf_triangle_z2_direct
#print axioms AddComb.renyi2_triangle_z3_direct
#print axioms AddComb.renyi2_klein4_counterexample
#print axioms AddComb.renyi_inf_z3_counterexample
#print axioms AddComb.renyi2_infinite_violation_family
#print axioms AddComb.renyi_inf_infinite_violation_family
#print axioms AddComb.additive_energy_triangle_infinite_violation
#print axioms AddComb.renyi_submodularity_infinite_violation

-- Part II (Crown Jewel): Exact Integer Walsh-Hadamard & Universal Tsallis-2 Ruzsa Triangle on F_2^n (ALL n)
#print axioms AddComb.F2Vec.wht_parseval
#print axioms AddComb.F2Vec.wht_conv
#print axioms AddComb.F2Vec.wht_sq_le_mass_sq
#print axioms AddComb.F2Vec.tsallis2_ruzsa_triangle_F2n
#print axioms AddComb.F2Vec.renyi2_quasi_triangle_F2n
