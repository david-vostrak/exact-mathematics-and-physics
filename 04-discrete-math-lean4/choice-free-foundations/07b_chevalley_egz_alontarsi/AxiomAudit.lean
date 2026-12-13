-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import PolyExt

/-!
# Choice-Free Axiom Audit (`Init`-Only, Zero `Classical.choice`, Zero `sorry`, Zero `native_decide`)

Prints exact Lean 4 kernel axiom dependencies for every exported universal theorem in `PolyExt`.
Every theorem must depend ONLY on `{propext, Quot.sound}` (or a subset thereof), with ZERO
`Classical.choice`, ZERO `sorryAx`, and ZERO `Lean.ofReduceBool` / `Lean.trustCompiler`.
-/

#print axioms PolyExt.alon_theorem_1_1
#print axioms PolyExt.alon_combinatorial_nullstellensatz
#print axioms PolyExt.zmod_pow_pred_eq_one
#print axioms PolyExt.zmod_sum_pow_eq_zero
#print axioms PolyExt.zmod_sum_poly_eq_zero_of_deg_lt
#print axioms PolyExt.chevalley_warning_zero_count_mod_p
#print axioms PolyExt.chevalley_warning_nontrivial_zero
#print axioms PolyExt.egz_prime_fin
#print axioms PolyExt.egz_mul
#print axioms PolyExt.erdos_ginzburg_ziv_all_n
#print axioms PolyExt.erdos_ginzburg_ziv_all_n_nat
#print axioms PolyExt.olson_fp_vec_zero_sum
#print axioms PolyExt.olson_length_mod_p_zero_sum
#print axioms PolyExt.kemnitz_prime_3p_minus_2_zero_sum
#print axioms PolyExt.graphPoly_eq_sum_revSubdigraphs
#print axioms PolyExt.coeffMv_graphPoly_outDeg
#print axioms PolyExt.alon_tarsi_coloring_criterion_field
#print axioms PolyExt.alon_tarsi_coloring_criterion
#print axioms PolyExt.alon_tarsi_acyclic_list_colorable
#print axioms PolyExt.alon_tarsi_even_cycle_2_choosable
