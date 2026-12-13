/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
Exhaustive axiom audit verifying ZERO Mathlib, ZERO Classical.choice,
ZERO sorryAx, ZERO Lean.ofReduceBool / Lean.trustCompiler across all 5 pillars
and all concrete instantiations.
-/

import CodingTheory.Singleton
import CodingTheory.HammingBound
import CodingTheory.GilbertVarshamov
import CodingTheory.Plotkin
import CodingTheory.MacWilliams
import CodingTheory.Examples

#print axioms CodingTheory.singleton_bound_all_qnd
#print axioms CodingTheory.mds_prefix_surjective
#print axioms CodingTheory.hammingBall_length
#print axioms CodingTheory.hamming_sphere_packing_bound_all_qnd
#print axioms CodingTheory.hamming_sphere_packing_bound_radius
#print axioms CodingTheory.perfect_code_unique_decoding
#print axioms CodingTheory.gilbert_varshamov_constructive_all_qnd
#print axioms CodingTheory.gilbert_varshamov_existence_all_qnd
#print axioms CodingTheory.gilbert_varshamov_div_lower_bound
#print axioms CodingTheory.cauchy_schwarz_nat
#print axioms CodingTheory.plotkin_bound_qary_all_qnd
#print axioms CodingTheory.plotkin_bound_binary_all_nd
#print axioms CodingTheory.plotkin_bound_binary_odd_sharpened
#print axioms CodingTheory.plotkin_bound_binary_floor_sharpened
#print axioms CodingTheory.char_sum_linear_code
#print axioms CodingTheory.hadamard_weight_enum_all_n
#print axioms CodingTheory.macwilliams_identity_all_n
#print axioms CodingTheory.macwilliams_single_var
#print axioms CodingTheory.linear_code_dual_card_mul
#print axioms CodingTheory.dual_dual_perm
#print axioms CodingTheory.mem_dual_dual_iff
#print axioms CodingTheory.macwilliams_self_dual_invariance
#print axioms CodingTheory.macwilliams_all_ones_eval
#print axioms CodingTheory.weightEnum_eq_weightCount_sum
#print axioms CodingTheory.repetitionCode_weightEnum
#print axioms CodingTheory.repetitionCode_singleton_plotkin_tight
#print axioms CodingTheory.evenParityCode_macwilliams_and_card
#print axioms CodingTheory.hamming743_params_and_perfect
#print axioms CodingTheory.hamming743_weightEnum
#print axioms CodingTheory.simplex734_params_and_plotkin_tight
#print axioms CodingTheory.simplex734_weightEnum
#print axioms CodingTheory.hamming743_macwilliams_explicit
#print axioms CodingTheory.extHamming844_params_and_self_dual
#print axioms CodingTheory.extHamming844_weightEnum
#print axioms CodingTheory.extHamming844_macwilliams_self_dual
