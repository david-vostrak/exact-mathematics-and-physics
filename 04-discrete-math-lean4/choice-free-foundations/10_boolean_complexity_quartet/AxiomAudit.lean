-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import BooleanComplexityQuartet

-- Pillar 1: Exact Discrete Fourier-Walsh Calculus & Discrete Poincaré Inequality
#print axioms BooleanComplexityQuartet.plancherel
#print axioms BooleanComplexityQuartet.parseval
#print axioms BooleanComplexityQuartet.parseval_boolean
#print axioms BooleanComplexityQuartet.walsh_inversion
#print axioms BooleanComplexityQuartet.coord_dirichlet_eq_walsh
#print axioms BooleanComplexityQuartet.total_dirichlet_eq_walsh
#print axioms BooleanComplexityQuartet.poincare_inequality
#print axioms BooleanComplexityQuartet.poincare_dirichlet_form
#print axioms BooleanComplexityQuartet.poincare_eq_iff_deg_le_one

-- Pillar 2: Sensitivity-Influence-Degree Identities, Complexity Quartet & Nisan-Szegedy
#print axioms BooleanComplexityQuartet.avg_sensitivity_eq_total_influence
#print axioms BooleanComplexityQuartet.total_influence_le_deg_var
#print axioms BooleanComplexityQuartet.total_influence_le_deg
#print axioms BooleanComplexityQuartet.avg_sensitivity_le_deg
#print axioms BooleanComplexityQuartet.poincare_degree_chain
#print axioms BooleanComplexityQuartet.maxSens_eq_zero_iff_const
#print axioms BooleanComplexityQuartet.totalInf_eq_zero_iff_const
#print axioms BooleanComplexityQuartet.fourierDeg_eq_zero_iff_const
#print axioms BooleanComplexityQuartet.maxSens_le_blockSens
#print axioms BooleanComplexityQuartet.blockSens_le_certComplexity
#print axioms BooleanComplexityQuartet.certComplexity_le_dtDepth
#print axioms BooleanComplexityQuartet.fourierDeg_le_dtDepth
#print axioms BooleanComplexityQuartet.boolean_complexity_quartet_chain
#print axioms BooleanComplexityQuartet.schwartz_zippel_support
#print axioms BooleanComplexityQuartet.deg_ge_log_support
#print axioms BooleanComplexityQuartet.deg_ge_log_support_boolean
#print axioms BooleanComplexityQuartet.nisan_szegedy_subcube
#print axioms BooleanComplexityQuartet.nisan_szegedy_bs_le_six_deg_sq
#print axioms BooleanComplexityQuartet.nisan_szegedy_sens_le_six_deg_sq

-- Pillar 3: Exact √n Tightness Witness of Huang's Sensitivity Theorem (ALL k ≥ 1)
#print axioms BooleanComplexityQuartet.walsh_tensor_product
#print axioms BooleanComplexityQuartet.rubinstein_walsh_oneVec
#print axioms BooleanComplexityQuartet.rubinstein_fourierDeg_eq_sq
#print axioms BooleanComplexityQuartet.rubinstein_maxSens_ge_k
#print axioms BooleanComplexityQuartet.rubinstein_certComplexity_le_k
#print axioms BooleanComplexityQuartet.rubinstein_quartet_exact
#print axioms BooleanComplexityQuartet.huang_sqrt_tightness

-- Pillar 4: Bonami (4,2) Hypercontractivity, Degree-1 Quartic, FKN Stability & Rigidity
#print axioms BooleanComplexityQuartet.bonami_hypercontractivity_4_2
#print axioms BooleanComplexityQuartet.linEval_quartic_identity
#print axioms BooleanComplexityQuartet.degree1_quartic_identity
#print axioms BooleanComplexityQuartet.affine_quartic_identity
#print axioms BooleanComplexityQuartet.fkn_quantitative_stability
#print axioms BooleanComplexityQuartet.fkn_hamming_closeness
#print axioms BooleanComplexityQuartet.deg_le_one_boolean_rigidity
#print axioms BooleanComplexityQuartet.deg_le_one_const_or_dictator

-- Unified Grand Bridge
#print axioms BooleanComplexityQuartet.universal_boolean_complexity_quartet_grand_bridge
