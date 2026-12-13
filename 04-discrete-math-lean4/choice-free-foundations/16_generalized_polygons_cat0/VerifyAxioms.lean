-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
-- Copyright 2026 David Vostřák
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
--
-- Axiom Audit Script for Universal Generalized Polygons CAT(0) Poincare Library.
-- Verifies ZERO Classical.choice, ZERO sorryAx, ZERO native_decide / ofReduceBool.

import UniversalGP

-- 1. RatCat0Core: Exact rational CAT(0) 4-point Reshetnyak geometry & weighted AM-GM engine
#print axioms UniversalGP.RatCat0Core.ratLine_isRatCat0Sq
#print axioms UniversalGP.RatCat0Core.ratLine_nondegenerate
#print axioms UniversalGP.RatCat0Core.ratCat0_reshetnyak_weighted
#print axioms UniversalGP.RatCat0Core.ratCat0_tri_2

-- 2. OrdRingMaster: Choice-free ordered algebraic integer rings & Discrete Maximum Principle
#print axioms UniversalGP.OrdRingMaster.ordRing_generalized_polygon_layer_bounds
#print axioms UniversalGP.OrdRingMaster.c3_layer_bounds
#print axioms UniversalGP.OrdRingMaster.c4_layer_bounds
#print axioms UniversalGP.OrdRingMaster.c6_layer_bounds
#print axioms UniversalGP.OrdRingMaster.c8_layer_bounds

-- 3. RegularPolygons: Universal combinatorial slot-sum & exact zero-duality-gap theorems (ALL q >= 2)
#print axioms UniversalGP.RegularPolygons.RegGeneralizedPolygon.cat0_normLayer_system
#print axioms UniversalGP.RegularPolygons.ratCat0_PG2q_exact_poincare
#print axioms UniversalGP.RegularPolygons.ratCat0_GQqq_exact_poincare_zSqrt2
#print axioms UniversalGP.RegularPolygons.ratCat0_GQqq_exact_poincare_quadratic
#print axioms UniversalGP.RegularPolygons.ratCat0_GHqq_exact_poincare_zSqrt3
#print axioms UniversalGP.RegularPolygons.ratCat0_GHqq_exact_poincare_quadratic
#print axioms UniversalGP.RegularPolygons.ratCat0_GOqq_exact_poincare_zOct

-- 4. ReeTitsAndLimits: Biregular Ree-Tits GO(q, q^2) sandwich, O(1/q) gap, Sophie Germain, rho > 2 & rho > 20.67
#print axioms UniversalGP.ReeTitsAndLimits.c8_even_factorization
#print axioms UniversalGP.ReeTitsAndLimits.universal_limit_identities
#print axioms UniversalGP.ReeTitsAndLimits.biregGO_AL_sub_AP_factorization
#print axioms UniversalGP.ReeTitsAndLimits.reeTits_gap_O_inv_q
#print axioms UniversalGP.ReeTitsAndLimits.biregGO_exact_sandwich_upper
#print axioms UniversalGP.ReeTitsAndLimits.pg2q_beats_tree_constant_2_all_q_ge_6
#print axioms UniversalGP.ReeTitsAndLimits.gqqq_beats_tree_constant_2_all_q_ge_3
#print axioms UniversalGP.ReeTitsAndLimits.ghqq_beats_tree_constant_2_all_q_ge_2
#print axioms UniversalGP.ReeTitsAndLimits.reeTits_sophie_germain_spectral_identity
#print axioms UniversalGP.ReeTitsAndLimits.reeTits_GO2_4_beats_4_463
#print axioms UniversalGP.ReeTitsAndLimits.reeTits_GO32_1024_beats_20_67
