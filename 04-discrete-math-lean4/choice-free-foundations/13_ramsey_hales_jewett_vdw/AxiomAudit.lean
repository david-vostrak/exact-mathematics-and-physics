-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AxiomAudit
  Verifies exact axiom footprints of every headline theorem in UniversalRamsey:
    - 0 Mathlib imports
    - 0 Classical.choice
    - 0 sorryAx
    - 0 Lean.ofReduceBool / Lean.trustCompiler (0 native_decide)
-/
import UniversalRamsey

-- Combinatorics base
#print axioms UniversalRamsey.binom_symm
#print axioms UniversalRamsey.fin_pigeonhole_lt
#print axioms UniversalRamsey.fin_pigeonhole_word_colorings

-- Pillar 1: Universal Graph Ramsey & Multicolor Ramsey
#print axioms UniversalRamsey.ramsey_two_color_binom
#print axioms UniversalRamsey.ramsey_two_color_symm
#print axioms UniversalRamsey.ramsey_multicolor_all
#print axioms UniversalRamsey.ramsey_multicolor_asym

-- Pillar 2: Universal Schur's Theorem (all c >= 1)
#print axioms UniversalRamsey.schur_theorem_all_colors

-- Pillar 3: Universal Erdos-Szekeres Monotone, Cup-Cap, and Happy Ending Convex m-Gon
#print axioms UniversalRamsey.erdos_szekeres_monotone_all_rs
#print axioms UniversalRamsey.erdos_szekeres_cup_cap_all_ab
#print axioms UniversalRamsey.cup_all_triples_pos
#print axioms UniversalRamsey.cap_all_triples_neg
#print axioms UniversalRamsey.isCup_strictlyConvexPosition
#print axioms UniversalRamsey.isCap_strictlyConvexPosition
#print axioms UniversalRamsey.strictlyConvexPosition_no_convex_combination
#print axioms UniversalRamsey.erdos_szekeres_happy_ending_all_m

-- Pillar 4: Universal Shelah Primitive-Recursive Hales-Jewett Theorem (all k, c >= 1)
#print axioms UniversalRamsey.shelah_cube_lemma
#print axioms UniversalRamsey.zero_to_last_invariant
#print axioms UniversalRamsey.hales_jewett_shelah_all_kc
#print axioms UniversalRamsey.hales_jewett_shelah_nat

-- Pillar 5: Universal Full Van der Waerden's Theorem (all k, c >= 1)
#print axioms UniversalRamsey.van_der_waerden_all_kc
#print axioms UniversalRamsey.van_der_waerden_one_indexed
