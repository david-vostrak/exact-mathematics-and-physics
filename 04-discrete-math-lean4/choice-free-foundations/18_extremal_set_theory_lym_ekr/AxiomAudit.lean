-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AxiomAudit.lean
  Complete #print axioms audit for all main theorems across the Four Pillars.
  Verifies: ZERO Classical.choice, ZERO unproved holes, ZERO kernel-bypass reductions,
  ZERO Mathlib dependencies (Init-only).
-/

import ExtremalSetTheory

open ExtremalSetTheory

-- Pillar 1: Universal LYM Inequality
#print axioms lym_inequality_all_n
#print axioms lym_equality_on_layer

-- Pillar 2: Universal Sperner's Theorem & Sharpness Witness
#print axioms sperner_theorem_all_n
#print axioms sperner_sharp_witness

-- Pillar 3: Universal Erdős–Ko–Rado Theorem (Katona Cycle Method) & Star Witness
#print axioms katona_cyclic_arc_lemma
#print axioms erdos_ko_rado_katona_all_nk
#print axioms erdos_ko_rado_star_witness

-- Pillar 4: Universal Poset Lubell Soundness, Exact Erdős r-Chain-Free, B-Free, and D_2-Free
#print axioms universal_poset_lubell_soundness
#print axioms universal_poset_lubell_scaled_bound
#print axioms universal_poset_lubell_unit_bound
#print axioms erdos_r_chain_free_lym
#print axioms erdos_r_chain_free_exact_bound
#print axioms erdos_r_chain_free_sharp_witness
#print axioms butterfly_free_lubell_le_3
#print axioms butterfly_free_card_le_top3
#print axioms butterfly_free_mid_unique_min_max
#print axioms butterfly_free_lubell_sharp_n2
#print axioms diamond_free_interval_unique_mid
#print axioms diamond_free_lubell_le_five_halves
#print axioms diamond_free_card_le_five_halves_sperner
#print axioms diamond_free_lubell_sharp_n2
