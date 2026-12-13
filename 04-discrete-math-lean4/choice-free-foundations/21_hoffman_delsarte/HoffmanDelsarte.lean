-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  HoffmanDelsarte.lean
  Root aggregator & complete `#print axioms` audit for the 100% Axiom-Free Lean 4 (`v4.34.1`, `0` Mathlib)
  formalization of Exact Hoffman-Delsarte Spectral Independence Bounds & Dual Lovasz theta Certificates
  on Famous Cages, Strongly Regular Graphs, and Universal Moore Graphs.
-/

import HoffmanDelsarte.ZeroAxiomInt
import HoffmanDelsarte.CoreTheorems
import HoffmanDelsarte.BitmaskBridge
import HoffmanDelsarte.SmallGraphs
import HoffmanDelsarte.Cages
import HoffmanDelsarte.LargeSRGs

-- Universal & Symbolic Theorems (expected: `does not depend on any axioms`)
#print axioms HoffmanDelsarte.hoffman_srg_universal
#print axioms HoffmanDelsarte.hoffman_srg_tightness
#print axioms HoffmanDelsarte.hoffman_srg_tightness_outside
#print axioms HoffmanDelsarte.hoffman_moore_girth5_universal
#print axioms HoffmanDelsarte.hoffman_open_moore_3250
#print axioms HoffmanDelsarte.hoffman_gram_dd_universal
#print axioms HoffmanDelsarte.hoffman_ldlt_universal
#print axioms HoffmanDelsarte.hoffman_poly_sos3_universal
#print axioms HoffmanDelsarte.lovasz_theta_dual_sdp_universal
#print axioms HoffmanDelsarte.lovasz_theta_gram_dd
#print axioms HoffmanDelsarte.bipartite_regular_universal
#print axioms HoffmanDelsarte.local_sub_srg_lifting_universal
#print axioms HoffmanDelsarte.vertex_transitive_sub_srg_lifting

-- Small Graphs: Petersen 10, Clebsch 16, Clebsch_comp 16, Schlafli 27, Schlafli_comp 27
#print axioms HoffmanDelsarte.petersen_hoffman_upper
#print axioms HoffmanDelsarte.petersen_witness
#print axioms HoffmanDelsarte.petersen_tightness_regularity
#print axioms HoffmanDelsarte.clebsch_hoffman_upper
#print axioms HoffmanDelsarte.clebsch_exact_upper
#print axioms HoffmanDelsarte.clebsch_witness
#print axioms HoffmanDelsarte.clebschComp_hoffman_upper
#print axioms HoffmanDelsarte.clebschComp_witness
#print axioms HoffmanDelsarte.schlafli_hoffman_upper
#print axioms HoffmanDelsarte.schlafli_witness
#print axioms HoffmanDelsarte.schlafli_tightness_regularity
#print axioms HoffmanDelsarte.schlafliComp_hoffman_upper
#print axioms HoffmanDelsarte.schlafliComp_exact_upper
#print axioms HoffmanDelsarte.schlafliComp_witness

-- Non-SRG Cages: McGee 24 (Hoffman + Lovasz theta) and Tutte-Coxeter 30 (Poly-SOS + Bipartite)
#print axioms HoffmanDelsarte.mcgee_hoffman_upper
#print axioms HoffmanDelsarte.mcgee_lovasz_theta_upper
#print axioms HoffmanDelsarte.mcgee_witness
#print axioms HoffmanDelsarte.tutteCoxeter_hoffman_sos_upper
#print axioms HoffmanDelsarte.tutteCoxeter_bipartite_upper
#print axioms HoffmanDelsarte.tutteCoxeter_witness

-- Large SRGs: Hoffman-Singleton 50, Gewirtz 56, M22 77, Higman-Sims 100
#print axioms HoffmanDelsarte.hs50_hoffman_upper
#print axioms HoffmanDelsarte.hs50_witness
#print axioms HoffmanDelsarte.hs50_tightness_regularity
#print axioms HoffmanDelsarte.gewirtz_hoffman_upper
#print axioms HoffmanDelsarte.gewirtz_witness
#print axioms HoffmanDelsarte.gewirtz_tightness_regularity
#print axioms HoffmanDelsarte.m22_hoffman_upper
#print axioms HoffmanDelsarte.m22_witness
#print axioms HoffmanDelsarte.m22_tightness_regularity
#print axioms HoffmanDelsarte.higmanSims_hoffman_upper
#print axioms HoffmanDelsarte.higmanSims_exact_upper
#print axioms HoffmanDelsarte.higmanSims_witness
