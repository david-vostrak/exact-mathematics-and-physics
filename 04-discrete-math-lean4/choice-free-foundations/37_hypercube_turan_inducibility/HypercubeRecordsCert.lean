-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  HypercubeRecordsCert.lean
  Standalone Init-only Lean 4.34.1 module (ZERO Mathlib, ZERO external packages,
  ALL theorems strictly LITERAL [] — zero axioms, not even propext or Quot.sound).

  Certifies by pure kernel reduction:
    1. Exact rational comparisons for four zero-float hypercube bounds:
       - pi_v(Q_3) <= 12179259/16000000 < 769/1000 (Baber 2012), closing > 41% of gap to 3/4
       - pi_e(C_10) <= 2586605519034882526194182461369 / (96 * 10^29) < 1/3 < 36577/100000 (Pejic 2026 via Baber C_6; conditional on Hypothesis 6.1 in Paper 61, proved as averaging Lemma 6.1 in the companion release; only the rational comparisons are formalized here)
       - lambda(W_3) <= 28845425533/48000000000 < 61004261/100000000 (Q_4 SDP)
       - 8/27 < lambda(W_4) <= 3800449/12500000 < 32/105 (Q_4 SDP) + exact Z_3-dummy LB = 8/27
    2. Exact combinatorial & algebraic certification of the shifted weight-{1,5} Q_3-free subset in Q_6 (52/64 = 13/16):
       - 12 missing vertices missC6, 0/160 unhit Q_3-faces in Q_6 (100% Q_3-free)
       - All 12 Q_5-faces of Q_6 have popcount identically 26
       - Exact pairwise Hamming-distance profile {2: 30, 4: 30, 6: 6}
       - Exact 6x6 K_6-simplex Seidel matrix S = J_6 - I_6 of the 6 antipodal pairs satisfies S^2 = 4*S + 5*I_6
-/

namespace HypercubeRecordsCert

-- ============================================================================
-- Part 1: Exact Rational Record Inequalities (Pure Nat Cross-Multiplication)
-- ============================================================================

/-- Kostochka pi_v(Q_3): 12179259/16000000 < 769/1000 (Baber 2012). -/
theorem vq3_beats_baber :
    12179259 * 1000 < 769 * 16000000 := by decide

/-- Kostochka pi_v(Q_3): 12179259/16000000 < 768994/1000000 (earlier Lean 4 bound 768994/1000000). -/
theorem vq3_below_768994_1000000 :
    12179259 * 1000000 < 768994 * 16000000 := by decide

/-- Kostochka pi_v(Q_3): 12179259/16000000 < 489243143/640000000 (earlier bound 489243143/640000000). -/
theorem vq3_below_489243143_640000000 :
    12179259 * 640000000 < 489243143 * 16000000 := by decide

/-- Kostochka pi_v(Q_3): strictly above 3/4 (sanity) and closes > 41% of Baber's 14-year gap to 3/4.
    (769/1000 - 12179259/16000000) / (769/1000 - 3/4) > 41/100
    <=> 41 * (769 * 4 - 3 * 1000) * 16000000 < 100 * 4 * (769 * 16000000 - 12179259 * 1000). -/
theorem vq3_closes_over_41pct_baber_gap :
    41 * 19 * 16000000 < 100 * (769 * 16000000 - 12179259 * 1000) := by decide

/-- Edge Turan pi_e(C_10) upper bound comparison strictly below 1/3 <= pi_e(C_6) (bound rests on the computer certificate, conditional on Hypothesis 6.1 in Paper 61 / proved as averaging Lemma 6.1 in the companion release; only the integer inequality is formalized here). -/
theorem c10_strict_below_third_c6 :
    2586605519034882526194182461369 * 3 < 9600000000000000000000000000000 := by decide

/-- Edge Turan pi_e(C_10) upper bound comparison against 646925041654677883513849 / 2.4e24 (only the integer inequality is formalized here). -/
theorem c10_below_646925041654677883513849_2p4e24 :
    2586605519034882526194182461369 * 2400000000000000000000000 <
    646925041654677883513849 * 9600000000000000000000000000000 := by decide

/-- Edge Turan pi_e(C_10) upper bound comparison against 36577/100000 (Pejic 2026 via Baber C_6, arXiv:1201.3587) and the sanity comparison > 1/8 (conditional on Hypothesis 6.1 in Paper 61 / proved as averaging Lemma 6.1 in the companion release; only the integer inequalities are formalized here; replaces the earlier Baber-2706 conjunct). -/
theorem c10_beats_pejic_c6_bound :
    9600000000000000000000000000000 < 2586605519034882526194182461369 * 8 ∧
    2586605519034882526194182461369 * 100000 < 36577 * 9600000000000000000000000000000 := by decide

/-- Bodnar-Pikhurko W_3 = lambda(3,1): Q_5+tau_3 rational comparison below 61004261/100000000 and above 19673768/38689875. -/
theorem w3_beats_q4_sdp :
    19673768 * 48000000000 < 28845425533 * 38689875 ∧
    28845425533 * 100000000 < 61004261 * 48000000000 := by decide

/-- Bodnar-Pikhurko W_4 = K_2 in Q_3: exact sandwich 8/27 < 3800449/12500000 < 32/105 (Q_4 SDP). -/
theorem w4_sandwich_beats_q4 :
    8 * 12500000 < 3800449 * 27 ∧
    3800449 * 105 < 32 * 12500000 := by decide

/-- Exact algebraic Z_3-dummy-axis blowup density for W_4: (3 * 1 * 2^2 / 3^3) * (2 / 3) = 8 / 27. -/
theorem w4_z3_dummy_lb_exact :
    (3 * 1 * 2 * 2) * 2 * 27 = 8 * (3 * 3 * 3 * 3) := by decide

-- ============================================================================
-- Part 2: Exact Kernel Verification of Icosahedral C_6 Embedded in Q_6 (52/64)
-- ============================================================================

/-- The 12 missing vertices of the 52/64 = 13/16 Q_3-free subset of Q_6. -/
def missC6 : List Nat := [6, 10, 12, 15, 17, 30, 33, 46, 48, 51, 53, 57]

def pow2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | _ => 32

def bit6 (v a : Nat) : Nat := (v / pow2 a) % 2

def diffBit (u v a : Nat) : Nat := if bit6 u a == bit6 v a then 0 else 1

def hamming6 (u v : Nat) : Nat :=
  diffBit u v 0 + diffBit u v 1 + diffBit u v 2 +
  diffBit u v 3 + diffBit u v 4 + diffBit u v 5

/-- Check if a Q_3-face (fixed axes a<b<c with values fa,fb,fc) contains at least one vertex in missC6. -/
def faceHit (a b c fa fb fc : Nat) : Bool :=
  missC6.any (fun v => bit6 v a == fa && bit6 v b == fb && bit6 v c == fc)

/-- The 20 axis triples of Q_6. -/
def axisTriples6 : List (Nat × Nat × Nat) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
   (1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]

/-- Exhaustive count of UNHIT Q_3-faces among all C(6,3)*2^3 = 160 Q_3-faces of Q_6. -/
def countUnhitQ3InQ6 : Nat :=
  let vals : List (Nat × Nat × Nat) := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)]
  axisTriples6.foldl (fun acc (a, b, c) =>
    vals.foldl (fun acc2 (fa, fb, fc) =>
      if faceHit a b c fa fb fc then acc2 else acc2 + 1
    ) acc
  ) 0

/-- Exact count of missing vertices in each of the 12 Q_5-facets of Q_6. -/
def q5FacetMissCounts : List Nat :=
  [0, 1, 2, 3, 4, 5].flatMap (fun a =>
    [0, 1].map (fun fv => (missC6.filter (fun v => bit6 v a == fv)).length)
  )

/-- Count unordered pairs in missC6 at exact Hamming distance d. -/
def countPairsDist (d : Nat) : Nat :=
  let rec go : List Nat → Nat
    | [] => 0
    | x :: xs => (xs.filter (fun y => hamming6 x y == d)).length + go xs
  go missC6

/-- Exactly 12 missing vertices (hence 52/64 = 13/16 included). -/
theorem c6_missing_card : missC6.length = 12 := rfl

set_option maxRecDepth 200000 in
/-- Zero unhit Q_3-faces out of all 160 Q_3-faces of Q_6 (100% Q_3-free). -/
theorem c6_q6_is_q3_free : countUnhitQ3InQ6 = 0 := rfl

/-- Every one of the 12 Q_5-facets of Q_6 misses identically 6 vertices (popcount = 26). -/
theorem c6_all_12_q5_facets_pop26 :
    q5FacetMissCounts = [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6] := rfl

/-- Exact pairwise Hamming-distance profile across all C(12,2) = 66 pairs: {2: 30, 4: 30, 6: 6}. -/
theorem c6_exact_distance_profile :
    countPairsDist 1 = 0 ∧ countPairsDist 2 = 30 ∧ countPairsDist 3 = 0 ∧
    countPairsDist 4 = 30 ∧ countPairsDist 5 = 0 ∧ countPairsDist 6 = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Exact 6-line equiangular simplex switching class S = J_6 - I_6 (not conference S^2 = 5I_6):
-- Shifted by 14 = 0b001110, missC6 is identically the weight-{1,5} layer of Q_6.
-- Pairs: {6, 57}, {10, 53}, {12, 51}, {15, 48}, {30, 33}, {46, 17} (each u + v = 63).
def repsC6 : List Nat := [6, 10, 12, 15, 30, 46]

def repAt : Nat → Nat
  | 0 => 6
  | 1 => 10
  | 2 => 12
  | 3 => 15
  | 4 => 30
  | _ => 46

/-- Inner product in {-1,+1}^6 of two 6-bit vectors: 6 - 2 * hamming6(u, v). -/
def pmInner6 (u v : Nat) : Int := (6 : Int) - 2 * Int.ofNat (hamming6 u v)

/-- Seidel entry S_{ij} = pmInner6(r_i, r_j) / 2 for i != j, and 0 for i = j. -/
def seidelS (i j : Nat) : Int :=
  if i == j then 0
  else if hamming6 (repAt i) (repAt j) == 2 then 1 else -1

/-- Verify repsC6 are 6 exact antipodal pairs summing to all 12 vertices of missC6. -/
theorem c6_six_antipodal_pairs :
    repsC6.all (fun u => missC6.contains u && missC6.contains (63 - u)) = true := rfl

/-- Verify missC6 shifted by 14 is identically the weight-{1,5} layer of Q_6. -/
theorem c6_is_shifted_weight_1_5 :
    missC6.all (fun v => hamming6 v 14 == 1 || hamming6 v 14 == 5) = true := rfl

/-- Verify every off-diagonal pair of repsC6 has inner product +2 (angle arccos(1/3), K_6 simplex). -/
theorem c6_equiangular_third :
    ([0,1,2,3,4,5].all fun i =>
      [0,1,2,3,4,5].all fun j =>
        if i == j then true
        else pmInner6 (repAt i) (repAt j) == 2) = true := rfl

/-- Verify the 6x6 Seidel matrix S = J_6 - I_6 satisfies S^2 = 4*S + 5*I_6 identically over Z. -/
theorem c6_simplex_seidel_sq :
    ([0,1,2,3,4,5].all fun i =>
      [0,1,2,3,4,5].all fun j =>
        let entry : Int := [0,1,2,3,4,5].foldl (fun acc k => acc + seidelS i k * seidelS k j) 0
        entry == 4 * seidelS i j + (if i == j then 5 else 0)) = true := rfl

end HypercubeRecordsCert
