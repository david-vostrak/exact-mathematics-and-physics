-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.HypergraphTuran.TetrahedronK4Data

/-!
# Kernel-Verified Rank-106 PSD Matrix Factorizations for `K_4^3` (`N = 6`)
-/

namespace DiscreteMath.HypergraphTuran.K4Cert

private theorem chk_q4_0_0 : checkSymMatRows 6 q4_0 (q4BlockFromW w4_0) 0 16 = true := by decide
private theorem chk_q4_0_1 : checkSymMatRows 6 q4_0 (q4BlockFromW w4_0) 16 16 = true := by decide
private theorem chk_q4_0_2 : checkSymMatRows 6 q4_0 (q4BlockFromW w4_0) 32 16 = true := by decide
private theorem chk_q4_0_3 : checkSymMatRows 6 q4_0 (q4BlockFromW w4_0) 48 16 = true := by decide

theorem hq4_0 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q4_0 r c = q4BlockFromW w4_0 r c := by
  intro r c hr hc
  by_cases h0 : r < 16
  · exact checkSymMatRows_sound 6 q4_0 (q4BlockFromW w4_0) 0 16 chk_q4_0_0 r c (by omega) h0 hc
  by_cases h1 : r < 32
  · exact checkSymMatRows_sound 6 q4_0 (q4BlockFromW w4_0) 16 16 chk_q4_0_1 r c (by omega) h1 hc
  by_cases h2 : r < 48
  · exact checkSymMatRows_sound 6 q4_0 (q4BlockFromW w4_0) 32 16 chk_q4_0_2 r c (by omega) h2 hc
  exact checkSymMatRows_sound 6 q4_0 (q4BlockFromW w4_0) 48 16 chk_q4_0_3 r c (by omega) hr hc

private theorem chk_q4_1_0 : checkSymMatRows 6 q4_1 (q4BlockFromW w4_1) 0 8 = true := by decide
private theorem chk_q4_1_1 : checkSymMatRows 6 q4_1 (q4BlockFromW w4_1) 8 8 = true := by decide
private theorem chk_q4_1_2 : checkSymMatRows 6 q4_1 (q4BlockFromW w4_1) 16 8 = true := by decide
private theorem chk_q4_1_3 : checkSymMatRows 6 q4_1 (q4BlockFromW w4_1) 24 8 = true := by decide
private theorem chk_q4_1_4 : checkSymMatRows 6 q4_1 (q4BlockFromW w4_1) 32 8 = true := by decide
private theorem chk_q4_1_5 : checkSymMatRows 6 q4_1 (q4BlockFromW w4_1) 40 8 = true := by decide
private theorem chk_q4_1_6 : checkSymMatRows 6 q4_1 (q4BlockFromW w4_1) 48 8 = true := by decide
private theorem chk_q4_1_7 : checkSymMatRows 6 q4_1 (q4BlockFromW w4_1) 56 8 = true := by decide

theorem hq4_1 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q4_1 r c = q4BlockFromW w4_1 r c := by
  intro r c hr hc
  by_cases h0 : r < 8
  · exact checkSymMatRows_sound 6 q4_1 (q4BlockFromW w4_1) 0 8 chk_q4_1_0 r c (by omega) h0 hc
  by_cases h1 : r < 16
  · exact checkSymMatRows_sound 6 q4_1 (q4BlockFromW w4_1) 8 8 chk_q4_1_1 r c (by omega) h1 hc
  by_cases h2 : r < 24
  · exact checkSymMatRows_sound 6 q4_1 (q4BlockFromW w4_1) 16 8 chk_q4_1_2 r c (by omega) h2 hc
  by_cases h3 : r < 32
  · exact checkSymMatRows_sound 6 q4_1 (q4BlockFromW w4_1) 24 8 chk_q4_1_3 r c (by omega) h3 hc
  by_cases h4 : r < 40
  · exact checkSymMatRows_sound 6 q4_1 (q4BlockFromW w4_1) 32 8 chk_q4_1_4 r c (by omega) h4 hc
  by_cases h5 : r < 48
  · exact checkSymMatRows_sound 6 q4_1 (q4BlockFromW w4_1) 40 8 chk_q4_1_5 r c (by omega) h5 hc
  by_cases h6 : r < 56
  · exact checkSymMatRows_sound 6 q4_1 (q4BlockFromW w4_1) 48 8 chk_q4_1_6 r c (by omega) h6 hc
  exact checkSymMatRows_sound 6 q4_1 (q4BlockFromW w4_1) 56 8 chk_q4_1_7 r c (by omega) hr hc

private theorem chk_q4_3_0 : checkSymMatRows 6 q4_3 (q4BlockFromW w4_3) 0 16 = true := by decide
private theorem chk_q4_3_1 : checkSymMatRows 6 q4_3 (q4BlockFromW w4_3) 16 16 = true := by decide
private theorem chk_q4_3_2 : checkSymMatRows 6 q4_3 (q4BlockFromW w4_3) 32 16 = true := by decide
private theorem chk_q4_3_3 : checkSymMatRows 6 q4_3 (q4BlockFromW w4_3) 48 16 = true := by decide

theorem hq4_3 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q4_3 r c = q4BlockFromW w4_3 r c := by
  intro r c hr hc
  by_cases h0 : r < 16
  · exact checkSymMatRows_sound 6 q4_3 (q4BlockFromW w4_3) 0 16 chk_q4_3_0 r c (by omega) h0 hc
  by_cases h1 : r < 32
  · exact checkSymMatRows_sound 6 q4_3 (q4BlockFromW w4_3) 16 16 chk_q4_3_1 r c (by omega) h1 hc
  by_cases h2 : r < 48
  · exact checkSymMatRows_sound 6 q4_3 (q4BlockFromW w4_3) 32 16 chk_q4_3_2 r c (by omega) h2 hc
  exact checkSymMatRows_sound 6 q4_3 (q4BlockFromW w4_3) 48 16 chk_q4_3_3 r c (by omega) hr hc

private theorem chk_q4_7_0 : checkSymMatRows 6 q4_7 (q4BlockFromW w4_7) 0 16 = true := by decide
private theorem chk_q4_7_1 : checkSymMatRows 6 q4_7 (q4BlockFromW w4_7) 16 16 = true := by decide
private theorem chk_q4_7_2 : checkSymMatRows 6 q4_7 (q4BlockFromW w4_7) 32 16 = true := by decide
private theorem chk_q4_7_3 : checkSymMatRows 6 q4_7 (q4BlockFromW w4_7) 48 16 = true := by decide

theorem hq4_7 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q4_7 r c = q4BlockFromW w4_7 r c := by
  intro r c hr hc
  by_cases h0 : r < 16
  · exact checkSymMatRows_sound 6 q4_7 (q4BlockFromW w4_7) 0 16 chk_q4_7_0 r c (by omega) h0 hc
  by_cases h1 : r < 32
  · exact checkSymMatRows_sound 6 q4_7 (q4BlockFromW w4_7) 16 16 chk_q4_7_1 r c (by omega) h1 hc
  by_cases h2 : r < 48
  · exact checkSymMatRows_sound 6 q4_7 (q4BlockFromW w4_7) 32 16 chk_q4_7_2 r c (by omega) h2 hc
  exact checkSymMatRows_sound 6 q4_7 (q4BlockFromW w4_7) 48 16 chk_q4_7_3 r c (by omega) hr hc

private theorem chk_q2 : checkSymMatRows 4 q2Tree (q2FromW w2List) 0 16 = true := by decide

theorem hq2 : ∀ r c, r < 16 → c < 16 → btreeMatGet 4 q2Tree r c = q2FromW w2List r c := by
  intro r c hr hc; exact checkSymMatRows_sound 4 q2Tree (q2FromW w2List) 0 16 chk_q2 r c (Nat.zero_le _) hr hc

end DiscreteMath.HypergraphTuran.K4Cert
