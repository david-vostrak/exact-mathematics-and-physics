-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.HypergraphTuran.TetrahedronK4Data

/-! # Kernel-Verified Representative Bounds Shard 5 (`600..719`) for `K_4^3` (`N = 6`) -/

namespace DiscreteMath.HypergraphTuran.K4Cert

private theorem chk_s5_0 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 600 10 = true := by decide
private theorem chk_s5_1 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 610 10 = true := by decide
private theorem chk_s5_2 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 620 10 = true := by decide
private theorem chk_s5_3 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 630 10 = true := by decide
private theorem chk_s5_4 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 640 10 = true := by decide
private theorem chk_s5_5 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 650 10 = true := by decide
private theorem chk_s5_6 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 660 10 = true := by decide
private theorem chk_s5_7 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 670 10 = true := by decide
private theorem chk_s5_8 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 680 10 = true := by decide
private theorem chk_s5_9 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 690 10 = true := by decide
private theorem chk_s5_10 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 700 10 = true := by decide
private theorem chk_s5_11 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 710 10 = true := by decide

theorem hReps_shard_5 : ∀ j, 600 ≤ j → j < 720 → evalCert6Fast 10000 q4_0 q4_1 q4_3 q4_7 q2Tree (btreeGet 10 reps6Tree j) ≤ (40441780156 : Int) := by
  intro j hlo hhi
  by_cases h0 : j < 610
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 600 10 chk_s5_0 j (by omega) h0
  by_cases h1 : j < 620
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 610 10 chk_s5_1 j (by omega) h1
  by_cases h2 : j < 630
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 620 10 chk_s5_2 j (by omega) h2
  by_cases h3 : j < 640
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 630 10 chk_s5_3 j (by omega) h3
  by_cases h4 : j < 650
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 640 10 chk_s5_4 j (by omega) h4
  by_cases h5 : j < 660
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 650 10 chk_s5_5 j (by omega) h5
  by_cases h6 : j < 670
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 660 10 chk_s5_6 j (by omega) h6
  by_cases h7 : j < 680
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 670 10 chk_s5_7 j (by omega) h7
  by_cases h8 : j < 690
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 680 10 chk_s5_8 j (by omega) h8
  by_cases h9 : j < 700
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 690 10 chk_s5_9 j (by omega) h9
  by_cases h10 : j < 710
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 700 10 chk_s5_10 j (by omega) h10
  exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 710 10 chk_s5_11 j (by omega) hhi

end DiscreteMath.HypergraphTuran.K4Cert
