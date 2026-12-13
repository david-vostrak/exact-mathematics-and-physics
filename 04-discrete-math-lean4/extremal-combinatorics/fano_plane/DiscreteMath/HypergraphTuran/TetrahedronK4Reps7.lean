-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.HypergraphTuran.TetrahedronK4Data

/-! # Kernel-Verified Representative Bounds Shard 7 (`840..963`) for `K_4^3` (`N = 6`) -/

namespace DiscreteMath.HypergraphTuran.K4Cert

private theorem chk_s7_0 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 840 10 = true := by decide
private theorem chk_s7_1 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 850 10 = true := by decide
private theorem chk_s7_2 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 860 10 = true := by decide
private theorem chk_s7_3 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 870 10 = true := by decide
private theorem chk_s7_4 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 880 10 = true := by decide
private theorem chk_s7_5 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 890 10 = true := by decide
private theorem chk_s7_6 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 900 10 = true := by decide
private theorem chk_s7_7 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 910 10 = true := by decide
private theorem chk_s7_8 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 920 10 = true := by decide
private theorem chk_s7_9 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 930 10 = true := by decide
private theorem chk_s7_10 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 940 10 = true := by decide
private theorem chk_s7_11 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 950 10 = true := by decide
private theorem chk_s7_12 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 960 4 = true := by decide

theorem hReps_shard_7 : ∀ j, 840 ≤ j → j < 964 → evalCert6Fast 10000 q4_0 q4_1 q4_3 q4_7 q2Tree (btreeGet 10 reps6Tree j) ≤ (40441780156 : Int) := by
  intro j hlo hhi
  by_cases h0 : j < 850
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 840 10 chk_s7_0 j (by omega) h0
  by_cases h1 : j < 860
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 850 10 chk_s7_1 j (by omega) h1
  by_cases h2 : j < 870
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 860 10 chk_s7_2 j (by omega) h2
  by_cases h3 : j < 880
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 870 10 chk_s7_3 j (by omega) h3
  by_cases h4 : j < 890
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 880 10 chk_s7_4 j (by omega) h4
  by_cases h5 : j < 900
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 890 10 chk_s7_5 j (by omega) h5
  by_cases h6 : j < 910
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 900 10 chk_s7_6 j (by omega) h6
  by_cases h7 : j < 920
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 910 10 chk_s7_7 j (by omega) h7
  by_cases h8 : j < 930
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 920 10 chk_s7_8 j (by omega) h8
  by_cases h9 : j < 940
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 930 10 chk_s7_9 j (by omega) h9
  by_cases h10 : j < 950
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 940 10 chk_s7_10 j (by omega) h10
  by_cases h11 : j < 960
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 950 10 chk_s7_11 j (by omega) h11
  exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 960 4 chk_s7_12 j (by omega) hhi

end DiscreteMath.HypergraphTuran.K4Cert
