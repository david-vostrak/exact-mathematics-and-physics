-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.HypergraphTuran.TetrahedronK4Data

/-! # Kernel-Verified Representative Bounds Shard 6 (`720..839`) for `K_4^3` (`N = 6`) -/

namespace DiscreteMath.HypergraphTuran.K4Cert

private theorem chk_s6_0 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 720 10 = true := by decide
private theorem chk_s6_1 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 730 10 = true := by decide
private theorem chk_s6_2 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 740 10 = true := by decide
private theorem chk_s6_3 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 750 10 = true := by decide
private theorem chk_s6_4 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 760 10 = true := by decide
private theorem chk_s6_5 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 770 10 = true := by decide
private theorem chk_s6_6 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 780 10 = true := by decide
private theorem chk_s6_7 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 790 10 = true := by decide
private theorem chk_s6_8 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 800 10 = true := by decide
private theorem chk_s6_9 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 810 10 = true := by decide
private theorem chk_s6_10 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 820 10 = true := by decide
private theorem chk_s6_11 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 830 10 = true := by decide

theorem hReps_shard_6 : ∀ j, 720 ≤ j → j < 840 → evalCert6Fast 10000 q4_0 q4_1 q4_3 q4_7 q2Tree (btreeGet 10 reps6Tree j) ≤ (40441780156 : Int) := by
  intro j hlo hhi
  by_cases h0 : j < 730
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 720 10 chk_s6_0 j (by omega) h0
  by_cases h1 : j < 740
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 730 10 chk_s6_1 j (by omega) h1
  by_cases h2 : j < 750
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 740 10 chk_s6_2 j (by omega) h2
  by_cases h3 : j < 760
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 750 10 chk_s6_3 j (by omega) h3
  by_cases h4 : j < 770
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 760 10 chk_s6_4 j (by omega) h4
  by_cases h5 : j < 780
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 770 10 chk_s6_5 j (by omega) h5
  by_cases h6 : j < 790
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 780 10 chk_s6_6 j (by omega) h6
  by_cases h7 : j < 800
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 790 10 chk_s6_7 j (by omega) h7
  by_cases h8 : j < 810
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 800 10 chk_s6_8 j (by omega) h8
  by_cases h9 : j < 820
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 810 10 chk_s6_9 j (by omega) h9
  by_cases h10 : j < 830
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 820 10 chk_s6_10 j (by omega) h10
  exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 830 10 chk_s6_11 j (by omega) hhi

end DiscreteMath.HypergraphTuran.K4Cert
