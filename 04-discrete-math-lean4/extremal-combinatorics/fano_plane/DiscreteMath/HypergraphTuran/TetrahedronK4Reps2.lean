-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.HypergraphTuran.TetrahedronK4Data

/-! # Kernel-Verified Representative Bounds Shard 2 (`240..359`) for `K_4^3` (`N = 6`) -/

namespace DiscreteMath.HypergraphTuran.K4Cert

private theorem chk_s2_0 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 240 10 = true := by decide
private theorem chk_s2_1 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 250 10 = true := by decide
private theorem chk_s2_2 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 260 10 = true := by decide
private theorem chk_s2_3 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 270 10 = true := by decide
private theorem chk_s2_4 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 280 10 = true := by decide
private theorem chk_s2_5 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 290 10 = true := by decide
private theorem chk_s2_6 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 300 10 = true := by decide
private theorem chk_s2_7 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 310 10 = true := by decide
private theorem chk_s2_8 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 320 10 = true := by decide
private theorem chk_s2_9 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 330 10 = true := by decide
private theorem chk_s2_10 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 340 10 = true := by decide
private theorem chk_s2_11 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 350 10 = true := by decide

theorem hReps_shard_2 : ∀ j, 240 ≤ j → j < 360 → evalCert6Fast 10000 q4_0 q4_1 q4_3 q4_7 q2Tree (btreeGet 10 reps6Tree j) ≤ (40441780156 : Int) := by
  intro j hlo hhi
  by_cases h0 : j < 250
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 240 10 chk_s2_0 j (by omega) h0
  by_cases h1 : j < 260
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 250 10 chk_s2_1 j (by omega) h1
  by_cases h2 : j < 270
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 260 10 chk_s2_2 j (by omega) h2
  by_cases h3 : j < 280
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 270 10 chk_s2_3 j (by omega) h3
  by_cases h4 : j < 290
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 280 10 chk_s2_4 j (by omega) h4
  by_cases h5 : j < 300
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 290 10 chk_s2_5 j (by omega) h5
  by_cases h6 : j < 310
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 300 10 chk_s2_6 j (by omega) h6
  by_cases h7 : j < 320
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 310 10 chk_s2_7 j (by omega) h7
  by_cases h8 : j < 330
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 320 10 chk_s2_8 j (by omega) h8
  by_cases h9 : j < 340
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 330 10 chk_s2_9 j (by omega) h9
  by_cases h10 : j < 350
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 340 10 chk_s2_10 j (by omega) h10
  exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 350 10 chk_s2_11 j (by omega) hhi

end DiscreteMath.HypergraphTuran.K4Cert
