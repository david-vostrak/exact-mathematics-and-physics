-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.HypergraphTuran.TetrahedronK4Data

/-! # Kernel-Verified Representative Bounds Shard 3 (`360..479`) for `K_4^3` (`N = 6`) -/

namespace DiscreteMath.HypergraphTuran.K4Cert

private theorem chk_s3_0 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 360 10 = true := by decide
private theorem chk_s3_1 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 370 10 = true := by decide
private theorem chk_s3_2 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 380 10 = true := by decide
private theorem chk_s3_3 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 390 10 = true := by decide
private theorem chk_s3_4 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 400 10 = true := by decide
private theorem chk_s3_5 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 410 10 = true := by decide
private theorem chk_s3_6 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 420 10 = true := by decide
private theorem chk_s3_7 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 430 10 = true := by decide
private theorem chk_s3_8 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 440 10 = true := by decide
private theorem chk_s3_9 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 450 10 = true := by decide
private theorem chk_s3_10 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 460 10 = true := by decide
private theorem chk_s3_11 : checkRepsRange 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 470 10 = true := by decide

theorem hReps_shard_3 : ∀ j, 360 ≤ j → j < 480 → evalCert6Fast 10000 q4_0 q4_1 q4_3 q4_7 q2Tree (btreeGet 10 reps6Tree j) ≤ (40441780156 : Int) := by
  intro j hlo hhi
  by_cases h0 : j < 370
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 360 10 chk_s3_0 j (by omega) h0
  by_cases h1 : j < 380
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 370 10 chk_s3_1 j (by omega) h1
  by_cases h2 : j < 390
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 380 10 chk_s3_2 j (by omega) h2
  by_cases h3 : j < 400
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 390 10 chk_s3_3 j (by omega) h3
  by_cases h4 : j < 410
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 400 10 chk_s3_4 j (by omega) h4
  by_cases h5 : j < 420
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 410 10 chk_s3_5 j (by omega) h5
  by_cases h6 : j < 430
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 420 10 chk_s3_6 j (by omega) h6
  by_cases h7 : j < 440
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 430 10 chk_s3_7 j (by omega) h7
  by_cases h8 : j < 450
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 440 10 chk_s3_8 j (by omega) h8
  by_cases h9 : j < 460
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 450 10 chk_s3_9 j (by omega) h9
  by_cases h10 : j < 470
  · exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 460 10 chk_s3_10 j (by omega) h10
  exact checkRepsRange_sound 10000 q4_0 q4_1 q4_3 q4_7 q2Tree 40441780156 10 reps6Tree 470 10 chk_s3_11 j (by omega) hhi

end DiscreteMath.HypergraphTuran.K4Cert
