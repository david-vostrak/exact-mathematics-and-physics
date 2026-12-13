/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
THEOREM 1: Universal Singleton Bound for all alphabet sizes q, block lengths n,
and minimum distances 1 <= d <= n, together with the MDS bijective-prefix theorem.
Choice-free, Init-only Lean 4.34.1.
-/

import CodingTheory.Basic

namespace CodingTheory

/-- Project a word of length `n` onto its first `k` coordinates (`k ≤ n`). -/
def takeWord {q : Nat} : (k : Nat) → {n : Nat} → k ≤ n → Word q n → Word q k
  | 0, _, _, _ => .nil
  | k + 1, _ + 1, h, .cons a u => .cons a (takeWord k (Nat.le_of_succ_le_succ h) u)

/-- Discarding the last `n - k` coordinates reduces Hamming distance by at most `n - k`. -/
theorem hammingDist_le_takeWord_add {q : Nat} :
    ∀ (k : Nat) {n : Nat} (h : k ≤ n) (u v : Word q n),
      Word.hammingDist u v ≤ Word.hammingDist (takeWord k h u) (takeWord k h v) + (n - k)
  | 0, n, _, u, v => by
    simp only [takeWord, Word.hammingDist, Nat.zero_add, Nat.sub_zero]
    exact Word.hammingDist_le_len u v
  | k + 1, n + 1, h, .cons a u, .cons b v => by
    simp only [takeWord, Word.hammingDist, Nat.succ_sub_succ_eq_sub]
    have htail := hammingDist_le_takeWord_add k (Nat.le_of_succ_le_succ h) u v
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left htail _

/-- Prefix projection of length `n - d + 1` is injective on any code of minimum distance `≥ d`. -/
theorem takeWord_injOn_of_minDist {q n d : Nat}
    (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {C : List (Word q n)} (hdist : Word.HasMinDist C d) :
    ∀ u ∈ C, ∀ v ∈ C,
      takeWord (n - d + 1) (by omega) u = takeWord (n - d + 1) (by omega) v → u = v := by
  intro u hu v hv htake
  by_cases huv : u = v
  · exact huv
  · have hmin : d ≤ Word.hammingDist u v := hdist u hu v hv huv
    have hproj := hammingDist_le_takeWord_add (n - d + 1) (by omega : n - d + 1 ≤ n) u v
    rw [htake, Word.hammingDist_self, Nat.zero_add] at hproj
    have hle : d ≤ n - (n - d + 1) := Nat.le_trans hmin hproj
    omega

/-- **THEOREM 1 — Universal Singleton Bound (all `q, n, d` with `1 ≤ d ≤ n`)**:
Any duplicate-free code `C ⊆ (Fin q)^n` with minimum Hamming distance at least `d`
satisfies `|C| ≤ q^(n - d + 1)`. -/
theorem singleton_bound_all_qnd {q n d : Nat}
    (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (C : List (Word q n)) (hnd : C.Nodup) (hdist : Word.HasMinDist C d) :
    C.length ≤ q ^ (n - d + 1) := by
  let f : Word q n → Word q (n - d + 1) := takeWord (n - d + 1) (by omega)
  have hmap_nd : (C.map f).Nodup :=
    nodup_map_of_injOn hnd (takeWord_injOn_of_minDist hd1 hdn hdist)
  have hsub : ∀ w, w ∈ C.map f → w ∈ Word.allWords q (n - d + 1) :=
    fun w _ => Word.allWords_mem w
  have hle := nodup_length_le_of_subset hmap_nd hsub
  rw [List.length_map, Word.allWords_length] at hle
  exact hle

/-- **MDS Characterization**: A code attaining Singleton equality `|C| = q^(n - d + 1)`
surjects bijectively onto every prefix of length `n - d + 1`. -/
theorem mds_prefix_surjective {q n d : Nat}
    (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (C : List (Word q n)) (hnd : C.Nodup) (hdist : Word.HasMinDist C d)
    (hmds : C.length = q ^ (n - d + 1)) :
    ∀ p : Word q (n - d + 1), ∃ c ∈ C, takeWord (n - d + 1) (by omega) c = p := by
  let f : Word q n → Word q (n - d + 1) := takeWord (n - d + 1) (by omega)
  have hmap_nd : (C.map f).Nodup :=
    nodup_map_of_injOn hnd (takeWord_injOn_of_minDist hd1 hdn hdist)
  have hsub : ∀ w, w ∈ C.map f → w ∈ Word.allWords q (n - d + 1) :=
    fun w _ => Word.allWords_mem w
  have hlen : (C.map f).length = (Word.allWords q (n - d + 1)).length := by
    rw [List.length_map, Word.allWords_length, hmds]
  have hperm : (C.map f).Perm (Word.allWords q (n - d + 1)) :=
    nodup_perm_of_subset_eq_length hmap_nd (Word.allWords_nodup q (n - d + 1)) hsub hlen
  intro p
  have hp : p ∈ C.map f := (perm_mem_iff hperm).mpr (Word.allWords_mem p)
  exact List.mem_map.mp hp

end CodingTheory
