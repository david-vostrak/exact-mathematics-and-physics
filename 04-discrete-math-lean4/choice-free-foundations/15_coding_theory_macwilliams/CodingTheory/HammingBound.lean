/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
THEOREM 2: Universal Hamming Sphere-Packing Bound for all q >= 1, n, d, t
with exact Hamming ball volume formula V_q(n, t) = sum_{i=0}^t C(n, i) (q - 1)^i
and Perfect Code space-partition theorem.
Choice-free, Init-only Lean 4.34.1.
-/

import CodingTheory.Basic

namespace CodingTheory

/-- The closed Hamming ball of radius `t` centered at `w` inside `(Fin q)^n`. -/
def hammingBall {q n : Nat} (w : Word q n) (t : Nat) : List (Word q n) :=
  (Word.allWords q n).filter (fun u => decide (Word.hammingDist w u ≤ t))

theorem mem_hammingBall {q n : Nat} {w u : Word q n} {t : Nat} :
    u ∈ hammingBall w t ↔ Word.hammingDist w u ≤ t := by
  simp only [hammingBall, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨Word.allWords_mem u, h⟩⟩

theorem hammingBall_nodup {q n : Nat} (w : Word q n) (t : Nat) :
    (hammingBall w t).Nodup :=
  (Word.allWords_nodup q n).filter _

private theorem length_filter_flatMap {α : Type u} {β : Type v}
    (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map (fun x => ((f x).filter p).length)).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih,
        List.map_cons, List.sum_cons]

private theorem length_filter_map {α : Type u} {β : Type v}
    (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter (fun x => p (f x))).length := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

private theorem length_filter_false {α : Type u} (l : List α) :
    (l.filter (fun _ => false)).length = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => exact ih

private theorem sum_map_ite_eq_nodup {α : Type u} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) {a : α} (ha : a ∈ l) (A B : Nat) :
    (l.map (fun x => if x = a then A else B)).sum = A + (l.length - 1) * B := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have ⟨hx_not_in, hxs_nd⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      have hrest : (xs.map (fun y => if y = x then A else B)).sum = (xs.map (fun _ => B)).sum := by
        refine sum_map_congr ?_
        intro y hy
        have hne : y ≠ x := fun h => hx_not_in (h ▸ hy)
        simp [hne]
      rw [hrest, sum_map_const_nat]
    · simp only [hxa, ↓reduceIte]
      cases ha with
      | head => exact absurd rfl hxa
      | tail _ hmem =>
        have hih := ih hxs_nd hmem
        rw [hih]
        have hpos : 1 ≤ xs.length := by
          cases xs with
          | nil => cases hmem
          | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hsplit : xs.length * B = B + (xs.length - 1) * B := by
          conv => lhs; rw [← Nat.sub_add_cancel hpos]
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [hsplit, Nat.add_left_comm]

/-- **Exact Hamming Ball Cardinality Theorem**:
For every alphabet size `q ≥ 1`, block length `n`, radius `t`, and center `w ∈ (Fin q)^n`,
the Hamming ball `hammingBall w t` has exact cardinality `ballVolume q n t`. -/
theorem hammingBall_length {q : Nat} (hq : 1 ≤ q) :
    ∀ {n : Nat} (w : Word q n) (t : Nat), (hammingBall w t).length = ballVolume q n t
  | 0, .nil, t => by
    simp only [hammingBall, Word.allWords, Word.hammingDist, Nat.zero_le,
               decide_true, List.filter_cons, List.filter_nil, ↓reduceIte,
               List.length_cons, List.length_nil, ballVolume_zero_len]
  | n + 1, .cons a w', t => by
    simp only [hammingBall, Word.allWords]
    rw [length_filter_flatMap]
    cases t with
    | zero =>
      have hmap :
          ((List.finRange q).map (fun b =>
            (((Word.allWords q n).map (Word.cons b)).filter
              (fun u => decide (Word.hammingDist (.cons a w') u ≤ 0))).length)).sum =
          ((List.finRange q).map (fun b => if b = a then ballVolume q n 0 else 0)).sum := by
        refine sum_map_congr ?_
        intro b _
        rw [length_filter_map]
        by_cases hba : b = a
        · subst hba
          simp only [↓reduceIte, Word.hammingDist, Nat.zero_add]
          exact hammingBall_length hq w' 0
        · have hab : a ≠ b := fun h => hba h.symm
          simp only [hba, ↓reduceIte, Word.hammingDist, hab]
          have hfalse : (fun x : Word q n => decide (1 + Word.hammingDist w' x ≤ 0)) =
              (fun _ => false) := by
            funext x
            have hnot : ¬ (1 + Word.hammingDist w' x ≤ 0) := by omega
            exact decide_eq_false hnot
          rw [hfalse, length_filter_false]
      rw [hmap, sum_map_ite_eq_nodup (finRange_nodup q) (finRange_mem a),
          Nat.mul_zero, Nat.add_zero, ballVolume_zero_radius, ballVolume_zero_radius]
    | succ t' =>
      have hmap :
          ((List.finRange q).map (fun b =>
            (((Word.allWords q n).map (Word.cons b)).filter
              (fun u => decide (Word.hammingDist (.cons a w') u ≤ t' + 1))).length)).sum =
          ((List.finRange q).map (fun b =>
            if b = a then ballVolume q n (t' + 1) else ballVolume q n t')).sum := by
        refine sum_map_congr ?_
        intro b _
        rw [length_filter_map]
        by_cases hba : b = a
        · subst hba
          simp only [↓reduceIte, Word.hammingDist, Nat.zero_add]
          exact hammingBall_length hq w' (t' + 1)
        · have hab : a ≠ b := fun h => hba h.symm
          simp only [hba, ↓reduceIte]
          have hpred :
              (fun x : Word q n => decide (Word.hammingDist (.cons a w') (.cons b x) ≤ t' + 1)) =
              (fun x : Word q n => decide (Word.hammingDist w' x ≤ t')) := by
            funext x
            simp only [Word.hammingDist, hab, ↓reduceIte]
            by_cases hle : Word.hammingDist w' x ≤ t'
            · have hle' : 1 + Word.hammingDist w' x ≤ t' + 1 := by omega
              simp [hle, hle']
            · have hle' : ¬ (1 + Word.hammingDist w' x ≤ t' + 1) := by omega
              simp [hle, hle']
          rw [hpred]
          exact hammingBall_length hq w' t'
      rw [hmap, sum_map_ite_eq_nodup (finRange_nodup q) (finRange_mem a),
          finRange_length, ballVolume_succ_succ]

/-- Hamming balls of radius `t` around distinct codewords at distance `≥ d ≥ 2t + 1` are disjoint. -/
theorem hammingBall_disjoint {q n d t : Nat}
    (ht : 2 * t + 1 ≤ d) {u v : Word q n} (huv : d ≤ Word.hammingDist u v) :
    ∀ z : Word q n, z ∈ hammingBall u t → z ∉ hammingBall v t := by
  intro z hzu hzv
  rw [mem_hammingBall] at hzu hzv
  have hzv' : Word.hammingDist z v ≤ t := by
    rw [Word.hammingDist_symm]; exact hzv
  have htri := Word.hammingDist_triangle u z v
  omega

/-- **THEOREM 2 — Universal Hamming Sphere-Packing Bound (all `q ≥ 1, n, d, t` with `2t + 1 ≤ d`)**:
Any duplicate-free code `C ⊆ (Fin q)^n` with minimum distance `≥ d ≥ 2t + 1` satisfies
`|C| * V_q(n, t) ≤ q^n`. -/
theorem hamming_sphere_packing_bound_all_qnd {q n d t : Nat}
    (hq : 1 ≤ q) (ht : 2 * t + 1 ≤ d)
    (C : List (Word q n)) (hnd : C.Nodup) (hdist : Word.HasMinDist C d) :
    C.length * ballVolume q n t ≤ q ^ n := by
  have hflat_nd : (C.flatMap (fun w => hammingBall w t)).Nodup := by
    refine nodup_flatMap hnd (fun w _ => hammingBall_nodup w t) ?_
    intro u hu v hv huv z hzu hzv
    exact hammingBall_disjoint ht (hdist u hu v hv huv) z hzu hzv
  have hsub : ∀ z, z ∈ C.flatMap (fun w => hammingBall w t) → z ∈ Word.allWords q n :=
    fun z _ => Word.allWords_mem z
  have hle := nodup_length_le_of_subset hflat_nd hsub
  rw [length_flatMap_const (k := ballVolume q n t) (fun w _ => hammingBall_length hq w t),
      Word.allWords_length] at hle
  exact hle

/-- Canonical Hamming Sphere-Packing Bound at packing radius `t = (d - 1) / 2` for all `q ≥ 1, d ≥ 1`. -/
theorem hamming_sphere_packing_bound_radius {q n d : Nat}
    (hq : 1 ≤ q) (hd : 1 ≤ d)
    (C : List (Word q n)) (hnd : C.Nodup) (hdist : Word.HasMinDist C d) :
    C.length * ballVolume q n ((d - 1) / 2) ≤ q ^ n :=
  hamming_sphere_packing_bound_all_qnd hq (by omega) C hnd hdist

/-- **Perfect Code Space-Partition Theorem**:
If a code achieves exact Hamming sphere-packing equality `|C| * V_q(n, t) = q^n` with `2t + 1 ≤ d`,
then every word `z ∈ (Fin q)^n` lies in a unique radius-`t` ball centered in `C`. -/
theorem perfect_code_unique_decoding {q n d t : Nat}
    (hq : 1 ≤ q) (ht : 2 * t + 1 ≤ d)
    (C : List (Word q n)) (hnd : C.Nodup) (hdist : Word.HasMinDist C d)
    (hperf : C.length * ballVolume q n t = q ^ n) :
    ∀ z : Word q n,
      (∃ w ∈ C, Word.hammingDist w z ≤ t) ∧
      (∀ w1 ∈ C, ∀ w2 ∈ C, Word.hammingDist w1 z ≤ t → Word.hammingDist w2 z ≤ t → w1 = w2) := by
  have hflat_nd : (C.flatMap (fun w => hammingBall w t)).Nodup := by
    refine nodup_flatMap hnd (fun w _ => hammingBall_nodup w t) ?_
    intro u hu v hv huv z hzu hzv
    exact hammingBall_disjoint ht (hdist u hu v hv huv) z hzu hzv
  have hsub : ∀ z, z ∈ C.flatMap (fun w => hammingBall w t) → z ∈ Word.allWords q n :=
    fun z _ => Word.allWords_mem z
  have hlen : (C.flatMap (fun w => hammingBall w t)).length = (Word.allWords q n).length := by
    rw [length_flatMap_const (k := ballVolume q n t) (fun w _ => hammingBall_length hq w t),
        Word.allWords_length, hperf]
  have hperm := nodup_perm_of_subset_eq_length hflat_nd (Word.allWords_nodup q n) hsub hlen
  intro z
  constructor
  · have hz : z ∈ C.flatMap (fun w => hammingBall w t) :=
      (perm_mem_iff hperm).mpr (Word.allWords_mem z)
    rw [List.mem_flatMap] at hz
    rcases hz with ⟨w, hwC, hzw⟩
    exact ⟨w, hwC, mem_hammingBall.mp hzw⟩
  · intro w1 hw1 w2 hw2 h1 h2
    by_cases heq : w1 = w2
    · exact heq
    · exact absurd (mem_hammingBall.mpr h2)
        (hammingBall_disjoint ht (hdist w1 hw1 w2 hw2 heq) z (mem_hammingBall.mpr h1))

end CodingTheory
