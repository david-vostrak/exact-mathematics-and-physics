/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
THEOREM 3: Universal Constructive Gilbert-Varshamov Bound for all q >= 1, n, d >= 1.
Deterministic greedy ball-removal over (Fin q)^n constructs an explicit code C
satisfying C.Nodup, HasMinDist C d, and |C| * V_q(n, d - 1) >= q^n.
Choice-free, Init-only Lean 4.34.1.
-/

import CodingTheory.HammingBound

namespace CodingTheory

/-- Fuel-bounded deterministic greedy ball-removal algorithm. -/
def greedyGVFuel {q n : Nat} (d : Nat) : Nat → List (Word q n) → List (Word q n)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, w :: rest =>
      w :: greedyGVFuel d fuel (rest.filter (fun u => decide (d ≤ Word.hammingDist w u)))

/-- Explicit deterministic Gilbert-Varshamov code of length `n`, alphabet size `q`,
and minimum distance at least `d`. -/
def greedyGVCode (q n d : Nat) : List (Word q n) :=
  greedyGVFuel d (Word.allWords q n).length (Word.allWords q n)

theorem greedyGVFuel_subset {q n : Nat} (d : Nat) :
    ∀ (fuel : Nat) (rem : List (Word q n)) {x : Word q n},
      x ∈ greedyGVFuel d fuel rem → x ∈ rem
  | 0, _, _, hx => by cases hx
  | _ + 1, [], _, hx => by cases hx
  | fuel + 1, w :: rest, x, hx => by
    simp only [greedyGVFuel] at hx
    cases hx with
    | head => exact List.Mem.head _
    | tail _ hmem =>
      have hf := greedyGVFuel_subset d fuel _ hmem
      exact List.Mem.tail _ (List.mem_filter.mp hf).1

theorem greedyGVFuel_nodup {q n : Nat} {d : Nat} (hd : 1 ≤ d) :
    ∀ (fuel : Nat) (rem : List (Word q n)), (greedyGVFuel d fuel rem).Nodup
  | 0, _ => List.nodup_nil
  | _ + 1, [] => List.nodup_nil
  | fuel + 1, w :: rest => by
    simp only [greedyGVFuel]
    refine List.nodup_cons.mpr ⟨?_, greedyGVFuel_nodup hd fuel _⟩
    intro hw
    have hf := greedyGVFuel_subset d fuel _ hw
    have hdist : d ≤ Word.hammingDist w w := decide_eq_true_eq.mp (List.mem_filter.mp hf).2
    rw [Word.hammingDist_self] at hdist
    omega

theorem greedyGVFuel_minDist {q n : Nat} {d : Nat} (hd : 1 ≤ d) :
    ∀ (fuel : Nat) (rem : List (Word q n)), Word.HasMinDist (greedyGVFuel d fuel rem) d
  | 0, _ => fun _ hu => by cases hu
  | _ + 1, [] => fun _ hu => by cases hu
  | fuel + 1, w :: rest => by
    intro u hu v hv huv
    simp only [greedyGVFuel] at hu hv
    cases hu with
    | head =>
      cases hv with
      | head => exact absurd rfl huv
      | tail _ hv_rec =>
        have hf := greedyGVFuel_subset d fuel _ hv_rec
        exact decide_eq_true_eq.mp (List.mem_filter.mp hf).2
    | tail _ hu_rec =>
      cases hv with
      | head =>
        have hf := greedyGVFuel_subset d fuel _ hu_rec
        have hdist : d ≤ Word.hammingDist w u := decide_eq_true_eq.mp (List.mem_filter.mp hf).2
        rw [Word.hammingDist_symm]
        exact hdist
      | tail _ hv_rec =>
        exact greedyGVFuel_minDist hd fuel _ u hu_rec v hv_rec huv

private theorem length_filter_le {α : Type u} (l : List α) (p : α → Bool) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans ih (Nat.le_succ _)
    · simp only [↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ ih

/-- Every word in `rem` lies within Hamming distance `d - 1` of some word chosen by `greedyGVFuel`. -/
theorem greedyGVFuel_covers {q n : Nat} {d : Nat} (hd : 1 ≤ d) :
    ∀ (fuel : Nat) (rem : List (Word q n)),
      rem.length ≤ fuel →
      ∀ x ∈ rem, ∃ w ∈ greedyGVFuel d fuel rem, Word.hammingDist w x ≤ d - 1
  | 0, rem, hlen, x, hx => by
    cases rem with
    | nil => cases hx
    | cons _ _ =>
      rw [List.length_cons] at hlen
      omega
  | _ + 1, [], _, _, hx => by cases hx
  | fuel + 1, w :: rest, hlen, x, hx => by
    cases hx with
    | head =>
      refine ⟨w, List.Mem.head _, ?_⟩
      rw [Word.hammingDist_self]
      exact Nat.zero_le _
    | tail _ hx_rest =>
      by_cases hnear : Word.hammingDist w x ≤ d - 1
      · exact ⟨w, List.Mem.head _, hnear⟩
      · have hfar : d ≤ Word.hammingDist w x := by omega
        have hx_filt : x ∈ rest.filter (fun u => decide (d ≤ Word.hammingDist w u)) :=
          List.mem_filter.mpr ⟨hx_rest, decide_eq_true hfar⟩
        have hlen_filt : (rest.filter (fun u => decide (d ≤ Word.hammingDist w u))).length ≤ fuel := by
          have h1 := length_filter_le rest (fun u => decide (d ≤ Word.hammingDist w u))
          rw [List.length_cons] at hlen
          omega
        rcases greedyGVFuel_covers hd fuel _ hlen_filt x hx_filt with ⟨w', hw', hdist⟩
        exact ⟨w', List.Mem.tail _ hw', hdist⟩

/-- **THEOREM 3 — Universal Constructive Gilbert-Varshamov Bound (all `q ≥ 1, n, d ≥ 1`)**:
The explicitly constructed deterministic code `C := greedyGVCode q n d` is duplicate-free,
has minimum Hamming distance at least `d`, and satisfies `|C| * V_q(n, d - 1) ≥ q^n`. -/
theorem gilbert_varshamov_constructive_all_qnd (q n d : Nat) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    (greedyGVCode q n d).Nodup ∧
    Word.HasMinDist (greedyGVCode q n d) d ∧
    q ^ n ≤ (greedyGVCode q n d).length * ballVolume q n (d - 1) := by
  refine ⟨greedyGVFuel_nodup hd _ _, greedyGVFuel_minDist hd _ _, ?_⟩
  have hcov : ∀ x ∈ Word.allWords q n,
      x ∈ (greedyGVCode q n d).flatMap (fun w => hammingBall w (d - 1)) := by
    intro x hx
    rcases greedyGVFuel_covers hd (Word.allWords q n).length (Word.allWords q n) (Nat.le_refl _) x hx with
      ⟨w, hwC, hdist⟩
    exact List.mem_flatMap.mpr ⟨w, hwC, mem_hammingBall.mpr hdist⟩
  have hle := nodup_length_le_of_subset (Word.allWords_nodup q n) hcov
  rw [Word.allWords_length,
      length_flatMap_const (k := ballVolume q n (d - 1))
        (fun w _ => hammingBall_length hq w (d - 1))] at hle
  exact hle

/-- Existential corollary of the constructive Gilbert-Varshamov theorem. -/
theorem gilbert_varshamov_existence_all_qnd (q n d : Nat) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    ∃ C : List (Word q n),
      C.Nodup ∧ Word.HasMinDist C d ∧ q ^ n ≤ C.length * ballVolume q n (d - 1) :=
  ⟨greedyGVCode q n d, gilbert_varshamov_constructive_all_qnd q n d hq hd⟩

/-- Division lower-bound form of the Gilbert-Varshamov bound: `⌊q^n / V_q(n, d - 1)⌋ ≤ |C|`. -/
theorem gilbert_varshamov_div_lower_bound (q n d : Nat) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    q ^ n / ballVolume q n (d - 1) ≤ (greedyGVCode q n d).length := by
  have hgv := (gilbert_varshamov_constructive_all_qnd q n d hq hd).2.2
  have hpos : 0 < ballVolume q n (d - 1) := ballVolume_pos q n (d - 1)
  have hgv' : q ^ n ≤ ballVolume q n (d - 1) * (greedyGVCode q n d).length := by
    rw [Nat.mul_comm]; exact hgv
  exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr (Nat.le_trans hgv' (Nat.le_add_right _ _))

end CodingTheory
