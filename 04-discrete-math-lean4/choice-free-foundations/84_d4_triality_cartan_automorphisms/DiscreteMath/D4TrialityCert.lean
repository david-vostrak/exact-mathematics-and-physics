-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák


namespace DiscreteMath.D4TrialityCert


def dynkinEdge (n i j : Nat) : Bool :=
  (i + 1 == j && j + 2 ≤ n) || (j + 1 == i && i + 2 ≤ n) || (i + 3 == n && j + 1 == n) || (j + 3 == n && i + 1 == n)

def cartanD (n i j : Nat) : Int := if i = j then 2 else if dynkinEdge n i j then -1 else 0

def tuples (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (List.range n).flatMap (fun a => (tuples n k).map (fun t => a :: t))

def injB (n : Nat) (f : List Nat) : Bool :=
  (List.range n).all (fun i => (List.range n).all (fun j => i == j || f.getD i 0 != f.getD j 0))

def preservesCartan (n : Nat) (f : List Nat) : Bool :=
  (List.range n).all (fun i => (List.range n).all (fun j => cartanD n (f.getD i 0) (f.getD j 0) == cartanD n i j))

def isDiagramAut (n : Nat) (f : List Nat) : Bool := injB n f && preservesCartan n f

def diagramAuts (n : Nat) : List (List Nat) := (tuples n n).filter (isDiagramAut n)

def compose (f g : List Nat) : List Nat := g.map (fun x => f.getD x 0)

def triality : List Nat := [2, 1, 3, 0]

theorem d4_cartan_matrix :
    (List.range 4).map (fun i => (List.range 4).map (fun j => cartanD 4 i j)) =
      [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]] := by
  decide

theorem d4_diagram_automorphisms_are_s3 :
    diagramAuts 4 = [[0, 1, 2, 3], [0, 1, 3, 2], [2, 1, 0, 3], [2, 1, 3, 0], [3, 1, 0, 2], [3, 1, 2, 0]] := by
  decide +kernel

theorem d4_automorphism_group_order_six : (diagramAuts 4).length = 6 := by
  rw [d4_diagram_automorphisms_are_s3]
  rfl

theorem d4_automorphisms_fix_centre : (diagramAuts 4).all (fun f => f.getD 1 0 == 1) = true := by
  rw [d4_diagram_automorphisms_are_s3]
  rfl

theorem triality_is_order_three_automorphism :
    isDiagramAut 4 triality = true ∧ compose triality triality ≠ [0, 1, 2, 3] ∧
    compose triality (compose triality triality) = [0, 1, 2, 3] := by
  decide

theorem d4_automorphisms_closed_under_composition :
    (diagramAuts 4).all (fun f => (diagramAuts 4).all (fun g => isDiagramAut 4 (compose f g))) = true := by
  rw [d4_diagram_automorphisms_are_s3]
  decide

theorem d4_automorphisms_non_abelian :
    compose [0, 1, 3, 2] triality ≠ compose triality [0, 1, 3, 2] := by
  decide

theorem d5_diagram_automorphisms_order_two : diagramAuts 5 = [[0, 1, 2, 3, 4], [0, 1, 2, 4, 3]] := by
  decide +kernel

theorem two_k_lt_pow_beyond_four : ∀ k : Nat, 5 ≤ k → 2 * k < 2 ^ (k - 1) := by
  intro k hk
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    rcases Nat.lt_or_ge k 5 with h | h
    · have e : k = 4 := Nat.eq_of_le_of_lt_succ (Nat.le_of_succ_le_succ hk) h
      rw [e]
      decide
    · have h1 := ih h
      have h2 : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        have e : k + 1 - 1 = (k - 1) + 1 := by
          rw [Nat.add_sub_cancel, Nat.sub_add_cancel (Nat.le_trans (by decide) h)]
        rw [e, Nat.pow_succ, Nat.mul_comm]
      rw [h2]
      have h3 : 2 * (k + 1) ≤ 2 * k + 2 * k := by
        rw [Nat.mul_add]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_trans (by decide) h)) _
      exact Nat.lt_of_le_of_lt h3 (by rw [← Nat.two_mul]; exact Nat.mul_lt_mul_of_pos_left h1 (by decide))

theorem half_spinor_equals_vector_only_in_dimension_eight (k : Nat) (h : 2 ^ (k - 1) = 2 * k) : k = 4 := by
  rcases Nat.lt_or_ge k 5 with hk | hk
  · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
      match k, hk with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr (Or.inl rfl)
      | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
      | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hcases with e | e | e | e | e
    · rw [e] at h; exact absurd h (by decide)
    · rw [e] at h; exact absurd h (by decide)
    · rw [e] at h; exact absurd h (by decide)
    · rw [e] at h; exact absurd h (by decide)
    · exact e
  · exact absurd h (Nat.ne_of_gt (two_k_lt_pow_beyond_four k hk))

theorem dimension_eight_triple_coincidence : 2 ^ (4 - 1) = 2 * 4 ∧ 2 ^ (5 - 1) ≠ 2 * 5 ∧ 2 ^ (3 - 1) ≠ 2 * 3 := by
  decide

theorem d4_triality_spinor_dimension_summary :
    diagramAuts 4 = [[0, 1, 2, 3], [0, 1, 3, 2], [2, 1, 0, 3], [2, 1, 3, 0], [3, 1, 0, 2], [3, 1, 2, 0]] ∧
    diagramAuts 5 = [[0, 1, 2, 3, 4], [0, 1, 2, 4, 3]] ∧
    (isDiagramAut 4 triality = true ∧ compose triality triality ≠ [0, 1, 2, 3] ∧
      compose triality (compose triality triality) = [0, 1, 2, 3]) ∧
    (∀ k : Nat, 2 ^ (k - 1) = 2 * k → k = 4) :=
  ⟨d4_diagram_automorphisms_are_s3, d5_diagram_automorphisms_order_two, triality_is_order_three_automorphism,
   half_spinor_equals_vector_only_in_dimension_eight⟩

end DiscreteMath.D4TrialityCert
