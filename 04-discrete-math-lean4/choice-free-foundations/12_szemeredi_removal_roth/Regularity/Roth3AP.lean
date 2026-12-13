-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Regularity.Rat
import Regularity.Graph
import Regularity.Szemeredi
import Regularity.TriangleRemoval

/-!
# THEOREM 3: Roth's Theorem on 3-Term Arithmetic Progressions (1953) (`Init`-Only)

Constructive Ruzsa–Szemerédi 3-partite graph reduction from the Triangle Removal
Lemma to Roth's Theorem on 3-term arithmetic progressions:
for every rational `α > 0`, there exists an explicit computable threshold
`rothThreshold α : Nat` such that for all `N ≥ rothThreshold α` and every subset
`A ⊆ Fin N` with `|A| ≥ α N`, `A` contains a non-trivial 3-term arithmetic
progression `a < b < c` with `a + c = 2b`.

Zero Mathlib, zero `Real`, zero `Classical.choice`, zero `sorry`.
-/

namespace Regularity

/-! ### 3-Term Arithmetic Progressions & Constructive Decidability -/

/-- Existence of a non-trivial 3-term arithmetic progression `a < b < c`, `a + c = 2b` in `A`. -/
def HasNonTrivial3AP {N : Nat} (A : Fin N → Bool) : Prop :=
  ∃ a b c : Fin N,
    A a = true ∧ A b = true ∧ A c = true ∧
    a.val < b.val ∧ b.val < c.val ∧ a.val + c.val = 2 * b.val

/-- Constructive decidable checker for a non-trivial 3-AP in `A`. -/
def check3AP {N : Nat} (A : Fin N → Bool) (a b c : Fin N) : Bool :=
  A a && A b && A c &&
  decide (a.val < b.val) && decide (b.val < c.val) &&
  decide (a.val + c.val = 2 * b.val)

theorem check3AP_iff {N : Nat} (A : Fin N → Bool) (a b c : Fin N) :
    check3AP A a b c = true ↔
    A a = true ∧ A b = true ∧ A c = true ∧
    a.val < b.val ∧ b.val < c.val ∧ a.val + c.val = 2 * b.val := by
  unfold check3AP
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩,
         fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩

/-- Constructive search for a non-trivial 3-AP triple `(a, b, c)` in `A`. -/
def find3AP {N : Nat} (A : Fin N → Bool) : Option (Fin N × Fin N × Fin N) :=
  let triples := listProd (finList N) (listProd (finList N) (finList N))
  triples.find? (fun t => check3AP A t.1 t.2.1 t.2.2)

theorem find3AP_some {N : Nat} {A : Fin N → Bool} {a b c : Fin N}
    (h : find3AP A = some (a, b, c)) :
    HasNonTrivial3AP A := by
  unfold find3AP at h
  have hchk := List.find?_some h
  exact ⟨a, b, c, (check3AP_iff A a b c).mp hchk⟩

theorem find3AP_none {N : Nat} {A : Fin N → Bool}
    (h : find3AP A = none) :
    ¬ HasNonTrivial3AP A := by
  rintro ⟨a, b, c, hprop⟩
  unfold find3AP at h
  have hmem : (a, (b, c)) ∈ listProd (finList N) (listProd (finList N) (finList N)) :=
    mem_listProd (mem_finList a) (mem_listProd (mem_finList b) (mem_finList c))
  have hfalse := List.find?_eq_none.mp h (a, (b, c)) hmem
  exact hfalse ((check3AP_iff A a b c).mpr hprop)

/-- Choice-free double-negation elimination for `HasNonTrivial3AP A`. -/
theorem hasNonTrivial3AP_of_not_not {N : Nat} {A : Fin N → Bool}
    (h : ¬ ¬ HasNonTrivial3AP A) : HasNonTrivial3AP A := by
  match hf : find3AP A with
  | some (a, b, c) => exact find3AP_some hf
  | none => exact absurd (find3AP_none hf) h

/-! ### Ruzsa–Szemerédi 3-Partite Graph on `6 * N` Vertices -/

/-- Oriented Ruzsa–Szemerédi adjacency between blocks `X = [0, N)`, `Y = [N, 3N)`, `Z = [3N, 6N)`. -/
def rsDirAdj (N : Nat) (A : Fin N → Bool) (u v : Nat) : Bool :=
  if u < N ∧ N ≤ v ∧ v < 3 * N then
    let x := u
    let y := v - N
    if h : x ≤ y ∧ y - x < N then A ⟨y - x, h.2⟩ else false
  else if N ≤ u ∧ u < 3 * N ∧ 3 * N ≤ v ∧ v < 6 * N then
    let y := u - N
    let z := v - 3 * N
    if h : y ≤ z ∧ z - y < N then A ⟨z - y, h.2⟩ else false
  else if u < N ∧ 3 * N ≤ v ∧ v < 6 * N then
    let x := u
    let z := v - 3 * N
    if h : x ≤ z ∧ (z - x) % 2 = 0 ∧ (z - x) / 2 < N then A ⟨(z - x) / 2, h.2.2⟩ else false
  else
    false

theorem rsDirAdj_lt {N : Nat} {A : Fin N → Bool} {u v : Nat}
    (h : rsDirAdj N A u v = true) : u < v := by
  unfold rsDirAdj at h
  by_cases h1 : u < N ∧ N ≤ v ∧ v < 3 * N
  · exact Nat.lt_of_lt_of_le h1.1 h1.2.1
  · simp only [h1, ite_false] at h
    by_cases h2 : N ≤ u ∧ u < 3 * N ∧ 3 * N ≤ v ∧ v < 6 * N
    · exact Nat.lt_of_lt_of_le h2.2.1 h2.2.2.1
    · simp only [h2, ite_false] at h
      by_cases h3 : u < N ∧ 3 * N ≤ v ∧ v < 6 * N
      · have hle : N ≤ 3 * N := Nat.le_mul_of_pos_left N (Nat.succ_pos 2)
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h3.1 hle) h3.2.1
      · simp only [h3, ite_false] at h
        exact Bool.noConfusion h

/-- The Ruzsa–Szemerédi 3-partite simple graph `G_A` on `6 * N` vertices. -/
def ruzsaSzemerediGraph (N : Nat) (A : Fin N → Bool) : SimpleGraph (6 * N) where
  adj u v := rsDirAdj N A u.val v.val || rsDirAdj N A v.val u.val
  symm u v := Bool.or_comm _ _
  loopless u := by
    cases h : rsDirAdj N A u.val u.val
    · rfl
    · exact absurd (rsDirAdj_lt h) (Nat.lt_irrefl u.val)

theorem rs_adj_of_lt {N : Nat} (A : Fin N → Bool) {u v : Fin (6 * N)} (hlt : u.val < v.val) :
    (ruzsaSzemerediGraph N A).adj u v = rsDirAdj N A u.val v.val := by
  show (rsDirAdj N A u.val v.val || rsDirAdj N A v.val u.val) = rsDirAdj N A u.val v.val
  cases h : rsDirAdj N A v.val u.val
  · exact Bool.or_false _
  · exact absurd (Nat.lt_trans hlt (rsDirAdj_lt h)) (Nat.lt_irrefl u.val)

/-! ### Exact Triangle Analysis & Trivial Triangle Embedding -/

theorem mul_two_eq (k : Nat) : 2 * k = k + k := Nat.two_mul k

theorem add_mul_lt_six {N : Nat} (x a : Fin N) : 3 * N + x.val + 2 * a.val < 6 * N := by
  have hx := x.isLt
  have ha := a.isLt
  have h6 : 6 * N = 3 * N + N + 2 * N := by
    change (3 + 1 + 2) * N = 3 * N + N + 2 * N
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  rw [h6]
  have h2 : 3 * N + x.val < 3 * N + N := Nat.add_lt_add_left hx (3 * N)
  have h3 : 2 * a.val ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.le_of_lt ha)
  exact Nat.add_lt_add_of_lt_of_le h2 h3

theorem add_lt_three {N : Nat} (x a : Fin N) : N + x.val + a.val < 3 * N := by
  have hx := x.isLt
  have ha := a.isLt
  have h3 : 3 * N = N + N + N := by
    change (1 + 1 + 1) * N = N + N + N
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  rw [h3]
  exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_left hx N) (Nat.le_of_lt ha)

theorem lt_six_of_lt {N : Nat} (x : Fin N) : x.val < 6 * N :=
  Nat.lt_of_lt_of_le x.isLt (Nat.le_mul_of_pos_left N (Nat.succ_pos 5))

theorem lt_six_of_lt_three {N : Nat} {y : Nat} (hy : y < 3 * N) : y < 6 * N :=
  Nat.lt_of_lt_of_le hy (Nat.mul_le_mul_right N (by decide : 3 ≤ 6))

/-- Trivial triangle vertices `(vx x, vy x a, vz x a)` in `G_A`. -/
def rsVx {N : Nat} (x : Fin N) : Fin (6 * N) := ⟨x.val, lt_six_of_lt x⟩
def rsVy {N : Nat} (x a : Fin N) : Fin (6 * N) := ⟨N + x.val + a.val, lt_six_of_lt_three (add_lt_three x a)⟩
def rsVz {N : Nat} (x a : Fin N) : Fin (6 * N) := ⟨3 * N + x.val + 2 * a.val, add_mul_lt_six x a⟩

theorem rsVx_lt_rsVy {N : Nat} (x a : Fin N) : (rsVx x).val < (rsVy x a).val := by
  show x.val < N + x.val + a.val
  exact Nat.lt_of_lt_of_le x.isLt (Nat.le_trans (Nat.le_add_right N x.val) (Nat.le_add_right _ a.val))

theorem rsVy_lt_rsVz {N : Nat} (x a : Fin N) : (rsVy x a).val < (rsVz x a).val := by
  show N + x.val + a.val < 3 * N + x.val + 2 * a.val
  have h1 : N + x.val + a.val < 3 * N := add_lt_three x a
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right (3 * N) x.val) (Nat.le_add_right _ _))

theorem rsVx_lt_rsVz {N : Nat} (x a : Fin N) : (rsVx x).val < (rsVz x a).val :=
  Nat.lt_trans (rsVx_lt_rsVy x a) (rsVy_lt_rsVz x a)

theorem rs_trivial_edges {N : Nat} (A : Fin N → Bool) (x a : Fin N) (hAa : A a = true) :
    (ruzsaSzemerediGraph N A).adj (rsVx x) (rsVy x a) = true ∧
    (ruzsaSzemerediGraph N A).adj (rsVy x a) (rsVz x a) = true ∧
    (ruzsaSzemerediGraph N A).adj (rsVx x) (rsVz x a) = true := by
  have h1 : (ruzsaSzemerediGraph N A).adj (rsVx x) (rsVy x a) = true := by
    rw [rs_adj_of_lt A (rsVx_lt_rsVy x a)]
    unfold rsDirAdj rsVx rsVy
    dsimp only
    have hc1 : x.val < N ∧ N ≤ N + x.val + a.val ∧ N + x.val + a.val < 3 * N :=
      ⟨x.isLt, Nat.le_trans (Nat.le_add_right N x.val) (Nat.le_add_right _ _), add_lt_three x a⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc1)]
    have hy : N + x.val + a.val - N = x.val + a.val := by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]
    have hsub : x.val + a.val - x.val = a.val := Nat.add_sub_cancel_left x.val a.val
    have hc2 : x.val ≤ N + x.val + a.val - N ∧ N + x.val + a.val - N - x.val < N := by
      rw [hy, hsub]; exact ⟨Nat.le_add_right x.val a.val, a.isLt⟩
    rw [dite_eq_left hc2]
    have hfin : (⟨N + x.val + a.val - N - x.val, hc2.2⟩ : Fin N) = a := Fin.ext (by dsimp only; rw [hy, hsub])
    rw [hfin]; exact hAa
  have h2 : (ruzsaSzemerediGraph N A).adj (rsVy x a) (rsVz x a) = true := by
    rw [rs_adj_of_lt A (rsVy_lt_rsVz x a)]
    unfold rsDirAdj rsVy rsVz
    dsimp only
    have hnot1 : ¬ (N + x.val + a.val < N ∧ N ≤ 3 * N + x.val + 2 * a.val ∧ 3 * N + x.val + 2 * a.val < 3 * N) :=
      fun ⟨h, _⟩ => Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right N x.val) (Nat.le_add_right _ _)) h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1)]
    have hc2 : N ≤ N + x.val + a.val ∧ N + x.val + a.val < 3 * N ∧
        3 * N ≤ 3 * N + x.val + 2 * a.val ∧ 3 * N + x.val + 2 * a.val < 6 * N :=
      ⟨Nat.le_trans (Nat.le_add_right N x.val) (Nat.le_add_right _ _), add_lt_three x a,
       Nat.le_trans (Nat.le_add_right (3 * N) x.val) (Nat.le_add_right _ _), add_mul_lt_six x a⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc2)]
    have hy : N + x.val + a.val - N = x.val + a.val := by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]
    have hz : 3 * N + x.val + 2 * a.val - 3 * N = x.val + 2 * a.val := by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]
    have hsub : x.val + 2 * a.val - (x.val + a.val) = a.val := by
      rw [Nat.two_mul, ← Nat.add_assoc, Nat.add_sub_cancel_left]
    have hle : x.val + a.val ≤ x.val + 2 * a.val := by
      rw [Nat.two_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _
    have hc3 : N + x.val + a.val - N ≤ 3 * N + x.val + 2 * a.val - 3 * N ∧
        3 * N + x.val + 2 * a.val - 3 * N - (N + x.val + a.val - N) < N := by
      rw [hy, hz, hsub]; exact ⟨hle, a.isLt⟩
    rw [dite_eq_left hc3]
    have hfin : (⟨3 * N + x.val + 2 * a.val - 3 * N - (N + x.val + a.val - N), hc3.2⟩ : Fin N) = a :=
      Fin.ext (by dsimp only; rw [hy, hz, hsub])
    rw [hfin]; exact hAa
  have h3 : (ruzsaSzemerediGraph N A).adj (rsVx x) (rsVz x a) = true := by
    rw [rs_adj_of_lt A (rsVx_lt_rsVz x a)]
    unfold rsDirAdj rsVx rsVz
    dsimp only
    have hnot1 : ¬ (x.val < N ∧ N ≤ 3 * N + x.val + 2 * a.val ∧ 3 * N + x.val + 2 * a.val < 3 * N) :=
      fun ⟨_, _, h⟩ => Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right (3 * N) x.val) (Nat.le_add_right _ _)) h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1)]
    have hnot2 : ¬ (N ≤ x.val ∧ x.val < 3 * N ∧ 3 * N ≤ 3 * N + x.val + 2 * a.val ∧ 3 * N + x.val + 2 * a.val < 6 * N) :=
      fun ⟨h, _⟩ => Nat.not_lt.mpr h x.isLt
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot2)]
    have hc3 : x.val < N ∧ 3 * N ≤ 3 * N + x.val + 2 * a.val ∧ 3 * N + x.val + 2 * a.val < 6 * N :=
      ⟨x.isLt, Nat.le_trans (Nat.le_add_right (3 * N) x.val) (Nat.le_add_right _ _), add_mul_lt_six x a⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc3)]
    have hz : 3 * N + x.val + 2 * a.val - 3 * N = x.val + 2 * a.val := by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]
    have hsub : x.val + 2 * a.val - x.val = 2 * a.val := Nat.add_sub_cancel_left x.val (2 * a.val)
    have hmod : (2 * a.val) % 2 = 0 := Nat.mul_mod_right 2 a.val
    have hdiv : (2 * a.val) / 2 = a.val := Nat.mul_div_cancel_left a.val (Nat.succ_pos 1)
    have hc4 : x.val ≤ 3 * N + x.val + 2 * a.val - 3 * N ∧
        (3 * N + x.val + 2 * a.val - 3 * N - x.val) % 2 = 0 ∧
        (3 * N + x.val + 2 * a.val - 3 * N - x.val) / 2 < N := by
      rw [hz, hsub, hmod, hdiv]; exact ⟨Nat.le_add_right x.val (2 * a.val), rfl, a.isLt⟩
    rw [dite_eq_left hc4]
    have hfin : (⟨(3 * N + x.val + 2 * a.val - 3 * N - x.val) / 2, hc4.2.2⟩ : Fin N) = a :=
      Fin.ext (by dsimp only; rw [hz, hsub, hdiv])
    rw [hfin]; exact hAa
  exact ⟨h1, h2, h3⟩

/-- If `A` has no non-trivial 3-AP, every unordered triangle `(u < v < w)` in `G_A`
is a trivial triangle `(x, N + x + a, 3N + x + 2a)` with `x < N` and `a ∈ A`. -/
theorem rs_triangle_must_be_trivial {N : Nat} {A : Fin N → Bool}
    (hfree : ¬ HasNonTrivial3AP A) {u v w : Fin (6 * N)}
    (huv : u.val < v.val) (hvw : v.val < w.val)
    (e1 : (ruzsaSzemerediGraph N A).adj u v = true)
    (e2 : (ruzsaSzemerediGraph N A).adj v w = true)
    (e3 : (ruzsaSzemerediGraph N A).adj u w = true) :
    u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N ∧
    ∃ (a : Fin N), A a = true ∧ v.val = N + u.val + a.val ∧ w.val = 3 * N + u.val + 2 * a.val := by
  rw [rs_adj_of_lt A huv] at e1
  rw [rs_adj_of_lt A hvw] at e2
  rw [rs_adj_of_lt A (Nat.lt_trans huv hvw)] at e3
  -- First establish block membership: u ∈ X, v ∈ Y, w ∈ Z
  have hblocks : u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N ∧ 3 * N ≤ w.val ∧ w.val < 6 * N := by
    have hnot_v_ge3 : v.val < 3 * N := by
      by_cases hlt : v.val < 3 * N
      · exact hlt
      · exfalso
        have hv3 : 3 * N ≤ v.val := Nat.le_of_not_lt hlt
        unfold rsDirAdj at e2
        have hno1 : ¬ (v.val < N ∧ N ≤ w.val ∧ w.val < 3 * N) := fun ⟨h, _⟩ =>
          Nat.not_lt.mpr (Nat.le_trans (Nat.le_mul_of_pos_left N (Nat.succ_pos 2)) hv3) h
        have hno2 : ¬ (N ≤ v.val ∧ v.val < 3 * N ∧ 3 * N ≤ w.val ∧ w.val < 6 * N) := fun ⟨_, h, _⟩ => hlt h
        have hno3 : ¬ (v.val < N ∧ 3 * N ≤ w.val ∧ w.val < 6 * N) := fun ⟨h, _⟩ =>
          Nat.not_lt.mpr (Nat.le_trans (Nat.le_mul_of_pos_left N (Nat.succ_pos 2)) hv3) h
        simp only [hno1, hno2, hno3, ite_false] at e2
        exact Bool.noConfusion e2
    have hv_geN : N ≤ v.val := by
      by_cases hge : N ≤ v.val
      · exact hge
      · exfalso
        have hvN : v.val < N := Nat.lt_of_not_ge hge
        have huN : u.val < N := Nat.lt_trans huv hvN
        unfold rsDirAdj at e1
        have hno1 : ¬ (u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N) := fun ⟨_, h, _⟩ => hge h
        have hno2 : ¬ (N ≤ u.val ∧ u.val < 3 * N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N) := fun ⟨h, _⟩ =>
          Nat.not_lt.mpr h huN
        have hno3 : ¬ (u.val < N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N) := fun ⟨_, h, _⟩ =>
          Nat.not_lt.mpr h hnot_v_ge3
        simp only [hno1, hno2, hno3, ite_false] at e1
        exact Bool.noConfusion e1
    have hu_ltN : u.val < N := by
      by_cases hlt : u.val < N
      · exact hlt
      · exfalso
        have huN : N ≤ u.val := Nat.le_of_not_lt hlt
        unfold rsDirAdj at e1
        have hno1 : ¬ (u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N) := fun ⟨h, _⟩ => hlt h
        have hno2 : ¬ (N ≤ u.val ∧ u.val < 3 * N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N) := fun ⟨_, _, h, _⟩ =>
          Nat.not_lt.mpr h hnot_v_ge3
        have hno3 : ¬ (u.val < N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N) := fun ⟨h, _⟩ => hlt h
        simp only [hno1, hno2, hno3, ite_false] at e1
        exact Bool.noConfusion e1
    have hw_ge3 : 3 * N ≤ w.val := by
      by_cases hge : 3 * N ≤ w.val
      · exact hge
      · exfalso
        unfold rsDirAdj at e2
        have hno1 : ¬ (v.val < N ∧ N ≤ w.val ∧ w.val < 3 * N) := fun ⟨h, _⟩ => Nat.not_lt.mpr hv_geN h
        have hno2 : ¬ (N ≤ v.val ∧ v.val < 3 * N ∧ 3 * N ≤ w.val ∧ w.val < 6 * N) := fun ⟨_, _, h, _⟩ => hge h
        have hno3 : ¬ (v.val < N ∧ 3 * N ≤ w.val ∧ w.val < 6 * N) := fun ⟨h, _⟩ => Nat.not_lt.mpr hv_geN h
        simp only [hno1, hno2, hno3, ite_false] at e2
        exact Bool.noConfusion e2
    exact ⟨hu_ltN, hv_geN, hnot_v_ge3, hw_ge3, w.isLt⟩
  rcases hblocks with ⟨huN, hvN, hv3, hw3, hw6⟩
  -- Extract a = y - x, c = z - y, b = (z - x) / 2 in A
  let x := u.val
  let y := v.val - N
  let z := w.val - 3 * N
  have he1' : ∃ ha : x ≤ y ∧ y - x < N, A ⟨y - x, ha.2⟩ = true := by
    unfold rsDirAdj at e1
    have hc : u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N := ⟨huN, hvN, hv3⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at e1
    by_cases ha : x ≤ y ∧ y - x < N
    · rw [dite_eq_left ha] at e1; exact ⟨ha, e1⟩
    · rw [dite_eq_right ha] at e1; exact Bool.noConfusion e1
  have he2' : ∃ hc : y ≤ z ∧ z - y < N, A ⟨z - y, hc.2⟩ = true := by
    unfold rsDirAdj at e2
    have hno1 : ¬ (v.val < N ∧ N ≤ w.val ∧ w.val < 3 * N) := fun ⟨h, _⟩ => Nat.not_lt.mpr hvN h
    have hc2 : N ≤ v.val ∧ v.val < 3 * N ∧ 3 * N ≤ w.val ∧ w.val < 6 * N := ⟨hvN, hv3, hw3, hw6⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hno1), ite_eq_left_of_eq_true _ _ (eq_true hc2)] at e2
    by_cases hc : y ≤ z ∧ z - y < N
    · rw [dite_eq_left hc] at e2; exact ⟨hc, e2⟩
    · rw [dite_eq_right hc] at e2; exact Bool.noConfusion e2
  have he3' : ∃ hb : x ≤ z ∧ (z - x) % 2 = 0 ∧ (z - x) / 2 < N, A ⟨(z - x) / 2, hb.2.2⟩ = true := by
    unfold rsDirAdj at e3
    have hno1 : ¬ (u.val < N ∧ N ≤ w.val ∧ w.val < 3 * N) := fun ⟨_, _, h⟩ => Nat.not_lt.mpr hw3 h
    have hno2 : ¬ (N ≤ u.val ∧ u.val < 3 * N ∧ 3 * N ≤ w.val ∧ w.val < 6 * N) := fun ⟨h, _⟩ => Nat.not_lt.mpr h huN
    have hc3 : u.val < N ∧ 3 * N ≤ w.val ∧ w.val < 6 * N := ⟨huN, hw3, hw6⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hno1), ite_eq_right_of_eq_false _ _ (eq_false hno2),
        ite_eq_left_of_eq_true _ _ (eq_true hc3)] at e3
    by_cases hb : x ≤ z ∧ (z - x) % 2 = 0 ∧ (z - x) / 2 < N
    · rw [dite_eq_left hb] at e3; exact ⟨hb, e3⟩
    · rw [dite_eq_right hb] at e3; exact Bool.noConfusion e3
  rcases he1' with ⟨⟨hxy, ha_lt⟩, hAa⟩
  rcases he2' with ⟨⟨hyz, hc_lt⟩, hAc⟩
  rcases he3' with ⟨⟨hxz, hmod2, hb_lt⟩, hAb⟩
  let aF : Fin N := ⟨y - x, ha_lt⟩
  let cF : Fin N := ⟨z - y, hc_lt⟩
  let bF : Fin N := ⟨(z - x) / 2, hb_lt⟩
  have hy_eq : y = x + aF.val := (Nat.add_sub_of_le hxy).symm
  have hz_eq : z = y + cF.val := (Nat.add_sub_of_le hyz).symm
  have h2b : 2 * bF.val = z - x := by
    have hdm := Nat.div_add_mod (z - x) 2
    rw [hmod2, Nat.add_zero] at hdm
    exact hdm
  have hapc : aF.val + cF.val = 2 * bF.val := by
    rw [h2b]
    have h1 : x + (aF.val + cF.val) = z := by rw [← Nat.add_assoc, ← hy_eq, ← hz_eq]
    rw [← h1, Nat.add_sub_cancel_left]
  -- Show aF = cF using ¬ HasNonTrivial3AP A
  have ha_eq_c : aF.val = cF.val := by
    cases Nat.lt_trichotomy aF.val cF.val with
    | inl hlt =>
      exfalso
      have hab : aF.val < bF.val := by
        have h2a : 2 * aF.val < 2 * bF.val := by rw [← hapc, Nat.two_mul]; exact Nat.add_lt_add_left hlt aF.val
        by_cases h : aF.val < bF.val
        · exact h
        · exact absurd (Nat.lt_of_lt_of_le h2a (Nat.mul_le_mul_left 2 (Nat.le_of_not_lt h))) (Nat.lt_irrefl _)
      have hbc : bF.val < cF.val := by
        have h2c : 2 * bF.val < 2 * cF.val := by rw [← hapc, Nat.two_mul]; exact Nat.add_lt_add_right hlt cF.val
        by_cases h : bF.val < cF.val
        · exact h
        · exact absurd (Nat.lt_of_lt_of_le h2c (Nat.mul_le_mul_left 2 (Nat.le_of_not_lt h))) (Nat.lt_irrefl _)
      exact hfree ⟨aF, bF, cF, hAa, hAb, hAc, hab, hbc, hapc⟩
    | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hgt =>
        exfalso
        have hcb : cF.val < bF.val := by
          have h2c : 2 * cF.val < 2 * bF.val := by
            rw [← hapc, Nat.two_mul, Nat.add_comm aF.val cF.val]; exact Nat.add_lt_add_left hgt cF.val
          by_cases h : cF.val < bF.val
          · exact h
          · exact absurd (Nat.lt_of_lt_of_le h2c (Nat.mul_le_mul_left 2 (Nat.le_of_not_lt h))) (Nat.lt_irrefl _)
        have hba : bF.val < aF.val := by
          have h2a : 2 * bF.val < 2 * aF.val := by
            rw [← hapc, Nat.two_mul, Nat.add_comm aF.val cF.val]; exact Nat.add_lt_add_right hgt aF.val
          by_cases h : bF.val < aF.val
          · exact h
          · exact absurd (Nat.lt_of_lt_of_le h2a (Nat.mul_le_mul_left 2 (Nat.le_of_not_lt h))) (Nat.lt_irrefl _)
        exact hfree ⟨cF, bF, aF, hAc, hAb, hAa, hcb, hba, by rw [Nat.add_comm]; exact hapc⟩
  refine ⟨huN, hvN, hv3, aF, hAa, ?_, ?_⟩
  · have hv_rec : v.val = N + y := (Nat.add_sub_of_le hvN).symm
    rw [hv_rec, hy_eq, Nat.add_assoc]
  · have hw_rec : w.val = 3 * N + z := (Nat.add_sub_of_le hw3).symm
    rw [hw_rec, hz_eq, hy_eq, ← ha_eq_c, Nat.add_assoc x aF.val aF.val, ← Nat.two_mul, Nat.add_assoc]

/-- Upper bound: when `A` is 3-AP-free, `G_A` has at most `N * |A|` unordered triangles. -/
theorem rs_triangles_le_of_3ap_free {N : Nat} (A : Fin N → Bool) (hfree : ¬ HasNonTrivial3AP A) :
    unorderedTriangles (ruzsaSzemerediGraph N A) ≤ N * card A := by
  let G := ruzsaSzemerediGraph N A
  -- Step 1: for each u, v, the inner w-sum is ≤ 1 if u ∈ X, v ∈ Y, G.adj u v, and 0 otherwise
  have hinner : ∀ u v : Fin (6 * N),
      Q.sumNat (finList (6 * N)) (fun w =>
        if u.val < v.val ∧ v.val < w.val ∧ G.adj u v = true ∧ G.adj v w = true ∧ G.adj u w = true then 1 else 0) ≤
      if u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N ∧ rsDirAdj N A u.val v.val = true then 1 else 0 := by
    intro u v
    by_cases huv_ok : u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N ∧ rsDirAdj N A u.val v.val = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true huv_ok)]
      -- All valid w must have w.val = 3 * N + u.val + 2 * (v.val - N - u.val)
      let target : Nat := 3 * N + u.val + 2 * (v.val - N - u.val)
      have hle_single : Q.sumNat (finList (6 * N)) (fun w =>
          if u.val < v.val ∧ v.val < w.val ∧ G.adj u v = true ∧ G.adj v w = true ∧ G.adj u w = true then 1 else 0) ≤
          Q.sumNat (finList (6 * N)) (fun w => if w.val = target then 1 else 0) := by
        apply Q.sumNat_le_sumNat; intro w _
        by_cases htri : u.val < v.val ∧ v.val < w.val ∧ G.adj u v = true ∧ G.adj v w = true ∧ G.adj u w = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true htri)]
          rcases htri with ⟨h1, h2, h3, h4, h5⟩
          rcases rs_triangle_must_be_trivial hfree h1 h2 h3 h4 h5 with ⟨_, _, _, a, _, hv_eq, hw_eq⟩
          have ha_eq : v.val - N - u.val = a.val := by
            rw [hv_eq, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
          have hw_t : w.val = target := by dsimp only [target]; rw [ha_eq, hw_eq]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hw_t)]
          exact Nat.le_refl 1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false htri)]
          exact Nat.zero_le _
      have hsingle_le1 : Q.sumNat (finList (6 * N)) (fun w => if w.val = target then 1 else 0) ≤ 1 := by
        by_cases ht : target < 6 * N
        · have heq : Q.sumNat (finList (6 * N)) (fun w => if w.val = target then 1 else 0) =
              Q.sumNat (finList (6 * N)) (fun w => if w = (⟨target, ht⟩ : Fin (6 * N)) then 1 else 0) := by
            apply Q.sumNat_eq_of_eq; intro w _
            by_cases h : w.val = target
            · have hf : w = ⟨target, ht⟩ := Fin.ext h; simp [hf]
            · have hf : w ≠ ⟨target, ht⟩ := fun heq => h (congrArg Fin.val heq); simp [h, hf]
          rw [heq, sumNat_fin_single]
          exact Nat.le_refl 1
        · have h0 : Q.sumNat (finList (6 * N)) (fun w => if w.val = target then 1 else 0) = 0 := by
            apply sumNat_eq_zero_of_all_zero; intro w _
            have hne : w.val ≠ target := fun heq => ht (heq ▸ w.isLt)
            simp [hne]
          rw [h0]; exact Nat.zero_le 1
      exact Nat.le_trans hle_single hsingle_le1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false huv_ok)]
      have h0 : Q.sumNat (finList (6 * N)) (fun w =>
          if u.val < v.val ∧ v.val < w.val ∧ G.adj u v = true ∧ G.adj v w = true ∧ G.adj u w = true then 1 else 0) = 0 := by
        apply sumNat_eq_zero_of_all_zero; intro w _
        have hno : ¬ (u.val < v.val ∧ v.val < w.val ∧ G.adj u v = true ∧ G.adj v w = true ∧ G.adj u w = true) := by
          rintro ⟨h1, h2, h3, h4, h5⟩
          rcases rs_triangle_must_be_trivial hfree h1 h2 h3 h4 h5 with ⟨huN, hvN, hv3, _⟩
          rw [rs_adj_of_lt A h1] at h3
          exact huv_ok ⟨huN, hvN, hv3, h3⟩
        simp [hno]
      rw [h0]; exact Nat.le_refl 0
  -- Step 2: sum over v for each fixed u gives card A if u < N, else 0
  have hmid : ∀ u : Fin (6 * N),
      Q.sumNat (finList (6 * N)) (fun v =>
        if u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N ∧ rsDirAdj N A u.val v.val = true then 1 else 0) =
      if u.val < N then card A else 0 := by
    intro u
    by_cases hu : u.val < N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
      let x : Fin N := ⟨u.val, hu⟩
      -- Rewrite as fiber sum over a : Fin N via v = rsVy x a
      have hrew : Q.sumNat (finList (6 * N)) (fun v =>
          if u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N ∧ rsDirAdj N A u.val v.val = true then 1 else 0) =
          Q.sumNat (finList (6 * N)) (fun v =>
            Q.sumNat (finList N) (fun a => if A a = true ∧ v = rsVy x a then 1 else 0)) := by
        apply Q.sumNat_eq_of_eq; intro v _
        by_cases hc : u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N ∧ rsDirAdj N A u.val v.val = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          rcases hc with ⟨_, hvN, hv3, hadj⟩
          unfold rsDirAdj at hadj
          have hblock : u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N := ⟨hu, hvN, hv3⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hblock)] at hadj
          by_cases ha : u.val ≤ v.val - N ∧ v.val - N - u.val < N
          · rw [dite_eq_left ha] at hadj
            let a0 : Fin N := ⟨v.val - N - u.val, ha.2⟩
            have hv_eq : v = rsVy x a0 := by
              apply Fin.ext; show v.val = N + u.val + (v.val - N - u.val)
              rw [Nat.add_assoc, Nat.add_sub_of_le ha.1, Nat.add_sub_of_le hvN]
            have hsingle : Q.sumNat (finList N) (fun a => if A a = true ∧ v = rsVy x a then 1 else 0) =
                Q.sumNat (finList N) (fun a => if a = a0 then 1 else 0) := by
              apply Q.sumNat_eq_of_eq; intro a _
              by_cases hEq : a = a0
              · subst hEq
                have hc' : A a0 = true ∧ v = rsVy x a0 := ⟨hadj, hv_eq⟩
                rw [ite_eq_left_of_eq_true _ _ (eq_true hc'), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
              · have hne : v ≠ rsVy x a := by
                  intro hveq
                  apply hEq; apply Fin.ext
                  have hvval : v.val = N + u.val + a.val := congrArg Fin.val hveq
                  show a.val = v.val - N - u.val
                  rw [hvval, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
                simp [hEq, hne]
            rw [hsingle, sumNat_fin_single]
          · rw [dite_eq_right ha] at hadj; exact Bool.noConfusion hadj
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
          symm
          apply sumNat_eq_zero_of_all_zero; intro a _
          have hno : ¬ (A a = true ∧ v = rsVy x a) := by
            rintro ⟨hAa, hv_eq⟩
            apply hc
            have h1 := (rs_trivial_edges A x a hAa).1
            rw [rs_adj_of_lt A (rsVx_lt_rsVy x a)] at h1
            have hvN : N ≤ v.val := by
              rw [hv_eq]; show N ≤ N + u.val + a.val
              exact Nat.le_trans (Nat.le_add_right N u.val) (Nat.le_add_right _ _)
            have hv3 : v.val < 3 * N := by rw [hv_eq]; exact add_lt_three x a
            exact ⟨hu, hvN, hv3, hv_eq ▸ h1⟩
          simp [hno]
      rw [hrew, Q.sumNat_swap]
      unfold card
      apply Q.sumNat_eq_of_eq; intro a _
      cases hAa : A a
      · simp only [Bool.false_eq_true, false_and, ite_false]
        exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
      · simp only [true_and, ite_true]
        exact sumNat_fin_single (rsVy x a) 1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
      apply sumNat_eq_zero_of_all_zero; intro v _
      have hno : ¬ (u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N ∧ rsDirAdj N A u.val v.val = true) :=
        fun ⟨h, _⟩ => hu h
      simp [hno]
  -- Step 3: sum over u gives N * card A
  have houter : Q.sumNat (finList (6 * N)) (fun u => if u.val < N then card A else 0) = N * card A := by
    rw [sumNat_finList_eq_range (6 * N) (fun u => if u < N then card A else 0)]
    have hsplit : 6 * N = N + 5 * N := by
      change (1 + 5) * N = N + 5 * N
      rw [Nat.add_mul, Nat.one_mul]
    rw [hsplit, List.range_add, Q.sumNat_append]
    have hfirst : Q.sumNat (List.range N) (fun u => if u < N then card A else 0) = N * card A := by
      have h1 : Q.sumNat (List.range N) (fun u => if u < N then card A else 0) =
          Q.sumNat (List.range N) (fun _ => card A) := by
        apply Q.sumNat_eq_of_eq; intro u hu
        have hlt : u < N := List.mem_range.mp hu
        simp [hlt]
      rw [h1, Q.sumNat_const, List.length_range]
    have hsecond : Q.sumNat ((List.range (5 * N)).map (N + ·)) (fun u => if u < N then card A else 0) = 0 := by
      apply sumNat_eq_zero_of_all_zero; intro u hu
      rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
      have hnot : ¬ (N + k < N) := Nat.not_lt.mpr (Nat.le_add_right N k)
      simp [hnot]
    rw [hfirst, hsecond, Nat.add_zero]
  unfold unorderedTriangles
  have h1 := Q.sumNat_le_sumNat (finList (6 * N)) _ _ (fun u _ =>
    Q.sumNat_le_sumNat (finList (6 * N)) _ _ (fun v _ => hinner u v))
  rw [Q.sumNat_eq_of_eq _ _ _ (fun u _ => hmid u), houter] at h1
  exact h1

/-- Edge-disjointness lower bound: making `G_A` triangle-free requires deleting at least `N * |A|` edges. -/
theorem rs_removal_lower_bound {N : Nat} (A : Fin N → Bool)
    (G' : SimpleGraph (6 * N)) (htf : IsTriangleFree G') :
    N * card A ≤ removedEdges (ruzsaSzemerediGraph N A) G' := by
  let G := ruzsaSzemerediGraph N A
  let del : Fin (6 * N) → Fin (6 * N) → Nat := fun u v =>
    if u.val < v.val ∧ G.adj u v = true ∧ G'.adj u v = false then 1 else 0
  -- For every (x, a) with A a = true, at least one edge of the trivial triangle is deleted
  have htri_del : ∀ x a : Fin N, A a = true →
      1 ≤ del (rsVx x) (rsVy x a) + del (rsVy x a) (rsVz x a) + del (rsVx x) (rsVz x a) := by
    intro x a hAa
    have ⟨e1, e2, e3⟩ := rs_trivial_edges A x a hAa
    cases h1 : G'.adj (rsVx x) (rsVy x a)
    · have hd1 : del (rsVx x) (rsVy x a) = 1 := by
        dsimp only [del]
        have hc : (rsVx x).val < (rsVy x a).val ∧ G.adj (rsVx x) (rsVy x a) = true ∧ G'.adj (rsVx x) (rsVy x a) = false :=
          ⟨rsVx_lt_rsVy x a, e1, h1⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      rw [hd1]; exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _)
    · cases h2 : G'.adj (rsVy x a) (rsVz x a)
      · have hd2 : del (rsVy x a) (rsVz x a) = 1 := by
          dsimp only [del]
          have hc : (rsVy x a).val < (rsVz x a).val ∧ G.adj (rsVy x a) (rsVz x a) = true ∧ G'.adj (rsVy x a) (rsVz x a) = false :=
            ⟨rsVy_lt_rsVz x a, e2, h2⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        rw [hd2]; exact Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_add_right _ _)
      · cases h3 : G'.adj (rsVx x) (rsVz x a)
        · have hd3 : del (rsVx x) (rsVz x a) = 1 := by
            dsimp only [del]
            have hc : (rsVx x).val < (rsVz x a).val ∧ G.adj (rsVx x) (rsVz x a) = true ∧ G'.adj (rsVx x) (rsVz x a) = false :=
              ⟨rsVx_lt_rsVz x a, e3, h3⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          rw [hd3]; exact Nat.le_add_left 1 _
        · exact absurd ⟨h1, h2, h3⟩ (htf (rsVx x) (rsVy x a) (rsVz x a))
  -- Sum over x : Fin N, a : Fin N with A a = true
  have hsum_lb : N * card A ≤
      Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a => if A a then del (rsVx x) (rsVy x a) else 0)) +
      Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a => if A a then del (rsVy x a) (rsVz x a) else 0)) +
      Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a => if A a then del (rsVx x) (rsVz x a) else 0)) := by
    have hNA : N * card A = Q.sumNat (finList N) (fun _ => Q.sumNat (finList N) (fun a => if A a then 1 else 0)) := by
      rw [Q.sumNat_const, length_finList]; rfl
    rw [hNA, ← Q.sumNat_add, ← Q.sumNat_add]
    apply Q.sumNat_le_sumNat; intro x _
    rw [← Q.sumNat_add, ← Q.sumNat_add]
    apply Q.sumNat_le_sumNat; intro a _
    cases hAa : A a
    · exact Nat.le_refl 0
    · simp only [ite_true]
      exact htri_del x a hAa
  -- Inject each of the 3 edge families into its disjoint rectangular block
  have hXY : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a => if A a then del (rsVx x) (rsVy x a) else 0)) ≤
      Q.sumNat (finList (6 * N)) (fun u => Q.sumNat (finList (6 * N)) (fun v =>
        if u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N then del u v else 0)) := by
    have hrew : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a => if A a then del (rsVx x) (rsVy x a) else 0)) =
        Q.sumNat (finList (6 * N)) (fun u => Q.sumNat (finList (6 * N)) (fun v =>
          Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            if u = rsVx x ∧ v = rsVy x a ∧ A a = true then del u v else 0)))) := by
      symm
      rw [Q.sumNat_swap]
      have h1 : Q.sumNat (finList (6 * N)) (fun v => Q.sumNat (finList (6 * N)) (fun u =>
          Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            if u = rsVx x ∧ v = rsVy x a ∧ A a = true then del u v else 0)))) =
          Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            Q.sumNat (finList (6 * N)) (fun v => Q.sumNat (finList (6 * N)) (fun u =>
              if u = rsVx x ∧ v = rsVy x a ∧ A a = true then del u v else 0)))) := by
        have hs1 : ∀ v : Fin (6 * N),
            Q.sumNat (finList (6 * N)) (fun u => Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
              if u = rsVx x ∧ v = rsVy x a ∧ A a = true then del u v else 0))) =
            Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a => Q.sumNat (finList (6 * N)) (fun u =>
              if u = rsVx x ∧ v = rsVy x a ∧ A a = true then del u v else 0))) := by
          intro v; rw [Q.sumNat_swap]
          apply Q.sumNat_eq_of_eq; intro x _; exact Q.sumNat_swap _ _ _
        rw [Q.sumNat_eq_of_eq _ _ _ (fun v _ => hs1 v), Q.sumNat_swap]
        apply Q.sumNat_eq_of_eq; intro x _; exact Q.sumNat_swap _ _ _
      rw [h1]
      apply Q.sumNat_eq_of_eq; intro x _
      apply Q.sumNat_eq_of_eq; intro a _
      cases hAa : A a
      · simp only [Bool.false_eq_true, and_false, ite_false]
        apply sumNat_eq_zero_of_all_zero; intro v _
        exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
      · simp only [and_true, ite_true]
        have hinner_v : ∀ v : Fin (6 * N),
            Q.sumNat (finList (6 * N)) (fun u => if u = rsVx x ∧ v = rsVy x a then del u v else 0) =
            if v = rsVy x a then del (rsVx x) (rsVy x a) else 0 := by
          intro v
          by_cases hv : v = rsVy x a
          · subst hv; simp only [and_true, ite_true]
            have h2 : Q.sumNat (finList (6 * N)) (fun u => if u = rsVx x then del u (rsVy x a) else 0) =
                Q.sumNat (finList (6 * N)) (fun u => if u = rsVx x then del (rsVx x) (rsVy x a) else 0) := by
              apply Q.sumNat_eq_of_eq; intro u _
              by_cases hu : u = rsVx x
              · subst hu; simp
              · simp [hu]
            rw [h2, sumNat_fin_single]
          · simp only [hv, and_false, ite_false]
            exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
        rw [Q.sumNat_eq_of_eq _ _ _ (fun v _ => hinner_v v), sumNat_fin_single]
    rw [hrew]
    apply Q.sumNat_le_sumNat; intro u _
    apply Q.sumNat_le_sumNat; intro v _
    by_cases hblk : u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hblk)]
      -- At most one (x, a) satisfies u = rsVx x ∧ v = rsVy x a
      let x0 : Fin N := ⟨u.val, hblk.1⟩
      have hsum_x : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
          if u = rsVx x ∧ v = rsVy x a ∧ A a = true then del u v else 0)) ≤
          Q.sumNat (finList N) (fun x => if x = x0 then del u v else 0) := by
        apply Q.sumNat_le_sumNat; intro x _
        by_cases hx : x = x0
        · subst hx; simp only [ite_true]
          by_cases ha_ok : u.val ≤ v.val - N ∧ v.val - N - u.val < N
          · let a0 : Fin N := ⟨v.val - N - u.val, ha_ok.2⟩
            have hle_a : Q.sumNat (finList N) (fun a =>
                if u = rsVx x0 ∧ v = rsVy x0 a ∧ A a = true then del u v else 0) ≤
                Q.sumNat (finList N) (fun a => if a = a0 then del u v else 0) := by
              apply Q.sumNat_le_sumNat; intro a _
              by_cases hc : u = rsVx x0 ∧ v = rsVy x0 a ∧ A a = true
              · have ha_eq : a = a0 := by
                  apply Fin.ext
                  have hvval : v.val = N + u.val + a.val := congrArg Fin.val hc.2.1
                  show a.val = v.val - N - u.val
                  rw [hvval, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
                rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true ha_eq)]
                exact Nat.le_refl _
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact Nat.zero_le _
            rw [sumNat_fin_single] at hle_a
            exact hle_a
          · have h0 : Q.sumNat (finList N) (fun a =>
                if u = rsVx x0 ∧ v = rsVy x0 a ∧ A a = true then del u v else 0) = 0 := by
              apply sumNat_eq_zero_of_all_zero; intro a _
              have hno : ¬ (u = rsVx x0 ∧ v = rsVy x0 a ∧ A a = true) := by
                rintro ⟨_, hvy, _⟩
                have hvval : v.val = N + u.val + a.val := congrArg Fin.val hvy
                apply ha_ok
                have h1 : v.val - N = u.val + a.val := by rw [hvval, Nat.add_assoc, Nat.add_sub_cancel_left]
                rw [h1, Nat.add_sub_cancel_left]
                exact ⟨Nat.le_add_right u.val a.val, a.isLt⟩
              simp [hno]
            rw [h0]; exact Nat.zero_le _
        · simp only [hx, ite_false]
          have h0 : Q.sumNat (finList N) (fun a =>
              if u = rsVx x ∧ v = rsVy x a ∧ A a = true then del u v else 0) = 0 := by
            apply sumNat_eq_zero_of_all_zero; intro a _
            have hno : ¬ (u = rsVx x ∧ v = rsVy x a ∧ A a = true) := by
              rintro ⟨hux, _⟩
              exact hx (Fin.ext (congrArg Fin.val hux).symm)
            simp [hno]
          rw [h0]; exact Nat.le_refl 0
      rw [sumNat_fin_single] at hsum_x
      exact hsum_x
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hblk)]
      have h0 : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
          if u = rsVx x ∧ v = rsVy x a ∧ A a = true then del u v else 0)) = 0 := by
        apply sumNat_eq_zero_of_all_zero; intro x _
        apply sumNat_eq_zero_of_all_zero; intro a _
        have hno : ¬ (u = rsVx x ∧ v = rsVy x a ∧ A a = true) := by
          rintro ⟨hux, hvy, _⟩
          apply hblk
          refine ⟨by rw [hux]; exact x.isLt,
                  by rw [hvy]; show N ≤ N + x.val + a.val; exact Nat.le_trans (Nat.le_add_right N x.val) (Nat.le_add_right _ _),
                  by rw [hvy]; exact add_lt_three x a⟩
        simp [hno]
      rw [h0]; exact Nat.le_refl 0
  have hYZ : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a => if A a then del (rsVy x a) (rsVz x a) else 0)) ≤
      Q.sumNat (finList (6 * N)) (fun u => Q.sumNat (finList (6 * N)) (fun v =>
        if N ≤ u.val ∧ u.val < 3 * N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N then del u v else 0)) := by
    have hrew : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a => if A a then del (rsVy x a) (rsVz x a) else 0)) =
        Q.sumNat (finList (6 * N)) (fun u => Q.sumNat (finList (6 * N)) (fun v =>
          Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            if u = rsVy x a ∧ v = rsVz x a ∧ A a = true then del u v else 0)))) := by
      symm
      rw [Q.sumNat_swap]
      have h1 : Q.sumNat (finList (6 * N)) (fun v => Q.sumNat (finList (6 * N)) (fun u =>
          Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            if u = rsVy x a ∧ v = rsVz x a ∧ A a = true then del u v else 0)))) =
          Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            Q.sumNat (finList (6 * N)) (fun v => Q.sumNat (finList (6 * N)) (fun u =>
              if u = rsVy x a ∧ v = rsVz x a ∧ A a = true then del u v else 0)))) := by
        have hs1 : ∀ v : Fin (6 * N),
            Q.sumNat (finList (6 * N)) (fun u => Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
              if u = rsVy x a ∧ v = rsVz x a ∧ A a = true then del u v else 0))) =
            Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a => Q.sumNat (finList (6 * N)) (fun u =>
              if u = rsVy x a ∧ v = rsVz x a ∧ A a = true then del u v else 0))) := by
          intro v; rw [Q.sumNat_swap]
          apply Q.sumNat_eq_of_eq; intro x _; exact Q.sumNat_swap _ _ _
        rw [Q.sumNat_eq_of_eq _ _ _ (fun v _ => hs1 v), Q.sumNat_swap]
        apply Q.sumNat_eq_of_eq; intro x _; exact Q.sumNat_swap _ _ _
      rw [h1]
      apply Q.sumNat_eq_of_eq; intro x _
      apply Q.sumNat_eq_of_eq; intro a _
      cases hAa : A a
      · simp only [Bool.false_eq_true, and_false, ite_false]
        apply sumNat_eq_zero_of_all_zero; intro v _
        exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
      · simp only [and_true, ite_true]
        have hinner_v : ∀ v : Fin (6 * N),
            Q.sumNat (finList (6 * N)) (fun u => if u = rsVy x a ∧ v = rsVz x a then del u v else 0) =
            if v = rsVz x a then del (rsVy x a) (rsVz x a) else 0 := by
          intro v
          by_cases hv : v = rsVz x a
          · subst hv; simp only [and_true, ite_true]
            have h2 : Q.sumNat (finList (6 * N)) (fun u => if u = rsVy x a then del u (rsVz x a) else 0) =
                Q.sumNat (finList (6 * N)) (fun u => if u = rsVy x a then del (rsVy x a) (rsVz x a) else 0) := by
              apply Q.sumNat_eq_of_eq; intro u _
              by_cases hu : u = rsVy x a
              · subst hu; simp
              · simp [hu]
            rw [h2, sumNat_fin_single]
          · simp only [hv, and_false, ite_false]
            exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
        rw [Q.sumNat_eq_of_eq _ _ _ (fun v _ => hinner_v v), sumNat_fin_single]
    rw [hrew]
    apply Q.sumNat_le_sumNat; intro u _
    apply Q.sumNat_le_sumNat; intro v _
    by_cases hblk : N ≤ u.val ∧ u.val < 3 * N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hblk)]
      -- Unique recovery: a = (v - 3N) - (u - N), x = (u - N) - a
      let y := u.val - N
      let z := v.val - 3 * N
      let aNat := z - y
      let xNat := y - aNat
      by_cases hrec : aNat < N ∧ xNat < N
      · let x0 : Fin N := ⟨xNat, hrec.2⟩
        let a0 : Fin N := ⟨aNat, hrec.1⟩
        have hle : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            if u = rsVy x a ∧ v = rsVz x a ∧ A a = true then del u v else 0)) ≤
            Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
              if x = x0 ∧ a = a0 then del u v else 0)) := by
          apply Q.sumNat_le_sumNat; intro x _
          apply Q.sumNat_le_sumNat; intro a _
          by_cases hc : u = rsVy x a ∧ v = rsVz x a ∧ A a = true
          · have huval : u.val = N + x.val + a.val := congrArg Fin.val hc.1
            have hvval : v.val = 3 * N + x.val + 2 * a.val := congrArg Fin.val hc.2.1
            have hy_eq : y = x.val + a.val := by dsimp only [y]; rw [huval, Nat.add_assoc, Nat.add_sub_cancel_left]
            have hz_eq : z = x.val + 2 * a.val := by dsimp only [z]; rw [hvval, Nat.add_assoc, Nat.add_sub_cancel_left]
            have ha_eq : a = a0 := by
              apply Fin.ext; show a.val = z - y
              rw [hy_eq, hz_eq, Nat.two_mul, ← Nat.add_assoc, Nat.add_sub_cancel_left]
            have hx_eq : x = x0 := by
              apply Fin.ext; show x.val = y - aNat
              have haN : aNat = a.val := (congrArg Fin.val ha_eq).symm
              rw [hy_eq, haN, Nat.add_sub_cancel]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true ⟨hx_eq, ha_eq⟩)]
            exact Nat.le_refl _
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact Nat.zero_le _
        have hsingle : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            if x = x0 ∧ a = a0 then del u v else 0)) = del u v := by
          have h1 : ∀ x : Fin N,
              Q.sumNat (finList N) (fun a => if x = x0 ∧ a = a0 then del u v else 0) =
              if x = x0 then del u v else 0 := by
            intro x
            by_cases hx : x = x0
            · subst hx; simp only [true_and, ite_true]; exact sumNat_fin_single a0 (del u v)
            · simp only [hx, false_and, ite_false]; exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
          rw [Q.sumNat_eq_of_eq _ _ _ (fun x _ => h1 x), sumNat_fin_single]
        rw [hsingle] at hle
        exact hle
      · have h0 : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            if u = rsVy x a ∧ v = rsVz x a ∧ A a = true then del u v else 0)) = 0 := by
          apply sumNat_eq_zero_of_all_zero; intro x _
          apply sumNat_eq_zero_of_all_zero; intro a _
          have hno : ¬ (u = rsVy x a ∧ v = rsVz x a ∧ A a = true) := by
            rintro ⟨huy, hvz, _⟩
            have huval : u.val = N + x.val + a.val := congrArg Fin.val huy
            have hvval : v.val = 3 * N + x.val + 2 * a.val := congrArg Fin.val hvz
            have hy_eq : y = x.val + a.val := by dsimp only [y]; rw [huval, Nat.add_assoc, Nat.add_sub_cancel_left]
            have hz_eq : z = x.val + 2 * a.val := by dsimp only [z]; rw [hvval, Nat.add_assoc, Nat.add_sub_cancel_left]
            have haN : aNat = a.val := by
              dsimp only [aNat]; rw [hy_eq, hz_eq, Nat.two_mul, ← Nat.add_assoc, Nat.add_sub_cancel_left]
            have hxN : xNat = x.val := by
              dsimp only [xNat]; rw [hy_eq, haN, Nat.add_sub_cancel]
            exact hrec ⟨haN ▸ a.isLt, hxN ▸ x.isLt⟩
          simp [hno]
        rw [h0]; exact Nat.zero_le _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hblk)]
      have h0 : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
          if u = rsVy x a ∧ v = rsVz x a ∧ A a = true then del u v else 0)) = 0 := by
        apply sumNat_eq_zero_of_all_zero; intro x _
        apply sumNat_eq_zero_of_all_zero; intro a _
        have hno : ¬ (u = rsVy x a ∧ v = rsVz x a ∧ A a = true) := by
          rintro ⟨huy, hvz, _⟩
          apply hblk
          refine ⟨by rw [huy]; show N ≤ N + x.val + a.val; exact Nat.le_trans (Nat.le_add_right N x.val) (Nat.le_add_right _ _),
                  by rw [huy]; exact add_lt_three x a,
                  by rw [hvz]; show 3 * N ≤ 3 * N + x.val + 2 * a.val; exact Nat.le_trans (Nat.le_add_right (3 * N) x.val) (Nat.le_add_right _ _),
                  v.isLt⟩
        simp [hno]
      rw [h0]; exact Nat.le_refl 0
  have hXZ : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a => if A a then del (rsVx x) (rsVz x a) else 0)) ≤
      Q.sumNat (finList (6 * N)) (fun u => Q.sumNat (finList (6 * N)) (fun v =>
        if u.val < N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N then del u v else 0)) := by
    have hrew : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a => if A a then del (rsVx x) (rsVz x a) else 0)) =
        Q.sumNat (finList (6 * N)) (fun u => Q.sumNat (finList (6 * N)) (fun v =>
          Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            if u = rsVx x ∧ v = rsVz x a ∧ A a = true then del u v else 0)))) := by
      symm
      rw [Q.sumNat_swap]
      have h1 : Q.sumNat (finList (6 * N)) (fun v => Q.sumNat (finList (6 * N)) (fun u =>
          Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            if u = rsVx x ∧ v = rsVz x a ∧ A a = true then del u v else 0)))) =
          Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            Q.sumNat (finList (6 * N)) (fun v => Q.sumNat (finList (6 * N)) (fun u =>
              if u = rsVx x ∧ v = rsVz x a ∧ A a = true then del u v else 0)))) := by
        have hs1 : ∀ v : Fin (6 * N),
            Q.sumNat (finList (6 * N)) (fun u => Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
              if u = rsVx x ∧ v = rsVz x a ∧ A a = true then del u v else 0))) =
            Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a => Q.sumNat (finList (6 * N)) (fun u =>
              if u = rsVx x ∧ v = rsVz x a ∧ A a = true then del u v else 0))) := by
          intro v; rw [Q.sumNat_swap]
          apply Q.sumNat_eq_of_eq; intro x _; exact Q.sumNat_swap _ _ _
        rw [Q.sumNat_eq_of_eq _ _ _ (fun v _ => hs1 v), Q.sumNat_swap]
        apply Q.sumNat_eq_of_eq; intro x _; exact Q.sumNat_swap _ _ _
      rw [h1]
      apply Q.sumNat_eq_of_eq; intro x _
      apply Q.sumNat_eq_of_eq; intro a _
      cases hAa : A a
      · simp only [Bool.false_eq_true, and_false, ite_false]
        apply sumNat_eq_zero_of_all_zero; intro v _
        exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
      · simp only [and_true, ite_true]
        have hinner_v : ∀ v : Fin (6 * N),
            Q.sumNat (finList (6 * N)) (fun u => if u = rsVx x ∧ v = rsVz x a then del u v else 0) =
            if v = rsVz x a then del (rsVx x) (rsVz x a) else 0 := by
          intro v
          by_cases hv : v = rsVz x a
          · subst hv; simp only [and_true, ite_true]
            have h2 : Q.sumNat (finList (6 * N)) (fun u => if u = rsVx x then del u (rsVz x a) else 0) =
                Q.sumNat (finList (6 * N)) (fun u => if u = rsVx x then del (rsVx x) (rsVz x a) else 0) := by
              apply Q.sumNat_eq_of_eq; intro u _
              by_cases hu : u = rsVx x
              · subst hu; simp
              · simp [hu]
            rw [h2, sumNat_fin_single]
          · simp only [hv, and_false, ite_false]
            exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
        rw [Q.sumNat_eq_of_eq _ _ _ (fun v _ => hinner_v v), sumNat_fin_single]
    rw [hrew]
    apply Q.sumNat_le_sumNat; intro u _
    apply Q.sumNat_le_sumNat; intro v _
    by_cases hblk : u.val < N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hblk)]
      let x0 : Fin N := ⟨u.val, hblk.1⟩
      let aNat := (v.val - 3 * N - u.val) / 2
      by_cases ha_lt : aNat < N
      · let a0 : Fin N := ⟨aNat, ha_lt⟩
        have hle : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            if u = rsVx x ∧ v = rsVz x a ∧ A a = true then del u v else 0)) ≤
            Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
              if x = x0 ∧ a = a0 then del u v else 0)) := by
          apply Q.sumNat_le_sumNat; intro x _
          apply Q.sumNat_le_sumNat; intro a _
          by_cases hc : u = rsVx x ∧ v = rsVz x a ∧ A a = true
          · have hx_eq : x = x0 := Fin.ext (congrArg Fin.val hc.1).symm
            have hvval : v.val = 3 * N + u.val + 2 * a.val := by
              have := congrArg Fin.val hc.2.1; rw [hx_eq] at this; exact this
            have ha_eq : a = a0 := by
              apply Fin.ext; show a.val = (v.val - 3 * N - u.val) / 2
              rw [hvval, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
                  Nat.mul_div_cancel_left a.val (Nat.succ_pos 1)]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true ⟨hx_eq, ha_eq⟩)]
            exact Nat.le_refl _
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact Nat.zero_le _
        have hsingle : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            if x = x0 ∧ a = a0 then del u v else 0)) = del u v := by
          have h1 : ∀ x : Fin N,
              Q.sumNat (finList N) (fun a => if x = x0 ∧ a = a0 then del u v else 0) =
              if x = x0 then del u v else 0 := by
            intro x
            by_cases hx : x = x0
            · subst hx; simp only [true_and, ite_true]; exact sumNat_fin_single a0 (del u v)
            · simp only [hx, false_and, ite_false]; exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
          rw [Q.sumNat_eq_of_eq _ _ _ (fun x _ => h1 x), sumNat_fin_single]
        rw [hsingle] at hle
        exact hle
      · have h0 : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
            if u = rsVx x ∧ v = rsVz x a ∧ A a = true then del u v else 0)) = 0 := by
          apply sumNat_eq_zero_of_all_zero; intro x _
          apply sumNat_eq_zero_of_all_zero; intro a _
          have hno : ¬ (u = rsVx x ∧ v = rsVz x a ∧ A a = true) := by
            rintro ⟨hux, hvz, _⟩
            have huval : u.val = x.val := congrArg Fin.val hux
            have hvval : v.val = 3 * N + x.val + 2 * a.val := congrArg Fin.val hvz
            have haN : aNat = a.val := by
              dsimp only [aNat]
              rw [hvval, huval, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
                  Nat.mul_div_cancel_left a.val (Nat.succ_pos 1)]
            exact ha_lt (haN ▸ a.isLt)
          simp [hno]
        rw [h0]; exact Nat.zero_le _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hblk)]
      have h0 : Q.sumNat (finList N) (fun x => Q.sumNat (finList N) (fun a =>
          if u = rsVx x ∧ v = rsVz x a ∧ A a = true then del u v else 0)) = 0 := by
        apply sumNat_eq_zero_of_all_zero; intro x _
        apply sumNat_eq_zero_of_all_zero; intro a _
        have hno : ¬ (u = rsVx x ∧ v = rsVz x a ∧ A a = true) := by
          rintro ⟨hux, hvz, _⟩
          apply hblk
          refine ⟨by rw [hux]; exact x.isLt,
                  by rw [hvz]; show 3 * N ≤ 3 * N + x.val + 2 * a.val; exact Nat.le_trans (Nat.le_add_right (3 * N) x.val) (Nat.le_add_right _ _),
                  v.isLt⟩
        simp [hno]
      rw [h0]; exact Nat.le_refl 0
  -- Combine the 3 disjoint rectangular blocks into removedEdges G G'
  have hdisj :
      Q.sumNat (finList (6 * N)) (fun u => Q.sumNat (finList (6 * N)) (fun v =>
        if u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N then del u v else 0)) +
      Q.sumNat (finList (6 * N)) (fun u => Q.sumNat (finList (6 * N)) (fun v =>
        if N ≤ u.val ∧ u.val < 3 * N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N then del u v else 0)) +
      Q.sumNat (finList (6 * N)) (fun u => Q.sumNat (finList (6 * N)) (fun v =>
        if u.val < N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N then del u v else 0)) ≤
      removedEdges G G' := by
    rw [← Q.sumNat_add, ← Q.sumNat_add]
    unfold removedEdges
    apply Q.sumNat_le_sumNat; intro u _
    rw [← Q.sumNat_add, ← Q.sumNat_add]
    apply Q.sumNat_le_sumNat; intro v _
    by_cases h1 : u.val < N ∧ N ≤ v.val ∧ v.val < 3 * N
    · have hno2 : ¬ (N ≤ u.val ∧ u.val < 3 * N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N) := fun ⟨h, _⟩ => Nat.not_lt.mpr h h1.1
      have hno3 : ¬ (u.val < N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N) := fun ⟨_, h, _⟩ => Nat.not_lt.mpr h h1.2.2
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false hno2),
          ite_eq_right_of_eq_false _ _ (eq_false hno3), Nat.add_zero]
      exact Nat.le_refl _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), Nat.zero_add]
      by_cases h2 : N ≤ u.val ∧ u.val < 3 * N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N
      · have hno3 : ¬ (u.val < N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N) := fun ⟨h, _⟩ => Nat.not_lt.mpr h2.1 h
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_right_of_eq_false _ _ (eq_false hno3), Nat.add_zero]
        exact Nat.le_refl _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), Nat.zero_add]
        by_cases h3 : u.val < N ∧ 3 * N ≤ v.val ∧ v.val < 6 * N
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]; exact Nat.le_refl _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]; exact Nat.zero_le _
  exact Nat.le_trans hsum_lb (Nat.le_trans (Nat.add_le_add (Nat.add_le_add hXY hYZ) hXZ) hdisj)

/-! ### THEOREM 3: Roth's Theorem on 3-Term Arithmetic Progressions (1953) -/

/-- Explicit computable threshold `N0(α)` for Roth's Theorem. -/
def rothThreshold (α : Q) : Nat :=
  let δ := triangleRemovalDelta (α / Q.ofNat 72)
  Q.ceilNat (1 / (Q.ofNat 216 * δ)) + 1

theorem rothThreshold_pos (α : Q) : 0 < rothThreshold α := Nat.succ_pos _

/-- **THEOREM 3 (Roth's Theorem on 3-Term Arithmetic Progressions, 1953):**
For every rational density `α > 0`, for all `N ≥ rothThreshold α`, and every subset
`A ⊆ Fin N` of size `|A| ≥ α * N`, `A` contains a non-trivial 3-term arithmetic
progression `a < b < c` with `a + c = 2b`. -/
theorem roth_3ap_theorem {α : Q} (hα : 0 < α) {N : Nat} (hN : rothThreshold α ≤ N)
    (A : Fin N → Bool) (hdense : α * Q.ofNat N ≤ cardQ A) :
    HasNonTrivial3AP A := by
  apply hasNonTrivial3AP_of_not_not
  intro hfree
  have hNpos : 0 < N := Nat.lt_of_lt_of_le (rothThreshold_pos α) hN
  have hNqpos : 0 < Q.ofNat N := Q.ofNat_pos hNpos
  let ε : Q := α / Q.ofNat 72
  have h72 : (0 : Q) < Q.ofNat 72 := Q.ofNat_pos (Nat.succ_pos 71)
  have hε : 0 < ε := Q.div_pos hα h72
  let δ : Q := triangleRemovalDelta ε
  have hδ : 0 < δ := triangleRemovalDelta_pos hε
  have h216 : (0 : Q) < Q.ofNat 216 := Q.ofNat_pos (Nat.succ_pos 215)
  have h216δ : 0 < Q.ofNat 216 * δ := Q.mul_pos h216 hδ
  -- Show unorderedTriangles G_A ≤ δ * (6 * N)^3
  let G := ruzsaSzemerediGraph N A
  have htri_le_N2 : unorderedTriangles G ≤ N * N :=
    Nat.le_trans (rs_triangles_le_of_3ap_free A hfree) (Nat.mul_le_mul_left N (card_le_n A))
  have hN_gt : 1 / (Q.ofNat 216 * δ) < Q.ofNat N := by
    have h1 : 1 / (Q.ofNat 216 * δ) < Q.ofNat (Q.ceilNat (1 / (Q.ofNat 216 * δ))) := Q.lt_ceilNat _
    have h2 : Q.ceilNat (1 / (Q.ofNat 216 * δ)) ≤ N :=
      Nat.le_trans (Nat.le_succ _) hN
    exact Q.lt_of_lt_of_le h1 ((Q.ofNat_le _ _).mpr h2)
  have h1_le : (1 : Q) ≤ Q.ofNat 216 * δ * Q.ofNat N := by
    have hlt := (Q.div_lt_iff h216δ).mp hN_gt
    rw [Q.mul_comm] at hlt
    exact Q.le_of_lt hlt
  have htri_bound : Q.ofNat (unorderedTriangles G) ≤
      δ * (Q.ofNat (6 * N) * Q.ofNat (6 * N) * Q.ofNat (6 * N)) := by
    have hN2_nn : 0 ≤ Q.ofNat N * Q.ofNat N := Q.mul_nonneg (Q.ofNat_nonneg N) (Q.ofNat_nonneg N)
    have hmul := Q.mul_le_mul_of_nonneg_right h1_le hN2_nn
    rw [Q.one_mul] at hmul
    have hrhs_eq : Q.ofNat 216 * δ * Q.ofNat N * (Q.ofNat N * Q.ofNat N) =
        δ * (Q.ofNat (6 * N) * Q.ofNat (6 * N) * Q.ofNat (6 * N)) := by
      rw [Q.ofNat_mul]
      have h216_eq : Q.ofNat 216 = Q.ofNat 6 * Q.ofNat 6 * Q.ofNat 6 := by
        rw [← Q.ofNat_mul, ← Q.ofNat_mul]
      rw [h216_eq]
      ac_rfl
    rw [hrhs_eq] at hmul
    have hleN2 : Q.ofNat (unorderedTriangles G) ≤ Q.ofNat N * Q.ofNat N := by
      rw [← Q.ofNat_mul]; exact (Q.ofNat_le _ _).mpr htri_le_N2
    exact Q.le_trans hleN2 hmul
  -- Apply Triangle Removal Lemma to G_A with ε = α / 72
  rcases triangle_removal_lemma hε G htri_bound with ⟨G', _, htf, hrem_ub⟩
  -- Lower bound from edge-disjoint trivial triangles: α * N^2 ≤ removedEdges G G'
  have hrem_lb : α * (Q.ofNat N * Q.ofNat N) ≤ Q.ofNat (removedEdges G G') := by
    have h1 : Q.ofNat (N * card A) ≤ Q.ofNat (removedEdges G G') :=
      (Q.ofNat_le _ _).mpr (rs_removal_lower_bound A G' htf)
    rw [Q.ofNat_mul] at h1
    have h2 : α * (Q.ofNat N * Q.ofNat N) ≤ Q.ofNat N * cardQ A := by
      have hm := Q.mul_le_mul_of_nonneg_left hdense (Q.ofNat_nonneg N)
      have hre : Q.ofNat N * (α * Q.ofNat N) = α * (Q.ofNat N * Q.ofNat N) := by ac_rfl
      rw [hre] at hm
      exact hm
    exact Q.le_trans h2 h1
  -- Upper bound simplifies to (α / 2) * N^2
  have hrem_ub' : Q.ofNat (removedEdges G G') ≤ (α / Q.ofNat 2) * (Q.ofNat N * Q.ofNat N) := by
    have heq : ε * (Q.ofNat (6 * N) * Q.ofNat (6 * N)) = (α / Q.ofNat 2) * (Q.ofNat N * Q.ofNat N) := by
      dsimp only [ε]
      rw [Q.ofNat_mul]
      have h36 : Q.ofNat 6 * Q.ofNat 6 = Q.ofNat 36 := (Q.ofNat_mul 6 6).symm
      have h72_eq : Q.ofNat 72 = Q.ofNat 2 * Q.ofNat 36 := (Q.ofNat_mul 2 36).symm
      have h36_ne : Q.ofNat 36 ≠ 0 := Q.ofNat_ne_zero (Nat.succ_pos 35)
      have h2_ne : Q.ofNat 2 ≠ 0 := Q.ofNat_ne_zero (Nat.succ_pos 1)
      have hs1 : α / Q.ofNat 72 * (Q.ofNat 6 * Q.ofNat N * (Q.ofNat 6 * Q.ofNat N)) =
          (α / Q.ofNat 72 * (Q.ofNat 6 * Q.ofNat 6)) * (Q.ofNat N * Q.ofNat N) := by ac_rfl
      rw [hs1, h36, h72_eq, ← Q.div_div α (Q.ofNat 2) (Q.ofNat 36) h2_ne h36_ne,
          Q.div_mul_cancel _ h36_ne]
    rw [heq] at hrem_ub
    exact hrem_ub
  -- Contradiction: α * N^2 ≤ (α / 2) * N^2 with α * N^2 > 0
  have hcontra : α * (Q.ofNat N * Q.ofNat N) ≤ (α / Q.ofNat 2) * (Q.ofNat N * Q.ofNat N) :=
    Q.le_trans hrem_lb hrem_ub'
  have hstrict : (α / Q.ofNat 2) * (Q.ofNat N * Q.ofNat N) < α * (Q.ofNat N * Q.ofNat N) := by
    have hhalf_lt : α / Q.ofNat 2 < α := by
      rw [Q.div_lt_iff (Q.ofNat_pos (Nat.succ_pos 1))]
      have h1lt2 : (1 : Q) < Q.ofNat 2 := (Q.ofNat_lt 1 2).mpr (Nat.lt_succ_self 1)
      have hm := Q.mul_lt_mul_of_pos_left h1lt2 hα
      rw [Q.mul_one] at hm
      exact hm
    exact Q.mul_lt_mul_of_pos_right hhalf_lt (Q.mul_pos hNqpos hNqpos)
  exact Q.not_lt_of_le hcontra hstrict

/-- Constructive witness form of Roth's Theorem: `find3AP A` is guaranteed to return
an explicit triple `(a, b, c)` with `a < b < c` and `a + c = 2b`. -/
theorem roth_3ap_constructive_witness {α : Q} (hα : 0 < α) {N : Nat} (hN : rothThreshold α ≤ N)
    (A : Fin N → Bool) (hdense : α * Q.ofNat N ≤ cardQ A) :
    ∃ a b c : Fin N, find3AP A = some (a, b, c) ∧
      A a = true ∧ A b = true ∧ A c = true ∧
      a.val < b.val ∧ b.val < c.val ∧ a.val + c.val = 2 * b.val := by
  have h3ap : HasNonTrivial3AP A := roth_3ap_theorem hα hN A hdense
  match hf : find3AP A with
  | none => exact absurd h3ap (find3AP_none hf)
  | some (a, b, c) =>
    have hf' := hf
    unfold find3AP at hf'
    have hchk := List.find?_some hf'
    exact ⟨a, b, c, rfl, (check3AP_iff A a b c).mp hchk⟩

end Regularity
