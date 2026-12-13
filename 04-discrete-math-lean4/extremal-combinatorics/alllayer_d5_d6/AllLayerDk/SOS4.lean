-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import AllLayerDk.Combinatorics

/-!
# Exact 4-Vertex Sum-of-Squares Certificates for `Λ₅`-Free and `Λ₆`-Free Families

Choice-free (`Init`-only, zero Mathlib) finite-`n` sum-of-squares engine on
2-colored graphs `(col : Nat → Bool, edge : Nat → Nat → Bool)` over any `Nodup`
vertex list `U` of length `m ≥ 4`:

1. Kernel-decided pointwise verification over all `2^10 = 1,024` labeled
   4-vertex 2-colored graphs of:
   - The 5-square integer certificate for `Φ₅` (`9 / 4` exact bound, diagonal error `1 / (2(m - 3))`).
   - The 2-square integer certificate for `Ψ₆` (`81 / 32` exact bound, diagonal error `25 / (72(m - 3))`).
2. Exact finite-`m` square-expansion identity over ordered pairs/triples/quads in `U`
   and bijection with 24 permutations of each 4-subset `Q ∈ kSubsets U 4`.
3. Resulting finite-`m` rational average bounds `phi5_avg_bound` and `psi6_avg_bound`.
-/

namespace AllLayerDk

/-! ## Integer Sums & Exact Finite Square Expansion -/

/-- Exact integer sum over a list. -/
def sumInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumInt xs f

theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl
theorem sumInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumInt (x :: xs) f = f x + sumInt xs f := rfl

theorem sumInt_append {α : Type} (xs ys : List α) (f : α → Int) :
    sumInt (xs ++ ys) f = sumInt xs f + sumInt ys f := by
  induction xs with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [List.cons_append, sumInt, ih]; omega

theorem sumInt_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    sumInt (xs.map g) f = sumInt xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumInt, ih]

theorem sumInt_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    sumInt (xs.flatMap g) f = sumInt xs (fun x => sumInt (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, sumInt_append, sumInt, ih]

theorem sumInt_add {α : Type} (xs : List α) (f g : α → Int) :
    sumInt xs (fun x => f x + g x) = sumInt xs f + sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumInt, ih]; omega

theorem sumInt_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumInt xs (fun x => c * f x) = c * sumInt xs f := by
  induction xs with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    sumInt xs (fun x => f x * c) = sumInt xs f * c := by
  induction xs with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [sumInt, ih, Int.add_mul]

theorem sumInt_const {α : Type} (xs : List α) (c : Int) :
    sumInt xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt, List.length_cons, ih]
    rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, Int.add_comm]

theorem sumInt_congr {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x, x ∈ xs → f x = g x) : sumInt xs f = sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumInt, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumInt_le_sumInt {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x, x ∈ xs → f x ≤ g x) : sumInt xs f ≤ sumInt xs g := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumInt]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumInt_nonneg {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x, x ∈ xs → 0 ≤ f x) : 0 ≤ sumInt xs f := by
  have := sumInt_le_sumInt (xs := xs) (f := fun _ => (0 : Int)) (g := f) h
  rw [sumInt_const, Int.mul_zero] at this; exact this

theorem sumInt_perm {α : Type} {xs ys : List α} (hp : xs.Perm ys) (f : α → Int) :
    sumInt xs f = sumInt ys f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumInt, ih]
  | swap x y l => simp only [sumInt]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumInt_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumInt xs (fun x => sumInt ys (fun y => f x y)) =
    sumInt ys (fun y => sumInt xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [sumInt]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [sumInt, ← ih]; omega
  | cons x xs ih =>
    simp only [sumInt, ih, ← sumInt_add]

theorem sumInt_eq_sumQ {α : Type} (xs : List α) (f : α → Int) :
    Q.ofInt (sumInt xs f) ≈ sumQ xs (fun x => Q.ofInt (f x)) := by
  induction xs with
  | nil => exact Q.eq_refl 0
  | cons x xs ih =>
    simp only [sumInt, sumQ]
    exact Q.eq_trans (Q.ofInt_add (f x) (sumInt xs f)) (Q.add_congr (Q.eq_refl _) ih)

/-- Exact finite square expansion on any `Nodup` list `L : List Nat`:
    `(∑_{w ∈ L} f w)² = ∑_{w1 ∈ L} ∑_{w2 ∈ L.erase w1} f w1 * f w2 + ∑_{w ∈ L} f w * f w`. -/
theorem sumInt_sq_expand {L : List Nat} (_hL : L.Nodup) (f : Nat → Int) :
    sumInt L f * sumInt L f =
    sumInt L (fun w1 => sumInt (L.erase w1) (fun w2 => f w1 * f w2)) +
    sumInt L (fun w => f w * f w) := by
  have hprod : sumInt L f * sumInt L f = sumInt L (fun w1 => sumInt L (fun w2 => f w1 * f w2)) := by
    rw [← sumInt_mul_right]
    refine sumInt_congr (fun w1 _ => ?_)
    rw [sumInt_mul_left]
  rw [hprod, ← sumInt_add]
  refine sumInt_congr (fun w1 hw1 => ?_)
  have hp : L.Perm (w1 :: L.erase w1) := perm_cons_erase' hw1
  rw [sumInt_perm hp, sumInt_cons, Int.add_comm]

theorem sumInt_sq_nonneg {L : List Nat} (hL : L.Nodup) (f : Nat → Int) :
    0 ≤ sumInt L (fun w1 => sumInt (L.erase w1) (fun w2 => f w1 * f w2)) +
        sumInt L (fun w => f w * f w) := by
  rw [← sumInt_sq_expand hL f]
  cases sumInt L f with
  | ofNat n => exact Int.natCast_nonneg _
  | negSucc n => exact Int.natCast_nonneg _

/-! ## Flag & Score Definitions on 4-Vertex 2-Colored Graphs -/

/-- Boolean to `Nat` indicator (`true ↦ 1`, `false ↦ 0`). -/
def bNat (b : Bool) : Nat := if b then 1 else 0

/-- 2-colored edge-pair type index `0..7` from `(c_u, c_v, e_uv)`. -/
def typeIdx (cu cv euv : Bool) : Nat :=
  4 * bNat cu + 2 * bNat cv + bNat euv

/-- Flag index `0..7` of vertex `w` relative to ordered pair `(u, v)`. -/
def flagIdx (cw euw evw : Bool) : Nat :=
  4 * bNat cw + 2 * bNat euw + bNat evw

/-- Single-triple score `96 * Φ₅(s)` for `s = c_i + c_j + c_k + e_ij + e_ik + e_jk`:
    `s = 4 ↦ 224 (= 96 * 7/3)`, `s = 5 ↦ 160 (= 96 * 5/3)`, otherwise `192 (= 96 * 2)`. -/
def phi5Scaled (s : Nat) : Int :=
  if s == 4 then 224 else if s == 5 then 160 else 192

/-- Integer certificate vector evaluation for the 5-square `D₅` certificate (weights scaled by `4`):
    returns `4 * ∑_j w_j * r_j[f1] * r_j[f2]` for ordered pair type `t` and flags `f1, f2`. -/
def cert5Pair (t f1 f2 : Nat) : Int :=
  -- t = typeIdx cu cv euv:
  -- (0,0,1) = 1: weight 1 (scaled 4 * 1/4), r = [0,0,0,1,0,0,0,-1]
  -- (0,1,1) = 3: weight 2 (scaled 4 * 1/2), r = [0,0,0,1,0,0,-1,0]
  -- (1,1,0) = 6: weight 1, r1 = [0,0,0,0,0,1,-1,0]; weight 1, r2 = [0,0,0,1,-1,0,0,0]
  -- (1,1,1) = 7: weight 1, r = [0,0,0,0,-1,0,0,1]
  if t == 1 then
    let r (f : Nat) : Int := if f == 3 then 1 else if f == 7 then -1 else 0
    r f1 * r f2
  else if t == 3 then
    let r (f : Nat) : Int := if f == 3 then 1 else if f == 6 then -1 else 0
    2 * (r f1 * r f2)
  else if t == 6 then
    let r1 (f : Nat) : Int := if f == 5 then 1 else if f == 6 then -1 else 0
    let r2 (f : Nat) : Int := if f == 3 then 1 else if f == 4 then -1 else 0
    r1 f1 * r1 f2 + r2 f1 * r2 f2
  else if t == 7 then
    let r (f : Nat) : Int := if f == 4 then -1 else if f == 7 then 1 else 0
    r f1 * r f2
  else 0

/-- Integer certificate vector evaluation for the 2-square `D₆` certificate (weights scaled by `288`):
    returns `288 * ∑_j w_j * r_j[f1] * r_j[f2]`. -/
def cert6Pair (t f1 f2 : Nat) : Int :=
  -- (1,1,0) = 6: weight 1 (scaled 288 * 1/288), r = [0,0,0,10,9,0,0,-9]
  -- (1,1,1) = 7: weight 99 (scaled 288 * 11/32), r = [0,0,0,0,0,1,-1,0]
  if t == 6 then
    let r (f : Nat) : Int := if f == 3 then 10 else if f == 4 then 9 else if f == 7 then -9 else 0
    r f1 * r f2
  else if t == 7 then
    let r (f : Nat) : Int := if f == 5 then 1 else if f == 6 then -1 else 0
    99 * (r f1 * r f2)
  else 0

/-- Diagonal entry of `cert5Pair` is always `≤ 2`. -/
theorem cert5Pair_diag_le (t f : Nat) : cert5Pair t f f ≤ 2 := by
  unfold cert5Pair
  cases (t == 1)
  · cases (t == 3)
    · cases (t == 6)
      · cases (t == 7)
        · simp only [Bool.false_eq_true, ↓reduceIte]; decide
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases (f == 4) <;> cases (f == 7) <;> decide
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h5 : f = 5
        · subst h5; decide
        · by_cases h6 : f = 6
          · subst h6; decide
          · by_cases h3 : f = 3
            · subst h3; decide
            · by_cases h4 : f = 4
              · subst h4; decide
              · have hf3 : (f == 3) = false := beq_false_of_ne h3
                have hf4 : (f == 4) = false := beq_false_of_ne h4
                have hf5 : (f == 5) = false := beq_false_of_ne h5
                have hf6 : (f == 6) = false := beq_false_of_ne h6
                simp [hf3, hf4, hf5, hf6]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (f == 3) <;> cases (f == 6) <;> decide
  · simp only [↓reduceIte]
    cases (f == 3) <;> cases (f == 7) <;> decide

/-- Diagonal entry of `cert6Pair` is always `≤ 100`. -/
theorem cert6Pair_diag_le (t f : Nat) : cert6Pair t f f ≤ 100 := by
  unfold cert6Pair
  cases (t == 6)
  · cases (t == 7)
    · simp only [Bool.false_eq_true, ↓reduceIte]; decide
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (f == 5) <;> cases (f == 6) <;> decide
  · simp only [↓reduceIte]
    cases (f == 3) <;> cases (f == 4) <;> cases (f == 7) <;> decide

/-! ## Explicit 24-Permutation Evaluator on 4-Vertex Colored Graphs & Kernel Certificates -/

/-- Exact 4-vertex `12 * Ψ₆` value from vertex colors `c0..c3` and edges `e01..e23`. -/
def psi6Scaled12 (c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 : Bool) : Int :=
  let s1 := bNat c0 + bNat c1 + bNat c2 + bNat c3
  let s2 := bNat e01 + bNat e02 + bNat e03 + bNat e12 + bNat e13 + bNat e23
  let t012 := bNat c0 + bNat c1 + bNat c2 + bNat e01 + bNat e02 + bNat e12
  let t013 := bNat c0 + bNat c1 + bNat c3 + bNat e01 + bNat e03 + bNat e13
  let t023 := bNat c0 + bNat c2 + bNat c3 + bNat e02 + bNat e03 + bNat e23
  let t123 := bNat c1 + bNat c2 + bNat c3 + bNat e12 + bNat e13 + bNat e23
  let tok : Nat := (if t012 ≤ 5 then 1 else 0) + (if t013 ≤ 5 then 1 else 0) +
                   (if t023 ≤ 5 then 1 else 0) + (if t123 ≤ 5 then 1 else 0)
  let val0 : Int := 3 * (s1 : Int) + 2 * (s2 : Int) + 3 * (tok : Int)
  if 6 ≤ s1 + s2 then val0
  else
    let m3 := Nat.min tok (5 - (s1 + s2))
    let val1 : Int := 12 + 3 * (s1 : Int) + 2 * (s2 : Int) + 3 * (m3 : Int)
    let mx1 := if val0 ≤ val1 then val1 else val0
    if 24 ≤ mx1 then mx1 else 24

/-- Sum of `384 * avg_T Φ₅(T)` over the 4 triples of a 4-vertex 2-colored graph. -/
def phi5Quad384 (c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 : Bool) : Int :=
  let t012 := bNat c0 + bNat c1 + bNat c2 + bNat e01 + bNat e02 + bNat e12
  let t013 := bNat c0 + bNat c1 + bNat c3 + bNat e01 + bNat e03 + bNat e13
  let t023 := bNat c0 + bNat c2 + bNat c3 + bNat e02 + bNat e03 + bNat e23
  let t123 := bNat c1 + bNat c2 + bNat c3 + bNat e12 + bNat e13 + bNat e23
  phi5Scaled t012 + phi5Scaled t013 + phi5Scaled t023 + phi5Scaled t123

/-- Edge lookup on a 4-vertex symmetric graph with vertices `0, 1, 2, 3`. -/
def edge4 (e01 e02 e03 e12 e13 e23 : Bool) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => e01
  | 0, 2 | 2, 0 => e02
  | 0, 3 | 3, 0 => e03
  | 1, 2 | 2, 1 => e12
  | 1, 3 | 3, 1 => e13
  | 2, 3 | 3, 2 => e23
  | _, _ => false

/-- Color lookup on a 4-vertex graph with vertices `0, 1, 2, 3`. -/
def col4 (c0 c1 c2 c3 : Bool) (i : Fin 4) : Bool :=
  match i.val with
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | _ => c3

/-- List of all 24 permutations of `Fin 4` as 4-tuples `(u, v, w1, w2)`. -/
def perms4Fin : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [ (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
    (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
    (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
    (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0) ]

/-- Evaluate a pair-flag kernel `ker t f1 f2` summed over all 24 permutations of a 4-vertex graph. -/
def sosQuad24 (ker : Nat → Nat → Nat → Int) (c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 : Bool) : Int :=
  let c := col4 c0 c1 c2 c3
  let e := edge4 e01 e02 e03 e12 e13 e23
  sumInt perms4Fin (fun p =>
    let (u, v, w1, w2) := p
    ker (typeIdx (c u) (c v) (e u v))
        (flagIdx (c w1) (e u w1) (e v w1))
        (flagIdx (c w2) (e u w2) (e v w2)))

/-- **KERNEL-DECIDED CERTIFICATE 1 (`D₅`, all 1,024 labeled 4-vertex 2-colored graphs):**
    `phi5Quad384 + 4 * sosQuad24 cert5Pair ≤ 864` (`864 / 384 = 9 / 4 = 2.25`). -/
theorem cert5_all_1024 :
    ∀ c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 : Bool,
      phi5Quad384 c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 +
      4 * sosQuad24 cert5Pair c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 ≤ 864 := by
  decide

/-- **KERNEL-DECIDED CERTIFICATE 2 (`D₆`, all 1,024 labeled 4-vertex 2-colored graphs):**
    `576 * psi6Scaled12 + sosQuad24 cert6Pair ≤ 17496` (`17496 / 6912 = 81 / 32 = 2.53125`). -/
theorem cert6_all_1024 :
    ∀ c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 : Bool,
      576 * psi6Scaled12 c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 +
      sosQuad24 cert6Pair c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 ≤ 17496 := by
  decide

/-! ## Ordered Tuples and 4-Subset Bijection on Arbitrary `U : List Nat` -/

/-- All ordered pairs `(u, v)` of distinct elements of `U`. -/
def orderedPairs (U : List Nat) : List (Nat × Nat) :=
  U.flatMap (fun u => (U.erase u).map (fun v => (u, v)))

/-- All ordered triples `(u, v, w)` of distinct elements of `U`. -/
def orderedTriples (U : List Nat) : List (Nat × Nat × Nat) :=
  U.flatMap (fun u => (U.erase u).flatMap (fun v => ((U.erase u).erase v).map (fun w => (u, v, w))))

/-- All ordered 4-tuples `(u, v, w1, w2)` of distinct elements of `U`. -/
def orderedQuads (U : List Nat) : List (Nat × Nat × Nat × Nat) :=
  U.flatMap (fun u =>
    (U.erase u).flatMap (fun v =>
      ((U.erase u).erase v).flatMap (fun w1 =>
        (((U.erase u).erase v).erase w1).map (fun w2 => (u, v, w1, w2)))))

theorem length_orderedTriples {U : List Nat} (hU : U.Nodup) :
    (orderedTriples U).length = U.length * (U.length - 1) * (U.length - 2) := by
  have h1 : ∀ (L : List Nat), L.Nodup → (L.flatMap (fun v => (L.erase v).map (fun w => (v, w)))).length = L.length * (L.length - 1) := by
    intro L hL
    have hgen : ∀ (A : List Nat), (∀ v, v ∈ A → v ∈ L) →
        (A.flatMap (fun v => (L.erase v).map (fun w => (v, w)))).length = A.length * (L.length - 1) := by
      intro A; induction A with
      | nil => intro _; simp
      | cons v vs ih =>
        intro hmem
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
          length_erase_of_mem' (hmem v (List.mem_cons_self ..)),
          ih (fun y hy => hmem y (List.mem_cons_of_mem v hy))]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact hgen L (fun _ h => h)
  have hgen2 : ∀ (A : List Nat), (∀ u, u ∈ A → u ∈ U) →
      (A.flatMap (fun u => (U.erase u).flatMap (fun v => ((U.erase u).erase v).map (fun w => (u, v, w))))).length =
      A.length * ((U.length - 1) * (U.length - 2)) := by
    intro A; induction A with
    | nil => intro _; simp
    | cons u us ih =>
      intro hmem
      have huU := hmem u (List.mem_cons_self ..)
      have hlen_u : (U.erase u).length = U.length - 1 := length_erase_of_mem' huU
      have hsub := h1 (U.erase u) (hU.erase u)
      have hmap_len : ((U.erase u).flatMap (fun v => ((U.erase u).erase v).map (fun w => (u, v, w)))).length =
          ((U.erase u).flatMap (fun v => ((U.erase u).erase v).map (fun w => (v, w)))).length := by
        have hg : ∀ (B : List Nat), (B.flatMap (fun v => ((U.erase u).erase v).map (fun w => (u, v, w)))).length =
            (B.flatMap (fun v => ((U.erase u).erase v).map (fun w => (v, w)))).length := by
          intro B; induction B with
          | nil => rfl
          | cons b bs ihb => simp only [List.flatMap_cons, List.length_append, List.length_map, ihb]
        exact hg (U.erase u)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, hmap_len, hsub, hlen_u,
        ih (fun y hy => hmem y (List.mem_cons_of_mem u hy))]
      have hsub2 : U.length - 1 - 1 = U.length - 2 := by omega
      rw [hsub2, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hr := hgen2 U (fun _ h => h)
  unfold orderedTriples; rw [hr, Nat.mul_assoc]

/-- Helper: every `Q ∈ kSubsets U 4` decomposes as `[a, b, c, d]`, and mapping `perms4Fin`
    gives all 24 ordered 4-tuples of elements of `Q`. -/
def quadTo24 (Q : List Nat) : List (Nat × Nat × Nat × Nat) :=
  match Q with
  | [a, b, c, d] =>
    let lk (i : Fin 4) : Nat := match i.val with | 0 => a | 1 => b | 2 => c | _ => d
    perms4Fin.map (fun p => (lk p.1, lk p.2.1, lk p.2.2.1, lk p.2.2.2))
  | _ => []

theorem mem_orderedQuads_iff {U : List Nat} (hU : U.Nodup) (u v w1 w2 : Nat) :
    (u, v, w1, w2) ∈ orderedQuads U ↔
    u ∈ U ∧ v ∈ U ∧ w1 ∈ U ∧ w2 ∈ U ∧ u ≠ v ∧ u ≠ w1 ∧ u ≠ w2 ∧ v ≠ w1 ∧ v ≠ w2 ∧ w1 ≠ w2 := by
  simp only [orderedQuads, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u', hu', v', hv', w1', hw1', w2', hw2', heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hu, hv, hw1, hw2⟩
    rw [← hu, ← hv, ← hw1, ← hw2]
    have hv_ne : v' ≠ u' := fun h => by subst h; exact absurd hv' (nodup_not_mem_erase' hU)
    have hvU : v' ∈ U := List.mem_of_mem_erase hv'
    have hw1_ne_v : w1' ≠ v' := fun h => by subst h; exact absurd hw1' (nodup_not_mem_erase' (hU.erase u'))
    have hw1_u : w1' ∈ U.erase u' := List.mem_of_mem_erase hw1'
    have hw1_ne_u : w1' ≠ u' := fun h => by subst h; exact absurd hw1_u (nodup_not_mem_erase' hU)
    have hw1U : w1' ∈ U := List.mem_of_mem_erase hw1_u
    have hw2_ne_w1 : w2' ≠ w1' := fun h => by subst h; exact absurd hw2' (nodup_not_mem_erase' ((hU.erase u').erase v'))
    have hw2_uv : w2' ∈ (U.erase u').erase v' := List.mem_of_mem_erase hw2'
    have hw2_ne_v : w2' ≠ v' := fun h => by subst h; exact absurd hw2_uv (nodup_not_mem_erase' (hU.erase u'))
    have hw2_u : w2' ∈ U.erase u' := List.mem_of_mem_erase hw2_uv
    have hw2_ne_u : w2' ≠ u' := fun h => by subst h; exact absurd hw2_u (nodup_not_mem_erase' hU)
    have hw2U : w2' ∈ U := List.mem_of_mem_erase hw2_u
    exact ⟨hu', hvU, hw1U, hw2U, Ne.symm hv_ne, Ne.symm hw1_ne_u, Ne.symm hw2_ne_u,
           Ne.symm hw1_ne_v, Ne.symm hw2_ne_v, Ne.symm hw2_ne_w1⟩
  · rintro ⟨huU, hvU, hw1U, hw2U, huv, huw1, huw2, hvw1, hvw2, hw12⟩
    refine ⟨u, huU, v, (mem_erase_of_ne' (Ne.symm huv)).mpr hvU,
            w1, (mem_erase_of_ne' (Ne.symm hvw1)).mpr ((mem_erase_of_ne' (Ne.symm huw1)).mpr hw1U),
            w2, (mem_erase_of_ne' (Ne.symm hw12)).mpr ((mem_erase_of_ne' (Ne.symm hvw2)).mpr ((mem_erase_of_ne' (Ne.symm huw2)).mpr hw2U)), rfl⟩

theorem nodup_orderedQuads {U : List Nat} (hU : U.Nodup) : (orderedQuads U).Nodup := by
  have hmap_nd : ∀ (L : List Nat) (u v w1 : Nat), L.Nodup → (L.map (fun w2 => (u, v, w1, w2))).Nodup := by
    intro L u v w1 hL
    exact nodup_map_of_inj (fun a b h => congrArg (fun p => p.2.2.2) h) hL
  have hfm1 : ∀ (A : List Nat) (u v : Nat), A.Nodup →
      (A.flatMap (fun w1 => (A.erase w1).map (fun w2 => (u, v, w1, w2)))).Nodup := by
    intro A u v hA
    have hgen : ∀ (B : List Nat), B.Nodup →
        (B.flatMap (fun w1 => (A.erase w1).map (fun w2 => (u, v, w1, w2)))).Nodup := by
      intro B; induction B with
      | nil => intro _; exact List.nodup_nil
      | cons w1 bs ih =>
        intro hB
        rcases List.nodup_cons.mp hB with ⟨hnot, hbs⟩
        simp only [List.flatMap_cons]; rw [List.nodup_append]
        refine ⟨hmap_nd _ u v w1 (hA.erase w1), ih hbs, ?_⟩
        intro p1 h1 p2 h2 heq; subst heq
        rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp h2 with ⟨w1', hw1', h2'⟩
        rcases List.mem_map.mp h2' with ⟨_, _, heq2⟩
        have hw : w1' = w1 := congrArg (fun p => p.2.2.1) heq2
        exact hnot (hw ▸ hw1')
    exact hgen A hA
  have hfm2 : ∀ (A : List Nat) (u : Nat), A.Nodup →
      (A.flatMap (fun v => (A.erase v).flatMap (fun w1 => ((A.erase v).erase w1).map (fun w2 => (u, v, w1, w2))))).Nodup := by
    intro A u hA
    have hgen : ∀ (B : List Nat), B.Nodup →
        (B.flatMap (fun v => (A.erase v).flatMap (fun w1 => ((A.erase v).erase w1).map (fun w2 => (u, v, w1, w2))))).Nodup := by
      intro B; induction B with
      | nil => intro _; exact List.nodup_nil
      | cons v bs ih =>
        intro hB
        rcases List.nodup_cons.mp hB with ⟨hnot, hbs⟩
        simp only [List.flatMap_cons]; rw [List.nodup_append]
        refine ⟨hfm1 (A.erase v) u v (hA.erase v), ih hbs, ?_⟩
        intro p1 h1 p2 h2 heq; subst heq
        rcases List.mem_flatMap.mp h1 with ⟨_, _, h1'⟩
        rcases List.mem_map.mp h1' with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp h2 with ⟨v', hv', h2'⟩
        rcases List.mem_flatMap.mp h2' with ⟨_, _, h2''⟩
        rcases List.mem_map.mp h2'' with ⟨_, _, heq2⟩
        have hv : v' = v := congrArg (fun p => p.2.1) heq2
        exact hnot (hv ▸ hv')
    exact hgen A hA
  have hgen3 : ∀ (B : List Nat), B.Nodup →
      (B.flatMap (fun u => (U.erase u).flatMap (fun v => ((U.erase u).erase v).flatMap (fun w1 => (((U.erase u).erase v).erase w1).map (fun w2 => (u, v, w1, w2)))))).Nodup := by
    intro B; induction B with
    | nil => intro _; exact List.nodup_nil
    | cons u bs ih =>
      intro hB
      rcases List.nodup_cons.mp hB with ⟨hnot, hbs⟩
      simp only [List.flatMap_cons]; rw [List.nodup_append]
      refine ⟨hfm2 (U.erase u) u (hU.erase u), ih hbs, ?_⟩
      intro p1 h1 p2 h2 heq; subst heq
      rcases List.mem_flatMap.mp h1 with ⟨_, _, h1'⟩
      rcases List.mem_flatMap.mp h1' with ⟨_, _, h1''⟩
      rcases List.mem_map.mp h1'' with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp h2 with ⟨u', hu', h2'⟩
      rcases List.mem_flatMap.mp h2' with ⟨_, _, h2''⟩
      rcases List.mem_flatMap.mp h2'' with ⟨_, _, h2'''⟩
      rcases List.mem_map.mp h2''' with ⟨_, _, heq2⟩
      have hu : u' = u := congrArg Prod.fst heq2
      exact hnot (hu ▸ hu')
  exact hgen3 U hU

theorem perms4Fin_nodup : perms4Fin.Nodup := by decide

theorem perms4Fin_mem_iff (i j k l : Fin 4) :
    (i, j, k, l) ∈ perms4Fin ↔ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  revert i j k l; decide

/-- Exact bijection between `orderedQuads U` and `(kSubsets U 4).flatMap quadTo24`. -/
theorem orderedQuads_perm_flatMap_quadTo24 {U : List Nat} (hU : U.Nodup) :
    (orderedQuads U).Perm ((kSubsets U 4).flatMap quadTo24) := by
  have hq24_mem : ∀ Q, Q ∈ kSubsets U 4 → ∀ u v w1 w2,
      (u, v, w1, w2) ∈ quadTo24 Q ↔
      u ∈ Q ∧ v ∈ Q ∧ w1 ∈ Q ∧ w2 ∈ Q ∧ u ≠ v ∧ u ≠ w1 ∧ u ≠ w2 ∧ v ≠ w1 ∧ v ≠ w2 ∧ w1 ≠ w2 := by
    intro Q hQ u v w1 w2
    rcases mem_kSubsets_iff.mp hQ with ⟨hQp, hQlen⟩
    have hQnd : Q.Nodup := powerset_nodup_elem hU hQp
    match Q with
    | [a, b, c, d] =>
      have hab : a ≠ b := by rcases List.nodup_cons.mp hQnd with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_self ..)
      have hac : a ≠ c := by rcases List.nodup_cons.mp hQnd with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_of_mem b (List.mem_cons_self ..))
      have had : a ≠ d := by rcases List.nodup_cons.mp hQnd with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_of_mem b (List.mem_cons_of_mem c (List.mem_cons_self ..)))
      have hbc : b ≠ c := by rcases List.nodup_cons.mp (List.nodup_cons.mp hQnd).2 with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_self ..)
      have hbd : b ≠ d := by rcases List.nodup_cons.mp (List.nodup_cons.mp hQnd).2 with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_of_mem c (List.mem_cons_self ..))
      have hcd : c ≠ d := by rcases List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hQnd).2).2 with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_self ..)
      let lk (i : Fin 4) : Nat := match i.val with | 0 => a | 1 => b | 2 => c | _ => d
      have hlk_inj : ∀ i j : Fin 4, lk i = lk j → i = j := by
        intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ heq
        match iv, jv with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
        | 0, 1 => exact absurd heq hab
        | 0, 2 => exact absurd heq hac
        | 0, 3 => exact absurd heq had
        | 1, 0 => exact absurd heq.symm hab
        | 1, 2 => exact absurd heq hbc
        | 1, 3 => exact absurd heq hbd
        | 2, 0 => exact absurd heq.symm hac
        | 2, 1 => exact absurd heq.symm hbc
        | 2, 3 => exact absurd heq hcd
        | 3, 0 => exact absurd heq.symm had
        | 3, 1 => exact absurd heq.symm hbd
        | 3, 2 => exact absurd heq.symm hcd
      have hlk_mem : ∀ x, x ∈ [a, b, c, d] ↔ ∃ i : Fin 4, lk i = x := by
        intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        · rintro ⟨⟨iv, hiv⟩, rfl⟩
          match iv with
          | 0 => exact Or.inl rfl
          | 1 => exact Or.inr (Or.inl rfl)
          | 2 => exact Or.inr (Or.inr (Or.inl rfl))
          | 3 => exact Or.inr (Or.inr (Or.inr rfl))
      simp only [quadTo24, List.mem_map]
      constructor
      · rintro ⟨⟨i, j, k, l⟩, hp, heq⟩
        have hdist := (perms4Fin_mem_iff i j k l).mp hp
        have hu : lk i = u := congrArg Prod.fst heq
        have hv : lk j = v := congrArg (fun p => p.2.1) heq
        have hw1 : lk k = w1 := congrArg (fun p => p.2.2.1) heq
        have hw2 : lk l = w2 := congrArg (fun p => p.2.2.2) heq
        subst hu; subst hv; subst hw1; subst hw2
        refine ⟨(hlk_mem _).mpr ⟨i, rfl⟩, (hlk_mem _).mpr ⟨j, rfl⟩, (hlk_mem _).mpr ⟨k, rfl⟩, (hlk_mem _).mpr ⟨l, rfl⟩,
          fun h => hdist.1 (hlk_inj _ _ h), fun h => hdist.2.1 (hlk_inj _ _ h), fun h => hdist.2.2.1 (hlk_inj _ _ h),
          fun h => hdist.2.2.2.1 (hlk_inj _ _ h), fun h => hdist.2.2.2.2.1 (hlk_inj _ _ h), fun h => hdist.2.2.2.2.2 (hlk_inj _ _ h)⟩
      · rintro ⟨hu, hv, hw1, hw2, huv, huw1, huw2, hvw1, hvw2, hw12⟩
        rcases (hlk_mem u).mp hu with ⟨i, rfl⟩
        rcases (hlk_mem v).mp hv with ⟨j, rfl⟩
        rcases (hlk_mem w1).mp hw1 with ⟨k, rfl⟩
        rcases (hlk_mem w2).mp hw2 with ⟨l, rfl⟩
        refine ⟨(i, j, k, l), (perms4Fin_mem_iff i j k l).mpr ?_, rfl⟩
        exact ⟨fun h => huv (by rw [h]), fun h => huw1 (by rw [h]), fun h => huw2 (by rw [h]),
               fun h => hvw1 (by rw [h]), fun h => hvw2 (by rw [h]), fun h => hw12 (by rw [h])⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [List.length_nil, List.length_cons] at hQlen; omega
  have hnd_rhs : ((kSubsets U 4).flatMap quadTo24).Nodup := by
    have hgen : ∀ (Qs : List (List Nat)), Qs.Nodup → (∀ Q, Q ∈ Qs → Q ∈ kSubsets U 4) →
        (Qs.flatMap quadTo24).Nodup := by
      intro Qs; induction Qs with
      | nil => intro _ _; exact List.nodup_nil
      | cons Q Qs ih =>
        intro hnd hmem
        rcases List.nodup_cons.mp hnd with ⟨hQnot, hQs⟩
        simp only [List.flatMap_cons]; rw [List.nodup_append]
        have hQmem := hmem Q (List.mem_cons_self ..)
        rcases mem_kSubsets_iff.mp hQmem with ⟨hQp, hQlen⟩
        have hndQ24 : (quadTo24 Q).Nodup := by
          have hQnd := powerset_nodup_elem hU hQp
          match Q with
          | [a, b, c, d] =>
            have hab : a ≠ b := by rcases List.nodup_cons.mp hQnd with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_self ..)
            have hac : a ≠ c := by rcases List.nodup_cons.mp hQnd with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_of_mem b (List.mem_cons_self ..))
            have had : a ≠ d := by rcases List.nodup_cons.mp hQnd with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_of_mem b (List.mem_cons_of_mem c (List.mem_cons_self ..)))
            have hbc : b ≠ c := by rcases List.nodup_cons.mp (List.nodup_cons.mp hQnd).2 with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_self ..)
            have hbd : b ≠ d := by rcases List.nodup_cons.mp (List.nodup_cons.mp hQnd).2 with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_of_mem c (List.mem_cons_self ..))
            have hcd : c ≠ d := by rcases List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hQnd).2).2 with ⟨h, _⟩; exact fun e => h (e ▸ List.mem_cons_self ..)
            let lk (i : Fin 4) : Nat := match i.val with | 0 => a | 1 => b | 2 => c | _ => d
            have hlk_inj : ∀ i j : Fin 4, lk i = lk j → i = j := by
              intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ heq
              match iv, jv with
              | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
              | 0, 1 => exact absurd heq hab | 0, 2 => exact absurd heq hac | 0, 3 => exact absurd heq had
              | 1, 0 => exact absurd heq.symm hab | 1, 2 => exact absurd heq hbc | 1, 3 => exact absurd heq hbd
              | 2, 0 => exact absurd heq.symm hac | 2, 1 => exact absurd heq.symm hbc | 2, 3 => exact absurd heq hcd
              | 3, 0 => exact absurd heq.symm had | 3, 1 => exact absurd heq.symm hbd | 3, 2 => exact absurd heq.symm hcd
            exact nodup_map_of_inj (fun p1 p2 heq => by
              have h1 := hlk_inj _ _ (congrArg Prod.fst heq)
              have h2 := hlk_inj _ _ (congrArg (fun p => p.2.1) heq)
              have h3 := hlk_inj _ _ (congrArg (fun p => p.2.2.1) heq)
              have h4 := hlk_inj _ _ (congrArg (fun p => p.2.2.2) heq)
              cases p1 with | mk a1 b1 =>
              cases b1 with | mk c1 d1 =>
              cases d1 with | mk e1 f1 =>
              cases p2 with | mk a2 b2 =>
              cases b2 with | mk c2 d2 =>
              cases d2 with | mk e2 f2 =>
              exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))) perms4Fin_nodup
          | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
            simp only [List.length_nil, List.length_cons] at hQlen; omega
        refine ⟨hndQ24, ih hQs (fun x hx => hmem x (List.mem_cons_of_mem Q hx)), ?_⟩
        intro p1 h1 p2 h2 heq; subst heq
        rcases p1 with ⟨u, v, w1, w2⟩
        have h1' := (hq24_mem Q hQmem u v w1 w2).mp h1
        rcases List.mem_flatMap.mp h2 with ⟨Q', hQ'Qs, h2'⟩
        have hQ'mem := hmem Q' (List.mem_cons_of_mem Q hQ'Qs)
        have h2'' := (hq24_mem Q' hQ'mem u v w1 w2).mp h2'
        -- Both Q and Q' have length 4 and contain the 4 distinct elements u, v, w1, w2, hence Q = Q'
        have hsub : ∀ R, R ∈ kSubsets U 4 → u ∈ R → v ∈ R → w1 ∈ R → w2 ∈ R →
            ∀ z, z ∈ R ↔ z = u ∨ z = v ∨ z = w1 ∨ z = w2 := by
          intro R hR huR hvR hw1R hw2R z
          rcases mem_kSubsets_iff.mp hR with ⟨hRp, hRlen⟩
          have hRnd := powerset_nodup_elem hU hRp
          have h4nd : ([u, v, w1, w2] : List Nat).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
            exact ⟨⟨h1'.2.2.2.2.1, h1'.2.2.2.2.2.1, h1'.2.2.2.2.2.2.1⟩,
                   ⟨h1'.2.2.2.2.2.2.2.1, h1'.2.2.2.2.2.2.2.2.1⟩, h1'.2.2.2.2.2.2.2.2.2⟩
          -- [u, v, w1, w2] has length 4, Nodup, all in R, R has length 4, Nodup => Perm
          have hpermR : ([u, v, w1, w2] : List Nat).Perm R := by
            have hgenP : ∀ (A B : List Nat), A.Nodup → B.Nodup → (∀ x, x ∈ A → x ∈ B) → A.length = B.length → A.Perm B := by
              intro A; induction A with
              | nil =>
                intro B _ _ _ hlen
                cases B with | nil => exact List.Perm.nil | cons _ _ => exact absurd hlen (Nat.zero_ne_add_one _)
              | cons x xs ihA =>
                intro B hA hB hAB hlen
                rcases List.nodup_cons.mp hA with ⟨hxnot, hxs⟩
                have hxB : x ∈ B := hAB x (List.mem_cons_self ..)
                have hsub' : ∀ y, y ∈ xs → y ∈ B.erase x := fun y hy =>
                  (mem_erase_of_ne' (a := y) (b := x) (fun h => hxnot (h ▸ hy))).mpr (hAB y (List.mem_cons_of_mem x hy))
                have hlen' : xs.length = (B.erase x).length := by
                  rw [length_erase_of_mem' hxB]; simp only [List.length_cons] at hlen; omega
                exact (List.Perm.cons x (ihA (B.erase x) hxs (hB.erase x) hsub' hlen')).trans (perm_cons_erase' hxB).symm
            exact hgenP [u, v, w1, w2] R h4nd hRnd (fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by rw [hRlen]; rfl)
          rw [← hpermR.mem_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        have hQQ' : Q = Q' := powerset_ext hU hQp (mem_kSubsets_iff.mp hQ'mem).1 (fun z => by
          rw [hsub Q hQmem h1'.1 h1'.2.1 h1'.2.2.1 h1'.2.2.2.1 z,
              hsub Q' hQ'mem h2''.1 h2''.2.1 h2''.2.2.1 h2''.2.2.2.1 z])
        exact hQnot (hQQ' ▸ hQ'Qs)
    exact hgen (kSubsets U 4) (nodup_kSubsets hU 4) (fun _ h => h)
  rw [perm_ext_iff_of_nodup' (nodup_orderedQuads hU) hnd_rhs]
  intro ⟨u, v, w1, w2⟩
  rw [mem_orderedQuads_iff hU, List.mem_flatMap]
  constructor
  · rintro ⟨hu, hv, hw1, hw2, huv, huw1, huw2, hvw1, hvw2, hw12⟩
    let Q := U.filter (fun z => decide (z = u) || decide (z = v) || decide (z = w1) || decide (z = w2))
    have hQp : Q ∈ powerset U := filter_mem_powerset U _
    have h4nd : ([u, v, w1, w2] : List Nat).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨huv, huw1, huw2⟩, ⟨hvw1, hvw2⟩, hw12⟩
    have hQnd : Q.Nodup := hU.filter _
    have hQperm : Q.Perm [u, v, w1, w2] := by
      rw [perm_ext_iff_of_nodup' hQnd h4nd]
      intro z; simp only [Q, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨_, (((rfl | rfl) | rfl) | rfl)⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨hu, Or.inl (Or.inl (Or.inl rfl))⟩
        · exact ⟨hv, Or.inl (Or.inl (Or.inr rfl))⟩
        · exact ⟨hw1, Or.inl (Or.inr rfl)⟩
        · exact ⟨hw2, Or.inr rfl⟩
    have hQmem : Q ∈ kSubsets U 4 := mem_kSubsets_iff.mpr ⟨hQp, by rw [hQperm.length_eq]; rfl⟩
    refine ⟨Q, hQmem, (hq24_mem Q hQmem u v w1 w2).mpr ?_⟩
    exact ⟨hQperm.mem_iff.mpr (by simp), hQperm.mem_iff.mpr (by simp), hQperm.mem_iff.mpr (by simp), hQperm.mem_iff.mpr (by simp),
           huv, huw1, huw2, hvw1, hvw2, hw12⟩
  · rintro ⟨Q, hQmem, h24⟩
    have h1 := (hq24_mem Q hQmem u v w1 w2).mp h24
    have hQp := (mem_kSubsets_iff.mp hQmem).1
    exact ⟨powerset_subset hQp u h1.1, powerset_subset hQp v h1.2.1, powerset_subset hQp w1 h1.2.2.1,
           powerset_subset hQp w2 h1.2.2.2.1, h1.2.2.2.2⟩

/-! ## Global SOS Non-Negativity for `cert5Pair` and `cert6Pair` -/

/-- For any vertex coloring `col`, edge relation `edge`, and `U : List Nat` (`U.Nodup`),
    the off-diagonal quad sum plus diagonal triple sum of `cert5Pair` is `≥ 0`. -/
theorem cert5_global_sos_nonneg {U : List Nat} (hU : U.Nodup)
    (col : Nat → Bool) (edge : Nat → Nat → Bool) :
    0 ≤ sumInt (orderedQuads U) (fun p =>
          let (u, v, w1, w2) := p
          cert5Pair (typeIdx (col u) (col v) (edge u v))
            (flagIdx (col w1) (edge u w1) (edge v w1))
            (flagIdx (col w2) (edge u w2) (edge v w2))) +
        sumInt (orderedTriples U) (fun p =>
          let (u, v, w) := p
          cert5Pair (typeIdx (col u) (col v) (edge u v))
            (flagIdx (col w) (edge u w) (edge v w))
            (flagIdx (col w) (edge u w) (edge v w))) := by
  -- Express both sums by outer loops over u ∈ U and v ∈ U.erase u
  unfold orderedQuads orderedTriples
  simp only [sumInt_flatMap, sumInt_map]
  rw [← sumInt_add]
  refine sumInt_nonneg (fun u _ => ?_)
  rw [← sumInt_add]
  refine sumInt_nonneg (fun v _ => ?_)
  let L := (U.erase u).erase v
  have hL : L.Nodup := (hU.erase u).erase v
  let t := typeIdx (col u) (col v) (edge u v)
  let fl (w : Nat) : Nat := flagIdx (col w) (edge u w) (edge v w)
  show 0 ≤ sumInt L (fun w1 => sumInt (L.erase w1) (fun w2 => cert5Pair t (fl w1) (fl w2))) +
           sumInt L (fun w => cert5Pair t (fl w) (fl w))
  unfold cert5Pair
  by_cases h1 : t = 1
  · have hb1 : (t == 1) = true := beq_iff_eq.mpr h1
    simp only [hb1, ↓reduceIte]
    exact sumInt_sq_nonneg hL (fun w => if fl w == 3 then 1 else if fl w == 7 then -1 else 0)
  · by_cases h3 : t = 3
    · have hb1 : (t == 1) = false := beq_false_of_ne h1
      have hb3 : (t == 3) = true := beq_iff_eq.mpr h3
      simp only [hb1, hb3, Bool.false_eq_true, ↓reduceIte]
      have hsq := sumInt_sq_nonneg hL (fun w => if fl w == 3 then 1 else if fl w == 6 then -1 else 0)
      have heq1 : sumInt L (fun w1 => sumInt (L.erase w1) (fun w2 =>
            2 * ((if fl w1 == 3 then 1 else if fl w1 == 6 then -1 else 0) *
                 (if fl w2 == 3 then 1 else if fl w2 == 6 then -1 else 0)))) =
          2 * sumInt L (fun w1 => sumInt (L.erase w1) (fun w2 =>
            (if fl w1 == 3 then 1 else if fl w1 == 6 then -1 else 0) *
            (if fl w2 == 3 then 1 else if fl w2 == 6 then -1 else 0))) := by
        rw [← sumInt_mul_left]; exact sumInt_congr (fun w1 _ => sumInt_mul_left _ 2 _)
      rw [heq1, sumInt_mul_left]; omega
    · by_cases h6 : t = 6
      · have hb1 : (t == 1) = false := beq_false_of_ne h1
        have hb3 : (t == 3) = false := beq_false_of_ne h3
        have hb6 : (t == 6) = true := beq_iff_eq.mpr h6
        simp only [hb1, hb3, hb6, Bool.false_eq_true, ↓reduceIte]
        let f1 (w : Nat) : Int := if fl w == 5 then 1 else if fl w == 6 then -1 else 0
        let f2 (w : Nat) : Int := if fl w == 3 then 1 else if fl w == 4 then -1 else 0
        have hsq1 := sumInt_sq_nonneg hL f1
        have hsq2 := sumInt_sq_nonneg hL f2
        have hsplit1 : sumInt L (fun w1 => sumInt (L.erase w1) (fun w2 => f1 w1 * f1 w2 + f2 w1 * f2 w2)) =
            sumInt L (fun w1 => sumInt (L.erase w1) (fun w2 => f1 w1 * f1 w2)) +
            sumInt L (fun w1 => sumInt (L.erase w1) (fun w2 => f2 w1 * f2 w2)) := by
          rw [← sumInt_add]; exact sumInt_congr (fun w1 _ => sumInt_add _ _ _)
        have hsplit2 : sumInt L (fun w => f1 w * f1 w + f2 w * f2 w) =
            sumInt L (fun w => f1 w * f1 w) + sumInt L (fun w => f2 w * f2 w) := sumInt_add _ _ _
        show 0 ≤ sumInt L (fun w1 => sumInt (L.erase w1) (fun w2 => f1 w1 * f1 w2 + f2 w1 * f2 w2)) +
                 sumInt L (fun w => f1 w * f1 w + f2 w * f2 w)
        rw [hsplit1, hsplit2]; omega
      · by_cases h7 : t = 7
        · have hb1 : (t == 1) = false := beq_false_of_ne h1
          have hb3 : (t == 3) = false := beq_false_of_ne h3
          have hb6 : (t == 6) = false := beq_false_of_ne h6
          have hb7 : (t == 7) = true := beq_iff_eq.mpr h7
          simp only [hb1, hb3, hb6, hb7, Bool.false_eq_true, ↓reduceIte]
          exact sumInt_sq_nonneg hL (fun w => if fl w == 4 then -1 else if fl w == 7 then 1 else 0)
        · have hb1 : (t == 1) = false := beq_false_of_ne h1
          have hb3 : (t == 3) = false := beq_false_of_ne h3
          have hb6 : (t == 6) = false := beq_false_of_ne h6
          have hb7 : (t == 7) = false := beq_false_of_ne h7
          simp only [hb1, hb3, hb6, hb7, Bool.false_eq_true, ↓reduceIte]
          have hz1 : sumInt L (fun w1 => sumInt (L.erase w1) (fun _ => (0 : Int))) = 0 := by
            rw [sumInt_congr (fun w1 _ => by rw [sumInt_const, Int.mul_zero]), sumInt_const, Int.mul_zero]
          rw [hz1, sumInt_const, Int.mul_zero]; omega

/-- Global SOS non-negativity for `cert6Pair` over any `U : List Nat` (`U.Nodup`). -/
theorem cert6_global_sos_nonneg {U : List Nat} (hU : U.Nodup)
    (col : Nat → Bool) (edge : Nat → Nat → Bool) :
    0 ≤ sumInt (orderedQuads U) (fun p =>
          let (u, v, w1, w2) := p
          cert6Pair (typeIdx (col u) (col v) (edge u v))
            (flagIdx (col w1) (edge u w1) (edge v w1))
            (flagIdx (col w2) (edge u w2) (edge v w2))) +
        sumInt (orderedTriples U) (fun p =>
          let (u, v, w) := p
          cert6Pair (typeIdx (col u) (col v) (edge u v))
            (flagIdx (col w) (edge u w) (edge v w))
            (flagIdx (col w) (edge u w) (edge v w))) := by
  unfold orderedQuads orderedTriples
  simp only [sumInt_flatMap, sumInt_map]
  rw [← sumInt_add]
  refine sumInt_nonneg (fun u _ => ?_)
  rw [← sumInt_add]
  refine sumInt_nonneg (fun v _ => ?_)
  let L := (U.erase u).erase v
  have hL : L.Nodup := (hU.erase u).erase v
  let t := typeIdx (col u) (col v) (edge u v)
  let fl (w : Nat) : Nat := flagIdx (col w) (edge u w) (edge v w)
  show 0 ≤ sumInt L (fun w1 => sumInt (L.erase w1) (fun w2 => cert6Pair t (fl w1) (fl w2))) +
           sumInt L (fun w => cert6Pair t (fl w) (fl w))
  unfold cert6Pair
  by_cases h6 : t = 6
  · have hb6 : (t == 6) = true := beq_iff_eq.mpr h6
    simp only [hb6, ↓reduceIte]
    exact sumInt_sq_nonneg hL (fun w => if fl w == 3 then 10 else if fl w == 4 then 9 else if fl w == 7 then -9 else 0)
  · by_cases h7 : t = 7
    · have hb6 : (t == 6) = false := beq_false_of_ne h6
      have hb7 : (t == 7) = true := beq_iff_eq.mpr h7
      simp only [hb6, hb7, Bool.false_eq_true, ↓reduceIte]
      have hsq := sumInt_sq_nonneg hL (fun w => if fl w == 5 then 1 else if fl w == 6 then -1 else 0)
      have heq1 : sumInt L (fun w1 => sumInt (L.erase w1) (fun w2 =>
            99 * ((if fl w1 == 5 then 1 else if fl w1 == 6 then -1 else 0) *
                  (if fl w2 == 5 then 1 else if fl w2 == 6 then -1 else 0)))) =
          99 * sumInt L (fun w1 => sumInt (L.erase w1) (fun w2 =>
            (if fl w1 == 5 then 1 else if fl w1 == 6 then -1 else 0) *
            (if fl w2 == 5 then 1 else if fl w2 == 6 then -1 else 0))) := by
        rw [← sumInt_mul_left]; exact sumInt_congr (fun w1 _ => sumInt_mul_left _ 99 _)
      rw [heq1, sumInt_mul_left]; omega
    · have hb6 : (t == 6) = false := beq_false_of_ne h6
      have hb7 : (t == 7) = false := beq_false_of_ne h7
      simp only [hb6, hb7, Bool.false_eq_true, ↓reduceIte]
      have hz1 : sumInt L (fun w1 => sumInt (L.erase w1) (fun _ => (0 : Int))) = 0 := by
        rw [sumInt_congr (fun w1 _ => by rw [sumInt_const, Int.mul_zero]), sumInt_const, Int.mul_zero]
      rw [hz1, sumInt_const, Int.mul_zero]; omega

/-! ## Exact 4-Set & 3-Set Score Functions on `kSubsets U 4` / `kSubsets U 3` -/

/-- Exact `96 * Φ₅` score of a 3-element canonical subset `T = [a, b, c]`. -/
def phi5OnTriple (col : Nat → Bool) (edge : Nat → Nat → Bool) (T : List Nat) : Int :=
  match T with
  | [a, b, c] =>
    phi5Scaled (bNat (col a) + bNat (col b) + bNat (col c) +
                bNat (edge a b) + bNat (edge a c) + bNat (edge b c))
  | _ => 0

/-- Exact `384 * avg_{T ⊂ Q} Φ₅(T)` score on a 4-element canonical subset `Q = [a, b, c, d]`. -/
def phi5OnQuad (col : Nat → Bool) (edge : Nat → Nat → Bool) (Q : List Nat) : Int :=
  match Q with
  | [a, b, c, d] =>
    phi5Quad384 (col a) (col b) (col c) (col d)
      (edge a b) (edge a c) (edge a d) (edge b c) (edge b d) (edge c d)
  | _ => 0

/-- Exact `12 * Ψ₆` score on a 4-element canonical subset `Q = [a, b, c, d]`. -/
def psi6OnQuad (col : Nat → Bool) (edge : Nat → Nat → Bool) (Q : List Nat) : Int :=
  match Q with
  | [a, b, c, d] =>
    psi6Scaled12 (col a) (col b) (col c) (col d)
      (edge a b) (edge a c) (edge a d) (edge b c) (edge b d) (edge c d)
  | _ => 0

/-- Exact identity: `24 * choose m 4 = m * (m - 1) * (m - 2) * (m - 3)` for `4 ≤ m`. -/
theorem choose4_mul_24 {m : Nat} (hm : 4 ≤ m) :
    24 * choose m 4 = m * (m - 1) * (m - 2) * (m - 3) := by
  have h1 := choose_mul_fact (n := m) (k := 4) hm
  have hf4 : fact 4 = 24 := rfl
  rw [hf4] at h1
  have hfm : fact m = m * (m - 1) * (m - 2) * (m - 3) * fact (m - 4) := by
    have ha := fact_eq_mul_pred (m := m) (by omega)
    have hb := fact_eq_mul_pred (m := m - 1) (by omega)
    have hc := fact_eq_mul_pred (m := m - 2) (by omega)
    have hd := fact_eq_mul_pred (m := m - 3) (by omega)
    have e1 : m - 1 - 1 = m - 2 := by omega
    have e2 : m - 2 - 1 = m - 3 := by omega
    have e3 : m - 3 - 1 = m - 4 := by omega
    rw [e1] at hb; rw [e2] at hc; rw [e3] at hd
    rw [ha, hb, hc, hd]; ac_rfl
  rw [hfm] at h1
  apply Nat.eq_of_mul_eq_mul_right (fact_pos (m - 4))
  calc 24 * choose m 4 * fact (m - 4)
      = choose m 4 * (24 * fact (m - 4)) := by ac_rfl
    _ = m * (m - 1) * (m - 2) * (m - 3) * fact (m - 4) := h1

/-- Exact identity: `4 * choose m 4 = (m - 3) * choose m 3` for `4 ≤ m`. -/
theorem choose4_mul_4_eq {m : Nat} (hm : 4 ≤ m) :
    4 * choose m 4 = (m - 3) * choose m 3 :=
  choose_step_ratio (n := m) (k := 3) hm

/-- Triple-to-quad averaging identity for any function `f` on 3-subsets:
    `(U.length - 3) * ∑_{T ∈ kSubsets U 3} f T = ∑_{Q ∈ kSubsets U 4} ∑_{T ∈ kSubsets Q 3} f T`. -/
theorem sumInt_kSubsets3_via_quads {U : List Nat} (hU : U.Nodup) (f : List Nat → Int) :
    ((U.length - 3 : Nat) : Int) * sumInt (kSubsets U 3) f =
    sumInt (kSubsets U 4) (fun Q => sumInt (kSubsets Q 3) f) := by
  -- Express RHS as ∑_{Q ∈ kSubsets U 4} ∑_{T ∈ kSubsets U 3} (if subsetB T Q then f T else 0)
  have hinner : ∀ Q, Q ∈ kSubsets U 4 →
      sumInt (kSubsets Q 3) f =
      sumInt (kSubsets U 3) (fun T => if subsetB T Q then f T else 0) := by
    intro Q hQ
    have hQp := (mem_kSubsets_iff.mp hQ).1
    have hQnd := powerset_nodup_elem hU hQp
    have hperm : (kSubsets Q 3).Perm ((kSubsets U 3).filter (fun T => subsetB T Q)) := by
      rw [perm_ext_iff_of_nodup' (nodup_kSubsets hQnd 3) ((nodup_kSubsets hU 3).filter _)]
      intro T
      simp only [List.mem_filter, mem_kSubsets_iff]
      constructor
      · rintro ⟨hTQ, hTlen⟩
        have hTU : T ∈ powerset U := (mem_powerset_iff U T).mpr (((mem_powerset_iff Q T).mp hTQ).trans ((mem_powerset_iff U Q).mp hQp))
        exact ⟨⟨hTU, hTlen⟩, (subsetB_eq_true T Q).mpr (powerset_subset hTQ)⟩
      · rintro ⟨⟨hTU, hTlen⟩, hsub⟩
        exact ⟨mem_powerset_of_subsetB hU hQp hTU hsub, hTlen⟩
    have hfilt : ∀ (L : List (List Nat)) (p : List Nat → Bool) (g : List Nat → Int),
        sumInt (L.filter p) g = sumInt L (fun x => if p x then g x else 0) := by
      intro L p g; induction L with
      | nil => rfl
      | cons x xs ih =>
        rw [List.filter_cons, sumInt_cons]
        cases p x <;> simp [sumInt, ih]
    rw [sumInt_perm hperm f, hfilt]
  rw [sumInt_congr hinner, sumInt_swap, ← sumInt_mul_left]
  refine sumInt_congr (fun T hT => ?_)
  rcases mem_kSubsets_iff.mp hT with ⟨hTp, hTlen⟩
  -- Count Q ∈ kSubsets U 4 with subsetB T Q = true: bijects with complU U T via x ↦ unionU U T [x]
  let Qs := (kSubsets U 4).filter (fun Q => subsetB T Q)
  have hfilt : sumInt (kSubsets U 4) (fun Q => if subsetB T Q then f T else 0) =
      (Qs.length : Int) * f T := by
    have hf : ∀ (L : List (List Nat)), sumInt L (fun Q => if subsetB T Q then f T else 0) =
        sumInt (L.filter (fun Q => subsetB T Q)) (fun _ => f T) := by
      intro L; induction L with
      | nil => rfl
      | cons x xs ih => rw [List.filter_cons, sumInt_cons]; cases subsetB T x <;> simp [sumInt, ih]
    rw [hf, sumInt_const]
  rw [hfilt]
  have hQslen : Qs.length = U.length - 3 := by
    let Urest := complU U T
    have hsing_pow : ∀ x, x ∈ Urest → [x] ∈ powerset Urest := by
      intro x hx
      rw [mem_powerset_iff]
      have hgen : ∀ (L : List Nat), x ∈ L → [x].Sublist L := by
        intro L; induction L with
        | nil => intro h; exact absurd h List.not_mem_nil
        | cons y ys ih =>
          intro hmem; rcases List.mem_cons.mp hmem with rfl | hys
          · exact List.Sublist.cons_cons x (List.nil_sublist ys)
          · exact List.Sublist.cons y (ih hys)
      exact hgen Urest hx
    have hnd_r : (Urest.map (fun x => unionU U T [x])).Nodup := by
      have hgen : ∀ (L : List Nat), L.Nodup → (∀ x, x ∈ L → x ∈ Urest) →
          (L.map (fun x => unionU U T [x])).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons x xs ih =>
          intro hnd hmem
          rcases List.nodup_cons.mp hnd with ⟨hnot, hxs⟩
          refine List.nodup_cons.mpr ⟨?_, ih hxs (fun y hy => hmem y (List.mem_cons_of_mem x hy))⟩
          intro hm; rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
          have hxy := unionU_inj_on_compl hU (hsing_pow y (hmem y (List.mem_cons_of_mem x hy)))
            (hsing_pow x (hmem x (List.mem_cons_self ..))) heq
          have hyx : y = x := (List.cons.inj hxy).1
          exact hnot (hyx ▸ hy)
      exact hgen Urest (hU.filter _) (fun _ h => h)
    have hperm : Qs.Perm (Urest.map (fun x => unionU U T [x])) := by
      rw [perm_ext_iff_of_nodup' ((nodup_kSubsets hU 4).filter _) hnd_r]
      intro Q
      simp only [List.mem_filter, mem_kSubsets_iff, List.mem_map]
      constructor
      · rintro ⟨⟨hQp, hQlen⟩, hsub⟩
        let D := diffU Q T
        have hDp : D ∈ powerset Urest := by
          have hDU : D ∈ powerset U := (mem_powerset_iff U D).mpr ((List.filter_sublist).trans ((mem_powerset_iff U Q).mp hQp))
          exact mem_powerset_of_subsetB hU (complU_mem_powerset U T) hDU
            ((subsetB_eq_true _ _).mpr (fun z hz => by
              rcases (mem_diffU_iff z).mp hz with ⟨hzQ, hznT⟩
              exact (mem_complU_iff z).mpr ⟨powerset_subset hQp z hzQ, hznT⟩))
        have hTsubQ := (subsetB_eq_true T Q).mp hsub
        have hunion : unionU U T D = Q := by
          apply powerset_ext hU (unionU_mem_powerset U T D) hQp
          intro z
          rw [mem_unionU_iff]
          have hzD : z ∈ D ↔ z ∈ Q ∧ z ∉ T := mem_diffU_iff z
          rw [hzD]
          constructor
          · rintro ⟨_, hzT | ⟨hzQ, _⟩⟩; exact hTsubQ z hzT; exact hzQ
          · intro hzQ; refine ⟨powerset_subset hQp z hzQ, ?_⟩
            by_cases hzT : z ∈ T; exact Or.inl hzT; exact Or.inr ⟨hzQ, hzT⟩
        have hDlen : D.length = 1 := by
          have hl := length_unionU_disjoint hU hTp hDp
          rw [hunion, hQlen, hTlen] at hl; omega
        match hDeq : D with
        | [x] =>
          have hxU : x ∈ Urest := powerset_subset hDp x (List.mem_cons_self ..)
          exact ⟨x, hxU, hunion⟩
        | [] | _ :: _ :: _ =>
          simp only [List.length_nil, List.length_cons] at hDlen; omega
      · rintro ⟨x, hxU, rfl⟩
        have hxp := hsing_pow x hxU
        have hlen := length_unionU_disjoint hU hTp hxp
        refine ⟨⟨unionU_mem_powerset U T [x], by rw [hlen, hTlen]; rfl⟩,
                (subsetB_eq_true _ _).mpr (subset_unionU_left hTp)⟩
    rw [hperm.length_eq, List.length_map, length_complU hU hTp, hTlen]
  rw [hQslen]

/-! ## Master Integer-to-Rational Bounds `phi5_avg_bound` and `psi6_avg_bound` -/

/-- Exact relation between `sosQuad24` on `[a, b, c, d]` and `sumInt (quadTo24 [a, b, c, d])`. -/
theorem sosQuad24_eq_sumInt_quadTo24 (ker : Nat → Nat → Nat → Int)
    (col : Nat → Bool) (edge : Nat → Nat → Bool)
    (hsym : ∀ x y, edge x y = edge y x) (hirr : ∀ x, edge x x = false)
    (a b c d : Nat) :
    sosQuad24 ker (col a) (col b) (col c) (col d)
      (edge a b) (edge a c) (edge a d) (edge b c) (edge b d) (edge c d) =
    sumInt (quadTo24 [a, b, c, d]) (fun p =>
      let (u, v, w1, w2) := p
      ker (typeIdx (col u) (col v) (edge u v))
          (flagIdx (col w1) (edge u w1) (edge v w1))
          (flagIdx (col w2) (edge u w2) (edge v w2))) := by
  unfold sosQuad24 quadTo24
  rw [sumInt_map]
  refine sumInt_congr (fun p _ => ?_)
  rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩
  have hcol : ∀ (x : Fin 4), col4 (col a) (col b) (col c) (col d) x =
      col (match x.val with | 0 => a | 1 => b | 2 => c | _ => d) := by
    intro ⟨xv, hxv⟩; match xv with | 0 | 1 | 2 | 3 => rfl
  have hedge : ∀ (x y : Fin 4), edge4 (edge a b) (edge a c) (edge a d) (edge b c) (edge b d) (edge c d) x y =
      edge (match x.val with | 0 => a | 1 => b | 2 => c | _ => d)
           (match y.val with | 0 => a | 1 => b | 2 => c | _ => d) := by
    intro ⟨xv, hxv⟩ ⟨yv, hyv⟩
    match xv, yv with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp [edge4, hirr]
    | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 => rfl
    | 1, 0 => exact hsym a b
    | 2, 0 => exact hsym a c
    | 3, 0 => exact hsym a d
    | 2, 1 => exact hsym b c
    | 3, 1 => exact hsym b d
    | 3, 2 => exact hsym c d
  simp only [hcol, hedge]

/-- **Master `Φ₅` Average Bound (Exact Finite `m ≥ 4`):**
    For any `U` (`U.Nodup`, `4 ≤ U.length`), any vertex color `col`, and any symmetric irreflexive
    edge relation `edge`:
    `(1 / (96 * choose m 3)) * ∑_{T ∈ kSubsets U 3} phi5OnTriple col edge T ≤ 9/4 + 1/(2*(m-3))`. -/
theorem phi5_avg_bound {U : List Nat} (hU : U.Nodup) (hm : 4 ≤ U.length)
    (col : Nat → Bool) (edge : Nat → Nat → Bool)
    (hsym : ∀ x y, edge x y = edge y x) (hirr : ∀ x, edge x x = false) :
    let m := U.length
    Q.divNat (Q.ofInt (sumInt (kSubsets U 3) (phi5OnTriple col edge)))
      (96 * choose m 3) (Nat.mul_pos (by decide) (choose_pos (by omega))) ≤
    cLam5Q + Q.mk' 1 (2 * (m - 3)) (by omega) := by
  intro m
  -- Step 1: Pointwise 1024-graph inequality summed over all Q ∈ kSubsets U 4:
  --   sum_Q phi5OnQuad Q + 4 * sum_Q sosQuad24 cert5Pair Q ≤ 864 * choose m 4
  have hpt : sumInt (kSubsets U 4) (phi5OnQuad col edge) +
      4 * sumInt (orderedQuads U) (fun p =>
        let (u, v, w1, w2) := p
        cert5Pair (typeIdx (col u) (col v) (edge u v))
          (flagIdx (col w1) (edge u w1) (edge v w1))
          (flagIdx (col w2) (edge u w2) (edge v w2))) ≤
      864 * (choose m 4 : Int) := by
    rw [sumInt_perm (orderedQuads_perm_flatMap_quadTo24 hU), sumInt_flatMap, ← sumInt_mul_left, ← sumInt_add]
    have hle : sumInt (kSubsets U 4) (fun Q => phi5OnQuad col edge Q +
        4 * sumInt (quadTo24 Q) (fun p =>
          let (u, v, w1, w2) := p
          cert5Pair (typeIdx (col u) (col v) (edge u v))
            (flagIdx (col w1) (edge u w1) (edge v w1))
            (flagIdx (col w2) (edge u w2) (edge v w2)))) ≤
        sumInt (kSubsets U 4) (fun _ => (864 : Int)) := by
      refine sumInt_le_sumInt (fun Q hQ => ?_)
      have hQlen := (mem_kSubsets_iff.mp hQ).2
      match Q with
      | [a, b, c, d] =>
        simp only [phi5OnQuad]
        rw [← sosQuad24_eq_sumInt_quadTo24 cert5Pair col edge hsym hirr a b c d]
        exact cert5_all_1024 (col a) (col b) (col c) (col d)
          (edge a b) (edge a c) (edge a d) (edge b c) (edge b d) (edge c d)
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [List.length_nil, List.length_cons] at hQlen; omega
    rw [sumInt_const, length_kSubsets, Int.mul_comm] at hle
    exact hle
  -- Step 2: Global SOS gives -sum_quads ≤ sum_triples ≤ 2 * m * (m-1) * (m-2)
  have hsos := cert5_global_sos_nonneg hU col edge
  have hdiag : sumInt (orderedTriples U) (fun p =>
        let (u, v, w) := p
        cert5Pair (typeIdx (col u) (col v) (edge u v))
          (flagIdx (col w) (edge u w) (edge v w))
          (flagIdx (col w) (edge u w) (edge v w))) ≤
      2 * ((m * (m - 1) * (m - 2) : Nat) : Int) := by
    have hle := sumInt_le_sumInt (xs := orderedTriples U)
      (f := fun p => let (u, v, w) := p; cert5Pair (typeIdx (col u) (col v) (edge u v))
        (flagIdx (col w) (edge u w) (edge v w)) (flagIdx (col w) (edge u w) (edge v w)))
      (g := fun _ => (2 : Int)) (fun _ _ => cert5Pair_diag_le _ _)
    rw [sumInt_const, length_orderedTriples hU, Int.mul_comm] at hle; exact hle
  -- Step 3: Relate sum_Q phi5OnQuad Q to (m - 3) * sum_T phi5OnTriple T
  have hq3 : sumInt (kSubsets U 4) (phi5OnQuad col edge) =
      ((m - 3 : Nat) : Int) * sumInt (kSubsets U 3) (phi5OnTriple col edge) := by
    rw [sumInt_kSubsets3_via_quads hU (phi5OnTriple col edge)]
    refine sumInt_congr (fun Q hQ => ?_)
    have hQlen := (mem_kSubsets_iff.mp hQ).2
    match Q with
    | [a, b, c, d] =>
      have hk3 : kSubsets [a, b, c, d] 3 = [[b, c, d], [a, c, d], [a, b, d], [a, b, c]] := rfl
      rw [hk3]
      simp only [phi5OnQuad, phi5Quad384, sumInt, phi5OnTriple]
      omega
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [List.length_nil, List.length_cons] at hQlen; omega
  -- Combine Steps 1-3 in pure Int:
  -- (m - 3) * S3 ≤ 864 * choose m 4 + 8 * m * (m - 1) * (m - 2)
  have hint : ((m - 3 : Nat) : Int) * sumInt (kSubsets U 3) (phi5OnTriple col edge) ≤
      864 * (choose m 4 : Int) + 8 * ((m * (m - 1) * (m - 2) : Nat) : Int) := by omega
  -- Multiply by (m - 3) and use 4 * choose m 4 = (m - 3) * choose m 3 and 24 * choose m 4 = m*(m-1)*(m-2)*(m-3)
  have hch4 := choose4_mul_4_eq hm
  have hch24 := choose4_mul_24 hm
  have hmul : ((m - 3 : Nat) : Int) * (((m - 3 : Nat) : Int) * sumInt (kSubsets U 3) (phi5OnTriple col edge)) ≤
      ((m - 3 : Nat) : Int) * (864 * (choose m 4 : Int) + 8 * ((m * (m - 1) * (m - 2) : Nat) : Int)) :=
    Int.mul_le_mul_of_nonneg_left hint (by omega)
  -- Express RHS as (choose m 3) * (m - 3) * (216 * (m - 3) + 48)
  -- Check: 864 * choose m 4 = 216 * (4 * choose m 4) = 216 * (m - 3) * choose m 3
  -- and (m - 3) * (8 * m*(m-1)*(m-2)) = 8 * (24 * choose m 4) = 48 * (4 * choose m 4) = 48 * (m - 3) * choose m 3
  have h864 : (864 : Int) * (choose m 4 : Int) = 216 * ((m - 3 : Nat) : Int) * (choose m 3 : Int) := by
    have h4 : (4 : Int) * (choose m 4 : Int) = ((m - 3 : Nat) : Int) * (choose m 3 : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) hch4; simp only [Int.natCast_mul] at this; exact this
    calc (864 : Int) * (choose m 4 : Int) = 216 * (4 * (choose m 4 : Int)) := by omega
      _ = 216 * (((m - 3 : Nat) : Int) * (choose m 3 : Int)) := by rw [h4]
      _ = 216 * ((m - 3 : Nat) : Int) * (choose m 3 : Int) := by ac_rfl
  have h8m : ((m - 3 : Nat) : Int) * (8 * ((m * (m - 1) * (m - 2) : Nat) : Int)) =
      48 * ((m - 3 : Nat) : Int) * (choose m 3 : Int) := by
    have h4 : (4 : Int) * (choose m 4 : Int) = ((m - 3 : Nat) : Int) * (choose m 3 : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) hch4; simp only [Int.natCast_mul] at this; exact this
    have h24 : (24 : Int) * (choose m 4 : Int) = ((m * (m - 1) * (m - 2) : Nat) : Int) * ((m - 3 : Nat) : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) hch24; simp only [Int.natCast_mul] at this; exact this
    calc ((m - 3 : Nat) : Int) * (8 * ((m * (m - 1) * (m - 2) : Nat) : Int))
        = 8 * (((m * (m - 1) * (m - 2) : Nat) : Int) * ((m - 3 : Nat) : Int)) := by ac_rfl
      _ = 8 * (24 * (choose m 4 : Int)) := by rw [← h24]
      _ = 48 * (4 * (choose m 4 : Int)) := by omega
      _ = 48 * (((m - 3 : Nat) : Int) * (choose m 3 : Int)) := by rw [h4]
      _ = 48 * ((m - 3 : Nat) : Int) * (choose m 3 : Int) := by ac_rfl
  -- Cancel (m - 3) > 0:
  have hcancel : ((m - 3 : Nat) : Int) * sumInt (kSubsets U 3) (phi5OnTriple col edge) ≤
      (216 * ((m - 3 : Nat) : Int) + 48) * (choose m 3 : Int) := by
    have hpos : (0 : Int) < ((m - 3 : Nat) : Int) := by omega
    have hr : ((m - 3 : Nat) : Int) * (864 * (choose m 4 : Int) + 8 * ((m * (m - 1) * (m - 2) : Nat) : Int)) =
        ((m - 3 : Nat) : Int) * ((216 * ((m - 3 : Nat) : Int) + 48) * (choose m 3 : Int)) := by
      rw [Int.mul_add, h864, h8m]
      have : ∀ (a b c : Int), a * (216 * a * c) + 48 * a * c = a * ((216 * a + 48) * c) := by
        intro a b c; rw [Int.add_mul, Int.mul_add]; ac_rfl
      exact this _ 0 _
    rw [hr] at hmul
    exact Int.le_of_mul_le_mul_left hmul hpos
  -- Convert to Q inequality: S3 / (96 * choose m 3) ≤ 9/4 + 1/(2*(m-3))
  show sumInt (kSubsets U 3) (phi5OnTriple col edge) * ((4 * (2 * (m - 3)) : Nat) : Int) ≤
       (9 * ((2 * (m - 3) : Nat) : Int) + 1 * 4) * ((1 * (96 * choose m 3) : Nat) : Int)
  simp only [Nat.one_mul, Int.one_mul, Int.natCast_mul]
  calc sumInt (kSubsets U 3) (phi5OnTriple col edge) * (4 * (2 * ((m - 3 : Nat) : Int)))
      = 8 * (((m - 3 : Nat) : Int) * sumInt (kSubsets U 3) (phi5OnTriple col edge)) := by ac_rfl
    _ ≤ 8 * ((216 * ((m - 3 : Nat) : Int) + 48) * (choose m 3 : Int)) := Int.mul_le_mul_of_nonneg_left hcancel (by omega)
    _ = (9 * (2 * ((m - 3 : Nat) : Int)) + 4) * (96 * (choose m 3 : Int)) := by
          rw [Int.add_mul, Int.mul_add, Int.add_mul]
          have e1 : (8 : Int) * (216 * ((m - 3 : Nat) : Int) * (choose m 3 : Int)) =
              9 * (2 * ((m - 3 : Nat) : Int)) * (96 * (choose m 3 : Int)) := by
            have h1728 : (8 : Int) * 216 = 9 * 2 * 96 := rfl
            calc (8 : Int) * (216 * ((m - 3 : Nat) : Int) * (choose m 3 : Int))
                = (8 * 216) * (((m - 3 : Nat) : Int) * (choose m 3 : Int)) := by ac_rfl
              _ = (9 * 2 * 96) * (((m - 3 : Nat) : Int) * (choose m 3 : Int)) := by rw [h1728]
              _ = 9 * (2 * ((m - 3 : Nat) : Int)) * (96 * (choose m 3 : Int)) := by ac_rfl
          have e2 : (8 : Int) * (48 * (choose m 3 : Int)) = 4 * (96 * (choose m 3 : Int)) := by omega
          rw [e1, e2]

/-- **Master `Ψ₆` Average Bound (Exact Finite `m ≥ 4`):**
    For any `U` (`U.Nodup`, `4 ≤ U.length`), any vertex color `col`, and any symmetric irreflexive
    edge relation `edge`:
    `(1 / (12 * choose m 4)) * ∑_{Q ∈ kSubsets U 4} psi6OnQuad col edge Q ≤ 81/32 + 25/(72*(m-3))`. -/
theorem psi6_avg_bound {U : List Nat} (hU : U.Nodup) (hm : 4 ≤ U.length)
    (col : Nat → Bool) (edge : Nat → Nat → Bool)
    (hsym : ∀ x y, edge x y = edge y x) (hirr : ∀ x, edge x x = false) :
    let m := U.length
    Q.divNat (Q.ofInt (sumInt (kSubsets U 4) (psi6OnQuad col edge)))
      (12 * choose m 4) (Nat.mul_pos (by decide) (choose_pos (by omega))) ≤
    cLam6Q + Q.mk' 25 (72 * (m - 3)) (by omega) := by
  intro m
  -- Step 1: Pointwise 1024-graph inequality summed over all Q ∈ kSubsets U 4:
  have hpt : 576 * sumInt (kSubsets U 4) (psi6OnQuad col edge) +
      sumInt (orderedQuads U) (fun p =>
        let (u, v, w1, w2) := p
        cert6Pair (typeIdx (col u) (col v) (edge u v))
          (flagIdx (col w1) (edge u w1) (edge v w1))
          (flagIdx (col w2) (edge u w2) (edge v w2))) ≤
      17496 * (choose m 4 : Int) := by
    rw [sumInt_perm (orderedQuads_perm_flatMap_quadTo24 hU), sumInt_flatMap, ← sumInt_mul_left, ← sumInt_add]
    have hle : sumInt (kSubsets U 4) (fun Q => 576 * psi6OnQuad col edge Q +
        sumInt (quadTo24 Q) (fun p =>
          let (u, v, w1, w2) := p
          cert6Pair (typeIdx (col u) (col v) (edge u v))
            (flagIdx (col w1) (edge u w1) (edge v w1))
            (flagIdx (col w2) (edge u w2) (edge v w2)))) ≤
        sumInt (kSubsets U 4) (fun _ => (17496 : Int)) := by
      refine sumInt_le_sumInt (fun Q hQ => ?_)
      have hQlen := (mem_kSubsets_iff.mp hQ).2
      match Q with
      | [a, b, c, d] =>
        simp only [psi6OnQuad]
        rw [← sosQuad24_eq_sumInt_quadTo24 cert6Pair col edge hsym hirr a b c d]
        exact cert6_all_1024 (col a) (col b) (col c) (col d)
          (edge a b) (edge a c) (edge a d) (edge b c) (edge b d) (edge c d)
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [List.length_nil, List.length_cons] at hQlen; omega
    rw [sumInt_const, length_kSubsets, Int.mul_comm] at hle
    exact hle
  -- Step 2: Global SOS gives -sum_quads ≤ sum_triples ≤ 100 * m * (m-1) * (m-2)
  have hsos := cert6_global_sos_nonneg hU col edge
  have hdiag : sumInt (orderedTriples U) (fun p =>
        let (u, v, w) := p
        cert6Pair (typeIdx (col u) (col v) (edge u v))
          (flagIdx (col w) (edge u w) (edge v w))
          (flagIdx (col w) (edge u w) (edge v w))) ≤
      100 * ((m * (m - 1) * (m - 2) : Nat) : Int) := by
    have hle := sumInt_le_sumInt (xs := orderedTriples U)
      (f := fun p => let (u, v, w) := p; cert6Pair (typeIdx (col u) (col v) (edge u v))
        (flagIdx (col w) (edge u w) (edge v w)) (flagIdx (col w) (edge u w) (edge v w)))
      (g := fun _ => (100 : Int)) (fun _ _ => cert6Pair_diag_le _ _)
    rw [sumInt_const, length_orderedTriples hU, Int.mul_comm] at hle; exact hle
  have hint : 576 * sumInt (kSubsets U 4) (psi6OnQuad col edge) ≤
      17496 * (choose m 4 : Int) + 100 * ((m * (m - 1) * (m - 2) : Nat) : Int) := by omega
  have hch24 : (24 : Int) * (choose m 4 : Int) = ((m * (m - 1) * (m - 2) : Nat) : Int) * ((m - 3 : Nat) : Int) := by
    have := congrArg (fun x : Nat => (x : Int)) (choose4_mul_24 hm)
    simp only [Int.natCast_mul] at this; exact this
  have hmul : ((m - 3 : Nat) : Int) * (576 * sumInt (kSubsets U 4) (psi6OnQuad col edge)) ≤
      ((m - 3 : Nat) : Int) * (17496 * (choose m 4 : Int) + 100 * ((m * (m - 1) * (m - 2) : Nat) : Int)) :=
    Int.mul_le_mul_of_nonneg_left hint (by omega)
  have h100 : ((m - 3 : Nat) : Int) * (100 * ((m * (m - 1) * (m - 2) : Nat) : Int)) =
      2400 * (choose m 4 : Int) := by
    calc ((m - 3 : Nat) : Int) * (100 * ((m * (m - 1) * (m - 2) : Nat) : Int))
        = 100 * (((m * (m - 1) * (m - 2) : Nat) : Int) * ((m - 3 : Nat) : Int)) := by ac_rfl
      _ = 100 * (24 * (choose m 4 : Int)) := by rw [← hch24]
      _ = 2400 * (choose m 4 : Int) := by omega
  rw [Int.mul_add, h100] at hmul
  -- Convert to Q inequality: S4 / (12 * choose m 4) ≤ 81/32 + 25/(72*(m-3))
  show sumInt (kSubsets U 4) (psi6OnQuad col edge) * ((32 * (72 * (m - 3)) : Nat) : Int) ≤
       (81 * ((72 * (m - 3) : Nat) : Int) + 25 * 32) * ((1 * (12 * choose m 4) : Nat) : Int)
  simp only [Nat.one_mul, Int.natCast_mul]
  calc sumInt (kSubsets U 4) (psi6OnQuad col edge) * (32 * (72 * ((m - 3 : Nat) : Int)))
      = 4 * (((m - 3 : Nat) : Int) * (576 * sumInt (kSubsets U 4) (psi6OnQuad col edge))) := by ac_rfl
    _ ≤ 4 * (((m - 3 : Nat) : Int) * (17496 * (choose m 4 : Int)) + 2400 * (choose m 4 : Int)) :=
          Int.mul_le_mul_of_nonneg_left hmul (by omega)
    _ = (81 * (72 * ((m - 3 : Nat) : Int)) + 25 * 32) * (12 * (choose m 4 : Int)) := by
          rw [Int.mul_add, Int.add_mul]
          have e1 : (4 : Int) * (((m - 3 : Nat) : Int) * (17496 * (choose m 4 : Int))) =
              81 * (72 * ((m - 3 : Nat) : Int)) * (12 * (choose m 4 : Int)) := by
            have : (4 : Int) * 17496 = 81 * 72 * 12 := rfl
            calc (4 : Int) * (((m - 3 : Nat) : Int) * (17496 * (choose m 4 : Int)))
                = (4 * 17496) * (((m - 3 : Nat) : Int) * (choose m 4 : Int)) := by ac_rfl
              _ = (81 * 72 * 12) * (((m - 3 : Nat) : Int) * (choose m 4 : Int)) := by rw [this]
              _ = 81 * (72 * ((m - 3 : Nat) : Int)) * (12 * (choose m 4 : Int)) := by ac_rfl
          have e2 : (4 : Int) * (2400 * (choose m 4 : Int)) = 25 * 32 * (12 * (choose m 4 : Int)) := by omega
          rw [e1, e2]

end AllLayerDk
