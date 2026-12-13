-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.HypergraphTuran.Hypergraph3

namespace DiscreteMath.HypergraphTuran

/-!
# Reusable 3-Uniform Hypergraph Flag-Algebra Kernel (`N = 6`)

Zero-Mathlib, choice-free, pure-kernel verification engine for 3-uniform hypergraph
flag-algebra sum-of-squares (SOS) bounds on `N = 6` vertices with type-4 (`4+1+1=6`)
and type-2 (`2+2+2=6`) flag blocks:

1. `BTree`: balanced binary tree for `O(log N)` pure-kernel table lookups.
2. Exact 20-bit canonical encoding `encode6 : Hypergraph3 6 → Nat` (bits `0..9` on `{0..4}`,
   bits `10..19` on triples containing vertex `5`), plus constructive `S_5` and `S_6`
   permutation actions verified by 1-line bitmask bijectivity (`mask == 31` / `mask == 63`).
3. Two-stage `5 → 6` symmetry-quotient completeness verifier (`check5Tree`, `checkExtTree`):
   proves that every `F`-free 6-vertex 3-graph is `S_6`-isomorphic to one of the canonical
   representatives `reps6`.
4. Exact integer rank-1 SOS blocks (`Q4 = ∑ w wᵀ`, `Q2 = ∑ w wᵀ`) with `S_6`-invariant
   evaluation `evalCert6Raw` and `8×`-faster symmetry-reduced evaluator `evalCert6Fast`.
5. Universal all-`n` finite Cauchy–Schwarz lifting (`flag_sdp_cert_all_n_bound`): lifts any
   verified 6-vertex certificate `(S, U, W4, W2)` to an explicit finite-`n` integer inequality
   `720 * S^2 * e(H) ≤ U * choose3 n + 120 * E_err * n^2` for ALL `n ≥ 6` and ALL `F`-free `H`.
-/

/-- Balanced binary tree for `O(log N)` pure-kernel lookups without linked-list traversal. -/
inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

/-- `O(d)` pure-kernel lookup in a depth-`d` binary tree. -/
def btreeGet {α : Type} : Nat → BTree α → Nat → α
  | 0, BTree.leaf a, _ => a
  | _ + 1, BTree.leaf a, _ => a
  | 0, BTree.node l _, _ => btreeGet 0 l 0
  | d + 1, BTree.node l r, idx =>
    if (idx >>> d) &&& 1 == 0 then btreeGet d l idx else btreeGet d r idx

/-- Canonical bit index (`0..19`) of an unordered triple `{a, b, c} ⊂ {0..5}`:
    bits `0..9` are the 10 triples on `{0..4}`, bits `10..19` are triples containing `5`. -/
def tripleBit6 (a b c : Nat) : Nat :=
  let (x, y) := if a < b then (a, b) else (b, a)
  let (y, z) := if y < c then (y, c) else (c, y)
  let (x, y) := if x < y then (x, y) else (y, x)
  match x, y, z with
  | 0, 1, 2 => 0 | 0, 1, 3 => 1 | 0, 1, 4 => 2 | 0, 2, 3 => 3 | 0, 2, 4 => 4
  | 0, 3, 4 => 5 | 1, 2, 3 => 6 | 1, 2, 4 => 7 | 1, 3, 4 => 8 | 2, 3, 4 => 9
  | 0, 1, 5 => 10 | 0, 2, 5 => 11 | 0, 3, 5 => 12 | 0, 4, 5 => 13 | 1, 2, 5 => 14
  | 1, 3, 5 => 15 | 1, 4, 5 => 16 | 2, 3, 5 => 17 | 2, 4, 5 => 18 | 3, 4, 5 => 19
  | _, _, _ => 0

/-- 20-bit canonical encoding of a 6-vertex 3-uniform hypergraph. -/
def encode6 (G : Hypergraph3 6) : Nat :=
  let b (a b c : Fin 6) (k : Nat) : Nat := if G.edge a b c then 1 <<< k else 0
  b 0 1 2 0 ||| b 0 1 3 1 ||| b 0 1 4 2 ||| b 0 2 3 3 ||| b 0 2 4 4 |||
  b 0 3 4 5 ||| b 1 2 3 6 ||| b 1 2 4 7 ||| b 1 3 4 8 ||| b 2 3 4 9 |||
  b 0 1 5 10 ||| b 0 2 5 11 ||| b 0 3 5 12 ||| b 0 4 5 13 ||| b 1 2 5 14 |||
  b 1 3 5 15 ||| b 1 4 5 16 ||| b 2 3 5 17 ||| b 2 4 5 18 ||| b 3 4 5 19

/-- Edge bit of a 20-bit encoded 6-graph on `(a, b, c) : Fin 6`. -/
def bitEdge6 (m : Nat) (a b c : Fin 6) : Bool :=
  decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) &&
    (((m >>> tripleBit6 a.val b.val c.val) &&& 1) == 1)

theorem tripleBit6_sym12 (a b c : Fin 6) :
    tripleBit6 a.val b.val c.val = tripleBit6 b.val a.val c.val := by
  revert a b c; decide

theorem tripleBit6_sym23 (a b c : Fin 6) :
    tripleBit6 a.val b.val c.val = tripleBit6 a.val c.val b.val := by
  revert a b c; decide

/-- Decode a 20-bit `Nat` into a `Hypergraph3 6`. -/
def decode6 (m : Nat) : Hypergraph3 6 where
  edge := bitEdge6 m
  sym12 a b c := by
    unfold bitEdge6
    rw [tripleBit6_sym12 a b c]
    by_cases h1 : a = b; · subst h1; simp
    by_cases h2 : a = c; · subst h2; simp
    by_cases h3 : b = c; · subst h3; simp
    simp [h1, Ne.symm h1, h2, h3]
  sym23 a b c := by
    unfold bitEdge6
    rw [tripleBit6_sym23 a b c]
    by_cases h1 : a = b; · subst h1; simp
    by_cases h2 : a = c; · subst h2; simp
    by_cases h3 : b = c; · subst h3; simp
    simp [h1, h2, h3, Ne.symm h3]
  irrefl12 a b := by simp [bitEdge6]

private theorem testBit_one_of_ne_zero {m : Nat} (hm : m ≠ 0) : Nat.testBit 1 m = false := by
  cases m with
  | zero => contradiction
  | succ r => simp [Nat.testBit_succ]

/-- Every `G : Hypergraph3 6` is recovered identically from `encode6 G`. -/
theorem decode6_encode6_edge (G : Hypergraph3 6) (a b c : Fin 6) :
    (decode6 (encode6 G)).edge a b c = G.edge a b c := by
  by_cases h1 : a = b
  · subst h1; simp [decode6, bitEdge6, G.irrefl12]
  by_cases h2 : a = c
  · subst h2; simp [decode6, bitEdge6, G.irrefl13]
  by_cases h3 : b = c
  · subst h3; simp [decode6, bitEdge6, G.irrefl23]
  have hcheck : ∀ (x y z : Fin 6), x.val < y.val → y.val < z.val →
      ((encode6 G >>> tripleBit6 x.val y.val z.val) &&& 1 == 1) = G.edge x y z := by
    intro x y z hxy hyz
    unfold encode6
    have hbit : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 : Bool)
        (k : Nat), k < 20 →
        ((((if b0 then 1 <<< 0 else 0) ||| (if b1 then 1 <<< 1 else 0) |||
           (if b2 then 1 <<< 2 else 0) ||| (if b3 then 1 <<< 3 else 0) |||
           (if b4 then 1 <<< 4 else 0) ||| (if b5 then 1 <<< 5 else 0) |||
           (if b6 then 1 <<< 6 else 0) ||| (if b7 then 1 <<< 7 else 0) |||
           (if b8 then 1 <<< 8 else 0) ||| (if b9 then 1 <<< 9 else 0) |||
           (if b10 then 1 <<< 10 else 0) ||| (if b11 then 1 <<< 11 else 0) |||
           (if b12 then 1 <<< 12 else 0) ||| (if b13 then 1 <<< 13 else 0) |||
           (if b14 then 1 <<< 14 else 0) ||| (if b15 then 1 <<< 15 else 0) |||
           (if b16 then 1 <<< 16 else 0) ||| (if b17 then 1 <<< 17 else 0) |||
           (if b18 then 1 <<< 18 else 0) ||| (if b19 then 1 <<< 19 else 0)) >>> k) &&& 1 == 1) =
        match k with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4
        | 5 => b5 | 6 => b6 | 7 => b7 | 8 => b8 | 9 => b9
        | 10 => b10 | 11 => b11 | 12 => b12 | 13 => b13 | 14 => b14
        | 15 => b15 | 16 => b16 | 17 => b17 | 18 => b18 | _ => b19 := by
      intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 k hk
      have htb : ∀ m : Nat, (((m >>> k) &&& 1) == 1) = m.testBit k := by
        intro m
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        rfl
      rw [htb]
      simp only [Nat.testBit_or]
      have hterm : ∀ (b : Bool) (j : Nat), (if b then 1 <<< j else 0).testBit k = (b && decide (k = j)) := by
        intro b j
        cases b
        · simp
        · simp only [↓reduceIte, Nat.testBit_shiftLeft, Bool.true_and]
          by_cases hkj : k = j
          · subst hkj; simp
          · by_cases hge : j ≤ k
            · have hpos : k - j ≠ 0 := by omega
              simp [hkj, hge, testBit_one_of_ne_zero hpos]
            · simp [hkj, hge]
      simp only [hterm]
      have hk20 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
                  k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
      rcases hk20 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hx6 : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 := by omega
    have hy6 : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨ y.val = 4 ∨ y.val = 5 := by omega
    have hz6 : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 ∨ z.val = 3 ∨ z.val = 4 ∨ z.val = 5 := by omega
    match x, y, z with
    | ⟨xi, hxi⟩, ⟨yi, hyi⟩, ⟨zi, hzi⟩ =>
      dsimp only at hxy hyz hx6 hy6 hz6 ⊢
      rcases hx6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hz6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | omega | exact hbit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  have hab : a.val ≠ b.val := fun h => h1 (Fin.ext h)
  have hac : a.val ≠ c.val := fun h => h2 (Fin.ext h)
  have hbc : b.val ≠ c.val := fun h => h3 (Fin.ext h)
  have hord := Hypergraph3.nat_triple_order hab hac hbc
  rcases hord with ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩
  · simp only [decode6, bitEdge6, h1, h2, h3, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    exact hcheck a b c o1 o2
  · rw [(decode6 (encode6 G)).sym12 a b c, G.sym12 a b c]
    simp only [decode6, bitEdge6, Ne.symm h1, h2, h3, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    exact hcheck b a c o1 o2
  · rw [(decode6 (encode6 G)).sym13 a b c, G.sym13 a b c]
    simp only [decode6, bitEdge6, Ne.symm h1, Ne.symm h2, Ne.symm h3, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    exact hcheck c b a o1 o2
  · rw [(decode6 (encode6 G)).sym23 a b c, G.sym23 a b c]
    simp only [decode6, bitEdge6, h1, h2, Ne.symm h3, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    exact hcheck a c b o1 o2
  · rw [(decode6 (encode6 G)).sym_cyc a b c, G.sym_cyc a b c]
    simp only [decode6, bitEdge6, Ne.symm h1, Ne.symm h2, h3, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    exact hcheck b c a o1 o2
  · rw [(decode6 (encode6 G)).sym_cyc a b c, (decode6 (encode6 G)).sym_cyc b c a,
        G.sym_cyc a b c, G.sym_cyc b c a]
    simp only [decode6, bitEdge6, h1, Ne.symm h2, Ne.symm h3, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    exact hcheck c a b o1 o2

theorem encode6_lt (G : Hypergraph3 6) : encode6 G < 1048576 := by
  unfold encode6
  have hle : ∀ (b : Bool) (k : Nat), k < 20 → (if b then 1 <<< k else 0) < 1048576 := by
    intro b k hk
    cases b
    · exact Nat.zero_lt_succ _
    · simp only [↓reduceIte]
      have : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [this]
      calc 2 ^ k ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
        _ < 1048576 := by decide
  have hor : ∀ a b : Nat, a < 1048576 → b < 1048576 → (a ||| b) < 1048576 := by
    intro a b ha hb
    exact Nat.or_lt_two_pow (n := 20) ha hb
  repeat' first | exact hor _ _ (hle _ _ (by decide)) (hle _ _ (by decide)) | apply hor _ _ _ (hle _ _ (by decide))

/-! ### Packed Permutations `S_5` and `S_6` and Bitmask Bijectivity -/

/-- Packed 18-bit permutation `p` (`6 × 3` bits) is a valid bijection on `{0..5}`
    iff all 6 images are `< 6` and their bitmask union equals `63 = 0b111111`. -/
def isBij6 (p : Nat) : Bool :=
  let p0 := p &&& 7; let p1 := (p >>> 3) &&& 7; let p2 := (p >>> 6) &&& 7
  let p3 := (p >>> 9) &&& 7; let p4 := (p >>> 12) &&& 7; let p5 := (p >>> 15) &&& 7
  (p0 < 6) && (p1 < 6) && (p2 < 6) && (p3 < 6) && (p4 < 6) && (p5 < 6) &&
  (((1 <<< p0) ||| (1 <<< p1) ||| (1 <<< p2) ||| (1 <<< p3) ||| (1 <<< p4) ||| (1 <<< p5)) == 63)

/-- Function `Fin 6 → Fin 6` decoded from a packed 18-bit permutation `p`. -/
def perm6Fn (p : Nat) (i : Fin 6) : Fin 6 :=
  let v := (p >>> (3 * i.val)) &&& 7
  if h : v < 6 then ⟨v, h⟩ else ⟨0, by decide⟩

/-- Constructive inverse of `perm6Fn p` (scans `Fin 6` for the preimage). -/
def perm6Inv (p : Nat) (y : Fin 6) : Fin 6 :=
  if perm6Fn p 0 == y then 0
  else if perm6Fn p 1 == y then 1
  else if perm6Fn p 2 == y then 2
  else if perm6Fn p 3 == y then 3
  else if perm6Fn p 4 == y then 4
  else 5

private def pop6 (x : Nat) : Nat :=
  (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) +
  (if x.testBit 2 then 1 else 0) + (if x.testBit 3 then 1 else 0) +
  (if x.testBit 4 then 1 else 0) + (if x.testBit 5 then 1 else 0)

private theorem pop6_or_le (x y : Nat) : pop6 (x ||| y) ≤ pop6 x + pop6 y := by
  unfold pop6
  simp only [Nat.testBit_or]
  have hb : ∀ a b : Bool, (if a || b then 1 else 0) ≤ (if a then 1 else 0) + (if b then 1 else 0) := by
    intro a b; cases a <;> cases b <;> decide
  have h0 := hb (x.testBit 0) (y.testBit 0)
  have h1 := hb (x.testBit 1) (y.testBit 1)
  have h2 := hb (x.testBit 2) (y.testBit 2)
  have h3 := hb (x.testBit 3) (y.testBit 3)
  have h4 := hb (x.testBit 4) (y.testBit 4)
  have h5 := hb (x.testBit 5) (y.testBit 5)
  omega

private theorem pop6_shift_le_one (a : Fin 6) : pop6 (1 <<< a.val) ≤ 1 := by
  revert a; decide

private theorem testBit_shift1 (a y : Fin 6) : (1 <<< a.val).testBit y.val = decide (y = a) := by
  revert a y; decide

private theorem pop6_or5_ne_63 (b0 b1 b2 b3 b4 : Fin 6) :
    ((1 <<< b0.val) ||| (1 <<< b1.val) ||| (1 <<< b2.val) ||| (1 <<< b3.val) ||| (1 <<< b4.val)) ≠ 63 := by
  intro heq
  have hp63 : pop6 63 = 6 := by decide
  have hle : pop6 ((1 <<< b0.val) ||| (1 <<< b1.val) ||| (1 <<< b2.val) ||| (1 <<< b3.val) ||| (1 <<< b4.val)) ≤ 5 := by
    have h1 := pop6_or_le ((1 <<< b0.val) ||| (1 <<< b1.val) ||| (1 <<< b2.val) ||| (1 <<< b3.val)) (1 <<< b4.val)
    have h2 := pop6_or_le ((1 <<< b0.val) ||| (1 <<< b1.val) ||| (1 <<< b2.val)) (1 <<< b3.val)
    have h3 := pop6_or_le ((1 <<< b0.val) ||| (1 <<< b1.val)) (1 <<< b2.val)
    have h4 := pop6_or_le (1 <<< b0.val) (1 <<< b1.val)
    have s0 := pop6_shift_le_one b0; have s1 := pop6_shift_le_one b1; have s2 := pop6_shift_le_one b2
    have s3 := pop6_shift_le_one b3; have s4 := pop6_shift_le_one b4
    omega
  rw [heq, hp63] at hle
  omega

private theorem bij6_6tuple (a0 a1 a2 a3 a4 a5 : Fin 6)
    (h : ((1 <<< a0.val) ||| (1 <<< a1.val) ||| (1 <<< a2.val) |||
          (1 <<< a3.val) ||| (1 <<< a4.val) ||| (1 <<< a5.val)) = 63) :
    (∀ y : Fin 6, y = a0 ∨ y = a1 ∨ y = a2 ∨ y = a3 ∨ y = a4 ∨ y = a5) ∧
    (a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧ a0 ≠ a5 ∧
     a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a1 ≠ a5 ∧
     a2 ≠ a3 ∧ a2 ≠ a4 ∧ a2 ≠ a5 ∧
     a3 ≠ a4 ∧ a3 ≠ a5 ∧ a4 ≠ a5) := by
  have hsurj : ∀ y : Fin 6, y = a0 ∨ y = a1 ∨ y = a2 ∨ y = a3 ∨ y = a4 ∨ y = a5 := by
    intro y
    have h63 : (63 : Nat).testBit y.val = true := by
      revert y; decide
    rw [← h] at h63
    simp only [Nat.testBit_or, testBit_shift1, Bool.or_eq_true, decide_eq_true_eq] at h63
    rcases h63 with (((((e | e) | e) | e) | e) | e)
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
  have hperm6 : ∀ (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 : Fin 6),
      (x0 = y0 ∨ x0 = y1 ∨ x0 = y2 ∨ x0 = y3 ∨ x0 = y4) →
      (x1 = y0 ∨ x1 = y1 ∨ x1 = y2 ∨ x1 = y3 ∨ x1 = y4) →
      (x2 = y0 ∨ x2 = y1 ∨ x2 = y2 ∨ x2 = y3 ∨ x2 = y4) →
      (x3 = y0 ∨ x3 = y1 ∨ x3 = y2 ∨ x3 = y3 ∨ x3 = y4) →
      (x4 = y0 ∨ x4 = y1 ∨ x4 = y2 ∨ x4 = y3 ∨ x4 = y4) →
      (x5 = y0 ∨ x5 = y1 ∨ x5 = y2 ∨ x5 = y3 ∨ x5 = y4) →
      ((1 <<< x0.val) ||| (1 <<< x1.val) ||| (1 <<< x2.val) |||
       (1 <<< x3.val) ||| (1 <<< x4.val) ||| (1 <<< x5.val)) ≠ 63 := by
    intro x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 h0 h1 h2 h3 h4 h5 heq
    apply pop6_or5_ne_63 y0 y1 y2 y3 y4
    apply Nat.eq_of_testBit_eq; intro k
    have h63 : ∀ k, (63 : Nat).testBit k = decide (k < 6) := by
      intro k
      by_cases hk : k < 6
      · have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · rw [Nat.testBit_lt_two_pow (calc (63 : Nat) < 2 ^ 6 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega))]
        simp [hk]
    have hle : ∀ (u : Fin 6), (u = y0 ∨ u = y1 ∨ u = y2 ∨ u = y3 ∨ u = y4) →
        (1 <<< u.val).testBit k = true →
        ((1 <<< y0.val) ||| (1 <<< y1.val) ||| (1 <<< y2.val) ||| (1 <<< y3.val) ||| (1 <<< y4.val)).testBit k = true := by
      intro u hu ht
      simp only [Nat.testBit_or, Bool.or_eq_true]
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (Or.inl ht)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ht)))
      · exact Or.inl (Or.inl (Or.inr ht))
      · exact Or.inl (Or.inr ht)
      · exact Or.inr ht
    by_cases hk : k < 6
    · rw [h63 k]; simp only [hk, decide_true]
      have hx : ((1 <<< x0.val) ||| (1 <<< x1.val) ||| (1 <<< x2.val) |||
          (1 <<< x3.val) ||| (1 <<< x4.val) ||| (1 <<< x5.val)).testBit k = true := by
        rw [heq, h63 k]; simp [hk]
      simp only [Nat.testBit_or, Bool.or_eq_true] at hx
      rcases hx with (((((ht | ht) | ht) | ht) | ht) | ht)
      · exact hle x0 h0 ht
      · exact hle x1 h1 ht
      · exact hle x2 h2 ht
      · exact hle x3 h3 ht
      · exact hle x4 h4 ht
      · exact hle x5 h5 ht
    · rw [h63 k]; simp only [hk, decide_false]
      have hlt5 : ((1 <<< y0.val) ||| (1 <<< y1.val) ||| (1 <<< y2.val) ||| (1 <<< y3.val) ||| (1 <<< y4.val)) < 2 ^ 6 := by
        have hlt1 : ∀ u : Fin 6, (1 <<< u.val) < 2 ^ 6 := by
          intro u; rw [Nat.shiftLeft_eq, Nat.one_mul]
          calc 2 ^ u.val ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
            _ < 2 ^ 6 := by decide
        exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (hlt1 y0) (hlt1 y1)) (hlt1 y2)) (hlt1 y3)) (hlt1 y4)
      exact Nat.testBit_lt_two_pow (calc _ < 2 ^ 6 := hlt5
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨hsurj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; subst e; exact hperm6 a0 a0 a2 a3 a4 a5 a0 a2 a3 a4 a5 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  · intro e; subst e; exact hperm6 a0 a1 a0 a3 a4 a5 a0 a1 a3 a4 a5 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  · intro e; subst e; exact hperm6 a0 a1 a2 a0 a4 a5 a0 a1 a2 a4 a5 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  · intro e; subst e; exact hperm6 a0 a1 a2 a3 a0 a5 a0 a1 a2 a3 a5 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  · intro e; subst e; exact hperm6 a0 a1 a2 a3 a4 a0 a0 a1 a2 a3 a4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (Or.inl rfl) h
  · intro e; subst e; exact hperm6 a0 a1 a1 a3 a4 a5 a0 a1 a3 a4 a5 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  · intro e; subst e; exact hperm6 a0 a1 a2 a1 a4 a5 a0 a1 a2 a4 a5 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  · intro e; subst e; exact hperm6 a0 a1 a2 a3 a1 a5 a0 a1 a2 a3 a5 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  · intro e; subst e; exact hperm6 a0 a1 a2 a3 a4 a1 a0 a1 a2 a3 a4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (Or.inr (Or.inl rfl)) h
  · intro e; subst e; exact hperm6 a0 a1 a2 a2 a4 a5 a0 a1 a2 a4 a5 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  · intro e; subst e; exact hperm6 a0 a1 a2 a3 a2 a5 a0 a1 a2 a3 a5 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  · intro e; subst e; exact hperm6 a0 a1 a2 a3 a4 a2 a0 a1 a2 a3 a4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (Or.inr (Or.inr (Or.inl rfl))) h
  · intro e; subst e; exact hperm6 a0 a1 a2 a3 a3 a5 a0 a1 a2 a3 a5 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  · intro e; subst e; exact hperm6 a0 a1 a2 a3 a4 a3 a0 a1 a2 a3 a4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h
  · intro e; subst e; exact hperm6 a0 a1 a2 a3 a4 a4 a0 a1 a2 a3 a4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h

private theorem fin6_beq_self : ∀ a : Fin 6, (a == a) = true := by decide

private theorem fin6_beq_ne : ∀ a b : Fin 6, a ≠ b → (a == b) = false := by decide

theorem isBij6_left_inv (p : Nat) (h : isBij6 p = true) (i : Fin 6) :
    perm6Inv p (perm6Fn p i) = i := by
  unfold isBij6 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hmask⟩
  let a0 : Fin 6 := ⟨p &&& 7, h0⟩
  let a1 : Fin 6 := ⟨(p >>> 3) &&& 7, h1⟩
  let a2 : Fin 6 := ⟨(p >>> 6) &&& 7, h2⟩
  let a3 : Fin 6 := ⟨(p >>> 9) &&& 7, h3⟩
  let a4 : Fin 6 := ⟨(p >>> 12) &&& 7, h4⟩
  let a5 : Fin 6 := ⟨(p >>> 15) &&& 7, h5⟩
  have ⟨_, hne⟩ := bij6_6tuple a0 a1 a2 a3 a4 a5 hmask
  have hf0 : perm6Fn p 0 = a0 := by unfold perm6Fn; change (if h : (p &&& 7) < 6 then ⟨p &&& 7, h⟩ else 0) = a0; simp [h0]; rfl
  have hf1 : perm6Fn p 1 = a1 := by unfold perm6Fn; change (if h : ((p >>> 3) &&& 7) < 6 then ⟨(p >>> 3) &&& 7, h⟩ else 0) = a1; simp [h1]; rfl
  have hf2 : perm6Fn p 2 = a2 := by unfold perm6Fn; change (if h : ((p >>> 6) &&& 7) < 6 then ⟨(p >>> 6) &&& 7, h⟩ else 0) = a2; simp [h2]; rfl
  have hf3 : perm6Fn p 3 = a3 := by unfold perm6Fn; change (if h : ((p >>> 9) &&& 7) < 6 then ⟨(p >>> 9) &&& 7, h⟩ else 0) = a3; simp [h3]; rfl
  have hf4 : perm6Fn p 4 = a4 := by unfold perm6Fn; change (if h : ((p >>> 12) &&& 7) < 6 then ⟨(p >>> 12) &&& 7, h⟩ else 0) = a4; simp [h4]; rfl
  have hf5 : perm6Fn p 5 = a5 := by unfold perm6Fn; change (if h : ((p >>> 15) &&& 7) < 6 then ⟨(p >>> 15) &&& 7, h⟩ else 0) = a5; simp [h5]; rfl
  rcases hne with ⟨n01, n02, n03, n04, n05, n12, n13, n14, n15, n23, n24, n25, n34, n35, n45⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · unfold perm6Inv; simp only [hf0, fin6_beq_self, ↓reduceIte]
  · unfold perm6Inv; simp only [hf0, hf1, fin6_beq_self, fin6_beq_ne _ _ n01, Bool.false_eq_true, ↓reduceIte]
  · unfold perm6Inv; simp only [hf0, hf1, hf2, fin6_beq_self, fin6_beq_ne _ _ n02, fin6_beq_ne _ _ n12, Bool.false_eq_true, ↓reduceIte]
  · unfold perm6Inv; simp only [hf0, hf1, hf2, hf3, fin6_beq_self, fin6_beq_ne _ _ n03, fin6_beq_ne _ _ n13, fin6_beq_ne _ _ n23, Bool.false_eq_true, ↓reduceIte]
  · unfold perm6Inv; simp only [hf0, hf1, hf2, hf3, hf4, fin6_beq_self, fin6_beq_ne _ _ n04, fin6_beq_ne _ _ n14, fin6_beq_ne _ _ n24, fin6_beq_ne _ _ n34, Bool.false_eq_true, ↓reduceIte]
  · unfold perm6Inv; simp only [hf0, hf1, hf2, hf3, hf4, hf5, fin6_beq_ne _ _ n05, fin6_beq_ne _ _ n15, fin6_beq_ne _ _ n25, fin6_beq_ne _ _ n35, fin6_beq_ne _ _ n45, Bool.false_eq_true, ↓reduceIte]

theorem isBij6_right_inv (p : Nat) (h : isBij6 p = true) (y : Fin 6) :
    perm6Fn p (perm6Inv p y) = y := by
  unfold isBij6 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hmask⟩
  let a0 : Fin 6 := ⟨p &&& 7, h0⟩
  let a1 : Fin 6 := ⟨(p >>> 3) &&& 7, h1⟩
  let a2 : Fin 6 := ⟨(p >>> 6) &&& 7, h2⟩
  let a3 : Fin 6 := ⟨(p >>> 9) &&& 7, h3⟩
  let a4 : Fin 6 := ⟨(p >>> 12) &&& 7, h4⟩
  let a5 : Fin 6 := ⟨(p >>> 15) &&& 7, h5⟩
  have ⟨hsurj, _⟩ := bij6_6tuple a0 a1 a2 a3 a4 a5 hmask
  have hf0 : perm6Fn p 0 = a0 := by unfold perm6Fn; change (if h : (p &&& 7) < 6 then ⟨p &&& 7, h⟩ else 0) = a0; simp [h0]; rfl
  have hf1 : perm6Fn p 1 = a1 := by unfold perm6Fn; change (if h : ((p >>> 3) &&& 7) < 6 then ⟨(p >>> 3) &&& 7, h⟩ else 0) = a1; simp [h1]; rfl
  have hf2 : perm6Fn p 2 = a2 := by unfold perm6Fn; change (if h : ((p >>> 6) &&& 7) < 6 then ⟨(p >>> 6) &&& 7, h⟩ else 0) = a2; simp [h2]; rfl
  have hf3 : perm6Fn p 3 = a3 := by unfold perm6Fn; change (if h : ((p >>> 9) &&& 7) < 6 then ⟨(p >>> 9) &&& 7, h⟩ else 0) = a3; simp [h3]; rfl
  have hf4 : perm6Fn p 4 = a4 := by unfold perm6Fn; change (if h : ((p >>> 12) &&& 7) < 6 then ⟨(p >>> 12) &&& 7, h⟩ else 0) = a4; simp [h4]; rfl
  have hf5 : perm6Fn p 5 = a5 := by unfold perm6Fn; change (if h : ((p >>> 15) &&& 7) < 6 then ⟨(p >>> 15) &&& 7, h⟩ else 0) = a5; simp [h5]; rfl
  unfold perm6Inv
  split; · rename_i h'; exact beq_iff_eq.mp h'
  rename_i nh0
  split; · rename_i h'; exact beq_iff_eq.mp h'
  rename_i nh1
  split; · rename_i h'; exact beq_iff_eq.mp h'
  rename_i nh2
  split; · rename_i h'; exact beq_iff_eq.mp h'
  rename_i nh3
  split; · rename_i h'; exact beq_iff_eq.mp h'
  rename_i nh4
  rcases hsurj y with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; rw [hf0] at nh0; exact nh0 (fin6_beq_self _)
  · exfalso; rw [hf1] at nh1; exact nh1 (fin6_beq_self _)
  · exfalso; rw [hf2] at nh2; exact nh2 (fin6_beq_self _)
  · exfalso; rw [hf3] at nh3; exact nh3 (fin6_beq_self _)
  · exfalso; rw [hf4] at nh4; exact nh4 (fin6_beq_self _)
  · exact hf5

/-- Apply a packed 18-bit permutation `p` to a 20-bit encoded 6-graph `m`
    (representing the pullback `decode6 m |>.pull (perm6Inv p)` so bit `i` moves to `p(i)`!). -/
def applyPerm6 (p : Nat) (m : Nat) : Nat :=
  let p0 := p &&& 7; let p1 := (p >>> 3) &&& 7; let p2 := (p >>> 6) &&& 7
  let p3 := (p >>> 9) &&& 7; let p4 := (p >>> 12) &&& 7; let p5 := (p >>> 15) &&& 7
  (((m >>> 0) &&& 1) <<< tripleBit6 p0 p1 p2) |||
  (((m >>> 1) &&& 1) <<< tripleBit6 p0 p1 p3) |||
  (((m >>> 2) &&& 1) <<< tripleBit6 p0 p1 p4) |||
  (((m >>> 3) &&& 1) <<< tripleBit6 p0 p2 p3) |||
  (((m >>> 4) &&& 1) <<< tripleBit6 p0 p2 p4) |||
  (((m >>> 5) &&& 1) <<< tripleBit6 p0 p3 p4) |||
  (((m >>> 6) &&& 1) <<< tripleBit6 p1 p2 p3) |||
  (((m >>> 7) &&& 1) <<< tripleBit6 p1 p2 p4) |||
  (((m >>> 8) &&& 1) <<< tripleBit6 p1 p3 p4) |||
  (((m >>> 9) &&& 1) <<< tripleBit6 p2 p3 p4) |||
  (((m >>> 10) &&& 1) <<< tripleBit6 p0 p1 p5) |||
  (((m >>> 11) &&& 1) <<< tripleBit6 p0 p2 p5) |||
  (((m >>> 12) &&& 1) <<< tripleBit6 p0 p3 p5) |||
  (((m >>> 13) &&& 1) <<< tripleBit6 p0 p4 p5) |||
  (((m >>> 14) &&& 1) <<< tripleBit6 p1 p2 p5) |||
  (((m >>> 15) &&& 1) <<< tripleBit6 p1 p3 p5) |||
  (((m >>> 16) &&& 1) <<< tripleBit6 p1 p4 p5) |||
  (((m >>> 17) &&& 1) <<< tripleBit6 p2 p3 p5) |||
  (((m >>> 18) &&& 1) <<< tripleBit6 p2 p4 p5) |||
  (((m >>> 19) &&& 1) <<< tripleBit6 p3 p4 p5)

private def triple6A (k : Nat) : Fin 6 :=
  match k with | 0|1|2|3|4|5|10|11|12|13 => 0 | 6|7|8|14|15|16 => 1 | 9|17|18 => 2 | _ => 3

private def triple6B (k : Nat) : Fin 6 :=
  match k with | 0|1|2|10 => 1 | 3|4|6|7|11|14 => 2 | 5|8|9|12|15|17 => 3 | _ => 4

private def triple6C (k : Nat) : Fin 6 :=
  match k with | 0 => 2 | 1|3|6 => 3 | 2|4|5|7|8|9 => 4 | _ => 5

private theorem tripleBit6_sort_mem :
    ∀ (a b c : Fin 6), a ≠ b → a ≠ c → b ≠ c →
      let t := tripleBit6 a.val b.val c.val
      (triple6A t = a ∨ triple6A t = b ∨ triple6A t = c) ∧
      (triple6B t = a ∨ triple6B t = b ∨ triple6B t = c) ∧
      (triple6C t = a ∨ triple6C t = b ∨ triple6C t = c) ∧
      (a = triple6A t ∨ a = triple6B t ∨ a = triple6C t) ∧
      (b = triple6A t ∨ b = triple6B t ∨ b = triple6C t) ∧
      (c = triple6A t ∨ c = triple6B t ∨ c = triple6C t) := by
  decide

private theorem triple6_uniq :
    ∀ (t1 t2 : Fin 20),
      ((triple6A t1.val = triple6A t2.val ∨ triple6A t1.val = triple6B t2.val ∨ triple6A t1.val = triple6C t2.val) ∧
       (triple6B t1.val = triple6A t2.val ∨ triple6B t1.val = triple6B t2.val ∨ triple6B t1.val = triple6C t2.val) ∧
       (triple6C t1.val = triple6A t2.val ∨ triple6C t1.val = triple6B t2.val ∨ triple6C t1.val = triple6C t2.val)) →
      t1 = t2 := by
  decide

private theorem tripleBit6_lt20 : ∀ (a b c : Fin 6), tripleBit6 a.val b.val c.val < 20 := by
  decide

/-- Key semantic bridge: for any `G : Hypergraph3 6` and valid bijection `p`,
    `encode6 (G.pull (perm6Inv p)) = applyPerm6 p (encode6 G)`! -/
theorem encode6_pull_inv (G : Hypergraph3 6) (p : Nat) (hb : isBij6 p = true) :
    encode6 (G.pull (perm6Inv p)) = applyPerm6 p (encode6 G) := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hlt1 : encode6 (G.pull (perm6Inv p)) < 2 ^ 20 := encode6_lt _
  have hlt2 : applyPerm6 p (encode6 G) < 2 ^ 20 := by
    unfold applyPerm6
    have htb_lt : ∀ a b c : Nat, tripleBit6 a b c < 20 := by
      intro a b c
      unfold tripleBit6
      dsimp only
      split <;> decide
    have hshift : ∀ (m i a b c : Nat), (((m >>> i) &&& 1) <<< tripleBit6 a b c) < 2 ^ 20 := by
      intro m i a b c
      have h1 : (m >>> i) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
      have h2 := htb_lt a b c
      rw [Nat.shiftLeft_eq]
      calc ((m >>> i) &&& 1) * 2 ^ tripleBit6 a b c
          ≤ 1 * 2 ^ tripleBit6 a b c := Nat.mul_le_mul_right _ h1
        _ = 2 ^ tripleBit6 a b c := Nat.one_mul _
        _ ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
        _ < 2 ^ 20 := by decide
    repeat' first | exact Nat.or_lt_two_pow (hshift _ _ _ _ _) (hshift _ _ _ _ _) | apply Nat.or_lt_two_pow _ (hshift _ _ _ _ _)
  by_cases hk : k < 20
  · have hleft : (encode6 (G.pull (perm6Inv p))).testBit k =
        (decode6 (encode6 (G.pull (perm6Inv p)))).edge (triple6A k) (triple6B k) (triple6C k) := by
      have htb_eq : ∀ (m : Nat) (x y z : Fin 6), x ≠ y → x ≠ z → y ≠ z →
          tripleBit6 x.val y.val z.val = k →
          m.testBit k = (decode6 m).edge x y z := by
        intro m x y z h1 h2 h3 htk
        simp only [decode6, bitEdge6, h1, h2, h3, ne_eq, not_false_eq_true, decide_true, Bool.true_and, htk]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        rfl
      have hk20 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
                  k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
      rcases hk20 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact htb_eq _ _ _ _ (by decide) (by decide) (by decide) rfl
    rw [hleft, decode6_encode6_edge]
    have hbit_rhs : ∀ (m : Nat) (x y z : Fin 6), x ≠ y → x ≠ z → y ≠ z →
        (applyPerm6 p m).testBit (tripleBit6 x.val y.val z.val) =
        (decode6 m).edge (perm6Inv p x) (perm6Inv p y) (perm6Inv p z) := by
      intro m x y z hxy hxz hyz
      have hpinv_inj : Function.Injective (perm6Inv p) := by
        intro u v huv
        have := congrArg (perm6Fn p) huv
        rwa [isBij6_right_inv p hb u, isBij6_right_inv p hb v] at this
      have hb_unfold := hb
      unfold isBij6 at hb_unfold
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb_unfold
      rcases hb_unfold with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hmask⟩
      have hfn_eq : ∀ i : Fin 6, (perm6Fn p i).val = (p >>> (3 * i.val)) &&& 7 := by
        intro i
        match i with
        | ⟨0, _⟩ => unfold perm6Fn; change (if h : (p &&& 7) < 6 then ⟨p &&& 7, h⟩ else (0 : Fin 6)).val = _; simp [h0]
        | ⟨1, _⟩ => unfold perm6Fn; change (if h : ((p >>> 3) &&& 7) < 6 then ⟨(p >>> 3) &&& 7, h⟩ else (0 : Fin 6)).val = _; simp [h1]
        | ⟨2, _⟩ => unfold perm6Fn; change (if h : ((p >>> 6) &&& 7) < 6 then ⟨(p >>> 6) &&& 7, h⟩ else (0 : Fin 6)).val = _; simp [h2]
        | ⟨3, _⟩ => unfold perm6Fn; change (if h : ((p >>> 9) &&& 7) < 6 then ⟨(p >>> 9) &&& 7, h⟩ else (0 : Fin 6)).val = _; simp [h3]
        | ⟨4, _⟩ => unfold perm6Fn; change (if h : ((p >>> 12) &&& 7) < 6 then ⟨(p >>> 12) &&& 7, h⟩ else (0 : Fin 6)).val = _; simp [h4]
        | ⟨5, _⟩ => unfold perm6Fn; change (if h : ((p >>> 15) &&& 7) < 6 then ⟨(p >>> 15) &&& 7, h⟩ else (0 : Fin 6)).val = _; simp [h5]
      unfold applyPerm6
      simp only [Nat.testBit_or]
      have hterm : ∀ (ti a b c : Nat),
          ((((m >>> ti) &&& 1) <<< tripleBit6 a b c).testBit (tripleBit6 x.val y.val z.val)) =
          ((((m >>> ti) &&& 1) == 1) && decide (tripleBit6 x.val y.val z.val = tripleBit6 a b c)) := by
        intro ti a b c
        have hbit01 : (m >>> ti) &&& 1 = 0 ∨ (m >>> ti) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
        rcases hbit01 with hz | ho
        · rw [hz]; simp only [Nat.zero_shiftLeft, Nat.zero_testBit, show (0 == 1) = false from rfl, Bool.false_and]
        · rw [ho]; simp only [Nat.testBit_shiftLeft, show (1 == 1) = true from rfl, Bool.true_and]
          by_cases heq : tripleBit6 x.val y.val z.val = tripleBit6 a b c
          · rw [heq]; simp
          · by_cases hge : tripleBit6 a b c ≤ tripleBit6 x.val y.val z.val
            · have hne : tripleBit6 x.val y.val z.val - tripleBit6 a b c ≠ 0 := by omega
              simp [heq, hge, testBit_one_of_ne_zero hne]
            · simp [heq, hge]
      simp only [hterm]
      have htb_inj : ∀ (u1 u2 u3 v1 v2 v3 : Fin 6),
          u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
          (tripleBit6 u1.val u2.val u3.val = tripleBit6 v1.val v2.val v3.val ↔
           tripleBit6 (perm6Inv p u1).val (perm6Inv p u2).val (perm6Inv p u3).val =
           tripleBit6 (perm6Inv p v1).val (perm6Inv p v2).val (perm6Inv p v3).val) := by
        have hset : ∀ (u1 u2 u3 v1 v2 v3 : Fin 6),
            u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
            (tripleBit6 u1.val u2.val u3.val = tripleBit6 v1.val v2.val v3.val ↔
             ((u1 = v1 ∨ u1 = v2 ∨ u1 = v3) ∧ (u2 = v1 ∨ u2 = v2 ∨ u2 = v3) ∧ (u3 = v1 ∨ u3 = v2 ∨ u3 = v3))) := by
          intro u1 u2 u3 v1 v2 v3 hu12 hu13 hu23 hv12 hv13 hv23
          have su := tripleBit6_sort_mem u1 u2 u3 hu12 hu13 hu23
          have sv := tripleBit6_sort_mem v1 v2 v3 hv12 hv13 hv23
          dsimp only at su sv
          constructor
          · intro heq
            rw [heq] at su
            have lift : ∀ x : Fin 6, (x = triple6A (tripleBit6 v1.val v2.val v3.val) ∨
                x = triple6B (tripleBit6 v1.val v2.val v3.val) ∨
                x = triple6C (tripleBit6 v1.val v2.val v3.val)) → (x = v1 ∨ x = v2 ∨ x = v3) := by
              intro x hx
              rcases hx with rfl | rfl | rfl
              · exact sv.1
              · exact sv.2.1
              · exact sv.2.2.1
            exact ⟨lift u1 su.2.2.2.1, lift u2 su.2.2.2.2.1, lift u3 su.2.2.2.2.2⟩
          · intro ⟨m1, m2, m3⟩
            have hlt_u := tripleBit6_lt20 u1 u2 u3
            have hlt_v := tripleBit6_lt20 v1 v2 v3
            have hfeq := triple6_uniq ⟨tripleBit6 u1.val u2.val u3.val, hlt_u⟩ ⟨tripleBit6 v1.val v2.val v3.val, hlt_v⟩ (by
              have lift2 : ∀ x : Fin 6, (x = u1 ∨ x = u2 ∨ x = u3) →
                  (x = triple6A (tripleBit6 v1.val v2.val v3.val) ∨
                   x = triple6B (tripleBit6 v1.val v2.val v3.val) ∨
                   x = triple6C (tripleBit6 v1.val v2.val v3.val)) := by
                intro x hx
                have hv_mem : x = v1 ∨ x = v2 ∨ x = v3 := by
                  rcases hx with rfl | rfl | rfl
                  · exact m1
                  · exact m2
                  · exact m3
                rcases hv_mem with rfl | rfl | rfl
                · exact sv.2.2.2.1
                · exact sv.2.2.2.2.1
                · exact sv.2.2.2.2.2
              exact ⟨lift2 _ su.1, lift2 _ su.2.1, lift2 _ su.2.2.1⟩)
            exact congrArg Fin.val hfeq
        intro u1 u2 u3 v1 v2 v3 hu12 hu13 hu23 hv12 hv13 hv23
        rw [hset u1 u2 u3 v1 v2 v3 hu12 hu13 hu23 hv12 hv13 hv23,
            hset _ _ _ _ _ _ (hpinv_inj.ne hu12) (hpinv_inj.ne hu13) (hpinv_inj.ne hu23)
              (hpinv_inj.ne hv12) (hpinv_inj.ne hv13) (hpinv_inj.ne hv23)]
        have hinj_iff : ∀ s t : Fin 6, perm6Inv p s = perm6Inv p t ↔ s = t :=
          fun s t => ⟨fun e => hpinv_inj e, fun e => congrArg (perm6Inv p) e⟩
        simp only [hinj_iff]
      have hfn_inj : Function.Injective (perm6Fn p) := by
        intro u v huv
        have := congrArg (perm6Inv p) huv
        rwa [isBij6_left_inv p hb u, isBij6_left_inv p hb v] at this
      have hrew : ∀ (i j l : Fin 6), i ≠ j → i ≠ l → j ≠ l →
          decide (tripleBit6 x.val y.val z.val =
            tripleBit6 ((p >>> (3 * i.val)) &&& 7) ((p >>> (3 * j.val)) &&& 7) ((p >>> (3 * l.val)) &&& 7)) =
          decide (tripleBit6 (perm6Inv p x).val (perm6Inv p y).val (perm6Inv p z).val = tripleBit6 i.val j.val l.val) := by
        intro i j l hij hil hjl
        rw [← hfn_eq i, ← hfn_eq j, ← hfn_eq l]
        apply decide_eq_decide.mpr
        rw [htb_inj x y z (perm6Fn p i) (perm6Fn p j) (perm6Fn p l) hxy hxz hyz
              (hfn_inj.ne hij) (hfn_inj.ne hil) (hfn_inj.ne hjl),
            isBij6_left_inv p hb i, isBij6_left_inv p hb j, isBij6_left_inv p hb l]
      have h0' : p &&& 7 = (p >>> (3 * (0 : Fin 6).val)) &&& 7 := rfl
      have h1' : (p >>> 3) &&& 7 = (p >>> (3 * (1 : Fin 6).val)) &&& 7 := rfl
      have h2' : (p >>> 6) &&& 7 = (p >>> (3 * (2 : Fin 6).val)) &&& 7 := rfl
      have h3' : (p >>> 9) &&& 7 = (p >>> (3 * (3 : Fin 6).val)) &&& 7 := rfl
      have h4' : (p >>> 12) &&& 7 = (p >>> (3 * (4 : Fin 6).val)) &&& 7 := rfl
      have h5' : (p >>> 15) &&& 7 = (p >>> (3 * (5 : Fin 6).val)) &&& 7 := rfl
      rw [h0', h1', h2', h3', h4', h5']
      rw [hrew 0 1 2 (by decide) (by decide) (by decide),
          hrew 0 1 3 (by decide) (by decide) (by decide),
          hrew 0 1 4 (by decide) (by decide) (by decide),
          hrew 0 2 3 (by decide) (by decide) (by decide),
          hrew 0 2 4 (by decide) (by decide) (by decide),
          hrew 0 3 4 (by decide) (by decide) (by decide),
          hrew 1 2 3 (by decide) (by decide) (by decide),
          hrew 1 2 4 (by decide) (by decide) (by decide),
          hrew 1 3 4 (by decide) (by decide) (by decide),
          hrew 2 3 4 (by decide) (by decide) (by decide),
          hrew 0 1 5 (by decide) (by decide) (by decide),
          hrew 0 2 5 (by decide) (by decide) (by decide),
          hrew 0 3 5 (by decide) (by decide) (by decide),
          hrew 0 4 5 (by decide) (by decide) (by decide),
          hrew 1 2 5 (by decide) (by decide) (by decide),
          hrew 1 3 5 (by decide) (by decide) (by decide),
          hrew 1 4 5 (by decide) (by decide) (by decide),
          hrew 2 3 5 (by decide) (by decide) (by decide),
          hrew 2 4 5 (by decide) (by decide) (by decide),
          hrew 3 4 5 (by decide) (by decide) (by decide)]
      simp only [decode6, bitEdge6, hpinv_inj.ne hxy, hpinv_inj.ne hxz, hpinv_inj.ne hyz,
        ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      have htb_lt20 := tripleBit6_lt20 (perm6Inv p x) (perm6Inv p y) (perm6Inv p z)
      generalize hti : tripleBit6 (perm6Inv p x).val (perm6Inv p y).val (perm6Inv p z).val = ti at htb_lt20 ⊢
      have hti20 : ti = 0 ∨ ti = 1 ∨ ti = 2 ∨ ti = 3 ∨ ti = 4 ∨ ti = 5 ∨ ti = 6 ∨ ti = 7 ∨ ti = 8 ∨ ti = 9 ∨
                   ti = 10 ∨ ti = 11 ∨ ti = 12 ∨ ti = 13 ∨ ti = 14 ∨ ti = 15 ∨ ti = 16 ∨ ti = 17 ∨ ti = 18 ∨ ti = 19 := by omega
      simp only [
        show tripleBit6 (0 : Fin 6).val (1 : Fin 6).val (2 : Fin 6).val = 0 from rfl,
        show tripleBit6 (0 : Fin 6).val (1 : Fin 6).val (3 : Fin 6).val = 1 from rfl,
        show tripleBit6 (0 : Fin 6).val (1 : Fin 6).val (4 : Fin 6).val = 2 from rfl,
        show tripleBit6 (0 : Fin 6).val (2 : Fin 6).val (3 : Fin 6).val = 3 from rfl,
        show tripleBit6 (0 : Fin 6).val (2 : Fin 6).val (4 : Fin 6).val = 4 from rfl,
        show tripleBit6 (0 : Fin 6).val (3 : Fin 6).val (4 : Fin 6).val = 5 from rfl,
        show tripleBit6 (1 : Fin 6).val (2 : Fin 6).val (3 : Fin 6).val = 6 from rfl,
        show tripleBit6 (1 : Fin 6).val (2 : Fin 6).val (4 : Fin 6).val = 7 from rfl,
        show tripleBit6 (1 : Fin 6).val (3 : Fin 6).val (4 : Fin 6).val = 8 from rfl,
        show tripleBit6 (2 : Fin 6).val (3 : Fin 6).val (4 : Fin 6).val = 9 from rfl,
        show tripleBit6 (0 : Fin 6).val (1 : Fin 6).val (5 : Fin 6).val = 10 from rfl,
        show tripleBit6 (0 : Fin 6).val (2 : Fin 6).val (5 : Fin 6).val = 11 from rfl,
        show tripleBit6 (0 : Fin 6).val (3 : Fin 6).val (5 : Fin 6).val = 12 from rfl,
        show tripleBit6 (0 : Fin 6).val (4 : Fin 6).val (5 : Fin 6).val = 13 from rfl,
        show tripleBit6 (1 : Fin 6).val (2 : Fin 6).val (5 : Fin 6).val = 14 from rfl,
        show tripleBit6 (1 : Fin 6).val (3 : Fin 6).val (5 : Fin 6).val = 15 from rfl,
        show tripleBit6 (1 : Fin 6).val (4 : Fin 6).val (5 : Fin 6).val = 16 from rfl,
        show tripleBit6 (2 : Fin 6).val (3 : Fin 6).val (5 : Fin 6).val = 17 from rfl,
        show tripleBit6 (2 : Fin 6).val (4 : Fin 6).val (5 : Fin 6).val = 18 from rfl,
        show tripleBit6 (3 : Fin 6).val (4 : Fin 6).val (5 : Fin 6).val = 19 from rfl]
      rcases hti20 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Nat.reduceEqDiff, decide_true, decide_false, Bool.and_true, Bool.and_false,
                   Bool.or_false, Bool.false_or]
    have htb_k : tripleBit6 (triple6A k).val (triple6B k).val (triple6C k).val = k ∧
        triple6A k ≠ triple6B k ∧ triple6A k ≠ triple6C k ∧ triple6B k ≠ triple6C k := by
      have hk20 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
                  k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
      rcases hk20 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hrhs := hbit_rhs (encode6 G) (triple6A k) (triple6B k) (triple6C k) htb_k.2.1 htb_k.2.2.1 htb_k.2.2.2
    rw [htb_k.1, decode6_encode6_edge] at hrhs
    exact hrhs.symm
  · have h1 := Nat.testBit_lt_two_pow (calc encode6 (G.pull (perm6Inv p)) < 2 ^ 20 := hlt1
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega))
    have h2 := Nat.testBit_lt_two_pow (calc applyPerm6 p (encode6 G) < 2 ^ 20 := hlt2
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega))
    rw [h1, h2]

/-! ### 5-to-6 Symmetry-Quotient Witness Verification -/

/-- Check if a 10-bit 5-graph mask has at most `maxQ` edges on every 4-subset of `{0..4}`. -/
def isFree5 (maxQ : Nat) (m5 : Nat) : Bool :=
  (((m5 >>> 0) &&& 1) + ((m5 >>> 1) &&& 1) + ((m5 >>> 3) &&& 1) + ((m5 >>> 6) &&& 1) ≤ maxQ) &&
  (((m5 >>> 0) &&& 1) + ((m5 >>> 2) &&& 1) + ((m5 >>> 4) &&& 1) + ((m5 >>> 7) &&& 1) ≤ maxQ) &&
  (((m5 >>> 1) &&& 1) + ((m5 >>> 2) &&& 1) + ((m5 >>> 5) &&& 1) + ((m5 >>> 8) &&& 1) ≤ maxQ) &&
  (((m5 >>> 3) &&& 1) + ((m5 >>> 4) &&& 1) + ((m5 >>> 5) &&& 1) + ((m5 >>> 9) &&& 1) ≤ maxQ) &&
  (((m5 >>> 6) &&& 1) + ((m5 >>> 7) &&& 1) + ((m5 >>> 8) &&& 1) + ((m5 >>> 9) &&& 1) ≤ maxQ)

/-- Check if a 20-bit 6-graph mask has at most `maxQ` edges on every 4-subset of `{0..5}`. -/
def isFree6 (maxQ : Nat) (m : Nat) : Bool :=
  isFree5 maxQ m &&
  (((m >>> 0) &&& 1) + ((m >>> 10) &&& 1) + ((m >>> 11) &&& 1) + ((m >>> 14) &&& 1) ≤ maxQ) &&
  (((m >>> 1) &&& 1) + ((m >>> 10) &&& 1) + ((m >>> 12) &&& 1) + ((m >>> 15) &&& 1) ≤ maxQ) &&
  (((m >>> 2) &&& 1) + ((m >>> 10) &&& 1) + ((m >>> 13) &&& 1) + ((m >>> 16) &&& 1) ≤ maxQ) &&
  (((m >>> 3) &&& 1) + ((m >>> 11) &&& 1) + ((m >>> 12) &&& 1) + ((m >>> 17) &&& 1) ≤ maxQ) &&
  (((m >>> 4) &&& 1) + ((m >>> 11) &&& 1) + ((m >>> 13) &&& 1) + ((m >>> 18) &&& 1) ≤ maxQ) &&
  (((m >>> 5) &&& 1) + ((m >>> 12) &&& 1) + ((m >>> 13) &&& 1) + ((m >>> 19) &&& 1) ≤ maxQ) &&
  (((m >>> 6) &&& 1) + ((m >>> 14) &&& 1) + ((m >>> 15) &&& 1) + ((m >>> 17) &&& 1) ≤ maxQ) &&
  (((m >>> 7) &&& 1) + ((m >>> 14) &&& 1) + ((m >>> 16) &&& 1) + ((m >>> 18) &&& 1) ≤ maxQ) &&
  (((m >>> 8) &&& 1) + ((m >>> 15) &&& 1) + ((m >>> 16) &&& 1) + ((m >>> 19) &&& 1) ≤ maxQ) &&
  (((m >>> 9) &&& 1) + ((m >>> 17) &&& 1) + ((m >>> 18) &&& 1) + ((m >>> 19) &&& 1) ≤ maxQ)

/-- A 6-vertex `K_4^{3-}`-free hypergraph passes `isFree6 2`. -/
theorem isFree6_two_of_K4MinusFree (G : Hypergraph3 6) (hF : G.IsK4MinusFree) :
    isFree6 2 (encode6 G) = true := by
  have hq : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (((encode6 G >>> tripleBit6 a.val b.val c.val) &&& 1) +
       ((encode6 G >>> tripleBit6 a.val b.val d.val) &&& 1) +
       ((encode6 G >>> tripleBit6 a.val c.val d.val) &&& 1) +
       ((encode6 G >>> tripleBit6 b.val c.val d.val) &&& 1)) ≤ 2 := by
    intro a b c d hab hac had hbc hbd hcd
    have hbit : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
        ((encode6 G >>> tripleBit6 x.val y.val z.val) &&& 1) = if G.edge x y z then 1 else 0 := by
      intro x y z h1 h2 h3
      have hd := decode6_encode6_edge G x y z
      simp only [decode6, bitEdge6, h1, h2, h3, ne_eq, not_false_eq_true, decide_true, Bool.true_and] at hd
      have h01 : (encode6 G >>> tripleBit6 x.val y.val z.val) &&& 1 = 0 ∨
                 (encode6 G >>> tripleBit6 x.val y.val z.val) &&& 1 = 1 := by
        rw [Nat.and_one_is_mod]; omega
      rcases h01 with hz | ho
      · rw [hz] at hd ⊢; rw [← hd]; rfl
      · rw [ho] at hd ⊢; rw [← hd]; rfl
    rw [hbit a b c hab hac hbc, hbit a b d hab had hbd,
        hbit a c d hac had hcd, hbit b c d hbc hbd hcd]
    cases e1 : G.edge a b c <;> cases e2 : G.edge a b d <;>
      cases e3 : G.edge a c d <;> cases e4 : G.edge b c d <;> try decide
    · -- (false, true, true, true): vertex d is in (a,b,d), (a,c,d), (b,c,d)
      exfalso; exact hF d a b c (Ne.symm had) (Ne.symm hbd) (Ne.symm hcd) hab hac hbc
        ⟨by rw [G.sym_cyc]; exact e2,
         by rw [G.sym_cyc]; exact e3,
         by rw [G.sym_cyc]; exact e4⟩
    · -- (true, false, true, true): vertex c is in (a,b,c), (a,c,d), (b,c,d)
      exfalso; exact hF c a b d (Ne.symm hac) (Ne.symm hbc) hcd hab had hbd
        ⟨by rw [G.sym_cyc]; exact e1,
         by rw [G.sym12]; exact e3,
         by rw [G.sym12]; exact e4⟩
    · -- (true, true, false, true): vertex b is in (a,b,c), (a,b,d), (b,c,d)
      exfalso; exact hF b a c d (Ne.symm hab) hbc hbd hac had hcd
        ⟨by rw [G.sym12]; exact e1,
         by rw [G.sym12]; exact e2,
         e4⟩
    · -- (true, true, true, false): vertex a is in (a,b,c), (a,b,d), (a,c,d)
      exfalso; exact hF a b c d hab hac had hbc hbd hcd ⟨e1, e2, e3⟩
    · -- (true, true, true, true): vertex a is in (a,b,c), (a,b,d), (a,c,d)
      exfalso; exact hF a b c d hab hac had hbc hbd hcd ⟨e1, e2, e3⟩
  unfold isFree6 isFree5
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact hq 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A 6-vertex `K_4^3`-free hypergraph passes `isFree6 3`. -/
theorem isFree6_three_of_K4Free (G : Hypergraph3 6) (hF : G.IsK4Free) :
    isFree6 3 (encode6 G) = true := by
  have hq : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (((encode6 G >>> tripleBit6 a.val b.val c.val) &&& 1) +
       ((encode6 G >>> tripleBit6 a.val b.val d.val) &&& 1) +
       ((encode6 G >>> tripleBit6 a.val c.val d.val) &&& 1) +
       ((encode6 G >>> tripleBit6 b.val c.val d.val) &&& 1)) ≤ 3 := by
    intro a b c d hab hac had hbc hbd hcd
    have hbit : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
        ((encode6 G >>> tripleBit6 x.val y.val z.val) &&& 1) = if G.edge x y z then 1 else 0 := by
      intro x y z h1 h2 h3
      have hd := decode6_encode6_edge G x y z
      simp only [decode6, bitEdge6, h1, h2, h3, ne_eq, not_false_eq_true, decide_true, Bool.true_and] at hd
      have h01 : (encode6 G >>> tripleBit6 x.val y.val z.val) &&& 1 = 0 ∨
                 (encode6 G >>> tripleBit6 x.val y.val z.val) &&& 1 = 1 := by
        rw [Nat.and_one_is_mod]; omega
      rcases h01 with hz | ho
      · rw [hz] at hd ⊢; rw [← hd]; rfl
      · rw [ho] at hd ⊢; rw [← hd]; rfl
    rw [hbit a b c hab hac hbc, hbit a b d hab had hbd,
        hbit a c d hac had hcd, hbit b c d hbc hbd hcd]
    cases e1 : G.edge a b c <;> cases e2 : G.edge a b d <;>
      cases e3 : G.edge a c d <;> cases e4 : G.edge b c d <;> try decide
    exfalso; exact hF a b c d hab hac had hbc hbd hcd ⟨e1, e2, e3, e4⟩
  unfold isFree6 isFree5
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact hq 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hq 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

namespace FlagKernel

/-! ### Stage-1 (`Fin 1024 → Reps5`) and Stage-2 (`Reps5 × Fin 1024 → Reps6`) Orbit Completeness -/

/-- Binary-tree check over `2^d` consecutive 5-graphs starting at `base`:
    for every `m5 ∈ [base, base + 2^d)`, if `isFree5 maxQ m5 = true`, then the next witness
    `w` in `ws` packs `(r5Idx <<< 18) ||| p` where `isBij6 p = true`, `p` fixes vertex `5`,
    and `applyPerm6 p m5 = btreeGet depth5 reps5Tree r5Idx`. -/
def check5Tree (maxQ depth5 : Nat) (reps5Tree : BTree Nat) :
    Nat → Nat → List Nat → Option (List Nat)
  | 0, m5, ws =>
    if isFree5 maxQ m5 then
      match ws with
      | [] => none
      | w :: rest =>
        let r5Idx := w >>> 18
        let p := w &&& 262143
        let fixes5 := (((p >>> 15) &&& 7) == 5)
        if isBij6 p && fixes5 && (applyPerm6 p m5 == btreeGet depth5 reps5Tree r5Idx) then
          some rest
        else
          none
    else
      some ws
  | d + 1, base, ws =>
    match check5Tree maxQ depth5 reps5Tree d base ws with
    | none => none
    | some ws' => check5Tree maxQ depth5 reps5Tree d (base + (1 <<< d)) ws'

/-- Binary-tree check over `2^d` consecutive 10-bit extensions `L` of a canonical 5-graph `r5`:
    for every `L ∈ [base, base + 2^d)`, if `isFree6 maxQ (r5 ||| (L <<< 10)) = true`, then
    the next witness `w` in `ws` packs `(r6Idx <<< 18) ||| p` where `isBij6 p = true` and
    `applyPerm6 p (r5 ||| (L <<< 10)) = btreeGet depth6 reps6Tree r6Idx`. -/
def checkExtTree (maxQ depth6 : Nat) (reps6Tree : BTree Nat) (r5 : Nat) :
    Nat → Nat → List Nat → Option (List Nat)
  | 0, L, ws =>
    let m := r5 ||| (L <<< 10)
    if isFree6 maxQ m then
      match ws with
      | [] => none
      | w :: rest =>
        let r6Idx := w >>> 18
        let p := w &&& 262143
        if isBij6 p && (applyPerm6 p m == btreeGet depth6 reps6Tree r6Idx) then
          some rest
        else
          none
    else
      some ws
  | d + 1, base, ws =>
    match checkExtTree maxQ depth6 reps6Tree r5 d base ws with
    | none => none
    | some ws' => checkExtTree maxQ depth6 reps6Tree r5 d (base + (1 <<< d)) ws'

theorem check5Tree_sound (maxQ depth5 : Nat) (reps5Tree : BTree Nat)
    (d base : Nat) (ws wsOut : List Nat)
    (h : check5Tree maxQ depth5 reps5Tree d base ws = some wsOut) :
    ∀ m5 : Nat, base ≤ m5 → m5 < base + (1 <<< d) → isFree5 maxQ m5 = true →
      ∃ r5Idx p, isBij6 p = true ∧ ((p >>> 15) &&& 7) = 5 ∧
        applyPerm6 p m5 = btreeGet depth5 reps5Tree r5Idx := by
  induction d generalizing base ws wsOut with
  | zero =>
    intro m5 hlo hhi hf
    have heq : m5 = base := by
      have h1 : (1 <<< 0 : Nat) = 1 := rfl
      omega
    subst heq
    unfold check5Tree at h
    simp only [hf, ↓reduceIte] at h
    cases ws with
    | nil => simp at h
    | cons w rest =>
      dsimp only at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact ⟨w >>> 18, w &&& 262143, hcond.1.1, hcond.1.2, hcond.2⟩
      · simp at h
  | succ d ih =>
    intro m5 hlo hhi hf
    unfold check5Tree at h
    cases hleft : check5Tree maxQ depth5 reps5Tree d base ws with
    | none => rw [hleft] at h; simp at h
    | some ws' =>
      rw [hleft] at h
      dsimp only at h
      have hpow : (1 <<< (d + 1) : Nat) = (1 <<< d) + (1 <<< d) := by
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      by_cases hmid : m5 < base + (1 <<< d)
      · exact ih base ws ws' hleft m5 hlo hmid hf
      · exact ih (base + (1 <<< d)) ws' wsOut h m5 (by omega) (by omega) hf

theorem checkExtTree_sound (maxQ depth6 : Nat) (reps6Tree : BTree Nat) (r5 : Nat)
    (d base : Nat) (ws wsOut : List Nat)
    (h : checkExtTree maxQ depth6 reps6Tree r5 d base ws = some wsOut) :
    ∀ L : Nat, base ≤ L → L < base + (1 <<< d) → isFree6 maxQ (r5 ||| (L <<< 10)) = true →
      ∃ r6Idx p, isBij6 p = true ∧
        applyPerm6 p (r5 ||| (L <<< 10)) = btreeGet depth6 reps6Tree r6Idx := by
  induction d generalizing base ws wsOut with
  | zero =>
    intro L hlo hhi hf
    have heq : L = base := by
      have h1 : (1 <<< 0 : Nat) = 1 := rfl
      omega
    subst heq
    unfold checkExtTree at h
    simp only [hf, ↓reduceIte] at h
    cases ws with
    | nil => simp at h
    | cons w rest =>
      dsimp only at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact ⟨w >>> 18, w &&& 262143, hcond.1, hcond.2⟩
      · simp at h
  | succ d ih =>
    intro L hlo hhi hf
    unfold checkExtTree at h
    cases hleft : checkExtTree maxQ depth6 reps6Tree r5 d base ws with
    | none => rw [hleft] at h; simp at h
    | some ws' =>
      rw [hleft] at h
      dsimp only at h
      have hpow : (1 <<< (d + 1) : Nat) = (1 <<< d) + (1 <<< d) := by
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      by_cases hmid : L < base + (1 <<< d)
      · exact ih base ws ws' hleft L hlo hmid hf
      · exact ih (base + (1 <<< d)) ws' wsOut h L (by omega) (by omega) hf

/-- Helper: if `p` is a bijection on `Fin 6` fixing `5`, then for any 20-bit `m`,
    the lower 10 bits of `applyPerm6 p m` equal `applyPerm6 p (m &&& 1023)`. -/
theorem applyPerm6_low10_of_fixes5 (p m : Nat) (hb : isBij6 p = true)
    (hf5 : ((p >>> 15) &&& 7) = 5) :
    (applyPerm6 p m) &&& 1023 = applyPerm6 p (m &&& 1023) := by
  -- Prove bit-by-bit. Bits < 10 come strictly from triples on {0..4}, which map to {0..4} since p(5) = 5.
  apply Nat.eq_of_testBit_eq
  intro k
  have h1023 : ∀ x : Nat, (x &&& 1023).testBit k = (decide (k < 10) && x.testBit k) := by
    intro x
    rw [Nat.testBit_and]
    have htb : (1023 : Nat).testBit k = decide (k < 10) := by
      by_cases hk : k < 10
      · have hk10 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
        rcases hk10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · have hlt : (1023 : Nat) < 2 ^ k := calc
          (1023 : Nat) < 2 ^ 10 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow hlt]
        simp [hk]
    rw [htb, Bool.and_comm]
  rw [h1023]
  have hb_u := hb
  unfold isBij6 at hb_u
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb_u
  rcases hb_u with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hmask⟩
  let a0 : Fin 6 := ⟨p &&& 7, h0⟩
  let a1 : Fin 6 := ⟨(p >>> 3) &&& 7, h1⟩
  let a2 : Fin 6 := ⟨(p >>> 6) &&& 7, h2⟩
  let a3 : Fin 6 := ⟨(p >>> 9) &&& 7, h3⟩
  let a4 : Fin 6 := ⟨(p >>> 12) &&& 7, h4⟩
  let a5 : Fin 6 := ⟨(p >>> 15) &&& 7, h5⟩
  have ⟨_, hne⟩ := bij6_6tuple a0 a1 a2 a3 a4 a5 hmask
  rcases hne with ⟨n01, n02, n03, n04, n05, n12, n13, n14, n15, n23, n24, n25, n34, n35, n45⟩
  have ha0 : p &&& 7 < 5 := by
    have : p &&& 7 ≠ (p >>> 15) &&& 7 := fun e => n05 (Fin.ext e)
    omega
  have ha1 : (p >>> 3) &&& 7 < 5 := by
    have : (p >>> 3) &&& 7 ≠ (p >>> 15) &&& 7 := fun e => n15 (Fin.ext e)
    omega
  have ha2 : (p >>> 6) &&& 7 < 5 := by
    have : (p >>> 6) &&& 7 ≠ (p >>> 15) &&& 7 := fun e => n25 (Fin.ext e)
    omega
  have ha3 : (p >>> 9) &&& 7 < 5 := by
    have : (p >>> 9) &&& 7 ≠ (p >>> 15) &&& 7 := fun e => n35 (Fin.ext e)
    omega
  have ha4 : (p >>> 12) &&& 7 < 5 := by
    have : (p >>> 12) &&& 7 ≠ (p >>> 15) &&& 7 := fun e => n45 (Fin.ext e)
    omega
  have hlt10 : ∀ x y z : Nat, x < 5 → y < 5 → z < 5 → tripleBit6 x y z < 10 := by
    intro x y z hx hy hz
    have hx5 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    have hy5 : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    have hz5 : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases hx5 with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy5 with rfl | rfl | rfl | rfl | rfl <;>
      rcases hz5 with rfl | rfl | rfl | rfl | rfl <;> decide
  have hge10 : ∀ x y : Nat, x < 5 → y < 5 → x ≠ y → 10 ≤ tripleBit6 x y 5 := by
    intro x y hx hy hxy
    have hx5 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    have hy5 : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    rcases hx5 with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy5 with rfl | rfl | rfl | rfl | rfl <;> first | omega | decide
  have hshift_tb : ∀ (v t : Nat), (((v &&& 1) <<< t).testBit k) = (((v &&& 1) == 1) && decide (k = t)) := by
    intro v t
    have h01 : v &&& 1 = 0 ∨ v &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
    rcases h01 with hz | ho
    · rw [hz]; simp only [Nat.zero_shiftLeft, Nat.zero_testBit, show (0 == 1) = false from rfl, Bool.false_and]
    · rw [ho]; simp only [Nat.testBit_shiftLeft, show (1 == 1) = true from rfl, Bool.true_and]
      by_cases hkt : k = t
      · subst hkt; simp
      · by_cases hle : t ≤ k
        · have hpos : k - t ≠ 0 := by omega
          simp [hkt, hle, testBit_one_of_ne_zero hpos]
        · simp [hkt, hle]
  have hlow_bit : ∀ (i : Nat), i < 10 → (((m &&& 1023) >>> i) &&& 1) = ((m >>> i) &&& 1) := by
    intro i hi
    have hti : ∀ x : Nat, ((x >>> i) &&& 1) = if x.testBit i then 1 else 0 := by
      intro x
      have h01 : (x >>> i) &&& 1 = 0 ∨ (x >>> i) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
      have htb : (((x >>> i) &&& 1) == 1) = x.testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; rfl
      rcases h01 with hz | ho
      · rw [hz] at htb ⊢; rw [← htb]; rfl
      · rw [ho] at htb ⊢; rw [← htb]; rfl
    rw [hti, hti, Nat.testBit_and]
    have h10 : (1023 : Nat).testBit i = true := by
      have hi10 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases hi10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h10, Bool.and_true]
  have hhigh_bit : ∀ (i : Nat), 10 ≤ i → (((m &&& 1023) >>> i) &&& 1) = 0 := by
    intro i hi
    have hlt : m &&& 1023 < 2 ^ 10 := Nat.and_lt_two_pow (n := 10) m (by decide)
    have hdiv : (m &&& 1023) >>> i = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_eq_of_lt
      calc m &&& 1023 < 2 ^ 10 := hlt
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    rw [hdiv]; rfl
  unfold applyPerm6
  simp only [hf5, Nat.testBit_or, hshift_tb]
  simp only [hlow_bit 0 (by decide), hlow_bit 1 (by decide), hlow_bit 2 (by decide),
    hlow_bit 3 (by decide), hlow_bit 4 (by decide), hlow_bit 5 (by decide),
    hlow_bit 6 (by decide), hlow_bit 7 (by decide), hlow_bit 8 (by decide), hlow_bit 9 (by decide),
    hhigh_bit 10 (by decide), hhigh_bit 11 (by decide), hhigh_bit 12 (by decide),
    hhigh_bit 13 (by decide), hhigh_bit 14 (by decide), hhigh_bit 15 (by decide),
    hhigh_bit 16 (by decide), hhigh_bit 17 (by decide), hhigh_bit 18 (by decide), hhigh_bit 19 (by decide)]
  have ne01 : p &&& 7 ≠ (p >>> 3) &&& 7 := fun e => n01 (Fin.ext e)
  have ne02 : p &&& 7 ≠ (p >>> 6) &&& 7 := fun e => n02 (Fin.ext e)
  have ne03 : p &&& 7 ≠ (p >>> 9) &&& 7 := fun e => n03 (Fin.ext e)
  have ne04 : p &&& 7 ≠ (p >>> 12) &&& 7 := fun e => n04 (Fin.ext e)
  have ne12 : (p >>> 3) &&& 7 ≠ (p >>> 6) &&& 7 := fun e => n12 (Fin.ext e)
  have ne13 : (p >>> 3) &&& 7 ≠ (p >>> 9) &&& 7 := fun e => n13 (Fin.ext e)
  have ne14 : (p >>> 3) &&& 7 ≠ (p >>> 12) &&& 7 := fun e => n14 (Fin.ext e)
  have ne23 : (p >>> 6) &&& 7 ≠ (p >>> 9) &&& 7 := fun e => n23 (Fin.ext e)
  have ne24 : (p >>> 6) &&& 7 ≠ (p >>> 12) &&& 7 := fun e => n24 (Fin.ext e)
  have ne34 : (p >>> 9) &&& 7 ≠ (p >>> 12) &&& 7 := fun e => n34 (Fin.ext e)
  by_cases hk : k < 10
  · have hne_hi : ∀ x y : Nat, x < 5 → y < 5 → x ≠ y → decide (k = tripleBit6 x y 5) = false := by
      intro x y hx hy hxy
      have := hge10 x y hx hy hxy
      simp [show k ≠ tripleBit6 x y 5 by omega]
    simp only [hk, decide_true, Bool.true_and,
      hne_hi _ _ ha0 ha1 ne01, hne_hi _ _ ha0 ha2 ne02, hne_hi _ _ ha0 ha3 ne03,
      hne_hi _ _ ha0 ha4 ne04, hne_hi _ _ ha1 ha2 ne12, hne_hi _ _ ha1 ha3 ne13,
      hne_hi _ _ ha1 ha4 ne14, hne_hi _ _ ha2 ha3 ne23, hne_hi _ _ ha2 ha4 ne24,
      hne_hi _ _ ha3 ha4 ne34, Bool.and_false, Bool.or_false,
      show (0 == 1) = false from rfl]
  · have hne_lo : ∀ x y z : Nat, x < 5 → y < 5 → z < 5 → decide (k = tripleBit6 x y z) = false := by
      intro x y z hx hy hz
      have := hlt10 x y z hx hy hz
      simp [show k ≠ tripleBit6 x y z by omega]
    simp only [hk, decide_false, Bool.false_and,
      hne_lo _ _ _ ha0 ha1 ha2, hne_lo _ _ _ ha0 ha1 ha3, hne_lo _ _ _ ha0 ha1 ha4,
      hne_lo _ _ _ ha0 ha2 ha3, hne_lo _ _ _ ha0 ha2 ha4, hne_lo _ _ _ ha0 ha3 ha4,
      hne_lo _ _ _ ha1 ha2 ha3, hne_lo _ _ _ ha1 ha2 ha4, hne_lo _ _ _ ha1 ha3 ha4,
      hne_lo _ _ _ ha2 ha3 ha4, Bool.and_false, Bool.or_false,
      show (0 == 1) = false from rfl]

/-- Helper: splitting a 20-bit number into its lower 10 bits and upper 10 bits. -/
theorem nat_split_10 (m : Nat) (hm : m < 1048576) :
    m = (m &&& 1023) ||| ((m >>> 10) <<< 10) ∧ (m &&& 1023) < 1024 ∧ (m >>> 10) < 1024 := by
  refine ⟨?_, Nat.and_lt_two_pow (n := 10) m (by decide), ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases hk : k < 10
    · have h10 : (1023 : Nat).testBit k = true := by
        have hk10 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
        rcases hk10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hnot : ¬ (10 ≤ k) := by omega
      simp [h10, hnot]
    · have h10 : (1023 : Nat).testBit k = false :=
        Nat.testBit_lt_two_pow (calc (1023 : Nat) < 2 ^ 10 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega))
      have hge : 10 ≤ k := by omega
      simp [h10, hge, Nat.testBit_shiftRight, show 10 + (k - 10) = k by omega]
  · rw [Nat.shiftRight_eq_div_pow]
    omega

/-- `isFree5 maxQ m` depends only on the lower 10 bits `m &&& 1023`. -/
theorem isFree5_and_1023 (maxQ m : Nat) : isFree5 maxQ (m &&& 1023) = isFree5 maxQ m := by
  have hlow : ∀ i : Nat, i < 10 → (((m &&& 1023) >>> i) &&& 1) = ((m >>> i) &&& 1) := by
    intro i hi
    have hti : ∀ x : Nat, ((x >>> i) &&& 1) = if x.testBit i then 1 else 0 := by
      intro x
      have h01 : (x >>> i) &&& 1 = 0 ∨ (x >>> i) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
      have htb : (((x >>> i) &&& 1) == 1) = x.testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; rfl
      rcases h01 with hz | ho
      · rw [hz] at htb ⊢; rw [← htb]; rfl
      · rw [ho] at htb ⊢; rw [← htb]; rfl
    rw [hti, hti, Nat.testBit_and]
    have h10 : (1023 : Nat).testBit i = true := by
      have hi10 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases hi10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h10, Bool.and_true]
  unfold isFree5
  simp only [hlow 0 (by decide), hlow 1 (by decide), hlow 2 (by decide), hlow 3 (by decide),
    hlow 4 (by decide), hlow 5 (by decide), hlow 6 (by decide), hlow 7 (by decide),
    hlow 8 (by decide), hlow 9 (by decide)]

/-- `isFree6` is preserved under pulling back a 6-graph along any bijection `p`! -/
theorem isFree6_pull_of_k4minus (G : Hypergraph3 6) (hF : G.IsK4MinusFree)
    (p : Nat) (hb : isBij6 p = true) :
    isFree6 2 (applyPerm6 p (encode6 G)) = true := by
  rw [← encode6_pull_inv G p hb]
  apply isFree6_two_of_K4MinusFree
  apply hF.pull
  intro u v huv
  have := congrArg (perm6Fn p) huv
  rwa [isBij6_right_inv p hb u, isBij6_right_inv p hb v] at this

theorem isFree6_pull_of_k4 (G : Hypergraph3 6) (hF : G.IsK4Free)
    (p : Nat) (hb : isBij6 p = true) :
    isFree6 3 (applyPerm6 p (encode6 G)) = true := by
  rw [← encode6_pull_inv G p hb]
  apply isFree6_three_of_K4Free
  apply hF.pull
  intro u v huv
  have := congrArg (perm6Fn p) huv
  rwa [isBij6_right_inv p hb u, isBij6_right_inv p hb v] at this

end FlagKernel

end DiscreteMath.HypergraphTuran
