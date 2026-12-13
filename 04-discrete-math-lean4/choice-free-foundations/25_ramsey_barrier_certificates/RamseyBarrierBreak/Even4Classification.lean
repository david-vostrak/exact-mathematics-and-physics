/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

Choice-free Lean 4 formalization of Paper 39, Theorem 3.3:
  Complete Classification of {1, 5}-Even 4-Graphs for ALL n >= 9,
  N = 6 Fano/AG(3,2) dual-graph weight identity, and the n = 9
  Case (A) / Case (B) supersaturation dichotomy.

Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `axiom`,
zero `native_decide`. Pure Lean 4 core `Init` only.
-/

import RamseyBarrierBreak.ExactRat

namespace RamseyBarrierBreak

/-! ## Finite-Domain Summation & Constructive Search Helpers (Init Only) -/

/-- Sum `f` over `0, 1, ..., k - 1` inside `Fin n`. -/
def sumFinAux (n : Nat) : (k : Nat) → (k ≤ n) → (Fin n → Nat) → Nat
  | 0, _, _ => 0
  | k + 1, hk, f => sumFinAux n k (Nat.le_of_succ_le hk) f + f ⟨k, hk⟩

/-- Sum `f : Fin n → Nat` over all elements of `Fin n`. -/
def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  sumFinAux n n (Nat.le_refl n) f

theorem sumFinAux_congr {n k : Nat} (hk : k ≤ n) {f g : Fin n → Nat}
    (h : ∀ x : Fin n, f x = g x) :
    sumFinAux n k hk f = sumFinAux n k hk g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinAux]
    rw [ih (Nat.le_of_succ_le hk), h ⟨m, hk⟩]

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ x : Fin n, f x = g x) :
    sumFin f = sumFin g :=
  sumFinAux_congr (Nat.le_refl n) h

theorem sumFinAux_add {n k : Nat} (hk : k ≤ n) (f g : Fin n → Nat) :
    sumFinAux n k hk (fun x => f x + g x) = sumFinAux n k hk f + sumFinAux n k hk g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinAux]
    rw [ih (Nat.le_of_succ_le hk)]
    omega

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun x => f x + g x) = sumFin f + sumFin g :=
  sumFinAux_add (Nat.le_refl n) f g

theorem sumFinAux_const {n k : Nat} (hk : k ≤ n) (c : Nat) :
    sumFinAux n k hk (fun _ => c) = k * c := by
  induction k with
  | zero => simp [sumFinAux]
  | succ m ih =>
    simp only [sumFinAux]
    rw [ih (Nat.le_of_succ_le hk), Nat.succ_mul]

theorem sumFin_const {n : Nat} (c : Nat) :
    sumFin (fun _ : Fin n => c) = n * c :=
  sumFinAux_const (Nat.le_refl n) c

theorem sumFinAux_mul_left {n k : Nat} (hk : k ≤ n) (c : Nat) (f : Fin n → Nat) :
    sumFinAux n k hk (fun x => c * f x) = c * sumFinAux n k hk f := by
  induction k with
  | zero => simp [sumFinAux]
  | succ m ih =>
    simp only [sumFinAux]
    rw [ih (Nat.le_of_succ_le hk), Nat.mul_add]

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin (fun x => c * f x) = c * sumFin f :=
  sumFinAux_mul_left (Nat.le_refl n) c f

theorem sumFinAux_le {n k : Nat} (hk : k ≤ n) {f g : Fin n → Nat}
    (h : ∀ x : Fin n, f x ≤ g x) :
    sumFinAux n k hk f ≤ sumFinAux n k hk g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumFinAux]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le hk)) (h ⟨m, hk⟩)

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ x : Fin n, f x ≤ g x) :
    sumFin f ≤ sumFin g :=
  sumFinAux_le (Nat.le_refl n) h

theorem sumFinAux_comm {n m k : Nat} (hk : k ≤ n) (f : Fin n → Fin m → Nat) :
    sumFinAux n k hk (fun x => sumFin (fun y => f x y)) =
      sumFin (fun y => sumFinAux n k hk (fun x => f x y)) := by
  induction k with
  | zero =>
    simp only [sumFinAux]
    rw [sumFin_const]
    simp
  | succ j ih =>
    simp only [sumFinAux]
    rw [ih (Nat.le_of_succ_le hk), ← sumFin_add]

theorem sumFin_comm {n m : Nat} (f : Fin n → Fin m → Nat) :
    sumFin (fun x => sumFin (fun y => f x y)) =
      sumFin (fun y => sumFin (fun x => f x y)) :=
  sumFinAux_comm (Nat.le_refl n) f

theorem sumFinAux_single {n k : Nat} (hk : k ≤ n) (a : Fin n) (c : Nat) :
    sumFinAux n k hk (fun x => if x = a then c else 0) = if a.val < k then c else 0 := by
  induction k with
  | zero => simp [sumFinAux]
  | succ m ih =>
    simp only [sumFinAux]
    rw [ih (Nat.le_of_succ_le hk)]
    by_cases hlt : a.val < m
    · have hne : (⟨m, hk⟩ : Fin n) ≠ a := by
        intro heq
        have : m = a.val := congrArg Fin.val heq
        omega
      have hlt' : a.val < m + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt', hne]
    · by_cases heq : a.val = m
      · have hfin : (⟨m, hk⟩ : Fin n) = a := Fin.ext heq.symm
        have hlt' : a.val < m + 1 := by omega
        simp [hlt, hlt', hfin]
      · have hne : (⟨m, hk⟩ : Fin n) ≠ a := by
          intro hfe
          exact heq (congrArg Fin.val hfe).symm
        have hnlt : ¬ a.val < m + 1 := by omega
        simp [hlt, hnlt, hne]

theorem sumFin_single {n : Nat} (a : Fin n) (c : Nat) :
    sumFin (fun x : Fin n => if x = a then c else 0) = c := by
  unfold sumFin
  rw [sumFinAux_single]
  simp [a.isLt]

theorem sumFin_indicator_le_one {n : Nat} (p : Fin n → Bool)
    (huniq : ∀ x y : Fin n, p x = true → p y = true → x = y) :
    sumFin (fun x : Fin n => (p x).toNat) ≤ 1 := by
  suffices ∀ k (hk : k ≤ n),
      (sumFinAux n k hk (fun x => (p x).toNat) = 0 ∧ ∀ x : Fin n, x.val < k → p x = false) ∨
      (sumFinAux n k hk (fun x => (p x).toNat) = 1 ∧ ∃ x : Fin n, x.val < k ∧ p x = true) by
    rcases this n (Nat.le_refl n) with ⟨h0, _⟩ | ⟨h1, _⟩
    · unfold sumFin; rw [h0]; exact Nat.zero_le 1
    · unfold sumFin; rw [h1]; exact Nat.le_refl 1
  intro k hk
  induction k with
  | zero =>
    left
    exact ⟨rfl, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
  | succ m ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨h0, hall⟩ | ⟨h1, x, hxm, hpx⟩
    · cases hpm : p ⟨m, hk⟩
      · left
        refine ⟨?_, ?_⟩
        · simp [sumFinAux, h0, hpm]
        · intro y hy
          by_cases hym : y.val < m
          · exact hall y hym
          · have hval : y.val = m := by omega
            have hfin : y = ⟨m, hk⟩ := Fin.ext hval
            rw [hfin]; exact hpm
      · right
        refine ⟨?_, ⟨m, hk⟩, Nat.lt_succ_self m, hpm⟩
        simp [sumFinAux, h0, hpm]
    · right
      have hpm : p ⟨m, hk⟩ = false := by
        cases hpm' : p ⟨m, hk⟩
        · rfl
        · have heq := huniq x ⟨m, hk⟩ hpx hpm'
          have : x.val = m := congrArg Fin.val heq
          omega
      refine ⟨?_, x, Nat.lt_succ_of_lt hxm, hpx⟩
      simp [sumFinAux, h1, hpm]

/-- Constructive linear search on `Fin n` (zero `Classical.choice`). -/
def findFinAux (n : Nat) : (k : Nat) → (k ≤ n) → (Fin n → Bool) → Option (Fin n)
  | 0, _, _ => none
  | k + 1, hk, p =>
    match findFinAux n k (Nat.le_of_succ_le hk) p with
    | some x => some x
    | none => if p ⟨k, hk⟩ then some ⟨k, hk⟩ else none

def findFin {n : Nat} (p : Fin n → Bool) : Option (Fin n) :=
  findFinAux n n (Nat.le_refl n) p

theorem findFinAux_some {n k : Nat} {hk : k ≤ n} {p : Fin n → Bool} :
    ∀ {x : Fin n}, findFinAux n k hk p = some x → p x = true := by
  induction k with
  | zero => intro x h; simp [findFinAux] at h
  | succ m ih =>
    intro x h
    unfold findFinAux at h
    cases hrec : findFinAux n m (Nat.le_of_succ_le hk) p with
    | some y =>
      rw [hrec] at h
      injection h with hyx
      rw [← hyx]
      exact ih hrec
    | none =>
      rw [hrec] at h
      cases hpm : p ⟨m, hk⟩
      · simp [hpm] at h
      · simp [hpm] at h
        rw [← h]
        exact hpm

theorem findFinAux_none {n k : Nat} {hk : k ≤ n} {p : Fin n → Bool}
    (h : findFinAux n k hk p = none) : ∀ x : Fin n, x.val < k → p x = false := by
  induction k with
  | zero => intro x hx; omega
  | succ m ih =>
    unfold findFinAux at h
    cases hrec : findFinAux n m (Nat.le_of_succ_le hk) p with
    | some y => rw [hrec] at h; simp at h
    | none =>
      rw [hrec] at h
      cases hpm : p ⟨m, hk⟩
      · intro x hx
        by_cases hxm : x.val < m
        · exact ih hrec x hxm
        · have hval : x.val = m := by omega
          have hfin : x = ⟨m, hk⟩ := Fin.ext hval
          rw [hfin]; exact hpm
      · simp [hpm] at h

theorem findFin_some {n : Nat} {p : Fin n → Bool} {x : Fin n}
    (h : findFin p = some x) : p x = true :=
  findFinAux_some h

theorem findFin_none {n : Nat} {p : Fin n → Bool}
    (h : findFin p = none) : ∀ x : Fin n, p x = false :=
  fun x => findFinAux_none h x x.isLt

/-- Choice-free Boolean existential quantifier over `Fin n`. -/
def anyFin {n : Nat} (p : Fin n → Bool) : Bool :=
  (findFin p).isSome

/-- Choice-free Boolean universal quantifier over `Fin n`. -/
def allFin {n : Nat} (p : Fin n → Bool) : Bool :=
  (findFin (fun x => !p x)).isNone

theorem anyFin_eq_true {n : Nat} {p : Fin n → Bool} :
    anyFin p = true ↔ ∃ x : Fin n, p x = true := by
  unfold anyFin
  cases h : findFin p with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨x, hx⟩
    have hf := findFin_none h x
    rw [hx] at hf
    cases hf
  | some x =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨x, findFin_some h⟩

theorem allFin_eq_true {n : Nat} {p : Fin n → Bool} :
    allFin p = true ↔ ∀ x : Fin n, p x = true := by
  unfold allFin
  cases h : findFin (fun x => !p x) with
  | none =>
    simp only [Option.isNone_none, true_iff]
    intro x
    have hf := findFin_none h x
    cases hp : p x <;> simp [hp] at hf ⊢
  | some x =>
    simp only [Option.isNone_some, Bool.false_eq_true, false_iff]
    intro hall
    have hs := findFin_some h
    rw [hall x] at hs
    cases hs

/-- Cardinality of a Boolean subset `S : Fin n → Bool`. -/
def cardSub {n : Nat} (S : Fin n → Bool) : Nat :=
  sumFin (fun x => (S x).toNat)

theorem cardSub_le_n {n : Nat} (S : Fin n → Bool) : cardSub S ≤ n := by
  unfold cardSub
  have h1 : sumFin (fun x : Fin n => (S x).toNat) ≤ sumFin (fun _ : Fin n => 1) := by
    apply sumFin_le
    intro x
    cases S x <;> decide
  rw [sumFin_const, Nat.mul_one] at h1
  exact h1

/-- Insert a vertex `v` into a Boolean subset `S`. -/
def insertSub {n : Nat} (S : Fin n → Bool) (v : Fin n) : Fin n → Bool :=
  fun x => if x = v then true else S x

theorem cardSub_insert_of_false {n : Nat} (S : Fin n → Bool) (v : Fin n) (hv : S v = false) :
    cardSub (insertSub S v) = cardSub S + 1 := by
  unfold cardSub insertSub
  have hpoint : ∀ x : Fin n,
      (if x = v then true else S x).toNat = (S x).toNat + (if x = v then 1 else 0) := by
    intro x
    by_cases hx : x = v
    · subst hx; simp [hv]
    · simp [hx]
  rw [sumFin_congr hpoint, sumFin_add, sumFin_single]

/-! ## Pairwise Distinctness & Uniform 3-Graphs / 4-Graphs -/

def PairwiseDistinct3 {n : Nat} (a b c : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c

def PairwiseDistinct4 {n : Nat} (a b c d : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def PairwiseDistinct5 {n : Nat} (a b c d e : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧
  b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
  c ≠ d ∧ c ≠ e ∧
  d ≠ e

def distinct3B {n : Nat} (a b c : Fin n) : Bool :=
  decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c)

def distinct4B {n : Nat} (a b c d : Fin n) : Bool :=
  distinct3B a b c && decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d)

def distinct5B {n : Nat} (a b c d e : Fin n) : Bool :=
  distinct4B a b c d && decide (a ≠ e) && decide (b ≠ e) && decide (c ≠ e) && decide (d ≠ e)

theorem distinct3B_eq_true {n : Nat} {a b c : Fin n} :
    distinct3B a b c = true ↔ PairwiseDistinct3 a b c := by
  unfold distinct3B PairwiseDistinct3
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem distinct4B_eq_true {n : Nat} {a b c d : Fin n} :
    distinct4B a b c d = true ↔ PairwiseDistinct4 a b c d := by
  unfold distinct4B distinct3B PairwiseDistinct4
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩; exact ⟨h1, h2, h4, h3, h5, h6⟩
  · rintro ⟨h1, h2, h4, h3, h5, h6⟩; exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

theorem distinct5B_eq_true {n : Nat} {a b c d e : Fin n} :
    distinct5B a b c d e = true ↔ PairwiseDistinct5 a b c d e := by
  unfold distinct5B distinct4B distinct3B PairwiseDistinct5
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    exact ⟨h1, h2, h4, h7, h3, h5, h8, h6, h9, h10⟩
  · rintro ⟨h1, h2, h4, h7, h3, h5, h8, h6, h9, h10⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩

/-- A 3-uniform hypergraph on `Fin n` represented by a symmetric Boolean edge function. -/
structure Uniform3Graph (n : Nat) where
  edge3 : Fin n → Fin n → Fin n → Bool
  symm01 : ∀ a b c, edge3 a b c = edge3 b a c
  symm12 : ∀ a b c, edge3 a b c = edge3 a c b

/-- A 4-uniform hypergraph on `Fin n` represented by a symmetric Boolean edge function. -/
structure Uniform4Graph (n : Nat) where
  edge : Fin n → Fin n → Fin n → Fin n → Bool
  symm01 : ∀ a b c d, edge a b c d = edge b a c d
  symm12 : ∀ a b c d, edge a b c d = edge a c b d
  symm23 : ∀ a b c d, edge a b c d = edge a b d c

namespace Uniform4Graph

variable {n : Nat} (E : Uniform4Graph n)

theorem symm02 (a b c d : Fin n) : E.edge a b c d = E.edge c b a d := by
  rw [E.symm01, E.symm12, E.symm01]

theorem symm03 (a b c d : Fin n) : E.edge a b c d = E.edge d b c a := by
  rw [E.symm02, E.symm23, E.symm02]

theorem symm13 (a b c d : Fin n) : E.edge a b c d = E.edge a d c b := by
  rw [E.symm12, E.symm23, E.symm12]

end Uniform4Graph

/-- The even-4-set 4-uniform hypergraph `E_4(H)` associated to a 3-graph `H`. -/
def even4Edge {n : Nat} (H : Uniform3Graph n) (a b c d : Fin n) : Bool :=
  !(((H.edge3 a b c ^^ H.edge3 a b d) ^^ H.edge3 a c d) ^^ H.edge3 b c d)

private theorem xor4_swap12 (x y z w : Bool) : (((x ^^ y) ^^ z) ^^ w) = (((x ^^ z) ^^ y) ^^ w) := by
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

private theorem xor4_swap23 (x y z w : Bool) : (((x ^^ y) ^^ z) ^^ w) = (((x ^^ y) ^^ w) ^^ z) := by
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

private theorem xor4_swap01 (x y z w : Bool) : (((x ^^ y) ^^ z) ^^ w) = (((y ^^ x) ^^ z) ^^ w) := by
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

def even4Graph {n : Nat} (H : Uniform3Graph n) : Uniform4Graph n where
  edge := even4Edge H
  symm01 := by
    intro a b c d
    unfold even4Edge
    rw [H.symm01 a b c, H.symm01 a b d]
    congr 1
    exact xor4_swap23 _ _ _ _
  symm12 := by
    intro a b c d
    unfold even4Edge
    rw [H.symm12 a b c, H.symm01 b c d]
    congr 1
    exact xor4_swap12 _ _ _ _
  symm23 := by
    intro a b c d
    unfold even4Edge
    rw [H.symm12 a c d, H.symm12 b c d]
    congr 1
    exact xor4_swap01 _ _ _ _

/-- Number of edges of `E` inside the 5-subset `{a, b, c, d, e}`. -/
def count5 {n : Nat} (E : Uniform4Graph n) (a b c d e : Fin n) : Nat :=
  (E.edge b c d e).toNat +
  (E.edge a c d e).toNat +
  (E.edge a b d e).toNat +
  (E.edge a b c e).toNat +
  (E.edge a b c d).toNat

private theorem xor_five_quads_false (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool) :
    (((((x6 ^^ x7 ^^ x8 ^^ x9) ^^ (x3 ^^ x4 ^^ x5 ^^ x9)) ^^
       (x1 ^^ x2 ^^ x5 ^^ x8)) ^^ (x0 ^^ x2 ^^ x4 ^^ x7)) ^^
     (x0 ^^ x1 ^^ x3 ^^ x6)) = false := by
  have c1 : ∀ a b c d e f g : Bool,
      ((a ^^ b ^^ c ^^ g) ^^ (d ^^ e ^^ f ^^ g)) = ((a ^^ b ^^ c) ^^ (d ^^ e ^^ f)) := by
    intro a b c d e f g
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> rfl
  rw [c1]
  have c2 : ∀ a b c d e f u v : Bool,
      (((a ^^ b ^^ c) ^^ (d ^^ e ^^ f)) ^^ (u ^^ v ^^ f ^^ c)) =
      (((a ^^ b) ^^ (d ^^ e)) ^^ (u ^^ v)) := by
    intro a b c d e f u v
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases u <;> cases v <;> rfl
  rw [c2]
  cases x6 <;> cases x7 <;> cases x3 <;> cases x4 <;> cases x1 <;> cases x2 <;> cases x0 <;> rfl

private theorem odd_count5_of_xor_false (p0 p1 p2 p3 p4 : Bool)
    (h : ((((p0 ^^ p1) ^^ p2) ^^ p3) ^^ p4) = false) :
    (!p0).toNat + (!p1).toNat + (!p2).toNat + (!p3).toNat + (!p4).toNat = 1 ∨
    (!p0).toNat + (!p1).toNat + (!p2).toNat + (!p3).toNat + (!p4).toNat = 3 ∨
    (!p0).toNat + (!p1).toNat + (!p2).toNat + (!p3).toNat + (!p4).toNat = 5 := by
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> simp at h ⊢

/--
Paper 39, Eq. (eq:e4-parity):
In EVERY 3-uniform hypergraph `H` on `n` vertices, every 5-subset has `1`, `3`, or `5`
even 4-subsets.
-/
theorem even4Graph_count5_odd {n : Nat} (H : Uniform3Graph n) (a b c d e : Fin n) :
    count5 (even4Graph H) a b c d e = 1 ∨
    count5 (even4Graph H) a b c d e = 3 ∨
    count5 (even4Graph H) a b c d e = 5 := by
  unfold count5 even4Graph even4Edge
  dsimp only
  exact odd_count5_of_xor_false _ _ _ _ _
    (xor_five_quads_false
      (H.edge3 a b c) (H.edge3 a b d) (H.edge3 a b e)
      (H.edge3 a c d) (H.edge3 a c e) (H.edge3 a d e)
      (H.edge3 b c d) (H.edge3 b c e) (H.edge3 b d e)
      (H.edge3 c d e))

/--
Paper 39, Section 3.3:
The exact N = 6 primal optimum weight identity on `{K_6, K_{1,5}, 3K_2}`:
  `(1/64) * 1 + (18/64) * (1/3) + (45/64) * (1/5) = 1/4`.
-/
theorem n6_fano_primal_weight_identity :
    Q.eqv
      (Q.add (Q.add (Q.mul (Q.mkQ 1 64) (Q.mkQ 1 1))
                    (Q.mul (Q.mkQ 18 64) (Q.mkQ 1 3)))
             (Q.mul (Q.mkQ 45 64) (Q.mkQ 1 5)))
      (Q.mkQ 1 4) := by
  decide

/-! ## Theorem 3.3: Complete Classification of `{1, 5}`-Even 4-Graphs for ALL `n >= 9` -/

/-- A 4-graph `E` is `{1, 5}`-even if every 5-subset induces either 1 or 5 edges. -/
def IsOneFiveEven {n : Nat} (E : Uniform4Graph n) : Prop :=
  ∀ a b c d e : Fin n, PairwiseDistinct5 a b c d e →
    count5 E a b c d e = 1 ∨ count5 E a b c d e = 5

/--
3-Overlap Closure Property:
If `E` is `{1, 5}`-even and two distinct edges `{a,b,c,d}` and `{a,b,c,e}` share 3 vertices,
then all 5 four-subsets of `{a,b,c,d,e}` belong to `E` (`count5 = 5`).
-/
theorem overlap3_closure {n : Nat} {E : Uniform4Graph n} (hE : IsOneFiveEven E)
    {a b c d e : Fin n} (hd : PairwiseDistinct5 a b c d e)
    (h1 : E.edge a b c d = true) (h2 : E.edge a b c e = true) :
    count5 E a b c d e = 5 ∧
    E.edge b c d e = true ∧ E.edge a c d e = true ∧ E.edge a b d e = true := by
  have h5 : count5 E a b c d e = 5 := by
    rcases hE a b c d e hd with h1' | h5'
    · unfold count5 at h1'
      rw [h1, h2] at h1'
      simp only [Bool.toNat_true] at h1'
      omega
    · exact h5'
  refine ⟨h5, ?_, ?_, ?_⟩ <;> {
    unfold count5 at h5
    cases hb : E.edge b c d e <;> cases ha : E.edge a c d e <;>
      cases hc : E.edge a b d e <;> simp [hb, ha, hc, h1, h2] at h5 ⊢
  }

/-! ### Case 1: `K_5^(4)`-free `{1, 5}`-even 4-graphs force `n ≤ 8` -/

private theorem sumFin_ne1 {n : Nat} (a : Fin n) :
    sumFin (fun x : Fin n => if x ≠ a then 1 else 0) = n - 1 := by
  have hsum : sumFin (fun x : Fin n => (if x ≠ a then 1 else 0) + (if x = a then 1 else 0)) = n := by
    have h1 : ∀ x : Fin n, (if x ≠ a then 1 else 0) + (if x = a then 1 else 0) = 1 := by
      intro x; by_cases hx : x = a <;> simp [hx]
    rw [sumFin_congr h1, sumFin_const, Nat.mul_one]
  rw [sumFin_add, sumFin_single] at hsum
  omega

private theorem sumFin_ne2 {n : Nat} {a b : Fin n} (hab : a ≠ b) :
    sumFin (fun x : Fin n => if x ≠ a ∧ x ≠ b then 1 else 0) = n - 2 := by
  have hsum :
      sumFin (fun x : Fin n =>
        (if x ≠ a ∧ x ≠ b then 1 else 0) +
        (if x = a then 1 else 0) + (if x = b then 1 else 0)) = n := by
    have h1 : ∀ x : Fin n,
        (if x ≠ a ∧ x ≠ b then 1 else 0) +
        (if x = a then 1 else 0) + (if x = b then 1 else 0) = 1 := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [hab]
      · by_cases hxb : x = b
        · subst hxb; simp [hxa]
        · simp [hxa, hxb]
    rw [sumFin_congr h1, sumFin_const, Nat.mul_one]
  rw [sumFin_add, sumFin_add, sumFin_single, sumFin_single] at hsum
  omega

private theorem sumFin_ne3 {n : Nat} {a b c : Fin n} (h : PairwiseDistinct3 a b c) :
    sumFin (fun x : Fin n => if x ≠ a ∧ x ≠ b ∧ x ≠ c then 1 else 0) = n - 3 := by
  rcases h with ⟨hab, hac, hbc⟩
  have hsum :
      sumFin (fun x : Fin n =>
        (if x ≠ a ∧ x ≠ b ∧ x ≠ c then 1 else 0) +
        (if x = a then 1 else 0) + (if x = b then 1 else 0) + (if x = c then 1 else 0)) = n := by
    have h1 : ∀ x : Fin n,
        (if x ≠ a ∧ x ≠ b ∧ x ≠ c then 1 else 0) +
        (if x = a then 1 else 0) + (if x = b then 1 else 0) + (if x = c then 1 else 0) = 1 := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [hab, hac]
      · by_cases hxb : x = b
        · subst hxb; simp [hxa, hbc]
        · by_cases hxc : x = c
          · subst hxc; simp [hxa, hxb]
          · simp [hxa, hxb, hxc]
    rw [sumFin_congr h1, sumFin_const, Nat.mul_one]
  rw [sumFin_add, sumFin_add, sumFin_add, sumFin_single, sumFin_single, sumFin_single] at hsum
  omega

private theorem sumFin_ne4 {n : Nat} {a b c d : Fin n} (h : PairwiseDistinct4 a b c d) :
    sumFin (fun x : Fin n => if x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d then 1 else 0) = n - 4 := by
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd⟩
  have hsum :
      sumFin (fun x : Fin n =>
        (if x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d then 1 else 0) +
        (if x = a then 1 else 0) + (if x = b then 1 else 0) +
        (if x = c then 1 else 0) + (if x = d then 1 else 0)) = n := by
    have h1 : ∀ x : Fin n,
        (if x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d then 1 else 0) +
        (if x = a then 1 else 0) + (if x = b then 1 else 0) +
        (if x = c then 1 else 0) + (if x = d then 1 else 0) = 1 := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [hab, hac, had]
      · by_cases hxb : x = b
        · subst hxb; simp [hxa, hbc, hbd]
        · by_cases hxc : x = c
          · subst hxc; simp [hxa, hxb, hcd]
          · by_cases hxd : x = d
            · subst hxd; simp [hxa, hxb, hxc]
            · simp [hxa, hxb, hxc, hxd]
    rw [sumFin_congr h1, sumFin_const, Nat.mul_one]
  rw [sumFin_add, sumFin_add, sumFin_add, sumFin_add,
      sumFin_single, sumFin_single, sumFin_single, sumFin_single] at hsum
  omega

private theorem count_distinct3 (n : Nat) :
    sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
      if distinct3B a b c then 1 else 0))) = n * (n - 1) * (n - 2) := by
  have h1 : ∀ a b : Fin n,
      sumFin (fun c : Fin n => if distinct3B a b c then 1 else 0) =
      if a ≠ b then n - 2 else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hc : ∀ c : Fin n, (if distinct3B a a c then 1 else 0) = 0 := by
        intro c; simp [distinct3B]
      rw [sumFin_congr hc, sumFin_const]
      simp
    · have hc : ∀ c : Fin n,
          (if distinct3B a b c then 1 else 0) = (if c ≠ a ∧ c ≠ b then 1 else 0) := by
        intro c
        by_cases hca : c = a
        · subst hca; simp [distinct3B]
        · by_cases hcb : c = b
          · subst hcb; simp [distinct3B]
          · simp [distinct3B, hab, hca, hcb, Ne.symm hca, Ne.symm hcb]
      rw [sumFin_congr hc, sumFin_ne2 hab]
      simp [hab]
  have h2 : ∀ a : Fin n,
      sumFin (fun b : Fin n => sumFin (fun c : Fin n => if distinct3B a b c then 1 else 0)) =
      (n - 1) * (n - 2) := by
    intro a
    rw [sumFin_congr (h1 a)]
    have hmul : ∀ b : Fin n,
        (if a ≠ b then n - 2 else 0) = (n - 2) * (if b ≠ a then 1 else 0) := by
      intro b
      by_cases hba : b = a
      · subst hba; simp
      · simp [hba, Ne.symm hba]
    rw [sumFin_congr hmul, sumFin_mul_left, sumFin_ne1 a, Nat.mul_comm]
  rw [sumFin_congr h2, sumFin_const, Nat.mul_assoc]

private theorem count_distinct4 (n : Nat) :
    sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
      sumFin (fun d : Fin n => if distinct4B a b c d then 1 else 0)))) =
    n * (n - 1) * (n - 2) * (n - 3) := by
  have h1 : ∀ a b c : Fin n,
      sumFin (fun d : Fin n => if distinct4B a b c d then 1 else 0) =
      (n - 3) * (if distinct3B a b c then 1 else 0) := by
    intro a b c
    cases h3 : distinct3B a b c
    · have hd : ∀ d : Fin n, (if distinct4B a b c d then 1 else 0) = 0 := by
        intro d; simp [distinct4B, h3]
      rw [sumFin_congr hd, sumFin_const]; simp
    · have hpd : PairwiseDistinct3 a b c := distinct3B_eq_true.mp h3
      have hd : ∀ d : Fin n,
          (if distinct4B a b c d then 1 else 0) =
          (if d ≠ a ∧ d ≠ b ∧ d ≠ c then 1 else 0) := by
        intro d
        by_cases hda : d = a
        · subst hda; simp [distinct4B]
        · by_cases hdb : d = b
          · subst hdb; simp [distinct4B]
          · by_cases hdc : d = c
            · subst hdc; simp [distinct4B]
            · simp [distinct4B, h3, hda, hdb, hdc, Ne.symm hda, Ne.symm hdb, Ne.symm hdc]
      rw [sumFin_congr hd, sumFin_ne3 hpd]; simp
  have h2 :
      sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
        sumFin (fun d : Fin n => if distinct4B a b c d then 1 else 0)))) =
      (n - 3) * sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
        if distinct3B a b c then 1 else 0))) := by
    rw [sumFin_congr (fun a => by
          rw [sumFin_congr (fun b => by rw [sumFin_congr (h1 a b), sumFin_mul_left]),
              sumFin_mul_left]),
        sumFin_mul_left]
  rw [h2, count_distinct3, Nat.mul_comm]

private theorem count_distinct5 (n : Nat) :
    sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
      sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
        if distinct5B a b c d e then 1 else 0))))) =
    n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  have h1 : ∀ a b c d : Fin n,
      sumFin (fun e : Fin n => if distinct5B a b c d e then 1 else 0) =
      (n - 4) * (if distinct4B a b c d then 1 else 0) := by
    intro a b c d
    cases h4 : distinct4B a b c d
    · have he : ∀ e : Fin n, (if distinct5B a b c d e then 1 else 0) = 0 := by
        intro e; simp [distinct5B, h4]
      rw [sumFin_congr he, sumFin_const]; simp
    · have hpd : PairwiseDistinct4 a b c d := distinct4B_eq_true.mp h4
      have he : ∀ e : Fin n,
          (if distinct5B a b c d e then 1 else 0) =
          (if e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d then 1 else 0) := by
        intro e
        by_cases hea : e = a
        · subst hea; simp [distinct5B]
        · by_cases heb : e = b
          · subst heb; simp [distinct5B]
          · by_cases hec : e = c
            · subst hec; simp [distinct5B]
            · by_cases hed : e = d
              · subst hed; simp [distinct5B]
              · simp [distinct5B, h4, hea, heb, hec, hed,
                  Ne.symm hea, Ne.symm heb, Ne.symm hec, Ne.symm hed]
      rw [sumFin_congr he, sumFin_ne4 hpd]; simp
  have h2 :
      sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
        sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
          if distinct5B a b c d e then 1 else 0))))) =
      (n - 4) * sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
        sumFin (fun d : Fin n => if distinct4B a b c d then 1 else 0)))) := by
    rw [sumFin_congr (fun a => by
          rw [sumFin_congr (fun b => by
                rw [sumFin_congr (fun c => by rw [sumFin_congr (h1 a b c), sumFin_mul_left]),
                    sumFin_mul_left]),
              sumFin_mul_left]),
        sumFin_mul_left]
  rw [h2, count_distinct4, Nat.mul_comm]

/-- Ordered 4-edge count of `E`. -/
def ordEdge4Count {n : Nat} (E : Uniform4Graph n) : Nat :=
  sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
    sumFin (fun d : Fin n => if distinct4B a b c d then (E.edge a b c d).toNat else 0))))

private theorem bool_eq_of_iff {x y : Bool} (h : x = true ↔ y = true) : x = y := by
  cases x <;> cases y <;> simp at h ⊢

private theorem distinct5B_perm_e_d {n : Nat} (a b c d e : Fin n) :
    distinct5B a b c d e = distinct5B a b c e d := by
  apply bool_eq_of_iff
  rw [distinct5B_eq_true, distinct5B_eq_true]
  unfold PairwiseDistinct5
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h2, h4, h3, h5, h7, h6, h9, h8, Ne.symm h10⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h2, h4, h3, h5, h7, h6, h9, h8, Ne.symm h10⟩

private theorem distinct5B_perm_e_c {n : Nat} (a b c d e : Fin n) :
    distinct5B a b c d e = distinct5B a b e d c := by
  apply bool_eq_of_iff
  rw [distinct5B_eq_true, distinct5B_eq_true]
  unfold PairwiseDistinct5
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h4, h3, h2, h7, h6, h5, Ne.symm h10, Ne.symm h9, Ne.symm h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h4, h3, h2, h7, h6, h5, Ne.symm h10, Ne.symm h9, Ne.symm h8⟩

private theorem distinct5B_perm_e_b {n : Nat} (a b c d e : Fin n) :
    distinct5B a b c d e = distinct5B a e c d b := by
  apply bool_eq_of_iff
  rw [distinct5B_eq_true, distinct5B_eq_true]
  unfold PairwiseDistinct5
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h4, h2, h3, h1, Ne.symm h9, Ne.symm h10, Ne.symm h7, h8, Ne.symm h5, Ne.symm h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h4, h2, h3, h1, Ne.symm h9, Ne.symm h10, Ne.symm h7, h8, Ne.symm h5, Ne.symm h6⟩

private theorem distinct5B_perm_e_a {n : Nat} (a b c d e : Fin n) :
    distinct5B a b c d e = distinct5B e b c d a := by
  apply bool_eq_of_iff
  rw [distinct5B_eq_true, distinct5B_eq_true]
  unfold PairwiseDistinct5
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨Ne.symm h7, Ne.symm h9, Ne.symm h10, Ne.symm h4, h5, h6, Ne.symm h1, h8, Ne.symm h2, Ne.symm h3⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨Ne.symm h7, Ne.symm h9, Ne.symm h10, Ne.symm h4, h5, h6, Ne.symm h1, h8, Ne.symm h2, Ne.symm h3⟩

/--
Theorem 3.3, Case 1 (Double-Counting Steiner Quadruple Obstruction):
Any 4-graph on `n ≥ 5` vertices where every 5-subset has exactly 1 edge satisfies `n ≤ 8`
(sharp at `n = 8`, realized by `AG(3, 2)`).
-/
theorem k5_free_one_five_even_le_eight {n : Nat} (hn : 5 ≤ n) (E : Uniform4Graph n)
    (h1 : ∀ a b c d e : Fin n, PairwiseDistinct5 a b c d e → count5 E a b c d e = 1) :
    n ≤ 8 := by
  let S5_last :=
    sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
      sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
        if distinct5B a b c d e then (E.edge a b c d).toNat else 0)))))
  have hS5_eq : S5_last = (n - 4) * ordEdge4Count E := by
    dsimp only [S5_last, ordEdge4Count]
    have hinner : ∀ a b c d : Fin n,
        sumFin (fun e : Fin n => if distinct5B a b c d e then (E.edge a b c d).toNat else 0) =
        (n - 4) * (if distinct4B a b c d then (E.edge a b c d).toNat else 0) := by
      intro a b c d
      cases h4 : distinct4B a b c d
      · have he : ∀ e : Fin n,
            (if distinct5B a b c d e then (E.edge a b c d).toNat else 0) = 0 := by
          intro e; simp [distinct5B, h4]
        rw [sumFin_congr he, sumFin_const]; simp
      · have hpd : PairwiseDistinct4 a b c d := distinct4B_eq_true.mp h4
        have he : ∀ e : Fin n,
            (if distinct5B a b c d e then (E.edge a b c d).toNat else 0) =
            (E.edge a b c d).toNat * (if e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d then 1 else 0) := by
          intro e
          by_cases hea : e = a
          · subst hea; simp [distinct5B]
          · by_cases heb : e = b
            · subst heb; simp [distinct5B]
            · by_cases hec : e = c
              · subst hec; simp [distinct5B]
              · by_cases hed : e = d
                · subst hed; simp [distinct5B]
                · simp [distinct5B, h4, hea, heb, hec, hed,
                    Ne.symm hea, Ne.symm heb, Ne.symm hec, Ne.symm hed]
        rw [sumFin_congr he, sumFin_mul_left, sumFin_ne4 hpd, Nat.mul_comm]; simp
    rw [sumFin_congr (fun a => by
          rw [sumFin_congr (fun b => by
                rw [sumFin_congr (fun c => by rw [sumFin_congr (hinner a b c), sumFin_mul_left]),
                    sumFin_mul_left]),
              sumFin_mul_left]),
        sumFin_mul_left]
  have hterm_abce :
      sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
        sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
          if distinct5B a b c d e then (E.edge a b c e).toNat else 0))))) = S5_last := by
    dsimp only [S5_last]
    apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c
    rw [sumFin_comm]
    apply sumFin_congr; intro d; apply sumFin_congr; intro e
    rw [distinct5B_perm_e_d]
  have hterm_abde :
      sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
        sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
          if distinct5B a b c d e then (E.edge a b d e).toNat else 0))))) = S5_last := by
    dsimp only [S5_last]
    apply sumFin_congr; intro a; apply sumFin_congr; intro b
    have hswap : ∀ f : Fin n → Fin n → Fin n → Nat,
        sumFin (fun c => sumFin (fun d => sumFin (fun e => f c d e))) =
        sumFin (fun e => sumFin (fun d => sumFin (fun c => f c d e))) := by
      intro f
      rw [sumFin_congr (fun c => sumFin_comm (f c)), sumFin_comm]
      apply sumFin_congr; intro e; rw [sumFin_comm]
    rw [hswap]
    apply sumFin_congr; intro c; apply sumFin_congr; intro d; apply sumFin_congr; intro e
    rw [distinct5B_perm_e_c, E.symm23 a b d c]
  have hterm_acde :
      sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
        sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
          if distinct5B a b c d e then (E.edge a c d e).toNat else 0))))) = S5_last := by
    dsimp only [S5_last]
    apply sumFin_congr; intro a
    have hswap : ∀ f : Fin n → Fin n → Fin n → Fin n → Nat,
        sumFin (fun b => sumFin (fun c => sumFin (fun d => sumFin (fun e => f b c d e)))) =
        sumFin (fun e => sumFin (fun c => sumFin (fun d => sumFin (fun b => f b c d e)))) := by
      intro f
      rw [sumFin_congr (fun b => by
            rw [sumFin_congr (fun c => sumFin_comm (f b c)), sumFin_comm]),
          sumFin_comm]
      apply sumFin_congr; intro e; rw [sumFin_comm]
      apply sumFin_congr; intro c; rw [sumFin_comm]
    rw [hswap]
    apply sumFin_congr; intro b; apply sumFin_congr; intro c
    apply sumFin_congr; intro d; apply sumFin_congr; intro e
    rw [distinct5B_perm_e_b, E.symm13 a c d b, E.symm23 a b d c]
  have hterm_bcde :
      sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
        sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
          if distinct5B a b c d e then (E.edge b c d e).toNat else 0))))) = S5_last := by
    dsimp only [S5_last]
    have hswap : ∀ f : Fin n → Fin n → Fin n → Fin n → Fin n → Nat,
        sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun d => sumFin (fun e => f a b c d e))))) =
        sumFin (fun e => sumFin (fun b => sumFin (fun c => sumFin (fun d => sumFin (fun a => f a b c d e))))) := by
      intro f
      rw [sumFin_congr (fun a => by
            rw [sumFin_congr (fun b => by
                  rw [sumFin_congr (fun c => sumFin_comm (f a b c)), sumFin_comm]),
                sumFin_comm]),
          sumFin_comm]
      apply sumFin_congr; intro e; rw [sumFin_comm]
      apply sumFin_congr; intro b; rw [sumFin_comm]
      apply sumFin_congr; intro c; rw [sumFin_comm]
    rw [hswap]
    apply sumFin_congr; intro a; apply sumFin_congr; intro b
    apply sumFin_congr; intro c; apply sumFin_congr; intro d; apply sumFin_congr; intro e
    rw [distinct5B_perm_e_a, E.symm03 b c d a, E.symm13 a c d b, E.symm23 a b d c]
  have hdouble : 5 * S5_last = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
    have hsum_count5 :
        sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
          sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
            if distinct5B a b c d e then count5 E a b c d e else 0))))) =
        n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
      rw [← count_distinct5 n]
      apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c
      apply sumFin_congr; intro d; apply sumFin_congr; intro e
      cases h5 : distinct5B a b c d e
      · simp
      · simp [h1 a b c d e (distinct5B_eq_true.mp h5)]
    have hsplit :
        sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
          sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
            if distinct5B a b c d e then count5 E a b c d e else 0))))) =
        5 * S5_last := by
      have hite : ∀ a b c d e : Fin n,
          (if distinct5B a b c d e then count5 E a b c d e else 0) =
          (if distinct5B a b c d e then (E.edge b c d e).toNat else 0) +
          (if distinct5B a b c d e then (E.edge a c d e).toNat else 0) +
          (if distinct5B a b c d e then (E.edge a b d e).toNat else 0) +
          (if distinct5B a b c d e then (E.edge a b c e).toNat else 0) +
          (if distinct5B a b c d e then (E.edge a b c d).toNat else 0) := by
        intro a b c d e; cases distinct5B a b c d e <;> simp [count5]
      have h5sum :
          sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
            sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
              if distinct5B a b c d e then count5 E a b c d e else 0))))) =
          sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
            sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
              if distinct5B a b c d e then (E.edge b c d e).toNat else 0))))) +
          sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
            sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
              if distinct5B a b c d e then (E.edge a c d e).toNat else 0))))) +
          sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
            sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
              if distinct5B a b c d e then (E.edge a b d e).toNat else 0))))) +
          sumFin (fun a : Fin n => sumFin (fun b : Fin n => sumFin (fun c : Fin n =>
            sumFin (fun d : Fin n => sumFin (fun e : Fin n =>
              if distinct5B a b c d e then (E.edge a b c e).toNat else 0))))) +
          S5_last := by
        simp only [hite, sumFin_add]; rfl
      rw [h5sum, hterm_bcde, hterm_acde, hterm_abde, hterm_abce]; omega
    rw [← hsplit, hsum_count5]
  have hupper : ordEdge4Count E ≤ n * (n - 1) * (n - 2) := by
    rw [← count_distinct3 n]
    unfold ordEdge4Count
    apply sumFin_le; intro a; apply sumFin_le; intro b; apply sumFin_le; intro c
    cases h3 : distinct3B a b c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : ∀ d : Fin n, (if distinct4B a b c d then (E.edge a b c d).toNat else 0) = 0 := by
        intro d; simp [distinct4B, h3]
      rw [sumFin_congr h0, sumFin_const]; simp
    · simp only [↓reduceIte]
      let p : Fin n → Bool := fun d => distinct4B a b c d && E.edge a b c d
      have hconv : ∀ d : Fin n,
          (if distinct4B a b c d then (E.edge a b c d).toNat else 0) = (p d).toNat := by
        intro d; dsimp only [p]; cases distinct4B a b c d <;> simp
      rw [sumFin_congr hconv]
      apply sumFin_indicator_le_one p
      intro d e hd he
      dsimp only [p] at hd he
      have hd4 : distinct4B a b c d = true ∧ E.edge a b c d = true := by
        cases h1' : distinct4B a b c d <;> cases h2' : E.edge a b c d <;> simp [h1', h2'] at hd ⊢
      have he4 : distinct4B a b c e = true ∧ E.edge a b c e = true := by
        cases h1' : distinct4B a b c e <;> cases h2' : E.edge a b c e <;> simp [h1', h2'] at he ⊢
      by_cases hde : d = e
      · exact hde
      · have hpd5 : PairwiseDistinct5 a b c d e := by
          rcases distinct4B_eq_true.mp hd4.1 with ⟨hab, hac, had, hbc, hbd, hcd⟩
          rcases distinct4B_eq_true.mp he4.1 with ⟨_, _, hae, _, hbe, hce⟩
          exact ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩
        have hc1 := h1 a b c d e hpd5
        unfold count5 at hc1
        rw [hd4.2, he4.2] at hc1
        simp only [Bool.toNat_true] at hc1
        omega
  rw [hS5_eq] at hdouble
  have hn4_pos : 0 < n - 4 := by omega
  have h5ord : 5 * ordEdge4Count E = n * (n - 1) * (n - 2) * (n - 3) := by
    have hmul : (5 * ordEdge4Count E) * (n - 4) =
        (n * (n - 1) * (n - 2) * (n - 3)) * (n - 4) := by
      have eqL : (5 * ordEdge4Count E) * (n - 4) = 5 * ((n - 4) * ordEdge4Count E) := by
        rw [Nat.mul_assoc, Nat.mul_comm (ordEdge4Count E) (n - 4)]
      rw [eqL, hdouble]
    exact Nat.eq_of_mul_eq_mul_right hn4_pos hmul
  have hineq : n * (n - 1) * (n - 2) * (n - 3) ≤ (n * (n - 1) * (n - 2)) * 5 := by
    rw [← h5ord, Nat.mul_comm]
    exact Nat.mul_le_mul_right 5 hupper
  have hprod_pos : 0 < n * (n - 1) * (n - 2) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hn3_le5 : n - 3 ≤ 5 := Nat.le_of_mul_le_mul_left hineq hprod_pos
  omega

/-! ### Case 2: Constructive Maximal Clique & Link-Graph Obstruction -/

/-- `C : Fin n → Bool` is a clique in `E` if every 4 distinct vertices in `C` form an edge. -/
def IsClique {n : Nat} (E : Uniform4Graph n) (C : Fin n → Bool) : Prop :=
  ∀ a b c d : Fin n, PairwiseDistinct4 a b c d →
    C a = true → C b = true → C c = true → C d = true → E.edge a b c d = true

/-- Decidable check whether `x ∉ C` can be added to `C` to form a larger clique. -/
def canExtend {n : Nat} (E : Uniform4Graph n) (C : Fin n → Bool) (x : Fin n) : Bool :=
  !C x &&
  allFin (fun a : Fin n =>
    allFin (fun b : Fin n =>
      allFin (fun c : Fin n =>
        !(distinct3B a b c && C a && C b && C c) || E.edge a b c x)))

theorem canExtend_iff {n : Nat} {E : Uniform4Graph n} {C : Fin n → Bool} {x : Fin n} :
    canExtend E C x = true ↔
    (C x = false ∧
     ∀ a b c : Fin n, PairwiseDistinct3 a b c →
       C a = true → C b = true → C c = true → E.edge a b c x = true) := by
  unfold canExtend
  simp only [Bool.and_eq_true, Bool.not_eq_true', allFin_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun a b c hpd ha hb hc => ?_⟩
    have h := hall a b c
    rcases h with hneg | hedge
    · exfalso
      have htrue : (distinct3B a b c && C a && C b && C c) = true := by
        simp [distinct3B_eq_true.mpr hpd, ha, hb, hc]
      rw [htrue] at hneg; cases hneg
    · exact hedge
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun a b c => ?_⟩
    cases hcond : (distinct3B a b c && C a && C b && C c)
    · left; rfl
    · right
      simp only [Bool.and_eq_true, distinct3B_eq_true] at hcond
      exact hall a b c hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2

theorem isClique_insert {n : Nat} {E : Uniform4Graph n} {C : Fin n → Bool} {x : Fin n}
    (hC : IsClique E C) (hx : canExtend E C x = true) :
    IsClique E (insertSub C x) := by
  have ⟨_, hall⟩ := canExtend_iff.mp hx
  intro a b c d hpd ha hb hc hd
  rcases hpd with ⟨hab, hac, had, hbc, hbd, hcd⟩
  unfold insertSub at ha hb hc hd
  by_cases hax : a = x
  · subst hax
    have hbx : b ≠ a := Ne.symm hab
    have hcx : c ≠ a := Ne.symm hac
    have hdx : d ≠ a := Ne.symm had
    simp only [hbx, hcx, hdx, ↓reduceIte] at hb hc hd
    rw [E.symm03]
    exact hall d b c ⟨Ne.symm hbd, Ne.symm hcd, hbc⟩ hd hb hc
  · by_cases hbx : b = x
    · subst hbx
      have hcx : c ≠ b := Ne.symm hbc
      have hdx : d ≠ b := Ne.symm hbd
      simp only [hax, hcx, hdx, ↓reduceIte] at ha hc hd
      rw [E.symm13]
      exact hall a d c ⟨had, hac, Ne.symm hcd⟩ ha hd hc
    · by_cases hcx : c = x
      · subst hcx
        have hdx : d ≠ c := Ne.symm hcd
        simp only [hax, hbx, hdx, ↓reduceIte] at ha hb hd
        rw [E.symm23]
        exact hall a b d ⟨hab, had, hbd⟩ ha hb hd
      · by_cases hdx : d = x
        · subst hdx
          simp only [hax, hbx, hcx, ↓reduceIte] at ha hb hc
          exact hall a b c ⟨hab, hac, hbc⟩ ha hb hc
        · simp only [hax, hbx, hcx, hdx, ↓reduceIte] at ha hb hc hd
          exact hC a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩ ha hb hc hd

/-- Constructive choice-free maximal clique finder. -/
def growClique {n : Nat} (E : Uniform4Graph n) :
    (fuel : Nat) → (C : Fin n → Bool) → (Fin n → Bool)
  | 0, C => C
  | fuel + 1, C =>
    match findFin (canExtend E C) with
    | none => C
    | some x => growClique E fuel (insertSub C x)

theorem growClique_spec {n : Nat} (E : Uniform4Graph n) :
    ∀ (fuel : Nat) (C : Fin n → Bool),
      IsClique E C →
      n - cardSub C ≤ fuel →
      let C' := growClique E fuel C
      IsClique E C' ∧
      (∀ v : Fin n, C v = true → C' v = true) ∧
      (∀ x : Fin n, canExtend E C' x = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro C hC hle
    have hcard : cardSub C = n := by have := cardSub_le_n C; omega
    refine ⟨hC, fun _ hv => hv, ?_⟩
    intro x
    have hCx : C x = true := by
      cases h : C x
      · have hlt := cardSub_insert_of_false C x h
        have hle' := cardSub_le_n (insertSub C x)
        omega
      · rfl
    dsimp only [growClique]
    unfold canExtend; simp [hCx]
  | succ f ih =>
    intro C hC hle
    unfold growClique
    cases hfind : findFin (canExtend E C) with
    | none => exact ⟨hC, fun _ hv => hv, findFin_none hfind⟩
    | some x =>
      have hx := findFin_some hfind
      have hxfalse := (canExtend_iff.mp hx).1
      have hC1 := isClique_insert hC hx
      have hcard1 := cardSub_insert_of_false C x hxfalse
      have hcard_le := cardSub_le_n (insertSub C x)
      have ⟨hCl, hsub, hmax⟩ := ih (insertSub C x) hC1 (by omega)
      refine ⟨hCl, ?_, hmax⟩
      intro v hv
      apply hsub v
      unfold insertSub
      by_cases hvx : v = x <;> simp [hvx, hv]

private theorem swap1_clique_edge {n : Nat} {E : Uniform4Graph n} (hE : IsOneFiveEven E)
    {C : Fin n → Bool} (hC : IsClique E C) {x p q r s : Fin n}
    (hx : C x = false)
    (hp : C p = true) (hq : C q = true) (hr : C r = true) (hs : C s = true)
    (hpd : PairwiseDistinct4 p q r s)
    (hedge : E.edge p q r x = true) :
    E.edge s q r x = true := by
  rcases hpd with ⟨hpq, hpr, hps, hqr, hqs, hrs⟩
  have hpx : p ≠ x := by intro h; subst h; simp [hx] at hp
  have hqx : q ≠ x := by intro h; subst h; simp [hx] at hq
  have hrx : r ≠ x := by intro h; subst h; simp [hx] at hr
  have hsx : s ≠ x := by intro h; subst h; simp [hx] at hs
  have hpd5 : PairwiseDistinct5 p q r s x :=
    ⟨hpq, hpr, hps, hpx, hqr, hqs, hqx, hrs, hrx, hsx⟩
  have hcl := hC p q r s ⟨hpq, hpr, hps, hqr, hqs, hrs⟩ hp hq hr hs
  have ⟨_, hqrsx, _, _⟩ := overlap3_closure hE hpd5 hcl hedge
  rw [E.symm02, E.symm01]
  exact hqrsx

/--
Claim 2a (Maximality Obstruction):
If `C` is a maximal clique of a `{1, 5}`-even 4-graph `E`, then NO external vertex `x ∉ C`
forms an edge with ANY 3 distinct vertices `a, b, c ∈ C`.
-/
theorem maximal_clique_no_3_neighbor {n : Nat} {E : Uniform4Graph n} (hE : IsOneFiveEven E)
    {C : Fin n → Bool} (hC : IsClique E C)
    (hmax : ∀ z : Fin n, canExtend E C z = false)
    {x a b c : Fin n} (hx : C x = false)
    (ha : C a = true) (hb : C b = true) (hc : C c = true)
    (hpd : PairwiseDistinct3 a b c) :
    E.edge a b c x = false := by
  cases h : E.edge a b c x
  · rfl
  · exfalso
    have hall : ∀ u v w : Fin n, PairwiseDistinct3 u v w →
        C u = true → C v = true → C w = true → E.edge u v w x = true := by
      intro u v w ⟨huv, huw, hvw⟩ hu hv hw
      have step1 : ∃ b1 c1 : Fin n, C b1 = true ∧ C c1 = true ∧
          PairwiseDistinct3 u b1 c1 ∧ E.edge u b1 c1 x = true := by
        rcases hpd with ⟨hab, hac, hbc⟩
        by_cases hua : u = a
        · subst hua; exact ⟨b, c, hb, hc, ⟨hab, hac, hbc⟩, h⟩
        · by_cases hub : u = b
          · subst hub
            exact ⟨a, c, ha, hc, ⟨Ne.symm hab, hbc, hac⟩, by rw [E.symm01]; exact h⟩
          · by_cases huc : u = c
            · subst huc
              exact ⟨b, a, hb, ha, ⟨Ne.symm hbc, Ne.symm hac, Ne.symm hab⟩, by rw [E.symm02]; exact h⟩
            · have hs := swap1_clique_edge hE hC hx ha hb hc hu
                ⟨hab, hac, Ne.symm hua, hbc, Ne.symm hub, Ne.symm huc⟩ h
              exact ⟨b, c, hb, hc, ⟨hub, huc, hbc⟩, hs⟩
      rcases step1 with ⟨b1, c1, hb1, hc1, ⟨hub1, huc1, hb1c1⟩, he1⟩
      have step2 : ∃ c2 : Fin n, C c2 = true ∧
          PairwiseDistinct3 u v c2 ∧ E.edge u v c2 x = true := by
        by_cases hvb1 : v = b1
        · subst hvb1; exact ⟨c1, hc1, ⟨hub1, huc1, hb1c1⟩, he1⟩
        · by_cases hvc1 : v = c1
          · subst hvc1
            exact ⟨b1, hb1, ⟨huc1, hub1, Ne.symm hb1c1⟩, by rw [E.symm12]; exact he1⟩
          · have he1' : E.edge b1 u c1 x = true := by rw [E.symm01]; exact he1
            have hs := swap1_clique_edge hE hC hx hb1 hu hc1 hv
              ⟨Ne.symm hub1, hb1c1, Ne.symm hvb1, huc1, huv, Ne.symm hvc1⟩ he1'
            exact ⟨c1, hc1, ⟨huv, huc1, hvc1⟩, by rw [E.symm01]; exact hs⟩
      rcases step2 with ⟨c2, hc2, ⟨_, huc2, hvc2⟩, he2⟩
      by_cases hwc2 : w = c2
      · subst hwc2; exact he2
      · have he2' : E.edge c2 u v x = true := by rw [E.symm01, E.symm12]; exact he2
        have hs := swap1_clique_edge hE hC hx hc2 hu hv hw
          ⟨Ne.symm huc2, Ne.symm hvc2, Ne.symm hwc2, huv, huw, hvw⟩ he2'
        rw [E.symm01, E.symm12] at hs
        exact hs
    have hext : canExtend E C x = true := canExtend_iff.mpr ⟨hx, hall⟩
    rw [hmax x] at hext
    cases hext

/--
Pure 10-line link-graph obstruction on 5 vertices:
No symmetric binary relation `G` on 5 vertices can have EXACTLY ONE edge in every 3-subset.
-/
theorem five_vertex_link_no_exact_one_edge
    (G : Fin 5 → Fin 5 → Bool)
    (_hGsym : ∀ i j : Fin 5, G i j = G j i)
    (h1 : ∀ i j k : Fin 5, PairwiseDistinct3 i j k →
      (G i j).toNat + (G i k).toNat + (G j k).toNat = 1) :
    False := by
  have htriple : ∀ (a b c d e : Fin 5),
      PairwiseDistinct5 a b c d e →
      G a b = true → False := by
    intro a b c d e ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩ hGab
    have h_abc := h1 a b c ⟨hab, hac, hbc⟩
    have h_abd := h1 a b d ⟨hab, had, hbd⟩
    have h_abe := h1 a b e ⟨hab, hae, hbe⟩
    have hGac : G a c = false := by cases h : G a c <;> simp [hGab, h] at h_abc ⊢ <;> omega
    have hGad : G a d = false := by cases h : G a d <;> simp [hGab, h] at h_abd ⊢ <;> omega
    have hGae : G a e = false := by cases h : G a e <;> simp [hGab, h] at h_abe ⊢ <;> omega
    have h_acd := h1 a c d ⟨hac, had, hcd⟩
    have h_ace := h1 a c e ⟨hac, hae, hce⟩
    have h_ade := h1 a d e ⟨had, hae, hde⟩
    have hGcd : G c d = true := by cases h : G c d <;> simp [hGac, hGad, h] at h_acd ⊢
    have hGce : G c e = true := by cases h : G c e <;> simp [hGac, hGae, h] at h_ace ⊢
    have hGde : G d e = true := by cases h : G d e <;> simp [hGad, hGae, h] at h_ade ⊢
    have h_cde := h1 c d e ⟨hcd, hce, hde⟩
    simp [hGcd, hGce, hGde] at h_cde
  have h012 := h1 0 1 2 ⟨by decide, by decide, by decide⟩
  cases h01 : G 0 1
  · cases h02 : G 0 2
    · cases h12 : G 1 2
      · simp [h01, h02, h12] at h012
      · exact htriple 1 2 0 3 4
          ⟨by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide, by decide⟩ h12
    · exact htriple 0 2 1 3 4
        ⟨by decide, by decide, by decide, by decide, by decide,
         by decide, by decide, by decide, by decide, by decide⟩ h02
  · exact htriple 0 1 2 3 4
      ⟨by decide, by decide, by decide, by decide, by decide,
       by decide, by decide, by decide, by decide, by decide⟩ h01

/-- Fast 3-element permutation helper (6 leaves). -/
private theorem edge_of_mem3 {n : Nat} {E : Uniform4Graph n} {w p q r x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxp : x = p ∨ x = q ∨ x = r)
    (hyp : y = p ∨ y = q ∨ y = r)
    (hzp : z = p ∨ z = q ∨ z = r)
    (he : E.edge w p q r = true) :
    E.edge w x y z = true := by
  rcases hxp with rfl | rfl | rfl
  · rcases hyp with rfl | rfl | rfl
    · exact absurd rfl hxy
    · rcases hzp with rfl | rfl | rfl
      · exact absurd rfl hxz
      · exact absurd rfl hyz
      · exact he
    · rcases hzp with rfl | rfl | rfl
      · exact absurd rfl hxz
      · rw [E.symm23]; exact he
      · exact absurd rfl hyz
  · rcases hyp with rfl | rfl | rfl
    · rcases hzp with rfl | rfl | rfl
      · exact absurd rfl hyz
      · exact absurd rfl hxz
      · rw [E.symm12]; exact he
    · exact absurd rfl hxy
    · rcases hzp with rfl | rfl | rfl
      · rw [E.symm23, E.symm12]; exact he
      · exact absurd rfl hxz
      · exact absurd rfl hyz
  · rcases hyp with rfl | rfl | rfl
    · rcases hzp with rfl | rfl | rfl
      · exact absurd rfl hyz
      · rw [E.symm12, E.symm23]; exact he
      · exact absurd rfl hxz
    · rcases hzp with rfl | rfl | rfl
      · rw [E.symm13]; exact he
      · exact absurd rfl hyz
      · exact absurd rfl hxz
    · exact absurd rfl hxy

/-- Fast 4-element permutation helper (4 branches → `edge_of_mem3`). -/
private theorem edge_of_mem4 {n : Nat} {E : Uniform4Graph n} {p q r s w x y z : Fin n}
    (hpd : PairwiseDistinct4 w x y z)
    (hwp : w = p ∨ w = q ∨ w = r ∨ w = s)
    (hxp : x = p ∨ x = q ∨ x = r ∨ x = s)
    (hyp : y = p ∨ y = q ∨ y = r ∨ y = s)
    (hzp : z = p ∨ z = q ∨ z = r ∨ z = s)
    (he : E.edge p q r s = true) :
    E.edge w x y z = true := by
  rcases hpd with ⟨hwx, hwy, hwz, hxy, hxz, hyz⟩
  have drop0 : ∀ u a b c d : Fin n, (u = a ∨ u = b ∨ u = c ∨ u = d) → u ≠ a →
      u = b ∨ u = c ∨ u = d := fun u a b c d h hn =>
    match h with | Or.inl rfl => absurd rfl hn | Or.inr h' => h'
  rcases hwp with rfl | rfl | rfl | rfl
  · exact edge_of_mem3 hxy hxz hyz
      (drop0 x w q r s hxp (Ne.symm hwx))
      (drop0 y w q r s hyp (Ne.symm hwy))
      (drop0 z w q r s hzp (Ne.symm hwz)) he
  · have hrot : ∀ u : Fin n, (u = p ∨ u = w ∨ u = r ∨ u = s) → u ≠ w → u = p ∨ u = r ∨ u = s := by
      intro u hu hn; rcases hu with h | rfl | h | h
      · left; exact h
      · exact absurd rfl hn
      · right; left; exact h
      · right; right; exact h
    exact edge_of_mem3 hxy hxz hyz
      (hrot x hxp (Ne.symm hwx)) (hrot y hyp (Ne.symm hwy)) (hrot z hzp (Ne.symm hwz))
      (by rw [E.symm01]; exact he)
  · have hrot : ∀ u : Fin n, (u = p ∨ u = q ∨ u = w ∨ u = s) → u ≠ w → u = q ∨ u = p ∨ u = s := by
      intro u hu hn; rcases hu with h | h | rfl | h
      · right; left; exact h
      · left; exact h
      · exact absurd rfl hn
      · right; right; exact h
    exact edge_of_mem3 hxy hxz hyz
      (hrot x hxp (Ne.symm hwx)) (hrot y hyp (Ne.symm hwy)) (hrot z hzp (Ne.symm hwz))
      (by rw [E.symm02]; exact he)
  · have hrot : ∀ u : Fin n, (u = p ∨ u = q ∨ u = r ∨ u = w) → u ≠ w → u = q ∨ u = r ∨ u = p := by
      intro u hu hn; rcases hu with h | h | h | rfl
      · right; right; exact h
      · left; exact h
      · right; left; exact h
      · exact absurd rfl hn
    exact edge_of_mem3 hxy hxz hyz
      (hrot x hxp (Ne.symm hwx)) (hrot y hyp (Ne.symm hwy)) (hrot z hzp (Ne.symm hwz))
      (by rw [E.symm03]; exact he)

private theorem mem4_of_mem5_ne {α : Type} {u p q r s t : α}
    (hm : u = p ∨ u = q ∨ u = r ∨ u = s ∨ u = t) (hne : u ≠ p) :
    u = q ∨ u = r ∨ u = s ∨ u = t := by
  rcases hm with rfl | h
  · exact absurd rfl hne
  · exact h

/--
Theorem 3.3 (Complete Classification of `{1, 5}`-Even 4-Graphs for ALL `n ≥ 9`):
Every `{1, 5}`-even 4-graph `E` on `n ≥ 9` vertices is either:
  (1) Complete `K_n^(4)` (`∀ distinct a b c d, E.edge a b c d = true`), OR
  (2) `K_{n-1}^(4) ⊔ {v}` for a unique isolated vertex `v : Fin n`
      (`∀ distinct a b c d, E.edge a b c d = decide (a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ d ≠ v)`).
-/
theorem classify_one_five_even {n : Nat} (hn : 9 ≤ n) (E : Uniform4Graph n)
    (hE : IsOneFiveEven E) :
    (∀ a b c d : Fin n, PairwiseDistinct4 a b c d → E.edge a b c d = true) ∨
    (∃ v : Fin n, ∀ a b c d : Fin n, PairwiseDistinct4 a b c d →
      E.edge a b c d = decide (a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ d ≠ v)) := by
  have hdec : (∃ a b c d e : Fin n, PairwiseDistinct5 a b c d e ∧ count5 E a b c d e = 5) ∨
      (∀ a b c d e : Fin n, PairwiseDistinct5 a b c d e → count5 E a b c d e = 1) := by
    let hasK5 : Bool :=
      anyFin (fun a : Fin n =>
        anyFin (fun b : Fin n =>
          anyFin (fun c : Fin n =>
            anyFin (fun d : Fin n =>
              anyFin (fun e : Fin n =>
                distinct5B a b c d e && decide (count5 E a b c d e = 5))))))
    cases hk : hasK5
    · right
      intro a b c d e hpd
      rcases hE a b c d e hpd with h1 | h5
      · exact h1
      · exfalso
        have ht : hasK5 = true := by
          dsimp only [hasK5]
          simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq, distinct5B_eq_true]
          exact ⟨a, b, c, d, e, hpd, h5⟩
        rw [hk] at ht; cases ht
    · left
      dsimp only [hasK5] at hk
      simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq, distinct5B_eq_true] at hk
      exact hk
  rcases hdec with ⟨a0, b0, c0, d0, e0, hpd0, hc5⟩ | hfree
  · -- Case 2: E contains a K_5^(4) on {a0, b0, c0, d0, e0}
    let C0 : Fin n → Bool := fun x =>
      decide (x = a0) || decide (x = b0) || decide (x = c0) || decide (x = d0) || decide (x = e0)
    have hall5 :
        E.edge b0 c0 d0 e0 = true ∧ E.edge a0 c0 d0 e0 = true ∧
        E.edge a0 b0 d0 e0 = true ∧ E.edge a0 b0 c0 e0 = true ∧
        E.edge a0 b0 c0 d0 = true := by
      unfold count5 at hc5
      cases h1 : E.edge b0 c0 d0 e0 <;> cases h2 : E.edge a0 c0 d0 e0 <;>
        cases h3 : E.edge a0 b0 d0 e0 <;> cases h4 : E.edge a0 b0 c0 e0 <;>
        cases h5 : E.edge a0 b0 c0 d0 <;> simp [h1, h2, h3, h4, h5] at hc5 ⊢
    have hC0 : IsClique E C0 := by
      intro w x y z hpd hw hx hy hz
      have hmem : ∀ u : Fin n, C0 u = true → (u = a0 ∨ u = b0 ∨ u = c0 ∨ u = d0 ∨ u = e0) := by
        intro u hu
        dsimp only [C0] at hu
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hu
        rcases hu with (((h | h) | h) | h) | h
        · left; exact h
        · right; left; exact h
        · right; right; left; exact h
        · right; right; right; left; exact h
        · right; right; right; right; exact h
      have mw := hmem w hw; have mx := hmem x hx; have my := hmem y hy; have mz := hmem z hz
      by_cases ha : w = a0 ∨ x = a0 ∨ y = a0 ∨ z = a0
      · by_cases hb : w = b0 ∨ x = b0 ∨ y = b0 ∨ z = b0
        · by_cases hc : w = c0 ∨ x = c0 ∨ y = c0 ∨ z = c0
          · by_cases hd : w = d0 ∨ x = d0 ∨ y = d0 ∨ z = d0
            · by_cases he : w = e0 ∨ x = e0 ∨ y = e0 ∨ z = e0
              · exfalso
                -- 4 elements {w,x,y,z} cannot contain 5 pairwise distinct elements {a0,b0,c0,d0,e0}:
                rcases hpd0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
                let hit (u : Fin n) : Bool :=
                  decide (u = w) || decide (u = x) || decide (u = y) || decide (u = z)
                have h_a : hit a0 = true := by
                  dsimp only [hit]; simp only [Bool.or_eq_true, decide_eq_true_eq]
                  rcases ha with h | h | h | h
                  · left; left; left; exact h.symm
                  · left; left; right; exact h.symm
                  · left; right; exact h.symm
                  · right; exact h.symm
                have h_b : hit b0 = true := by
                  dsimp only [hit]; simp only [Bool.or_eq_true, decide_eq_true_eq]
                  rcases hb with h | h | h | h
                  · left; left; left; exact h.symm
                  · left; left; right; exact h.symm
                  · left; right; exact h.symm
                  · right; exact h.symm
                have h_c : hit c0 = true := by
                  dsimp only [hit]; simp only [Bool.or_eq_true, decide_eq_true_eq]
                  rcases hc with h | h | h | h
                  · left; left; left; exact h.symm
                  · left; left; right; exact h.symm
                  · left; right; exact h.symm
                  · right; exact h.symm
                have h_d : hit d0 = true := by
                  dsimp only [hit]; simp only [Bool.or_eq_true, decide_eq_true_eq]
                  rcases hd with h | h | h | h
                  · left; left; left; exact h.symm
                  · left; left; right; exact h.symm
                  · left; right; exact h.symm
                  · right; exact h.symm
                have h_e : hit e0 = true := by
                  dsimp only [hit]; simp only [Bool.or_eq_true, decide_eq_true_eq]
                  rcases he with h | h | h | h
                  · left; left; left; exact h.symm
                  · left; left; right; exact h.symm
                  · left; right; exact h.symm
                  · right; exact h.symm
                have hcard_ge5 : 5 ≤ cardSub hit := by
                  have hle :
                      sumFin (fun u : Fin n =>
                        (if u = a0 then 1 else 0) + (if u = b0 then 1 else 0) +
                        (if u = c0 then 1 else 0) + (if u = d0 then 1 else 0) +
                        (if u = e0 then 1 else 0)) ≤ cardSub hit := by
                    unfold cardSub
                    apply sumFin_le; intro u
                    by_cases ua : u = a0
                    · subst ua; simp [h1, h2, h3, h4, h_a]
                    · by_cases ub : u = b0
                      · subst ub; simp [ua, h5, h6, h7, h_b]
                      · by_cases uc : u = c0
                        · subst uc; simp [ua, ub, h8, h9, h_c]
                        · by_cases ud : u = d0
                          · subst ud; simp [ua, ub, uc, h10, h_d]
                          · by_cases ue : u = e0
                            · subst ue; simp [ua, ub, uc, ud, h_e]
                            · simp [ua, ub, uc, ud, ue]
                  rw [sumFin_add, sumFin_add, sumFin_add, sumFin_add,
                      sumFin_single, sumFin_single, sumFin_single, sumFin_single, sumFin_single] at hle
                  exact hle
                have hcard_le4 : cardSub hit ≤ 4 := by
                  unfold cardSub
                  have hle :
                      sumFin (fun u : Fin n => (hit u).toNat) ≤
                      sumFin (fun u : Fin n =>
                        (if u = w then 1 else 0) + (if u = x then 1 else 0) +
                        (if u = y then 1 else 0) + (if u = z then 1 else 0)) := by
                    apply sumFin_le; intro u
                    dsimp only [hit]
                    by_cases uw : u = w <;> by_cases ux : u = x <;>
                      by_cases uy : u = y <;> by_cases uz : u = z <;>
                      simp [uw, ux, uy, uz] <;> omega
                  rw [sumFin_add, sumFin_add, sumFin_add,
                      sumFin_single, sumFin_single, sumFin_single, sumFin_single] at hle
                  exact hle
                omega
              · have nwe : w ≠ e0 := fun h => he (Or.inl h)
                have nxe : x ≠ e0 := fun h => he (Or.inr (Or.inl h))
                have nye : y ≠ e0 := fun h => he (Or.inr (Or.inr (Or.inl h)))
                have nze : z ≠ e0 := fun h => he (Or.inr (Or.inr (Or.inr h)))
                have dropE : ∀ u : Fin n, (u = a0 ∨ u = b0 ∨ u = c0 ∨ u = d0 ∨ u = e0) → u ≠ e0 →
                    u = a0 ∨ u = b0 ∨ u = c0 ∨ u = d0 := by
                  intro u hu hne; rcases hu with h | h | h | h | rfl
                  · left; exact h
                  · right; left; exact h
                  · right; right; left; exact h
                  · right; right; right; exact h
                  · exact absurd rfl hne
                exact edge_of_mem4 hpd (dropE w mw nwe) (dropE x mx nxe) (dropE y my nye) (dropE z mz nze) hall5.2.2.2.2
            · have nwd : w ≠ d0 := fun h => hd (Or.inl h)
              have nxd : x ≠ d0 := fun h => hd (Or.inr (Or.inl h))
              have nyd : y ≠ d0 := fun h => hd (Or.inr (Or.inr (Or.inl h)))
              have nzd : z ≠ d0 := fun h => hd (Or.inr (Or.inr (Or.inr h)))
              have dropD : ∀ u : Fin n, (u = a0 ∨ u = b0 ∨ u = c0 ∨ u = d0 ∨ u = e0) → u ≠ d0 →
                  u = a0 ∨ u = b0 ∨ u = c0 ∨ u = e0 := by
                intro u hu hne; rcases hu with h | h | h | rfl | h
                · left; exact h
                · right; left; exact h
                · right; right; left; exact h
                · exact absurd rfl hne
                · right; right; right; exact h
              exact edge_of_mem4 hpd (dropD w mw nwd) (dropD x mx nxd) (dropD y my nyd) (dropD z mz nzd) hall5.2.2.2.1
          · have nwc : w ≠ c0 := fun h => hc (Or.inl h)
            have nxc : x ≠ c0 := fun h => hc (Or.inr (Or.inl h))
            have nyc : y ≠ c0 := fun h => hc (Or.inr (Or.inr (Or.inl h)))
            have nzc : z ≠ c0 := fun h => hc (Or.inr (Or.inr (Or.inr h)))
            have dropC : ∀ u : Fin n, (u = a0 ∨ u = b0 ∨ u = c0 ∨ u = d0 ∨ u = e0) → u ≠ c0 →
                u = a0 ∨ u = b0 ∨ u = d0 ∨ u = e0 := by
              intro u hu hne; rcases hu with h | h | rfl | h | h
              · left; exact h
              · right; left; exact h
              · exact absurd rfl hne
              · right; right; left; exact h
              · right; right; right; exact h
            exact edge_of_mem4 hpd (dropC w mw nwc) (dropC x mx nxc) (dropC y my nyc) (dropC z mz nzc) hall5.2.2.1
        · have nwb : w ≠ b0 := fun h => hb (Or.inl h)
          have nxb : x ≠ b0 := fun h => hb (Or.inr (Or.inl h))
          have nyb : y ≠ b0 := fun h => hb (Or.inr (Or.inr (Or.inl h)))
          have nzb : z ≠ b0 := fun h => hb (Or.inr (Or.inr (Or.inr h)))
          have dropB : ∀ u : Fin n, (u = a0 ∨ u = b0 ∨ u = c0 ∨ u = d0 ∨ u = e0) → u ≠ b0 →
              u = a0 ∨ u = c0 ∨ u = d0 ∨ u = e0 := by
            intro u hu hne; rcases hu with h | rfl | h | h | h
            · left; exact h
            · exact absurd rfl hne
            · right; left; exact h
            · right; right; left; exact h
            · right; right; right; exact h
          exact edge_of_mem4 hpd (dropB w mw nwb) (dropB x mx nxb) (dropB y my nyb) (dropB z mz nzb) hall5.2.1
      · have nwa : w ≠ a0 := fun h => ha (Or.inl h)
        have nxa : x ≠ a0 := fun h => ha (Or.inr (Or.inl h))
        have nya : y ≠ a0 := fun h => ha (Or.inr (Or.inr (Or.inl h)))
        have nza : z ≠ a0 := fun h => ha (Or.inr (Or.inr (Or.inr h)))
        exact edge_of_mem4 hpd (mem4_of_mem5_ne mw nwa) (mem4_of_mem5_ne mx nxa)
          (mem4_of_mem5_ne my nya) (mem4_of_mem5_ne mz nza) hall5.1
    let C := growClique E n C0
    have ⟨hC, hsub, hmax⟩ := growClique_spec E n C0 hC0 (Nat.sub_le n (cardSub C0))
    have ha0C : C a0 = true := hsub a0 (by simp [C0])
    have hb0C : C b0 = true := hsub b0 (by simp [C0])
    have hc0C : C c0 = true := hsub c0 (by simp [C0])
    have hd0C : C d0 = true := hsub d0 (by simp [C0])
    have he0C : C e0 = true := hsub e0 (by simp [C0])
    have hAtMostOneOut : ∀ x y : Fin n, C x = false → C y = false → x = y := by
      intro x y hx hy
      by_cases hxy : x = y
      · exact hxy
      · exfalso
        let v : Fin 5 → Fin n := fun i =>
          match i.val with
          | 0 => a0 | 1 => b0 | 2 => c0 | 3 => d0 | _ => e0
        have hvC : ∀ i : Fin 5, C (v i) = true := by
          intro ⟨k, hk⟩
          match k with
          | 0 => exact ha0C
          | 1 => exact hb0C
          | 2 => exact hc0C
          | 3 => exact hd0C
          | 4 => exact he0C
          | _ + 5 => omega
        have hvInj : ∀ i j : Fin 5, i ≠ j → v i ≠ v j := by
          rcases hpd0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
          intro ⟨ki, hki⟩ ⟨kj, hkj⟩ hij
          have hne : ki ≠ kj := fun h => hij (Fin.ext h)
          match ki, kj with
          | 0, 1 => exact h1 | 0, 2 => exact h2 | 0, 3 => exact h3 | 0, 4 => exact h4
          | 1, 0 => exact Ne.symm h1 | 1, 2 => exact h5 | 1, 3 => exact h6 | 1, 4 => exact h7
          | 2, 0 => exact Ne.symm h2 | 2, 1 => exact Ne.symm h5 | 2, 3 => exact h8 | 2, 4 => exact h9
          | 3, 0 => exact Ne.symm h3 | 3, 1 => exact Ne.symm h6 | 3, 2 => exact Ne.symm h8 | 3, 4 => exact h10
          | 4, 0 => exact Ne.symm h4 | 4, 1 => exact Ne.symm h7 | 4, 2 => exact Ne.symm h9 | 4, 3 => exact Ne.symm h10
          | 0, 0 => exact absurd rfl hne
          | 1, 1 => exact absurd rfl hne
          | 2, 2 => exact absurd rfl hne
          | 3, 3 => exact absurd rfl hne
          | 4, 4 => exact absurd rfl hne
          | _ + 5, _ => omega
          | _, _ + 5 => omega
        let G : Fin 5 → Fin 5 → Bool := fun i j => E.edge (v i) (v j) x y
        have hGsym : ∀ i j : Fin 5, G i j = G j i := fun i j => E.symm01 (v i) (v j) x y
        have hG1 : ∀ i j k : Fin 5, PairwiseDistinct3 i j k →
            (G i j).toNat + (G i k).toNat + (G j k).toNat = 1 := by
          intro i j k ⟨hij, hik, hjk⟩
          have hvi_x : v i ≠ x := by intro h; have := hvC i; rw [h, hx] at this; cases this
          have hvj_x : v j ≠ x := by intro h; have := hvC j; rw [h, hx] at this; cases this
          have hvk_x : v k ≠ x := by intro h; have := hvC k; rw [h, hx] at this; cases this
          have hvi_y : v i ≠ y := by intro h; have := hvC i; rw [h, hy] at this; cases this
          have hvj_y : v j ≠ y := by intro h; have := hvC j; rw [h, hy] at this; cases this
          have hvk_y : v k ≠ y := by intro h; have := hvC k; rw [h, hy] at this; cases this
          have hpd3v : PairwiseDistinct3 (v i) (v j) (v k) :=
            ⟨hvInj i j hij, hvInj i k hik, hvInj j k hjk⟩
          have hpd5v : PairwiseDistinct5 (v i) (v j) (v k) x y :=
            ⟨hpd3v.1, hpd3v.2.1, hvi_x, hvi_y, hpd3v.2.2, hvj_x, hvj_y, hvk_x, hvk_y, hxy⟩
          have hnoX := maximal_clique_no_3_neighbor hE hC hmax hx (hvC i) (hvC j) (hvC k) hpd3v
          have hnoY := maximal_clique_no_3_neighbor hE hC hmax hy (hvC i) (hvC j) (hvC k) hpd3v
          have hcnt : count5 E (v i) (v j) (v k) x y =
              (G j k).toNat + (G i k).toNat + (G i j).toNat := by
            unfold count5 G; rw [hnoX, hnoY]; simp
          rcases hE (v i) (v j) (v k) x y hpd5v with h1' | h5'
          · rw [hcnt] at h1'; omega
          · rw [hcnt] at h5'
            cases h1' : G j k <;> cases h2' : G i k <;> cases h3' : G i j <;>
              simp [h1', h2', h3'] at h5'
        exact five_vertex_link_no_exact_one_edge G hGsym hG1
    cases hOut : findFin (fun x : Fin n => !C x) with
    | none =>
      left
      have hallC : ∀ x : Fin n, C x = true := by
        intro x
        have hfx := findFin_none hOut x
        cases h : C x <;> simp [h] at hfx ⊢
      intro a b c d hpd
      exact hC a b c d hpd (hallC a) (hallC b) (hallC c) (hallC d)
    | some v =>
      right
      have hvOut : C v = false := by
        have hv' := findFin_some hOut
        cases h : C v <;> simp [h] at hv' ⊢
      have hOtherIn : ∀ u : Fin n, u ≠ v → C u = true := by
        intro u huv
        cases h : C u
        · exact absurd (hAtMostOneOut u v h hvOut) huv
        · rfl
      refine ⟨v, ?_⟩
      intro a b c d hpd
      rcases hpd with ⟨hab, hac, had, hbc, hbd, hcd⟩
      by_cases hav : a = v
      · subst hav
        have hno := maximal_clique_no_3_neighbor hE hC hmax hvOut
          (hOtherIn d (Ne.symm had)) (hOtherIn b (Ne.symm hab)) (hOtherIn c (Ne.symm hac))
          ⟨Ne.symm hbd, Ne.symm hcd, hbc⟩
        rw [E.symm03, hno]; simp
      · by_cases hbv : b = v
        · subst hbv
          have hno := maximal_clique_no_3_neighbor hE hC hmax hvOut
            (hOtherIn a hav) (hOtherIn d (Ne.symm hbd)) (hOtherIn c (Ne.symm hbc))
            ⟨had, hac, Ne.symm hcd⟩
          rw [E.symm13, hno]; simp
        · by_cases hcv : c = v
          · subst hcv
            have hno := maximal_clique_no_3_neighbor hE hC hmax hvOut
              (hOtherIn a hav) (hOtherIn b hbv) (hOtherIn d (Ne.symm hcd))
              ⟨hab, had, hbd⟩
            rw [E.symm23, hno]; simp
          · by_cases hdv : d = v
            · subst hdv
              have hno := maximal_clique_no_3_neighbor hE hC hmax hvOut
                (hOtherIn a hav) (hOtherIn b hbv) (hOtherIn c hcv)
                ⟨hab, hac, hbc⟩
              rw [hno]; simp
            · rw [hC a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩
                (hOtherIn a hav) (hOtherIn b hbv) (hOtherIn c hcv) (hOtherIn d hdv)]
              simp [hav, hbv, hcv, hdv]
  · exfalso
    have hle8 := k5_free_one_five_even_le_eight (by omega) E hfree
    omega

/-! ## Corollary for `n = 9`: Exact Case (A) / Case (B) Supersaturation Dichotomy -/

/-- Exact count of even 4-subsets `a < b < c < d` in a 9-vertex 3-graph (out of C(9,4) = 126). -/
def even4Count9 (H : Uniform3Graph 9) : Nat :=
  sumFin (fun a : Fin 9 => sumFin (fun b : Fin 9 => sumFin (fun c : Fin 9 => sumFin (fun d : Fin 9 =>
    if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
      ((even4Graph H).edge a b c d).toNat
    else 0))))

/--
A 6-subset of `Fin 9` is uniquely determined by its 3 omitted vertices `u < v < w` (out of C(9,3) = 84).
It lies OUTSIDE `F_0` iff there exists a 5-subset avoiding `{u, v, w}` whose `count5` in `even4Graph H` equals `3`.
-/
def isOutsideF0_compl3 (H : Uniform3Graph 9) (u v w : Fin 9) : Bool :=
  let E := even4Graph H
  anyFin (fun a : Fin 9 =>
    anyFin (fun b : Fin 9 =>
      anyFin (fun c : Fin 9 =>
        anyFin (fun d : Fin 9 =>
          anyFin (fun e : Fin 9 =>
            distinct5B a b c d e &&
            decide (a ≠ u ∧ a ≠ v ∧ a ≠ w) &&
            decide (b ≠ u ∧ b ≠ v ∧ b ≠ w) &&
            decide (c ≠ u ∧ c ≠ v ∧ c ≠ w) &&
            decide (d ≠ u ∧ d ≠ v ∧ d ≠ w) &&
            decide (e ≠ u ∧ e ≠ v ∧ e ≠ w) &&
            decide (count5 E a b c d e = 3))))))

/-- Exact count of 6-subsets (indexed by their 3 omitted vertices `u < v < w`, out of C(9,3) = 84)
    that lie outside `F_0`. -/
def nonF0Count9 (H : Uniform3Graph 9) : Nat :=
  sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
    if u.val < v.val ∧ v.val < w.val then
      (isOutsideF0_compl3 H u v w).toNat
    else 0)))

/-- Exact binomial count C(9, 4) = 126. -/
theorem binom_9_4_eq_126 :
    sumFin (fun a : Fin 9 => sumFin (fun b : Fin 9 => sumFin (fun c : Fin 9 => sumFin (fun d : Fin 9 =>
      if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then 1 else 0)))) = 126 := by
  decide

/-- For any fixed vertex `v : Fin 9`, exactly C(8, 4) = 70 ordered 4-subsets avoid `v`. -/
theorem binom_8_4_avoiding_v (v : Fin 9) :
    sumFin (fun a : Fin 9 => sumFin (fun b : Fin 9 => sumFin (fun c : Fin 9 => sumFin (fun d : Fin 9 =>
      if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
         a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ d ≠ v then 1 else 0)))) = 70 := by
  have hall :
      allFin (fun x : Fin 9 =>
        decide (sumFin (fun a : Fin 9 => sumFin (fun b : Fin 9 => sumFin (fun c : Fin 9 => sumFin (fun d : Fin 9 =>
          if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
             a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ d ≠ x then 1 else 0)))) = 70)) = true := by
    decide
  exact of_decide_eq_true (allFin_eq_true.mp hall v)

/-- Exact binomial count C(9, 6) = C(9, 3) = 84. -/
theorem binom_9_6_eq_84 :
    sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
      if u.val < v.val ∧ v.val < w.val then 1 else 0))) = 84 := by
  decide

/--
For ANY 5 pairwise distinct vertices `{a, b, c, d, e}` in `Fin 9`, there are EXACTLY `C(4, 3) = 4`
ordered triples `u < v < w` in `Fin 9 \ {a, b, c, d, e}` (i.e. 4 six-subsets containing `{a,b,c,d,e}`)!
-/
theorem four_compl3_avoiding_5 (a b c d e : Fin 9) (hpd : PairwiseDistinct5 a b c d e) :
    sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
      if u.val < v.val ∧ v.val < w.val ∧
         (u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧ u ≠ e) ∧
         (v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d ∧ v ≠ e) ∧
         (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e) then 1 else 0))) = 4 := by
  let P : Fin 9 → Bool := fun x =>
    decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c) && decide (x ≠ d) && decide (x ≠ e)
  have hcard : cardSub P = 4 := by
    unfold cardSub
    rcases hpd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hsum :
        sumFin (fun x : Fin 9 =>
          (P x).toNat + (if x = a then 1 else 0) + (if x = b then 1 else 0) +
          (if x = c then 1 else 0) + (if x = d then 1 else 0) + (if x = e then 1 else 0)) = 9 := by
      have hpt : ∀ x : Fin 9,
          (P x).toNat + (if x = a then 1 else 0) + (if x = b then 1 else 0) +
          (if x = c then 1 else 0) + (if x = d then 1 else 0) + (if x = e then 1 else 0) = 1 := by
        intro x
        dsimp only [P]
        by_cases hxa : x = a
        · subst hxa; simp [h1, h2, h3, h4]
        · by_cases hxb : x = b
          · subst hxb; simp [hxa, h5, h6, h7]
          · by_cases hxc : x = c
            · subst hxc; simp [hxa, hxb, h8, h9]
            · by_cases hxd : x = d
              · subst hxd; simp [hxa, hxb, hxc, h10]
              · by_cases hxe : x = e
                · subst hxe; simp [hxa, hxb, hxc, hxd]
                · simp [hxa, hxb, hxc, hxd, hxe]
      rw [sumFin_congr hpt, sumFin_const]
    rw [sumFin_add, sumFin_add, sumFin_add, sumFin_add, sumFin_add,
        sumFin_single, sumFin_single, sumFin_single, sumFin_single, sumFin_single] at hsum
    omega
  have hord :
      sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
        if distinct3B u v w && P u && P v && P w then 1 else 0))) = 24 := by
    have hW : ∀ u v : Fin 9,
        sumFin (fun w : Fin 9 => if distinct3B u v w && P u && P v && P w then 1 else 0) =
        if u ≠ v ∧ P u = true ∧ P v = true then 2 else 0 := by
      intro u v
      by_cases hcond : u ≠ v ∧ P u = true ∧ P v = true
      · rcases hcond with ⟨huv, hPu, hPv⟩
        have hsum :
            sumFin (fun w : Fin 9 =>
              (if distinct3B u v w && P u && P v && P w then 1 else 0) +
              (if w = u then 1 else 0) + (if w = v then 1 else 0)) = cardSub P := by
          unfold cardSub
          apply sumFin_congr; intro w
          by_cases hwu : w = u
          · subst hwu; simp [distinct3B, hPu, huv]
          · by_cases hwv : w = v
            · subst hwv; simp [distinct3B, hPv, hwu]
            · cases hPw : P w <;> simp [distinct3B, huv, hwu, hwv, Ne.symm hwu, Ne.symm hwv, hPu, hPv]
        rw [sumFin_add, sumFin_add, sumFin_single, sumFin_single, hcard] at hsum
        rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨huv, hPu, hPv⟩ hn)]; omega
      · have h0 : ∀ w : Fin 9, (if distinct3B u v w && P u && P v && P w then 1 else 0) = 0 := by
          intro w
          cases hPu : P u <;> cases hPv : P v <;> by_cases huv : u = v <;>
            simp_all [distinct3B]
        rw [sumFin_congr h0, sumFin_const]; simp [hcond]
    have hVW : ∀ u : Fin 9,
        sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
          if distinct3B u v w && P u && P v && P w then 1 else 0)) =
        if P u = true then 6 else 0 := by
      intro u
      rw [sumFin_congr (hW u)]
      cases hPu : P u
      · have h0 : ∀ v : Fin 9, (if u ≠ v ∧ false = true ∧ P v = true then 2 else 0) = 0 := by
          intro v; simp
        rw [sumFin_congr h0, sumFin_const]; simp
      · have hsum :
            sumFin (fun v : Fin 9 =>
              (if u ≠ v ∧ true = true ∧ P v = true then 1 else 0) +
              (if v = u then 1 else 0)) = cardSub P := by
          unfold cardSub
          apply sumFin_congr; intro v
          by_cases hvu : v = u
          · subst hvu; simp [hPu]
          · cases hPv : P v <;> simp [hvu, Ne.symm hvu]
        rw [sumFin_add, sumFin_single, hcard] at hsum
        have hmul : ∀ v : Fin 9,
            (if u ≠ v ∧ true = true ∧ P v = true then 2 else 0) =
            2 * (if u ≠ v ∧ true = true ∧ P v = true then 1 else 0) := by
          intro v; split <;> simp
        rw [sumFin_congr hmul, sumFin_mul_left, ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]; omega
    rw [sumFin_congr hVW]
    have hmul : ∀ u : Fin 9, (if P u = true then 6 else 0) = 6 * (P u).toNat := by
      intro u; cases P u <;> simp
    rw [sumFin_congr hmul, sumFin_mul_left]
    change 6 * cardSub P = 24
    omega
  let T :=
    sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
      if u.val < v.val ∧ v.val < w.val ∧ P u = true ∧ P v = true ∧ P w = true then 1 else 0)))
  have hTeq :
      sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
        if u.val < v.val ∧ v.val < w.val ∧
           (u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧ u ≠ e) ∧
           (v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d ∧ v ≠ e) ∧
           (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e) then 1 else 0))) = T := by
    dsimp only [T, P]
    apply sumFin_congr; intro u; apply sumFin_congr; intro v; apply sumFin_congr; intro w
    have hiff : ∀ x : Fin 9,
        (decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c) && decide (x ≠ d) && decide (x ≠ e)) = true ↔
        (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e) := by
      intro x
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    simp only [hiff]
  rw [hTeq]
  have hpart : ∀ u v w : Fin 9,
      (if distinct3B u v w && P u && P v && P w then 1 else 0) =
      (if u.val < v.val ∧ v.val < w.val ∧ P u = true ∧ P v = true ∧ P w = true then 1 else 0) +
      (if u.val < w.val ∧ w.val < v.val ∧ P u = true ∧ P w = true ∧ P v = true then 1 else 0) +
      (if v.val < u.val ∧ u.val < w.val ∧ P v = true ∧ P u = true ∧ P w = true then 1 else 0) +
      (if v.val < w.val ∧ w.val < u.val ∧ P v = true ∧ P w = true ∧ P u = true then 1 else 0) +
      (if w.val < u.val ∧ u.val < v.val ∧ P w = true ∧ P u = true ∧ P v = true then 1 else 0) +
      (if w.val < v.val ∧ v.val < u.val ∧ P w = true ∧ P v = true ∧ P u = true then 1 else 0) := by
    intro u v w
    cases hPu : P u <;> cases hPv : P v <;> cases hPw : P w
    all_goals try (simp)
    by_cases huv : u = v
    · subst huv
      have h1 : ¬ (u.val < w.val ∧ w.val < u.val) := by omega
      simp [distinct3B, h1]
    · by_cases huw : u = w
      · subst huw
        have h1 : ¬ (u.val < v.val ∧ v.val < u.val) := by omega
        simp [distinct3B, h1]
      · by_cases hvw : v = w
        · subst hvw
          have h1 : ¬ (v.val < u.val ∧ u.val < v.val) := by omega
          simp [distinct3B, h1]
        · have nuv : u.val ≠ v.val := fun h => huv (Fin.ext h)
          have nuw : u.val ≠ w.val := fun h => huw (Fin.ext h)
          have nvw : v.val ≠ w.val := fun h => hvw (Fin.ext h)
          have hd3 : distinct3B u v w = true := distinct3B_eq_true.mpr ⟨huv, huw, hvw⟩
          simp only [hd3, ↓reduceIte]
          by_cases h1 : u.val < v.val <;> by_cases h2 : v.val < w.val <;> by_cases h3 : u.val < w.val
          · have n1 : ¬ w.val < v.val := by omega
            have n2 : ¬ v.val < u.val := by omega
            have n3 : ¬ w.val < u.val := by omega
            simp only [h1, h2, n1, n2, n3, and_true, false_and, and_false, ↓reduceIte, Nat.add_zero]
          · omega
          · have p1 : w.val < v.val := by omega
            have n1 : ¬ v.val < u.val := by omega
            have n2 : ¬ w.val < u.val := by omega
            simp only [h1, h2, h3, p1, n1, n2, and_true, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
          · have p1 : w.val < u.val := by omega
            have p2 : w.val < v.val := by omega
            have n1 : ¬ v.val < u.val := by omega
            simp only [h1, h2, h3, p1, p2, n1, and_true, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
          · have p1 : v.val < u.val := by omega
            have n1 : ¬ w.val < v.val := by omega
            have n2 : ¬ w.val < u.val := by omega
            simp only [h1, h2, h3, p1, n1, n2, and_true, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
          · have p1 : v.val < u.val := by omega
            have p2 : w.val < u.val := by omega
            have n1 : ¬ w.val < v.val := by omega
            simp only [h1, h2, h3, p1, p2, n1, and_true, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
          · omega
          · have p1 : v.val < u.val := by omega
            have p2 : w.val < v.val := by omega
            have p3 : w.val < u.val := by omega
            simp only [h1, h2, h3, p1, p2, p3, and_true, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
  have h6T : 6 * T = 24 := by
    rw [← hord]
    simp only [hpart, sumFin_add]
    have p1 : sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
        if u.val < w.val ∧ w.val < v.val ∧ P u = true ∧ P w = true ∧ P v = true then 1 else 0))) = T := by
      dsimp only [T]; apply sumFin_congr; intro u; rw [sumFin_comm]
    have p2 : sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
        if v.val < u.val ∧ u.val < w.val ∧ P v = true ∧ P u = true ∧ P w = true then 1 else 0))) = T := by
      dsimp only [T]; rw [sumFin_comm]
    have p3 : sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
        if v.val < w.val ∧ w.val < u.val ∧ P v = true ∧ P w = true ∧ P u = true then 1 else 0))) = T := by
      dsimp only [T]; rw [sumFin_comm]; apply sumFin_congr; intro v; rw [sumFin_comm]
    have p4 : sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
        if w.val < u.val ∧ u.val < v.val ∧ P w = true ∧ P u = true ∧ P v = true then 1 else 0))) = T := by
      dsimp only [T]
      rw [sumFin_congr (fun u => sumFin_comm _), sumFin_comm]
    have p5 : sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
        if w.val < v.val ∧ v.val < u.val ∧ P w = true ∧ P v = true ∧ P u = true then 1 else 0))) = T := by
      dsimp only [T]
      rw [sumFin_congr (fun u => sumFin_comm _), sumFin_comm]
      apply sumFin_congr; intro w; rw [sumFin_comm]
    rw [p1, p2, p3, p4, p5]; omega
  omega

/--
Case (A) Even-4-Set Lower Bound on 9 Vertices:
If a 9-vertex 3-graph `H` is `{1, 5}`-even, then it has a vertex `v : Fin 9` such that
all 70 four-subsets avoiding `v` are even, hence `70 ≤ even4Count9 H` (density ≥ 70/126 = 5/9).
-/
theorem n9_caseA_even4_ge_70 (H : Uniform3Graph 9) (hA : IsOneFiveEven (even4Graph H)) :
    (∃ v : Fin 9, ∀ a b c d : Fin 9, PairwiseDistinct4 a b c d →
      a ≠ v → b ≠ v → c ≠ v → d ≠ v → (even4Graph H).edge a b c d = true) ∧
    70 ≤ even4Count9 H := by
  have hcls := classify_one_five_even (Nat.le_refl 9) (even4Graph H) hA
  have hv : ∃ v : Fin 9, ∀ a b c d : Fin 9, PairwiseDistinct4 a b c d →
      a ≠ v → b ≠ v → c ≠ v → d ≠ v → (even4Graph H).edge a b c d = true := by
    rcases hcls with hAll | ⟨v, hIso⟩
    · exact ⟨0, fun a b c d hpd _ _ _ _ => hAll a b c d hpd⟩
    · refine ⟨v, fun a b c d hpd ha hb hc hd => ?_⟩
      rw [hIso a b c d hpd]
      simp [ha, hb, hc, hd]
  refine ⟨hv, ?_⟩
  rcases hv with ⟨v, hvAll⟩
  rw [← binom_8_4_avoiding_v v]
  unfold even4Count9
  apply sumFin_le; intro a; apply sumFin_le; intro b; apply sumFin_le; intro c; apply sumFin_le; intro d
  by_cases hcond : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
      a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ d ≠ v
  · rcases hcond with ⟨hab, hbc, hcd, hav, hbv, hcv, hdv⟩
    have hpd : PairwiseDistinct4 a b c d := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> omega
    have hedge := hvAll a b c d hpd hav hbv hcv hdv
    simp [hab, hbc, hcd, hav, hbv, hcv, hdv, hedge]
  · simp [hcond]

/--
Case (B) Non-F0 Lower Bound on 9 Vertices:
If a 9-vertex 3-graph `H` is NOT `{1, 5}`-even, then it contains a 5-subset with
exactly 3 even 4-sets, and all 4 six-subsets containing it lie outside `F_0`,
giving `4 ≤ nonF0Count9 H` (density `q_out ≥ 4/84 = 1/21`).
-/
theorem n9_caseB_nonF0_ge_4 (H : Uniform3Graph 9) (hB : ¬ IsOneFiveEven (even4Graph H)) :
    4 ≤ nonF0Count9 H := by
  have hex : ∃ a b c d e : Fin 9,
      PairwiseDistinct5 a b c d e ∧ count5 (even4Graph H) a b c d e = 3 := by
    let has3 : Bool :=
      anyFin (fun a : Fin 9 =>
        anyFin (fun b : Fin 9 =>
          anyFin (fun c : Fin 9 =>
            anyFin (fun d : Fin 9 =>
              anyFin (fun e : Fin 9 =>
                distinct5B a b c d e && decide (count5 (even4Graph H) a b c d e = 3))))))
    cases h3b : has3
    · exfalso
      apply hB
      intro a b c d e hpd
      rcases even4Graph_count5_odd H a b c d e with h1 | h3 | h5
      · left; exact h1
      · exfalso
        have ht : has3 = true := by
          dsimp only [has3]
          simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq, distinct5B_eq_true]
          exact ⟨a, b, c, d, e, hpd, h3⟩
        rw [h3b] at ht; cases ht
      · right; exact h5
    · dsimp only [has3] at h3b
      simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq, distinct5B_eq_true] at h3b
      exact h3b
  rcases hex with ⟨a, b, c, d, e, hpd, hc3⟩
  rw [← four_compl3_avoiding_5 a b c d e hpd]
  unfold nonF0Count9
  apply sumFin_le; intro u; apply sumFin_le; intro v; apply sumFin_le; intro w
  by_cases hcond : u.val < v.val ∧ v.val < w.val ∧
      (u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧ u ≠ e) ∧
      (v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d ∧ v ≠ e) ∧
      (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e)
  · rcases hcond with ⟨huv, hvw, ⟨hua, hub, huc, hud, hue⟩, ⟨hva, hvb, hvc, hvd, hve⟩, ⟨hwa, hwb, hwc, hwd, hwe⟩⟩
    have hout : isOutsideF0_compl3 H u v w = true := by
      unfold isOutsideF0_compl3
      simp only [anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq, distinct5B_eq_true]
      exact ⟨a, b, c, d, e,
        ⟨⟨⟨⟨⟨⟨hpd, ⟨Ne.symm hua, Ne.symm hva, Ne.symm hwa⟩⟩,
            ⟨Ne.symm hub, Ne.symm hvb, Ne.symm hwb⟩⟩,
          ⟨Ne.symm huc, Ne.symm hvc, Ne.symm hwc⟩⟩,
        ⟨Ne.symm hud, Ne.symm hvd, Ne.symm hwd⟩⟩,
        ⟨Ne.symm hue, Ne.symm hve, Ne.symm hwe⟩⟩, hc3⟩⟩
    simp [huv, hvw, hua, hub, huc, hud, hue, hva, hvb, hvc, hvd, hve, hwa, hwb, hwc, hwd, hwe, hout]
  · simp [hcond]

end RamseyBarrierBreak
