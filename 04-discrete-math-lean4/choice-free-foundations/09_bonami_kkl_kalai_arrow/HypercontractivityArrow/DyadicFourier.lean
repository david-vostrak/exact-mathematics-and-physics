-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import HypercontractivityArrow.RatAux

/-!
# Theorem 1: Exact Walsh-Fourier Analysis, Parseval, Plancherel,
# Total Influence, and Hypercube Poincare Inequality for All `n : Nat`

100% choice-free, `Init`-only Lean 4 formalization over exact rationals (`Q`).
Functions on the `n`-dimensional Boolean hypercube `{-1, +1}^n` are represented
as complete binary trees `DyadicTree n`, enabling direct structural induction
on `n` for every identity and inequality.
-/

namespace HypercontractivityArrow

/-- A point in `{-1, +1}^n` (or a subset `S ⊆ {1, ..., n}`), indexed
    structurally to align with `DyadicTree n`. -/
inductive CubePt : Nat → Type where
  | nil : CubePt 0
  | cons {n : Nat} (head : Bool) (tail : CubePt n) : CubePt (n + 1)
  deriving DecidableEq

namespace CubePt

/-- Hamming weight / subset cardinality `|S|`. -/
def weight : {n : Nat} → CubePt n → Nat
  | 0, .nil => 0
  | _ + 1, .cons b rest => (if b then 1 else 0) + weight rest

/-- All-`true` point `(+1, ..., +1)`. -/
def allTrue : (n : Nat) → CubePt n
  | 0 => .nil
  | n + 1 => .cons true (allTrue n)

/-- All-`false` point (empty subset `∅`). -/
def allFalse : (n : Nat) → CubePt n
  | 0 => .nil
  | n + 1 => .cons false (allFalse n)

/-- Conversion from `Fin n → Bool`. -/
def ofFn : {n : Nat} → (Fin n → Bool) → CubePt n
  | 0, _ => .nil
  | _ + 1, g => .cons (g ⟨0, Nat.zero_lt_succ _⟩) (ofFn (fun i => g i.succ))

/-- Conversion to `Fin n → Bool`. -/
def toFn : {n : Nat} → CubePt n → (Fin n → Bool)
  | 0, .nil => fun i => Fin.elim0 i
  | _ + 1, .cons b rest => fun i =>
      match i with
      | ⟨0, _⟩ => b
      | ⟨k + 1, hk⟩ => toFn rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem toFn_ofFn : {n : Nat} → (g : Fin n → Bool) → toFn (ofFn g) = g
  | 0, _ => funext fun i => Fin.elim0 i
  | _ + 1, g => funext fun i => by
      cases i with
      | mk idx hidx =>
        cases idx with
        | zero => rfl
        | succ k =>
          have ih := toFn_ofFn (fun j => g j.succ)
          exact congrFun ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩

theorem ofFn_toFn : {n : Nat} → (x : CubePt n) → ofFn (toFn x) = x
  | 0, .nil => rfl
  | _ + 1, .cons b rest => by
      change CubePt.cons b (ofFn (toFn rest)) = CubePt.cons b rest
      rw [ofFn_toFn rest]

end CubePt

/-- A rational-valued function `f : {-1, +1}^n → Q` represented inductively:
    `branch hi lo` restricts to `hi` on `x_0 = +1` (`true`) and `lo` on `x_0 = -1` (`false`). -/
inductive DyadicTree : Nat → Type where
  | leaf (val : Q) : DyadicTree 0
  | branch {n : Nat} (hi lo : DyadicTree n) : DyadicTree (n + 1)
  deriving DecidableEq

namespace DyadicTree

/-! ## Pointwise Algebra -/

def const : (n : Nat) → Q → DyadicTree n
  | 0, c => .leaf c
  | n + 1, c => .branch (const n c) (const n c)

def zero (n : Nat) : DyadicTree n := const n 0

def add : {n : Nat} → DyadicTree n → DyadicTree n → DyadicTree n
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | _ + 1, .branch a1 a2, .branch b1 b2 => .branch (add a1 b1) (add a2 b2)

def sub : {n : Nat} → DyadicTree n → DyadicTree n → DyadicTree n
  | 0, .leaf a, .leaf b => .leaf (a - b)
  | _ + 1, .branch a1 a2, .branch b1 b2 => .branch (sub a1 b1) (sub a2 b2)

def neg : {n : Nat} → DyadicTree n → DyadicTree n
  | 0, .leaf a => .leaf (-a)
  | _ + 1, .branch a1 a2 => .branch (neg a1) (neg a2)

def smul (c : Q) : {n : Nat} → DyadicTree n → DyadicTree n
  | 0, .leaf a => .leaf (c * a)
  | _ + 1, .branch a1 a2 => .branch (smul c a1) (smul c a2)

def half {n : Nat} (f : DyadicTree n) : DyadicTree n := smul (1 / 2) f

def mul : {n : Nat} → DyadicTree n → DyadicTree n → DyadicTree n
  | 0, .leaf a, .leaf b => .leaf (a * b)
  | _ + 1, .branch a1 a2, .branch b1 b2 => .branch (mul a1 b1) (mul a2 b2)

def sq {n : Nat} (f : DyadicTree n) : DyadicTree n := mul f f

def pow4 {n : Nat} (f : DyadicTree n) : DyadicTree n := sq (sq f)

/-- Evaluate a function tree at a hypercube point `x ∈ {-1, +1}^n`:
    `true` (`+1`) selects `hi`, `false` (`-1`) selects `lo`. -/
def evalPt : {n : Nat} → DyadicTree n → CubePt n → Q
  | 0, .leaf v, .nil => v
  | _ + 1, .branch hi lo, .cons b rest => if b then evalPt hi rest else evalPt lo rest

/-- Evaluate a Fourier coefficient tree at a subset `S ⊆ {1, ..., n}`:
    `false` (`∉ S`) selects the first branch, `true` (`∈ S`) selects the second branch. -/
def evalSub : {n : Nat} → DyadicTree n → CubePt n → Q
  | 0, .leaf v, .nil => v
  | _ + 1, .branch outB inB, .cons b rest => if b then evalSub inB rest else evalSub outB rest

/-- Uniform expectation `E[f] = 2^{-n} ∑_{x ∈ {-1,+1}^n} f(x)`. -/
def E : {n : Nat} → DyadicTree n → Q
  | 0, .leaf v => v
  | _ + 1, .branch hi lo => (E hi + E lo) / 2

/-- Unnormalized sum over all `2^n` leaves `∑_S c(S)`. -/
def sumTree : {n : Nat} → DyadicTree n → Q
  | 0, .leaf v => v
  | _ + 1, .branch a b => sumTree a + sumTree b

/-- Pointwise nonnegativity predicate. -/
def AllNonneg : {n : Nat} → DyadicTree n → Prop
  | 0, .leaf v => 0 ≤ v
  | _ + 1, .branch a b => AllNonneg a ∧ AllNonneg b

/-- Pointwise inequality `f ≤ g`. -/
def PtLe : {n : Nat} → DyadicTree n → DyadicTree n → Prop
  | 0, .leaf a, .leaf b => a ≤ b
  | _ + 1, .branch a1 a2, .branch b1 b2 => PtLe a1 b1 ∧ PtLe a2 b2

/-! ## Basic Tree Algebra Lemmas -/

theorem add_comm : {n : Nat} → (f g : DyadicTree n) → add f g = add g f
  | 0, .leaf a, .leaf b => by simp [add, Q.add_comm]
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp [add, add_comm a1 b1, add_comm a2 b2]

theorem mul_comm : {n : Nat} → (f g : DyadicTree n) → mul f g = mul g f
  | 0, .leaf a, .leaf b => by simp [mul, Q.mul_comm]
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp [mul, mul_comm a1 b1, mul_comm a2 b2]

theorem mul_assoc : {n : Nat} → (f g h : DyadicTree n) → mul (mul f g) h = mul f (mul g h)
  | 0, .leaf a, .leaf b, .leaf c => by simp [mul, Q.mul_assoc]
  | _ + 1, .branch a1 a2, .branch b1 b2, .branch c1 c2 => by
      simp [mul, mul_assoc a1 b1 c1, mul_assoc a2 b2 c2]

theorem mul_add : {n : Nat} → (f g h : DyadicTree n) → mul f (add g h) = add (mul f g) (mul f h)
  | 0, .leaf a, .leaf b, .leaf c => by simp [mul, add, Q.mul_add]
  | _ + 1, .branch a1 a2, .branch b1 b2, .branch c1 c2 => by
      simp [mul, add, mul_add a1 b1 c1, mul_add a2 b2 c2]

theorem add_mul : {n : Nat} → (f g h : DyadicTree n) → mul (add f g) h = add (mul f h) (mul g h)
  | 0, .leaf a, .leaf b, .leaf c => by simp [mul, add, Q.add_mul]
  | _ + 1, .branch a1 a2, .branch b1 b2, .branch c1 c2 => by
      simp [mul, add, add_mul a1 b1 c1, add_mul a2 b2 c2]

theorem smul_add (c : Q) : {n : Nat} → (f g : DyadicTree n) →
    smul c (add f g) = add (smul c f) (smul c g)
  | 0, .leaf a, .leaf b => by simp [smul, add, Q.mul_add]
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp [smul, add, smul_add c a1 b1, smul_add c a2 b2]

theorem smul_sub (c : Q) : {n : Nat} → (f g : DyadicTree n) →
    smul c (sub f g) = sub (smul c f) (smul c g)
  | 0, .leaf a, .leaf b => by simp [smul, sub, rat_mul_sub]
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp [smul, sub, smul_sub c a1 b1, smul_sub c a2 b2]

theorem smul_smul (c d : Q) : {n : Nat} → (f : DyadicTree n) →
    smul c (smul d f) = smul (c * d) f
  | 0, .leaf a => by simp [smul, Q.mul_assoc]
  | _ + 1, .branch a1 a2 => by
      simp [smul, smul_smul c d a1, smul_smul c d a2]

theorem smul_one : {n : Nat} → (f : DyadicTree n) → smul 1 f = f
  | 0, .leaf a => by simp [smul, Q.one_mul]
  | _ + 1, .branch a1 a2 => by simp [smul, smul_one a1, smul_one a2]

theorem smul_mul_left (c : Q) : {n : Nat} → (f g : DyadicTree n) →
    mul (smul c f) g = smul c (mul f g)
  | 0, .leaf a, .leaf b => by simp [smul, mul, Q.mul_assoc]
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp [smul, mul, smul_mul_left c a1 b1, smul_mul_left c a2 b2]

theorem smul_mul_right (c : Q) : {n : Nat} → (f g : DyadicTree n) →
    mul f (smul c g) = smul c (mul f g)
  | 0, .leaf a, .leaf b => by
      simp [smul, mul]
      rw [← Q.mul_assoc, Q.mul_comm a c, Q.mul_assoc]
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp [smul, mul, smul_mul_right c a1 b1, smul_mul_right c a2 b2]

theorem add_half_sub_half : {n : Nat} → (hi lo : DyadicTree n) →
    add (half (add hi lo)) (half (sub hi lo)) = hi
  | 0, .leaf a, .leaf b => by
      simp only [half, smul, add, sub, leaf.injEq]
      rw [← Q.mul_add]
      have h : (a + b) + (a - b) = a + a := by
        rw [Q.sub_eq_add_neg, Q.add_assoc a b, ← Q.add_assoc b a,
            Q.add_comm b a, Q.add_assoc a b, Q.add_neg_cancel, Q.add_zero]
      rw [h, ← rat_div_two_eq_mul_half, rat_add_div, rat_half_add_half]
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp [half, smul, add, sub]
      exact ⟨add_half_sub_half a1 b1, add_half_sub_half a2 b2⟩

theorem sub_half_sub_half : {n : Nat} → (hi lo : DyadicTree n) →
    sub (half (add hi lo)) (half (sub hi lo)) = lo
  | 0, .leaf a, .leaf b => by
      simp only [half, smul, add, sub, leaf.injEq]
      rw [← rat_mul_sub]
      have h : (a + b) - (a - b) = b + b := by
        rw [Q.sub_eq_add_neg (a + b), Q.sub_eq_add_neg a b, Q.neg_add, Q.neg_neg,
            Q.add_comm a b, Q.add_assoc b a, ← Q.add_assoc a (-a),
            Q.add_neg_cancel, Q.zero_add]
      rw [h, ← rat_div_two_eq_mul_half, rat_add_div, rat_half_add_half]
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp [half, smul, add, sub]
      exact ⟨sub_half_sub_half a1 b1, sub_half_sub_half a2 b2⟩

theorem half_add_add_sub : {n : Nat} → (g h : DyadicTree n) →
    half (add (add g h) (sub g h)) = g
  | 0, .leaf a, .leaf b => by
      simp only [half, smul, add, sub, leaf.injEq]
      have h : (a + b) + (a - b) = a + a := by
        rw [Q.sub_eq_add_neg, Q.add_assoc a b, ← Q.add_assoc b a,
            Q.add_comm b a, Q.add_assoc a b, Q.add_neg_cancel, Q.add_zero]
      rw [h, ← rat_div_two_eq_mul_half, rat_add_div, rat_half_add_half]
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp [half, smul, add, sub]
      exact ⟨half_add_add_sub a1 b1, half_add_add_sub a2 b2⟩

theorem half_sub_add_sub : {n : Nat} → (g h : DyadicTree n) →
    half (sub (add g h) (sub g h)) = h
  | 0, .leaf a, .leaf b => by
      simp only [half, smul, add, sub, leaf.injEq]
      have h : (a + b) - (a - b) = b + b := by
        rw [Q.sub_eq_add_neg (a + b), Q.sub_eq_add_neg a b, Q.neg_add, Q.neg_neg,
            Q.add_comm a b, Q.add_assoc b a, ← Q.add_assoc a (-a),
            Q.add_neg_cancel, Q.zero_add]
      rw [h, ← rat_div_two_eq_mul_half, rat_add_div, rat_half_add_half]
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp [half, smul, add, sub]
      exact ⟨half_sub_add_sub a1 b1, half_sub_add_sub a2 b2⟩

theorem sq_smul (c : Q) : {n : Nat} → (f : DyadicTree n) →
    sq (smul c f) = smul (c * c) (sq f)
  | 0, .leaf a => by
      simp only [sq, mul, smul, leaf.injEq]
      rw [Q.mul_assoc, Q.mul_comm a (c * a), Q.mul_assoc c, ← Q.mul_assoc c c]
  | _ + 1, .branch a1 a2 => by
      simp [sq, mul, smul]
      exact ⟨sq_smul c a1, sq_smul c a2⟩

theorem ext_evalPt : {n : Nat} → {f g : DyadicTree n} →
    (∀ x : CubePt n, evalPt f x = evalPt g x) → f = g
  | 0, .leaf a, .leaf b, h => by
      have := h .nil
      simp [evalPt] at this
      rw [this]
  | _ + 1, .branch a1 a2, .branch b1 b2, h => by
      have h1 : a1 = b1 := ext_evalPt (fun x => by simpa [evalPt] using h (.cons true x))
      have h2 : a2 = b2 := ext_evalPt (fun x => by simpa [evalPt] using h (.cons false x))
      rw [h1, h2]

theorem ext_evalSub : {n : Nat} → {f g : DyadicTree n} →
    (∀ S : CubePt n, evalSub f S = evalSub g S) → f = g
  | 0, .leaf a, .leaf b, h => by
      have := h .nil
      simp [evalSub] at this
      rw [this]
  | _ + 1, .branch a1 a2, .branch b1 b2, h => by
      have h1 : a1 = b1 := ext_evalSub (fun S => by simpa [evalSub] using h (.cons false S))
      have h2 : a2 = b2 := ext_evalSub (fun S => by simpa [evalSub] using h (.cons true S))
      rw [h1, h2]

theorem evalPt_const : {n : Nat} → (c : Q) → (x : CubePt n) → evalPt (const n c) x = c
  | 0, _, .nil => rfl
  | _ + 1, c, .cons b rest => by
      cases b <;> simp [const, evalPt, evalPt_const c rest]

theorem evalPt_add : {n : Nat} → (f g : DyadicTree n) → (x : CubePt n) →
    evalPt (add f g) x = evalPt f x + evalPt g x
  | 0, .leaf _, .leaf _, .nil => rfl
  | _ + 1, .branch a1 a2, .branch b1 b2, .cons b rest => by
      cases b <;> simp [add, evalPt, evalPt_add]

theorem evalPt_sub : {n : Nat} → (f g : DyadicTree n) → (x : CubePt n) →
    evalPt (sub f g) x = evalPt f x - evalPt g x
  | 0, .leaf _, .leaf _, .nil => rfl
  | _ + 1, .branch a1 a2, .branch b1 b2, .cons b rest => by
      cases b <;> simp [sub, evalPt, evalPt_sub]

theorem evalPt_mul : {n : Nat} → (f g : DyadicTree n) → (x : CubePt n) →
    evalPt (mul f g) x = evalPt f x * evalPt g x
  | 0, .leaf _, .leaf _, .nil => rfl
  | _ + 1, .branch a1 a2, .branch b1 b2, .cons b rest => by
      cases b <;> simp [mul, evalPt, evalPt_mul]

theorem evalSub_sq : {n : Nat} → (f : DyadicTree n) → (S : CubePt n) →
    evalSub (sq f) S = evalSub f S * evalSub f S
  | 0, .leaf _, .nil => rfl
  | _ + 1, .branch a1 a2, .cons b rest => by
      cases b
      · exact evalSub_sq a1 rest
      · exact evalSub_sq a2 rest

/-! ## Expectation & Sum Properties -/

theorem E_const : {n : Nat} → (c : Q) → E (const n c) = c
  | 0, _ => rfl
  | n + 1, c => by
      simp only [const, E, E_const c]
      rw [rat_add_div, rat_half_add_half]

theorem E_add : {n : Nat} → (f g : DyadicTree n) → E (add f g) = E f + E g
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp only [add, E, E_add a1 b1, E_add a2 b2]
      rw [rat_add_div, rat_add_div, rat_add_div, rat_add_div, rat_add_div]
      ac_rfl

theorem E_sub : {n : Nat} → (f g : DyadicTree n) → E (sub f g) = E f - E g
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp only [sub, E, E_sub a1 b1, E_sub a2 b2]
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          rat_add_div, rat_add_div, rat_add_div, rat_add_div, rat_add_div,
          Q.neg_add, rat_neg_div, rat_neg_div]
      ac_rfl

theorem E_neg : {n : Nat} → (f : DyadicTree n) → E (neg f) = -E f
  | 0, .leaf _ => rfl
  | _ + 1, .branch a1 a2 => by
      simp only [neg, E, E_neg a1, E_neg a2]
      rw [← Q.neg_add, rat_neg_div]

theorem E_smul (c : Q) : {n : Nat} → (f : DyadicTree n) → E (smul c f) = c * E f
  | 0, .leaf _ => rfl
  | _ + 1, .branch a1 a2 => by
      simp only [smul, E, E_smul c a1, E_smul c a2]
      rw [← Q.mul_add, Q.div_def, Q.div_def, Q.mul_assoc]

theorem E_half {n : Nat} (f : DyadicTree n) : E (half f) = E f / 2 := by
  rw [half, E_smul, ← rat_div_two_eq_mul_half]

theorem E_nonneg : {n : Nat} → {f : DyadicTree n} → AllNonneg f → 0 ≤ E f
  | 0, .leaf _, h => h
  | _ + 1, .branch _ _, h =>
      rat_div_nonneg (rat_add_nonneg (E_nonneg h.1) (E_nonneg h.2)) (by rat_decide)

theorem sq_allNonneg : {n : Nat} → (f : DyadicTree n) → AllNonneg (sq f)
  | 0, .leaf v => rat_sq_nonneg v
  | _ + 1, .branch a b => ⟨sq_allNonneg a, sq_allNonneg b⟩

theorem E_sq_nonneg {n : Nat} (f : DyadicTree n) : 0 ≤ E (sq f) :=
  E_nonneg (sq_allNonneg f)

theorem E_pow4_nonneg {n : Nat} (f : DyadicTree n) : 0 ≤ E (pow4 f) :=
  E_sq_nonneg (sq f)

theorem E_mono : {n : Nat} → {f g : DyadicTree n} → PtLe f g → E f ≤ E g
  | 0, .leaf _, .leaf _, h => h
  | _ + 1, .branch _ _, .branch _ _, h =>
      rat_div_le_div_of_pos (rat_add_le_add (E_mono h.1) (E_mono h.2)) (by rat_decide)

theorem sumTree_nonneg : {n : Nat} → {c : DyadicTree n} → AllNonneg c → 0 ≤ sumTree c
  | 0, .leaf _, h => h
  | _ + 1, .branch _ _, h => rat_add_nonneg (sumTree_nonneg h.1) (sumTree_nonneg h.2)

theorem sumTree_add : {n : Nat} → (a b : DyadicTree n) →
    sumTree (add a b) = sumTree a + sumTree b
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .branch a1 a2, .branch b1 b2 => by
      simp only [add, sumTree, sumTree_add a1 b1, sumTree_add a2 b2]
      rw [Q.add_assoc (sumTree a1), ← Q.add_assoc (sumTree b1),
          Q.add_comm (sumTree b1) (sumTree a2), Q.add_assoc (sumTree a2),
          ← Q.add_assoc (sumTree a1)]

theorem sumTree_smul (k : Q) : {n : Nat} → (a : DyadicTree n) →
    sumTree (smul k a) = k * sumTree a
  | 0, .leaf _ => rfl
  | _ + 1, .branch a1 a2 => by
      simp only [smul, sumTree, sumTree_smul k a1, sumTree_smul k a2, ← Q.mul_add]

theorem E_sq_eq_zero_iff : {n : Nat} → (f : DyadicTree n) → (E (sq f) = 0 ↔ f = zero n)
  | 0, .leaf v => by
      constructor
      · intro h
        have hv : v = 0 := (rat_sq_eq_zero_iff v).mp h
        rw [hv]; rfl
      · intro h
        cases h
        exact Q.mul_zero 0
  | n + 1, .branch a b => by
      constructor
      · intro h
        have hsum : E (sq a) + E (sq b) = 0 := by
          have h2 : (2 : Q) ≠ 0 := by rat_decide
          have hmul : ((E (sq a) + E (sq b)) / 2) * 2 = 0 * 2 := congrArg (· * 2) h
          rwa [Q.div_mul_cancel h2, Q.zero_mul] at hmul
        obtain ⟨ha0, hb0⟩ := rat_add_eq_zero_of_nonneg (E_sq_nonneg a) (E_sq_nonneg b) hsum
        have ha := (E_sq_eq_zero_iff a).mp ha0
        have hb := (E_sq_eq_zero_iff b).mp hb0
        rw [ha, hb]; rfl
      · intro h
        cases h
        have ha : E (sq (zero n)) = 0 := (E_sq_eq_zero_iff (zero n)).mpr rfl
        change (E (sq (zero n)) + E (sq (zero n))) / 2 = 0
        rw [ha]
        rat_decide

theorem mul_zero_right : {n : Nat} → (f : DyadicTree n) → mul f (zero n) = zero n
  | 0, .leaf v => by simp [mul, zero, const, Q.mul_zero]
  | n + 1, .branch a b => by
      simp [mul, zero, const]
      exact ⟨mul_zero_right a, mul_zero_right b⟩

/-- Exact rational Cauchy-Schwarz inequality on `{-1, +1}^n` for all `n : Nat`:
    `(E[f * g])^2 ≤ E[f^2] * E[g^2]`. -/
theorem cauchy_schwarz {n : Nat} (f g : DyadicTree n) :
    E (mul f g) * E (mul f g) ≤ E (sq f) * E (sq g) := by
  let a := E (sq f)
  let b := E (mul f g)
  let c := E (sq g)
  change b * b ≤ a * c
  rcases Decidable.em (c = 0) with hc | hc
  · have hg : g = zero n := (E_sq_eq_zero_iff g).mp hc
    have hfg : mul f g = zero n := by rw [hg, mul_zero_right]
    have hb : b = 0 := by
      change E (mul f g) = 0
      rw [hfg, zero, E_const]
    rw [hb, hc, Q.mul_zero, Q.mul_zero]
    exact Q.le_refl
  · have hc_pos : 0 < c := Q.lt_of_le_of_ne (E_sq_nonneg g) (Ne.symm hc)
    have hquad : 0 ≤ E (sq (sub (smul c f) (smul b g))) := E_sq_nonneg _
    have hexpand : ∀ {m : Nat} (x y : DyadicTree m),
        E (sq (sub x y)) = E (sq x) - 2 * E (mul x y) + E (sq y) := by
      intro m x y
      have htree : sq (sub x y) = add (sub (sq x) (smul 2 (mul x y))) (sq y) := by
        apply ext_evalPt
        intro p
        have hsmul : ∀ {k : Nat} (r : Q) (t : DyadicTree k) (q : CubePt k),
            evalPt (smul r t) q = r * evalPt t q := by
          intro k r t q
          induction k with
          | zero => cases t; cases q; rfl
          | succ k ih =>
            cases t with
            | branch t1 t2 =>
              cases q with
              | cons bit rest =>
                cases bit <;> simp [smul, evalPt, ih]
        simp only [sq, evalPt_add, evalPt_sub, evalPt_mul, hsmul]
        let u := evalPt x p
        let v := evalPt y p
        change (u - v) * (u - v) = u * u - 2 * (u * v) + v * v
        have h11 : (1 : Q) + 1 = 2 := by rat_decide
        rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, Q.mul_comm v u,
            ← h11, Q.add_mul, Q.one_mul]
        rw [Q.sub_eq_add_neg (u * u), Q.sub_eq_add_neg (u * v), Q.sub_eq_add_neg,
            Q.sub_eq_add_neg (u * u), Q.neg_add, Q.neg_neg, Q.neg_add]
        ac_rfl
      rw [htree, E_add, E_sub, E_smul]
    rw [hexpand, sq_smul, sq_smul, smul_mul_left, smul_mul_right, smul_smul,
        E_smul, E_smul, E_smul] at hquad
    change 0 ≤ c * c * a - 2 * (c * b * b) + b * b * c at hquad
    have hfactor : (c * c) * a - 2 * ((c * b) * b) + (b * b) * c = c * (a * c - b * b) := by
      have h11 : (1 : Q) + 1 = 2 := by rat_decide
      have t1 : (c * c) * a = c * (a * c) := by ac_rfl
      have t2 : (c * b) * b = c * (b * b) := Q.mul_assoc c b b
      have t3 : (b * b) * c = c * (b * b) := Q.mul_comm (b * b) c
      rw [t1, t2, t3, ← h11, Q.add_mul, Q.one_mul, rat_mul_sub]
      rw [Q.sub_eq_add_neg, Q.neg_add, Q.add_assoc (c * (a * c)),
          Q.add_assoc (-(c * (b * b))), Q.neg_add_cancel, Q.add_zero,
          ← Q.sub_eq_add_neg]
    rw [hfactor] at hquad
    have hdiff : 0 ≤ a * c - b * b := by
      rcases Decidable.em (0 ≤ a * c - b * b) with h | h
      · exact h
      · have hlt : a * c - b * b < 0 := Q.not_le.mp h
        have hneg : c * (a * c - b * b) < 0 := Q.mul_neg_of_pos_of_neg hc_pos hlt
        exact False.elim ((Q.not_le.mpr hneg) hquad)
    have hfin := (Q.add_le_add_right (c := b * b)).mpr hdiff
    rwa [Q.zero_add, Q.sub_add_cancel] at hfin

/-! ## Exact Walsh-Fourier Transform, Inversion, Plancherel & Parseval -/

/-- Exact Walsh-Hadamard / Fourier transform on `DyadicTree n`.
    In `fourier (branch hi lo) = branch f_out f_in`, `f_out` holds coefficients
    not containing the top coordinate and `f_in` holds coefficients containing it. -/
def fourier : {n : Nat} → DyadicTree n → DyadicTree n
  | 0, .leaf v => .leaf v
  | _ + 1, .branch hi lo =>
      .branch (fourier (half (add hi lo))) (fourier (half (sub hi lo)))

/-- Inverse Walsh-Fourier transform reconstructing `f` from its Fourier spectrum. -/
def invFourier : {n : Nat} → DyadicTree n → DyadicTree n
  | 0, .leaf v => .leaf v
  | _ + 1, .branch outB inB =>
      .branch (add (invFourier outB) (invFourier inB))
              (sub (invFourier outB) (invFourier inB))

/-- Walsh character `χ_S(x) = ∏_{i ∈ S} x_i ∈ {-1, +1}`. -/
def chi : {n : Nat} → CubePt n → DyadicTree n
  | 0, .nil => .leaf 1
  | _ + 1, .cons false S => .branch (chi S) (chi S)
  | _ + 1, .cons true S => .branch (chi S) (neg (chi S))

theorem invFourier_fourier : {n : Nat} → (f : DyadicTree n) → invFourier (fourier f) = f
  | 0, .leaf _ => rfl
  | _ + 1, .branch hi lo => by
      simp only [fourier, invFourier, invFourier_fourier]
      rw [add_half_sub_half, sub_half_sub_half]

theorem fourier_invFourier : {n : Nat} → (c : DyadicTree n) → fourier (invFourier c) = c
  | 0, .leaf _ => rfl
  | _ + 1, .branch outB inB => by
      simp only [invFourier, fourier]
      rw [half_add_add_sub, half_sub_add_sub, fourier_invFourier outB, fourier_invFourier inB]

/-- Every leaf `evalSub (fourier f) S` equals the classical Walsh-Fourier
    coefficient `f̂(S) = E[f · χ_S]`. -/
theorem fourier_coeff_eq_inner : {n : Nat} → (f : DyadicTree n) → (S : CubePt n) →
    evalSub (fourier f) S = E (mul f (chi S))
  | 0, .leaf v, .nil => by simp [fourier, evalSub, chi, mul, E, Q.mul_one]
  | _ + 1, .branch hi lo, .cons false S => by
      change evalSub (fourier (half (add hi lo))) S = (E (mul hi (chi S)) + E (mul lo (chi S))) / 2
      rw [fourier_coeff_eq_inner (half (add hi lo)) S]
      rw [half, smul_mul_left, add_mul, E_smul, E_add, ← rat_div_two_eq_mul_half]
  | _ + 1, .branch hi lo, .cons true S => by
      change evalSub (fourier (half (sub hi lo))) S = (E (mul hi (chi S)) + E (mul lo (neg (chi S)))) / 2
      rw [fourier_coeff_eq_inner (half (sub hi lo)) S]
      have hneg : ∀ {m : Nat} (u v : DyadicTree m), mul u (neg v) = neg (mul u v) := by
        intro m u v
        induction m with
        | zero => cases u; cases v; simp [mul, neg, Q.mul_neg]
        | succ m ih => cases u; cases v; simp [mul, neg, ih]
      have hsub : ∀ {m : Nat} (u v w : DyadicTree m),
          mul (sub u v) w = sub (mul u w) (mul v w) := by
        intro m u v w
        induction m with
        | zero => cases u; cases v; cases w; simp [mul, sub, rat_sub_mul]
        | succ m ih => cases u; cases v; cases w; simp [mul, sub, ih]
      rw [half, smul_mul_left, hsub, E_smul, E_sub, hneg, E_neg,
          ← Q.sub_eq_add_neg, ← rat_div_two_eq_mul_half]

/-- **Theorem 1a (Plancherel's Theorem for all `n : Nat`)**:
    `E[f · g] = ∑_S f̂(S) ĝ(S)`. -/
theorem plancherel_all_n : {n : Nat} → (f g : DyadicTree n) →
    E (mul f g) = sumTree (mul (fourier f) (fourier g))
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .branch f1 f2, .branch g1 g2 => by
      simp only [mul, E, fourier, sumTree]
      rw [← plancherel_all_n (half (add f1 f2)) (half (add g1 g2)),
          ← plancherel_all_n (half (sub f1 f2)) (half (sub g1 g2))]
      -- Show (E[f1 g1] + E[f2 g2]) / 2 = E[((f1+f2)/2)((g1+g2)/2)] + E[((f1-f2)/2)((g1-g2)/2)]
      have htree :
          add (mul (half (add f1 f2)) (half (add g1 g2)))
              (mul (half (sub f1 f2)) (half (sub g1 g2)))
          = half (add (mul f1 g1) (mul f2 g2)) := by
        apply ext_evalPt
        intro x
        have hhalf : ∀ {k : Nat} (t : DyadicTree k) (p : CubePt k),
            evalPt (half t) p = evalPt t p / 2 := by
          intro k t p
          induction k with
          | zero => cases t; cases p; simp [half, smul, evalPt, ← rat_div_two_eq_mul_half]
          | succ k ih =>
            cases t; cases p with
            | cons b r => cases b <;> simp [half, smul, evalPt] <;> exact ih _ _
        simp only [evalPt_add, evalPt_mul, evalPt_sub, hhalf]
        exact (rat_half_mul_pair_eq (evalPt f1 x) (evalPt f2 x)
                (evalPt g1 x) (evalPt g2 x)).symm
      have hE := congrArg E htree
      rw [E_add, E_half, E_add] at hE
      exact hE.symm

/-- **Theorem 1b (Parseval's Identity for all `n : Nat`)**:
    `E[f^2] = ∑_S f̂(S)^2`. -/
theorem parseval_all_n {n : Nat} (f : DyadicTree n) :
    E (sq f) = sumTree (sq (fourier f)) :=
  plancherel_all_n f f

/-! ## Fourier Degree Weights, Total Influence, Variance, and Hypercube Poincare -/

/-- Sum of leaves at Hamming weight `k`: `∑_{|S| = k} c(S)`. -/
def levelSum : (k : Nat) → {n : Nat} → DyadicTree n → Q
  | k, 0, .leaf v => if k = 0 then v else 0
  | 0, _ + 1, .branch a _ => levelSum 0 a
  | k + 1, _ + 1, .branch a b => levelSum (k + 1) a + levelSum k b

/-- Fourier weight at degree `k`: `W_k(f) = ∑_{|S| = k} f̂(S)^2`. -/
def fourierWeight {n : Nat} (f : DyadicTree n) (k : Nat) : Q :=
  levelSum k (sq (fourier f))

/-- Empty-subset leaf `c(∅)`. -/
def leafZero : {n : Nat} → DyadicTree n → Q
  | 0, .leaf v => v
  | _ + 1, .branch a _ => leafZero a

theorem levelSum_zero_eq_leafZero : {n : Nat} → (c : DyadicTree n) →
    levelSum 0 c = leafZero c
  | 0, .leaf _ => rfl
  | _ + 1, .branch a _ => levelSum_zero_eq_leafZero a

theorem leafZero_fourier : {n : Nat} → (f : DyadicTree n) →
    leafZero (fourier f) = E f
  | 0, .leaf _ => rfl
  | _ + 1, .branch hi lo => by
      simp only [fourier, leafZero, leafZero_fourier, E_half, E_add, E]

theorem leafZero_sq : {n : Nat} → (c : DyadicTree n) →
    leafZero (sq c) = leafZero c * leafZero c
  | 0, .leaf _ => rfl
  | _ + 1, .branch a _ => leafZero_sq a

theorem fourierWeight_zero {n : Nat} (f : DyadicTree n) :
    fourierWeight f 0 = E f * E f := by
  rw [fourierWeight, levelSum_zero_eq_leafZero, leafZero_sq, leafZero_fourier]

/-- Degree-weighted sum `∑_S |S| c(S)`. -/
def degWeightedSum : {n : Nat} → DyadicTree n → Q
  | 0, .leaf _ => 0
  | _ + 1, .branch a b => degWeightedSum a + degWeightedSum b + sumTree b

/-- Total influence `I[f] = ∑_{i=1}^n E[(D_i f)^2]`, where
    `D_i f(x) = (f(x^{(i↦+1)}) - f(x^{(i↦-1)})) / 2`. -/
def totalInfluence : {n : Nat} → DyadicTree n → Q
  | 0, .leaf _ => 0
  | _ + 1, .branch hi lo =>
      (totalInfluence hi + totalInfluence lo) / 2 + E (sq (half (sub hi lo)))

theorem E_sq_add_sub_half {n : Nat} (g h : DyadicTree n) :
    (E (sq (add g h)) + E (sq (sub g h))) / 2 = E (sq g) + E (sq h) := by
  have htree : half (add (sq (add g h)) (sq (sub g h))) = add (sq g) (sq h) := by
    apply ext_evalPt
    intro x
    have hhalf : ∀ {k : Nat} (t : DyadicTree k) (p : CubePt k),
        evalPt (half t) p = evalPt t p / 2 := by
      intro k t p
      induction k with
      | zero => cases t; cases p; simp [half, smul, evalPt, ← rat_div_two_eq_mul_half]
      | succ k ih =>
        cases t; cases p with
        | cons b r => cases b <;> simp [half, smul, evalPt] <;> exact ih _ _
    simp only [hhalf, evalPt_add, evalPt_sub, sq, evalPt_mul]
    exact rat_half_add_sq_eq (evalPt g x) (evalPt h x)
  have hE := congrArg E htree
  rw [E_half, E_add, E_add] at hE
  exact hE

private theorem totalInfluence_add_sub : {n : Nat} → (g h : DyadicTree n) →
    (totalInfluence (add g h) + totalInfluence (sub g h)) / 2 =
      totalInfluence g + totalInfluence h
  | 0, .leaf _, .leaf _ => by change ((0 : Q) + 0) / 2 = 0 + 0; rat_decide
  | _ + 1, .branch g1 g2, .branch h1 h2 => by
      simp only [add, sub, totalInfluence]
      have ih1 := totalInfluence_add_sub g1 h1
      have ih2 := totalInfluence_add_sub g2 h2
      have hcomm1 : sub (add g1 h1) (add g2 h2) = add (sub g1 g2) (sub h1 h2) := by
        apply ext_evalPt; intro x
        simp only [evalPt_add, evalPt_sub]
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
        ac_rfl
      have hcomm2 : sub (sub g1 h1) (sub g2 h2) = sub (sub g1 g2) (sub h1 h2) := by
        apply ext_evalPt; intro x
        simp only [evalPt_sub]
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            Q.neg_add, Q.neg_neg, Q.neg_add, Q.neg_neg]
        ac_rfl
      have hh1 : half (sub (add g1 h1) (add g2 h2)) =
          add (half (sub g1 g2)) (half (sub h1 h2)) := by
        rw [hcomm1, half, smul_add]; rfl
      have hh2 : half (sub (sub g1 h1) (sub g2 h2)) =
          sub (half (sub g1 g2)) (half (sub h1 h2)) := by
        rw [hcomm2, half, smul_sub]; rfl
      rw [hh1, hh2]
      have hsq := E_sq_add_sub_half (half (sub g1 g2)) (half (sub h1 h2))
      have hrearr : ∀ a b c d : Q, ((a + b) + (c + d)) / 2 = (a + c) / 2 + (b + d) / 2 := by
        intro a b c d
        have h1 : (a + b) + (c + d) = (a + c) + (b + d) := by ac_rfl
        rw [h1, rat_add_div]
      rw [hrearr, hsq]
      have hrearr2 : ∀ a b c d : Q,
          ((a + b) / 2 + (c + d) / 2) / 2 = ((a + c) / 2 + (b + d) / 2) / 2 := by
        intro a b c d
        rw [← rat_add_div, ← rat_add_div]
        have h1 : (a + b) + (c + d) = (a + c) + (b + d) := by ac_rfl
        rw [h1]
      rw [hrearr2, ih1, ih2]
      have hswap : ∀ p q r s : Q, (p + q) / 2 + (r + s) = (p / 2 + r) + (q / 2 + s) := by
        intro p q r s
        rw [rat_add_div]; ac_rfl
      have hgrp : totalInfluence g1 + totalInfluence h1 + (totalInfluence g2 + totalInfluence h2)
          = (totalInfluence g1 + totalInfluence g2) + (totalInfluence h1 + totalInfluence h2) := by
        ac_rfl
      rw [hgrp, hswap]

/-- **Theorem 1c (Total Influence = Fourier Degree Expectation for all `n : Nat`)**:
    `I[f] = ∑_S |S| f̂(S)^2`. -/
theorem total_influence_eq_fourier_degree : {n : Nat} → (f : DyadicTree n) →
    totalInfluence f = degWeightedSum (sq (fourier f))
  | 0, .leaf _ => rfl
  | _ + 1, .branch hi lo => by
      let g := half (add hi lo)
      let h := half (sub hi lo)
      have hhi : hi = add g h := (add_half_sub_half hi lo).symm
      have hlo : lo = sub g h := (sub_half_sub_half hi lo).symm
      have hsplit : (totalInfluence hi + totalInfluence lo) / 2 =
          totalInfluence g + totalInfluence h := by
        have h0 := totalInfluence_add_sub g h
        rwa [← hhi, ← hlo] at h0
      change (totalInfluence hi + totalInfluence lo) / 2 + E (sq h) =
        degWeightedSum (sq (fourier g)) + degWeightedSum (sq (fourier h)) +
          sumTree (sq (fourier h))
      rw [hsplit, total_influence_eq_fourier_degree g, total_influence_eq_fourier_degree h,
          parseval_all_n h]

/-- Variance `Var[f] = E[f^2] - (E[f])^2`. -/
def variance {n : Nat} (f : DyadicTree n) : Q :=
  E (sq f) - E f * E f

/-- Excess Fourier degree weight `∑_{|S| ≥ 2} (|S| - 1) c(S)`. -/
def poincareGap : {n : Nat} → DyadicTree n → Q
  | 0, .leaf _ => 0
  | _ + 1, .branch a b => poincareGap a + degWeightedSum b

theorem degWeightedSum_nonneg : {n : Nat} → {c : DyadicTree n} →
    AllNonneg c → 0 ≤ degWeightedSum c
  | 0, .leaf _, _ => Q.le_refl
  | _ + 1, .branch _ _, h =>
      rat_add_nonneg (rat_add_nonneg (degWeightedSum_nonneg h.1) (degWeightedSum_nonneg h.2))
                     (sumTree_nonneg h.2)

theorem poincareGap_nonneg : {n : Nat} → {c : DyadicTree n} →
    AllNonneg c → 0 ≤ poincareGap c
  | 0, .leaf _, _ => Q.le_refl
  | _ + 1, .branch _ _, h =>
      rat_add_nonneg (poincareGap_nonneg h.1) (degWeightedSum_nonneg h.2)

theorem degWeightedSum_eq_sum_sub_leafZero_add_gap : {n : Nat} → (c : DyadicTree n) →
    degWeightedSum c = (sumTree c - leafZero c) + poincareGap c
  | 0, .leaf v => by
      simp [degWeightedSum, sumTree, leafZero, poincareGap, Q.sub_self, Q.zero_add]
  | _ + 1, .branch a b => by
      simp only [degWeightedSum, sumTree, leafZero, poincareGap]
      rw [degWeightedSum_eq_sum_sub_leafZero_add_gap a]
      -- ((sumTree a - leafZero a) + poincareGap a) + degWeightedSum b + sumTree b
      -- = (sumTree a + sumTree b - leafZero a) + (poincareGap a + degWeightedSum b)
      have hsub : sumTree a + sumTree b - leafZero a = (sumTree a - leafZero a) + sumTree b := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc (sumTree a),
            Q.add_comm (sumTree b) (-leafZero a), ← Q.add_assoc]
      rw [hsub]
      rw [Q.add_assoc (sumTree a - leafZero a) (poincareGap a),
          Q.add_assoc (sumTree a - leafZero a),
          Q.add_comm (poincareGap a + degWeightedSum b) (sumTree b),
          ← Q.add_assoc (sumTree a - leafZero a)]

theorem totalInfluence_eq_variance_add_poincareGap {n : Nat} (f : DyadicTree n) :
    totalInfluence f = variance f + poincareGap (sq (fourier f)) := by
  rw [total_influence_eq_fourier_degree, degWeightedSum_eq_sum_sub_leafZero_add_gap]
  rw [← parseval_all_n f, leafZero_sq, leafZero_fourier, variance]

/-- **Theorem 1d (Hypercube Poincare Inequality for all `n : Nat`)**:
    `Var[f] ≤ I[f]`. -/
theorem hypercube_poincare_all_n {n : Nat} (f : DyadicTree n) :
    variance f ≤ totalInfluence f := by
  rw [totalInfluence_eq_variance_add_poincareGap]
  have hgap : 0 ≤ poincareGap (sq (fourier f)) := poincareGap_nonneg (sq_allNonneg _)
  have h := (Q.add_le_add_left (c := variance f)).mpr hgap
  rwa [Q.add_zero] at h

/-- Degree bound predicate: `deg(f) ≤ d` iff `f̂(S) = 0` for every `S` with `|S| > d`. -/
def DegLe (d : Nat) {n : Nat} (f : DyadicTree n) : Prop :=
  ∀ S : CubePt n, d < S.weight → evalSub (fourier f) S = 0

private theorem sumTree_eq_zero_iff_all_zero : {n : Nat} → {c : DyadicTree n} →
    AllNonneg c → (sumTree c = 0 ↔ ∀ S : CubePt n, evalSub c S = 0)
  | 0, .leaf v, _ => by
      constructor
      · intro h S; cases S; exact h
      · intro h; exact h .nil
  | _ + 1, .branch a b, hab => by
      have ha := hab.1; have hb := hab.2
      constructor
      · intro h S
        obtain ⟨h1, h2⟩ := rat_add_eq_zero_of_nonneg (sumTree_nonneg ha) (sumTree_nonneg hb) h
        cases S with
        | cons bit rest =>
          cases bit
          · exact (sumTree_eq_zero_iff_all_zero ha).mp h1 rest
          · exact (sumTree_eq_zero_iff_all_zero hb).mp h2 rest
      · intro h
        have h1 : sumTree a = 0 :=
          (sumTree_eq_zero_iff_all_zero ha).mpr (fun S => by simpa [evalSub] using h (.cons false S))
        have h2 : sumTree b = 0 :=
          (sumTree_eq_zero_iff_all_zero hb).mpr (fun S => by simpa [evalSub] using h (.cons true S))
        simp [sumTree, h1, h2, Q.add_zero]

private theorem degWeightedSum_eq_zero_iff : {n : Nat} → {c : DyadicTree n} →
    AllNonneg c → (degWeightedSum c = 0 ↔ ∀ S : CubePt n, 0 < S.weight → evalSub c S = 0)
  | 0, .leaf _, _ => by
      constructor
      · intro _ S hS; cases S; simp [CubePt.weight] at hS
      · intro _; rfl
  | _ + 1, .branch a b, hab => by
      have ha := hab.1; have hb := hab.2
      constructor
      · intro h S hS
        have h12_nn : 0 ≤ degWeightedSum a + degWeightedSum b :=
          rat_add_nonneg (degWeightedSum_nonneg ha) (degWeightedSum_nonneg hb)
        obtain ⟨h12, hsumB⟩ := rat_add_eq_zero_of_nonneg h12_nn (sumTree_nonneg hb) h
        obtain ⟨hdA, _⟩ :=
          rat_add_eq_zero_of_nonneg (degWeightedSum_nonneg ha) (degWeightedSum_nonneg hb) h12
        cases S with
        | cons bit rest =>
          cases bit
          · simp only [CubePt.weight, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hS
            exact (degWeightedSum_eq_zero_iff ha).mp hdA rest hS
          · exact (sumTree_eq_zero_iff_all_zero hb).mp hsumB rest
      · intro h
        have hdA : degWeightedSum a = 0 :=
          (degWeightedSum_eq_zero_iff ha).mpr fun S hS => by
            simpa [evalSub] using h (.cons false S) (by simpa [CubePt.weight] using hS)
        have hsumB : sumTree b = 0 :=
          (sumTree_eq_zero_iff_all_zero hb).mpr fun S => by
            simpa [evalSub] using h (.cons true S) (by simp [CubePt.weight]; omega)
        have hdB : degWeightedSum b = 0 :=
          (degWeightedSum_eq_zero_iff hb).mpr fun S _ =>
            (sumTree_eq_zero_iff_all_zero hb).mp hsumB S
        simp [degWeightedSum, hdA, hdB, hsumB, Q.add_zero]

private theorem poincareGap_eq_zero_iff : {n : Nat} → {c : DyadicTree n} →
    AllNonneg c → (poincareGap c = 0 ↔ ∀ S : CubePt n, 1 < S.weight → evalSub c S = 0)
  | 0, .leaf _, _ => by
      constructor
      · intro _ S hS; cases S; simp [CubePt.weight] at hS
      · intro _; rfl
  | _ + 1, .branch a b, hab => by
      have ha := hab.1; have hb := hab.2
      constructor
      · intro h S hS
        obtain ⟨hgapA, hdB⟩ :=
          rat_add_eq_zero_of_nonneg (poincareGap_nonneg ha) (degWeightedSum_nonneg hb) h
        cases S with
        | cons bit rest =>
          cases bit
          · simp only [CubePt.weight, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hS
            exact (poincareGap_eq_zero_iff ha).mp hgapA rest hS
          · simp only [CubePt.weight, ↓reduceIte] at hS
            have hpos : 0 < rest.weight := by omega
            exact (degWeightedSum_eq_zero_iff hb).mp hdB rest hpos
      · intro h
        have hgapA : poincareGap a = 0 :=
          (poincareGap_eq_zero_iff ha).mpr fun S hS => by
            simpa [evalSub] using h (.cons false S) (by simpa [CubePt.weight] using hS)
        have hdB : degWeightedSum b = 0 :=
          (degWeightedSum_eq_zero_iff hb).mpr fun S hS => by
            simpa [evalSub] using h (.cons true S) (by simp [CubePt.weight]; omega)
        simp [poincareGap, hgapA, hdB, Q.add_zero]

/-- **Theorem 1e (Hypercube Poincare Equality Characterization for all `n : Nat`)**:
    `Var[f] = I[f] ↔ deg(f) ≤ 1`. -/
theorem hypercube_poincare_eq_iff_deg_le_one {n : Nat} (f : DyadicTree n) :
    variance f = totalInfluence f ↔ DegLe 1 f := by
  rw [totalInfluence_eq_variance_add_poincareGap]
  have hiff0 : variance f = variance f + poincareGap (sq (fourier f)) ↔
      poincareGap (sq (fourier f)) = 0 := by
    constructor
    · intro h
      have h1 := congrArg (fun x => x - variance f) h
      simp only [Q.sub_self] at h1
      rw [Q.add_comm, Q.add_sub_cancel] at h1
      exact h1.symm
    · intro h; rw [h, Q.add_zero]
  rw [hiff0, poincareGap_eq_zero_iff (sq_allNonneg _)]
  constructor
  · intro h S hS
    have hsq := h S hS
    rw [evalSub_sq] at hsq
    exact (rat_sq_eq_zero_iff _).mp hsq
  · intro h S hS
    rw [evalSub_sq, h S hS, Q.mul_zero]

/-! ## Noise Operator `T_ρ` and Noise Stability `Stab_ρ` -/

/-- Exact Bonami-Beckner noise operator `T_ρ` on `DyadicTree n` for any `ρ : Q`. -/
def noiseOp (ρ : Q) : {n : Nat} → DyadicTree n → DyadicTree n
  | 0, .leaf v => .leaf v
  | _ + 1, .branch hi lo =>
      let g := noiseOp ρ (half (add hi lo))
      let h := noiseOp ρ (half (sub hi lo))
      .branch (add g (smul ρ h)) (sub g (smul ρ h))

/-- Fourier-side diagonal multiplier: multiplies leaf `S` by `ρ^{|S|}`. -/
def degScale (ρ : Q) : {n : Nat} → DyadicTree n → DyadicTree n
  | 0, .leaf v => .leaf v
  | _ + 1, .branch a b => .branch (degScale ρ a) (smul ρ (degScale ρ b))

/-- Noise stability `Stab_ρ(f) = E[f · T_ρ f]`. -/
def stab (ρ : Q) {n : Nat} (f : DyadicTree n) : Q :=
  E (mul f (noiseOp ρ f))

/-- `ρ`-weighted Fourier sum `∑_S ρ^{|S|} c(S)`. -/
def rhoWeightedSum (ρ : Q) : {n : Nat} → DyadicTree n → Q
  | 0, .leaf v => v
  | _ + 1, .branch a b => rhoWeightedSum ρ a + ρ * rhoWeightedSum ρ b

theorem fourier_smul (c : Q) : {n : Nat} → (f : DyadicTree n) →
    fourier (smul c f) = smul c (fourier f)
  | 0, .leaf _ => rfl
  | _ + 1, .branch hi lo => by
      simp only [smul, fourier]
      have h1 : half (add (smul c hi) (smul c lo)) = smul c (half (add hi lo)) := by
        rw [half, half, ← smul_add, smul_smul, smul_smul, Q.mul_comm]
      have h2 : half (sub (smul c hi) (smul c lo)) = smul c (half (sub hi lo)) := by
        rw [half, half, ← smul_sub, smul_smul, smul_smul, Q.mul_comm]
      change DyadicTree.branch (fourier (half (add (smul c hi) (smul c lo))))
                               (fourier (half (sub (smul c hi) (smul c lo)))) =
             DyadicTree.branch (smul c (fourier (half (add hi lo))))
                               (smul c (fourier (half (sub hi lo))))
      rw [h1, h2, fourier_smul c, fourier_smul c]

/-- Fourier diagonalization of `T_ρ`: `widehat{T_ρ f}(S) = ρ^{|S|} f̂(S)`. -/
theorem fourier_noiseOp (ρ : Q) : {n : Nat} → (f : DyadicTree n) →
    fourier (noiseOp ρ f) = degScale ρ (fourier f)
  | 0, .leaf _ => rfl
  | _ + 1, .branch hi lo => by
      simp only [noiseOp, fourier, degScale]
      rw [half_add_add_sub, half_sub_add_sub, fourier_smul,
          fourier_noiseOp ρ, fourier_noiseOp ρ]

theorem degScale_smul (ρ c : Q) : {n : Nat} → (t : DyadicTree n) →
    degScale ρ (smul c t) = smul c (degScale ρ t)
  | 0, .leaf _ => rfl
  | _ + 1, .branch a b => by
      simp only [smul, degScale, degScale_smul ρ c]
      rw [smul_smul, smul_smul, Q.mul_comm ρ c]

theorem degScale_comp (ρ σ : Q) : {n : Nat} → (t : DyadicTree n) →
    degScale ρ (degScale σ t) = degScale (ρ * σ) t
  | 0, .leaf _ => rfl
  | _ + 1, .branch a b => by
      simp only [degScale, degScale_smul, smul_smul, degScale_comp ρ σ]

theorem degScale_one : {n : Nat} → (t : DyadicTree n) → degScale 1 t = t
  | 0, .leaf _ => rfl
  | _ + 1, .branch a b => by
      change DyadicTree.branch (degScale 1 a) (smul 1 (degScale 1 b)) = .branch a b
      rw [degScale_one a, degScale_one b, smul_one]

/-- Semigroup property `T_ρ (T_σ f) = T_{ρ σ} f` for all `ρ, σ : Q` and all `n : Nat`. -/
theorem noiseOp_comp (ρ σ : Q) {n : Nat} (f : DyadicTree n) :
    noiseOp ρ (noiseOp σ f) = noiseOp (ρ * σ) f := by
  have h : fourier (noiseOp ρ (noiseOp σ f)) = fourier (noiseOp (ρ * σ) f) := by
    rw [fourier_noiseOp, fourier_noiseOp, fourier_noiseOp, degScale_comp]
  have h2 := congrArg invFourier h
  rwa [invFourier_fourier, invFourier_fourier] at h2

theorem noiseOp_one {n : Nat} (f : DyadicTree n) : noiseOp 1 f = f := by
  have h : fourier (noiseOp 1 f) = fourier f := by
    rw [fourier_noiseOp, degScale_one]
  have h2 := congrArg invFourier h
  rwa [invFourier_fourier, invFourier_fourier] at h2

theorem noiseOp_add (ρ : Q) : {n : Nat} → (f g : DyadicTree n) →
    noiseOp ρ (add f g) = add (noiseOp ρ f) (noiseOp ρ g)
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .branch f1 f2, .branch g1 g2 => by
      have hf : fourier (noiseOp ρ (add (.branch f1 f2) (.branch g1 g2))) =
          fourier (add (noiseOp ρ (.branch f1 f2)) (noiseOp ρ (.branch g1 g2))) := by
        -- prove directly by fourier_add and degScale_add
        have fourier_add : ∀ {m : Nat} (u v : DyadicTree m),
            fourier (add u v) = add (fourier u) (fourier v) := by
          intro m u v
          induction m with
          | zero => cases u; cases v; rfl
          | succ m ih =>
            cases u with
            | branch u1 u2 =>
              cases v with
              | branch v1 v2 =>
                simp only [add, fourier]
                have h1 : half (add (add u1 v1) (add u2 v2)) =
                    add (half (add u1 u2)) (half (add v1 v2)) := by
                  apply ext_evalPt; intro x
                  have hhalf : ∀ {k : Nat} (t : DyadicTree k) (p : CubePt k),
                      evalPt (half t) p = evalPt t p / 2 := by
                    intro k t p
                    induction k with
                    | zero => cases t; cases p; simp [half, smul, evalPt, ← rat_div_two_eq_mul_half]
                    | succ k ihk =>
                      cases t; cases p with
                      | cons b r => cases b <;> simp [half, smul, evalPt] <;> exact ihk _ _
                  simp only [hhalf, evalPt_add, rat_add_div]
                  ac_rfl
                have h2 : half (sub (add u1 v1) (add u2 v2)) =
                    add (half (sub u1 u2)) (half (sub v1 v2)) := by
                  apply ext_evalPt; intro x
                  have hhalf : ∀ {k : Nat} (t : DyadicTree k) (p : CubePt k),
                      evalPt (half t) p = evalPt t p / 2 := by
                    intro k t p
                    induction k with
                    | zero => cases t; cases p; simp [half, smul, evalPt, ← rat_div_two_eq_mul_half]
                    | succ k ihk =>
                      cases t; cases p with
                      | cons b r => cases b <;> simp [half, smul, evalPt] <;> exact ihk _ _
                  simp only [hhalf, evalPt_add, evalPt_sub]
                  rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
                      Q.neg_add, rat_add_div, rat_add_div, rat_add_div, rat_add_div,
                      rat_add_div, rat_neg_div, rat_neg_div]
                  ac_rfl
                rw [h1, h2, ih, ih]
        have degScale_add : ∀ {m : Nat} (u v : DyadicTree m),
            degScale ρ (add u v) = add (degScale ρ u) (degScale ρ v) := by
          intro m u v
          induction m with
          | zero => cases u; cases v; rfl
          | succ m ih =>
            cases u; cases v
            simp only [add, degScale, ih, smul_add]
        rw [fourier_noiseOp, fourier_add, degScale_add, fourier_add,
            fourier_noiseOp, fourier_noiseOp]
      have h2 := congrArg invFourier hf
      rwa [invFourier_fourier, invFourier_fourier] at h2

theorem noiseOp_smul (ρ c : Q) {n : Nat} (f : DyadicTree n) :
    noiseOp ρ (smul c f) = smul c (noiseOp ρ f) := by
  have h : fourier (noiseOp ρ (smul c f)) = fourier (smul c (noiseOp ρ f)) := by
    rw [fourier_noiseOp, fourier_smul, degScale_smul, fourier_smul, fourier_noiseOp]
  have h2 := congrArg invFourier h
  rwa [invFourier_fourier, invFourier_fourier] at h2

private theorem sumTree_mul_degScale (ρ : Q) : {n : Nat} → (c : DyadicTree n) →
    sumTree (mul c (degScale ρ c)) = rhoWeightedSum ρ (sq c)
  | 0, .leaf _ => rfl
  | _ + 1, .branch a b => by
      change sumTree (mul a (degScale ρ a)) + sumTree (mul b (smul ρ (degScale ρ b))) =
        rhoWeightedSum ρ (sq a) + ρ * rhoWeightedSum ρ (sq b)
      rw [smul_mul_right, sumTree_smul, sumTree_mul_degScale ρ a, sumTree_mul_degScale ρ b]

/-- Fourier formula for noise stability: `Stab_ρ(f) = ∑_S ρ^{|S|} f̂(S)^2`. -/
theorem stab_eq_fourier_sum (ρ : Q) {n : Nat} (f : DyadicTree n) :
    stab ρ f = rhoWeightedSum ρ (sq (fourier f)) := by
  rw [stab, plancherel_all_n, fourier_noiseOp, sumTree_mul_degScale]

theorem rhoWeightedSum_nonneg {ρ : Q} (hρ : 0 ≤ ρ) : {n : Nat} → {c : DyadicTree n} →
    AllNonneg c → 0 ≤ rhoWeightedSum ρ c
  | 0, .leaf _, h => h
  | _ + 1, .branch _ _, h =>
      rat_add_nonneg (rhoWeightedSum_nonneg hρ h.1)
                     (Q.mul_nonneg hρ (rhoWeightedSum_nonneg hρ h.2))

theorem stab_nonneg_of_nonneg {ρ : Q} (hρ : 0 ≤ ρ) {n : Nat} (f : DyadicTree n) :
    0 ≤ stab ρ f := by
  rw [stab_eq_fourier_sum]
  exact rhoWeightedSum_nonneg hρ (sq_allNonneg _)

/-- Exact inductive decomposition of noise stability on `branch hi lo`:
    `Stab_ρ(branch hi lo) = Stab_ρ(g) + ρ · Stab_ρ(h)`. -/
theorem stab_branch (ρ : Q) {n : Nat} (hi lo : DyadicTree n) :
    stab ρ (.branch hi lo) =
      stab ρ (half (add hi lo)) + ρ * stab ρ (half (sub hi lo)) := by
  rw [stab_eq_fourier_sum]
  change rhoWeightedSum ρ (sq (fourier (half (add hi lo)))) +
      ρ * rhoWeightedSum ρ (sq (fourier (half (sub hi lo)))) = _
  rw [← stab_eq_fourier_sum, ← stab_eq_fourier_sum]

/-- Degree-bounded `ρ`-weighted Fourier sum bound (`ρ ≥ 1`):
    if `c` is nonnegative and vanishes for `|S| > d`, then
    `∑_S ρ^{|S|} c(S) ≤ ρ^d ∑_S c(S)`. -/
theorem rhoWeightedSum_le_pow_mul_sumTree {ρ : Q} (hρ : 1 ≤ ρ) :
    {n : Nat} → (d : Nat) → {c : DyadicTree n} →
    AllNonneg c → (∀ S : CubePt n, d < S.weight → evalSub c S = 0) →
    rhoWeightedSum ρ c ≤ ρ ^ d * sumTree c
  | 0, d, .leaf v, hv, _ => by
      simp only [rhoWeightedSum, sumTree]
      have hpow : ∀ m : Nat, (1 : Q) ≤ ρ ^ m := by
        intro m
        induction m with
        | zero => rw [Q.pow_zero]; exact Q.le_refl
        | succ k ih =>
          rw [Q.pow_succ]
          have h0 : (0 : Q) ≤ 1 := by rat_decide
          have := rat_mul_le_mul ih hρ h0 (Q.le_trans h0 ih)
          rwa [Q.one_mul] at this
      have := rat_mul_le_mul_of_nonneg_right (hpow d) hv
      rwa [Q.one_mul] at this
  | _ + 1, 0, .branch a b, hab, hdeg => by
      have ha := hab.1; have hb := hab.2
      simp only [rhoWeightedSum, sumTree, Q.pow_zero, Q.one_mul]
      have hb0 : sumTree b = 0 :=
        (sumTree_eq_zero_iff_all_zero hb).mpr fun S => by
          simpa [evalSub] using hdeg (.cons true S) (by simp [CubePt.weight]; omega)
      have hrb0 : rhoWeightedSum ρ b = 0 := by
        have hall : ∀ S, evalSub b S = 0 := (sumTree_eq_zero_iff_all_zero hb).mp hb0
        have hzero : ∀ {m : Nat} (t : DyadicTree m),
            (∀ S, evalSub t S = 0) → rhoWeightedSum ρ t = 0 := by
          intro m t ht
          induction m with
          | zero => cases t; exact ht .nil
          | succ m ih =>
            cases t with
            | branch t1 t2 =>
              simp only [rhoWeightedSum]
              rw [ih t1 (fun S => by simpa [evalSub] using ht (.cons false S)),
                  ih t2 (fun S => by simpa [evalSub] using ht (.cons true S)),
                  Q.mul_zero, Q.add_zero]
        exact hzero b hall
      have hA := rhoWeightedSum_le_pow_mul_sumTree hρ 0 ha (fun S hS => by
        simpa [evalSub] using hdeg (.cons false S) (by simpa [CubePt.weight] using hS))
      rw [Q.pow_zero, Q.one_mul] at hA
      rw [hrb0, hb0, Q.mul_zero, Q.add_zero, Q.add_zero]
      exact hA
  | _ + 1, d + 1, .branch a b, hab, hdeg => by
      have ha := hab.1; have hb := hab.2
      simp only [rhoWeightedSum, sumTree]
      have hA := rhoWeightedSum_le_pow_mul_sumTree hρ (d + 1) ha (fun S hS => by
        simpa [evalSub] using hdeg (.cons false S) (by simpa [CubePt.weight] using hS))
      have hB := rhoWeightedSum_le_pow_mul_sumTree hρ d hb (fun S hS => by
        simpa [evalSub] using hdeg (.cons true S) (by simp [CubePt.weight]; omega))
      have hρ0 : 0 ≤ ρ := Q.le_trans (by rat_decide) hρ
      have hB' : ρ * rhoWeightedSum ρ b ≤ ρ * (ρ ^ d * sumTree b) :=
        rat_mul_le_mul_of_nonneg_left hB hρ0
      have hpow : ρ * (ρ ^ d * sumTree b) = ρ ^ (d + 1) * sumTree b := by
        rw [← Q.mul_assoc, Q.mul_comm ρ (ρ ^ d), ← Q.pow_succ]
      rw [hpow] at hB'
      rw [Q.mul_add]
      exact rat_add_le_add hA hB'

end DyadicTree

end HypercontractivityArrow
