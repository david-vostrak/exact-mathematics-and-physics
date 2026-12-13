-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace KissingOrderedField

/-!
# Choice-Free Linearly Ordered Ring and Field Core (`OrderedFieldCore`)

Self-contained algebraic foundations (`CRing`, `ORing`, `OField`, `intORing`),
general `d`-dimensional inner products `dot`, kissing configuration predicate
`IsUnitKissing`, and a univariate integer-coefficient polynomial evaluator/normalizer
for kernel-checked Delsarte polynomial identities over every `CRing R`.

Zero `Mathlib`, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/

/-- Commutative ring with unity. -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type} (C : CRing R)

def sub (a b : R) : R := C.add a (C.neg b)

theorem add_zero (a : R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

theorem neg_add (a : R) : C.add (C.neg a) a = C.zero := by
  rw [C.add_comm, C.add_neg]

theorem mul_one (a : R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

theorem right_distrib (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : C.add a b = C.add a c) : b = c := by
  have h1 := congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, ← C.add_assoc, C.neg_add, C.zero_add, C.zero_add] at h1
  exact h1

theorem neg_unique {a b : R} (h : C.add a b = C.zero) : b = C.neg a := by
  apply C.add_left_cancel (a := a)
  rw [h, C.add_neg]

theorem neg_zero : C.neg C.zero = C.zero :=
  (C.neg_unique (C.zero_add C.zero)).symm

theorem neg_neg (a : R) : C.neg (C.neg a) = a :=
  (C.neg_unique (C.neg_add a)).symm

theorem neg_add_distrib (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  symm; apply C.neg_unique
  calc C.add (C.add a b) (C.add (C.neg a) (C.neg b))
      = C.add a (C.add b (C.add (C.neg a) (C.neg b))) := C.add_assoc _ _ _
    _ = C.add a (C.add (C.neg a) (C.add b (C.neg b))) := by
          rw [← C.add_assoc b, C.add_comm b (C.neg a), C.add_assoc]
    _ = C.add a (C.add (C.neg a) C.zero) := by rw [C.add_neg]
    _ = C.add a (C.neg a) := by rw [C.add_zero]
    _ = C.zero := C.add_neg a

theorem mul_zero (a : R) : C.mul a C.zero = C.zero := by
  apply C.add_left_cancel (a := C.mul a C.zero)
  rw [← C.left_distrib, C.zero_add, C.add_zero]

theorem zero_mul (a : R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, C.mul_zero]

theorem mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  apply C.neg_unique
  rw [← C.left_distrib, C.add_neg, C.mul_zero]

theorem neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, C.mul_neg, C.mul_comm]

theorem neg_mul_neg (a b : R) : C.mul (C.neg a) (C.neg b) = C.mul a b := by
  rw [C.mul_neg, C.neg_mul, C.neg_neg]

theorem sub_self (a : R) : C.sub a a = C.zero := C.add_neg a

theorem sub_zero (a : R) : C.sub a C.zero = a := by
  unfold sub; rw [C.neg_zero, C.add_zero]

theorem zero_sub (a : R) : C.sub C.zero a = C.neg a := by
  unfold sub; rw [C.zero_add]

theorem neg_sub (a b : R) : C.neg (C.sub a b) = C.sub b a := by
  unfold sub; rw [C.neg_add_distrib, C.neg_neg, C.add_comm]

theorem sub_add_cancel (a b : R) : C.add (C.sub a b) b = a := by
  unfold sub; rw [C.add_assoc, C.neg_add, C.add_zero]

theorem mul_sub (a b c : R) : C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c) := by
  unfold sub; rw [C.left_distrib, C.mul_neg]

theorem sub_mul (a b c : R) : C.mul (C.sub a b) c = C.sub (C.mul a c) (C.mul b c) := by
  unfold sub; rw [C.right_distrib, C.neg_mul]

theorem add_add_comm (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  calc C.add (C.add a b) (C.add c d)
      = C.add a (C.add b (C.add c d)) := C.add_assoc _ _ _
    _ = C.add a (C.add c (C.add b d)) := by
          rw [← C.add_assoc b c d, C.add_comm b c, C.add_assoc c b d]
    _ = C.add (C.add a c) (C.add b d) := (C.add_assoc _ _ _).symm

theorem sub_add_sub (a b c d : R) :
    C.add (C.sub a b) (C.sub c d) = C.sub (C.add a c) (C.add b d) := by
  unfold sub
  rw [C.add_add_comm, C.neg_add_distrib]

/-- Natural-number power `a^n`. -/
def rPow (a : R) : Nat → R
  | 0 => C.one
  | n + 1 => C.mul a (rPow a n)

theorem rPow_add (a : R) (m n : Nat) :
    C.rPow a (m + n) = C.mul (C.rPow a m) (C.rPow a n) := by
  induction m with
  | zero => simp [rPow, C.one_mul]
  | succ m ih =>
    rw [Nat.succ_add]
    show C.mul a (C.rPow a (m + n)) = C.mul (C.mul a (C.rPow a m)) (C.rPow a n)
    rw [ih, C.mul_assoc]

/-- Finite sum `∑_{i : Fin n} f i`. -/
def fSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => C.zero
  | _ + 1, f => C.add (f 0) (fSum (fun i => f i.succ))

theorem fSum_congr {n : Nat} (f g : Fin n → R) (h : ∀ i, f i = g i) :
    C.fSum f = C.fSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fSum, h 0]
    rw [ih _ _ (fun i => h i.succ)]

theorem fSum_zero (n : Nat) : C.fSum (fun (_ : Fin n) => C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fSum, C.zero_add, ih]

theorem fSum_add {n : Nat} (f g : Fin n → R) :
    C.fSum (fun i => C.add (f i) (g i)) = C.add (C.fSum f) (C.fSum g) := by
  induction n with
  | zero => simp only [fSum, C.zero_add]
  | succ n ih =>
    simp only [fSum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ), C.add_add_comm]

theorem fSum_neg {n : Nat} (f : Fin n → R) :
    C.fSum (fun i => C.neg (f i)) = C.neg (C.fSum f) := by
  induction n with
  | zero => exact C.neg_zero.symm
  | succ n ih =>
    simp only [fSum, ih (fun i => f i.succ), C.neg_add_distrib]

theorem fSum_sub {n : Nat} (f g : Fin n → R) :
    C.fSum (fun i => C.sub (f i) (g i)) = C.sub (C.fSum f) (C.fSum g) := by
  unfold sub
  rw [C.fSum_add, C.fSum_neg]

theorem fSum_mul_left {n : Nat} (a : R) (f : Fin n → R) :
    C.fSum (fun i => C.mul a (f i)) = C.mul a (C.fSum f) := by
  induction n with
  | zero => exact (C.mul_zero a).symm
  | succ n ih =>
    simp only [fSum, ih (fun i => f i.succ), C.left_distrib]

theorem fSum_mul_right {n : Nat} (f : Fin n → R) (a : R) :
    C.fSum (fun i => C.mul (f i) a) = C.mul (C.fSum f) a := by
  induction n with
  | zero => exact (C.zero_mul a).symm
  | succ n ih =>
    simp only [fSum, ih (fun i => f i.succ), C.right_distrib]

theorem fSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    C.fSum (fun i => C.fSum (fun j => f i j)) =
    C.fSum (fun j => C.fSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [fSum]
    exact (C.fSum_zero n).symm
  | succ m ih =>
    simp only [fSum]
    rw [ih (fun i j => f i.succ j), ← C.fSum_add]

theorem fSum_single {n : Nat} (j : Fin n) (v : R) :
    C.fSum (fun i => if i = j then v else C.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [fSum]
    refine Fin.cases ?_ ?_ j
    · simp only [↓reduceIte]
      have h0 : C.fSum (fun (i : Fin n) => if i.succ = (0 : Fin (n + 1)) then v else C.zero) = C.zero := by
        rw [C.fSum_congr _ (fun _ => C.zero) (fun i => by simp [Fin.succ_ne_zero])]
        exact C.fSum_zero n
      rw [h0, C.add_zero]
    · intro k
      have h0 : ((0 : Fin (n + 1)) = k.succ) ↔ False := by
        constructor
        · intro h; exact Fin.succ_ne_zero k h.symm
        · exact False.elim
      simp only [h0, ↓reduceIte, C.zero_add]
      have hEq : ∀ i : Fin n, (if i.succ = k.succ then v else C.zero) = (if i = k then v else C.zero) := by
        intro i
        by_cases hik : i = k
        · subst hik; simp
        · have hne : i.succ ≠ k.succ := fun h => hik (Fin.succ_inj.mp h)
          simp [hik, hne]
      rw [C.fSum_congr _ _ hEq]
      exact ih k

theorem fSum_single_sym {n : Nat} (j : Fin n) (v : R) :
    C.fSum (fun i => if j = i then v else C.zero) = v := by
  rw [C.fSum_congr _ (fun i => if i = j then v else C.zero) (fun i => by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h; simp [h, h'])]
  exact C.fSum_single j v

/-- Natural-number scalar multiplication `n • a`. -/
def rNMul : Nat → R → R
  | 0, _ => C.zero
  | n + 1, a => C.add (rNMul n a) a

/-- Integer scalar multiplication `z • a`. -/
def rZMul (z : Int) (a : R) : R :=
  match z with
  | Int.ofNat n => C.rNMul n a
  | Int.negSucc n => C.neg (C.rNMul (n + 1) a)

/-- Integer embedding `z ↦ z • 1`. -/
def ofInt (z : Int) : R := C.rZMul z C.one

theorem rNMul_zero (a : R) : C.rNMul 0 a = C.zero := rfl

theorem rNMul_one (a : R) : C.rNMul 1 a = a := C.zero_add a

theorem rNMul_add_left (m n : Nat) (a : R) :
    C.rNMul (m + n) a = C.add (C.rNMul m a) (C.rNMul n a) := by
  induction n with
  | zero => simp only [Nat.add_zero, rNMul, C.add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    show C.add (C.rNMul (m + n) a) a = C.add (C.rNMul m a) (C.add (C.rNMul n a) a)
    rw [ih, C.add_assoc]

theorem rNMul_add_right (n : Nat) (a b : R) :
    C.rNMul n (C.add a b) = C.add (C.rNMul n a) (C.rNMul n b) := by
  induction n with
  | zero => simp only [rNMul, C.zero_add]
  | succ n ih =>
    show C.add (C.rNMul n (C.add a b)) (C.add a b) =
         C.add (C.add (C.rNMul n a) a) (C.add (C.rNMul n b) b)
    rw [ih, C.add_add_comm]

theorem rNMul_mul_left (m n : Nat) (a : R) :
    C.rNMul (m * n) a = C.rNMul m (C.rNMul n a) := by
  induction m with
  | zero => simp only [Nat.zero_mul, rNMul]
  | succ m ih => rw [Nat.succ_mul, C.rNMul_add_left, ih]; rfl

theorem rNMul_mul_assoc (n : Nat) (a b : R) :
    C.mul (C.rNMul n a) b = C.rNMul n (C.mul a b) := by
  induction n with
  | zero => unfold rNMul; exact C.zero_mul b
  | succ n ih => unfold rNMul; rw [C.right_distrib, ih]

theorem rNMul_mul_assoc_right (n : Nat) (a b : R) :
    C.mul a (C.rNMul n b) = C.rNMul n (C.mul a b) := by
  rw [C.mul_comm, C.rNMul_mul_assoc, C.mul_comm]

theorem rNMul_neg_distrib (n : Nat) (a : R) :
    C.neg (C.rNMul n a) = C.rNMul n (C.neg a) := by
  induction n with
  | zero => exact C.neg_zero
  | succ k ih =>
    show C.neg (C.add (C.rNMul k a) a) = C.add (C.rNMul k (C.neg a)) (C.neg a)
    rw [C.neg_add_distrib, ih]

theorem rNMul_sub_right (n : Nat) (a b : R) :
    C.rNMul n (C.sub a b) = C.sub (C.rNMul n a) (C.rNMul n b) := by
  unfold sub; rw [C.rNMul_add_right, C.rNMul_neg_distrib]

theorem rNMul_of_zero (n : Nat) : C.rNMul n C.zero = C.zero := by
  induction n with
  | zero => rfl
  | succ n ih => show C.add (C.rNMul n C.zero) C.zero = C.zero; rw [ih, C.add_zero]

theorem fSum_const (n : Nat) (c : R) :
    C.fSum (fun (_ : Fin n) => c) = C.rNMul n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show C.add c (C.fSum (fun (_ : Fin n) => c)) = C.add (C.rNMul n c) c
    rw [ih, C.add_comm]

theorem fSum_rNMul {n : Nat} (m : Nat) (f : Fin n → R) :
    C.fSum (fun i => C.rNMul m (f i)) = C.rNMul m (C.fSum f) := by
  induction m with
  | zero => exact C.fSum_zero n
  | succ m ih =>
    show C.fSum (fun i => C.add (C.rNMul m (f i)) (f i)) = C.add (C.rNMul m (C.fSum f)) (C.fSum f)
    rw [C.fSum_add, ih]

theorem rZMul_zero (a : R) : C.rZMul 0 a = C.zero := rfl

theorem rZMul_one (a : R) : C.rZMul 1 a = a := C.zero_add a

theorem rZMul_ofNat (n : Nat) (a : R) : C.rZMul (n : Int) a = C.rNMul n a := rfl

theorem rZMul_neg (z : Int) (a : R) : C.rZMul (-z) a = C.neg (C.rZMul z a) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact C.neg_zero.symm
    | succ k => rfl
  | negSucc k =>
    show C.rNMul (k + 1) a = C.neg (C.neg (C.rNMul (k + 1) a))
    exact (C.neg_neg _).symm

private theorem rNMul_sub_cases (m n : Nat) (a : R) :
    C.rZMul ((m : Int) - (n : Int)) a = C.add (C.rNMul m a) (C.neg (C.rNMul n a)) := by
  by_cases h : n ≤ m
  · have hsub : (m : Int) - (n : Int) = Int.ofNat (m - n) := by
      rw [Int.ofNat_eq_natCast]; omega
    rw [hsub]
    show C.rNMul (m - n) a = C.add (C.rNMul m a) (C.neg (C.rNMul n a))
    have hm : (m - n) + n = m := by omega
    have h1 := C.rNMul_add_left (m - n) n a
    rw [hm] at h1
    rw [h1, C.add_assoc, C.add_neg, C.add_zero]
  · have hlt : m < n := by omega
    have hsub : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by
      rw [Int.negSucc_eq]; omega
    rw [hsub]
    show C.neg (C.rNMul (n - m - 1 + 1) a) = C.add (C.rNMul m a) (C.neg (C.rNMul n a))
    have h1 : n - m - 1 + 1 = n - m := by omega
    have hn : m + (n - m) = n := by omega
    have h2 := C.rNMul_add_left m (n - m) a
    rw [hn] at h2
    rw [h1, h2, C.neg_add_distrib, ← C.add_assoc, C.add_neg, C.zero_add]

theorem rZMul_add (z1 z2 : Int) (a : R) :
    C.rZMul (z1 + z2) a = C.add (C.rZMul z1 a) (C.rZMul z2 a) := by
  cases z1 with
  | ofNat m =>
    cases z2 with
    | ofNat n => exact C.rNMul_add_left m n a
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq]; exact C.rNMul_sub_cases m (n + 1) a
  | negSucc m =>
    cases z2 with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq, C.add_comm]; exact C.rNMul_sub_cases n (m + 1) a
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [heq]
      show C.neg (C.rNMul (m + n + 2) a) = C.add (C.neg (C.rNMul (m + 1) a)) (C.neg (C.rNMul (n + 1) a))
      have hmn : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hmn, C.rNMul_add_left, C.neg_add_distrib]

theorem rZMul_add_right (z : Int) (a b : R) :
    C.rZMul z (C.add a b) = C.add (C.rZMul z a) (C.rZMul z b) := by
  cases z with
  | ofNat n => exact C.rNMul_add_right n a b
  | negSucc n =>
    show C.neg (C.rNMul (n + 1) (C.add a b)) =
         C.add (C.neg (C.rNMul (n + 1) a)) (C.neg (C.rNMul (n + 1) b))
    rw [C.rNMul_add_right, C.neg_add_distrib]

theorem rZMul_mul_assoc (z : Int) (a b : R) :
    C.mul (C.rZMul z a) b = C.rZMul z (C.mul a b) := by
  cases z with
  | ofNat n => exact C.rNMul_mul_assoc n a b
  | negSucc n =>
    show C.mul (C.neg (C.rNMul (n + 1) a)) b = C.neg (C.rNMul (n + 1) (C.mul a b))
    rw [C.neg_mul, C.rNMul_mul_assoc]

theorem rZMul_mul_assoc_right (z : Int) (a b : R) :
    C.mul a (C.rZMul z b) = C.rZMul z (C.mul a b) := by
  rw [C.mul_comm, C.rZMul_mul_assoc, C.mul_comm]

theorem rZMul_mul_left (z1 z2 : Int) (a : R) :
    C.rZMul (z1 * z2) a = C.rZMul z1 (C.rZMul z2 a) := by
  have hofNat_mul : ∀ (m : Nat) (z : Int), C.rZMul (Int.ofNat m * z) a = C.rNMul m (C.rZMul z a) := by
    intro m z
    cases z with
    | ofNat n => exact C.rNMul_mul_left m n a
    | negSucc n =>
      have hneg : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq, Int.natCast_mul,
            Int.mul_neg, Int.natCast_add, Int.natCast_one]
      rw [hneg, C.rZMul_neg]
      show C.neg (C.rNMul (m * (n + 1)) a) = C.rNMul m (C.neg (C.rNMul (n + 1) a))
      rw [C.rNMul_mul_left, C.rNMul_neg_distrib]
  cases z1 with
  | ofNat m => exact hofNat_mul m z2
  | negSucc m =>
    have hneg : Int.negSucc m * z2 = -(Int.ofNat (m + 1) * z2) := by
      rw [Int.negSucc_eq, Int.ofNat_eq_natCast, Int.neg_mul, Int.natCast_add, Int.natCast_one]
    rw [hneg, C.rZMul_neg, hofNat_mul (m + 1) z2]; rfl

theorem ofInt_zero : C.ofInt 0 = C.zero := rfl

theorem ofInt_one : C.ofInt 1 = C.one := C.rZMul_one C.one

theorem ofInt_add (z1 z2 : Int) : C.ofInt (z1 + z2) = C.add (C.ofInt z1) (C.ofInt z2) :=
  C.rZMul_add z1 z2 C.one

theorem ofInt_neg (z : Int) : C.ofInt (-z) = C.neg (C.ofInt z) :=
  C.rZMul_neg z C.one

theorem ofInt_mul (z : Int) (a : R) : C.mul (C.ofInt z) a = C.rZMul z a := by
  unfold ofInt; rw [C.rZMul_mul_assoc, C.one_mul]

theorem ofInt_mul_ofInt (z1 z2 : Int) : C.mul (C.ofInt z1) (C.ofInt z2) = C.ofInt (z1 * z2) := by
  rw [C.ofInt_mul]; unfold ofInt; exact (C.rZMul_mul_left z1 z2 C.one).symm

theorem rZMul_of_zero (z : Int) : C.rZMul z C.zero = C.zero := by
  rw [← C.ofInt_mul, C.mul_zero]

/-- Finite list sum `∑_{x ∈ L} f x`. -/
def rSumL {α : Type} (f : α → R) : List α → R
  | [] => C.zero
  | x :: xs => C.add (f x) (rSumL f xs)

theorem rSumL_add {α : Type} (f g : α → R) :
    ∀ L : List α, C.rSumL (fun x => C.add (f x) (g x)) L = C.add (C.rSumL f L) (C.rSumL g L)
  | [] => by unfold rSumL; rw [C.zero_add]
  | x :: xs => by
    unfold rSumL; rw [rSumL_add f g xs, C.add_add_comm]

theorem rSumL_mul_left {α : Type} (a : R) (f : α → R) :
    ∀ L : List α, C.rSumL (fun x => C.mul a (f x)) L = C.mul a (C.rSumL f L)
  | [] => by unfold rSumL; exact (C.mul_zero a).symm
  | x :: xs => by unfold rSumL; rw [rSumL_mul_left a f xs, C.left_distrib]

theorem rSumL_mul_right {α : Type} (f : α → R) (a : R) :
    ∀ L : List α, C.rSumL (fun x => C.mul (f x) a) L = C.mul (C.rSumL f L) a
  | [] => by unfold rSumL; exact (C.zero_mul a).symm
  | x :: xs => by unfold rSumL; rw [rSumL_mul_right f a xs, C.right_distrib]

theorem rSumL_rNMul {α : Type} (m : Nat) (f : α → R) (L : List α) :
    C.rSumL (fun x => C.rNMul m (f x)) L = C.rNMul m (C.rSumL f L) := by
  induction L with
  | nil => exact (C.rNMul_of_zero m).symm
  | cons x xs ih =>
    simp only [rSumL, ih, C.rNMul_add_right]

theorem rSumL_congr {α : Type} (f g : α → R) :
    ∀ L : List α, (∀ x ∈ L, f x = g x) → C.rSumL f L = C.rSumL g L
  | [], _ => rfl
  | x :: xs, h => by
    unfold rSumL
    rw [h x List.mem_cons_self, rSumL_congr f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem rSumL_const {α : Type} (c : R) :
    ∀ L : List α, C.rSumL (fun _ => c) L = C.rNMul L.length c
  | [] => rfl
  | _ :: xs => by
    show C.add c (C.rSumL (fun _ => c) xs) = C.add (C.rNMul xs.length c) c
    rw [rSumL_const c xs, C.add_comm]

theorem rSumL_fSum {α : Type} {n : Nat} (f : α → Fin n → R) (L : List α) :
    C.rSumL (fun x => C.fSum (fun i => f x i)) L =
    C.fSum (fun i => C.rSumL (fun x => f x i) L) := by
  induction L with
  | nil => exact (C.fSum_zero n).symm
  | cons x xs ih =>
    simp only [rSumL, ih, C.fSum_add]

/-- Standard Euclidean inner product in `R^d`. -/
def dot (d : Nat) (u v : Fin d → R) : R :=
  C.fSum (fun i => C.mul (u i) (v i))

theorem dot_comm (d : Nat) (u v : Fin d → R) :
    C.dot d u v = C.dot d v u := by
  unfold dot
  exact C.fSum_congr _ _ (fun i => C.mul_comm (u i) (v i))

end CRing

/-- Linearly ordered integral-domain ring (decidable order and equality, zero `Classical.choice`). -/
structure ORing (R : Type) extends CRing R where
  le : R → R → Prop
  decEq : DecidableEq R
  decLe : ∀ a b, Decidable (le a b)
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ a b, (le zero a ∧ zero ≠ a) → (le zero b ∧ zero ≠ b) → (le zero (mul a b) ∧ zero ≠ mul a b)
  zero_lt_one : le zero one ∧ zero ≠ one

namespace ORing

variable {R : Type} (O : ORing R)

def lt (a b : R) : Prop := O.le a b ∧ a ≠ b

theorem add_le_add_right {a b : R} (c : R) (h : O.le a b) :
    O.le (O.add a c) (O.add b c) := by
  rw [O.add_comm a c, O.add_comm b c]
  exact O.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : O.le a b) (h2 : O.le c d) :
    O.le (O.add a c) (O.add b d) :=
  O.le_trans _ (O.add b c) _ (O.add_le_add_right c h1) (O.add_le_add_left c d b h2)

theorem add_nonneg {a b : R} (ha : O.le O.zero a) (hb : O.le O.zero b) :
    O.le O.zero (O.add a b) := by
  have h := O.add_le_add ha hb
  rw [O.zero_add] at h
  exact h

theorem neg_le_neg {a b : R} (h : O.le a b) : O.le (O.neg b) (O.neg a) := by
  have h1 := O.add_le_add_left a b (O.add (O.neg a) (O.neg b)) h
  have hl : O.add (O.add (O.neg a) (O.neg b)) a = O.neg b := by
    rw [O.add_comm (O.neg a) (O.neg b), O.add_assoc, O.toCRing.neg_add, O.toCRing.add_zero]
  have hr : O.add (O.add (O.neg a) (O.neg b)) b = O.neg a := by
    rw [O.add_assoc, O.toCRing.neg_add, O.toCRing.add_zero]
  rw [hl, hr] at h1
  exact h1

theorem sub_nonneg_of_le {a b : R} (h : O.le a b) : O.le O.zero (O.toCRing.sub b a) := by
  have h1 := O.add_le_add_right (O.neg a) h
  rw [O.add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : O.le O.zero (O.toCRing.sub b a)) : O.le a b := by
  have h1 := O.add_le_add_right a h
  rw [O.zero_add, O.toCRing.sub_add_cancel] at h1
  exact h1

theorem sub_nonpos_of_le {a b : R} (h : O.le a b) : O.le (O.toCRing.sub a b) O.zero := by
  have h1 := O.add_le_add_right (O.neg b) h
  rw [O.add_neg] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : R} (h : O.le a O.zero) : O.le O.zero (O.neg a) := by
  have h1 := O.neg_le_neg h
  rw [O.toCRing.neg_zero] at h1
  exact h1

theorem nonpos_of_neg_nonneg {a : R} (h : O.le O.zero (O.neg a)) : O.le a O.zero := by
  have h1 := O.neg_le_neg h
  rw [O.toCRing.neg_zero, O.toCRing.neg_neg] at h1
  exact h1

theorem sq_nonneg (a : R) : O.le O.zero (O.mul a a) := by
  rcases O.le_total O.zero a with h | h
  · exact O.mul_nonneg a a h h
  · have hn : O.le O.zero (O.neg a) := O.neg_nonneg_of_nonpos h
    have hsq := O.mul_nonneg (O.neg a) (O.neg a) hn hn
    rw [O.toCRing.neg_mul_neg] at hsq
    exact hsq

theorem mul_nonpos_of_nonneg_of_nonpos {a b : R} (ha : O.le O.zero a) (hb : O.le b O.zero) :
    O.le (O.mul a b) O.zero := by
  apply O.nonpos_of_neg_nonneg
  rw [← O.toCRing.mul_neg]
  exact O.mul_nonneg a (O.neg b) ha (O.neg_nonneg_of_nonpos hb)

theorem mul_nonpos_of_nonpos_of_nonneg {a b : R} (ha : O.le a O.zero) (hb : O.le O.zero b) :
    O.le (O.mul a b) O.zero := by
  rw [O.mul_comm]
  exact O.mul_nonpos_of_nonneg_of_nonpos hb ha

theorem fSum_nonneg {n : Nat} (f : Fin n → R) (h : ∀ i, O.le O.zero (f i)) :
    O.le O.zero (O.toCRing.fSum f) := by
  induction n with
  | zero => exact O.le_refl O.zero
  | succ n ih =>
    simp only [CRing.fSum]
    exact O.add_nonneg (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

theorem rSumL_nonneg {α : Type} (f : α → R) (L : List α) (h : ∀ x ∈ L, O.le O.zero (f x)) :
    O.le O.zero (O.toCRing.rSumL f L) := by
  induction L with
  | nil => exact O.le_refl O.zero
  | cons x xs ih =>
    simp only [CRing.rSumL]
    exact O.add_nonneg (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem rSumL_le_rSumL {α : Type} (f g : α → R) (L : List α)
    (h : ∀ x ∈ L, O.le (f x) (g x)) :
    O.le (O.toCRing.rSumL f L) (O.toCRing.rSumL g L) := by
  induction L with
  | nil => exact O.le_refl O.zero
  | cons x xs ih =>
    simp only [CRing.rSumL]
    exact O.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem rNMul_nonneg (n : Nat) {a : R} (ha : O.le O.zero a) :
    O.le O.zero (O.toCRing.rNMul n a) := by
  induction n with
  | zero => exact O.le_refl O.zero
  | succ n ih => exact O.add_nonneg ih ha

theorem rNMul_le_rNMul_left (n : Nat) {a b : R} (h : O.le a b) :
    O.le (O.toCRing.rNMul n a) (O.toCRing.rNMul n b) := by
  induction n with
  | zero => exact O.le_refl O.zero
  | succ n ih => exact O.add_le_add ih h

theorem rNMul_one_pos (n : Nat) (hn : 0 < n) :
    O.lt O.zero (O.toCRing.rNMul n O.one) := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    cases n with
    | zero =>
      show O.lt O.zero (O.add O.zero O.one)
      rw [O.zero_add]
      exact O.zero_lt_one
    | succ m =>
      have hm := ih (Nat.succ_pos m)
      constructor
      · exact O.add_nonneg hm.1 O.zero_lt_one.1
      · intro heq
        have hle1 : O.le O.one (O.add (O.toCRing.rNMul (m + 1) O.one) O.one) := by
          have := O.add_le_add_right O.one hm.1
          rw [O.zero_add] at this
          exact this
        have heq' : O.zero = O.add (O.toCRing.rNMul (m + 1) O.one) O.one := heq
        rw [← heq'] at hle1
        exact O.zero_lt_one.2 (O.le_antisymm _ _ O.zero_lt_one.1 hle1)

theorem rNMul_cancel_nonneg (n : Nat) (hn : 0 < n) {a : R}
    (h : O.le O.zero (O.toCRing.rNMul n a)) : O.le O.zero a := by
  rcases O.le_total O.zero a with ha | ha
  · exact ha
  · match O.decEq a O.zero with
    | isTrue hEq => rw [hEq]; exact O.le_refl O.zero
    | isFalse hEq =>
      have hna : O.lt O.zero (O.neg a) := by
        refine ⟨O.neg_nonneg_of_nonpos ha, ?_⟩
        intro h0
        apply hEq
        have := congrArg O.neg h0
        rw [O.toCRing.neg_zero, O.toCRing.neg_neg] at this
        exact this.symm
      have hn1 := O.rNMul_one_pos n hn
      have hprod := O.mul_pos _ _ hn1 hna
      have hrewrite : O.mul (O.toCRing.rNMul n O.one) (O.neg a) = O.neg (O.toCRing.rNMul n a) := by
        rw [O.toCRing.rNMul_mul_assoc, O.one_mul, O.toCRing.rNMul_neg_distrib]
      rw [hrewrite] at hprod
      have hle0 : O.le (O.toCRing.rNMul n a) O.zero := O.nonpos_of_neg_nonneg hprod.1
      have hzero : O.toCRing.rNMul n a = O.zero := O.le_antisymm _ _ hle0 h
      rw [hzero, O.toCRing.neg_zero] at hprod
      exact False.elim (hprod.2 rfl)

theorem rNMul_one_le_iff (m n : Nat) :
    O.le (O.toCRing.rNMul m O.one) (O.toCRing.rNMul n O.one) → m ≤ n := by
  intro hle
  by_cases hmn : m ≤ n
  · exact hmn
  · have hlt : n < m := by omega
    have hdiff_pos : 0 < m - n := by omega
    have hm : n + (m - n) = m := by omega
    have hsub := O.sub_nonpos_of_le hle
    have hsub_eq : O.toCRing.sub (O.toCRing.rNMul m O.one) (O.toCRing.rNMul n O.one) =
        O.toCRing.rNMul (m - n) O.one := by
      have h1 := O.toCRing.rNMul_add_left n (m - n) O.one
      rw [hm] at h1
      rw [h1]
      unfold CRing.sub
      rw [O.add_comm (O.toCRing.rNMul n O.one), O.add_assoc, O.add_neg, O.toCRing.add_zero]
    rw [hsub_eq] at hsub
    have hpos := O.rNMul_one_pos (m - n) hdiff_pos
    exact False.elim (hpos.2 (O.le_antisymm _ _ hpos.1 hsub))

theorem ofInt_nonneg (z : Int) (hz : 0 ≤ z) : O.le O.zero (O.toCRing.ofInt z) := by
  cases z with
  | ofNat n => exact O.rNMul_nonneg n O.zero_lt_one.1
  | negSucc n => exact absurd hz (Int.not_le.mpr (Int.negSucc_lt_zero n))

theorem ofInt_le_ofInt {z1 z2 : Int} (h : z1 ≤ z2) :
    O.le (O.toCRing.ofInt z1) (O.toCRing.ofInt z2) := by
  apply O.le_of_sub_nonneg
  have hsub : O.toCRing.sub (O.toCRing.ofInt z2) (O.toCRing.ofInt z1) = O.toCRing.ofInt (z2 - z1) := by
    unfold CRing.sub
    rw [← O.toCRing.ofInt_neg, ← O.toCRing.ofInt_add]
    have hz : z2 + -z1 = z2 - z1 := by omega
    rw [hz]
  rw [hsub]
  exact O.ofInt_nonneg (z2 - z1) (by omega)

/-- For any two unit vectors `x, y ∈ S^{d-1}(R)`, `0 ≤ ⟨x, y⟩ + 1` follows directly from `‖x + y‖² ≥ 0`. -/
theorem unit_dot_add_one_nonneg (d : Nat) (x y : Fin d → R)
    (hx : O.toCRing.dot d x x = O.one) (hy : O.toCRing.dot d y y = O.one) :
    O.le O.zero (O.add (O.toCRing.dot d x y) O.one) := by
  have hsq : O.le O.zero (O.toCRing.dot d (fun i => O.add (x i) (y i)) (fun i => O.add (x i) (y i))) :=
    O.fSum_nonneg _ (fun i => O.sq_nonneg (O.add (x i) (y i)))
  have hexp : O.toCRing.dot d (fun i => O.add (x i) (y i)) (fun i => O.add (x i) (y i)) =
      O.toCRing.rNMul 2 (O.add (O.toCRing.dot d x y) O.one) := by
    unfold CRing.dot
    have hpt : ∀ i : Fin d,
        O.mul (O.add (x i) (y i)) (O.add (x i) (y i)) =
        O.add (O.add (O.mul (x i) (x i)) (O.mul (y i) (y i)))
              (O.add (O.mul (x i) (y i)) (O.mul (x i) (y i))) := by
      intro i
      rw [O.left_distrib, O.toCRing.right_distrib, O.toCRing.right_distrib,
          O.mul_comm (y i) (x i)]
      calc O.add (O.add (O.mul (x i) (x i)) (O.mul (x i) (y i)))
                 (O.add (O.mul (x i) (y i)) (O.mul (y i) (y i)))
          = O.add (O.add (O.mul (x i) (x i)) (O.mul (x i) (y i)))
                  (O.add (O.mul (y i) (y i)) (O.mul (x i) (y i))) := by
                rw [O.add_comm (O.mul (x i) (y i)) (O.mul (y i) (y i))]
        _ = O.add (O.add (O.mul (x i) (x i)) (O.mul (y i) (y i)))
                  (O.add (O.mul (x i) (y i)) (O.mul (x i) (y i))) := by
                exact O.toCRing.add_add_comm _ _ _ _
    rw [O.toCRing.fSum_congr _ _ hpt, O.toCRing.fSum_add, O.toCRing.fSum_add, O.toCRing.fSum_add]
    change O.add (O.add (O.toCRing.dot d x x) (O.toCRing.dot d y y))
                 (O.add (O.toCRing.dot d x y) (O.toCRing.dot d x y)) = _
    rw [hx, hy]
    show O.add (O.add O.one O.one) (O.add (O.toCRing.dot d x y) (O.toCRing.dot d x y)) =
         O.add (O.add O.zero (O.add (O.toCRing.dot d x y) O.one)) (O.add (O.toCRing.dot d x y) O.one)
    rw [O.zero_add, O.toCRing.add_add_comm, O.add_comm O.one (O.toCRing.dot d x y)]
  rw [hexp] at hsq
  exact O.rNMul_cancel_nonneg 2 (by decide) hsq

/-- Double sum of a symmetric function split into diagonal + pairwise off-diagonal bound. -/
theorem rSumL_double_le_diag {α : Type} (f : α → α → R) (D : R)
    (hsym : ∀ a b, f a b = f b a)
    (hdiag : ∀ x, f x x = D)
    (L : List α)
    (hoff : L.Pairwise (fun a b => O.le (f a b) O.zero)) :
    O.le (O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y => f x y) L) L)
         (O.toCRing.rNMul L.length D) := by
  induction L with
  | nil => exact O.le_refl O.zero
  | cons x xs ih =>
    cases hoff with
    | cons hx hxs =>
      simp only [CRing.rSumL, List.length_cons]
      have hrow : O.le (O.toCRing.rSumL (fun y => f x y) xs) O.zero := by
        have h0 := O.rSumL_le_rSumL (fun y => f x y) (fun _ => O.zero) xs hx
        rw [O.toCRing.rSumL_const, O.toCRing.rNMul_of_zero] at h0
        exact h0
      have hcol : O.le (O.toCRing.rSumL (fun a => f a x) xs) O.zero := by
        have h0 := O.rSumL_le_rSumL (fun a => f a x) (fun _ => O.zero) xs (fun a ha => by
          rw [hsym a x]; exact hx a ha)
        rw [O.toCRing.rSumL_const, O.toCRing.rNMul_of_zero] at h0
        exact h0
      have hsplit : O.toCRing.rSumL (fun a => O.add (f a x) (O.toCRing.rSumL (fun y => f a y) xs)) xs =
          O.add (O.toCRing.rSumL (fun a => f a x) xs)
                (O.toCRing.rSumL (fun a => O.toCRing.rSumL (fun y => f a y) xs) xs) :=
        O.toCRing.rSumL_add _ _ xs
      rw [hsplit, hdiag x]
      have hrest := ih hxs
      have h1 : O.le (O.add D (O.toCRing.rSumL (fun y => f x y) xs)) D := by
        have := O.add_le_add_left _ _ D hrow
        rw [O.toCRing.add_zero] at this
        exact this
      have h2 : O.le (O.add (O.toCRing.rSumL (fun a => f a x) xs)
                            (O.toCRing.rSumL (fun a => O.toCRing.rSumL (fun y => f a y) xs) xs))
                     (O.toCRing.rNMul xs.length D) := by
        have := O.add_le_add hcol hrest
        rw [O.zero_add] at this
        exact this
      have h3 := O.add_le_add h1 h2
      rw [O.add_comm D (O.toCRing.rNMul xs.length D)] at h3
      exact h3

end ORing

/-- Linearly ordered field (extends `ORing` with multiplicative inverses for nonzero elements). -/
structure OField (K : Type) extends ORing K where
  inv : K → K
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Concrete ordered-ring witness `Int`, establishing non-vacuity of all `ORing` theorems. -/
def intORing : ORing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le := fun a b => a ≤ b
  decEq := inferInstance
  decLe := fun a b => inferInstanceAs (Decidable (a ≤ b))
  le_refl := Int.le_refl
  le_trans := @Int.le_trans
  le_antisymm := @Int.le_antisymm
  le_total := Int.le_total
  add_le_add_left := fun _ _ c h => Int.add_le_add_left h c
  mul_nonneg := fun _ _ ha hb => Int.mul_nonneg ha hb
  mul_pos := fun a b ha hb => by
    have ha1 : 0 ≤ a := ha.1
    have ha2 : 0 ≠ a := ha.2
    have hb1 : 0 ≤ b := hb.1
    have hb2 : 0 ≠ b := hb.2
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    have hp : 0 < a * b := Int.mul_pos ha' hb'
    exact ⟨Int.le_of_lt hp, Int.ne_of_lt hp⟩
  zero_lt_one := ⟨by decide, by decide⟩

/-- Finite unit-sphere kissing configuration in dimension `d` over an ordered ring `O : ORing R`:
    every vector has unit norm `⟨x, x⟩ = 1` and distinct vectors satisfy `2 ⟨a, b⟩ ≤ 1`. -/
def IsUnitKissingRing {R : Type} (d : Nat) (O : ORing R) (X : List (Fin d → R)) : Prop :=
  (∀ x ∈ X, O.toCRing.dot d x x = O.one) ∧
  X.Pairwise (fun a b => O.le (O.toCRing.rZMul 2 (O.toCRing.dot d a b)) O.one)

/-- Finite unit-sphere kissing configuration in dimension `d` over an ordered field `F : OField K`. -/
def IsUnitKissing {K : Type} (d : Nat) (F : OField K) (X : List (Fin d → K)) : Prop :=
  IsUnitKissingRing d F.toORing X

-- ============================================================================
-- Univariate Integer Polynomial Normalizer (`UPoly`)
-- ============================================================================

/-- Univariate integer polynomial stored as coefficient list `[a₀, a₁, …, aₙ]`. -/
abbrev UPoly := List Int

namespace UPoly

def eval {R : Type} (C : CRing R) (p : UPoly) (t : R) : R :=
  match p with
  | [] => C.zero
  | c :: cs => C.add (C.ofInt c) (C.mul t (eval C cs t))

def trim : UPoly → UPoly
  | [] => []
  | c :: cs =>
    match trim cs with
    | [] => if c == 0 then [] else [c]
    | cs' => c :: cs'

def add : UPoly → UPoly → UPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: add as bs

def scale (k : Int) : UPoly → UPoly
  | [] => []
  | a :: as => (k * a) :: scale k as

def sub (p q : UPoly) : UPoly := add p (scale (-1) q)

def mul : UPoly → UPoly → UPoly
  | [], _ => []
  | a :: as, q => add (scale a q) (0 :: mul as q)

theorem eval_add {R : Type} (C : CRing R) (p q : UPoly) (t : R) :
    eval C (add p q) t = C.add (eval C p t) (eval C q t) := by
  induction p generalizing q with
  | nil => simp [add, eval, C.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [add, eval, C.add_zero]
    | cons b bs =>
      simp only [add, eval]
      rw [ih bs, C.ofInt_add, C.left_distrib, C.add_add_comm]

theorem eval_scale {R : Type} (C : CRing R) (k : Int) (p : UPoly) (t : R) :
    eval C (scale k p) t = C.rZMul k (eval C p t) := by
  induction p with
  | nil => simp [scale, eval, C.rZMul_of_zero]
  | cons a as ih =>
    simp only [scale, eval]
    rw [ih, C.rZMul_add_right, ← C.ofInt_mul_ofInt, C.ofInt_mul, C.rZMul_mul_assoc_right]

theorem eval_sub {R : Type} (C : CRing R) (p q : UPoly) (t : R) :
    eval C (sub p q) t = C.sub (eval C p t) (eval C q t) := by
  unfold sub CRing.sub
  rw [eval_add, eval_scale, C.rZMul_neg, C.rZMul_one]

theorem eval_mul {R : Type} (C : CRing R) (p q : UPoly) (t : R) :
    eval C (mul p q) t = C.mul (eval C p t) (eval C q t) := by
  induction p with
  | nil => simp [mul, eval, C.zero_mul]
  | cons a as ih =>
    simp only [mul, eval]
    rw [eval_add, eval_scale, eval, C.ofInt_zero, C.zero_add, ih,
        C.right_distrib, C.ofInt_mul, C.mul_assoc]

theorem eval_trim {R : Type} (C : CRing R) (p : UPoly) (t : R) :
    eval C (trim p) t = eval C p t := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [trim]
    cases h : trim cs with
    | nil =>
      rw [h] at ih
      simp only [eval] at ih
      cases hbeq : (c == 0) with
      | true =>
        simp only [↓reduceIte, eval]
        have hc0 : c = 0 := beq_iff_eq.mp hbeq
        rw [hc0, C.ofInt_zero, ← ih, C.mul_zero, C.zero_add]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, eval]
        rw [← ih, C.mul_zero]
    | cons d ds =>
      rw [h] at ih
      show C.add (C.ofInt c) (C.mul t (eval C (d :: ds) t)) = C.add (C.ofInt c) (C.mul t (eval C cs t))
      rw [ih]

theorem eval_eq_of_trim_eq {R : Type} (C : CRing R) {p q : UPoly}
    (h : trim p = trim q) (t : R) : eval C p t = eval C q t := by
  rw [← eval_trim C p t, ← eval_trim C q t, h]

end UPoly

end KissingOrderedField
