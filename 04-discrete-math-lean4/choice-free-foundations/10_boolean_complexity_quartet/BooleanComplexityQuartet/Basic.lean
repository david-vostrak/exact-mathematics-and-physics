-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
namespace BooleanComplexityQuartet

/-- Boolean vectors of length `n`. -/
abbrev BoolVec (n : Nat) := Fin n → Bool

/-- Prepend a Boolean coordinate at index `0`. -/
def consBit {n : Nat} (b : Bool) (x : BoolVec n) : BoolVec (n + 1)
  | ⟨0, _⟩ => b
  | ⟨j + 1, h⟩ => x ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Head coordinate (index `0`). -/
def headBit {n : Nat} (x : BoolVec (n + 1)) : Bool :=
  x ⟨0, Nat.zero_lt_succ n⟩

/-- Tail coordinates (indices `1, ..., n`). -/
def tailBits {n : Nat} (x : BoolVec (n + 1)) : BoolVec n :=
  fun j => x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

@[simp] theorem headBit_consBit {n : Nat} (b : Bool) (x : BoolVec n) :
    headBit (consBit b x) = b := rfl

@[simp] theorem tailBits_consBit {n : Nat} (b : Bool) (x : BoolVec n) :
    tailBits (consBit b x) = x := by
  funext j
  rfl

@[simp] theorem consBit_head_tail {n : Nat} (x : BoolVec (n + 1)) :
    consBit (headBit x) (tailBits x) = x := by
  funext ⟨i, h⟩
  cases i <;> rfl

theorem boolVec_zero_eq (x y : BoolVec 0) : x = y := by
  funext i
  exact Fin.elim0 i

/-- Constructive equality decision procedure for `BoolVec n`. -/
def eqBoolVec : {n : Nat} → BoolVec n → BoolVec n → Bool
  | 0, _, _ => true
  | _ + 1, x, y => (headBit x == headBit y) && eqBoolVec (tailBits x) (tailBits y)

theorem eqBoolVec_eq_true_iff : {n : Nat} → (x y : BoolVec n) →
    (eqBoolVec x y = true ↔ x = y)
  | 0, x, y => by
    constructor
    · intro _; exact boolVec_zero_eq x y
    · intro _; rfl
  | _ + 1, x, y => by
    simp only [eqBoolVec, Bool.and_eq_true, beq_iff_eq]
    rw [eqBoolVec_eq_true_iff]
    constructor
    · rintro ⟨hh, ht⟩
      rw [← consBit_head_tail x, ← consBit_head_tail y, hh, ht]
    · intro h
      subst h
      exact ⟨rfl, rfl⟩

/-- Choice-free `DecidableEq` instance for `BoolVec n`. -/
instance instDecidableEqBoolVec {n : Nat} : DecidableEq (BoolVec n) :=
  fun x y =>
    if h : eqBoolVec x y = true then
      isTrue ((eqBoolVec_eq_true_iff x y).mp h)
    else
      isFalse (fun heq => h ((eqBoolVec_eq_true_iff x y).mpr heq))

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat m => exact Int.natCast_nonneg (m * m)
  | negSucc m =>
    show 0 ≤ Int.negSucc m * Int.negSucc m
    have h : Int.negSucc m * Int.negSucc m = ((m + 1) * (m + 1) : Nat) := rfl
    rw [h]
    exact Int.natCast_nonneg _

theorem int_sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1
  · intro h; simp [h]

theorem int_le_of_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) :
    a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hlt : b < a := by omega
    have h1 : b * b ≤ b * a := Int.mul_le_mul_of_nonneg_left (by omega) hb
    have h2 : b * a < a * a := by
      have hd : 0 < a - b := by omega
      have ha_pos : 0 < a := by omega
      have hp : 0 < (a - b) * a := Int.mul_pos hd ha_pos
      rw [Int.sub_mul] at hp
      omega
    omega

/-- All-false vector. -/
def zeroVec {n : Nat} : BoolVec n := fun _ => false

/-- All-true vector. -/
def oneVec {n : Nat} : BoolVec n := fun _ => true

/-- Indicator vector of a single coordinate `i`. -/
def singletonVec {n : Nat} (i : Fin n) : BoolVec n :=
  fun j => decide (j = i)

/-- Bitwise XOR of two Boolean vectors. -/
def xorVec {n : Nat} (x y : BoolVec n) : BoolVec n :=
  fun i => xor (x i) (y i)

/-- Flip a single coordinate `i`. -/
def flipBit {n : Nat} (i : Fin n) (x : BoolVec n) : BoolVec n :=
  fun j => if j = i then !(x j) else x j

/-- Flip all coordinates in block `B`. -/
def flipBlock {n : Nat} (B x : BoolVec n) : BoolVec n :=
  xorVec x B

@[simp] theorem headBit_zeroVec {n : Nat} : headBit (zeroVec (n := n + 1)) = false := rfl
@[simp] theorem tailBits_zeroVec {n : Nat} : tailBits (zeroVec (n := n + 1)) = zeroVec := rfl
@[simp] theorem headBit_oneVec {n : Nat} : headBit (oneVec (n := n + 1)) = true := rfl
@[simp] theorem tailBits_oneVec {n : Nat} : tailBits (oneVec (n := n + 1)) = oneVec := rfl

theorem consBit_false_zeroVec {n : Nat} :
    consBit false (zeroVec (n := n)) = zeroVec := by
  funext ⟨i, h⟩; cases i <;> rfl

theorem consBit_true_oneVec {n : Nat} :
    consBit true (oneVec (n := n)) = oneVec := by
  funext ⟨i, h⟩; cases i <;> rfl

theorem xorVec_comm {n : Nat} (x y : BoolVec n) : xorVec x y = xorVec y x := by
  funext i; simp [xorVec, Bool.xor_comm]

theorem xorVec_assoc {n : Nat} (x y z : BoolVec n) :
    xorVec (xorVec x y) z = xorVec x (xorVec y z) := by
  funext i; simp [xorVec]

theorem xorVec_self {n : Nat} (x : BoolVec n) : xorVec x x = zeroVec := by
  funext i; simp [xorVec, zeroVec]

theorem xorVec_zero_right {n : Nat} (x : BoolVec n) : xorVec x zeroVec = x := by
  funext i; simp [xorVec, zeroVec]

theorem xorVec_zero_left {n : Nat} (x : BoolVec n) : xorVec zeroVec x = x := by
  funext i; simp [xorVec, zeroVec]

theorem xorVec_involutive {n : Nat} (a x : BoolVec n) : xorVec (xorVec x a) a = x := by
  rw [xorVec_assoc, xorVec_self, xorVec_zero_right]

theorem xorVec_consBit {n : Nat} (a b : Bool) (x y : BoolVec n) :
    xorVec (consBit a x) (consBit b y) = consBit (xor a b) (xorVec x y) := by
  funext ⟨i, h⟩; cases i <;> rfl

theorem flipBit_eq_xor_singleton {n : Nat} (i : Fin n) (x : BoolVec n) :
    flipBit i x = xorVec x (singletonVec i) := by
  funext j
  simp only [flipBit, xorVec, singletonVec]
  by_cases h : j = i
  · simp [h]
  · simp [h]

theorem flipBit_involutive {n : Nat} (i : Fin n) (x : BoolVec n) :
    flipBit i (flipBit i x) = x := by
  rw [flipBit_eq_xor_singleton, flipBit_eq_xor_singleton, xorVec_involutive]

theorem flipBit_zero_consBit {n : Nat} (b : Bool) (x : BoolVec n) :
    flipBit ⟨0, Nat.zero_lt_succ n⟩ (consBit b x) = consBit (!b) x := by
  funext ⟨j, hj⟩
  cases j with
  | zero => rfl
  | succ k => simp [flipBit, consBit]

theorem flipBit_succ_consBit {n : Nat} (i : Fin n) (b : Bool) (x : BoolVec n) :
    flipBit ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (consBit b x) = consBit b (flipBit i x) := by
  funext ⟨j, hj⟩
  cases j with
  | zero => simp [flipBit, consBit]
  | succ k =>
    simp only [flipBit, consBit]
    by_cases h : (⟨k + 1, hj⟩ : Fin (n + 1)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    · have hk : (⟨k, Nat.lt_of_succ_lt_succ hj⟩ : Fin n) = i := by
        apply Fin.ext
        have hv : k + 1 = i.val + 1 := congrArg Fin.val h
        simpa using hv
      simp [h, hk]
    · have hk : (⟨k, Nat.lt_of_succ_lt_succ hj⟩ : Fin n) ≠ i := by
        intro heq
        apply h
        apply Fin.ext
        have hv : k = i.val := congrArg Fin.val heq
        simp [hv]
      simp [h, hk]

theorem singletonVec_zero {n : Nat} :
    singletonVec (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = consBit true zeroVec := by
  funext ⟨j, hj⟩
  cases j with
  | zero => rfl
  | succ k => simp [singletonVec, consBit, zeroVec]

theorem singletonVec_succ {n : Nat} (i : Fin n) :
    singletonVec (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) =
      consBit false (singletonVec i) := by
  funext ⟨j, hj⟩
  cases j with
  | zero => simp [singletonVec, consBit]
  | succ k =>
    simp only [singletonVec, consBit]
    by_cases h : k = i.val
    · have h1 : (⟨k + 1, hj⟩ : Fin (n + 1)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
        apply Fin.ext; simp [h]
      have h2 : (⟨k, Nat.lt_of_succ_lt_succ hj⟩ : Fin n) = i := by
        apply Fin.ext; exact h
      simp [h1, h2]
    · have h1 : (⟨k + 1, hj⟩ : Fin (n + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
        intro heq; have hv := congrArg Fin.val heq; simp at hv; exact h hv
      have h2 : (⟨k, Nat.lt_of_succ_lt_succ hj⟩ : Fin n) ≠ i := by
        intro heq; apply h; exact congrArg Fin.val heq
      simp [h1, h2]

/-- Hamming weight (number of `true` entries) of a Boolean vector. -/
def weight : {n : Nat} → BoolVec n → Nat
  | 0, _ => 0
  | _ + 1, x => (if headBit x then 1 else 0) + weight (tailBits x)

@[simp] theorem weight_consBit {n : Nat} (b : Bool) (x : BoolVec n) :
    weight (consBit b x) = (if b then 1 else 0) + weight x := by
  cases b <;> simp [weight]

@[simp] theorem weight_zeroVec : {n : Nat} → weight (zeroVec (n := n)) = 0
  | 0 => rfl
  | n + 1 => by simp [weight, weight_zeroVec (n := n)]

@[simp] theorem weight_oneVec : {n : Nat} → weight (oneVec (n := n)) = n
  | 0 => rfl
  | n + 1 => by
    simp [weight, weight_oneVec (n := n)]
    omega

theorem weight_le_n : {n : Nat} → (x : BoolVec n) → weight x ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, x => by
    simp only [weight]
    have h := weight_le_n (tailBits x)
    cases headBit x <;> simp <;> omega

theorem weight_eq_zero_iff : {n : Nat} → (x : BoolVec n) → (weight x = 0 ↔ x = zeroVec)
  | 0, x => by
    constructor
    · intro _; exact boolVec_zero_eq x zeroVec
    · intro _; rfl
  | n + 1, x => by
    constructor
    · intro h
      simp only [weight] at h
      have hhd : headBit x = false := by cases h0 : headBit x <;> simp_all
      have htl : weight (tailBits x) = 0 := by cases h0 : headBit x <;> simp_all
      have htl' : tailBits x = zeroVec := (weight_eq_zero_iff (tailBits x)).mp htl
      rw [← consBit_head_tail x, hhd, htl', consBit_false_zeroVec]
    · intro h; rw [h]; exact weight_zeroVec

theorem weight_pos_of_ne_zero {n : Nat} {x : BoolVec n} (hx : x ≠ zeroVec) :
    0 < weight x := by
  have h : weight x ≠ 0 := fun h0 => hx ((weight_eq_zero_iff x).mp h0)
  omega

theorem weight_singletonVec : {n : Nat} → (i : Fin n) → weight (singletonVec i) = 1
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => by rw [singletonVec_zero, weight_consBit, weight_zeroVec]; rfl
  | _ + 1, ⟨j + 1, h⟩ => by
    rw [singletonVec_succ ⟨j, Nat.lt_of_succ_lt_succ h⟩, weight_consBit,
        weight_singletonVec ⟨j, Nat.lt_of_succ_lt_succ h⟩]
    rfl

theorem weight_xor_singleton :
    {n : Nat} → (S : BoolVec n) → (i : Fin n) →
      weight (xorVec S (singletonVec i)) =
        if S i then weight S - 1 else weight S + 1
  | 0, _, i => Fin.elim0 i
  | _ + 1, S, ⟨0, h⟩ => by
    rw [← consBit_head_tail S, singletonVec_zero, xorVec_consBit, xorVec_zero_right]
    simp only [weight_consBit, consBit]
    cases headBit S <;> simp <;> omega
  | _ + 1, S, ⟨j + 1, h⟩ => by
    have ih := weight_xor_singleton (tailBits S) ⟨j, Nat.lt_of_succ_lt_succ h⟩
    rw [← consBit_head_tail S, singletonVec_succ ⟨j, Nat.lt_of_succ_lt_succ h⟩, xorVec_consBit]
    simp only [weight_consBit, Bool.xor_false, consBit]
    rw [ih]
    have hpos : S ⟨j + 1, h⟩ = true → 0 < weight (tailBits S) := by
      intro ht
      have hne : tailBits S ≠ zeroVec := by
        intro h0
        have := congrFun h0 ⟨j, Nat.lt_of_succ_lt_succ h⟩
        simp [tailBits, zeroVec, ht] at this
      exact weight_pos_of_ne_zero hne
    change (if headBit S then 1 else 0) +
      (if S ⟨j + 1, h⟩ then weight (tailBits S) - 1 else weight (tailBits S) + 1) =
      if S ⟨j + 1, h⟩ then (if headBit S then 1 else 0) + weight (tailBits S) - 1
      else (if headBit S then 1 else 0) + weight (tailBits S) + 1
    cases hS : S ⟨j + 1, h⟩
    · simp; omega
    · have hp := hpos hS
      simp; omega

theorem weight_xor_singleton_ge {n : Nat} (S : BoolVec n) (i : Fin n) :
    weight S ≤ weight (xorVec S (singletonVec i)) + 1 := by
  rw [weight_xor_singleton]
  cases S i <;> simp <;> omega

/-- Exact sum of an `Int`-valued function over the Boolean hypercube `{0, 1}^n`. -/
def sumCube : {n : Nat} → (BoolVec n → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | _ + 1, f => sumCube (fun x => f (consBit false x)) + sumCube (fun x => f (consBit true x))

theorem sumCube_congr : {n : Nat} → {f g : BoolVec n → Int} → (∀ x, f x = g x) →
    sumCube f = sumCube g
  | 0, _, _, h => h _
  | _ + 1, _, _, h => by
    simp only [sumCube]
    rw [sumCube_congr (fun x => h (consBit false x)),
        sumCube_congr (fun x => h (consBit true x))]

theorem sumCube_zero : {n : Nat} → sumCube (fun (_ : BoolVec n) => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by simp [sumCube, sumCube_zero (n := n)]

theorem sumCube_const : {n : Nat} → (c : Int) →
    sumCube (fun (_ : BoolVec n) => c) = (2 ^ n : Nat) * c
  | 0, c => by simp [sumCube]
  | n + 1, c => by
    simp only [sumCube, sumCube_const (n := n)]
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      rw [Nat.pow_succ]; omega
    rw [hpow]
    rw [Int.two_mul, Int.add_mul]

theorem sumCube_add : {n : Nat} → (f g : BoolVec n → Int) →
    sumCube (fun x => f x + g x) = sumCube f + sumCube g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumCube]
    rw [sumCube_add, sumCube_add]
    omega

theorem sumCube_sub : {n : Nat} → (f g : BoolVec n → Int) →
    sumCube (fun x => f x - g x) = sumCube f - sumCube g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumCube]
    rw [sumCube_sub, sumCube_sub]
    omega

theorem sumCube_neg : {n : Nat} → (f : BoolVec n → Int) →
    sumCube (fun x => -f x) = -sumCube f
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [sumCube]
    rw [sumCube_neg, sumCube_neg]
    omega

theorem sumCube_mul_left : {n : Nat} → (c : Int) → (f : BoolVec n → Int) →
    sumCube (fun x => c * f x) = c * sumCube f
  | 0, _, _ => rfl
  | _ + 1, c, f => by
    simp only [sumCube]
    rw [sumCube_mul_left, sumCube_mul_left, Int.mul_add]

theorem sumCube_mul_right : {n : Nat} → (f : BoolVec n → Int) → (c : Int) →
    sumCube (fun x => f x * c) = sumCube f * c
  | 0, _, _ => rfl
  | _ + 1, f, c => by
    simp only [sumCube]
    rw [sumCube_mul_right, sumCube_mul_right, Int.add_mul]

theorem sumCube_le_sumCube : {n : Nat} → {f g : BoolVec n → Int} →
    (∀ x, f x ≤ g x) → sumCube f ≤ sumCube g
  | 0, _, _, h => h _
  | _ + 1, _, _, h => by
    simp only [sumCube]
    exact Int.add_le_add
      (sumCube_le_sumCube (fun x => h (consBit false x)))
      (sumCube_le_sumCube (fun x => h (consBit true x)))

theorem sumCube_nonneg {n : Nat} {f : BoolVec n → Int} (h : ∀ x, 0 ≤ f x) :
    0 ≤ sumCube f := by
  have h0 := sumCube_le_sumCube h
  rwa [sumCube_zero] at h0

theorem sumCube_eq_zero_of_nonneg : {n : Nat} → {f : BoolVec n → Int} →
    (∀ x, 0 ≤ f x) → sumCube f = 0 → ∀ x, f x = 0
  | 0, _, _, hsum, x => by
    rw [boolVec_zero_eq x (fun i => Fin.elim0 i)]
    exact hsum
  | _ + 1, f, hnn, hsum, x => by
    simp only [sumCube] at hsum
    have h0 := sumCube_nonneg (fun y => hnn (consBit false y))
    have h1 := sumCube_nonneg (fun y => hnn (consBit true y))
    have hs0 : sumCube (fun y => f (consBit false y)) = 0 := by omega
    have hs1 : sumCube (fun y => f (consBit true y)) = 0 := by omega
    rw [← consBit_head_tail x]
    cases headBit x
    · exact sumCube_eq_zero_of_nonneg (fun y => hnn (consBit false y)) hs0 (tailBits x)
    · exact sumCube_eq_zero_of_nonneg (fun y => hnn (consBit true y)) hs1 (tailBits x)

theorem sumCube_le_of_nonneg : {n : Nat} → {f : BoolVec n → Int} →
    (∀ x, 0 ≤ f x) → ∀ x, f x ≤ sumCube f
  | 0, _, _, x => by
    rw [boolVec_zero_eq x (fun i => Fin.elim0 i)]
    exact Int.le_refl _
  | _ + 1, f, hnn, x => by
    simp only [sumCube]
    have h0 := sumCube_nonneg (fun y => hnn (consBit false y))
    have h1 := sumCube_nonneg (fun y => hnn (consBit true y))
    rw [← consBit_head_tail x]
    cases headBit x
    · have hl := sumCube_le_of_nonneg (fun y => hnn (consBit false y)) (tailBits x)
      omega
    · have hr := sumCube_le_of_nonneg (fun y => hnn (consBit true y)) (tailBits x)
      omega

/-- Exact value of summing a delta indicator over `{0, 1}^n`. -/
theorem sumCube_ite_eq : {n : Nat} → (x0 : BoolVec n) → (f : BoolVec n → Int) →
    sumCube (fun x => if x = x0 then f x else 0) = f x0
  | 0, x0, f => by
    simp only [sumCube]
    have h : (fun i => Fin.elim0 i) = x0 := boolVec_zero_eq _ _
    simp [h]
  | n + 1, x0, f => by
    simp only [sumCube]
    rw [← consBit_head_tail x0]
    cases headBit x0
    · have hr : sumCube (fun x => if consBit true x = consBit false (tailBits x0) then f (consBit true x) else 0) = 0 := by
        calc sumCube (fun x => if consBit true x = consBit false (tailBits x0) then f (consBit true x) else 0)
            = sumCube (fun (_ : BoolVec n) => (0 : Int)) := by
              apply sumCube_congr
              intro x
              have hne : consBit true x ≠ consBit false (tailBits x0) := by
                intro heq
                have := congrArg headBit heq
                simp at this
              simp [hne]
          _ = 0 := sumCube_zero
      rw [hr, Int.add_zero]
      have hl : sumCube (fun x => if consBit false x = consBit false (tailBits x0) then f (consBit false x) else 0) =
          sumCube (fun x => if x = tailBits x0 then f (consBit false x) else 0) := by
        apply sumCube_congr
        intro x
        by_cases hx : x = tailBits x0
        · simp [hx]
        · have hne : consBit false x ≠ consBit false (tailBits x0) := by
            intro heq; apply hx
            have := congrArg tailBits heq
            simpa using this
          simp [hx, hne]
      rw [hl, sumCube_ite_eq (tailBits x0) (fun x => f (consBit false x))]
    · have hl : sumCube (fun x => if consBit false x = consBit true (tailBits x0) then f (consBit false x) else 0) = 0 := by
        calc sumCube (fun x => if consBit false x = consBit true (tailBits x0) then f (consBit false x) else 0)
            = sumCube (fun (_ : BoolVec n) => (0 : Int)) := by
              apply sumCube_congr
              intro x
              have hne : consBit false x ≠ consBit true (tailBits x0) := by
                intro heq
                have := congrArg headBit heq
                simp at this
              simp [hne]
          _ = 0 := sumCube_zero
      rw [hl, Int.zero_add]
      have hr : sumCube (fun x => if consBit true x = consBit true (tailBits x0) then f (consBit true x) else 0) =
          sumCube (fun x => if x = tailBits x0 then f (consBit true x) else 0) := by
        apply sumCube_congr
        intro x
        by_cases hx : x = tailBits x0
        · simp [hx]
        · have hne : consBit true x ≠ consBit true (tailBits x0) := by
            intro heq; apply hx
            have := congrArg tailBits heq
            simpa using this
          simp [hx, hne]
      rw [hr, sumCube_ite_eq (tailBits x0) (fun x => f (consBit true x))]

/-- Translation invariance of `sumCube` under XOR shift. -/
theorem sumCube_xor_shift : {n : Nat} → (a : BoolVec n) → (f : BoolVec n → Int) →
    sumCube (fun x => f (xorVec x a)) = sumCube f
  | 0, _, f => by
    simp only [sumCube]
    congr 1
    exact boolVec_zero_eq _ _
  | _ + 1, a, f => by
    rw [← consBit_head_tail a]
    simp only [sumCube]
    cases headBit a
    · have h0 : sumCube (fun x => f (xorVec (consBit false x) (consBit false (tailBits a)))) =
          sumCube (fun x => f (consBit false x)) := by
        have hc : sumCube (fun x => f (xorVec (consBit false x) (consBit false (tailBits a)))) =
            sumCube (fun x => (fun y => f (consBit false y)) (xorVec x (tailBits a))) := by
          apply sumCube_congr; intro x; rw [xorVec_consBit]; rfl
        rw [hc, sumCube_xor_shift (tailBits a) (fun y => f (consBit false y))]
      have h1 : sumCube (fun x => f (xorVec (consBit true x) (consBit false (tailBits a)))) =
          sumCube (fun x => f (consBit true x)) := by
        have hc : sumCube (fun x => f (xorVec (consBit true x) (consBit false (tailBits a)))) =
            sumCube (fun x => (fun y => f (consBit true y)) (xorVec x (tailBits a))) := by
          apply sumCube_congr; intro x; rw [xorVec_consBit]; rfl
        rw [hc, sumCube_xor_shift (tailBits a) (fun y => f (consBit true y))]
      rw [h0, h1]
    · have h0 : sumCube (fun x => f (xorVec (consBit false x) (consBit true (tailBits a)))) =
          sumCube (fun x => f (consBit true x)) := by
        have hc : sumCube (fun x => f (xorVec (consBit false x) (consBit true (tailBits a)))) =
            sumCube (fun x => (fun y => f (consBit true y)) (xorVec x (tailBits a))) := by
          apply sumCube_congr; intro x; rw [xorVec_consBit]; rfl
        rw [hc, sumCube_xor_shift (tailBits a) (fun y => f (consBit true y))]
      have h1 : sumCube (fun x => f (xorVec (consBit true x) (consBit true (tailBits a)))) =
          sumCube (fun x => f (consBit false x)) := by
        have hc : sumCube (fun x => f (xorVec (consBit true x) (consBit true (tailBits a)))) =
            sumCube (fun x => (fun y => f (consBit false y)) (xorVec x (tailBits a))) := by
          apply sumCube_congr; intro x; rw [xorVec_consBit]; rfl
        rw [hc, sumCube_xor_shift (tailBits a) (fun y => f (consBit false y))]
      rw [h0, h1, Int.add_comm]

/-- Fubini theorem for double sums over the Boolean hypercube. -/
theorem sumCube_swap : {n m : Nat} → (f : BoolVec n → BoolVec m → Int) →
    sumCube (fun x => sumCube (fun y => f x y)) =
    sumCube (fun y => sumCube (fun x => f x y))
  | 0, _, _ => rfl
  | _ + 1, _, f => by
    simp only [sumCube]
    rw [sumCube_swap (fun x y => f (consBit false x) y),
        sumCube_swap (fun x y => f (consBit true x) y),
        ← sumCube_add]

/-- Cauchy-Schwarz inequality on `sumCube`: `(∑ f*g)^2 ≤ (∑ f^2) * (∑ g^2)`. -/
theorem cauchy_schwarz_cube {n : Nat} (f g : BoolVec n → Int) :
    (sumCube (fun x => f x * g x)) ^ 2 ≤
      sumCube (fun x => f x * f x) * sumCube (fun x => g x * g x) := by
  have h2 : 0 ≤ sumCube (fun x => sumCube (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x))) := by
    apply sumCube_nonneg
    intro x
    apply sumCube_nonneg
    intro y
    exact int_sq_nonneg _
  have hexp :
      sumCube (fun x => sumCube (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x))) =
      2 * (sumCube (fun x => f x * f x) * sumCube (fun y => g y * g y) -
           sumCube (fun x => f x * g x) * sumCube (fun y => f y * g y)) := by
    have hinner : ∀ x,
        sumCube (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x)) =
        (f x * f x) * sumCube (fun y => g y * g y) -
        2 * (f x * g x) * sumCube (fun y => f y * g y) +
        (g x * g x) * sumCube (fun y => f y * f y) := by
      intro x
      have hpt : ∀ y,
          (f x * g y - f y * g x) * (f x * g y - f y * g x) =
          ((f x * f x) * (g y * g y) - (2 * (f x * g x)) * (f y * g y)) +
          (g x * g x) * (f y * f y) := by
        intro y
        have e1 : (f x * g y - f y * g x) * (f x * g y - f y * g x) =
            (f x * g y) * (f x * g y) - (f x * g y) * (f y * g x) -
            (f y * g x) * (f x * g y) + (f y * g x) * (f y * g x) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        have e2 : (f x * g y) * (f x * g y) = (f x * f x) * (g y * g y) := by ac_rfl
        have e3 : (f y * g x) * (f y * g x) = (g x * g x) * (f y * f y) := by ac_rfl
        have e4 : (f x * g y) * (f y * g x) = (f x * g x) * (f y * g y) := by ac_rfl
        have e5 : (f y * g x) * (f x * g y) = (f x * g x) * (f y * g y) := by ac_rfl
        rw [e1, e2, e3, e4, e5, Int.two_mul, Int.add_mul]
        omega
      rw [sumCube_congr hpt, sumCube_add, sumCube_sub,
          sumCube_mul_left, sumCube_mul_left, sumCube_mul_left]
    rw [sumCube_congr hinner, sumCube_add, sumCube_sub,
        sumCube_mul_right, sumCube_mul_right, sumCube_mul_right,
        sumCube_mul_left]
    have hc : sumCube (fun x => g x * g x) * sumCube (fun y => f y * f y) =
        sumCube (fun x => f x * f x) * sumCube (fun y => g y * g y) := Int.mul_comm _ _
    have hassoc : 2 * sumCube (fun x => f x * g x) * sumCube (fun y => f y * g y) =
        2 * (sumCube (fun x => f x * g x) * sumCube (fun y => f y * g y)) := Int.mul_assoc _ _ _
    rw [hc, hassoc]
    omega
  rw [hexp] at h2
  have hpow : (sumCube (fun x => f x * g x)) ^ 2 =
      sumCube (fun x => f x * g x) * sumCube (fun x => f x * g x) := by
    simp [Int.pow_succ]
  rw [hpow]
  omega

/-- Exact maximum of a `Nat`-valued function over `{0, 1}^n`. -/
def maxCube : {n : Nat} → (BoolVec n → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | _ + 1, f => max (maxCube (fun x => f (consBit false x)))
                    (maxCube (fun x => f (consBit true x)))

theorem le_maxCube : {n : Nat} → (f : BoolVec n → Nat) → (x : BoolVec n) →
    f x ≤ maxCube f
  | 0, f, x => by
    rw [boolVec_zero_eq x (fun i => Fin.elim0 i)]
    exact Nat.le_refl _
  | _ + 1, f, x => by
    rw [← consBit_head_tail x]
    simp only [maxCube]
    cases headBit x
    · exact Nat.le_trans (le_maxCube (fun y => f (consBit false y)) (tailBits x)) (Nat.le_max_left _ _)
    · exact Nat.le_trans (le_maxCube (fun y => f (consBit true y)) (tailBits x)) (Nat.le_max_right _ _)

theorem maxCube_le : {n : Nat} → {f : BoolVec n → Nat} → {k : Nat} →
    (∀ x, f x ≤ k) → maxCube f ≤ k
  | 0, _, _, h => h _
  | _ + 1, _, _, h => by
    simp only [maxCube]
    exact Nat.max_le.mpr
      ⟨maxCube_le (fun x => h (consBit false x)),
       maxCube_le (fun x => h (consBit true x))⟩

theorem exists_eq_maxCube : {n : Nat} → (f : BoolVec n → Nat) →
    ∃ x, f x = maxCube f
  | 0, f => ⟨fun i => Fin.elim0 i, rfl⟩
  | _ + 1, f => by
    simp only [maxCube]
    rcases exists_eq_maxCube (fun x => f (consBit false x)) with ⟨x0, hx0⟩
    rcases exists_eq_maxCube (fun x => f (consBit true x)) with ⟨x1, hx1⟩
    by_cases h : maxCube (fun x => f (consBit false x)) ≤ maxCube (fun x => f (consBit true x))
    · exact ⟨consBit true x1, by rw [hx1, Nat.max_eq_right h]⟩
    · exact ⟨consBit false x0, by rw [hx0, Nat.max_eq_left (Nat.le_of_not_le h)]⟩

theorem maxCube_mono {n : Nat} {f g : BoolVec n → Nat} (h : ∀ x, f x ≤ g x) :
    maxCube f ≤ maxCube g :=
  maxCube_le (fun x => Nat.le_trans (h x) (le_maxCube g x))

/-- Exact minimum of a `Nat`-valued function over `{0, 1}^n`. -/
def minCube : {n : Nat} → (BoolVec n → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | _ + 1, f => min (minCube (fun x => f (consBit false x)))
                    (minCube (fun x => f (consBit true x)))

theorem minCube_le : {n : Nat} → (f : BoolVec n → Nat) → (x : BoolVec n) →
    minCube f ≤ f x
  | 0, f, x => by
    rw [boolVec_zero_eq x (fun i => Fin.elim0 i)]
    exact Nat.le_refl _
  | _ + 1, f, x => by
    rw [← consBit_head_tail x]
    simp only [minCube]
    cases headBit x
    · exact Nat.le_trans (Nat.min_le_left _ _) (minCube_le (fun y => f (consBit false y)) (tailBits x))
    · exact Nat.le_trans (Nat.min_le_right _ _) (minCube_le (fun y => f (consBit true y)) (tailBits x))

theorem le_minCube : {n : Nat} → {f : BoolVec n → Nat} → {k : Nat} →
    (∀ x, k ≤ f x) → k ≤ minCube f
  | 0, _, _, h => h _
  | _ + 1, _, _, h => by
    simp only [minCube]
    exact Nat.le_min.mpr
      ⟨le_minCube (fun x => h (consBit false x)),
       le_minCube (fun x => h (consBit true x))⟩

theorem exists_eq_minCube : {n : Nat} → (f : BoolVec n → Nat) →
    ∃ x, f x = minCube f
  | 0, f => ⟨fun i => Fin.elim0 i, rfl⟩
  | _ + 1, f => by
    simp only [minCube]
    rcases exists_eq_minCube (fun x => f (consBit false x)) with ⟨x0, hx0⟩
    rcases exists_eq_minCube (fun x => f (consBit true x)) with ⟨x1, hx1⟩
    by_cases h : minCube (fun x => f (consBit false x)) ≤ minCube (fun x => f (consBit true x))
    · exact ⟨consBit false x0, by rw [hx0, Nat.min_eq_left h]⟩
    · exact ⟨consBit true x1, by rw [hx1, Nat.min_eq_right (Nat.le_of_not_le h)]⟩

/-- Universal Boolean quantifier over `{0, 1}^n`. -/
def allCube : {n : Nat} → (BoolVec n → Bool) → Bool
  | 0, p => p (fun i => Fin.elim0 i)
  | _ + 1, p => allCube (fun x => p (consBit false x)) && allCube (fun x => p (consBit true x))

theorem allCube_eq_true_iff : {n : Nat} → (p : BoolVec n → Bool) →
    (allCube p = true ↔ ∀ x, p x = true)
  | 0, p => by
    constructor
    · intro h x; rw [boolVec_zero_eq x (fun i => Fin.elim0 i)]; exact h
    · intro h; exact h _
  | _ + 1, p => by
    simp only [allCube, Bool.and_eq_true]
    rw [allCube_eq_true_iff, allCube_eq_true_iff]
    constructor
    · rintro ⟨h0, h1⟩ x
      rw [← consBit_head_tail x]
      cases headBit x
      · exact h0 (tailBits x)
      · exact h1 (tailBits x)
    · intro h
      exact ⟨fun x => h (consBit false x), fun x => h (consBit true x)⟩

/-- Exact sum over `Fin n` (`Int`-valued). -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem sumFin_congr : {n : Nat} → {f g : Fin n → Int} → (∀ i, f i = g i) →
    sumFin f = sumFin g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [sumFin]
    rw [h ⟨0, Nat.zero_lt_succ _⟩, sumFin_congr (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

theorem sumFin_zero : {n : Nat} → sumFin (fun (_ : Fin n) => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by simp [sumFin, sumFin_zero (n := n)]

theorem sumFin_add : {n : Nat} → (f g : Fin n → Int) →
    sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add]
    omega

theorem sumFin_mul_left : {n : Nat} → (c : Int) → (f : Fin n → Int) →
    sumFin (fun i => c * f i) = c * sumFin f
  | 0, c, _ => by simp [sumFin]
  | _ + 1, c, f => by
    simp only [sumFin]
    rw [sumFin_mul_left, Int.mul_add]

theorem sumFin_le_sumFin : {n : Nat} → {f g : Fin n → Int} →
    (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g
  | 0, _, _, _ => Int.le_refl 0
  | _ + 1, _, _, h => by
    simp only [sumFin]
    exact Int.add_le_add (h ⟨0, Nat.zero_lt_succ _⟩)
      (sumFin_le_sumFin (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by
  have h0 := sumFin_le_sumFin h
  rwa [sumFin_zero] at h0

theorem sumFin_swap_sumCube : {n m : Nat} → (f : Fin n → BoolVec m → Int) →
    sumFin (fun i => sumCube (fun x => f i x)) =
    sumCube (fun x => sumFin (fun i => f i x))
  | 0, m, _ => by simp [sumFin, sumCube_zero]
  | _ + 1, _, f => by
    simp only [sumFin]
    rw [sumFin_swap_sumCube (fun i x => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ x), ← sumCube_add]

theorem sumFin_weight : {n : Nat} → (S : BoolVec n) →
    sumFin (fun i => if S i then (1 : Int) else 0) = (weight S : Int)
  | 0, _ => rfl
  | _ + 1, S => by
    have ih := sumFin_weight (tailBits S)
    change (if headBit S = true then (1 : Int) else 0) +
        sumFin (fun i => if tailBits S i = true then (1 : Int) else 0) =
        (((if headBit S = true then 1 else 0) + weight (tailBits S) : Nat) : Int)
    rw [ih]
    cases headBit S <;> simp <;> omega

/-- Exact count of `Fin n` indices satisfying a Boolean predicate. -/
def countFin : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, p => (if p ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) +
                countFin (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem countFin_eq_sumFin : {n : Nat} → (p : Fin n → Bool) →
    (countFin p : Int) = sumFin (fun i => if p i then (1 : Int) else 0)
  | 0, _ => rfl
  | _ + 1, p => by
    simp only [countFin, sumFin]
    rw [Int.natCast_add, countFin_eq_sumFin]
    cases p ⟨0, Nat.zero_lt_succ _⟩ <;> simp

theorem countFin_eq_zero_iff : {n : Nat} → (p : Fin n → Bool) →
    (countFin p = 0 ↔ ∀ i, p i = false)
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | _ + 1, p => by
    simp only [countFin]
    constructor
    · intro h ⟨i, hi⟩
      cases i with
      | zero =>
        cases h0 : p ⟨0, Nat.zero_lt_succ _⟩ <;> simp_all
      | succ j =>
        have htl : countFin (fun k => p ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = 0 := by omega
        exact (countFin_eq_zero_iff _).mp htl ⟨j, Nat.lt_of_succ_lt_succ hi⟩
    · intro h
      have h0 : p ⟨0, Nat.zero_lt_succ _⟩ = false := h ⟨0, Nat.zero_lt_succ _⟩
      have htl : countFin (fun k => p ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = 0 :=
        (countFin_eq_zero_iff _).mpr (fun k => h ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
      rw [h0, htl]
      rfl

theorem countFin_le_n : {n : Nat} → (p : Fin n → Bool) → countFin p ≤ n
  | 0, _ => Nat.le_refl 0
  | _ + 1, p => by
    simp only [countFin]
    have h := countFin_le_n (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    cases p ⟨0, Nat.zero_lt_succ _⟩ <;> simp <;> omega

/-- Exact maximum over `Fin n` (`Nat`-valued, returning `0` for `n = 0`). -/
def maxFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => max (f ⟨0, Nat.zero_lt_succ _⟩)
                    (maxFin (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem le_maxFin : {n : Nat} → (f : Fin n → Nat) → (i : Fin n) → f i ≤ maxFin f
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => Nat.le_max_left _ _
  | _ + 1, f, ⟨j + 1, h⟩ =>
    Nat.le_trans (le_maxFin (fun k => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
      ⟨j, Nat.lt_of_succ_lt_succ h⟩) (Nat.le_max_right _ _)

theorem maxFin_le : {n : Nat} → {f : Fin n → Nat} → {k : Nat} →
    (∀ i, f i ≤ k) → maxFin f ≤ k
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, _, _, h => Nat.max_le.mpr ⟨h ⟨0, Nat.zero_lt_succ _⟩,
      maxFin_le (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)⟩

theorem exists_eq_maxFin : {n : Nat} → (hn : 0 < n) → (f : Fin n → Nat) →
    ∃ i, f i = maxFin f
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, f => ⟨⟨0, Nat.zero_lt_succ 0⟩, by simp [maxFin]⟩
  | n + 2, _, f => by
    let tailMax := maxFin (fun i : Fin (n + 1) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hdef : maxFin f = max (f ⟨0, Nat.zero_lt_succ _⟩) tailMax := rfl
    rw [hdef]
    rcases exists_eq_maxFin (Nat.zero_lt_succ n)
      (fun i : Fin (n + 1) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) with ⟨j, hj⟩
    by_cases h : f ⟨0, Nat.zero_lt_succ _⟩ ≤ tailMax
    · exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, by rw [hj, Nat.max_eq_right h]⟩
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by rw [Nat.max_eq_left (Nat.le_of_not_le h)]⟩

end BooleanComplexityQuartet
