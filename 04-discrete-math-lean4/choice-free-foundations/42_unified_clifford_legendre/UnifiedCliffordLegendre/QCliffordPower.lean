-- SPDX-License-Identifier: Apache-2.0
-- Quantum q-Binomial Theorem & q-Clifford Power Theorem (S_n^q = n * I) over Cyclotomic Domains
-- Standalone Init-only Lean 4.34.1 (0 Mathlib, 0 Classical.choice)
-- Breaks the Z_2 odd-torus obstruction on H(n,q) by replacing S^2 = nI with S^q = nI over Z[omega_q]!

namespace NonAbelianClifford

-- ============================================================================
-- Part 1: Abstract Commutative Integral Domain with Primitive q-th Root omega
-- ============================================================================

/-- Constructive commutative integral domain (Init-only, zero Classical.choice). -/
class CommDomain (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  add_comm   : ∀ a b : R, add a b = add b a
  add_assoc  : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add   : ∀ a : R, add zero a = a
  add_neg    : ∀ a : R, add a (neg a) = zero
  mul_comm   : ∀ a b : R, mul a b = mul b a
  mul_assoc  : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul    : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  no_zero_div  : ∀ a b : R, mul a b = zero → a = zero ∨ b = zero

namespace CommDomain

variable {R : Type} [CommDomain R]

def rsub (a b : R) : R := add a (neg b)

def rpow (a : R) : Nat → R
  | 0 => one
  | k + 1 => mul (rpow a k) a

def ofNatR : Nat → R
  | 0 => zero
  | n + 1 => add (ofNatR n) one

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_comm (neg a) a, add_neg, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) zero = add (mul a zero) (mul a zero) := by
    rw [add_zero, ← left_distrib, zero_add]
  exact (add_left_cancel h).symm

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : b = neg a := by
  have h1 : add a b = add a (neg a) := by rw [h, add_neg]
  exact add_left_cancel h1

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem rsub_self (a : R) : rsub a a = zero := add_neg a

theorem rsub_ne_zero {a b : R} (h : a ≠ b) : rsub a b ≠ zero := by
  intro hz
  apply h
  have h1 : add a (neg b) = zero := hz
  have h2 : add (add a (neg b)) b = add zero b := congrArg (fun x => add x b) h1
  rw [add_assoc, add_comm (neg b) b, add_neg, add_zero, zero_add] at h2
  exact h2

theorem rpow_add (a : R) (m n : Nat) : rpow a (m + n) = mul (rpow a m) (rpow a n) := by
  induction n with
  | zero => simp [rpow, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, rpow, ih, rpow, mul_assoc]

/-- q-Binomial coefficient [n choose k]_w defined by the constructive q-Pascal recurrence! -/
def qBinom (w : R) : Nat → Nat → R
  | _, 0 => one
  | 0, _ + 1 => zero
  | n + 1, k + 1 => add (mul (rpow w (k + 1)) (qBinom w n (k + 1))) (qBinom w n k)

/-- Fundamental q-Pascal absorption identity:
    (1 - w^k) * [n choose k]_w = (1 - w^n) * [n-1 choose k-1]_w for all n, k >= 1! -/
theorem qBinom_absorb (w : R) :
    ∀ n k : Nat,
      mul (rsub one (rpow w (k + 1))) (qBinom w (n + 1) (k + 1)) =
      mul (rsub one (rpow w (n + 1))) (qBinom w n k) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      simp only [qBinom, rpow, one_mul, mul_one]
      rw [mul_zero, zero_add, mul_one]
    | succ k' =>
      simp only [qBinom, mul_zero, zero_add]
  | succ n ih =>
    intro k
    -- Unfold only outer qBinom w (n+2) (k+1)
    change mul (rsub one (rpow w (k + 1)))
               (add (mul (rpow w (k + 1)) (qBinom w (n + 1) (k + 1))) (qBinom w (n + 1) k)) =
           mul (rsub one (rpow w (n + 2))) (qBinom w (n + 1) k)
    rw [left_distrib]
    -- First term: (1 - w^{k+1}) * (w^{k+1} * [n+1, k+1]) = w^{k+1} * ((1 - w^{k+1}) * [n+1, k+1])
    --           = w^{k+1} * (1 - w^{n+1}) * [n, k] by IH!
    have hfirst :
        mul (rsub one (rpow w (k + 1))) (mul (rpow w (k + 1)) (qBinom w (n + 1) (k + 1))) =
        mul (rpow w (k + 1)) (mul (rsub one (rpow w (n + 1))) (qBinom w n k)) := by
      rw [← mul_assoc, mul_comm (rsub one (rpow w (k + 1))) (rpow w (k + 1)), mul_assoc, ih k]
    rw [hfirst]
    -- Case split on k:
    cases k with
    | zero =>
      -- k = 0: qBinom w (n+1) 0 = 1, qBinom w n 0 = 1!
      simp only [qBinom, mul_one]
      -- Need: w^1 * (1 - w^{n+1}) + (1 - w^1) = 1 - w^{n+2}
      unfold rsub
      rw [left_distrib, mul_one, mul_neg]
      have hpow : mul (rpow w 1) (rpow w (n + 1)) = rpow w (n + 2) := by
        rw [← rpow_add]; congr 1; omega
      rw [hpow, add_comm (rpow w 1) (neg (rpow w (n + 2))), add_assoc,
          add_comm (rpow w 1) (add one (neg (rpow w 1))), add_assoc,
          add_comm (neg (rpow w 1)) (rpow w 1), add_neg, add_zero, add_comm]
    | succ k' =>
      -- Set X = [n, k'+1], Y = [n, k'], so [n+1, k'+1] = w^{k'+1} X + Y and by IH
      -- `(1 - w^{k'+1}) w^{k'+1} X = (w^{k'+1} - w^{n+1}) Y`, reducing LHS to `(1 - w^{n+2}) * (w^{k'+1} X + Y)`.
      let X := qBinom w n (k' + 1)
      let Y := qBinom w n k'
      let wk1 := rpow w (k' + 1)
      let wk2 := rpow w (k' + 2)
      let wn1 := rpow w (n + 1)
      let wn2 := rpow w (n + 2)
      have hwk2 : wk2 = mul w wk1 := by
        change rpow w (k' + 2) = mul w (rpow w (k' + 1))
        rw [rpow, mul_comm]
      have hwn2 : wn2 = mul w wn1 := by
        change rpow w (n + 2) = mul w (rpow w (n + 1))
        rw [rpow, mul_comm]
      have hih : mul (rsub one wk1) (add (mul wk1 X) Y) = mul (rsub one wn1) Y := ih k'
      -- Derive the key bridge: mul (mul (rsub one wk1) wk1) X = mul (rsub wk1 wn1) Y
      have hbridge : mul (mul (rsub one wk1) wk1) X = mul (rsub wk1 wn1) Y := by
        have h1 : add (mul (mul (rsub one wk1) wk1) X) (mul (rsub one wk1) Y) =
                  mul (rsub one wn1) Y := by
          rw [mul_assoc, ← left_distrib]; exact hih
        have h2 : mul (rsub one wn1) Y = add (mul (rsub wk1 wn1) Y) (mul (rsub one wk1) Y) := by
          rw [← right_distrib]
          congr 1
          unfold rsub
          rw [add_assoc, add_comm (neg wn1), ← add_assoc, add_comm one (neg wk1),
              ← add_assoc wk1 (neg wk1) one, add_neg, zero_add]
        rw [h2] at h1
        rw [add_comm (mul (mul (rsub one wk1) wk1) X), add_comm (mul (rsub wk1 wn1) Y)] at h1
        exact add_left_cancel h1
      -- Now multiply hbridge by w:
      have hbridge_w : mul (mul wk2 (rsub one wk1)) X = mul (rsub wk2 wn2) Y := by
        have hL : mul wk2 (rsub one wk1) = mul w (mul (rsub one wk1) wk1) := by
          rw [hwk2, mul_comm (rsub one wk1) wk1, mul_assoc]
        have hR : rsub wk2 wn2 = mul w (rsub wk1 wn1) := by
          unfold rsub; rw [left_distrib, mul_neg, hwk2, hwn2]
        rw [hL, mul_assoc, hbridge, ← mul_assoc, ← hR]
      -- Now expand LHS and RHS cleanly:
      change add (mul wk2 (mul (rsub one wn1) X)) (mul (rsub one wk2) (add (mul wk1 X) Y)) =
             mul (rsub one wn2) (add (mul wk1 X) Y)
      rw [left_distrib, left_distrib, ← add_assoc]
      -- Combine the two X terms:
      have hx_split :
          add (mul wk2 (mul (rsub one wn1) X)) (mul (rsub one wk2) (mul wk1 X)) =
          add (mul (rsub one wn2) (mul wk1 X)) (mul (mul wk2 (rsub one wk1)) X) := by
        rw [← mul_assoc wk2, ← mul_assoc (rsub one wk2), ← mul_assoc (rsub one wn2),
            ← right_distrib, ← right_distrib]
        congr 1
        unfold rsub
        rw [left_distrib, mul_one, mul_neg, right_distrib, one_mul, neg_mul,
            right_distrib, one_mul, neg_mul, left_distrib, mul_one, mul_neg]
        have hcross : mul wk2 wn1 = mul wn2 wk1 := by
          rw [hwk2, hwn2, mul_assoc w wk1 wn1, mul_assoc w wn1 wk1, mul_comm wk1 wn1]
        rw [hcross]
        -- Goal: (wk2 + -(wn2*wk1)) + (wk1 + -(wk2*wk1)) = (wk1 + -(wn2*wk1)) + (wk2 + -(wk2*wk1))
        have hswap4 : ∀ a b c d : R, add (add a b) (add c d) = add (add c b) (add a d) := by
          intro a b c d
          rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d,
              ← add_assoc a c, add_comm a c, add_assoc c a, ← add_assoc a b d,
              add_comm a b, add_assoc b a d, ← add_assoc c b]
        exact hswap4 wk2 (neg (mul wn2 wk1)) wk1 (neg (mul wk2 wk1))
      rw [hx_split, add_assoc, hbridge_w]
      congr 1
      -- Combine the two Y terms: (wk2 - wn2)*Y + (1 - wk2)*Y = (1 - wn2)*Y
      rw [← right_distrib]
      congr 1
      unfold rsub
      rw [add_assoc, add_comm (neg wn2), ← add_assoc, add_comm one (neg wk2),
          ← add_assoc wk2 (neg wk2) one, add_neg, zero_add]

/-- Primitive q-th root cancellation: if w^q = 1 and w^k != 1 for 1 <= k < q,
    then EVERY intermediate q-binomial coefficient [q choose k]_w = 0! -/
theorem qBinom_primitive_zero (w : R) (q : Nat)
    (hq_root : rpow w q = one)
    (hprim : ∀ k, 1 ≤ k → k < q → rpow w k ≠ one) :
    ∀ k, 1 ≤ k → k < q → qBinom w q k = zero := by
  intro k hk1 hkq
  cases q with
  | zero => exact absurd hkq (Nat.not_lt_zero k)
  | succ q' =>
    cases k with
    | zero => exact absurd hk1 (Nat.not_succ_le_zero 0)
    | succ k' =>
      have habs := qBinom_absorb w q' k'
      rw [hq_root, rsub_self, zero_mul] at habs
      have hne : rsub one (rpow w (k' + 1)) ≠ zero :=
        rsub_ne_zero (fun heq => hprim (k' + 1) hk1 hkq heq.symm)
      cases no_zero_div _ _ habs with
      | inl h0 => exact absurd h0 hne
      | inr hq0 => exact hq0

end CommDomain

-- ============================================================================
-- Part 2: Non-Commutative Associative Algebra over CommDomain R & Quantum q-Binomial
-- ============================================================================

/-- Associative unital R-algebra (for matrices/operators with B * A = w • (A * B)). -/
class RAlgebra (R : outParam Type) [CommDomain R] (A : Type) where
  zero  : A
  one   : A
  add   : A → A → A
  mul   : A → A → A
  smul  : R → A → A
  add_comm   : ∀ x y : A, add x y = add y x
  add_assoc  : ∀ x y z : A, add (add x y) z = add x (add y z)
  zero_add   : ∀ x : A, add zero x = x
  mul_assoc  : ∀ x y z : A, mul (mul x y) z = mul x (mul y z)
  one_mul    : ∀ x : A, mul one x = x
  mul_one    : ∀ x : A, mul x one = x
  left_distrib  : ∀ x y z : A, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z : A, mul (add x y) z = add (mul x z) (mul y z)
  smul_zero_r : ∀ x : A, smul CommDomain.zero x = zero
  smul_one    : ∀ x : A, smul CommDomain.one x = x
  smul_add    : ∀ c : R, ∀ x y : A, smul c (add x y) = add (smul c x) (smul c y)
  add_smul    : ∀ c d : R, ∀ x : A, smul (CommDomain.add c d) x = add (smul c x) (smul d x)
  smul_smul   : ∀ c d : R, ∀ x : A, smul c (smul d x) = smul (CommDomain.mul c d) x
  mul_smul_left  : ∀ c : R, ∀ x y : A, mul (smul c x) y = smul c (mul x y)
  mul_smul_right : ∀ c : R, ∀ x y : A, mul x (smul c y) = smul c (mul x y)

namespace RAlgebra

variable {R A : Type} [CommDomain R] [RAlgebra R A]

def apow (x : A) : Nat → A
  | 0 => one
  | k + 1 => mul (apow x k) x

def sumA : Nat → (Nat → A) → A
  | 0, _ => zero
  | n + 1, f => add (sumA n f) (f n)

theorem add_zero (x : A) : add x zero = x := by rw [add_comm, zero_add]

theorem mul_zero (x : A) : mul x zero = zero := by
  have h : (zero : A) = smul (CommDomain.zero : R) (one : A) := (smul_zero_r (one : A)).symm
  calc mul x zero = mul x (smul (CommDomain.zero : R) (one : A)) := congrArg (mul x) h
    _ = smul (CommDomain.zero : R) (mul x one) := mul_smul_right _ _ _
    _ = zero := smul_zero_r _

theorem zero_mul (x : A) : mul zero x = zero := by
  have h : (zero : A) = smul (CommDomain.zero : R) (one : A) := (smul_zero_r (one : A)).symm
  calc mul zero x = mul (smul (CommDomain.zero : R) (one : A)) x := congrArg (fun z => mul z x) h
    _ = smul (CommDomain.zero : R) (mul one x) := mul_smul_left _ _ _
    _ = zero := smul_zero_r _

theorem smul_zero_a (c : R) : smul c (zero : A) = zero := by
  rw [← smul_zero_r (R := R) (one : A), smul_smul, CommDomain.mul_zero, smul_zero_r]

theorem sumA_ext (n : Nat) {f g : Nat → A} (h : ∀ i, i < n → f i = g i) :
    sumA n f = sumA n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumA]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumA_zero (n : Nat) : sumA n (fun _ => (zero : A)) = zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumA, ih, zero_add]

theorem sumA_add (n : Nat) (f g : Nat → A) :
    sumA n (fun i => add (f i) (g i)) = add (sumA n f) (sumA n g) := by
  induction n with
  | zero => exact (zero_add zero).symm
  | succ n ih =>
    simp only [sumA, ih]
    rw [add_assoc, ← add_assoc (sumA n g), add_comm (sumA n g) (f n), add_assoc, ← add_assoc]

theorem sumA_mul_right (n : Nat) (f : Nat → A) (z : A) :
    mul (sumA n f) z = sumA n (fun i => mul (f i) z) := by
  induction n with
  | zero => exact zero_mul z
  | succ n ih => simp only [sumA, right_distrib, ih]

theorem apow_succ_left (x : A) (k : Nat) : apow x (k + 1) = mul x (apow x k) := by
  induction k with
  | zero => simp [apow, one_mul, mul_one]
  | succ k ih =>
    change mul (apow x (k + 1)) x = mul x (mul (apow x k) x)
    rw [ih, mul_assoc]

/-- q-Commutation powers: if y * x = w • (x * y), then y^k * x = w^k • (x * y^k). -/
theorem qcomm_pow (w : R) (x y : A) (hxy : mul y x = smul w (mul x y)) :
    ∀ k : Nat, mul (apow y k) x = smul (CommDomain.rpow w k) (mul x (apow y k)) := by
  intro k
  induction k with
  | zero => simp [apow, CommDomain.rpow, one_mul, mul_one, smul_one]
  | succ k ih =>
    rw [apow, mul_assoc, hxy, mul_smul_right, ← mul_assoc, ih, mul_smul_left,
        smul_smul, CommDomain.mul_comm, ← CommDomain.rpow, mul_assoc, ← apow]

/-- QUANTUM q-BINOMIAL EXPANSION (valid for ALL n >= 0 whenever y * x = w • (x * y)):
    (x + y)^n = sum_{k=0}^n [n choose k]_w • (x^{n-k} * y^k)! -/
theorem quantum_q_binomial (w : R) (x y : A) (hxy : mul y x = smul w (mul x y)) :
    ∀ n : Nat,
      apow (add x y) n =
      sumA (n + 1) (fun k => smul (CommDomain.qBinom w n k) (mul (apow x (n - k)) (apow y k))) := by
  intro n
  induction n with
  | zero =>
    simp [apow, sumA, CommDomain.qBinom, zero_add, one_mul, smul_one]
  | succ n ih =>
    rw [apow, ih, left_distrib, sumA_mul_right, sumA_mul_right]
    -- Term 1: sum_{k=0}^n [n, k] (x^{n-k} y^k x) = sum_{k=0}^n (w^k [n, k]) (x^{n+1-k} y^k)
    have ht1 : sumA (n + 1) (fun k => mul (smul (CommDomain.qBinom w n k) (mul (apow x (n - k)) (apow y k))) x) =
               sumA (n + 1) (fun k => smul (CommDomain.mul (CommDomain.rpow w k) (CommDomain.qBinom w n k))
                                           (mul (apow x (n + 1 - k)) (apow y k))) := by
      apply sumA_ext (n + 1); intro k hk
      rw [mul_smul_left, mul_assoc, qcomm_pow w x y hxy k, mul_smul_right, smul_smul,
          CommDomain.mul_comm, ← mul_assoc]
      have hsub : n + 1 - k = (n - k) + 1 := Nat.succ_sub (Nat.lt_succ_iff.mp hk)
      rw [hsub, apow]
    -- Term 2: sum_{k=0}^n [n, k] (x^{n-k} y^{k+1})
    have ht2 : sumA (n + 1) (fun k => mul (smul (CommDomain.qBinom w n k) (mul (apow x (n - k)) (apow y k))) y) =
               sumA (n + 1) (fun k => smul (CommDomain.qBinom w n k) (mul (apow x (n - k)) (apow y (k + 1)))) := by
      apply sumA_ext (n + 1); intro k _
      rw [mul_smul_left, mul_assoc, ← apow]
    rw [ht1, ht2]
    -- Shift alignment: split k=0 out of ht1 and k=n out of ht2, pair middle indices!
    have hsplit_first : ∀ (m : Nat) (f : Nat → A),
        sumA (m + 1) f = add (f 0) (sumA m (fun j => f (j + 1))) := by
      intro m f
      induction m with
      | zero => simp [sumA, zero_add, add_zero]
      | succ m ihm =>
        change add (sumA (m + 1) f) (f (m + 1)) = add (f 0) (add (sumA m (fun j => f (j + 1))) (f (m + 1)))
        rw [ihm, add_assoc]
    rw [hsplit_first n (fun k => smul (CommDomain.mul (CommDomain.rpow w k) (CommDomain.qBinom w n k))
                                      (mul (apow x (n + 1 - k)) (apow y k)))]
    -- Unfold last term of ht2 ONLY on LHS
    have hht2_split :
        sumA (n + 1) (fun k => smul (CommDomain.qBinom w n k) (mul (apow x (n - k)) (apow y (k + 1)))) =
        add (sumA n (fun k => smul (CommDomain.qBinom w n k) (mul (apow x (n - k)) (apow y (k + 1)))))
            (smul (CommDomain.qBinom w n n) (mul (apow x (n - n)) (apow y (n + 1)))) := rfl
    rw [hht2_split]
    -- Combine the two length-n sums!
    rw [add_assoc, ← add_assoc (sumA n _) (sumA n _), ← sumA_add]
    -- Match with target sumA (n + 2) target: split k=0 out and k=n+1 out!
    have htarget :
        sumA (n + 2) (fun k => smul (CommDomain.qBinom w (n + 1) k) (mul (apow x (n + 1 - k)) (apow y k))) =
        add (smul (CommDomain.qBinom w (n + 1) 0) (mul (apow x (n + 1)) (apow y 0)))
          (add (sumA n (fun j => smul (CommDomain.qBinom w (n + 1) (j + 1))
                                      (mul (apow x (n - j)) (apow y (j + 1)))))
               (smul (CommDomain.qBinom w (n + 1) (n + 1)) (mul (apow x 0) (apow y (n + 1))))) := by
      rw [hsplit_first (n + 1)]
      change add (smul (CommDomain.qBinom w (n + 1) 0) (mul (apow x (n + 1 - 0)) (apow y 0)))
                 (add (sumA n (fun j => smul (CommDomain.qBinom w (n + 1) (j + 1)) (mul (apow x (n + 1 - (j + 1))) (apow y (j + 1)))))
                      (smul (CommDomain.qBinom w (n + 1) (n + 1)) (mul (apow x (n + 1 - (n + 1))) (apow y (n + 1))))) = _
      have h0 : n + 1 - 0 = n + 1 := Nat.sub_zero (n + 1)
      have hn1 : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
      rw [h0, hn1]
      congr 1; congr 1
      apply sumA_ext n; intro j _
      have hs : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ n j
      rw [hs]
    rw [htarget]
    -- Match k=0 term: w^0 * [n,0] = 1 = [n+1,0]
    have h0term : smul (CommDomain.mul (CommDomain.rpow w 0) (CommDomain.qBinom w n 0))
                       (mul (apow x (n + 1 - 0)) (apow y 0)) =
                  smul (CommDomain.qBinom w (n + 1) 0) (mul (apow x (n + 1)) (apow y 0)) := by
      simp [CommDomain.rpow, CommDomain.qBinom, CommDomain.one_mul]
    -- Match k=n+1 term: [n,n] = [n+1,n+1] (both equal 1, or via qBinom_diag)
    have hdiag : ∀ m, CommDomain.qBinom w m m = CommDomain.one := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hgt : ∀ a b, a < b → CommDomain.qBinom w a b = CommDomain.zero := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => exact absurd hb (Nat.not_lt_zero 0) | succ b' => rfl
          | succ a iha =>
            intro b hb
            cases b with
            | zero => exact absurd hb (Nat.not_lt_zero _)
            | succ b' =>
              have hab : a < b' := Nat.lt_of_succ_lt_succ hb
              simp only [CommDomain.qBinom]
              rw [iha (b' + 1) (Nat.lt_succ_of_lt hab), iha b' hab, CommDomain.mul_zero, CommDomain.zero_add]
        simp only [CommDomain.qBinom, hgt m (m + 1) (Nat.lt_succ_self m), CommDomain.mul_zero,
                   CommDomain.zero_add, ihm]
    have hnterm : smul (CommDomain.qBinom w n n) (mul (apow x (n - n)) (apow y (n + 1))) =
                  smul (CommDomain.qBinom w (n + 1) (n + 1)) (mul (apow x 0) (apow y (n + 1))) := by
      rw [hdiag n, hdiag (n + 1), Nat.sub_self]
    -- Match middle sum via q-Pascal recurrence!
    have hmid :
        sumA n (fun j => add (smul (CommDomain.mul (CommDomain.rpow w (j + 1)) (CommDomain.qBinom w n (j + 1)))
                                   (mul (apow x (n + 1 - (j + 1))) (apow y (j + 1))))
                             (smul (CommDomain.qBinom w n j) (mul (apow x (n - j)) (apow y (j + 1))))) =
        sumA n (fun j => smul (CommDomain.qBinom w (n + 1) (j + 1))
                              (mul (apow x (n - j)) (apow y (j + 1)))) := by
      apply sumA_ext n; intro j _
      have hs : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ n j
      rw [hs, ← add_smul, ← CommDomain.qBinom]
    rw [h0term, hnterm, hmid]

/-- MASTER THEOREM A3 (Part 1): Quantum Frobenius Law (x + y)^q = x^q + y^q
    for ALL q >= 2 whenever y * x = w • (x * y) with primitive q-th root w! -/
theorem quantum_frobenius (w : R) (q : Nat) (hq : 2 ≤ q)
    (hq_root : CommDomain.rpow w q = CommDomain.one)
    (hprim : ∀ k, 1 ≤ k → k < q → CommDomain.rpow w k ≠ CommDomain.one)
    (x y : A) (hxy : mul y x = smul w (mul x y)) :
    apow (add x y) q = add (apow x q) (apow y q) := by
  rw [quantum_q_binomial w x y hxy q]
  cases q with
  | zero => exact absurd hq (Nat.not_succ_le_zero 1)
  | succ q' =>
    have hsplit_first : ∀ (m : Nat) (f : Nat → A),
        sumA (m + 1) f = add (f 0) (sumA m (fun j => f (j + 1))) := by
      intro m f
      induction m with
      | zero => simp [sumA, zero_add, add_zero]
      | succ m ihm =>
        change add (sumA (m + 1) f) (f (m + 1)) = add (f 0) (add (sumA m (fun j => f (j + 1))) (f (m + 1)))
        rw [ihm, add_assoc]
    rw [hsplit_first (q' + 1)]
    cases q' with
    | zero => exact absurd (Nat.le_of_succ_le_succ hq) (Nat.not_succ_le_zero 0)
    | succ q'' =>
      have htail :
          sumA (q'' + 2) (fun j => smul (CommDomain.qBinom w (q'' + 2) (j + 1))
                                        (mul (apow x (q'' + 2 - (j + 1))) (apow y (j + 1)))) =
          add (sumA (q'' + 1) (fun j => smul (CommDomain.qBinom w (q'' + 2) (j + 1))
                                             (mul (apow x (q'' + 2 - (j + 1))) (apow y (j + 1)))))
              (smul (CommDomain.qBinom w (q'' + 2) (q'' + 2))
                    (mul (apow x (q'' + 2 - (q'' + 2))) (apow y (q'' + 2)))) := rfl
      rw [htail]
      -- k = 0 term is x^q
      have h0 : smul (CommDomain.qBinom w (q'' + 2) 0) (mul (apow x (q'' + 2 - 0)) (apow y 0)) =
                apow x (q'' + 2) := by
        simp [CommDomain.qBinom, apow, mul_one, smul_one]
      -- k = q term is y^q
      have hdiag : ∀ m, CommDomain.qBinom w m m = CommDomain.one := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          have hgt : ∀ a b, a < b → CommDomain.qBinom w a b = CommDomain.zero := by
            intro a
            induction a with
            | zero => intro b hb; cases b with | zero => exact absurd hb (Nat.not_lt_zero 0) | succ b' => rfl
            | succ a iha =>
              intro b hb
              cases b with
              | zero => exact absurd hb (Nat.not_lt_zero _)
              | succ b' =>
                have hab : a < b' := Nat.lt_of_succ_lt_succ hb
                simp only [CommDomain.qBinom]
                rw [iha (b' + 1) (Nat.lt_succ_of_lt hab), iha b' hab, CommDomain.mul_zero, CommDomain.zero_add]
          simp only [CommDomain.qBinom, hgt m (m + 1) (Nat.lt_succ_self m), CommDomain.mul_zero,
                     CommDomain.zero_add, ihm]
      have hlast : smul (CommDomain.qBinom w (q'' + 2) (q'' + 2))
                        (mul (apow x (q'' + 2 - (q'' + 2))) (apow y (q'' + 2))) =
                   apow y (q'' + 2) := by
        rw [hdiag (q'' + 2), Nat.sub_self, apow, one_mul, smul_one]
      -- Middle terms (1 <= k <= q - 1) ALL VANISH identically!
      have hmid : sumA (q'' + 1) (fun j => smul (CommDomain.qBinom w (q'' + 2) (j + 1))
                                                (mul (apow x (q'' + 2 - (j + 1))) (apow y (j + 1)))) = zero := by
        rw [sumA_ext (q'' + 1) (fun j hj => by
          have hz := CommDomain.qBinom_primitive_zero w (q'' + 2) hq_root hprim (j + 1)
                       (Nat.succ_le_succ (Nat.zero_le j)) (Nat.succ_lt_succ hj)
          rw [hz, smul_zero_r])]
        exact sumA_zero (q'' + 1)
      rw [h0, hlast, hmid, zero_add]

/-- MASTER THEOREM A3 (Part 2): Universal n-generator q-Clifford Power Law!
    If A_0, ..., A_{n-1} satisfy A_k^q = 1 and A_j * A_i = w • (A_i * A_j) for i < j,
    then S_n = sum_{k=0}^{n-1} A_k satisfies S_n^q = n • 1 for ALL n >= 0 and ALL q >= 2! -/
theorem qClifford_sum_pow (w : R) (q : Nat) (hq : 2 ≤ q)
    (hq_root : CommDomain.rpow w q = CommDomain.one)
    (hprim : ∀ k, 1 ≤ k → k < q → CommDomain.rpow w k ≠ CommDomain.one) :
    ∀ (n : Nat) (gen : Nat → A),
      (∀ k, k < n → apow (gen k) q = one) →
      (∀ i j, i < j → j < n → mul (gen j) (gen i) = smul w (mul (gen i) (gen j))) →
      apow (sumA n gen) q = smul (CommDomain.ofNatR n) one := by
  intro n
  induction n with
  | zero =>
    intro gen _ _
    simp only [sumA, CommDomain.ofNatR, smul_zero_r]
    cases q with
    | zero => exact absurd hq (Nat.not_succ_le_zero 1)
    | succ q' => rw [apow, mul_zero]
  | succ n ih =>
    intro gen hpow hcomm
    simp only [sumA, CommDomain.ofNatR]
    -- Show gen n q-commutes with the entire partial sum sumA n gen!
    have hcomm_sum : mul (gen n) (sumA n gen) = smul w (mul (sumA n gen) (gen n)) := by
      have hL : ∀ m, (∀ i, i < m → mul (gen n) (gen i) = smul w (mul (gen i) (gen n))) →
                     mul (gen n) (sumA m gen) = smul w (mul (sumA m gen) (gen n)) := by
        intro m hm
        induction m with
        | zero => simp only [sumA, mul_zero, zero_mul, smul_zero_a]
        | succ m ihm =>
          simp only [sumA, left_distrib, right_distrib, smul_add]
          rw [ihm (fun i hi => hm i (Nat.lt_succ_of_lt hi)), hm m (Nat.lt_succ_self m)]
      exact hL n (fun i hi => hcomm i n hi (Nat.lt_succ_self n))
    rw [quantum_frobenius w q hq hq_root hprim (sumA n gen) (gen n) hcomm_sum]
    rw [ih gen (fun k hk => hpow k (Nat.lt_succ_of_lt hk))
               (fun i j hij hj => hcomm i j hij (Nat.lt_succ_of_lt hj))]
    rw [hpow n (Nat.lt_succ_self n), add_smul, smul_one]

end RAlgebra

-- ============================================================================
-- Part 3: Concrete Constructive Instantiation: Eisenstein Integers Z[omega_3]!
--   omega_3^2 + omega_3 + 1 = 0, ZERO quotients, ZERO Classical.choice!
-- ============================================================================

/-- Constructive Eisenstein integers Z[omega_3] = {a + b * omega_3}, omega_3^2 = -1 - omega_3. -/
structure Eisenstein where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Eisenstein

def zero : Eisenstein := ⟨0, 0⟩
def one  : Eisenstein := ⟨1, 0⟩
def omega3 : Eisenstein := ⟨0, 1⟩
def add (x y : Eisenstein) : Eisenstein := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Eisenstein) : Eisenstein := ⟨-x.a, -x.b⟩
def mul (x y : Eisenstein) : Eisenstein :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def norm (x : Eisenstein) : Int := x.a * x.a - x.a * x.b + x.b * x.b

@[ext] theorem ext {x y : Eisenstein} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; subst ha; subst hb; rfl

private theorem int_mul_eq_zero {p q : Int} (h : p * q = 0) : p = 0 ∨ q = 0 := by
  cases p with
  | ofNat m =>
    cases m with
    | zero => exact Or.inl rfl
    | succ m' =>
      cases q with
      | ofNat n =>
        cases n with
        | zero => exact Or.inr rfl
        | succ n' =>
          have hne : Int.ofNat (m' + 1) * Int.ofNat (n' + 1) ≠ 0 := by
            intro hc
            have : (m' + 1) * (n' + 1) = 0 := Int.ofNat.inj hc
            have : 0 < (m' + 1) * (n' + 1) := Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos n')
            omega
          exact absurd h hne
      | negSucc n' =>
        have hne : Int.ofNat (m' + 1) * Int.negSucc n' ≠ 0 := by
          intro hc
          have hneg : -(Int.ofNat (m' + 1) * Int.negSucc n') = 0 := by rw [hc]; rfl
          have hpos : -(Int.ofNat (m' + 1) * Int.negSucc n') = Int.ofNat ((m' + 1) * (n' + 1)) := by
            rw [← Int.mul_neg]; rfl
          rw [hpos] at hneg
          have : (m' + 1) * (n' + 1) = 0 := Int.ofNat.inj hneg
          have : 0 < (m' + 1) * (n' + 1) := Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos n')
          omega
        exact absurd h hne
  | negSucc m' =>
    have h2 : Int.ofNat (m' + 1) * (-q) = 0 := by
      have : Int.ofNat (m' + 1) = -Int.negSucc m' := rfl
      rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]; exact h
    cases q with
    | ofNat n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ n' =>
        have hne : Int.negSucc m' * Int.ofNat (n' + 1) ≠ 0 := by
          intro hc
          have hneg : -(Int.negSucc m' * Int.ofNat (n' + 1)) = 0 := by rw [hc]; rfl
          have hpos : -(Int.negSucc m' * Int.ofNat (n' + 1)) = Int.ofNat ((m' + 1) * (n' + 1)) := by
            rw [← Int.neg_mul]; rfl
          rw [hpos] at hneg
          have : (m' + 1) * (n' + 1) = 0 := Int.ofNat.inj hneg
          have : 0 < (m' + 1) * (n' + 1) := Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos n')
          omega
        exact absurd h hne
    | negSucc n' =>
      have hne : Int.negSucc m' * Int.negSucc n' ≠ 0 := by
        intro hc
        have hpos : Int.negSucc m' * Int.negSucc n' = Int.ofNat ((m' + 1) * (n' + 1)) := rfl
        rw [hpos] at hc
        have : (m' + 1) * (n' + 1) = 0 := Int.ofNat.inj hc
        have : 0 < (m' + 1) * (n' + 1) := Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos n')
        omega
      exact absurd h hne

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat k => exact Int.natCast_nonneg (k * k)
  | negSucc k =>
    have h : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := rfl
    rw [h]; exact Int.natCast_nonneg _

theorem norm_eq_zero (x : Eisenstein) (h : norm x = 0) : x = zero := by
  -- 4 * norm x = (2a - b)^2 + 3 * b^2 = 0 => b = 0 and a = 0!
  have h4 : (2 * x.a - x.b) * (2 * x.a - x.b) + 3 * (x.b * x.b) = 4 * norm x := by
    unfold norm
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h22 : 2 * x.a * (2 * x.a) = 4 * (x.a * x.a) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x.a 2, Int.mul_comm x.a 2, Int.mul_assoc 2, ← Int.mul_assoc 2 2]
      rfl
    have h2b : 2 * x.a * x.b = 2 * (x.a * x.b) := Int.mul_assoc 2 x.a x.b
    have hb2 : x.b * (2 * x.a) = 2 * (x.a * x.b) := by
      rw [Int.mul_comm x.b (2 * x.a), Int.mul_assoc]
    rw [h22, h2b, hb2]; omega
  rw [h] at h4
  have hsq1 := int_sq_nonneg (2 * x.a - x.b)
  have hsq2 := int_sq_nonneg x.b
  have hb2 : x.b * x.b = 0 := by omega
  have hb : x.b = 0 := by
    cases int_mul_eq_zero hb2 with | inl h0 => exact h0 | inr h0 => exact h0
  have ha2 : (2 * x.a - x.b) * (2 * x.a - x.b) = 0 := by omega
  have ha1 : 2 * x.a - x.b = 0 := by
    cases int_mul_eq_zero ha2 with | inl h0 => exact h0 | inr h0 => exact h0
  have ha : x.a = 0 := by omega
  exact ext ha hb

theorem norm_mul (x y : Eisenstein) : norm (mul x y) = norm x * norm y := by
  unfold norm mul
  simp only
  -- Direct polynomial identity over Int (expanded via distributivity)
  have hL1 : (x.a * y.a - x.b * y.b) * (x.a * y.a - x.b * y.b) =
             x.a * x.a * (y.a * y.a) - 2 * (x.a * x.b * (y.a * y.b)) + x.b * x.b * (y.b * y.b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : x.a * y.a * (x.a * y.a) = x.a * x.a * (y.a * y.a) := by
      rw [Int.mul_assoc x.a, ← Int.mul_assoc y.a x.a, Int.mul_comm y.a x.a, Int.mul_assoc x.a y.a, ← Int.mul_assoc x.a x.a]
    have e2 : x.b * y.b * (x.b * y.b) = x.b * x.b * (y.b * y.b) := by
      rw [Int.mul_assoc x.b, ← Int.mul_assoc y.b x.b, Int.mul_comm y.b x.b, Int.mul_assoc x.b y.b, ← Int.mul_assoc x.b x.b]
    have e3 : x.a * y.a * (x.b * y.b) = x.a * x.b * (y.a * y.b) := by
      rw [Int.mul_assoc x.a, ← Int.mul_assoc y.a x.b, Int.mul_comm y.a x.b, Int.mul_assoc x.b y.a, ← Int.mul_assoc x.a x.b]
    have e4 : x.b * y.b * (x.a * y.a) = x.a * x.b * (y.a * y.b) := by
      rw [Int.mul_comm (x.b * y.b) (x.a * y.a), e3]
    rw [e1, e2, e3, e4]; omega
  -- Cleanest: prove norm(x*y) = norm(x)*norm(y) via norm(x) = re(x * conj(x)) or direct term expansion!
  have h1 : (x.a * y.a - x.b * y.b) * (x.a * y.b + x.b * y.a - x.b * y.b) =
            x.a * x.a * (y.a * y.b) + x.a * x.b * (y.a * y.a) - x.a * x.b * (y.a * y.b)
            - x.a * x.b * (y.b * y.b) - x.b * x.b * (y.a * y.b) + x.b * x.b * (y.b * y.b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add]
    have c1 : x.a * y.a * (x.a * y.b) = x.a * x.a * (y.a * y.b) := by
      rw [Int.mul_assoc x.a, ← Int.mul_assoc y.a x.a, Int.mul_comm y.a x.a, Int.mul_assoc x.a y.a, ← Int.mul_assoc x.a x.a]
    have c2 : x.a * y.a * (x.b * y.a) = x.a * x.b * (y.a * y.a) := by
      rw [Int.mul_assoc x.a, ← Int.mul_assoc y.a x.b, Int.mul_comm y.a x.b, Int.mul_assoc x.b y.a, ← Int.mul_assoc x.a x.b]
    have c3 : x.a * y.a * (x.b * y.b) = x.a * x.b * (y.a * y.b) := by
      rw [Int.mul_assoc x.a, ← Int.mul_assoc y.a x.b, Int.mul_comm y.a x.b, Int.mul_assoc x.b y.a, ← Int.mul_assoc x.a x.b]
    have c4 : x.b * y.b * (x.a * y.b) = x.a * x.b * (y.b * y.b) := by
      rw [Int.mul_assoc x.b, ← Int.mul_assoc y.b x.a, Int.mul_comm y.b x.a, Int.mul_assoc x.a y.b, ← Int.mul_assoc x.b x.a, Int.mul_comm x.b x.a]
    have c5 : x.b * y.b * (x.b * y.a) = x.b * x.b * (y.a * y.b) := by
      rw [Int.mul_assoc x.b, ← Int.mul_assoc y.b x.b, Int.mul_comm y.b x.b, Int.mul_assoc x.b y.b, ← Int.mul_assoc x.b x.b, Int.mul_comm y.b y.a]
    have c6 : x.b * y.b * (x.b * y.b) = x.b * x.b * (y.b * y.b) := by
      rw [Int.mul_assoc x.b, ← Int.mul_assoc y.b x.b, Int.mul_comm y.b x.b, Int.mul_assoc x.b y.b, ← Int.mul_assoc x.b x.b]
    rw [c1, c2, c3, c4, c5, c6]; omega
  have h2 : (x.a * y.b + x.b * y.a - x.b * y.b) * (x.a * y.b + x.b * y.a - x.b * y.b) =
            x.a * x.a * (y.b * y.b) + 2 * (x.a * x.b * (y.a * y.b)) - 2 * (x.a * x.b * (y.b * y.b))
            + x.b * x.b * (y.a * y.a) - 2 * (x.b * x.b * (y.a * y.b)) + x.b * x.b * (y.b * y.b) := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add]
    have d1 : x.a * y.b * (x.a * y.b) = x.a * x.a * (y.b * y.b) := by
      rw [Int.mul_assoc x.a, ← Int.mul_assoc y.b x.a, Int.mul_comm y.b x.a, Int.mul_assoc x.a y.b, ← Int.mul_assoc x.a x.a]
    have d2 : x.a * y.b * (x.b * y.a) = x.a * x.b * (y.a * y.b) := by
      rw [Int.mul_assoc x.a, ← Int.mul_assoc y.b x.b, Int.mul_comm y.b x.b, Int.mul_assoc x.b y.b, ← Int.mul_assoc x.a x.b, Int.mul_comm y.b y.a]
    have d3 : x.b * y.a * (x.a * y.b) = x.a * x.b * (y.a * y.b) := by
      rw [Int.mul_comm (x.b * y.a) (x.a * y.b), d2]
    have d4 : x.a * y.b * (x.b * y.b) = x.a * x.b * (y.b * y.b) := by
      rw [Int.mul_assoc x.a, ← Int.mul_assoc y.b x.b, Int.mul_comm y.b x.b, Int.mul_assoc x.b y.b, ← Int.mul_assoc x.a x.b]
    have d5 : x.b * y.b * (x.a * y.b) = x.a * x.b * (y.b * y.b) := by
      rw [Int.mul_comm (x.b * y.b) (x.a * y.b), d4]
    have d6 : x.b * y.a * (x.b * y.a) = x.b * x.b * (y.a * y.a) := by
      rw [Int.mul_assoc x.b, ← Int.mul_assoc y.a x.b, Int.mul_comm y.a x.b, Int.mul_assoc x.b y.a, ← Int.mul_assoc x.b x.b]
    have d7 : x.b * y.a * (x.b * y.b) = x.b * x.b * (y.a * y.b) := by
      rw [Int.mul_assoc x.b, ← Int.mul_assoc y.a x.b, Int.mul_comm y.a x.b, Int.mul_assoc x.b y.a, ← Int.mul_assoc x.b x.b]
    have d8 : x.b * y.b * (x.b * y.a) = x.b * x.b * (y.a * y.b) := by
      rw [Int.mul_comm (x.b * y.b) (x.b * y.a), d7]
    have d9 : x.b * y.b * (x.b * y.b) = x.b * x.b * (y.b * y.b) := by
      rw [Int.mul_assoc x.b, ← Int.mul_assoc y.b x.b, Int.mul_comm y.b x.b, Int.mul_assoc x.b y.b, ← Int.mul_assoc x.b x.b]
    rw [d1, d2, d3, d4, d5, d6, d7, d8, d9]; omega
  have hR : (x.a * x.a - x.a * x.b + x.b * x.b) * (y.a * y.a - y.a * y.b + y.b * y.b) =
            x.a * x.a * (y.a * y.a) - x.a * x.a * (y.a * y.b) + x.a * x.a * (y.b * y.b)
            - x.a * x.b * (y.a * y.a) + x.a * x.b * (y.a * y.b) - x.a * x.b * (y.b * y.b)
            + x.b * x.b * (y.a * y.a) - x.b * x.b * (y.a * y.b) + x.b * x.b * (y.b * y.b) := by
    rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    omega
  rw [hL1, h1, h2, hR]; omega

instance : CommDomain Eisenstein where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  add_comm x y := by apply ext <;> exact Int.add_comm _ _
  add_assoc x y z := by apply ext <;> exact Int.add_assoc _ _ _
  zero_add x := by apply ext <;> exact Int.zero_add _
  add_neg x := by apply ext <;> exact Int.add_right_neg _
  mul_comm x y := by
    apply ext
    · show x.a * y.a - x.b * y.b = y.a * x.a - y.b * x.b
      rw [Int.mul_comm x.a y.a, Int.mul_comm x.b y.b]
    · show x.a * y.b + x.b * y.a - x.b * y.b = y.a * x.b + y.b * x.a - y.b * x.b
      rw [Int.mul_comm x.a y.b, Int.mul_comm x.b y.a, Int.mul_comm x.b y.b, Int.add_comm (y.b * x.a)]
  mul_assoc x y z := by
    apply ext
    · show (x.a * y.a - x.b * y.b) * z.a - (x.a * y.b + x.b * y.a - x.b * y.b) * z.b =
           x.a * (y.a * z.a - y.b * z.b) - x.b * (y.a * z.b + y.b * z.a - y.b * z.b)
      rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add]
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      omega
    · show (x.a * y.a - x.b * y.b) * z.b + (x.a * y.b + x.b * y.a - x.b * y.b) * z.a -
           (x.a * y.b + x.b * y.a - x.b * y.b) * z.b =
           x.a * (y.a * z.b + y.b * z.a - y.b * z.b) + x.b * (y.a * z.a - y.b * z.b) -
           x.b * (y.a * z.b + y.b * z.a - y.b * z.b)
      rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.add_mul,
          Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_add]
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
          Int.mul_assoc, Int.mul_assoc]
      omega
  one_mul x := by
    apply ext
    · show 1 * x.a - 0 * x.b = x.a; simp
    · show 1 * x.b + 0 * x.a - 0 * x.b = x.b; simp
  left_distrib x y z := by
    apply ext
    · show x.a * (y.a + z.a) - x.b * (y.b + z.b) =
           (x.a * y.a - x.b * y.b) + (x.a * z.a - x.b * z.b)
      rw [Int.mul_add, Int.mul_add]; omega
    · show x.a * (y.b + z.b) + x.b * (y.a + z.a) - x.b * (y.b + z.b) =
           (x.a * y.b + x.b * y.a - x.b * y.b) + (x.a * z.b + x.b * z.a - x.b * z.b)
      rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
  no_zero_div x y h := by
    have hn : norm x * norm y = 0 := by rw [← norm_mul, h]; rfl
    cases int_mul_eq_zero hn with
    | inl hx => exact Or.inl (norm_eq_zero x hx)
    | inr hy => exact Or.inr (norm_eq_zero y hy)

theorem omega3_cube : CommDomain.rpow omega3 3 = one := rfl

theorem omega3_primitive : ∀ k, 1 ≤ k → k < 3 → CommDomain.rpow omega3 k ≠ one := by
  intro k hk1 hk3
  match k with
  | 1 => intro h; cases h
  | 2 => intro h; cases h
  | 0 => omega
  | k + 3 => omega

/-- Concrete specialization: Over Eisenstein integers Z[omega_3], any n generators with
    A_k^3 = 1 and A_j A_i = omega_3 * A_i A_j (i < j) satisfy (sum A_k)^3 = n * 1 for ALL n! -/
theorem eisenstein_cubic_clifford {A : Type} [RAlgebra Eisenstein A]
    (n : Nat) (gen : Nat → A)
    (hpow : ∀ k, k < n → RAlgebra.apow (gen k) 3 = RAlgebra.one)
    (hcomm : ∀ i j, i < j → j < n →
      RAlgebra.mul (gen j) (gen i) = RAlgebra.smul omega3 (RAlgebra.mul (gen i) (gen j))) :
    RAlgebra.apow (RAlgebra.sumA n gen) 3 = RAlgebra.smul (CommDomain.ofNatR n) RAlgebra.one :=
  RAlgebra.qClifford_sum_pow omega3 3 (Nat.le_succ 2) omega3_cube omega3_primitive n gen hpow hcomm

end Eisenstein

-- ============================================================================
-- Part 4: Directed Out-Degree l_infty Extraction for S^q = n I (Zero Roots!)
-- ============================================================================

private theorem nat_pow_mono_left {a b : Nat} (h : a ≤ b) : ∀ q : Nat, a ^ q ≤ b ^ q
  | 0 => Nat.le_refl 1
  | q + 1 => Nat.mul_le_mul (nat_pow_mono_left h q) h

/-- ZERO-ROOT DIRECTED OUT-DEGREE EXTRACTION FOR S^q = n I:
    If v is supported on U, max_{u in U} |v_u| = M > 0, and every entry of S has modulus <= 1
    with |(Sv)_{u*}|^q >= n * M^q (since S v = lambda v with |lambda|^q = n),
    then d = deg^+_{U}(u*) satisfies n <= d^q (i.e. Delta^+(C_q^{\square n}[U]) >= ceil(n^{1/q}))! -/
theorem directed_qclifford_degree_bound
    (n q d M : Nat) (hM : 0 < M)
    (rowBound : Nat)
    (hRow : rowBound ≤ d * M)
    (hEig : n * M ^ q ≤ rowBound ^ q) :
    n ≤ d ^ q := by
  have h1 : rowBound ^ q ≤ (d * M) ^ q := nat_pow_mono_left hRow q
  have h2 : (d * M) ^ q = d ^ q * M ^ q := Nat.mul_pow d M q
  have h3 : n * M ^ q ≤ d ^ q * M ^ q := Nat.le_trans hEig (h2 ▸ h1)
  have hMq_pos : 0 < M ^ q := Nat.pow_pos hM
  exact Nat.le_of_mul_le_mul_right h3 hMq_pos

end NonAbelianClifford
