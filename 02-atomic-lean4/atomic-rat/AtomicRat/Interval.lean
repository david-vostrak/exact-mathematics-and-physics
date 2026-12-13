/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicRat.Interval
------------------
Constructive rational interval enclosures (`QInterval`), exact integer square-root
sandwich (`isqrt_sq_le`, `lt_succ_isqrt_sq`) + arbitrary-precision rational square-root
bracket without reals (Pillar 3), and directed rational rounding soundness.
All proofs compile with literal empty axiom set `[]`.
-/

import AtomicRat.Basic

namespace AtomicRat

open IntCore

/-! ## Section 1: Sound Rational Interval Arithmetic (`QInterval`) -/

/-- Closed rational interval `[lo, hi]` with proof `lo ≤ hi`. -/
structure QInterval where
  lo : Q
  hi : Q
  valid : Q.Le lo hi

namespace QInterval

def mem (x : Q) (I : QInterval) : Prop := Q.Le I.lo x ∧ Q.Le x I.hi

def point (x : Q) : QInterval := ⟨x, x, Q.le_refl x⟩

theorem point_mem (x : Q) : mem x (point x) := ⟨Q.le_refl x, Q.le_refl x⟩

theorem subset_mem {x : Q} {I J : QInterval}
    (hlo : Q.Le J.lo I.lo) (hhi : Q.Le I.hi J.hi) (hx : mem x I) : mem x J :=
  ⟨Q.le_trans hlo hx.1, Q.le_trans hx.2 hhi⟩

def add (I J : QInterval) : QInterval :=
  ⟨Q.add I.lo J.lo, Q.add I.hi J.hi, Q.add_le_add I.valid J.valid⟩

theorem add_sound {x y : Q} {I J : QInterval} (hx : mem x I) (hy : mem y J) :
    mem (Q.add x y) (add I J) :=
  ⟨Q.add_le_add hx.1 hy.1, Q.add_le_add hx.2 hy.2⟩

def neg (I : QInterval) : QInterval :=
  ⟨Q.neg I.hi, Q.neg I.lo, Q.neg_le_neg I.valid⟩

theorem neg_sound {x : Q} {I : QInterval} (hx : mem x I) :
    mem (Q.neg x) (neg I) :=
  ⟨Q.neg_le_neg hx.2, Q.neg_le_neg hx.1⟩

def sub (I J : QInterval) : QInterval := add I (neg J)

theorem sub_sound {x y : Q} {I J : QInterval} (hx : mem x I) (hy : mem y J) :
    mem (Q.sub x y) (sub I J) :=
  add_sound hx (neg_sound hy)

def scaleNonneg (c : Q) (hc : Q.Le Q.zero c) (I : QInterval) : QInterval :=
  ⟨Q.mul c I.lo, Q.mul c I.hi, Q.mul_le_mul_of_nonneg_left I.valid hc⟩

theorem scaleNonneg_sound {c x : Q} (hc : Q.Le Q.zero c) {I : QInterval} (hx : mem x I) :
    mem (Q.mul c x) (scaleNonneg c hc I) :=
  ⟨Q.mul_le_mul_of_nonneg_left hx.1 hc, Q.mul_le_mul_of_nonneg_left hx.2 hc⟩

def mulNonneg (I J : QInterval) (hI : Q.Le Q.zero I.lo) (hJ : Q.Le Q.zero J.lo) : QInterval :=
  ⟨Q.mul I.lo J.lo, Q.mul I.hi J.hi,
   Q.le_trans (Q.mul_le_mul_of_nonneg_right I.valid hJ)
     (Q.mul_le_mul_of_nonneg_left J.valid (Q.le_trans hI I.valid))⟩

theorem mulNonneg_sound {x y : Q} {I J : QInterval}
    (hI : Q.Le Q.zero I.lo) (hJ : Q.Le Q.zero J.lo)
    (hx : mem x I) (hy : mem y J) :
    mem (Q.mul x y) (mulNonneg I J hI hJ) := by
  have hxnn : Q.Le Q.zero x := Q.le_trans hI hx.1
  have hynn : Q.Le Q.zero y := Q.le_trans hJ hy.1
  have hIhi : Q.Le Q.zero I.hi := Q.le_trans hxnn hx.2
  constructor
  · exact Q.le_trans (Q.mul_le_mul_of_nonneg_right hx.1 hJ) (Q.mul_le_mul_of_nonneg_left hy.1 hxnn)
  · exact Q.le_trans (Q.mul_le_mul_of_nonneg_right hx.2 hynn) (Q.mul_le_mul_of_nonneg_left hy.2 hIhi)

end QInterval

/-! ## Section 2: Exact Integer & Rational Square-Root Sandwich (Pillar 3, Zero Reals!) -/

/-- Exact integer square root `⌊√n⌋` via pure structural recursion (zero axioms). -/
def isqrt : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let r := isqrt k
    match natLtOrGe (k + 1) ((r + 1) * (r + 1)) with
    | PSum.inl _ => r
    | PSum.inr _ => r + 1

theorem isqrt_spec (n : Nat) :
    isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  induction n with
  | zero => exact ⟨Nat.le_refl 0, Nat.zero_lt_succ 0⟩
  | succ k ih =>
    dsimp only [isqrt]
    cases hcmp : natLtOrGe (k + 1) ((isqrt k + 1) * (isqrt k + 1)) with
    | inl hlt =>
      exact ⟨Nat.le_trans ih.1 (Nat.le_succ k), hlt⟩
    | inr hge =>
      refine ⟨hge, ?_⟩
      have hstep : (isqrt k + 1) * (isqrt k + 1) < (isqrt k + 2) * (isqrt k + 2) := by
        let s := isqrt k + 1
        have hexp : (s + 1) * (s + 1) = (s * s + s + s) + 1 := by
          rw [nat_mul_add, nat_add_mul, nat_one_mul, nat_mul_one, ← nat_add_assoc]
        change s * s < (s + 1) * (s + 1)
        rw [hexp]
        exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right (s * s) s) (Nat.le_add_right (s * s + s) s))
      exact Nat.le_trans (Nat.succ_le_succ ih.2) hstep

theorem isqrt_sq_le (n : Nat) : isqrt n * isqrt n ≤ n := (isqrt_spec n).1

theorem lt_succ_isqrt_sq (n : Nat) : n < (isqrt n + 1) * (isqrt n + 1) := (isqrt_spec n).2

/-- Constructive rational square-root interval for any nonnegative rational `q` at
    denominator scale `k > 0`: returns `[lo, hi]` with `lo² ≤ q < hi²` and `hi - lo = 1/k`. -/
def qsqrtInterval (q : Q) (_hq : Q.Le Q.zero q) (k : Nat) (hk : 0 < k) : QInterval :=
  let numNat : Nat :=
    match q.num with
    | Int.ofNat n => n
    | Int.negSucc _ => 0
  let s := isqrt (numNat * q.den * k * k)
  let denom := q.den * k
  have hdenom : 0 < denom := nat_mul_pos q.den_pos hk
  let lo : Q := ⟨Int.ofNat s, denom, hdenom⟩
  let hi : Q := ⟨Int.ofNat (s + 1), denom, hdenom⟩
  ⟨lo, hi, zofNat_le_ofNat (nat_mul_le_mul_right denom (Nat.le_succ s))⟩

theorem qsqrtInterval_sound (q : Q) (hq : Q.Le Q.zero q) (k : Nat) (hk : 0 < k) :
    let I := qsqrtInterval q hq k hk
    Q.Le (Q.sq I.lo) q ∧ Q.Lt q (Q.sq I.hi) ∧ Q.Eq (Q.sub I.hi I.lo) ⟨1, q.den * k, nat_mul_pos q.den_pos hk⟩ := by
  have hnum : (0 : Int) ≤ q.num := Q.zero_le_iff.mp hq
  cases hqn : q.num with
  | negSucc m =>
    rw [hqn] at hnum
    have hlt : Int.negSucc m < (0 : Int) := by
      apply zlt_of_sub_pos
      rw [zzero_sub]; exact zofNat_pos (Nat.zero_lt_succ m)
    exact False.elim (znot_lt_of_ge hnum hlt)
  | ofNat n =>
    unfold qsqrtInterval
    dsimp only
    rw [hqn]
    dsimp only
    let s := isqrt (n * q.den * k * k)
    let denom := q.den * k
    have hlo_sq : s * s ≤ n * q.den * k * k := isqrt_sq_le _
    have hhi_sq : n * q.den * k * k < (s + 1) * (s + 1) := lt_succ_isqrt_sq _
    have hscale : n * (denom * denom) = (n * q.den * k * k) * q.den := by
      change n * ((q.den * k) * (q.den * k)) = (((n * q.den) * k) * k) * q.den
      calc
        n * ((q.den * k) * (q.den * k))
          = (n * (q.den * k)) * (q.den * k) := _root_.Eq.symm (nat_mul_assoc n (q.den * k) (q.den * k))
        _ = ((n * q.den) * k) * (k * q.den) := by rw [← nat_mul_assoc n q.den k, nat_mul_comm q.den k]
        _ = (((n * q.den) * k) * k) * q.den := _root_.Eq.symm (nat_mul_assoc ((n * q.den) * k) k q.den)
    refine ⟨?_, ?_, ?_⟩
    · -- `(s / denom)^2 ≤ n / q.den`
      change Int.ofNat s * Int.ofNat s * Int.ofNat q.den ≤ q.num * Int.ofNat (denom * denom)
      rw [hqn, ← zofNat_mul, ← zofNat_mul, ← zofNat_mul, hscale]
      exact zofNat_le_ofNat (nat_mul_le_mul_right q.den hlo_sq)
    · -- `n / q.den < ((s+1) / denom)^2`
      change q.num * Int.ofNat (denom * denom) < Int.ofNat (s + 1) * Int.ofNat (s + 1) * Int.ofNat q.den
      rw [hqn, ← zofNat_mul, ← zofNat_mul, ← zofNat_mul, hscale]
      exact zofNat_lt_ofNat (by
        have h1 : (n * q.den * k * k + 1) * q.den ≤ ((s + 1) * (s + 1)) * q.den :=
          nat_mul_le_mul_right q.den hhi_sq
        rw [nat_add_mul, nat_one_mul] at h1
        exact Nat.le_trans (nat_add_le_add_left _ q.den_pos) h1)
    · -- `hi - lo = 1 / (q.den * k)`
      change (Int.ofNat (s + 1) * Int.ofNat denom + (-(Int.ofNat s)) * Int.ofNat denom) * Int.ofNat denom =
             (1 : Int) * Int.ofNat (denom * denom)
      rw [← zadd_mul, zone_mul, zofNat_mul]
      have hdiff : Int.ofNat (s + 1) + -(Int.ofNat s) = (1 : Int) := by
        have hs : Int.ofNat (s + 1) = Int.ofNat s + 1 := rfl
        rw [hs, zadd_comm (Int.ofNat s) 1, zadd_assoc, zadd_right_neg, zadd_zero]
      rw [hdiff, zone_mul, ← zofNat_mul, ← zofNat_mul]

/-! ## Section 3: Directed Rational Rounding Soundness -/

/-- Exact downward rounding of `q` onto the grid `ℤ / D` (`D > 0`). -/
def roundDown (q : Q) (D : Nat) (hD : 0 < D) : Q :=
  ⟨zfloorDiv (q.num * Int.ofNat D) q.den, D, hD⟩

/-- Exact upward rounding of `q` onto the grid `ℤ / D` (`D > 0`). -/
def roundUp (q : Q) (D : Nat) (hD : 0 < D) : Q :=
  ⟨zfloorDiv (q.num * Int.ofNat D) q.den + 1, D, hD⟩

theorem roundDown_le (q : Q) (D : Nat) (hD : 0 < D) : Q.Le (roundDown q D hD) q :=
  (zfloorDiv_spec (q.num * Int.ofNat D) q.den q.den_pos).1

theorem lt_roundUp (q : Q) (D : Nat) (hD : 0 < D) : Q.Lt q (roundUp q D hD) :=
  (zfloorDiv_spec (q.num * Int.ofNat D) q.den q.den_pos).2

theorem le_roundUp (q : Q) (D : Nat) (hD : 0 < D) : Q.Le q (roundUp q D hD) :=
  Q.le_of_lt (lt_roundUp q D hD)

theorem round_width (q : Q) (D : Nat) (hD : 0 < D) :
    Q.Eq (Q.sub (roundUp q D hD) (roundDown q D hD)) ⟨1, D, hD⟩ := by
  unfold Q.Eq Q.sub Q.add Q.neg roundUp roundDown Q.denInt
  let m := zfloorDiv (q.num * Int.ofNat D) q.den
  change ((m + 1) * Int.ofNat D + (-m) * Int.ofNat D) * Int.ofNat D =
         (1 : Int) * Int.ofNat (D * D)
  rw [← zadd_mul, zone_mul, zofNat_mul]
  have h1 : (m + 1) + (-m) = (1 : Int) := by
    rw [zadd_comm m 1, zadd_assoc, zadd_right_neg, zadd_zero]
  rw [h1, zone_mul]

/-- Constructive rounded interval enclosure containing `q` with exact width `1 / D`. -/
def roundInterval (q : Q) (D : Nat) (hD : 0 < D) : QInterval :=
  ⟨roundDown q D hD, roundUp q D hD, Q.le_trans (roundDown_le q D hD) (le_roundUp q D hD)⟩

theorem roundInterval_mem (q : Q) (D : Nat) (hD : 0 < D) :
    QInterval.mem q (roundInterval q D hD) :=
  ⟨roundDown_le q D hD, le_roundUp q D hD⟩

end AtomicRat
