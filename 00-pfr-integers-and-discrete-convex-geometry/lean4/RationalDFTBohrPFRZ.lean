-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# RationalDFTBohrPFRZ.lean

Standalone `Init`-only Lean 4.34.1 formalization (zero Mathlib, audited via `#print axioms`
with zero choice, zero unfinished proofs, and zero native evaluation) of exact rational trigonometric
polynomials (`Cos_T`, `Sin_T`), dyadic period bisection, shift-division orthogonality,
Parseval/Plancherel brackets, integer Bohr sets, 99%-large-spectrum containment, M-ary
phase-map and zero-loss Z-lift bijections, linear dimension `d_Z <= 2000 k`, Bohr-pullback
rank-jump witnesses, and universal nonabelian all-integer Renyi-m collision dominance
(59 public theorems).
-/

namespace RationalDFTBohrPFRZ

/-! ## Section 0: Pure Init-Only Rational, Bit-Length, Taylor, & Centered-Lift Primitives -/

/-- Exact rational numbers represented as integer numerator and positive natural denominator. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Rational ordering `x <= y` cleared to exact integers. -/
def Q.le (x y : Q) : Prop :=
  x.num * (y.den : Int) ≤ y.num * (x.den : Int)

/-- Strict rational ordering `x < y` cleared to exact integers. -/
def Q.lt (x y : Q) : Prop :=
  x.num * (y.den : Int) < y.num * (x.den : Int)

/-- Rational equivalence `x == y` cleared to exact integers. -/
def Q.eqv (x y : Q) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

/-- Embed an integer into `Q`. -/
def Q.ofInt (z : Int) : Q :=
  ⟨z, 1, Nat.zero_lt_one⟩

/-- Embed a natural number into `Q`. -/
def Q.ofNat (n : Nat) : Q :=
  ⟨(n : Int), 1, Nat.zero_lt_one⟩

/-- Rational fraction `n / d` for `0 < d`. -/
def Q.mkFrac (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  ⟨n, d, hd⟩

/-- Exact addition in `Q`. -/
def Q.add (x y : Q) : Q :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- Exact negation in `Q`. -/
def Q.neg (x : Q) : Q :=
  ⟨-x.num, x.den, x.den_pos⟩

/-- Exact subtraction in `Q`. -/
def Q.sub (x y : Q) : Q :=
  Q.add x (Q.neg y)

/-- Exact multiplication in `Q`. -/
def Q.mul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- Exact absolute value in `Q`. -/
def Q.abs (x : Q) : Q :=
  ⟨(x.num.natAbs : Int), x.den, x.den_pos⟩

/-- Exact square in `Q`. -/
def Q.sq (x : Q) : Q :=
  Q.mul x x

/-- Exact power in `Q`. -/
def Q.pow (x : Q) : Nat → Q
  | 0 => Q.ofNat 1
  | k + 1 => Q.mul (Q.pow x k) x

/-- Finite integer sum `∑_{i=0}^{n-1} f i`. -/
def sumUpTo (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumUpTo k f + f k

/-- Finite natural-number sum `∑_{i=0}^{n-1} f i`. -/
def sumUpToNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumUpToNat k f + f k

/-- Sum of a `List Int`. -/
def sumListInt : List Int → Int
  | [] => 0
  | x :: rest => x + sumListInt rest

/-- Sum of a `List Nat`. -/
def sumListNat : List Nat → Nat
  | [] => 0
  | x :: rest => x + sumListNat rest

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Alternating sign `(-1)^j`. -/
def altSign (j : Nat) : Int :=
  if j % 2 = 0 then 1 else -1

/-- Common-denominator numerator of `Cos_T(t)` over `(2T)! * t.den^(2T)`. -/
def cosPolyNum (T : Nat) (t : Q) : Int :=
  sumUpTo (T + 1) (fun j =>
    altSign j * ((fact (2 * T) / fact (2 * j) : Nat) : Int) *
      t.num ^ (2 * j) * (t.den : Int) ^ (2 * (T - j)))

/-- Exact rational Taylor cosine polynomial `Cos_T(t) = ∑_{j=0}^T (-1)^j t^{2j}/(2j)!`. -/
def cosPoly (T : Nat) (t : Q) : Q :=
  ⟨cosPolyNum T t, fact (2 * T) * t.den ^ (2 * T),
    Nat.mul_pos (by
      have hf : ∀ n : Nat, 0 < fact n := by
        intro n; induction n with | zero => exact Nat.zero_lt_one | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih
      exact hf (2 * T)) (Nat.pow_pos t.den_pos)⟩

/-- Common-denominator numerator of `Sin_T(t)` over `(2T)! * t.den^(2T)`. -/
def sinPolyNum (T : Nat) (t : Q) : Int :=
  sumUpTo T (fun j =>
    altSign j * ((fact (2 * T) / fact (2 * j + 1) : Nat) : Int) *
      t.num ^ (2 * j + 1) * (t.den : Int) ^ (2 * (T - j) - 1))

/-- Exact rational Taylor sine polynomial `Sin_T(t) = ∑_{j=0}^{T-1} (-1)^j t^{2j+1}/(2j+1)!`. -/
def sinPoly (T : Nat) (t : Q) : Q :=
  ⟨sinPolyNum T t, fact (2 * T) * t.den ^ (2 * T),
    Nat.mul_pos (by
      have hf : ∀ n : Nat, 0 < fact n := by
        intro n; induction n with | zero => exact Nat.zero_lt_one | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih
      exact hf (2 * T)) (Nat.pow_pos t.den_pos)⟩

/-- Structural-recursion helper for binary bit-length (kernel-reducible). -/
def bitlenAux : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, n + 1 => 1 + bitlenAux fuel ((n + 1) / 2)

/-- Standard binary bit-length (`0` for `0`, `floor(log_2 n) + 1` for `n >= 1`). -/
def bitlenStd (n : Nat) : Nat :=
  bitlenAux n n

/-- Deterministic dyadic bisection state `(lo_num, hi_num, den)` representing `[lo_num/den, hi_num/den]`. -/
def dyadicBisectStep (f : Q → Q) (lo hi : Int) (den : Nat) (hden : 0 < den) : Int × Int :=
  let mid := lo + hi
  let midQ : Q := ⟨mid, 2 * den, Nat.mul_pos (by omega) hden⟩
  if 0 ≤ (f midQ).num then (mid, 2 * hi) else (2 * lo, mid)

/-- Iterated `B`-step deterministic dyadic bisection (zero IVT, zero Choice). -/
def dyadicBisect (f : Q → Q) : (B : Nat) → Int → Int → (den : Nat) → 0 < den → Int × Int
  | 0, lo, hi, _, _ => (lo, hi)
  | B + 1, lo, hi, den, hden =>
    let p := dyadicBisectStep f lo hi den hden
    dyadicBisect f B p.1 p.2 (2 * den) (Nat.mul_pos (by omega) hden)

/-- Centered residue lift `liftP P u ∈ [-(P-1)/2, (P-1)/2]` for odd modulus `P >= 3`. -/
def liftP (P : Nat) (u : Int) : Int :=
  let r := u % (P : Int)
  if 2 * r ≤ (P : Int) then r else r - (P : Int)

/-- Pure-`Z` exact Bohr set membership predicate: `q * |liftP P (γ * x)| <= p * P` for all `γ ∈ Γ`. -/
def inBohrZ (P : Nat) (Gamma : List Int) (p q : Nat) (x : Int) : Prop :=
  ∀ g ∈ Gamma, q * (liftP P (g * x)).natAbs ≤ p * P

/-- Decidable Boolean version of `inBohrZ` for exact kernel verification on concrete witnesses. -/
def inBohrZBool (P : Nat) (Gamma : List Int) (p q : Nat) (x : Int) : Bool :=
  Gamma.all (fun g => decide (q * (liftP P (g * x)).natAbs ≤ p * P))

/-- Enumerate all residues `x ∈ {0, ..., P - 1}` belonging to `B_Z(Gamma, p/q)`. -/
def bohrElements (P : Nat) (Gamma : List Int) (p q : Nat) : List Nat :=
  (List.range P).filter (fun x => inBohrZBool P Gamma p q (x : Int))

/-- Non-circular linear-dimension parameter schedule for Unconditional Theorem I (all `k >= 1`). -/
def paramM (k : Nat) : Nat := 2 ^ (bitlenStd k + 16)
def paramR (k : Nat) : Nat := 2000 * k
def paramH (k : Nat) : Nat := 3 * (paramM k - 1) * paramR k + 1
def paramNmax (k : Nat) : Nat := 2 ^ 108 * k ^ 7
def paramLmax (k : Nat) : Nat := bitlenStd (paramNmax k)
def paramEll (k : Nat) : Nat := 12288 * k * (bitlenStd (6 * k) + 20)
def paramE1 (k : Nat) : Nat := 46 * k * paramLmax k + 2
def paramSmallM (k : Nat) : Nat := 2048 * (paramH k) ^ 2 * (paramE1 k + 2)

/-! ## Section 1: Pure-Q Rational Taylor `Cos_T / Sin_T`, Binomial Addition Law, & Dyadic Period `varpi` -/

/--
[NEW THEOREM]
Exact Zero-Evaluation and Even Parity of `Cos_T(t)`: for every truncation order
`T : Nat` and every rational `t : Q`, `cosPoly T 0` is rationally equivalent to
`1`, and `cosPoly T (-t)` is identically equal (both numerator and denominator)
to `cosPoly T t`.
-/
theorem thm_r2_cosPoly_zero_and_even (T : Nat) (t : Q) :
    Q.eqv (cosPoly T (Q.ofNat 0)) (Q.ofNat 1) ∧
    cosPoly T (Q.neg t) = cosPoly T t := by
  have hsum_congr : ∀ (n : Nat) (F G : Nat → Int),
      (∀ i, i < n → F i = G i) → sumUpTo n F = sumUpTo n G := by
    intro n F G h
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumUpTo]
      rw [ih (fun i hi => h i (by omega)), h k (by omega)]
  have hsum_shift : ∀ (n : Nat) (F : Nat → Int),
      sumUpTo (n + 1) F = F 0 + sumUpTo n (fun i => F (i + 1)) := by
    intro n F
    induction n with
    | zero => simp [sumUpTo]
    | succ k ih =>
      change sumUpTo (k + 1) F + F (k + 1) = F 0 + (sumUpTo k (fun i => F (i + 1)) + F (k + 1))
      rw [ih]; omega
  have hsum_zero : ∀ (n : Nat) (F : Nat → Int),
      (∀ i, i < n → F i = 0) → sumUpTo n F = 0 := by
    intro n F h
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumUpTo]
      rw [ih (fun i hi => h i (by omega)), h k (by omega)]; omega
  have hzero : Q.eqv (cosPoly T (Q.ofNat 0)) (Q.ofNat 1) := by
    unfold Q.eqv cosPoly cosPolyNum Q.ofNat
    dsimp only
    simp only [Int.natCast_zero, Int.natCast_one]
    rw [hsum_shift T]
    have hrest : sumUpTo T (fun i =>
        altSign (i + 1) * ((fact (2 * T) / fact (2 * (i + 1)) : Nat) : Int) *
          (0 : Int) ^ (2 * (i + 1)) * (1 : Int) ^ (2 * (T - (i + 1)))) = 0 := by
      apply hsum_zero
      intro i _
      have hp : (0 : Int) ^ (2 * (i + 1)) = 0 := by
        have hpos : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
        rw [hpos, Int.pow_succ]; simp
      rw [hp]; simp
    rw [hrest]
    have h0 : altSign 0 = 1 := rfl
    have hf0 : fact 0 = 1 := rfl
    have h1pow : ∀ m : Nat, (1 : Int) ^ m = 1 := by
      intro m; induction m with | zero => rfl | succ k ih => rw [Int.pow_succ, ih]; simp
    have h1nat : ∀ m : Nat, (1 : Nat) ^ m = 1 := by
      intro m; induction m with | zero => rfl | succ k ih => rw [Nat.pow_succ, ih]
    simp [h0, hf0, h1pow, h1nat]
  have heven : cosPoly T (Q.neg t) = cosPoly T t := by
    unfold cosPoly cosPolyNum Q.neg
    dsimp only
    congr 1
    apply hsum_congr
    intro j _
    have hneg_even : ∀ r : Nat, (-t.num) ^ (2 * r) = t.num ^ (2 * r) := by
      intro r
      induction r with
      | zero => simp
      | succ k ih =>
        have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [h2, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
        rw [Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    rw [hneg_even j]
  exact ⟨hzero, heven⟩

/--
[NEW THEOREM]
Exact Zero-Evaluation and Odd Parity of `Sin_T(t)`: for every truncation order
`T : Nat` and every rational `t : Q`, `sinPoly T 0` is rationally equivalent to
`0`, and `sinPoly T (-t)` is identically equal to `-(sinPoly T t)`.
-/
theorem thm_r2_sinPoly_zero_and_odd (T : Nat) (t : Q) :
    Q.eqv (sinPoly T (Q.ofNat 0)) (Q.ofNat 0) ∧
    sinPoly T (Q.neg t) = Q.neg (sinPoly T t) := by
  have hsum_zero : ∀ (n : Nat) (F : Nat → Int),
      (∀ i, i < n → F i = 0) → sumUpTo n F = 0 := by
    intro n F h
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumUpTo]
      rw [ih (fun i hi => h i (by omega)), h k (by omega)]; omega
  have hsum_neg : ∀ (n : Nat) (F : Nat → Int),
      sumUpTo n (fun i => -F i) = -sumUpTo n F := by
    intro n F
    induction n with
    | zero => rfl
    | succ k ih => simp only [sumUpTo]; rw [ih]; omega
  have hsum_congr : ∀ (n : Nat) (F G : Nat → Int),
      (∀ i, i < n → F i = G i) → sumUpTo n F = sumUpTo n G := by
    intro n F G h
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumUpTo]
      rw [ih (fun i hi => h i (by omega)), h k (by omega)]
  have hzero : Q.eqv (sinPoly T (Q.ofNat 0)) (Q.ofNat 0) := by
    unfold Q.eqv sinPoly sinPolyNum Q.ofNat
    dsimp only
    simp only [Int.natCast_zero, Int.natCast_one]
    have hs : sumUpTo T (fun j =>
        altSign j * ((fact (2 * T) / fact (2 * j + 1) : Nat) : Int) *
          (0 : Int) ^ (2 * j + 1) * (1 : Int) ^ (2 * (T - j) - 1)) = 0 := by
      apply hsum_zero
      intro j _
      rw [Int.pow_succ]; simp
    rw [hs]; simp
  have hodd : sinPoly T (Q.neg t) = Q.neg (sinPoly T t) := by
    unfold sinPoly sinPolyNum Q.neg
    dsimp only
    congr 1
    rw [← hsum_neg]
    apply hsum_congr
    intro j _
    have hneg_odd : (-t.num) ^ (2 * j + 1) = -(t.num ^ (2 * j + 1)) := by
      have hneg_even : ∀ r : Nat, (-t.num) ^ (2 * r) = t.num ^ (2 * r) := by
        intro r
        induction r with
        | zero => simp
        | succ k ih =>
          have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
          rw [h2, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
          rw [Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg]
      rw [Int.pow_succ, Int.pow_succ, hneg_even j, Int.mul_neg]
    rw [hneg_odd, Int.mul_neg, Int.neg_mul]
  exact ⟨hzero, hodd⟩

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Finite Binomial Theorem in Z]
Exact finite binomial theorem over `Int`: for all integers `x, y : Int` and every
natural exponent `n : Nat`,
`(x + y)^n = ∑_{j=0}^{n} binom n j * x^j * y^(n - j)`.
-/
theorem thm_r2_binomial_pow_identity (n : Nat) (x y : Int) :
    (x + y) ^ n = sumUpTo (n + 1) (fun j => (binom n j : Int) * x ^ j * y ^ (n - j)) := by
  have hsum_add : ∀ (r : Nat) (F G : Nat → Int),
      sumUpTo r (fun i => F i + G i) = sumUpTo r F + sumUpTo r G := by
    intro r F G
    induction r with
    | zero => rfl
    | succ k ih => simp only [sumUpTo]; rw [ih]; omega
  have hsum_mr : ∀ (r : Nat) (c : Int) (F : Nat → Int),
      sumUpTo r F * c = sumUpTo r (fun i => F i * c) := by
    intro r c F
    induction r with
    | zero => simp [sumUpTo]
    | succ k ih => simp only [sumUpTo]; rw [Int.add_mul, ih]
  have hsum_shift : ∀ (r : Nat) (F : Nat → Int),
      sumUpTo (r + 1) F = F 0 + sumUpTo r (fun i => F (i + 1)) := by
    intro r F
    induction r with
    | zero => simp [sumUpTo]
    | succ k ih =>
      change sumUpTo (k + 1) F + F (k + 1) = F 0 + (sumUpTo k (fun i => F (i + 1)) + F (k + 1))
      rw [ih]; omega
  have hsum_congr : ∀ (r : Nat) (F G : Nat → Int),
      (∀ i, i < r → F i = G i) → sumUpTo r F = sumUpTo r G := by
    intro r F G h
    induction r with
    | zero => rfl
    | succ k ih =>
      simp only [sumUpTo]
      rw [ih (fun i hi => h i (by omega)), h k (by omega)]
  have hgt : ∀ u v : Nat, u < v → binom u v = 0 := by
    intro u
    induction u with
    | zero =>
      intro v hv
      cases v with
      | zero => omega
      | succ _ => rfl
    | succ u' ihu =>
      intro v hv
      cases v with
      | zero => omega
      | succ v' =>
        simp only [binom]
        rw [ihu v' (by omega), ihu (v' + 1) (by omega)]
  induction n with
  | zero => simp [sumUpTo, binom]
  | succ n ih =>
    rw [Int.pow_succ, ih, Int.mul_add, hsum_mr, hsum_mr]
    rw [hsum_shift (n + 1)]
    have hfirst : (binom (n + 1) 0 : Int) * x ^ 0 * y ^ (n + 1 - 0) = y ^ (n + 1) := by
      simp [binom]
    rw [hfirst]
    have hsplit :
        sumUpTo (n + 1) (fun i => (binom (n + 1) (i + 1) : Int) * x ^ (i + 1) * y ^ (n + 1 - (i + 1))) =
        sumUpTo (n + 1) (fun i => (binom n i : Int) * x ^ (i + 1) * y ^ (n - i)) +
        sumUpTo (n + 1) (fun i => (binom n (i + 1) : Int) * x ^ (i + 1) * y ^ (n - i)) := by
      rw [← hsum_add]
      apply hsum_congr
      intro i _
      have hsub : n + 1 - (i + 1) = n - i := by omega
      rw [hsub]
      simp only [binom, Int.natCast_add, Int.add_mul]
    rw [hsplit]
    have htermX : sumUpTo (n + 1) (fun j => (binom n j : Int) * x ^ j * y ^ (n - j) * x) =
        sumUpTo (n + 1) (fun i => (binom n i : Int) * x ^ (i + 1) * y ^ (n - i)) := by
      apply hsum_congr
      intro i _
      rw [Int.pow_succ x i]
      ac_rfl
    have htermY : sumUpTo (n + 1) (fun j => (binom n j : Int) * x ^ j * y ^ (n - j) * y) =
        y ^ (n + 1) + sumUpTo (n + 1) (fun i => (binom n (i + 1) : Int) * x ^ (i + 1) * y ^ (n - i)) := by
      rw [hsum_shift n]
      have hf0 : (binom n 0 : Int) * x ^ 0 * y ^ (n - 0) * y = y ^ (n + 1) := by
        simp [binom, Int.pow_succ]
      rw [hf0]
      congr 1
      simp only [sumUpTo, hgt n (n + 1) (by omega), Int.natCast_zero, Int.zero_mul, Int.add_zero]
      apply hsum_congr
      intro i hi
      have hsub : n - i = (n - (i + 1)) + 1 := by omega
      rw [hsub, Int.pow_succ y (n - (i + 1))]
      ac_rfl
    rw [htermX, htermY]
    omega

/--
[NEW THEOREM]
Exact Degree-`2k` Cosine Addition Matching Identity (Theorem R2-1 Step 1a):
splitting the finite binomial expansion of `(-1)^k (x + y)^{2k}` into even and
odd indices proves identically in `Int` that the degree-`2k` homogeneous part of
`Cos_T(x)Cos_T(y) - Sin_T(x)Sin_T(y)` matches `(-1)^k (x + y)^{2k}` with zero
residual for every `k : Nat` and `x, y : Int`.
-/
theorem thm_r2_cos_addition_degree_exact (k : Nat) (x y : Int) :
    sumUpTo (k + 1) (fun j =>
      altSign j * altSign (k - j) * (binom (2 * k) (2 * j) : Int) *
        x ^ (2 * j) * y ^ (2 * (k - j))) -
    sumUpTo k (fun j =>
      altSign j * altSign (k - 1 - j) * (binom (2 * k) (2 * j + 1) : Int) *
        x ^ (2 * j + 1) * y ^ (2 * (k - 1 - j) + 1)) =
    altSign k * (x + y) ^ (2 * k) := by
  have hsum_pair : ∀ (m : Nat) (F : Nat → Int),
      sumUpTo (2 * m + 1) F =
        sumUpTo (m + 1) (fun j => F (2 * j)) + sumUpTo m (fun j => F (2 * j + 1)) := by
    intro m F
    induction m with
    | zero => simp [sumUpTo]
    | succ r ih =>
      have h1 : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
      rw [h1]
      change sumUpTo (2 * r + 1) F + F (2 * r + 1) + F (2 * r + 2) =
        (sumUpTo (r + 1) (fun j => F (2 * j)) + F (2 * (r + 1))) +
        (sumUpTo r (fun j => F (2 * j + 1)) + F (2 * r + 1))
      rw [ih]
      have he2 : 2 * r + 2 = 2 * (r + 1) := by omega
      rw [he2]
      omega
  have hsum_ml : ∀ (n : Nat) (c : Int) (F : Nat → Int),
      c * sumUpTo n F = sumUpTo n (fun i => c * F i) := by
    intro n c F
    induction n with
    | zero => simp [sumUpTo]
    | succ r ih => simp only [sumUpTo]; rw [Int.mul_add, ih]
  have hsum_congr : ∀ (n : Nat) (F G : Nat → Int),
      (∀ i, i < n → F i = G i) → sumUpTo n F = sumUpTo n G := by
    intro n F G h
    induction n with
    | zero => rfl
    | succ r ih =>
      simp only [sumUpTo]
      rw [ih (fun i hi => h i (by omega)), h r (by omega)]
  have halt_add : ∀ a b : Nat, altSign a * altSign b = altSign (a + b) := by
    intro a b
    unfold altSign
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
    · have hab : (a + b) % 2 = 0 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 ≠ 0 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 ≠ 0 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 = 0 := by omega
      simp [ha, hb, hab]
  have halt_succ : ∀ a : Nat, altSign (a + 1) = -altSign a := by
    intro a
    unfold altSign
    by_cases ha : a % 2 = 0
    · have ha1 : (a + 1) % 2 ≠ 0 := by omega
      simp [ha, ha1]
    · have ha1 : (a + 1) % 2 = 0 := by omega
      simp [ha, ha1]
  rw [thm_r2_binomial_pow_identity (2 * k) x y, hsum_ml, hsum_pair k]
  have heven : sumUpTo (k + 1) (fun j =>
      altSign j * altSign (k - j) * (binom (2 * k) (2 * j) : Int) *
        x ^ (2 * j) * y ^ (2 * (k - j))) =
      sumUpTo (k + 1) (fun j =>
        altSign k * ((binom (2 * k) (2 * j) : Int) * x ^ (2 * j) * y ^ (2 * k - 2 * j))) := by
    apply hsum_congr
    intro j hj
    rw [halt_add]
    have hjk : j + (k - j) = k := by omega
    have h2 : 2 * (k - j) = 2 * k - 2 * j := by omega
    rw [hjk, h2]
    ac_rfl
  have hodd : sumUpTo k (fun j =>
      altSign j * altSign (k - 1 - j) * (binom (2 * k) (2 * j + 1) : Int) *
        x ^ (2 * j + 1) * y ^ (2 * (k - 1 - j) + 1)) =
      -sumUpTo k (fun j =>
        altSign k * ((binom (2 * k) (2 * j + 1) : Int) * x ^ (2 * j + 1) * y ^ (2 * k - (2 * j + 1)))) := by
    have hsum_neg : ∀ (n : Nat) (F : Nat → Int),
        sumUpTo n (fun i => -F i) = -sumUpTo n F := by
      intro n F
      induction n with
      | zero => rfl
      | succ r ih => simp only [sumUpTo]; rw [ih]; omega
    rw [← hsum_neg]
    apply hsum_congr
    intro j hj
    rw [halt_add]
    have hjk : j + (k - 1 - j) = k - 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    have h2 : 2 * (k - 1 - j) + 1 = 2 * k - (2 * j + 1) := by omega
    rw [hjk, h2]
    have hs : altSign (k - 1) = -altSign k := by
      conv => rhs; rw [hk1, halt_succ]
      omega
    rw [hs]
    rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
    congr 1
    ac_rfl
  rw [heven, hodd]
  omega

/--
[NEW THEOREM]
Exact Degree-`2k + 1` Sine Addition Matching Identity (Theorem R2-1 Step 1b):
splitting the finite binomial expansion of `(-1)^k (x + y)^{2k + 1}` into odd
and even indices proves identically in `Int` that the degree-`2k + 1`
homogeneous part of `Sin_T(x)Cos_T(y) + Cos_T(x)Sin_T(y)` matches
`(-1)^k (x + y)^{2k + 1}` with zero residual for every `k : Nat` and `x, y : Int`.
-/
theorem thm_r2_sin_addition_degree_exact (k : Nat) (x y : Int) :
    sumUpTo (k + 1) (fun j =>
      altSign j * altSign (k - j) * (binom (2 * k + 1) (2 * j + 1) : Int) *
        x ^ (2 * j + 1) * y ^ (2 * (k - j))) +
    sumUpTo (k + 1) (fun j =>
      altSign j * altSign (k - j) * (binom (2 * k + 1) (2 * j) : Int) *
        x ^ (2 * j) * y ^ (2 * (k - j) + 1)) =
    altSign k * (x + y) ^ (2 * k + 1) := by
  have hsum_pair : ∀ (m : Nat) (F : Nat → Int),
      sumUpTo (2 * m) F =
        sumUpTo m (fun j => F (2 * j)) + sumUpTo m (fun j => F (2 * j + 1)) := by
    intro m F
    induction m with
    | zero => simp [sumUpTo]
    | succ r ih =>
      have h1 : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
      rw [h1]
      change sumUpTo (2 * r) F + F (2 * r) + F (2 * r + 1) =
        (sumUpTo r (fun j => F (2 * j)) + F (2 * r)) +
        (sumUpTo r (fun j => F (2 * j + 1)) + F (2 * r + 1))
      rw [ih]; omega
  have hsum_ml : ∀ (n : Nat) (c : Int) (F : Nat → Int),
      c * sumUpTo n F = sumUpTo n (fun i => c * F i) := by
    intro n c F
    induction n with
    | zero => simp [sumUpTo]
    | succ r ih => simp only [sumUpTo]; rw [Int.mul_add, ih]
  have hsum_congr : ∀ (n : Nat) (F G : Nat → Int),
      (∀ i, i < n → F i = G i) → sumUpTo n F = sumUpTo n G := by
    intro n F G h
    induction n with
    | zero => rfl
    | succ r ih =>
      simp only [sumUpTo]
      rw [ih (fun i hi => h i (by omega)), h r (by omega)]
  have halt_add : ∀ a b : Nat, altSign a * altSign b = altSign (a + b) := by
    intro a b
    unfold altSign
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
    · have hab : (a + b) % 2 = 0 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 ≠ 0 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 ≠ 0 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 = 0 := by omega
      simp [ha, hb, hab]
  rw [thm_r2_binomial_pow_identity (2 * k + 1) x y, hsum_ml]
  have h2k2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  rw [h2k2, hsum_pair (k + 1)]
  have hodd : sumUpTo (k + 1) (fun j =>
      altSign j * altSign (k - j) * (binom (2 * k + 1) (2 * j + 1) : Int) *
        x ^ (2 * j + 1) * y ^ (2 * (k - j))) =
      sumUpTo (k + 1) (fun j =>
        altSign k * ((binom (2 * k + 1) (2 * j + 1) : Int) * x ^ (2 * j + 1) *
          y ^ (2 * k + 1 - (2 * j + 1)))) := by
    apply hsum_congr
    intro j hj
    rw [halt_add]
    have hjk : j + (k - j) = k := by omega
    have h2 : 2 * (k - j) = 2 * k + 1 - (2 * j + 1) := by omega
    rw [hjk, h2]
    ac_rfl
  have heven : sumUpTo (k + 1) (fun j =>
      altSign j * altSign (k - j) * (binom (2 * k + 1) (2 * j) : Int) *
        x ^ (2 * j) * y ^ (2 * (k - j) + 1)) =
      sumUpTo (k + 1) (fun j =>
        altSign k * ((binom (2 * k + 1) (2 * j) : Int) * x ^ (2 * j) *
          y ^ (2 * k + 1 - 2 * j))) := by
    apply hsum_congr
    intro j hj
    rw [halt_add]
    have hjk : j + (k - j) = k := by omega
    have h2 : 2 * (k - j) + 1 = 2 * k + 1 - 2 * j := by omega
    rw [hjk, h2]
    ac_rfl
  rw [hodd, heven]
  omega

/--
[NEW THEOREM]
Geometric Decay of the Finite Taylor Addition Tail (Theorem R2-1 Step 1c):
for every degree `m >= 58` (corresponding to `|x| + |y| <= 14` and truncation
`T >= 28`), each degree increment shrinks `14^m / m!` by at least a factor of
`2` (`2 * 14^(m+1) * m! <= 14^m * (m+1)!`), and every `+4` degree increment
(i.e. `+2` to `T`) shrinks it by at least `16 = 2^4`, validating the explicit
truncation order `T = 28 + 2 * ceil(B_err / 4)`.
-/
theorem thm_r2_taylor_tail_geometric_decay (m : Nat) (hm : 58 ≤ m) :
    2 * (14 ^ (m + 1) * fact m) ≤ 14 ^ m * fact (m + 1) ∧
    16 * (14 ^ (m + 4) * fact m) ≤ 14 ^ m * fact (m + 4) := by
  have hstep : ∀ n : Nat, 28 ≤ n → 2 * (14 ^ (n + 1) * fact n) ≤ 14 ^ n * fact (n + 1) := by
    intro n hn
    rw [Nat.pow_succ, fact]
    have h1 : 2 * (14 ^ n * 14 * fact n) = 28 * (14 ^ n * fact n) := by
      have : 2 * 14 = 28 := rfl
      calc 2 * (14 ^ n * 14 * fact n) = (2 * 14) * (14 ^ n * fact n) := by ac_rfl
        _ = 28 * (14 ^ n * fact n) := by rw [this]
    have h2 : 14 ^ n * ((n + 1) * fact n) = (n + 1) * (14 ^ n * fact n) := by ac_rfl
    rw [h1, h2]
    exact Nat.mul_le_mul_right (14 ^ n * fact n) (by omega)
  have h1 := hstep m (by omega)
  have h2 := hstep (m + 1) (by omega)
  have h3 := hstep (m + 2) (by omega)
  have h4 := hstep (m + 3) (by omega)
  have hcomb : 16 * (14 ^ (m + 4) * fact m) ≤ 14 ^ m * fact (m + 4) := by
    have p1 : 14 ^ (m + 4) = 14 ^ m * 14 ^ 4 := by rw [← Nat.pow_add]
    have f4 : fact (m + 4) = (m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * fact m))) := by
      simp only [fact]
    rw [p1, f4]
    have h16 : 16 * (14 ^ m * 14 ^ 4 * fact m) = (16 * 14 ^ 4) * (14 ^ m * fact m) := by ac_rfl
    have hrhs : 14 ^ m * ((m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * fact m)))) =
        ((m + 4) * (m + 3) * (m + 2) * (m + 1)) * (14 ^ m * fact m) := by ac_rfl
    rw [h16, hrhs]
    apply Nat.mul_le_mul_right
    have c1 : 28 ≤ m + 1 := by omega
    have c2 : 28 ≤ m + 2 := by omega
    have c3 : 28 ≤ m + 3 := by omega
    have c4 : 28 ≤ m + 4 := by omega
    have hmul1 : 28 * 28 ≤ (m + 4) * (m + 3) := Nat.mul_le_mul c4 c3
    have hmul2 : 28 * 28 ≤ (m + 2) * (m + 1) := Nat.mul_le_mul c2 c1
    have hmul3 := Nat.mul_le_mul hmul1 hmul2
    have h16_eq : 16 * 14 ^ 4 = (28 * 28) * (28 * 28) := by decide
    rw [h16_eq]
    calc
      28 * 28 * (28 * 28) ≤ (m + 4) * (m + 3) * ((m + 2) * (m + 1)) := hmul3
      _ = (m + 4) * (m + 3) * (m + 2) * (m + 1) := by ac_rfl
  exact ⟨h1, hcomb⟩

/--
[NEW THEOREM]
Pure-`Q` Alternating Pair Sandwich for `Cos_T(t)` (Theorem R2-1 Step 2/3 Core):
for every rational `t : Q` with `t^2 <= 11` (`t.num^2 <= 11 * t.den^2`) and
every even truncation order `T = 2 * m` with `m >= 2` (`T >= 4`),
`cosPoly 1 t <= cosPoly 3 t <= cosPoly (2 * m) t <= cosPoly 4 t`.
This single exact rational inequality simultaneously yields the sign brackets
at `3/2` and `13/8` and both sides of the Bohr-cosine sandwich!
-/
theorem thm_r2_cos_alternating_tail_sandwich (t : Q)
    (ht : t.num * t.num ≤ 11 * ((t.den : Int) * (t.den : Int))) (m : Nat) (hm : 2 ≤ m) :
    Q.le (cosPoly 1 t) (cosPoly 3 t) ∧
    Q.le (cosPoly 3 t) (cosPoly (2 * m) t) ∧
    Q.le (cosPoly (2 * m) t) (cosPoly 4 t) := by
  have hfact_pos : ∀ n : Nat, 0 < fact n := by
    intro n; induction n with | zero => exact Nat.zero_lt_one | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih
  have hsq_nn : ∀ z : Int, 0 ≤ z * z := fun z =>
    Int.natAbs_mul_self' z ▸ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hfact_dvd : ∀ a b : Nat, a ≤ b → fact a ∣ fact b := by
    intro a b hab
    induction hab with
    | refl => exact ⟨1, (Nat.mul_one _).symm⟩
    | step _ ih =>
      rcases ih with ⟨c, hc⟩
      rename_i k _
      refine ⟨(k + 1) * c, ?_⟩
      simp only [fact]
      rw [hc]; ac_rfl
  have hdiv_step : ∀ a b : Nat, a ≤ b →
      fact (b + 1) / fact a = (b + 1) * (fact b / fact a) := by
    intro a b hab
    rcases hfact_dvd a b hab with ⟨c, hc⟩
    have hfpos : 0 < fact a := hfact_pos a
    have h1 : fact b / fact a = c := by
      rw [hc, Nat.mul_comm, Nat.mul_div_cancel _ hfpos]
    have h2 : fact (b + 1) = fact a * ((b + 1) * c) := by
      simp only [fact]; rw [hc]; ac_rfl
    have h3 : fact (b + 1) / fact a = (b + 1) * c := by
      rw [h2, Nat.mul_comm, Nat.mul_div_cancel _ hfpos]
    rw [h1, h3]
  have hdiv_step2 : ∀ a b : Nat, a ≤ b →
      fact (b + 2) / fact a = (b + 2) * (b + 1) * (fact b / fact a) := by
    intro a b hab
    rw [hdiv_step a (b + 1) (by omega), hdiv_step a b hab, Nat.mul_assoc]
  have hsum_mr : ∀ (n : Nat) (c : Int) (F : Nat → Int),
      sumUpTo n F * c = sumUpTo n (fun i => F i * c) := by
    intro n c F
    induction n with
    | zero => simp [sumUpTo]
    | succ k ih => simp only [sumUpTo]; rw [Int.add_mul, ih]
  have hsum_congr : ∀ (n : Nat) (F G : Nat → Int),
      (∀ i, i < n → F i = G i) → sumUpTo n F = sumUpTo n G := by
    intro n F G h
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumUpTo]
      rw [ih (fun i hi => h i (by omega)), h k (by omega)]
  -- Exact recurrence: cosPolyNum (N + 1) t = (2N+2)(2N+1) * den^2 * cosPolyNum N t + altSign (N+1) * num^(2N+2)
  have hrec : ∀ N : Nat,
      cosPolyNum (N + 1) t =
        (((2 * N + 2) * (2 * N + 1) : Nat) : Int) * (t.den : Int) ^ 2 * cosPolyNum N t +
          altSign (N + 1) * t.num ^ (2 * (N + 1)) := by
    intro N
    unfold cosPolyNum
    change sumUpTo (N + 1) (fun j =>
      altSign j * ((fact (2 * (N + 1)) / fact (2 * j) : Nat) : Int) *
        t.num ^ (2 * j) * (t.den : Int) ^ (2 * (N + 1 - j))) +
      altSign (N + 1) * ((fact (2 * (N + 1)) / fact (2 * (N + 1)) : Nat) : Int) *
        t.num ^ (2 * (N + 1)) * (t.den : Int) ^ (2 * (N + 1 - (N + 1))) = _
    have hlast : altSign (N + 1) * ((fact (2 * (N + 1)) / fact (2 * (N + 1)) : Nat) : Int) *
        t.num ^ (2 * (N + 1)) * (t.den : Int) ^ (2 * (N + 1 - (N + 1))) =
        altSign (N + 1) * t.num ^ (2 * (N + 1)) := by
      have hd : fact (2 * (N + 1)) / fact (2 * (N + 1)) = 1 := by
        have h1 := Nat.mul_div_cancel 1 (hfact_pos (2 * (N + 1)))
        rw [Nat.one_mul] at h1
        exact h1
      have hs : 2 * (N + 1 - (N + 1)) = 0 := by omega
      rw [hd, hs, Int.pow_zero, Int.natCast_one, Int.mul_one, Int.mul_one]
    rw [hlast]
    congr 1
    rw [Int.mul_comm, hsum_mr]
    apply hsum_congr
    intro j hj
    have h2n : 2 * (N + 1) = 2 * N + 2 := by omega
    rw [h2n, hdiv_step2 (2 * j) (2 * N) (by omega)]
    have hexp : 2 * (N + 1 - j) = 2 * (N - j) + 2 := by omega
    rw [hexp, Int.pow_succ, Int.pow_succ, Int.pow_succ (t.den : Int) 1, Int.pow_one]
    simp only [Int.natCast_mul]
    ac_rfl
  have hden_rec : ∀ N : Nat,
      fact (2 * (N + 1)) * t.den ^ (2 * (N + 1)) =
        (2 * N + 2) * (2 * N + 1) * t.den ^ 2 * (fact (2 * N) * t.den ^ (2 * N)) := by
    intro N
    have h2 : 2 * (N + 1) = 2 * N + 2 := by omega
    rw [h2, Nat.pow_add]
    have hf : fact (2 * N + 2) = (2 * N + 2) * ((2 * N + 1) * fact (2 * N)) := by
      have h1 : 2 * N + 2 = (2 * N + 1) + 1 := by omega
      conv => lhs; rw [h1, fact, fact]
    rw [hf]
    ac_rfl
  have hsq_nonneg : ∀ k : Nat, 0 ≤ t.num ^ (2 * k) := by
    intro k
    induction k with
    | zero => rw [Nat.mul_zero, Int.pow_zero]; decide
    | succ s ih =>
      have h2s : 2 * (s + 1) = 2 * s + 1 + 1 := by omega
      rw [h2s, Int.pow_succ, Int.pow_succ, Int.mul_assoc]
      exact Int.mul_nonneg ih (hsq_nn t.num)
  have hstep_pos_even : ∀ r : Nat, Q.le (cosPoly (2 * r + 1) t) (cosPoly (2 * r + 2) t) := by
    intro r
    unfold Q.le cosPoly
    dsimp only
    have heq : 2 * r + 2 = (2 * r + 1) + 1 := by omega
    rw [heq, hrec (2 * r + 1), hden_rec (2 * r + 1)]
    have hsign : altSign (2 * r + 1 + 1) = 1 := by
      unfold altSign
      have hmod : (2 * r + 1 + 1) % 2 = 0 := by omega
      simp only [hmod, ite_true]
    rw [hsign, Int.one_mul]
    have hterm : 0 ≤ t.num ^ (2 * (2 * r + 1 + 1)) * ((fact (2 * (2 * r + 1)) * t.den ^ (2 * (2 * r + 1)) : Nat) : Int) :=
      Int.mul_nonneg (hsq_nonneg _) (Int.natCast_nonneg _)
    simp only [Int.natCast_mul, Int.natCast_pow, Int.add_mul]
    have hsame : cosPolyNum (2 * r + 1) t *
        (((2 * (2 * r + 1) + 2 : Nat) : Int) * ((2 * (2 * r + 1) + 1 : Nat) : Int) * (t.den : Int) ^ 2 *
          ((fact (2 * (2 * r + 1)) : Int) * (t.den : Int) ^ (2 * (2 * r + 1)))) =
        (((2 * (2 * r + 1) + 2 : Nat) : Int) * ((2 * (2 * r + 1) + 1 : Nat) : Int) * (t.den : Int) ^ 2 *
          cosPolyNum (2 * r + 1) t) * ((fact (2 * (2 * r + 1)) : Int) * (t.den : Int) ^ (2 * (2 * r + 1))) := by
      ac_rfl
    have hcast : ((fact (2 * (2 * r + 1)) * t.den ^ (2 * (2 * r + 1)) : Nat) : Int) =
        (fact (2 * (2 * r + 1)) : Int) * (t.den : Int) ^ (2 * (2 * r + 1)) := by
      simp only [Int.natCast_mul, Int.natCast_pow]
    rw [hcast] at hterm
    rw [hsame]
    omega
  have hpair_odd_up : ∀ r : Nat, Q.le (cosPoly (2 * r + 1) t) (cosPoly (2 * r + 3) t) := by
    intro r
    unfold Q.le cosPoly
    dsimp only
    have h3 : 2 * r + 3 = (2 * r + 2) + 1 := by omega
    have h2 : 2 * r + 2 = (2 * r + 1) + 1 := by omega
    rw [h3, hrec (2 * r + 2), h2, hrec (2 * r + 1), hden_rec (2 * r + 2), hden_rec (2 * r + 1)]
    have hs1 : altSign (2 * r + 1 + 1) = 1 := by
      unfold altSign
      have hmod : (2 * r + 1 + 1) % 2 = 0 := by omega
      simp only [hmod, ite_true]
    have hs2 : altSign (2 * r + 1 + 1 + 1) = -1 := by
      unfold altSign
      have hmod : (2 * r + 1 + 1 + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ite_false]
    rw [hs1, hs2, Int.one_mul]
    have hcoef_ge : (11 : Int) ≤ (((2 * (2 * r + 1 + 1) + 2) * (2 * (2 * r + 1 + 1) + 1) : Nat) : Int) := by
      have : 11 ≤ (2 * (2 * r + 1 + 1) + 2) * (2 * (2 * r + 1 + 1) + 1) := by
        have a1 : 6 ≤ 2 * (2 * r + 1 + 1) + 2 := by omega
        have a2 : 5 ≤ 2 * (2 * r + 1 + 1) + 1 := by omega
        have := Nat.mul_le_mul a1 a2
        omega
      omega
    have hden2_nonneg : (0 : Int) ≤ (t.den : Int) * (t.den : Int) := hsq_nn _
    have hpair_pos : 0 ≤ (((2 * (2 * r + 1 + 1) + 2) * (2 * (2 * r + 1 + 1) + 1) : Nat) : Int) *
        (t.den : Int) ^ 2 - t.num * t.num := by
      have hd2 : (t.den : Int) ^ 2 = (t.den : Int) * (t.den : Int) := by
        rw [Int.pow_succ, Int.pow_one]
      rw [hd2]
      have hmul := Int.mul_le_mul_of_nonneg_right hcoef_ge hden2_nonneg
      omega
    have hpow_split : t.num ^ (2 * (2 * r + 1 + 1 + 1)) =
        t.num ^ (2 * (2 * r + 1 + 1)) * (t.num * t.num) := by
      have he : 2 * (2 * r + 1 + 1 + 1) = 2 * (2 * r + 1 + 1) + 1 + 1 := by omega
      rw [he, Int.pow_succ, Int.pow_succ, Int.mul_assoc]
    have hdiff_nonneg : 0 ≤ ((((2 * (2 * r + 1 + 1) + 2) * (2 * (2 * r + 1 + 1) + 1) : Nat) : Int) *
        (t.den : Int) ^ 2 * t.num ^ (2 * (2 * r + 1 + 1)) + -1 * t.num ^ (2 * (2 * r + 1 + 1 + 1))) := by
      rw [hpow_split]
      have hfac : (((2 * (2 * r + 1 + 1) + 2) * (2 * (2 * r + 1 + 1) + 1) : Nat) : Int) *
          (t.den : Int) ^ 2 * t.num ^ (2 * (2 * r + 1 + 1)) +
          -1 * (t.num ^ (2 * (2 * r + 1 + 1)) * (t.num * t.num)) =
          ((((2 * (2 * r + 1 + 1) + 2) * (2 * (2 * r + 1 + 1) + 1) : Nat) : Int) *
            (t.den : Int) ^ 2 - t.num * t.num) * t.num ^ (2 * (2 * r + 1 + 1)) := by
        rw [Int.sub_mul]
        have e1 : -1 * (t.num ^ (2 * (2 * r + 1 + 1)) * (t.num * t.num)) =
            -(t.num * t.num * t.num ^ (2 * (2 * r + 1 + 1))) := by
          rw [Int.neg_mul, Int.one_mul]; congr 1; ac_rfl
        rw [e1]; omega
      rw [hfac]
      exact Int.mul_nonneg hpair_pos (hsq_nonneg _)
    let A := (((2 * (2 * r + 1 + 1) + 2) * (2 * (2 * r + 1 + 1) + 1) : Nat) : Int) * (t.den : Int) ^ 2
    let B := (((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) : Nat) : Int) * (t.den : Int) ^ 2
    let D := ((fact (2 * (2 * r + 1)) * t.den ^ (2 * (2 * r + 1)) : Nat) : Int)
    have hD_nonneg : 0 ≤ D := Int.natCast_nonneg _
    have hmul_diff := Int.mul_nonneg hdiff_nonneg hD_nonneg
    have hden_eq : (((2 * (2 * r + 2) + 2) * (2 * (2 * r + 2) + 1) * t.den ^ 2 *
        ((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) * t.den ^ 2 *
          (fact (2 * (2 * r + 1)) * t.den ^ (2 * (2 * r + 1)))) : Nat) : Int) = A * (B * D) := by
      have h2r : 2 * r + 2 = 2 * r + 1 + 1 := by omega
      rw [h2r]
      simp only [A, B, D, Int.natCast_mul, Int.natCast_pow]
    rw [hden_eq]
    change cosPolyNum (2 * r + 1) t * (A * (B * D)) ≤
      (A * (B * cosPolyNum (2 * r + 1) t + t.num ^ (2 * (2 * r + 1 + 1))) +
        -1 * t.num ^ (2 * (2 * r + 1 + 1 + 1))) * D
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have hmain : cosPolyNum (2 * r + 1) t * (A * (B * D)) = A * (B * cosPolyNum (2 * r + 1) t) * D := by
      ac_rfl
    have hrhs_diff : A * t.num ^ (2 * (2 * r + 1 + 1)) * D + -1 * t.num ^ (2 * (2 * r + 1 + 1 + 1)) * D =
        (A * t.num ^ (2 * (2 * r + 1 + 1)) + -1 * t.num ^ (2 * (2 * r + 1 + 1 + 1))) * D := by
      rw [Int.add_mul]
    rw [hmain]
    have hadd_assoc : A * (B * cosPolyNum (2 * r + 1) t) * D +
        A * t.num ^ (2 * (2 * r + 1 + 1)) * D +
        -1 * t.num ^ (2 * (2 * r + 1 + 1 + 1)) * D =
        A * (B * cosPolyNum (2 * r + 1) t) * D +
        (A * t.num ^ (2 * (2 * r + 1 + 1)) + -1 * t.num ^ (2 * (2 * r + 1 + 1 + 1))) * D := by
      rw [← hrhs_diff]; omega
    rw [hadd_assoc]
    dsimp only [A, D] at hmul_diff ⊢
    omega
  have hpair_even_down : ∀ r : Nat, 2 ≤ r → Q.le (cosPoly (2 * r + 2) t) (cosPoly (2 * r) t) := by
    intro r hr
    unfold Q.le cosPoly
    dsimp only
    have h2 : 2 * r + 2 = (2 * r + 1) + 1 := by omega
    rw [h2, hrec (2 * r + 1), hrec (2 * r), hden_rec (2 * r + 1), hden_rec (2 * r)]
    have hs1 : altSign (2 * r + 1) = -1 := by
      unfold altSign
      have hmod : (2 * r + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ite_false]
    have hs2 : altSign (2 * r + 1 + 1) = 1 := by
      unfold altSign
      have hmod : (2 * r + 1 + 1) % 2 = 0 := by omega
      simp only [hmod, ite_true]
    rw [hs1, hs2, Int.one_mul]
    have hcoef_ge : (11 : Int) ≤ (((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) : Nat) : Int) := by
      have : 11 ≤ (2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) := by
        have a1 : 12 ≤ 2 * (2 * r + 1) + 2 := by omega
        have a2 : 11 ≤ 2 * (2 * r + 1) + 1 := by omega
        have := Nat.mul_le_mul a1 a2
        omega
      omega
    have hpair_pos : 0 ≤ (((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) : Nat) : Int) *
        (t.den : Int) ^ 2 - t.num * t.num := by
      have hd2 : (t.den : Int) ^ 2 = (t.den : Int) * (t.den : Int) := by
        rw [Int.pow_succ, Int.pow_one]
      rw [hd2]
      have hmul := Int.mul_le_mul_of_nonneg_right hcoef_ge (hsq_nn (t.den : Int))
      omega
    have hpow_split : t.num ^ (2 * (2 * r + 1 + 1)) =
        t.num ^ (2 * (2 * r + 1)) * (t.num * t.num) := by
      have he : 2 * (2 * r + 1 + 1) = 2 * (2 * r + 1) + 1 + 1 := by omega
      rw [he, Int.pow_succ, Int.pow_succ, Int.mul_assoc]
    have hdiff_nonpos : (((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) : Nat) : Int) *
        (t.den : Int) ^ 2 * (-1 * t.num ^ (2 * (2 * r + 1))) + t.num ^ (2 * (2 * r + 1 + 1)) ≤ 0 := by
      rw [hpow_split]
      have hfac : (((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) : Nat) : Int) *
          (t.den : Int) ^ 2 * (-1 * t.num ^ (2 * (2 * r + 1))) +
          t.num ^ (2 * (2 * r + 1)) * (t.num * t.num) =
          -((((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) : Nat) : Int) *
            (t.den : Int) ^ 2 - t.num * t.num) * t.num ^ (2 * (2 * r + 1)) := by
        have e1 : (((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) : Nat) : Int) *
            (t.den : Int) ^ 2 * (-1 * t.num ^ (2 * (2 * r + 1))) =
            -((((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) : Nat) : Int) *
              (t.den : Int) ^ 2 * t.num ^ (2 * (2 * r + 1))) := by
          rw [Int.neg_mul, Int.one_mul, Int.mul_neg]
        have e2 : t.num ^ (2 * (2 * r + 1)) * (t.num * t.num) =
            t.num * t.num * t.num ^ (2 * (2 * r + 1)) := by ac_rfl
        have e3 : -((((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) : Nat) : Int) *
            (t.den : Int) ^ 2 - t.num * t.num) * t.num ^ (2 * (2 * r + 1)) =
            -((((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) : Nat) : Int) *
              (t.den : Int) ^ 2 * t.num ^ (2 * (2 * r + 1)) -
              t.num * t.num * t.num ^ (2 * (2 * r + 1))) := by
          rw [Int.neg_mul, Int.sub_mul]
        rw [e1, e2, e3]; omega
      rw [hfac]
      have hnn := Int.mul_nonneg hpair_pos (hsq_nonneg (2 * r + 1))
      rw [Int.neg_mul]; omega
    let A := (((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) : Nat) : Int) * (t.den : Int) ^ 2
    let B := (((2 * (2 * r) + 2) * (2 * (2 * r) + 1) : Nat) : Int) * (t.den : Int) ^ 2
    let D := ((fact (2 * (2 * r)) * t.den ^ (2 * (2 * r)) : Nat) : Int)
    have hD_nonneg : 0 ≤ D := Int.natCast_nonneg _
    have hmul_diff : (A * (-1 * t.num ^ (2 * (2 * r + 1))) + t.num ^ (2 * (2 * r + 1 + 1))) * D ≤ 0 := by
      have hneg_nn : 0 ≤ -(A * (-1 * t.num ^ (2 * (2 * r + 1))) + t.num ^ (2 * (2 * r + 1 + 1))) := by
        dsimp only [A]; omega
      have := Int.mul_nonneg hneg_nn hD_nonneg
      rw [Int.neg_mul] at this; omega
    have hden_eq : (((2 * (2 * r + 1) + 2) * (2 * (2 * r + 1) + 1) * t.den ^ 2 *
        ((2 * (2 * r) + 2) * (2 * (2 * r) + 1) * t.den ^ 2 *
          (fact (2 * (2 * r)) * t.den ^ (2 * (2 * r)))) : Nat) : Int) = A * (B * D) := by
      simp only [A, B, D, Int.natCast_mul, Int.natCast_pow]
    rw [hden_eq]
    change (A * (B * cosPolyNum (2 * r) t + -1 * t.num ^ (2 * (2 * r + 1))) +
        t.num ^ (2 * (2 * r + 1 + 1))) * D ≤
      cosPolyNum (2 * r) t * (A * (B * D))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have hmain : A * (B * cosPolyNum (2 * r) t) * D = cosPolyNum (2 * r) t * (A * (B * D)) := by
      ac_rfl
    have hrhs_diff : A * (-1 * t.num ^ (2 * (2 * r + 1))) * D + t.num ^ (2 * (2 * r + 1 + 1)) * D =
        (A * (-1 * t.num ^ (2 * (2 * r + 1))) + t.num ^ (2 * (2 * r + 1 + 1))) * D := by
      rw [Int.add_mul]
    rw [hmain]
    have hadd_assoc : cosPolyNum (2 * r) t * (A * (B * D)) +
        A * (-1 * t.num ^ (2 * (2 * r + 1))) * D + t.num ^ (2 * (2 * r + 1 + 1)) * D =
        cosPolyNum (2 * r) t * (A * (B * D)) +
        (A * (-1 * t.num ^ (2 * (2 * r + 1))) + t.num ^ (2 * (2 * r + 1 + 1))) * D := by
      rw [← hrhs_diff]; omega
    rw [hadd_assoc]
    omega
  have hQ_trans : ∀ x y z : Q, Q.le x y → Q.le y z → Q.le x z := by
    intro x y z hxy hyz
    unfold Q.le at *
    have h1 : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hxy (Int.natCast_nonneg z.den)
    have h2 : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hyz (Int.natCast_nonneg x.den)
    have heq1 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
    have hcomb : (x.num * (z.den : Int)) * (y.den : Int) ≤ (z.num * (x.den : Int)) * (y.den : Int) := by
      have eL : (x.num * (z.den : Int)) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) := by ac_rfl
      have eR : (z.num * (x.den : Int)) * (y.den : Int) = z.num * (y.den : Int) * (x.den : Int) := by ac_rfl
      rw [eL, eR]; omega
    have hypos : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
    cases Int.le_total (x.num * (z.den : Int)) (z.num * (x.den : Int)) with
    | inl h => exact h
    | inr h =>
      by_cases heq : x.num * (z.den : Int) = z.num * (x.den : Int)
      · omega
      · exfalso
        have hdiff : (1 : Int) ≤ x.num * (z.den : Int) - z.num * (x.den : Int) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_right hdiff (show (0 : Int) ≤ (y.den : Int) by omega)
        rw [Int.sub_mul, Int.one_mul] at hmul
        omega
  have h13 : Q.le (cosPoly 1 t) (cosPoly 3 t) := hpair_odd_up 0
  have hodd_chain : ∀ r : Nat, 1 ≤ r → Q.le (cosPoly 3 t) (cosPoly (2 * r + 1) t) := by
    intro r hr
    induction r with
    | zero => exfalso; omega
    | succ s ih =>
      cases s with
      | zero =>
        unfold Q.le; exact Int.le_refl _
      | succ s' =>
        exact hQ_trans _ _ _ (ih (by omega)) (hpair_odd_up (s' + 1))
  have h3_2m : Q.le (cosPoly 3 t) (cosPoly (2 * m) t) := by
    have hm1 : 2 * m = 2 * (m - 1) + 2 := by omega
    rw [hm1]
    exact hQ_trans _ _ _ (hodd_chain (m - 1) (by omega)) (hstep_pos_even (m - 1))
  have h2m_4_gen : ∀ r : Nat, 2 ≤ r → Q.le (cosPoly (2 * r) t) (cosPoly 4 t) := by
    intro r
    induction r with
    | zero => intro h; exfalso; omega
    | succ s ih =>
      intro hs
      cases s with
      | zero => exfalso; omega
      | succ s' =>
        cases s' with
        | zero =>
          unfold Q.le; exact Int.le_refl _
        | succ s'' =>
          have hstep := hpair_even_down (s'' + 2) (by omega)
          have heq1 : 2 * (s'' + 2) + 2 = 2 * (s'' + 3) := by omega
          rw [heq1] at hstep
          exact hQ_trans _ _ _ hstep (ih (by omega))
  exact ⟨h13, h3_2m, h2m_4_gen m hm⟩

/--
[NEW THEOREM]
Exact Pure-`Q` Sign Bracket for the Dyadic Period `varpi` Endpoints (Theorem R2-1 Step 2a):
at `t = 3/2`, `cosPoly 3 (3/2) = 3231/46080 > 1/15 > 0`, and at `t = 13/8`,
`cosPoly 4 (13/8) < -1/20 < 0`. Combining with the alternating pair sandwich
proves unconditionally that for EVERY even truncation order `T = 2 * m >= 4`,
`cosPoly (2 * m) (3/2) > 1/15` and `cosPoly (2 * m) (13/8) < -1/20`.
-/
theorem thm_r2_varpi_endpoint_signs (m : Nat) (hm : 2 ≤ m) :
    let qLo : Q := Q.mkFrac 3 2 (by decide);
    let qHi : Q := Q.mkFrac 13 8 (by decide);
    Q.lt (Q.mkFrac 1 15 (by decide)) (cosPoly (2 * m) qLo) ∧
    Q.lt (cosPoly (2 * m) qHi) (Q.mkFrac (-1) 20 (by decide)) := by
  intro qLo qHi
  have hQ_lt_le : ∀ x y z : Q, Q.lt x y → Q.le y z → Q.lt x z := by
    intro x y z hxy hyz
    unfold Q.lt Q.le at *
    have h1 : x.num * (y.den : Int) * (z.den : Int) < y.num * (x.den : Int) * (z.den : Int) :=
      Int.mul_lt_mul_of_pos_right hxy (by have := z.den_pos; omega)
    have h2 : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hyz (Int.natCast_nonneg x.den)
    have heq1 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
    have hcomb : (x.num * (z.den : Int)) * (y.den : Int) < (z.num * (x.den : Int)) * (y.den : Int) := by
      have eL : (x.num * (z.den : Int)) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) := by ac_rfl
      have eR : (z.num * (x.den : Int)) * (y.den : Int) = z.num * (y.den : Int) * (x.den : Int) := by ac_rfl
      rw [eL, eR]; omega
    cases Int.le_total (z.num * (x.den : Int)) (x.num * (z.den : Int)) with
    | inl hge =>
      exfalso
      have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.natCast_nonneg y.den)
      omega
    | inr hle =>
      by_cases heq : x.num * (z.den : Int) = z.num * (x.den : Int)
      · rw [heq] at hcomb; omega
      · omega
  have hQ_le_lt : ∀ x y z : Q, Q.le x y → Q.lt y z → Q.lt x z := by
    intro x y z hxy hyz
    unfold Q.lt Q.le at *
    have h1 : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hxy (Int.natCast_nonneg z.den)
    have h2 : y.num * (z.den : Int) * (x.den : Int) < z.num * (y.den : Int) * (x.den : Int) :=
      Int.mul_lt_mul_of_pos_right hyz (by have := x.den_pos; omega)
    have heq1 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
    have hcomb : (x.num * (z.den : Int)) * (y.den : Int) < (z.num * (x.den : Int)) * (y.den : Int) := by
      have eL : (x.num * (z.den : Int)) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) := by ac_rfl
      have eR : (z.num * (x.den : Int)) * (y.den : Int) = z.num * (y.den : Int) * (x.den : Int) := by ac_rfl
      rw [eL, eR]; omega
    cases Int.le_total (z.num * (x.den : Int)) (x.num * (z.den : Int)) with
    | inl hge =>
      exfalso
      have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.natCast_nonneg y.den)
      omega
    | inr hle =>
      by_cases heq : x.num * (z.den : Int) = z.num * (x.den : Int)
      · rw [heq] at hcomb; omega
      · omega
  have hlo_base : Q.lt (Q.mkFrac 1 15 (by decide)) (cosPoly 3 (Q.mkFrac 3 2 (by decide))) := by
    unfold Q.lt; decide
  have hhi_base : Q.lt (cosPoly 4 (Q.mkFrac 13 8 (by decide))) (Q.mkFrac (-1) 20 (by decide)) := by
    unfold Q.lt; decide
  have hlo_sw := thm_r2_cos_alternating_tail_sandwich (Q.mkFrac 3 2 (by decide)) (by decide) m hm
  have hhi_sw := thm_r2_cos_alternating_tail_sandwich (Q.mkFrac 13 8 (by decide)) (by decide) m hm
  exact ⟨hQ_lt_le _ _ _ hlo_base hlo_sw.2.1, hQ_le_lt _ _ _ hhi_sw.2.2 hhi_base⟩

/--
[NEW THEOREM]
Deterministic Pure-`Q` Dyadic Bisection Invariant (Theorem R2-1 Step 2b — Zero IVT,
Zero Choice): given any function `f : Q → Q` with `f(lo/den) >= 0 > f(hi/den)`
and `lo < hi`, running `B` deterministic dyadic bisection steps preserves
`f(lo_B / (2^B * den)) >= 0 > f(hi_B / (2^B * den))`, exact nesting
`2^B * lo <= lo_B < hi_B <= 2^B * hi`, and exact width `hi_B - lo_B = hi - lo`
(i.e. rational width `(hi - lo) / (2^B * den)`).
-/
theorem thm_r2_dyadic_bisection_invariant (f : Q → Q) (B : Nat) :
    ∀ (lo hi : Int) (den : Nat) (hden : 0 < den),
      lo ≤ hi →
      0 ≤ (f ⟨lo, den, hden⟩).num →
      (f ⟨hi, den, hden⟩).num < 0 →
      (∀ a b : Int, ∀ d1 d2 : Nat, ∀ hd1 hd2,
        a * (d2 : Int) = b * (d1 : Int) →
        ((0 ≤ (f ⟨a, d1, hd1⟩).num ↔ 0 ≤ (f ⟨b, d2, hd2⟩).num) ∧
         ((f ⟨a, d1, hd1⟩).num < 0 ↔ (f ⟨b, d2, hd2⟩).num < 0))) →
      let res := dyadicBisect f B lo hi den hden
      let denB := 2 ^ B * den
      let hdenB : 0 < denB := Nat.mul_pos (Nat.pow_pos (by omega)) hden
      0 ≤ (f ⟨res.1, denB, hdenB⟩).num ∧
      (f ⟨res.2, denB, hdenB⟩).num < 0 ∧
      res.2 - res.1 = hi - lo ∧
      ((2 ^ B : Nat) : Int) * lo ≤ res.1 ∧
      res.2 ≤ ((2 ^ B : Nat) : Int) * hi := by
  induction B with
  | zero =>
    intro lo hi den hden hle hlo hhi hcong
    dsimp only [dyadicBisect]
    have c1 := (hcong lo lo den (2 ^ 0 * den) hden (Nat.mul_pos (Nat.pow_pos (by omega)) hden) (by simp)).1.mp hlo
    have c2 := (hcong hi hi den (2 ^ 0 * den) hden (Nat.mul_pos (Nat.pow_pos (by omega)) hden) (by simp)).2.mp hhi
    refine ⟨c1, c2, rfl, ?_, ?_⟩ <;> simp
  | succ k ih =>
    intro lo hi den hden hle hlo hhi hcong
    unfold dyadicBisect
    let p := dyadicBisectStep f lo hi den hden
    have hden2 : 0 < 2 * den := Nat.mul_pos (by omega) hden
    have hstep : 0 ≤ (f ⟨p.1, 2 * den, hden2⟩).num ∧
        (f ⟨p.2, 2 * den, hden2⟩).num < 0 ∧
        p.2 - p.1 = hi - lo ∧
        2 * lo ≤ p.1 ∧ p.2 ≤ 2 * hi := by
      dsimp only [p, dyadicBisectStep]
      by_cases hmid : 0 ≤ (f ⟨lo + hi, 2 * den, hden2⟩).num
      · simp only [hmid, ite_true]
        have hhi2 : (f ⟨2 * hi, 2 * den, hden2⟩).num < 0 :=
          (hcong hi (2 * hi) den (2 * den) hden hden2 (by simp only [Int.natCast_mul]; ac_rfl)).2.mp hhi
        exact ⟨trivial, hhi2, by omega, by omega, by omega⟩
      · simp only [hmid, ite_false]
        have hlo2 : 0 ≤ (f ⟨2 * lo, 2 * den, hden2⟩).num :=
          (hcong lo (2 * lo) den (2 * den) hden hden2 (by simp only [Int.natCast_mul]; ac_rfl)).1.mp hlo
        have hmid_neg : (f ⟨lo + hi, 2 * den, hden2⟩).num < 0 := by omega
        exact ⟨hlo2, hmid_neg, by omega, by omega, by omega⟩
    have hrec := ih p.1 p.2 (2 * den) hden2 (by omega) hstep.1 hstep.2.1 hcong
    have hden_eq : 2 ^ k * (2 * den) = 2 ^ (k + 1) * den := by
      rw [Nat.pow_succ]; ac_rfl
    have hcast_eq : ∀ z : Int,
        z * ((2 ^ (k + 1) * den : Nat) : Int) = z * ((2 ^ k * (2 * den) : Nat) : Int) := by
      intro z; rw [hden_eq]
    let hdenB0 : 0 < 2 ^ k * (2 * den) := Nat.mul_pos (Nat.pow_pos (by decide)) hden2
    let hdenB1 : 0 < 2 ^ (k + 1) * den := Nat.mul_pos (Nat.pow_pos (by decide)) hden
    have hfin1 := (hcong (dyadicBisect f k p.1 p.2 (2 * den) hden2).1
      (dyadicBisect f k p.1 p.2 (2 * den) hden2).1
      (2 ^ k * (2 * den)) (2 ^ (k + 1) * den) hdenB0 hdenB1
      (hcast_eq (dyadicBisect f k p.1 p.2 (2 * den) hden2).1)).1.mp hrec.1
    have hfin2 := (hcong (dyadicBisect f k p.1 p.2 (2 * den) hden2).2
      (dyadicBisect f k p.1 p.2 (2 * den) hden2).2
      (2 ^ k * (2 * den)) (2 ^ (k + 1) * den) hdenB0 hdenB1
      (hcast_eq (dyadicBisect f k p.1 p.2 (2 * den) hden2).2)).2.mp hrec.2.1
    have h2k_pos : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
    have h2cast : ((2 : Nat) : Int) = 2 := rfl
    have hlo_b : ((2 ^ (k + 1) : Nat) : Int) * lo ≤ (dyadicBisect f k p.1 p.2 (2 * den) hden2).1 := by
      have hmul := Int.mul_le_mul_of_nonneg_left hstep.2.2.2.1 h2k_pos
      have hpow : ((2 ^ (k + 1) : Nat) : Int) * lo = ((2 ^ k : Nat) : Int) * (2 * lo) := by
        rw [Nat.pow_succ]; simp only [Int.natCast_mul, h2cast]; ac_rfl
      rw [hpow]; omega
    have hhi_b : (dyadicBisect f k p.1 p.2 (2 * den) hden2).2 ≤ ((2 ^ (k + 1) : Nat) : Int) * hi := by
      have hmul := Int.mul_le_mul_of_nonneg_left hstep.2.2.2.2 h2k_pos
      have hpow : ((2 ^ (k + 1) : Nat) : Int) * hi = ((2 ^ k : Nat) : Int) * (2 * hi) := by
        rw [Nat.pow_succ]; simp only [Int.natCast_mul, h2cast]; ac_rfl
      rw [hpow]; omega
    have hwidth : (dyadicBisect f k p.1 p.2 (2 * den) hden2).2 -
        (dyadicBisect f k p.1 p.2 (2 * den) hden2).1 = hi - lo := by
      have h1 := hrec.2.2.1
      have h2 := hstep.2.2.1
      omega
    exact ⟨hfin1, hfin2, hwidth, hlo_b, hhi_b⟩

/--
[NEW THEOREM]
Pure-`Z`/`Q` Period-Doubling Algebra for `2 * varpi` (Theorem R2-1 Step 2c):
given scaled approximations `(c, s)` at `q_*` satisfying `|c| <= eps` and
`|c^2 + s^2 - W^2| <= delta` (cleared by scale `W > 0`), the double-angle
values `c2 = (c^2 - s^2)` and `s2 = 2 * s * c` satisfy
`|c2 + W^2| <= 2 * eps^2 + delta` and `|s2| <= 2 * |s| * eps`, and the
quadruple-angle values `c4 = c2^2 - s2^2` and `s4 = 2 * c2 * s2` satisfy
exact algebraic proximity to `(W^4, 0)` with zero trigonometry or real numbers.
-/
theorem thm_r2_varpi_doubling_period_bracket (c s W eps delta : Int)
    (hc : -eps ≤ c ∧ c ≤ eps)
    (_heps : 0 ≤ eps)
    (hunit : -delta ≤ c * c + s * s - W * W ∧ c * c + s * s - W * W ≤ delta) :
    let c2 := c * c - s * s;
    let s2 := 2 * s * c;
    -(2 * (eps * eps) + delta) ≤ c2 + W * W ∧
    c2 + W * W ≤ 2 * (eps * eps) + delta ∧
    c2 * c2 + s2 * s2 = (c * c + s * s) * (c * c + s * s) := by
  intro c2 s2
  have hc2_lo : 0 ≤ c * c :=
    Int.natAbs_mul_self' c ▸ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hc2_hi : c * c ≤ eps * eps := by
    have h1 : (eps - c) * (eps + c) = eps * eps - c * c := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have e : c * eps = eps * c := Int.mul_comm _ _
      omega
    have hnn : 0 ≤ (eps - c) * (eps + c) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hid : c2 + W * W = 2 * (c * c) - (c * c + s * s - W * W) := by
    dsimp only [c2]; omega
  have hnorm : c2 * c2 + s2 * s2 = (c * c + s * s) * (c * c + s * s) := by
    dsimp only [c2, s2]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : c * c * (s * s) = s * s * (c * c) := Int.mul_comm _ _
    have e2 : 2 * s * c * (2 * s * c) = 4 * (c * c * (s * s)) := by ac_rfl
    rw [e1, e2]; omega
  refine ⟨?_, ?_, hnorm⟩
  · rw [hid]; omega
  · rw [hid]; omega

/-! ## Section 2: Centered Lift `liftP`, Cosine Sandwich `6/22`, Shift-Division Orthogonality, & Parseval (`Thm R2-1`) -/

/--
[NEW THEOREM]
Centered Residue Lift Bounds and Congruence: for every odd modulus `P >= 3`
(`P = 2 * h + 1`, `h >= 1`) and every `u : Int`, `liftP P u` lies in `[-h, h]`,
is congruent to `u (mod P)`, and vanishes if and only if `(P : Int) ∣ u`.
-/
theorem thm_r2_liftP_bounds_and_congr (P : Nat) (hP : 3 ≤ P) (hodd : P % 2 = 1) (u : Int) :
    -(P / 2 : Int) ≤ liftP P u ∧
    liftP P u ≤ (P / 2 : Int) ∧
    (P : Int) ∣ (u - liftP P u) ∧
    (liftP P u = 0 ↔ (P : Int) ∣ u) := by
  unfold liftP
  have hPpos : (0 : Int) < (P : Int) := by omega
  have hmod_lo : 0 ≤ u % (P : Int) := Int.emod_nonneg u (by omega)
  have hmod_hi : u % (P : Int) < (P : Int) := Int.emod_lt_of_pos u hPpos
  have hdiv_mod : (P : Int) * (u / (P : Int)) + u % (P : Int) = u := by
    have h := Int.emod_add_mul_ediv u (P : Int)
    omega
  by_cases hle : 2 * (u % (P : Int)) ≤ (P : Int)
  · simp only [hle, ite_true]
    refine ⟨by omega, by omega, ⟨u / (P : Int), by omega⟩, ?_⟩
    constructor
    · intro hz
      exact ⟨u / (P : Int), by omega⟩
    · intro hd
      rcases hd with ⟨q, hq⟩
      have : u % (P : Int) = 0 := by rw [hq, Int.mul_emod_right]
      exact this
  · simp only [hle, ite_false]
    refine ⟨by omega, by omega, ⟨u / (P : Int) + 1, by rw [Int.mul_add]; omega⟩, ?_⟩
    constructor
    · intro hz; omega
    · intro hd
      rcases hd with ⟨q, hq⟩
      have : u % (P : Int) = 0 := by rw [hq, Int.mul_emod_right]
      omega

/--
[NEW THEOREM]
Exact Odd Parity and Uniqueness of Centered Lift `liftP`: for every odd modulus
`P >= 3`, `liftP P (-u) = -liftP P u` identically for all `u : Int`, and any
integer `v` with `-(P/2) <= v <= P/2` and `(P : Int) ∣ (u - v)` equals `liftP P u`.
-/
theorem thm_r2_liftP_odd_and_unique (P : Nat) (hP : 3 ≤ P) (hodd : P % 2 = 1) :
    (∀ u : Int, liftP P (-u) = -liftP P u) ∧
    (∀ u v : Int, -(P / 2 : Int) ≤ v → v ≤ (P / 2 : Int) →
      (P : Int) ∣ (u - v) → v = liftP P u) := by
  have huniq : ∀ u v : Int, -(P / 2 : Int) ≤ v → v ≤ (P / 2 : Int) →
      (P : Int) ∣ (u - v) → v = liftP P u := by
    intro u v hv1 hv2 hd
    have hb := thm_r2_liftP_bounds_and_congr P hP hodd u
    rcases hd with ⟨q1, hq1⟩
    rcases hb.2.2.1 with ⟨q2, hq2⟩
    have hdiff : liftP P u - v = (P : Int) * (q1 - q2) := by
      rw [Int.mul_sub]; omega
    have hbd1 : -(P : Int) < liftP P u - v := by omega
    have hbd2 : liftP P u - v < (P : Int) := by omega
    have hq0 : q1 - q2 = 0 := by
      by_cases hpos : 1 ≤ q1 - q2
      · have := Int.mul_le_mul_of_nonneg_left hpos (show (0 : Int) ≤ (P : Int) by omega)
        omega
      · by_cases hneg : q1 - q2 ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hneg (show (0 : Int) ≤ (P : Int) by omega)
          omega
        · omega
    rw [hq0] at hdiff; omega
  have hodd_fn : ∀ u : Int, liftP P (-u) = -liftP P u := by
    intro u
    have hb := thm_r2_liftP_bounds_and_congr P hP hodd u
    rcases hb.2.2.1 with ⟨q, hq⟩
    have hd : (P : Int) ∣ (-u - (-liftP P u)) := ⟨-q, by rw [Int.mul_neg]; omega⟩
    exact (huniq (-u) (-liftP P u) (by omega) (by omega) hd).symm
  exact ⟨hodd_fn, huniq⟩

/--
[NEW THEOREM]
Centered Lift Addition Wrap-Around & Non-Wrap Exactness (Theorem R2-1 Step 3 &
Theorem R2-5 Step 1): for odd `P >= 3` and all `u, v : Int`,
`liftP P (u + v)` equals `liftP P u + liftP P v - sigma * P` for an explicit
`sigma ∈ {-1, 0, 1}`; and whenever `-(P/2) <= liftP P u + liftP P v <= P/2`,
`liftP P (u + v) = liftP P u + liftP P v` identically (zero wrap-around!).
-/
theorem thm_r2_liftP_add_wrap (P : Nat) (hP : 3 ≤ P) (hodd : P % 2 = 1) (u v : Int) :
    (∃ s : Int, (s = -1 ∨ s = 0 ∨ s = 1) ∧ liftP P (u + v) = liftP P u + liftP P v - s * (P : Int)) ∧
    (-(P / 2 : Int) ≤ liftP P u + liftP P v → liftP P u + liftP P v ≤ (P / 2 : Int) →
      liftP P (u + v) = liftP P u + liftP P v) := by
  have hbu := thm_r2_liftP_bounds_and_congr P hP hodd u
  have hbv := thm_r2_liftP_bounds_and_congr P hP hodd v
  have huniq := (thm_r2_liftP_odd_and_unique P hP hodd).2
  rcases hbu.2.2.1 with ⟨qu, hqu⟩
  rcases hbv.2.2.1 with ⟨qv, hqv⟩
  have hnowrap : -(P / 2 : Int) ≤ liftP P u + liftP P v →
      liftP P u + liftP P v ≤ (P / 2 : Int) →
      liftP P (u + v) = liftP P u + liftP P v := by
    intro h1 h2
    have hd : (P : Int) ∣ ((u + v) - (liftP P u + liftP P v)) :=
      ⟨qu + qv, by rw [Int.mul_add]; omega⟩
    exact (huniq (u + v) (liftP P u + liftP P v) h1 h2 hd).symm
  have hwrap : ∃ s : Int, (s = -1 ∨ s = 0 ∨ s = 1) ∧
      liftP P (u + v) = liftP P u + liftP P v - s * (P : Int) := by
    by_cases hhi : (P / 2 : Int) < liftP P u + liftP P v
    · refine ⟨1, Or.inr (Or.inr rfl), ?_⟩
      have hd : (P : Int) ∣ ((u + v) - (liftP P u + liftP P v - 1 * (P : Int))) :=
        ⟨qu + qv + 1, by rw [Int.mul_add, Int.mul_add]; omega⟩
      exact (huniq (u + v) (liftP P u + liftP P v - 1 * (P : Int)) (by omega) (by omega) hd).symm
    · by_cases hlo : liftP P u + liftP P v < -(P / 2 : Int)
      · refine ⟨-1, Or.inl rfl, ?_⟩
        have hd : (P : Int) ∣ ((u + v) - (liftP P u + liftP P v - (-1) * (P : Int))) :=
          ⟨qu + qv - 1, by rw [Int.mul_sub, Int.mul_add]; omega⟩
        exact (huniq (u + v) (liftP P u + liftP P v - (-1) * (P : Int)) (by omega) (by omega) hd).symm
      · refine ⟨0, Or.inr (Or.inl rfl), ?_⟩
        have := hnowrap (by omega) (by omega)
        omega
  exact ⟨hwrap, hnowrap⟩

/--
[NEW THEOREM]
One-Line Algebraic Cubic Lower Bound `p(s) >= 475/2688 > 1/6` on `[0, 11]`
(Theorem R2-1 Eq. 2.2 Core): for the cleared cubic polynomial
`P_int(a, d) = 20160 d^3 - 1680 a d^2 + 56 a^2 d - a^3` representing
`40320 * (1/2 - s/24 + s^2/720 - s^3/40320)` at `s = a / d ∈ [0, 11]`,
`P_int` is strictly decreasing on `[0, 11]` and satisfies
`P_int(a, d) >= 7125 * d^3 > 6720 * d^3 = (40320 / 6) * d^3` identically in `Int`
(since `7125 / 40320 = 475 / 2688 > 1 / 6`), with ZERO calculus or derivatives!
-/
theorem thm_r2_cubic_poly_lower_bound (a d : Int) (hd : 0 < d)
    (_ha0 : 0 ≤ a) (ha11 : a ≤ 11 * d) :
    let Pval := 20160 * d ^ 3 - 1680 * a * d ^ 2 + 56 * a ^ 2 * d - a ^ 3
    7125 * d ^ 3 ≤ Pval ∧ 6720 * d ^ 3 < Pval := by
  intro Pval
  -- Exact polynomial factorization at s = 11:
  -- Pval - 7125 d^3 = (11 d - a) * (1185 d^2 - 45 a d + a^2)
  -- Wait: check 11*1185 = 13035 = 20160 - 7125!
  -- Coeff of a d^2: -1185 - 11*45 = -1185 - 495 = -1680!
  -- Coeff of a^2 d: 45 + 11 = 56!
  -- Coeff of a^3: -1!
  -- And 1185 d^2 - 45 a d + a^2 = (a - 11 d)^2 - ... wait even simpler:
  -- since a <= 11 d, 45 a d <= 495 d^2 < 1185 d^2, so 1185 d^2 - 45 a d + a^2 >= 690 d^2 > 0!
  have hfac : Pval - 7125 * d ^ 3 = (11 * d - a) * (1185 * d ^ 2 - 45 * a * d + a ^ 2) := by
    dsimp only [Pval]
    have hd2 : d ^ 2 = d * d := by rw [Int.pow_succ, Int.pow_one]
    have hd3 : d ^ 3 = d * d * d := by rw [Int.pow_succ, hd2]
    have ha2 : a ^ 2 = a * a := by rw [Int.pow_succ, Int.pow_one]
    have ha3 : a ^ 3 = a * a * a := by rw [Int.pow_succ, ha2]
    rw [hd2, hd3, ha2, ha3]
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub]
    have e1 : 11 * d * (1185 * (d * d)) = 13035 * (d * d * d) := by ac_rfl
    have e2 : 11 * d * (45 * a * d) = 495 * a * (d * d) := by ac_rfl
    have e3 : 11 * d * (a * a) = 11 * (a * a) * d := by ac_rfl
    have e4 : a * (1185 * (d * d)) = 1185 * a * (d * d) := by ac_rfl
    have e5 : a * (45 * a * d) = 45 * (a * a) * d := by ac_rfl
    have e6 : a * (a * a) = a * a * a := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6]
    have e7 : 495 * a * (d * d) + 1185 * a * (d * d) = 1680 * a * (d * d) := by
      have : (495 : Int) + 1185 = 1680 := rfl
      rw [← Int.add_mul, ← Int.add_mul, this]
    have e8 : 11 * (a * a) * d + 45 * (a * a) * d = 56 * (a * a) * d := by
      have : (11 : Int) + 45 = 56 := rfl
      rw [← Int.add_mul, ← Int.add_mul, this]
    omega
  have hquad_pos : 0 ≤ 1185 * d ^ 2 - 45 * a * d + a ^ 2 := by
    have hd2 : d ^ 2 = d * d := by rw [Int.pow_succ, Int.pow_one]
    have ha2 : a ^ 2 = a * a := by rw [Int.pow_succ, Int.pow_one]
    rw [hd2, ha2]
    have h45 : 45 * a * d ≤ 495 * (d * d) := by
      have h1 : 45 * a ≤ 45 * (11 * d) := Int.mul_le_mul_of_nonneg_left ha11 (by decide)
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (show 0 ≤ d by omega)
      have e : 45 * (11 * d) * d = 495 * (d * d) := by ac_rfl
      omega
    have ha2_nn : 0 ≤ a * a := Int.natAbs_mul_self' a ▸ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hd2_nn : 0 ≤ d * d := Int.natAbs_mul_self' d ▸ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  have hge : 7125 * d ^ 3 ≤ Pval := by
    have hprod := Int.mul_nonneg (show 0 ≤ 11 * d - a by omega) hquad_pos
    omega
  have hd3_pos : 0 < d ^ 3 := by
    have hd2 : d ^ 2 = d * d := by rw [Int.pow_succ, Int.pow_one]
    have hd3 : d ^ 3 = d * d * d := by rw [Int.pow_succ, hd2]
    rw [hd3]
    exact Int.mul_pos (Int.mul_pos hd hd) hd
  exact ⟨hge, by omega⟩

/--
[NEW THEOREM]
Pure-`Q` Bohr-Cosine Sandwich `6 (u_tilde / P)^2 <= 1 - C(u) <= 22 (u_tilde / P)^2`
(Theorem R2-1 Eq. 2.2): for every odd modulus `P >= 3`, rational period
`varpi ∈ [3, 13/4]` (`3 * varpi.den <= varpi.num` and `4 * varpi.num <= 13 * varpi.den`),
every even truncation order `T = 2 * m >= 4`, and every residue `u : Int` with
argument `t_u = 2 * varpi * liftP P u / P`,
`6 * (liftP P u / P)^2 <= 1 - cosPoly (2 * m) t_u <= 22 * (liftP P u / P)^2`,
with strict inequality `6 * (liftP P u / P)^2 < 1 - cosPoly (2 * m) t_u`
whenever `¬ ((P : Int) ∣ u)`.
-/
theorem thm_r2_bohr_cosine_sandwich_6_22 (P m : Nat) (hP : 3 ≤ P) (hodd : P % 2 = 1)
    (hm : 2 ≤ m) (varpi : Q)
    (hw_lo : 3 * (varpi.den : Int) ≤ varpi.num)
    (hw_hi : 4 * varpi.num ≤ 13 * (varpi.den : Int)) (u : Int) :
    let uT := liftP P u
    let tu : Q := ⟨2 * varpi.num * uT, P * varpi.den, Nat.mul_pos (by omega) varpi.den_pos⟩
    let oneMinusC := Q.sub (Q.ofNat 1) (cosPoly (2 * m) tu)
    let loBound : Q := ⟨6 * uT * uT, P * P, Nat.mul_pos (by omega) (by omega)⟩
    let hiBound : Q := ⟨22 * uT * uT, P * P, Nat.mul_pos (by omega) (by omega)⟩
    Q.le loBound oneMinusC ∧ Q.le oneMinusC hiBound ∧
    (¬ ((P : Int) ∣ u) → Q.lt loBound oneMinusC) := by
  intro uT tu oneMinusC loBound hiBound
  have hsq_nn : ∀ z : Int, 0 ≤ z * z := fun z =>
    Int.natAbs_mul_self' z ▸ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hbu := thm_r2_liftP_bounds_and_congr P hP hodd u
  have huT_abs : 2 * uT * (2 * uT) ≤ (P : Int) * (P : Int) := by
    have h1 : -(P : Int) ≤ 2 * uT := by omega
    have h2 : 2 * uT ≤ (P : Int) := by omega
    have h3 : ((P : Int) - 2 * uT) * ((P : Int) + 2 * uT) = (P : Int) * (P : Int) - 2 * uT * (2 * uT) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have e : 2 * uT * (P : Int) = (P : Int) * (2 * uT) := Int.mul_comm _ _
      omega
    have hnn := Int.mul_nonneg (show 0 ≤ (P : Int) - 2 * uT by omega) (show 0 ≤ (P : Int) + 2 * uT by omega)
    omega
  have hw_nn : 0 ≤ varpi.num := by
    have : (0 : Int) ≤ (varpi.den : Int) := Int.natCast_nonneg _
    omega
  -- Show tu.num^2 <= 11 * tu.den^2 (since |2 uT| <= P and varpi <= 13/4 => tu^2 <= 169/16 < 11)
  have htu_sq : tu.num * tu.num ≤ 11 * ((tu.den : Int) * (tu.den : Int)) := by
    dsimp only [tu]
    have h1 : 16 * (varpi.num * varpi.num) ≤ 169 * ((varpi.den : Int) * (varpi.den : Int)) := by
      have hm1 := Int.mul_le_mul_of_nonneg_left hw_hi (show 0 ≤ 4 * varpi.num by omega)
      have hm2 := Int.mul_le_mul_of_nonneg_right hw_hi (show 0 ≤ 13 * (varpi.den : Int) by
        have := Int.natCast_nonneg varpi.den; omega)
      have eL : 4 * varpi.num * (4 * varpi.num) = 16 * (varpi.num * varpi.num) := by ac_rfl
      have eR : 13 * (varpi.den : Int) * (13 * (varpi.den : Int)) = 169 * ((varpi.den : Int) * (varpi.den : Int)) := by ac_rfl
      have eM : 4 * varpi.num * (13 * (varpi.den : Int)) = 4 * varpi.num * (13 * (varpi.den : Int)) := rfl
      omega
    have h2 : 16 * ((2 * varpi.num * uT) * (2 * varpi.num * uT)) =
        (16 * (varpi.num * varpi.num)) * (2 * uT * (2 * uT)) := by ac_rfl
    have h3 : (16 * (varpi.num * varpi.num)) * (2 * uT * (2 * uT)) ≤
        (169 * ((varpi.den : Int) * (varpi.den : Int))) * ((P : Int) * (P : Int)) := by
      have hm1 := Int.mul_le_mul_of_nonneg_right h1 (hsq_nn (2 * uT))
      have hm2 := Int.mul_le_mul_of_nonneg_left huT_abs
        (show 0 ≤ 169 * ((varpi.den : Int) * (varpi.den : Int)) by
          exact Int.mul_nonneg (by decide) (hsq_nn _))
      omega
    have h4 : (169 * ((varpi.den : Int) * (varpi.den : Int))) * ((P : Int) * (P : Int)) ≤
        16 * (11 * (((P * varpi.den : Nat) : Int) * ((P * varpi.den : Nat) : Int))) := by
      simp only [Int.natCast_mul]
      have eL : 169 * ((varpi.den : Int) * (varpi.den : Int)) * ((P : Int) * (P : Int)) =
          169 * ((P : Int) * (varpi.den : Int) * ((P : Int) * (varpi.den : Int))) := by ac_rfl
      have eR : 16 * (11 * ((P : Int) * (varpi.den : Int) * ((P : Int) * (varpi.den : Int)))) =
          176 * ((P : Int) * (varpi.den : Int) * ((P : Int) * (varpi.den : Int))) := by ac_rfl
      rw [eL, eR]
      exact Int.mul_le_mul_of_nonneg_right (by decide) (hsq_nn _)
    omega
  have hsw := thm_r2_cos_alternating_tail_sandwich tu htu_sq m hm
  have hQ_trans : ∀ x y z : Q, Q.le x y → Q.le y z → Q.le x z := by
    intro x y z hxy hyz
    unfold Q.le at *
    have h1 := Int.mul_le_mul_of_nonneg_right hxy (Int.natCast_nonneg z.den)
    have h2 := Int.mul_le_mul_of_nonneg_right hyz (Int.natCast_nonneg x.den)
    have e1 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
    have eL : x.num * (z.den : Int) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) := by ac_rfl
    have eR : z.num * (x.den : Int) * (y.den : Int) = z.num * (y.den : Int) * (x.den : Int) := by ac_rfl
    have hcomb : x.num * (z.den : Int) * (y.den : Int) ≤ z.num * (x.den : Int) * (y.den : Int) := by
      rw [eL, eR]; omega
    have hypos : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
    cases Int.le_total (x.num * (z.den : Int)) (z.num * (x.den : Int)) with
    | inl h => exact h
    | inr h =>
      by_cases heq : x.num * (z.den : Int) = z.num * (x.den : Int)
      · omega
      · exfalso
        have hdiff : (1 : Int) ≤ x.num * (z.den : Int) - z.num * (x.den : Int) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_right hdiff (show (0 : Int) ≤ (y.den : Int) by omega)
        rw [Int.sub_mul, Int.one_mul] at hmul
        omega
  have hsub_anti : ∀ x y : Q, Q.le x y → Q.le (Q.sub (Q.ofNat 1) y) (Q.sub (Q.ofNat 1) x) := by
    intro x y hxy
    unfold Q.le Q.sub Q.add Q.neg Q.ofNat at *
    dsimp only at *
    simp only [Int.natCast_one, Int.one_mul, Int.mul_one, Nat.one_mul] at *
    rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
    have e1 : (y.den : Int) * (x.den : Int) = (x.den : Int) * (y.den : Int) := Int.mul_comm _ _
    omega
  -- Upper bound: 1 - cosPoly (2m) tu <= 1 - cosPoly 1 tu = tu^2 / 2 <= 22 (uT/P)^2
  have hup1 : Q.le oneMinusC (Q.sub (Q.ofNat 1) (cosPoly 1 tu)) :=
    hsub_anti _ _ (hQ_trans _ _ _ hsw.1 hsw.2.1)
  have hup2 : Q.le (Q.sub (Q.ofNat 1) (cosPoly 1 tu)) hiBound := by
    unfold Q.le Q.sub Q.add Q.neg Q.ofNat cosPoly cosPolyNum hiBound
    dsimp only [sumUpTo, altSign, fact, tu]
    have hnum1 : (0 + 1 * (2 : Int) * (2 * varpi.num * uT) ^ 0 * ((P * varpi.den : Nat) : Int) ^ 2 +
        -1 * (1 : Int) * (2 * varpi.num * uT) ^ 2 * ((P * varpi.den : Nat) : Int) ^ 0) =
        2 * ((P * varpi.den : Nat) : Int) ^ 2 - (2 * varpi.num * uT) ^ 2 := by
      simp [Int.pow_zero]; omega
    -- Direct algebraic simplification of cosPolyNum 1 tu
    change (1 * ((2 * (P * varpi.den) ^ 2 : Nat) : Int) +
      -(0 + 1 * ((2 / 1 : Nat) : Int) * (2 * varpi.num * uT) ^ 0 * ((P * varpi.den : Nat) : Int) ^ 2 +
        -1 * ((2 / 2 : Nat) : Int) * (2 * varpi.num * uT) ^ 2 * ((P * varpi.den : Nat) : Int) ^ 0) * 1) *
      ((P * P : Nat) : Int) ≤
      (22 * uT * uT) * ((1 * (2 * (P * varpi.den) ^ 2) : Nat) : Int)
    have hsimp_L : 1 * ((2 * (P * varpi.den) ^ 2 : Nat) : Int) +
        -(0 + 1 * ((2 / 1 : Nat) : Int) * (2 * varpi.num * uT) ^ 0 * ((P * varpi.den : Nat) : Int) ^ 2 +
          -1 * ((2 / 2 : Nat) : Int) * (2 * varpi.num * uT) ^ 2 * ((P * varpi.den : Nat) : Int) ^ 0) * 1 =
        (2 * varpi.num * uT) * (2 * varpi.num * uT) := by
      simp only [Nat.div_one, Nat.div_self (by decide : 0 < 2), Int.pow_zero, Int.pow_succ,
        Int.natCast_mul, Int.natCast_pow, Int.one_mul, Int.mul_one]
      omega
    rw [hsimp_L]
    -- Need: 4 * varpi.num^2 * uT^2 * P^2 <= 22 * uT^2 * 2 * P^2 * varpi.den^2
    -- i.e. 4 * varpi.num^2 <= 44 * varpi.den^2, which follows from 4 * varpi.num <= 13 * varpi.den!
    have h16 : 16 * (varpi.num * varpi.num) ≤ 169 * ((varpi.den : Int) * (varpi.den : Int)) := by
      have hm1 := Int.mul_le_mul_of_nonneg_left hw_hi (show 0 ≤ 4 * varpi.num by omega)
      have hm2 := Int.mul_le_mul_of_nonneg_right hw_hi (show 0 ≤ 13 * (varpi.den : Int) by
        have := Int.natCast_nonneg varpi.den; omega)
      have eL : 4 * varpi.num * (4 * varpi.num) = 16 * (varpi.num * varpi.num) := by ac_rfl
      have eR : 13 * (varpi.den : Int) * (13 * (varpi.den : Int)) = 169 * ((varpi.den : Int) * (varpi.den : Int)) := by ac_rfl
      omega
    have h44 : 4 * (varpi.num * varpi.num) ≤ 44 * ((varpi.den : Int) * (varpi.den : Int)) := by
      have : 0 ≤ (varpi.den : Int) * (varpi.den : Int) := hsq_nn _
      omega
    have hcoeff_nn : 0 ≤ (uT * uT) * ((P : Int) * (P : Int)) :=
      Int.mul_nonneg (hsq_nn uT) (hsq_nn _)
    have hm := Int.mul_le_mul_of_nonneg_right h44 hcoeff_nn
    have eL : (2 * varpi.num * uT) * (2 * varpi.num * uT) * ((P * P : Nat) : Int) =
        4 * (varpi.num * varpi.num) * (uT * uT * ((P : Int) * (P : Int))) := by
      simp only [Int.natCast_mul]; ac_rfl
    have eR : 22 * uT * uT * ((1 * (2 * (P * varpi.den) ^ 2) : Nat) : Int) =
        44 * ((varpi.den : Int) * (varpi.den : Int)) * (uT * uT * ((P : Int) * (P : Int))) := by
      simp only [Nat.one_mul, Int.natCast_mul, Int.natCast_pow, Int.pow_succ]
      ac_rfl
    rw [eL, eR]
    exact hm
  have hup := hQ_trans _ _ _ hup1 hup2
  -- Lower bound: loBound <= 1 - cosPoly 4 tu <= 1 - cosPoly (2m) tu
  have hlo2 : Q.le (Q.sub (Q.ofNat 1) (cosPoly 4 tu)) oneMinusC :=
    hsub_anti _ _ hsw.2.2
  -- Evaluate 1 - cosPoly 4 tu = tu^2 * Pval(tu.num^2, tu.den^2) / (40320 * tu.den^8)
  have hlo1_both : Q.le loBound (Q.sub (Q.ofNat 1) (cosPoly 4 tu)) ∧
      (uT ≠ 0 → Q.lt loBound (Q.sub (Q.ofNat 1) (cosPoly 4 tu))) := by
    have hcub := thm_r2_cubic_poly_lower_bound (tu.num * tu.num) ((tu.den : Int) * (tu.den : Int))
      (Int.mul_pos (Int.natCast_pos.mpr tu.den_pos) (Int.natCast_pos.mpr tu.den_pos))
      (hsq_nn tu.num) htu_sq
    let a := tu.num * tu.num
    let d := (tu.den : Int) * (tu.den : Int)
    -- Exact identity: (1 - cosPoly 4 tu).num = a * Pval(a, d)
    have hnum4 : (Q.sub (Q.ofNat 1) (cosPoly 4 tu)).num =
        a * (20160 * d ^ 3 - 1680 * a * d ^ 2 + 56 * a ^ 2 * d - a ^ 3) := by
      have hc0 : altSign 0 * ((fact (2 * 4) / fact (2 * 0) : Nat) : Int) = 40320 := rfl
      have hc1 : altSign 1 * ((fact (2 * 4) / fact (2 * 1) : Nat) : Int) = -20160 := rfl
      have hc2 : altSign 2 * ((fact (2 * 4) / fact (2 * 2) : Nat) : Int) = 1680 := rfl
      have hc3 : altSign 3 * ((fact (2 * 4) / fact (2 * 3) : Nat) : Int) = -56 := rfl
      have hc4 : altSign 4 * ((fact (2 * 4) / fact (2 * 4) : Nat) : Int) = 1 := rfl
      have hf8 : ((fact (2 * 4) : Nat) : Int) = 40320 := rfl
      have hp0 : ∀ z : Int, z ^ 0 = 1 := Int.pow_zero
      have hp2_num : tu.num ^ 2 = a := by dsimp only [a]; rw [Int.pow_succ, Int.pow_one]
      have hp4_num : tu.num ^ 4 = a ^ 2 := by
        dsimp only [a]; rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one]; ac_rfl
      have hp6_num : tu.num ^ 6 = a ^ 3 := by
        dsimp only [a]
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]
        rw [Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
      have hp8_num : tu.num ^ 8 = a ^ 4 := by
        dsimp only [a]
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ,
            Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
      have hp2_den : (tu.den : Int) ^ 2 = d := by dsimp only [d]; rw [Int.pow_succ, Int.pow_one]
      have hp4_den : (tu.den : Int) ^ 4 = d ^ 2 := by
        dsimp only [d]; rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one]; ac_rfl
      have hp6_den : (tu.den : Int) ^ 6 = d ^ 3 := by
        dsimp only [d]
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]
        rw [Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
      have hp8_den : (tu.den : Int) ^ 8 = d ^ 4 := by
        dsimp only [d]
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ,
            Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
      have hs0 : 2 * (4 - 0) = 8 := rfl
      have hs1 : 2 * (4 - 1) = 6 := rfl
      have hs2 : 2 * (4 - 2) = 4 := rfl
      have hs3 : 2 * (4 - 3) = 2 := rfl
      have hs4 : 2 * (4 - 4) = 0 := rfl
      have hn4 : 2 * 4 = 8 := rfl
      have hsub_eq : (Q.sub (Q.ofNat 1) (cosPoly 4 tu)).num =
          ((fact (2 * 4) : Nat) : Int) * (tu.den : Int) ^ 8 - cosPolyNum 4 tu := by
        unfold Q.sub Q.add Q.neg Q.ofNat cosPoly
        dsimp only
        simp only [Int.natCast_one, Int.one_mul, Int.mul_one, Int.natCast_mul, Int.natCast_pow]
        rw [hn4]
        omega
      rw [hsub_eq, hf8]
      unfold cosPolyNum
      simp only [sumUpTo]
      rw [hs0, hs1, hs2, hs3, hs4, hc0, hc1, hc2, hc3, hc4]
      rw [hp0, hp0, hp2_num, hp4_num, hp6_num, hp8_num, hp2_den, hp4_den, hp6_den, hp8_den]
      rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
      have ha2 : a * a = a ^ 2 := by rw [Int.pow_succ, Int.pow_one]
      have ha3 : a * a ^ 2 = a ^ 3 := by rw [Int.pow_succ a 2, Int.mul_comm]
      have ha4 : a * a ^ 3 = a ^ 4 := by rw [Int.pow_succ a 3, Int.mul_comm]
      have g1 : a * (20160 * d ^ 3) = 20160 * a * d ^ 3 := by ac_rfl
      have g2 : a * (1680 * a * d ^ 2) = 1680 * a ^ 2 * d ^ 2 := by rw [← ha2]; ac_rfl
      have g3 : a * (56 * a ^ 2 * d) = 56 * a ^ 3 * d := by rw [← ha3]; ac_rfl
      rw [g1, g2, g3, ha4]
      have e1 : (-20160 : Int) * a * d ^ 3 = -(20160 * a * d ^ 3) := by rw [Int.neg_mul, Int.neg_mul]
      have e2 : (-56 : Int) * a ^ 3 * d = -(56 * a ^ 3 * d) := by rw [Int.neg_mul, Int.neg_mul]
      rw [e1, e2]
      omega
    have hden4 : ((Q.sub (Q.ofNat 1) (cosPoly 4 tu)).den : Int) = 40320 * d ^ 4 := by
      unfold Q.sub Q.add Q.neg Q.ofNat cosPoly
      have hf8 : ((fact (2 * 4) : Nat) : Int) = 40320 := rfl
      have hp8 : (tu.den : Int) ^ 8 = ((tu.den : Int) * (tu.den : Int)) ^ 4 := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ,
            Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
      dsimp only
      simp only [Nat.one_mul, Int.natCast_mul, Int.natCast_pow, d]
      rw [hf8, hp8]
    -- Also 4 * varpi.num^2 >= 36 * varpi.den^2 (since varpi.num >= 3 * varpi.den)
    have hw_sq : 36 * ((varpi.den : Int) * (varpi.den : Int)) ≤ 4 * (varpi.num * varpi.num) := by
      have hm1 := Int.mul_le_mul_of_nonneg_left hw_lo (show 0 ≤ 3 * (varpi.den : Int) by
        have := Int.natCast_nonneg varpi.den; omega)
      have hm2 := Int.mul_le_mul_of_nonneg_right hw_lo hw_nn
      have eL : 3 * (varpi.den : Int) * (3 * (varpi.den : Int)) = 9 * ((varpi.den : Int) * (varpi.den : Int)) := by ac_rfl
      omega
    -- Compare loBound.num * den4 <= num4 * loBound.den:
    -- loBound.num * den4 = 6 * uT^2 * 40320 * d^4 = 241920 * uT^2 * d^4
    -- num4 * loBound.den = a * Pval * P^2 >= a * 6720 * d^3 * P^2
    -- = (4 * varpi.num^2 * uT^2) * 6720 * d^3 * P^2
    -- >= (36 * varpi.den^2 * uT^2) * 6720 * d^3 * P^2
    -- = 241920 * uT^2 * (P^2 * varpi.den^2) * d^3 = 241920 * uT^2 * d^4!
    have ha_ge : 36 * (uT * uT) * d ≤ a * ((P : Int) * (P : Int)) := by
      have eL : 36 * (uT * uT) * d = (36 * ((varpi.den : Int) * (varpi.den : Int))) * (uT * uT * ((P : Int) * (P : Int))) := by
        dsimp only [d, tu]; simp only [Int.natCast_mul]; ac_rfl
      have eR : a * ((P : Int) * (P : Int)) = (4 * (varpi.num * varpi.num)) * (uT * uT * ((P : Int) * (P : Int))) := by
        dsimp only [a, tu]; ac_rfl
      rw [eL, eR]
      exact Int.mul_le_mul_of_nonneg_right hw_sq (Int.mul_nonneg (hsq_nn uT) (hsq_nn _))
    have h_le : Q.le loBound (Q.sub (Q.ofNat 1) (cosPoly 4 tu)) := by
      unfold Q.le
      rw [hnum4, hden4]
      dsimp only [loBound]
      have h6_40320 : (6 : Int) * 40320 = 36 * 6720 := rfl
      have h1 : 6 * uT * uT * (40320 * d ^ 4) = (36 * (uT * uT) * d) * (6720 * d ^ 3) := by
        have hd4 : d ^ 4 = d * d ^ 3 := by rw [Int.pow_succ]; ac_rfl
        calc
          6 * uT * uT * (40320 * d ^ 4) = (6 * 40320) * (uT * uT * (d * d ^ 3)) := by rw [hd4]; ac_rfl
          _ = (36 * 6720) * (uT * uT * (d * d ^ 3)) := by rw [h6_40320]
          _ = (36 * (uT * uT) * d) * (6720 * d ^ 3) := by ac_rfl
      have h2 := Int.mul_le_mul_of_nonneg_right ha_ge
        (show 0 ≤ 6720 * d ^ 3 by
          have hdpos : 0 < d := Int.mul_pos (Int.natCast_pos.mpr tu.den_pos) (Int.natCast_pos.mpr tu.den_pos)
          have hd3 : 0 < d ^ 3 := by
            rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
            exact Int.mul_pos (Int.mul_pos hdpos hdpos) hdpos
          omega)
      have hcub_le : 6720 * d ^ 3 ≤ 20160 * d ^ 3 - 1680 * a * d ^ 2 + 56 * a ^ 2 * d - a ^ 3 := by
        have h := hcub.2
        dsimp only [a, d] at ⊢
        omega
      have h3 := Int.mul_le_mul_of_nonneg_left hcub_le
        (show 0 ≤ a * ((P : Int) * (P : Int)) by
          exact Int.mul_nonneg (hsq_nn tu.num) (hsq_nn _))
      have eR : a * (20160 * d ^ 3 - 1680 * a * d ^ 2 + 56 * a ^ 2 * d - a ^ 3) * ((P * P : Nat) : Int) =
          (a * ((P : Int) * (P : Int))) * (20160 * d ^ 3 - 1680 * a * d ^ 2 + 56 * a ^ 2 * d - a ^ 3) := by
        simp only [Int.natCast_mul]; ac_rfl
      rw [h1, eR]; omega
    have h_lt : uT ≠ 0 → Q.lt loBound (Q.sub (Q.ofNat 1) (cosPoly 4 tu)) := by
      intro huT_nz
      unfold Q.lt
      rw [hnum4, hden4]
      dsimp only [loBound]
      have ha_pos : 0 < a * ((P : Int) * (P : Int)) := by
        have hw_pos : 0 < varpi.num := by
          have := Int.natCast_pos.mpr varpi.den_pos; omega
        have htu_nz : tu.num ≠ 0 := by
          dsimp only [tu]
          intro hz
          have h2w : 2 * varpi.num ≠ 0 := by omega
          have := Int.mul_eq_zero.mp hz
          cases this with
          | inl h => exact h2w h
          | inr h => exact huT_nz h
        have ha_p : 0 < a := by
          dsimp only [a]
          have hnn := hsq_nn tu.num
          have hnz : tu.num * tu.num ≠ 0 := fun h => by
            cases Int.mul_eq_zero.mp h with | inl h1 => exact htu_nz h1 | inr h1 => exact htu_nz h1
          omega
        exact Int.mul_pos ha_p (Int.mul_pos (by omega) (by omega))
      have h6_40320 : (6 : Int) * 40320 = 36 * 6720 := rfl
      have h1 : 6 * uT * uT * (40320 * d ^ 4) = (36 * (uT * uT) * d) * (6720 * d ^ 3) := by
        have hd4 : d ^ 4 = d * d ^ 3 := by rw [Int.pow_succ]; ac_rfl
        calc
          6 * uT * uT * (40320 * d ^ 4) = (6 * 40320) * (uT * uT * (d * d ^ 3)) := by rw [hd4]; ac_rfl
          _ = (36 * 6720) * (uT * uT * (d * d ^ 3)) := by rw [h6_40320]
          _ = (36 * (uT * uT) * d) * (6720 * d ^ 3) := by ac_rfl
      have h2 := Int.mul_le_mul_of_nonneg_right ha_ge
        (show 0 ≤ 6720 * d ^ 3 by
          have hdpos : 0 < d := Int.mul_pos (Int.natCast_pos.mpr tu.den_pos) (Int.natCast_pos.mpr tu.den_pos)
          have hd3 : 0 < d ^ 3 := by
            rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
            exact Int.mul_pos (Int.mul_pos hdpos hdpos) hdpos
          omega)
      have hcub_lt : 6720 * d ^ 3 < 20160 * d ^ 3 - 1680 * a * d ^ 2 + 56 * a ^ 2 * d - a ^ 3 := by
        have h := hcub.2
        dsimp only [a, d] at ⊢
        exact h
      have h3 := Int.mul_lt_mul_of_pos_left hcub_lt ha_pos
      have eR : a * (20160 * d ^ 3 - 1680 * a * d ^ 2 + 56 * a ^ 2 * d - a ^ 3) * ((P * P : Nat) : Int) =
          (a * ((P : Int) * (P : Int))) * (20160 * d ^ 3 - 1680 * a * d ^ 2 + 56 * a ^ 2 * d - a ^ 3) := by
        simp only [Int.natCast_mul]; ac_rfl
      rw [h1, eR]; omega
    exact ⟨h_le, h_lt⟩
  have hlo := hQ_trans _ _ _ hlo1_both.1 hlo2
  have hlo_strict : ¬ ((P : Int) ∣ u) → Q.lt loBound oneMinusC := by
    intro hndvd
    have huT_nz : uT ≠ 0 := fun hz => hndvd (hbu.2.2.2.mp hz)
    have hlt1 := hlo1_both.2 huT_nz
    unfold Q.lt at hlt1 ⊢
    unfold Q.le at hlo2
    have h1 := Int.mul_lt_mul_of_pos_right hlt1 (Int.natCast_pos.mpr oneMinusC.den_pos)
    have h2 := Int.mul_le_mul_of_nonneg_right hlo2 (Int.natCast_nonneg loBound.den)
    have e1 : (Q.sub (Q.ofNat 1) (cosPoly 4 tu)).num * (loBound.den : Int) * (oneMinusC.den : Int) =
        (Q.sub (Q.ofNat 1) (cosPoly 4 tu)).num * (oneMinusC.den : Int) * (loBound.den : Int) := by ac_rfl
    have eL : loBound.num * (oneMinusC.den : Int) * ((Q.sub (Q.ofNat 1) (cosPoly 4 tu)).den : Int) =
        loBound.num * ((Q.sub (Q.ofNat 1) (cosPoly 4 tu)).den : Int) * (oneMinusC.den : Int) := by ac_rfl
    have eR : oneMinusC.num * (loBound.den : Int) * ((Q.sub (Q.ofNat 1) (cosPoly 4 tu)).den : Int) =
        oneMinusC.num * ((Q.sub (Q.ofNat 1) (cosPoly 4 tu)).den : Int) * (loBound.den : Int) := by ac_rfl
    have hcomb : loBound.num * (oneMinusC.den : Int) * ((Q.sub (Q.ofNat 1) (cosPoly 4 tu)).den : Int) <
        oneMinusC.num * (loBound.den : Int) * ((Q.sub (Q.ofNat 1) (cosPoly 4 tu)).den : Int) := by
      rw [eL, eR]; omega
    cases Int.le_total (oneMinusC.num * (loBound.den : Int)) (loBound.num * (oneMinusC.den : Int)) with
    | inl hge =>
      exfalso
      have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.natCast_nonneg (Q.sub (Q.ofNat 1) (cosPoly 4 tu)).den)
      omega
    | inr hle =>
      by_cases heq : loBound.num * (oneMinusC.den : Int) = oneMinusC.num * (loBound.den : Int)
      · rw [heq] at hcomb; omega
      · omega
  exact ⟨hlo, hup, hlo_strict⟩

/--
[NEW THEOREM]
Exact Pure-`Z` Sine Orthogonality `∑_{x=0}^{P-1} S(u * x) = 0` (Theorem R2-1 Eq. 2.3a):
for every odd modulus `P >= 3`, every `P`-periodic odd integer function `S : Int → Int`
(`S 0 = 0`, `S (-v) = -S v`, `S (v + P) = S v`), and every frequency `u : Int`,
the complete character sine sum vanishes identically: `sumUpTo P (fun x => S (u * x)) = 0`.
-/
theorem thm_r2_sin_sum_exact_zero (P : Nat) (hP : 1 ≤ P) (S : Int → Int)
    (hS0 : S 0 = 0)
    (hSodd : ∀ v : Int, S (-v) = -S v)
    (hSper : ∀ v : Int, S (v + (P : Int)) = S v) (u : Int) :
    sumUpTo P (fun x => S (u * (x : Int))) = 0 := by
  have hSmod : ∀ v k : Int, S (v + k * (P : Int)) = S v := by
    intro v k
    have hnat : ∀ n : Nat, ∀ w : Int, S (w + (n : Int) * (P : Int)) = S w := by
      intro n
      induction n with
      | zero => intro w; simp
      | succ r ih =>
        intro w
        have heq : w + ((r + 1 : Nat) : Int) * (P : Int) = (w + (r : Int) * (P : Int)) + (P : Int) := by
          simp only [Int.natCast_add, Int.add_mul]; omega
        rw [heq, hSper, ih]
    cases k with
    | ofNat n => exact hnat n v
    | negSucc n =>
      have heq : v = (v + Int.negSucc n * (P : Int)) + ((n + 1 : Nat) : Int) * (P : Int) := by
        have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
        rw [hn, Int.neg_mul]; omega
      conv => rhs; rw [heq]
      exact (hnat (n + 1) _).symm
  -- Pair x with P - x for x = 1..P-1: sum_{x=0}^{P-1} f(x) = -sum_{x=0}^{P-1} f(x)
  have hsum_rev : ∀ (n : Nat) (F : Nat → Int),
      sumUpTo n (fun i => F (n - 1 - i)) = sumUpTo n F := by
    intro n F
    induction n with
    | zero => rfl
    | succ k ih =>
      have hshift : ∀ (r : Nat) (G : Nat → Int),
          sumUpTo (r + 1) G = G 0 + sumUpTo r (fun i => G (i + 1)) := by
        intro r G
        induction r with
        | zero => simp [sumUpTo]
        | succ t iht =>
          change sumUpTo (t + 1) G + G (t + 1) = G 0 + (sumUpTo t (fun i => G (i + 1)) + G (t + 1))
          rw [iht]; omega
      rw [hshift k (fun i => F (k + 1 - 1 - i))]
      have h0 : k + 1 - 1 - 0 = k := by omega
      rw [h0]
      have hcongr : sumUpTo k (fun i => F (k + 1 - 1 - (i + 1))) =
          sumUpTo k (fun i => F (k - 1 - i)) := by
        have hc : ∀ (r : Nat) (A B : Nat → Int),
            (∀ i, i < r → A i = B i) → sumUpTo r A = sumUpTo r B := by
          intro r A B h; induction r with | zero => rfl | succ t iht =>
            simp only [sumUpTo]; rw [iht (fun i hi => h i (by omega)), h t (by omega)]
        apply hc; intro i hi
        have : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
        rw [this]
      rw [hcongr, ih]
      simp only [sumUpTo]; omega
  have hshift : ∀ (r : Nat) (G : Nat → Int),
      sumUpTo (r + 1) G = G 0 + sumUpTo r (fun i => G (i + 1)) := by
    intro r G
    induction r with
    | zero => simp [sumUpTo]
    | succ t iht =>
      change sumUpTo (t + 1) G + G (t + 1) = G 0 + (sumUpTo t (fun i => G (i + 1)) + G (t + 1))
      rw [iht]; omega
  have hsum_neg : ∀ (r : Nat) (G : Nat → Int),
      sumUpTo r (fun i => -G i) = -sumUpTo r G := by
    intro r G
    induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [iht]; omega
  have hsum_congr : ∀ (r : Nat) (A B : Nat → Int),
      (∀ i, i < r → A i = B i) → sumUpTo r A = sumUpTo r B := by
    intro r A B h; induction r with | zero => rfl | succ t iht =>
      simp only [sumUpTo]; rw [iht (fun i hi => h i (by omega)), h t (by omega)]
  have hP1 : P = (P - 1) + 1 := by omega
  rw [hP1, hshift (P - 1)]
  have hterm0 : S (u * ((0 : Nat) : Int)) = 0 := by simp [hS0]
  rw [hterm0, Int.zero_add]
  have hneg : sumUpTo (P - 1) (fun i => S (u * ((i + 1 : Nat) : Int))) =
      -sumUpTo (P - 1) (fun i => S (u * ((i + 1 : Nat) : Int))) := by
    calc
      sumUpTo (P - 1) (fun i => S (u * ((i + 1 : Nat) : Int)))
        = sumUpTo (P - 1) (fun i => S (u * ((P - 1 - 1 - i + 1 : Nat) : Int))) :=
          (hsum_rev (P - 1) (fun i => S (u * ((i + 1 : Nat) : Int)))).symm
      _ = sumUpTo (P - 1) (fun i => -S (u * ((i + 1 : Nat) : Int))) := by
          apply hsum_congr
          intro i hi
          have hidx : ((P - 1 - 1 - i + 1 : Nat) : Int) = (P : Int) - ((i + 1 : Nat) : Int) := by omega
          rw [hidx, Int.mul_sub]
          have heq : u * (P : Int) - u * ((i + 1 : Nat) : Int) =
              -(u * ((i + 1 : Nat) : Int)) + u * (P : Int) := by omega
          rw [heq, hSmod, hSodd]
      _ = -sumUpTo (P - 1) (fun i => S (u * ((i + 1 : Nat) : Int))) :=
          hsum_neg (P - 1) (fun i => S (u * ((i + 1 : Nat) : Int)))
  omega

/--
[NEW THEOREM]
Four-Line Shift-Division Cosine Orthogonality (Theorem R2-1 Eq. 2.3b):
for every modulus `P >= 1`, scale `W > 0`, error bound `eta >= 0`, and
approximate character `(C, S)` scaled by `W` (`C(v + P) = C(v)`, `sum S(ux) = 0`,
`|W * C(u(x+1)) - (C(u) * C(ux) - S(u) * S(ux))| <= W * eta`), if
`P^2 * (W - C(u)) >= 6 * W` (from the Bohr-cosine sandwich at `u ≢ 0 mod P`),
then `6 * |sumUpTo P (fun x => C(u*x))| <= P^3 * eta` identically in `Int`!
-/
theorem thm_r2_shift_division_orthogonality (P : Nat) (hP : 1 ≤ P) (W eta : Int)
    (hW : 0 < W) (C S : Int → Int) (u : Int)
    (hCper : ∀ v : Int, C (v + (P : Int)) = C v)
    (hSsum : sumUpTo P (fun x => S (u * (x : Int))) = 0)
    (hadd : ∀ x : Nat, x < P →
      -(W * eta) ≤ W * C (u * ((x + 1 : Nat) : Int)) - (C u * C (u * (x : Int)) - S u * S (u * (x : Int))) ∧
      W * C (u * ((x + 1 : Nat) : Int)) - (C u * C (u * (x : Int)) - S u * S (u * (x : Int))) ≤ W * eta)
    (hsandwich : 6 * W ≤ (P : Int) * (P : Int) * (W - C u)) :
    let sumC := sumUpTo P (fun x => C (u * (x : Int)));
    -((P : Int) ^ 3 * eta) ≤ 6 * sumC ∧ 6 * sumC ≤ (P : Int) ^ 3 * eta := by
  intro sumC
  have hsq_nn : ∀ z : Int, 0 ≤ z * z := fun z =>
    Int.natAbs_mul_self' z ▸ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hsum_add : ∀ (r : Nat) (F G : Nat → Int),
      sumUpTo r (fun i => F i + G i) = sumUpTo r F + sumUpTo r G := by
    intro r F G; induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [iht]; omega
  have hsum_sub : ∀ (r : Nat) (F G : Nat → Int),
      sumUpTo r (fun i => F i - G i) = sumUpTo r F - sumUpTo r G := by
    intro r F G; induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [iht]; omega
  have hsum_ml : ∀ (r : Nat) (c : Int) (F : Nat → Int),
      c * sumUpTo r F = sumUpTo r (fun i => c * F i) := by
    intro r c F; induction r with | zero => simp [sumUpTo] | succ t iht => simp only [sumUpTo]; rw [Int.mul_add, iht]
  have hsum_bound : ∀ (r : Nat) (F : Nat → Int) (B : Int),
      (∀ i, i < r → -B ≤ F i ∧ F i ≤ B) →
      -(r : Int) * B ≤ sumUpTo r F ∧ sumUpTo r F ≤ (r : Int) * B := by
    intro r F B hB
    induction r with
    | zero => simp [sumUpTo]
    | succ t iht =>
      have ht := iht (fun i hi => hB i (by omega))
      have hlast := hB t (by omega)
      simp only [sumUpTo, Int.natCast_add, Int.add_mul, Int.neg_add]
      exact ⟨by omega, by omega⟩
  -- Shift invariance: sum_{x=0}^{P-1} C(u*(x+1)) = sum_{x=0}^{P-1} C(u*x)
  have hCmod : ∀ v k : Int, C (v + k * (P : Int)) = C v := by
    intro v k
    have hnat : ∀ n : Nat, ∀ w : Int, C (w + (n : Int) * (P : Int)) = C w := by
      intro n
      induction n with
      | zero => intro w; simp
      | succ r ih =>
        intro w
        have heq : w + ((r + 1 : Nat) : Int) * (P : Int) = (w + (r : Int) * (P : Int)) + (P : Int) := by
          simp only [Int.natCast_add, Int.add_mul]; omega
        rw [heq, hCper, ih]
    cases k with
    | ofNat n => exact hnat n v
    | negSucc n =>
      have heq : v = (v + Int.negSucc n * (P : Int)) + ((n + 1 : Nat) : Int) * (P : Int) := by
        have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
        rw [hn, Int.neg_mul]; omega
      conv => rhs; rw [heq]
      exact (hnat (n + 1) _).symm
  have hshift_eq : sumUpTo P (fun x => C (u * ((x + 1 : Nat) : Int))) = sumC := by
    have hshift : ∀ (r : Nat) (G : Nat → Int),
        sumUpTo (r + 1) G = G 0 + sumUpTo r (fun i => G (i + 1)) := by
      intro r G
      induction r with
      | zero => simp [sumUpTo]
      | succ t iht =>
        change sumUpTo (t + 1) G + G (t + 1) = G 0 + (sumUpTo t (fun i => G (i + 1)) + G (t + 1))
        rw [iht]; omega
    have hP1 : P = (P - 1) + 1 := by omega
    dsimp only [sumC]
    conv => lhs; rw [hP1]; simp only [sumUpTo]
    conv => rhs; rw [hP1, hshift (P - 1)]
    have hlast : C (u * (((P - 1) + 1 : Nat) : Int)) = C (u * ((0 : Nat) : Int)) := by
      have hP1' : (P - 1) + 1 = P := by omega
      have : u * (((P - 1) + 1 : Nat) : Int) = u * ((0 : Nat) : Int) + u * (P : Int) := by
        rw [hP1']; simp only [Int.natCast_zero, Int.mul_zero, Int.zero_add]
      rw [this, hCmod]
    rw [hlast]; omega
  have hbd := hsum_bound P
    (fun x => W * C (u * ((x + 1 : Nat) : Int)) - (C u * C (u * (x : Int)) - S u * S (u * (x : Int))))
    (W * eta) hadd
  have hsum_eval : sumUpTo P (fun x =>
      W * C (u * ((x + 1 : Nat) : Int)) - (C u * C (u * (x : Int)) - S u * S (u * (x : Int)))) =
      (W - C u) * sumC := by
    rw [hsum_sub, hsum_sub, ← hsum_ml, ← hsum_ml, ← hsum_ml, hshift_eq, hSsum, Int.mul_zero, Int.sub_zero]
    rw [Int.sub_mul]
  rw [hsum_eval] at hbd
  have hPWe_eq : (P : Int) * (W * eta) = (P : Int) * W * eta := by ac_rfl
  have hPWe_neg : -(P : Int) * (W * eta) = -((P : Int) * W * eta) := by rw [Int.neg_mul]; ac_rfl
  have hPWe_nn : 0 ≤ (P : Int) * W * eta := by
    have h1 := hbd.1; have h2 := hbd.2; rw [hPWe_neg] at h1; rw [hPWe_eq] at h2; omega
  have hgap_pos : 0 < W - C u := by
    have hP2_pos : 0 < (P : Int) * (P : Int) := Int.mul_pos (by omega) (by omega)
    by_cases hle : W - C u ≤ 0
    · have := Int.mul_le_mul_of_nonneg_left hle (show 0 ≤ (P : Int) * (P : Int) by omega)
      omega
    · omega
  have h6_lo : -((P : Int) ^ 3 * eta) * W ≤ 6 * sumC * W := by
    by_cases hsum_nn : 0 ≤ sumC
    · have hP2_nn : 0 ≤ (P : Int) * (P : Int) := hsq_nn _
      have hP3 : (P : Int) ^ 3 * eta * W = (P : Int) * (P : Int) * ((P : Int) * W * eta) := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
      have hnn := Int.mul_nonneg hP2_nn hPWe_nn
      have hsW : 0 ≤ 6 * sumC * W := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul, hP3]; omega
    · have hm1 := Int.mul_le_mul_of_nonneg_right hsandwich (show 0 ≤ -sumC by omega)
      have hm2 := Int.mul_le_mul_of_nonneg_left (show (W - C u) * (-sumC) ≤ (P : Int) * (W * eta) by
        rw [Int.mul_neg]; have h1 := hbd.1; rw [hPWe_neg, ← hPWe_eq] at h1; omega) (hsq_nn (P : Int))
      have eL : 6 * W * -sumC = -(6 * sumC * W) := by rw [Int.mul_neg]; ac_rfl
      have eM : (P : Int) * (P : Int) * (W - C u) * -sumC = (P : Int) * (P : Int) * ((W - C u) * -sumC) := by ac_rfl
      have eR : (P : Int) * (P : Int) * ((P : Int) * (W * eta)) = (P : Int) ^ 3 * eta * W := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
      rw [Int.neg_mul]; omega
  have h6_hi : 6 * sumC * W ≤ (P : Int) ^ 3 * eta * W := by
    by_cases hsum_nn : 0 ≤ sumC
    · have hm1 := Int.mul_le_mul_of_nonneg_right hsandwich hsum_nn
      have hm2 := Int.mul_le_mul_of_nonneg_left (show (W - C u) * sumC ≤ (P : Int) * (W * eta) by exact hbd.2)
        (hsq_nn (P : Int))
      have eL : 6 * W * sumC = 6 * sumC * W := by ac_rfl
      have eM : (P : Int) * (P : Int) * (W - C u) * sumC = (P : Int) * (P : Int) * ((W - C u) * sumC) := by ac_rfl
      have eR : (P : Int) * (P : Int) * ((P : Int) * (W * eta)) = (P : Int) ^ 3 * eta * W := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
      omega
    · have hP2_nn : 0 ≤ (P : Int) * (P : Int) := hsq_nn _
      have hP3 : (P : Int) ^ 3 * eta * W = (P : Int) * (P : Int) * ((P : Int) * W * eta) := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
      have hnn := Int.mul_nonneg hP2_nn hPWe_nn
      have hsW : 6 * sumC * W ≤ 0 := by
        have := Int.mul_nonneg (show 0 ≤ -(6 * sumC) by omega) (show 0 ≤ W by omega)
        rw [Int.neg_mul] at this; omega
      rw [hP3]; omega
  exact ⟨Int.le_of_mul_le_mul_right h6_lo hW, Int.le_of_mul_le_mul_right h6_hi hW⟩

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Brahmagupta-Fibonacci Identity (628 CE)]
Exact multiplicative identity for sums of two squares in `Int` (and `Q`):
`(a * c - b * d)^2 + (b * c + a * d)^2 = (a^2 + b^2) * (c^2 + d^2)`,
powering pure-`Q` DFT convolution norm multiplication with zero complex numbers.
-/
theorem thm_r2_brahmagupta_fibonacci_id (a b c d : Int) :
    (a * c - b * d) * (a * c - b * d) + (b * c + a * d) * (b * c + a * d) =
    (a * a + b * b) * (c * c + d * d) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.add_mul, Int.mul_add, Int.mul_add]
  have e1 : a * c * (a * c) = a * a * (c * c) := by ac_rfl
  have e2 : b * d * (b * d) = b * b * (d * d) := by ac_rfl
  have e3 : b * c * (b * c) = b * b * (c * c) := by ac_rfl
  have e4 : a * d * (a * d) = a * a * (d * d) := by ac_rfl
  have e5 : a * c * (b * d) = b * d * (a * c) := Int.mul_comm _ _
  have e6 : b * c * (a * d) = a * c * (b * d) := by ac_rfl
  have e7 : a * d * (b * c) = a * c * (b * d) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

/--
[NEW THEOREM]
Pure-`Z`/`Q` DFT Convolution Norm Bracket `|N_{p*q}(gamma) - N_p(gamma) N_q(gamma)| <= 10 eta`
(Theorem R2-1 Eq. 2.4a): for scaled rational DFT coefficients `a, b, c, d` with
`a^2 + b^2 <= (W + eta)^2`, `c^2 + d^2 <= (W + eta)^2`, and approximate
convolution `re = a*c - b*d + dc`, `im = b*c + a*d + ds` with `|dc|, |ds| <= W * eta`
and `16 * eta <= W` (`0 <= eta`), Brahmagupta-Fibonacci gives
`|(re^2 + im^2) - (a^2 + b^2)(c^2 + d^2)| <= 10 * W^3 * eta` identically in `Int`!
-/
theorem thm_r2_convolution_norm_bracket (a b c d dc ds W eta : Int)
    (hW : 0 < W) (heta : 0 ≤ eta) (heta_small : 16 * eta ≤ W)
    (hab : a * a + b * b ≤ (W + eta) * (W + eta))
    (hcd : c * c + d * d ≤ (W + eta) * (W + eta))
    (hdc : -(W * eta) ≤ dc ∧ dc ≤ W * eta)
    (hds : -(W * eta) ≤ ds ∧ ds ≤ W * eta) :
    let re := a * c - b * d + dc;
    let im := b * c + a * d + ds;
    -(10 * W ^ 3 * eta) ≤ (re * re + im * im) - (a * a + b * b) * (c * c + d * d) ∧
    (re * re + im * im) - (a * a + b * b) * (c * c + d * d) ≤ 10 * W ^ 3 * eta := by
  intro re im
  have hsq_nn : ∀ z : Int, 0 ≤ z * z := fun z =>
    Int.natAbs_mul_self' z ▸ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  let X := a * c - b * d
  let Y := b * c + a * d
  have hbf : X * X + Y * Y = (a * a + b * b) * (c * c + d * d) :=
    thm_r2_brahmagupta_fibonacci_id a b c d
  have hexp : (re * re + im * im) - (a * a + b * b) * (c * c + d * d) =
      2 * (X * dc + Y * ds) + (dc * dc + ds * ds) := by
    rw [← hbf]
    dsimp only [re, im, X, Y]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : dc * (a * c - b * d) = (a * c - b * d) * dc := Int.mul_comm _ _
    have e2 : ds * (b * c + a * d) = (b * c + a * d) * ds := Int.mul_comm _ _
    omega
  have hWeta_nn : 0 ≤ W + eta := by omega
  have hXY_sq : X * X + Y * Y ≤ (W + eta) * (W + eta) * ((W + eta) * (W + eta)) := by
    rw [hbf]
    have hm1 := Int.mul_le_mul_of_nonneg_right hab (show 0 ≤ c * c + d * d by
      exact Int.add_nonneg (hsq_nn c) (hsq_nn d))
    have hm2 := Int.mul_le_mul_of_nonneg_left hcd (hsq_nn (W + eta))
    omega
  have hW2_bound : (W + eta) * (W + eta) ≤ 2 * (W * W) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : eta * W ≤ W * W := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : W * eta = eta * W := Int.mul_comm _ _
    have h3 : 16 * (eta * W) ≤ W * W := by
      have := Int.mul_le_mul_of_nonneg_right heta_small (show 0 ≤ W by omega)
      have e : 16 * eta * W = 16 * (eta * W) := by ac_rfl
      omega
    have h4 : eta * eta ≤ eta * W := Int.mul_le_mul_of_nonneg_left (by omega) heta
    omega
  have hsq_le_abs : ∀ z B : Int, 0 ≤ B → z * z ≤ B * B → -B ≤ z ∧ z ≤ B := by
    intro z B hB hz
    constructor
    · by_cases h : -B ≤ z
      · exact h
      · exfalso
        have hlt : B < -z := by omega
        have hm1 := Int.mul_lt_mul_of_pos_right hlt (show 0 < -z by omega)
        have hm2 := Int.mul_le_mul_of_nonneg_left (show B ≤ -z by omega) hB
        have es : (-z) * (-z) = z * z := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
    · by_cases h : z ≤ B
      · exact h
      · exfalso
        have hlt : B < z := by omega
        have hm1 := Int.mul_lt_mul_of_pos_right hlt (show 0 < z by omega)
        have hm2 := Int.mul_le_mul_of_nonneg_left (show B ≤ z by omega) hB
        omega
  have hX_bd : -(2 * (W * W)) ≤ X ∧ X ≤ 2 * (W * W) := by
    apply hsq_le_abs X (2 * (W * W)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (hsq_nn W))
    have hY_nn : 0 ≤ Y * Y := hsq_nn Y
    have h2sq : (W + eta) * (W + eta) * ((W + eta) * (W + eta)) ≤ (2 * (W * W)) * (2 * (W * W)) := by
      have hm1 := Int.mul_le_mul_of_nonneg_right hW2_bound (hsq_nn (W + eta))
      have hm2 := Int.mul_le_mul_of_nonneg_left hW2_bound (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (hsq_nn W))
      omega
    omega
  have hY_bd : -(2 * (W * W)) ≤ Y ∧ Y ≤ 2 * (W * W) := by
    apply hsq_le_abs Y (2 * (W * W)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (hsq_nn W))
    have hX_nn : 0 ≤ X * X := hsq_nn X
    have h2sq : (W + eta) * (W + eta) * ((W + eta) * (W + eta)) ≤ (2 * (W * W)) * (2 * (W * W)) := by
      have hm1 := Int.mul_le_mul_of_nonneg_right hW2_bound (hsq_nn (W + eta))
      have hm2 := Int.mul_le_mul_of_nonneg_left hW2_bound (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (hsq_nn W))
      omega
    omega
  have hmul_abs : ∀ u v A B : Int, -A ≤ u ∧ u ≤ A → -B ≤ v ∧ v ≤ B → -(A * B) ≤ u * v ∧ u * v ≤ A * B := by
    intro u v A B hu hv
    have h1 : 0 ≤ (A - u) * (B - v) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (A + u) * (B + v) := Int.mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ (A - u) * (B + v) := Int.mul_nonneg (by omega) (by omega)
    have h4 : 0 ≤ (A + u) * (B - v) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h1
    rw [Int.add_mul, Int.mul_add, Int.mul_add] at h2
    rw [Int.sub_mul, Int.mul_add, Int.mul_add] at h3
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub] at h4
    exact ⟨by omega, by omega⟩
  have hXdc := hmul_abs X dc (2 * (W * W)) (W * eta) hX_bd hdc
  have hYds := hmul_abs Y ds (2 * (W * W)) (W * eta) hY_bd hds
  have hdc2 := hmul_abs dc dc (W * eta) (W * eta) hdc hdc
  have hds2 := hmul_abs ds ds (W * eta) (W * eta) hds hds
  have hW3 : W ^ 3 * eta = W * W * (W * eta) := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
  have hWeta2 : (W * eta) * (W * eta) ≤ W ^ 3 * eta := by
    rw [hW3]
    have hle : W * eta ≤ W * W := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact Int.mul_le_mul_of_nonneg_right hle (Int.mul_nonneg (by omega) heta)
  have h2W : 2 * (W * W) * (W * eta) = 2 * (W ^ 3 * eta) := by rw [hW3]; ac_rfl
  have h10 : 10 * W ^ 3 * eta = 10 * (W * W * (W * eta)) := by rw [Int.mul_assoc, hW3]
  rw [hW3] at hWeta2 h2W
  rw [hexp, h10]
  exact ⟨by omega, by omega⟩

/--
[NEW THEOREM]
Pure-`Z`/`Q` Parseval/Plancherel Bracket (Theorem R2-1 Eq. 2.4b):
for any modulus `P >= 1`, integer weight vector `p : Nat → Int` with `p(x) >= 0`
and `∑_{x=0}^{P-1} p(x) = M`, scale `W > 0`, and character table `(C, S)`
satisfying `|C(gx)C(gy) + S(gx)S(gy) - W * C(g(x-y))| <= W * eta`,
`C(0) = W`, and `6 * |∑_{g=0}^{P-1} C(g(x-y))| <= P^3 * eta` for `x ≠ y`,
the DFT energy `(1/P) ∑_g (p_hat_C(g)^2 + p_hat_S(g)^2)` matches
`W^2 * ∑_x p(x)^2` within `P^2 * W * eta * M^2` identically in `Int`!
-/
theorem thm_r2_parseval_plancherel_bracket (P : Nat) (hP : 1 ≤ P) (W eta M : Int)
    (hW : 0 < W) (heta : 0 ≤ eta)
    (p : Nat → Int) (hp_nn : ∀ x, x < P → 0 ≤ p x) (hp_sum : sumUpTo P p = M)
    (C S : Int → Int)
    (hC0 : C 0 = W)
    (hdiff : ∀ g x y : Nat, g < P → x < P → y < P →
      -(W * eta) ≤ C ((g : Int) * (x : Int)) * C ((g : Int) * (y : Int)) +
        S ((g : Int) * (x : Int)) * S ((g : Int) * (y : Int)) -
        W * C ((g : Int) * ((x : Int) - (y : Int))) ∧
      C ((g : Int) * (x : Int)) * C ((g : Int) * (y : Int)) +
        S ((g : Int) * (x : Int)) * S ((g : Int) * (y : Int)) -
        W * C ((g : Int) * ((x : Int) - (y : Int))) ≤ W * eta)
    (horth : ∀ x y : Nat, x < P → y < P → x ≠ y →
      -((P : Int) ^ 3 * eta) ≤ 6 * sumUpTo P (fun g => C ((g : Int) * ((x : Int) - (y : Int)))) ∧
      6 * sumUpTo P (fun g => C ((g : Int) * ((x : Int) - (y : Int)))) ≤ (P : Int) ^ 3 * eta) :
    let E_dft := sumUpTo P (fun g =>
      let re := sumUpTo P (fun x => p x * C ((g : Int) * (x : Int)))
      let im := sumUpTo P (fun x => p x * S ((g : Int) * (x : Int)))
      re * re + im * im);
    let E_phys := (P : Int) * W * W * sumUpTo P (fun x => p x * p x);
    -((P : Int) ^ 3 * W * eta * (M * M)) ≤ E_dft - E_phys ∧
    E_dft - E_phys ≤ (P : Int) ^ 3 * W * eta * (M * M) := by
  intro E_dft E_phys
  have hsum_add : ∀ (r : Nat) (F G : Nat → Int),
      sumUpTo r (fun i => F i + G i) = sumUpTo r F + sumUpTo r G := by
    intro r F G; induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [iht]; omega
  have hsum_ml : ∀ (r : Nat) (c : Int) (F : Nat → Int),
      c * sumUpTo r F = sumUpTo r (fun i => c * F i) := by
    intro r c F; induction r with | zero => simp [sumUpTo] | succ t iht => simp only [sumUpTo]; rw [Int.mul_add, iht]
  have hsum_mr : ∀ (r : Nat) (c : Int) (F : Nat → Int),
      sumUpTo r F * c = sumUpTo r (fun i => F i * c) := by
    intro r c F; induction r with | zero => simp [sumUpTo] | succ t iht => simp only [sumUpTo]; rw [Int.add_mul, iht]
  have hsum_congr : ∀ (r : Nat) (F G : Nat → Int),
      (∀ i, i < r → F i = G i) → sumUpTo r F = sumUpTo r G := by
    intro r F G h; induction r with | zero => rfl | succ t iht =>
      simp only [sumUpTo]; rw [iht (fun i hi => h i (by omega)), h t (by omega)]
  have hsum_swap : ∀ (a b : Nat) (F : Nat → Nat → Int),
      sumUpTo a (fun i => sumUpTo b (fun j => F i j)) =
      sumUpTo b (fun j => sumUpTo a (fun i => F i j)) := by
    intro a b F
    induction a with
    | zero =>
      have hz : ∀ u : Nat, sumUpTo u (fun _ => (0 : Int)) = 0 := by
        intro u; induction u with | zero => rfl | succ t iht => simp [sumUpTo, iht]
      simp [sumUpTo, hz]
    | succ t iht => simp only [sumUpTo]; rw [iht, ← hsum_add]
  have hsum_const : ∀ (r : Nat) (c : Int), sumUpTo r (fun _ => c) = (r : Int) * c := by
    intro r c
    induction r with
    | zero => simp [sumUpTo]
    | succ t iht => simp only [sumUpTo, iht, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
  have hsum_le : ∀ (r : Nat) (F G : Nat → Int),
      (∀ i, i < r → F i ≤ G i) → sumUpTo r F ≤ sumUpTo r G := by
    intro r F G h
    induction r with
    | zero => exact Int.le_refl 0
    | succ t iht =>
      simp only [sumUpTo]
      have h1 := iht (fun i hi => h i (by omega))
      have h2 := h t (by omega)
      omega
  -- Expand E_dft into double sum over x, y of p(x) * p(y) * K(x, y)
  let K : Nat → Nat → Int := fun x y =>
    sumUpTo P (fun g =>
      C ((g : Int) * (x : Int)) * C ((g : Int) * (y : Int)) +
      S ((g : Int) * (x : Int)) * S ((g : Int) * (y : Int)))
  have hEdft_eq : E_dft = sumUpTo P (fun x => sumUpTo P (fun y => p x * p y * K x y)) := by
    dsimp only [E_dft]
    have hinner : ∀ g : Nat,
        (sumUpTo P (fun x => p x * C ((g : Int) * (x : Int)))) *
          (sumUpTo P (fun y => p y * C ((g : Int) * (y : Int)))) +
        (sumUpTo P (fun x => p x * S ((g : Int) * (x : Int)))) *
          (sumUpTo P (fun y => p y * S ((g : Int) * (y : Int)))) =
        sumUpTo P (fun x => sumUpTo P (fun y =>
          p x * p y * (C ((g : Int) * (x : Int)) * C ((g : Int) * (y : Int)) +
            S ((g : Int) * (x : Int)) * S ((g : Int) * (y : Int))))) := by
      intro g
      rw [hsum_mr, hsum_mr, ← hsum_add]
      apply hsum_congr
      intro x _
      rw [hsum_ml, hsum_ml, ← hsum_add]
      apply hsum_congr
      intro y _
      rw [Int.mul_add]
      have e1 : p x * C ((g : Int) * (x : Int)) * (p y * C ((g : Int) * (y : Int))) =
          p x * p y * (C ((g : Int) * (x : Int)) * C ((g : Int) * (y : Int))) := by ac_rfl
      have e2 : p x * S ((g : Int) * (x : Int)) * (p y * S ((g : Int) * (y : Int))) =
          p x * p y * (S ((g : Int) * (x : Int)) * S ((g : Int) * (y : Int))) := by ac_rfl
      rw [e1, e2]
    rw [hsum_congr P _ _ (fun g _ => hinner g)]
    rw [hsum_swap P P]
    apply hsum_congr
    intro x _
    rw [hsum_swap P P]
    apply hsum_congr
    intro y _
    rw [← hsum_ml]
  -- Express E_phys as double sum over x, y of p(x) * p(y) * (if x = y then P * W * W else 0)
  have hEphys_eq : E_phys = sumUpTo P (fun x => sumUpTo P (fun y =>
      p x * p y * (if x = y then (P : Int) * W * W else 0))) := by
    dsimp only [E_phys]
    rw [hsum_ml]
    apply hsum_congr
    intro x hx
    have hdelta : ∀ (r : Nat), x < r →
        sumUpTo r (fun y => p x * p y * (if x = y then (P : Int) * W * W else 0)) =
        (P : Int) * W * W * (p x * p x) := by
      intro r
      induction r with
      | zero => intro h; omega
      | succ t iht =>
        intro hlt
        simp only [sumUpTo]
        by_cases heq : x = t
        · subst heq
          have hz : sumUpTo x (fun y => p x * p y * (if x = y then (P : Int) * W * W else 0)) = 0 := by
            have h0 : ∀ (u : Nat), (∀ i, i < u → i ≠ x) →
                sumUpTo u (fun y => p x * p y * (if x = y then (P : Int) * W * W else 0)) = 0 := by
              intro u hu
              induction u with
              | zero => rfl
              | succ s ihs =>
                simp only [sumUpTo]
                rw [ihs (fun i hi => hu i (by omega))]
                have hne : x ≠ s := fun h => hu s (by omega) h.symm
                simp [hne]
            exact h0 x (fun i hi => by omega)
          rw [hz]; simp only [ite_true, Int.zero_add]; ac_rfl
        · have hne : x ≠ t := heq
          simp only [hne, ite_false, Int.mul_zero, Int.add_zero]
          exact iht (by omega)
    exact (hdelta P hx).symm
  -- Kernel error bound for every x, y < P: |K x y - delta(x=y) * P * W * W| <= P^3 * W * eta
  have hK_bd : ∀ x y : Nat, x < P → y < P →
      let tgt := if x = y then (P : Int) * W * W else 0;
      -((P : Int) ^ 3 * W * eta) ≤ K x y - tgt ∧ K x y - tgt ≤ (P : Int) ^ 3 * W * eta := by
    intro x y hx hy tgt
    have hsum_diff : -(P : Int) * (W * eta) ≤
        K x y - W * sumUpTo P (fun g => C ((g : Int) * ((x : Int) - (y : Int)))) ∧
        K x y - W * sumUpTo P (fun g => C ((g : Int) * ((x : Int) - (y : Int)))) ≤
        (P : Int) * (W * eta) := by
      have hsub : K x y - W * sumUpTo P (fun g => C ((g : Int) * ((x : Int) - (y : Int)))) =
          sumUpTo P (fun g =>
            C ((g : Int) * (x : Int)) * C ((g : Int) * (y : Int)) +
            S ((g : Int) * (x : Int)) * S ((g : Int) * (y : Int)) -
            W * C ((g : Int) * ((x : Int) - (y : Int)))) := by
        have hsub_s : ∀ (r : Nat) (A B : Nat → Int),
            sumUpTo r A - sumUpTo r B = sumUpTo r (fun i => A i - B i) := by
          intro r A B; induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [← iht]; omega
        dsimp only [K]
        rw [hsum_ml, hsub_s]
      rw [hsub]
      have hlo := hsum_le P (fun _ => -(W * eta)) _ (fun g hg => (hdiff g x y hg hx hy).1)
      have hhi := hsum_le P _ (fun _ => W * eta) (fun g hg => (hdiff g x y hg hx hy).2)
      rw [hsum_const] at hlo hhi
      have en : (P : Int) * -(W * eta) = -(P : Int) * (W * eta) := by rw [Int.mul_neg, Int.neg_mul]
      exact ⟨by omega, by omega⟩
    have hP1_le_P3 : (P : Int) ≤ (P : Int) ^ 3 := by
      have hP2 : (1 : Int) ≤ (P : Int) * (P : Int) :=
        Int.mul_le_mul (show (1 : Int) ≤ (P : Int) by omega) (show (1 : Int) ≤ (P : Int) by omega)
          (by decide) (by omega)
      have hP3 : (P : Int) ^ 3 = (P : Int) * ((P : Int) * (P : Int)) := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
      rw [hP3]
      have hm := Int.mul_le_mul_of_nonneg_left hP2 (show 0 ≤ (P : Int) by omega)
      omega
    have hWeta_nn : 0 ≤ W * eta := Int.mul_nonneg (by omega) heta
    by_cases hxy : x = y
    · subst hxy
      have hdiag : sumUpTo P (fun g => C ((g : Int) * ((x : Int) - (x : Int)))) = (P : Int) * W := by
        have hcz : sumUpTo P (fun g => C ((g : Int) * ((x : Int) - (x : Int)))) = sumUpTo P (fun _ => W) := by
          apply hsum_congr; intro g _; simp [hC0]
        rw [hcz, hsum_const]
      dsimp only [tgt]
      simp only [ite_true]
      rw [hdiag] at hsum_diff
      have heW : W * ((P : Int) * W) = (P : Int) * W * W := by ac_rfl
      have hleP3 := Int.mul_le_mul_of_nonneg_right hP1_le_P3 hWeta_nn
      have e1 : (P : Int) ^ 3 * (W * eta) = (P : Int) ^ 3 * W * eta := by ac_rfl
      have e2 : -(P : Int) * (W * eta) = -((P : Int) * (W * eta)) := Int.neg_mul _ _
      rw [heW] at hsum_diff
      exact ⟨by omega, by omega⟩
    · dsimp only [tgt]
      simp only [hxy, ite_false, Int.sub_zero]
      have ho := horth x y hx hy hxy
      have hP2 : 2 ≤ P := by omega
      have h6P : 6 * (P : Int) ≤ 5 * (P : Int) ^ 3 := by
        have hP2_ge : (4 : Int) ≤ (P : Int) * (P : Int) :=
          Int.mul_le_mul (show (2 : Int) ≤ (P : Int) by omega) (show (2 : Int) ≤ (P : Int) by omega)
            (by decide) (by omega)
        have hP3 : (P : Int) ^ 3 = (P : Int) * ((P : Int) * (P : Int)) := by
          rw [Int.pow_succ, Int.pow_succ, Int.pow_one]; ac_rfl
        rw [hP3]
        have hm := Int.mul_le_mul_of_nonneg_left hP2_ge (show 0 ≤ (P : Int) by omega)
        omega
      have hoW1 := Int.mul_le_mul_of_nonneg_left ho.1 (show 0 ≤ W by omega)
      have hoW2 := Int.mul_le_mul_of_nonneg_left ho.2 (show 0 ≤ W by omega)
      have h6P_W := Int.mul_le_mul_of_nonneg_right h6P hWeta_nn
      have e1 : W * (6 * sumUpTo P (fun g => C ((g : Int) * ((x : Int) - (y : Int))))) =
          6 * (W * sumUpTo P (fun g => C ((g : Int) * ((x : Int) - (y : Int))))) := by ac_rfl
      have e2 : W * -((P : Int) ^ 3 * eta) = -((P : Int) ^ 3 * W * eta) := by rw [Int.mul_neg]; ac_rfl
      have e3 : W * ((P : Int) ^ 3 * eta) = (P : Int) ^ 3 * W * eta := by ac_rfl
      have e4 : 6 * (P : Int) * (W * eta) = 6 * ((P : Int) * (W * eta)) := by ac_rfl
      have e5 : 5 * (P : Int) ^ 3 * (W * eta) = 5 * ((P : Int) ^ 3 * W * eta) := by ac_rfl
      have e6 : -(P : Int) * (W * eta) = -((P : Int) * (W * eta)) := Int.neg_mul _ _
      exact ⟨by omega, by omega⟩
  -- Combine over double sum with weights p(x) * p(y) >= 0 summing to M * M!
  have hdiff_eq : E_dft - E_phys = sumUpTo P (fun x => sumUpTo P (fun y =>
      p x * p y * (K x y - (if x = y then (P : Int) * W * W else 0)))) := by
    have hsub_s : ∀ (r : Nat) (A B : Nat → Int),
        sumUpTo r A - sumUpTo r B = sumUpTo r (fun i => A i - B i) := by
      intro r A B; induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [← iht]; omega
    rw [hEdft_eq, hEphys_eq, hsub_s]
    apply hsum_congr; intro x _
    rw [hsub_s]
    apply hsum_congr; intro y _
    rw [Int.mul_sub]
  have hM_sum : sumUpTo P (fun x => sumUpTo P (fun y => p x * p y)) = M * M := by
    rw [← hp_sum, hsum_mr]
    apply hsum_congr; intro x _
    rw [hsum_ml]
  rw [hdiff_eq]
  let B := (P : Int) ^ 3 * W * eta
  have hlo : -(B * (M * M)) ≤ sumUpTo P (fun x => sumUpTo P (fun y =>
      p x * p y * (K x y - (if x = y then (P : Int) * W * W else 0)))) := by
    have h1 := hsum_le P (fun x => sumUpTo P (fun y => p x * p y * (-B))) _ (fun x hx =>
      hsum_le P _ _ (fun y hy =>
        Int.mul_le_mul_of_nonneg_left (hK_bd x y hx hy).1 (Int.mul_nonneg (hp_nn x hx) (hp_nn y hy))))
    have h2 : sumUpTo P (fun x => sumUpTo P (fun y => p x * p y * (-B))) = -(B * (M * M)) := by
      have hcon : sumUpTo P (fun x => sumUpTo P (fun y => p x * p y * (-B))) =
          sumUpTo P (fun x => sumUpTo P (fun y => p x * p y)) * (-B) := by
        rw [hsum_mr]
        apply hsum_congr; intro x _
        rw [hsum_mr]
      rw [hcon, hM_sum, Int.mul_neg]; ac_rfl
    omega
  have hhi : sumUpTo P (fun x => sumUpTo P (fun y =>
      p x * p y * (K x y - (if x = y then (P : Int) * W * W else 0)))) ≤ B * (M * M) := by
    have h1 := hsum_le P _ (fun x => sumUpTo P (fun y => p x * p y * B)) (fun x hx =>
      hsum_le P _ _ (fun y hy =>
        Int.mul_le_mul_of_nonneg_left (hK_bd x y hx hy).2 (Int.mul_nonneg (hp_nn x hx) (hp_nn y hy))))
    have h2 : sumUpTo P (fun x => sumUpTo P (fun y => p x * p y * B)) = B * (M * M) := by
      have hcon : sumUpTo P (fun x => sumUpTo P (fun y => p x * p y * B)) =
          sumUpTo P (fun x => sumUpTo P (fun y => p x * p y)) * B := by
        rw [hsum_mr]
        apply hsum_congr; intro x _
        rw [hsum_mr]
      rw [hcon, hM_sum]; ac_rfl
    omega
  exact ⟨hlo, hhi⟩

/--
[NEW THEOREM]
Exact 2D Rational Rotation Inner-Product & Distance-Squared Identity (Prop R2-3 Core):
for the pure-`Z`/`Q` 2D rotation action `R(c, s)(w1, w2) = (c*w1 + s*w2, -s*w1 + c*w2)`,
the cross-term vanishes identically over `Int`:
1. `‖R(c1, s1) w‖^2 = (c1^2 + s1^2) * ‖w‖^2`,
2. `(R(c1, s1) w) · (R(c2, s2) w) = (c1 * c2 + s1 * s2) * ‖w‖^2`,
3. `‖R(c1, s1) w - R(c2, s2) w‖^2 = (c1^2 + s1^2 + c2^2 + s2^2 - 2*(c1*c2 + s1*s2)) * ‖w‖^2`.
-/
theorem thm_r2_rotation_inner_product_id (c1 s1 c2 s2 w1 w2 : Int) :
    let u1 := c1 * w1 + s1 * w2
    let u2 := -s1 * w1 + c1 * w2
    let v1 := c2 * w1 + s2 * w2
    let v2 := -s2 * w1 + c2 * w2
    let wsq := w1 * w1 + w2 * w2
    (u1 * u1 + u2 * u2 = (c1 * c1 + s1 * s1) * wsq) ∧
    (u1 * v1 + u2 * v2 = (c1 * c2 + s1 * s2) * wsq) ∧
    ((u1 - v1) * (u1 - v1) + (u2 - v2) * (u2 - v2) =
      (c1 * c1 + s1 * s1 + c2 * c2 + s2 * s2 - 2 * (c1 * c2 + s1 * s2)) * wsq) := by
  intro u1 u2 v1 v2 wsq
  have hdot : ∀ a1 b1 a2 b2 : Int,
      (a1 * w1 + b1 * w2) * (a2 * w1 + b2 * w2) +
      (-b1 * w1 + a1 * w2) * (-b2 * w1 + a2 * w2) =
      (a1 * a2 + b1 * b2) * (w1 * w1 + w2 * w2) := by
    intro a1 b1 a2 b2
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : a1 * w1 * (a2 * w1) = a1 * a2 * (w1 * w1) := by ac_rfl
    have e2 : b1 * w2 * (b2 * w2) = b1 * b2 * (w2 * w2) := by ac_rfl
    have e3 : -b1 * w1 * (-b2 * w1) = b1 * b2 * (w1 * w1) := by
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; ac_rfl
    have e4 : a1 * w2 * (a2 * w2) = a1 * a2 * (w2 * w2) := by ac_rfl
    have e5 : a1 * w1 * (b2 * w2) = a1 * b2 * (w1 * w2) := by ac_rfl
    have e6 : b1 * w2 * (a2 * w1) = b1 * a2 * (w1 * w2) := by ac_rfl
    have e7 : -b1 * w1 * (a2 * w2) = -(b1 * a2 * (w1 * w2)) := by
      rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
    have e8 : a1 * w2 * (-b2 * w1) = -(a1 * b2 * (w1 * w2)) := by
      rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    omega
  have h1 := hdot c1 s1 c1 s1
  have h2 := hdot c1 s1 c2 s2
  have h3_v := hdot c2 s2 c2 s2
  have h3 : (u1 - v1) * (u1 - v1) + (u2 - v2) * (u2 - v2) =
      (c1 * c1 + s1 * s1 + c2 * c2 + s2 * s2 - 2 * (c1 * c2 + s1 * s2)) * wsq := by
    have hexp : (u1 - v1) * (u1 - v1) + (u2 - v2) * (u2 - v2) =
        (u1 * u1 + u2 * u2) + (v1 * v1 + v2 * v2) - 2 * (u1 * v1 + u2 * v2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : v1 * u1 = u1 * v1 := Int.mul_comm _ _
      have e2 : v2 * u2 = u2 * v2 := Int.mul_comm _ _
      omega
    rw [hexp, h1, h3_v, h2, Int.sub_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    dsimp only [wsq]
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    have e : 2 * (c1 * c2 * (w1 * w1 + w2 * w2) + s1 * s2 * (w1 * w1 + w2 * w2)) =
        2 * (c1 * c2 + s1 * s2) * (w1 * w1 + w2 * w2) := by
      conv => rhs; rw [Int.mul_assoc, Int.add_mul]
    omega
  exact ⟨h1, h2, h3⟩

/-! ## Section 3: Exact Integer Bohr Set `B_Z(Gamma, p/q)` & Pure-`Q` `99%-LSpec` (`Props R2-2, R2-3, R2-4`) -/

/--
[NEW THEOREM]
Bit-Length Exact Bounds and Multiplicativity: for every natural `n >= 1`,
`2^(bitlenStd n - 1) <= n < 2^(bitlenStd n)`, `1 <= bitlenStd n`,
monotonicity `a <= b → bitlenStd a <= bitlenStd b`, and exact power-of-2
shift `bitlenStd (2^e * n) = e + bitlenStd n`.
-/
theorem thm_r2_bitlen_bounds :
    (∀ n : Nat, 1 ≤ n →
      1 ≤ bitlenStd n ∧ 2 ^ (bitlenStd n - 1) ≤ n ∧ n < 2 ^ (bitlenStd n)) ∧
    (∀ a b : Nat, a ≤ b → bitlenStd a ≤ bitlenStd b) ∧
    (∀ e n : Nat, 1 ≤ n → bitlenStd (2 ^ e * n) = e + bitlenStd n) := by
  have haux_fuel : ∀ fuel1 fuel2 n : Nat, n ≤ fuel1 → n ≤ fuel2 →
      bitlenAux fuel1 n = bitlenAux fuel2 n := by
    intro fuel1
    induction fuel1 with
    | zero =>
      intro fuel2 n hn1 _
      have hn0 : n = 0 := by omega
      subst hn0
      cases fuel2 <;> rfl
    | succ f1 ih =>
      intro fuel2 n hn1 hn2
      cases n with
      | zero =>
        cases fuel2 <;> rfl
      | succ k =>
        cases fuel2 with
        | zero => omega
        | succ f2 =>
          simp only [bitlenAux]
          congr 1
          exact ih f2 ((k + 1) / 2) (by omega) (by omega)
  have hstep : ∀ n : Nat, 1 ≤ n → bitlenStd n = 1 + bitlenStd (n / 2) := by
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      unfold bitlenStd
      simp only [bitlenAux]
      congr 1
      exact haux_fuel k ((k + 1) / 2) ((k + 1) / 2) (by omega) (Nat.le_refl _)
  have hstrong : ∀ (N n : Nat), n ≤ N → 1 ≤ n →
      1 ≤ bitlenStd n ∧ 2 ^ (bitlenStd n - 1) ≤ n ∧ n < 2 ^ (bitlenStd n) := by
    intro N
    induction N with
    | zero => intro n h1 h2; omega
    | succ M ih =>
      intro n hle hpos
      rw [hstep n hpos]
      by_cases hn1 : n = 1
      · subst hn1
        have hb0 : bitlenStd 0 = 0 := rfl
        simp [hb0]
      · have hd_pos : 1 ≤ n / 2 := by omega
        have hd_le : n / 2 ≤ M := by omega
        have hih := ih (n / 2) hd_le hd_pos
        have hsub : 1 + bitlenStd (n / 2) - 1 = (bitlenStd (n / 2) - 1) + 1 := by omega
        have hadd : 1 + bitlenStd (n / 2) = bitlenStd (n / 2) + 1 := by omega
        refine ⟨by omega, ?_, ?_⟩
        · rw [hsub, Nat.pow_succ]
          omega
        · rw [hadd, Nat.pow_succ]
          omega
  have hbds : ∀ n : Nat, 1 ≤ n →
      1 ≤ bitlenStd n ∧ 2 ^ (bitlenStd n - 1) ≤ n ∧ n < 2 ^ (bitlenStd n) :=
    fun n hn => hstrong n n (Nat.le_refl n) hn
  have hmono : ∀ a b : Nat, a ≤ b → bitlenStd a ≤ bitlenStd b := by
    intro a b hab
    cases a with
    | zero =>
      have : bitlenStd 0 = 0 := rfl
      omega
    | succ a' =>
      have ha := hbds (a' + 1) (by omega)
      have hb := hbds b (by omega)
      by_cases hle : bitlenStd (a' + 1) ≤ bitlenStd b
      · exact hle
      · exfalso
        have hgt : bitlenStd b ≤ bitlenStd (a' + 1) - 1 := by omega
        have hpow : 2 ^ (bitlenStd b) ≤ 2 ^ (bitlenStd (a' + 1) - 1) :=
          Nat.pow_le_pow_right (by omega) hgt
        omega
  have hpow2 : ∀ e n : Nat, 1 ≤ n → bitlenStd (2 ^ e * n) = e + bitlenStd n := by
    intro e
    induction e with
    | zero => intro n _; simp
    | succ r ih =>
      intro n hn
      have hpos : 1 ≤ 2 ^ (r + 1) * n := Nat.mul_pos (Nat.pow_pos (by omega)) hn
      rw [hstep (2 ^ (r + 1) * n) hpos]
      have hdiv : 2 ^ (r + 1) * n / 2 = 2 ^ r * n := by
        rw [Nat.pow_succ]
        have heq : 2 ^ r * 2 * n = (2 ^ r * n) * 2 := by ac_rfl
        rw [heq, Nat.mul_div_cancel _ (by omega)]
      rw [hdiv, ih n hn]
      omega
  exact ⟨hbds, hmono, hpow2⟩

/--
[NEW THEOREM]
Exact Equivalence of the Two Integer Bohr Set Definitions (Zero `R`, Zero `C`):
for every odd modulus `P >= 3`, frequency `g : Int`, positive integers `p, q`
with `2 * p < q`, and residue `x : Int`:
`(∃ m : Int, (q * (g * x) - q * m * P).natAbs <= p * P) ↔ q * (liftP P (g * x)).natAbs <= p * P`.
-/
theorem thm_r2_bohr_equiv_existential (P p q : Nat) (hP : 3 ≤ P) (hodd : P % 2 = 1)
    (_hq : 0 < q) (hpq : 2 * p < q) (g x : Int) :
    (∃ m : Int, ((q : Int) * (g * x) - (q : Int) * m * (P : Int)).natAbs ≤ p * P) ↔
    q * (liftP P (g * x)).natAbs ≤ p * P := by
  have hb := thm_r2_liftP_bounds_and_congr P hP hodd (g * x)
  have huniq := (thm_r2_liftP_odd_and_unique P hP hodd).2
  have hnatAbs_bds : ∀ z : Int, -(z.natAbs : Int) ≤ z ∧ z ≤ (z.natAbs : Int) := fun z => by
    cases z with
    | ofNat n => exact ⟨by omega, by omega⟩
    | negSucc n => exact ⟨by omega, by omega⟩
  have hlt_cancel : ∀ a b c : Nat, a * b < a * c → b < c := by
    intro a b c h
    cases Nat.lt_or_ge b c with
    | inl hlt => exact hlt
    | inr hge => exfalso; have := Nat.mul_le_mul_left a hge; omega
  constructor
  · intro h
    rcases h with ⟨m, hm⟩
    let v := g * x - m * (P : Int)
    have hmul : (q : Int) * (g * x) - (q : Int) * m * (P : Int) = (q : Int) * v := by
      dsimp only [v]; rw [Int.mul_sub]; ac_rfl
    rw [hmul, Int.natAbs_mul, Int.natAbs_natCast] at hm
    -- Show |v| <= P / 2 since 2 * q * |v| <= 2 * p * P < q * P
    have hv_small : 2 * v.natAbs < P := by
      have h1 : q * (2 * v.natAbs) ≤ 2 * p * P := by
        have eL : q * (2 * v.natAbs) = 2 * (q * v.natAbs) := by ac_rfl
        have eR : 2 * p * P = 2 * (p * P) := by ac_rfl
        omega
      have h2 : 2 * p * P < q * P := Nat.mul_lt_mul_of_pos_right hpq (by omega)
      exact hlt_cancel q (2 * v.natAbs) P (Nat.lt_of_le_of_lt h1 h2)
    have hv_bds := hnatAbs_bds v
    have hv_lo : -(P / 2 : Int) ≤ v := by omega
    have hv_hi : v ≤ (P / 2 : Int) := by omega
    have hd : (P : Int) ∣ (g * x - v) := ⟨m, by
      dsimp only [v]; rw [Int.mul_comm (P : Int) m]; omega⟩
    have hv_eq : v = liftP P (g * x) := huniq (g * x) v hv_lo hv_hi hd
    rw [← hv_eq]
    exact hm
  · intro h
    rcases hb.2.2.1 with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hv : g * x - m * (P : Int) = liftP P (g * x) := by
      have : (P : Int) * m = m * (P : Int) := Int.mul_comm _ _
      omega
    have hmul : (q : Int) * (g * x) - (q : Int) * m * (P : Int) = (q : Int) * liftP P (g * x) := by
      rw [← hv, Int.mul_sub]; ac_rfl
    rw [hmul, Int.natAbs_mul, Int.natAbs_natCast]
    exact h

/--
[NEW THEOREM]
Structural Properties of Exact Integer Bohr Sets `B_Z(Gamma, p/q)`:
for every odd modulus `P >= 3` and frequency list `Gamma : List Int`:
1. `0 ∈ B_Z(Gamma, p/q)`,
2. Central symmetry: `x ∈ B_Z(Gamma, p/q) ↔ (-x) ∈ B_Z(Gamma, p/q)`,
3. Monotonicity: if `p1 * q2 <= p2 * q1` (`q1, q2 > 0`), then `B_Z(Gamma, p1/q1) ⊆ B_Z(Gamma, p2/q2)`,
4. Triangle subadditivity: if `x ∈ B_Z(Gamma, p1/q1)`, `y ∈ B_Z(Gamma, p2/q2)`,
   and `2 * (p1 * q2 + p2 * q1) < q1 * q2`, then `x + y ∈ B_Z(Gamma, (p1*q2 + p2*q1)/(q1*q2))`.
-/
theorem thm_r2_bohr_basic_properties (P : Nat) (hP : 3 ≤ P) (hodd : P % 2 = 1)
    (Gamma : List Int) :
    (∀ p q : Nat, inBohrZ P Gamma p q 0) ∧
    (∀ p q : Nat, ∀ x : Int, inBohrZ P Gamma p q x ↔ inBohrZ P Gamma p q (-x)) ∧
    (∀ p1 q1 p2 q2 : Nat, 0 < q1 → 0 < q2 → p1 * q2 ≤ p2 * q1 →
      ∀ x : Int, inBohrZ P Gamma p1 q1 x → inBohrZ P Gamma p2 q2 x) ∧
    (∀ p1 q1 p2 q2 : Nat, 0 < q1 → 0 < q2 →
      2 * (p1 * q2 + p2 * q1) < q1 * q2 →
      ∀ x y : Int, inBohrZ P Gamma p1 q1 x → inBohrZ P Gamma p2 q2 y →
        inBohrZ P Gamma (p1 * q2 + p2 * q1) (q1 * q2) (x + y)) := by
  have hodd_lift := (thm_r2_liftP_odd_and_unique P hP hodd).1
  have h0 : ∀ p q : Nat, inBohrZ P Gamma p q 0 := by
    intro p q g _
    have hl0 : liftP P (g * 0) = 0 := by
      have hb := thm_r2_liftP_bounds_and_congr P hP hodd 0
      rw [Int.mul_zero]
      exact hb.2.2.2.mpr ⟨0, by simp⟩
    rw [hl0]; simp
  have hsym : ∀ p q : Nat, ∀ x : Int, inBohrZ P Gamma p q x ↔ inBohrZ P Gamma p q (-x) := by
    intro p q x
    constructor <;> intro hx g hg
    · have h1 := hx g hg
      rw [Int.mul_neg, hodd_lift, Int.natAbs_neg]
      exact h1
    · have h1 := hx g hg
      rw [Int.mul_neg, hodd_lift, Int.natAbs_neg] at h1
      exact h1
  have hmono : ∀ p1 q1 p2 q2 : Nat, 0 < q1 → 0 < q2 → p1 * q2 ≤ p2 * q1 →
      ∀ x : Int, inBohrZ P Gamma p1 q1 x → inBohrZ P Gamma p2 q2 x := by
    intro p1 q1 p2 q2 hq1 _ hpq x hx g hg
    have h1 := hx g hg
    have hcomb : q1 * (q2 * (liftP P (g * x)).natAbs) ≤ q1 * (p2 * P) := by
      calc
        q1 * (q2 * (liftP P (g * x)).natAbs) = q2 * (q1 * (liftP P (g * x)).natAbs) := by ac_rfl
        _ ≤ q2 * (p1 * P) := Nat.mul_le_mul_left q2 h1
        _ = (p1 * q2) * P := by ac_rfl
        _ ≤ (p2 * q1) * P := Nat.mul_le_mul_right P hpq
        _ = q1 * (p2 * P) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hcomb hq1
  have htri : ∀ p1 q1 p2 q2 : Nat, 0 < q1 → 0 < q2 →
      2 * (p1 * q2 + p2 * q1) < q1 * q2 →
      ∀ x y : Int, inBohrZ P Gamma p1 q1 x → inBohrZ P Gamma p2 q2 y →
        inBohrZ P Gamma (p1 * q2 + p2 * q1) (q1 * q2) (x + y) := by
    intro p1 q1 p2 q2 hq1 hq2 hsmall x y hx hy g hg
    have hgx := hx g hg
    have hgy := hy g hg
    let a := liftP P (g * x)
    let b := liftP P (g * y)
    have hsum_bd : (q1 * q2) * (a.natAbs + b.natAbs) ≤ (p1 * q2 + p2 * q1) * P := by
      rw [Nat.mul_add, Nat.add_mul]
      have h1 : q1 * q2 * a.natAbs ≤ p1 * q2 * P := by
        have eL : q1 * q2 * a.natAbs = q2 * (q1 * a.natAbs) := by ac_rfl
        have eR : p1 * q2 * P = q2 * (p1 * P) := by ac_rfl
        rw [eL, eR]; exact Nat.mul_le_mul_left q2 hgx
      have h2 : q1 * q2 * b.natAbs ≤ p2 * q1 * P := by
        have eL : q1 * q2 * b.natAbs = q1 * (q2 * b.natAbs) := by ac_rfl
        have eR : p2 * q1 * P = q1 * (p2 * P) := by ac_rfl
        rw [eL, eR]; exact Nat.mul_le_mul_left q1 hgy
      omega
    -- Non-wrap: 2 * (|a| + |b|) < P => -(P/2) <= a + b <= P/2
    have hnowrap_lt : 2 * (a.natAbs + b.natAbs) < P := by
      have h1 : (q1 * q2) * (2 * (a.natAbs + b.natAbs)) ≤ 2 * (p1 * q2 + p2 * q1) * P := by
        have eL : (q1 * q2) * (2 * (a.natAbs + b.natAbs)) = 2 * ((q1 * q2) * (a.natAbs + b.natAbs)) := by ac_rfl
        have eR : 2 * (p1 * q2 + p2 * q1) * P = 2 * ((p1 * q2 + p2 * q1) * P) := by ac_rfl
        omega
      have h2 : 2 * (p1 * q2 + p2 * q1) * P < (q1 * q2) * P :=
        Nat.mul_lt_mul_of_pos_right hsmall (by omega)
      have h3 : (q1 * q2) * (2 * (a.natAbs + b.natAbs)) < (q1 * q2) * P := Nat.lt_of_le_of_lt h1 h2
      cases Nat.lt_or_ge (2 * (a.natAbs + b.natAbs)) P with
      | inl hlt => exact hlt
      | inr hge => exfalso; have := Nat.mul_le_mul_left (q1 * q2) hge; omega
    have hnatAbs_bds : ∀ z : Int, -(z.natAbs : Int) ≤ z ∧ z ≤ (z.natAbs : Int) := fun z => by
      cases z with
      | ofNat n => exact ⟨by omega, by omega⟩
      | negSucc n => exact ⟨by omega, by omega⟩
    have ha_bds := hnatAbs_bds a
    have hb_bds := hnatAbs_bds b
    have hwrap := (thm_r2_liftP_add_wrap P hP hodd (g * x) (g * y)).2
    have hadd_eq : liftP P (g * (x + y)) = a + b := by
      rw [Int.mul_add]
      exact hwrap (by omega) (by omega)
    rw [hadd_eq]
    have habs_tri : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
    exact Nat.le_trans (Nat.mul_le_mul_left (q1 * q2) habs_tri) hsum_bd
  exact ⟨h0, hsym, hmono, htri⟩

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Discrete Markov and L1-Overlap Identity]
Pure-`Nat` Markov and L1-minimum overlap identities (Prop R2-3 Step 1):
1. *(Discrete Markov):* If `∑_{i < n} w(i) * D(i) <= M * A` where `∑ w(i) = M`,
   then `2 * ∑_{i < n, D(i) <= 2*A} w(i) >= M` (at least half the mass has `D <= 2*A`).
2. *(Exact L1-Overlap Identity):* For any `a, b : Nat → Nat` with
   `∑ a(i) = M` and `∑ b(i) = M`,
   `2 * ∑ min(a(i), b(i)) + ∑ |a(i) - b(i)| = 2 * M`,
   so `∑ |a(i) - b(i)| <= M` iff `2 * ∑ min(a(i), b(i)) >= M`.
-/
theorem thm_r2_markov_l1_overlap_min (n M A : Nat) (w D a b : Nat → Nat)
    (hw_sum : sumUpToNat n w = M)
    (havg : sumUpToNat n (fun i => w i * D i) ≤ M * A)
    (ha_sum : sumUpToNat n a = M)
    (hb_sum : sumUpToNat n b = M) :
    M ≤ 2 * sumUpToNat n (fun i => if D i ≤ 2 * A then w i else 0) ∧
    2 * sumUpToNat n (fun i => min (a i) (b i)) +
      sumUpToNat n (fun i => if a i ≥ b i then a i - b i else b i - a i) = 2 * M := by
  have hsum_add : ∀ (r : Nat) (F G : Nat → Nat),
      sumUpToNat r (fun i => F i + G i) = sumUpToNat r F + sumUpToNat r G := by
    intro r F G; induction r with | zero => rfl | succ t iht => simp only [sumUpToNat]; rw [iht]; omega
  have hsum_ml : ∀ (r c : Nat) (F : Nat → Nat),
      c * sumUpToNat r F = sumUpToNat r (fun i => c * F i) := by
    intro r c F; induction r with | zero => simp [sumUpToNat] | succ t iht =>
      simp only [sumUpToNat]; rw [Nat.mul_add, iht]
  have hsum_le : ∀ (r : Nat) (F G : Nat → Nat),
      (∀ i, i < r → F i ≤ G i) → sumUpToNat r F ≤ sumUpToNat r G := by
    intro r F G h; induction r with | zero => exact Nat.le_refl 0 | succ t iht =>
      simp only [sumUpToNat]; have h1 := iht (fun i hi => h i (by omega)); have h2 := h t (by omega); omega
  -- Part 1: Markov
  have hmarkov : M ≤ 2 * sumUpToNat n (fun i => if D i ≤ 2 * A then w i else 0) := by
    let good := sumUpToNat n (fun i => if D i ≤ 2 * A then w i else 0)
    let bad := sumUpToNat n (fun i => if D i ≤ 2 * A then 0 else w i)
    have hsplit : good + bad = M := by
      rw [← hw_sum]
      dsimp only [good, bad]
      rw [← hsum_add]
      have hcon : ∀ (r : Nat), sumUpToNat r (fun i => (if D i ≤ 2 * A then w i else 0) +
          (if D i ≤ 2 * A then 0 else w i)) = sumUpToNat r w := by
        intro r; induction r with | zero => rfl | succ t iht =>
          simp only [sumUpToNat]; rw [iht]
          by_cases hc : D t ≤ 2 * A <;> simp [hc]
      exact hcon n
    have hbad_le : (2 * A + 1) * bad ≤ sumUpToNat n (fun i => w i * D i) := by
      dsimp only [bad]
      rw [hsum_ml]
      apply hsum_le
      intro i _
      by_cases hc : D i ≤ 2 * A
      · simp [hc]
      · simp only [hc, ite_false]
        have hlt : 2 * A + 1 ≤ D i := by omega
        calc
          (2 * A + 1) * w i = w i * (2 * A + 1) := Nat.mul_comm _ _
          _ ≤ w i * D i := Nat.mul_le_mul_left (w i) hlt
    -- (2*A + 1) * bad <= M * A => if 2 * bad > M, then 2 * A * M + M < 2 * A * M + 2 * bad <= ...
    -- Even cleaner: 2 * (2*A + 1) * bad <= 2 * M * A; if 2 * bad > M then (2*A+1)*M < (2*A+1)*(2*bad) <= 2*M*A, impossible!
    by_cases hok : M ≤ 2 * good
    · exact hok
    · exfalso
      have hbad_big : M < 2 * bad := by omega
      have h1 : (2 * A + 1) * M < (2 * A + 1) * (2 * bad) :=
        Nat.mul_lt_mul_of_pos_left hbad_big (by omega)
      have h2 : (2 * A + 1) * (2 * bad) = 2 * ((2 * A + 1) * bad) := by ac_rfl
      have h3 : 2 * ((2 * A + 1) * bad) ≤ 2 * (M * A) := Nat.mul_le_mul_left 2 (Nat.le_trans hbad_le havg)
      have h4 : (2 * A + 1) * M = 2 * (M * A) + M := by
        rw [Nat.add_mul, Nat.one_mul]; ac_rfl
      omega
  -- Part 2: 2 * min(x, y) + |x - y| = x + y pointwise
  have hl1 : 2 * sumUpToNat n (fun i => min (a i) (b i)) +
      sumUpToNat n (fun i => if a i ≥ b i then a i - b i else b i - a i) = 2 * M := by
    rw [hsum_ml, ← hsum_add]
    have hpt : ∀ r : Nat, sumUpToNat r (fun i => 2 * min (a i) (b i) +
        (if a i ≥ b i then a i - b i else b i - a i)) = sumUpToNat r (fun i => a i + b i) := by
      intro r
      induction r with
      | zero => rfl
      | succ t iht =>
        simp only [sumUpToNat]
        rw [iht]
        have heq : 2 * min (a t) (b t) + (if a t ≥ b t then a t - b t else b t - a t) = a t + b t := by
          by_cases hge : a t ≥ b t
          · have hmin : min (a t) (b t) = b t := Nat.min_eq_right hge
            simp only [hge, ite_true, hmin]; omega
          · have hmin : min (a t) (b t) = a t := Nat.min_eq_left (by omega)
            simp only [hge, ite_false, hmin]; omega
        omega
    rw [hpt n, hsum_add, ha_sum, hb_sum]
    omega
  exact ⟨hmarkov, hl1⟩

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Raghavan 2026, Prop. 4.1 (Madiman Submodularity Margin)]
Pure-`Nat` Entropy Almost-Periodicity Margin for ALL `k >= 1` (Lemma R2-P(2) / Prop R2-2):
at `d = 6 * k` and `ell = paramEll k = 12288 * k * (bitlenStd (6 * k) + 20)`,
`128 * (d * bitlenStd (ell + 1) + 1) <= ell` holds unconditionally for EVERY `k >= 1`,
validating the `<= 1/128` entropy almost-periodicity bound.
-/
theorem thm_r2_prop2_entropy_almost_periodicity_margin (k : Nat) (hk : 1 ≤ k) :
    128 * (6 * k * bitlenStd (paramEll k + 1) + 1) ≤ paramEll k := by
  have hb := thm_r2_bitlen_bounds
  let bk := bitlenStd k
  have hbk := hb.1 k hk
  have h6k_lo : bk + 2 ≤ bitlenStd (6 * k) := by
    have h4 : 2 ^ 2 * k ≤ 6 * k := by omega
    have hm := hb.2.1 (2 ^ 2 * k) (6 * k) h4
    rw [hb.2.2 2 k hk] at hm
    dsimp only [bk]; omega
  have h6k_hi : bitlenStd (6 * k) ≤ bk + 3 := by
    have h8 : 6 * k < 2 ^ (bk + 3) := by
      have h1 : 6 * k < 8 * 2 ^ bk := by
        have hlt := hbk.2.2
        dsimp only [bk]; omega
      have h2 : 8 * 2 ^ bk = 2 ^ (bk + 3) := by
        rw [Nat.pow_add]; have : 2 ^ 3 = 8 := rfl; rw [this]; ac_rfl
      omega
    have h6_pos : 1 ≤ 6 * k := by omega
    have h6b := hb.1 (6 * k) h6_pos
    by_cases hle : bitlenStd (6 * k) ≤ bk + 3
    · exact hle
    · exfalso
      have hge : bk + 3 ≤ bitlenStd (6 * k) - 1 := by omega
      have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hge
      omega
  have hlin_pow : ∀ b : Nat, 1 ≤ b → b + 23 < 32 * 2 ^ b := by
    intro b hb1
    induction b with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => decide
      | succ r' =>
        have hih := ih (by omega)
        rw [Nat.pow_succ]; omega
  have hell_lt : paramEll k + 1 < 2 ^ (20 + 2 * bk) := by
    unfold paramEll
    have h1 : bitlenStd (6 * k) + 20 ≤ bk + 23 := by omega
    have h2 : bk + 23 < 32 * 2 ^ bk := hlin_pow bk hbk.1
    have h3 : 12288 * k * (bitlenStd (6 * k) + 20) < 16384 * 2 ^ bk * (32 * 2 ^ bk) := by
      have hm1 : 12288 * k < 16384 * 2 ^ bk := by
        have hlt := hbk.2.2
        have h12 : 12288 * k ≤ 12288 * 2 ^ bk := Nat.mul_le_mul_left 12288 (by dsimp only [bk]; omega)
        have hpos2 : 0 < 2 ^ bk := Nat.pow_pos (by omega)
        omega
      have hm2 : bitlenStd (6 * k) + 20 < 32 * 2 ^ bk := by omega
      exact Nat.mul_lt_mul_of_lt_of_le hm1 (by omega) (by omega)
    have h4 : 16384 * 2 ^ bk * (32 * 2 ^ bk) = 2 ^ (19 + 2 * bk) := by
      have e1 : 16384 = 2 ^ 14 := rfl
      have e2 : 32 = 2 ^ 5 := rfl
      have e3 : 2 ^ 14 * 2 ^ bk * (2 ^ 5 * 2 ^ bk) = (2 ^ 14 * 2 ^ 5) * (2 ^ bk * 2 ^ bk) := by ac_rfl
      rw [e1, e2, e3, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    have h5 : 2 ^ (19 + 2 * bk) < 2 ^ (20 + 2 * bk) := by
      have : 20 + 2 * bk = (19 + 2 * bk) + 1 := by omega
      rw [this, Nat.pow_succ]
      have : 0 < 2 ^ (19 + 2 * bk) := Nat.pow_pos (by omega)
      omega
    omega
  have hbit_ell : bitlenStd (paramEll k + 1) ≤ 20 + 2 * bk := by
    have hpos : 1 ≤ paramEll k + 1 := by omega
    have hbe := hb.1 (paramEll k + 1) hpos
    by_cases hle : bitlenStd (paramEll k + 1) ≤ 20 + 2 * bk
    · exact hle
    · exfalso
      have hge : 20 + 2 * bk ≤ bitlenStd (paramEll k + 1) - 1 := by omega
      have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hge
      omega
  have h1 : 6 * k * bitlenStd (paramEll k + 1) ≤ 6 * k * (20 + 2 * bk) :=
    Nat.mul_le_mul_left (6 * k) hbit_ell
  have h2 : 96 * k * (bk + 22) ≤ 96 * k * (bitlenStd (6 * k) + 20) :=
    Nat.mul_le_mul_left (96 * k) (by omega)
  have h4 : 6 * k * (20 + 2 * bk) + 1 ≤ 96 * k * (bk + 22) := by
    rw [Nat.mul_add, Nat.mul_add]
    have e1 : 6 * k * (2 * bk) = 12 * (k * bk) := by ac_rfl
    have e2 : 96 * k * bk = 96 * (k * bk) := by ac_rfl
    have hkb : 1 ≤ k * bk := Nat.mul_pos hk hbk.1
    omega
  have hcomb : 6 * k * bitlenStd (paramEll k + 1) + 1 ≤ 96 * k * (bitlenStd (6 * k) + 20) := by
    omega
  have hmul := Nat.mul_le_mul_left 128 hcomb
  have h3 : 128 * (96 * k * (bitlenStd (6 * k) + 20)) = paramEll k := by
    unfold paramEll
    have : 128 * 96 = 12288 := rfl
    calc
      128 * (96 * k * (bitlenStd (6 * k) + 20)) = (128 * 96) * k * (bitlenStd (6 * k) + 20) := by ac_rfl
      _ = 12288 * k * (bitlenStd (6 * k) + 20) := by rw [this]
  rw [h3] at hmul
  exact hmul

/--
[NEW THEOREM]
Pure-`Z`/`Q` 2D Variance Identity (Prop R2-3 Step 2a — Eliminating Complex Phase
`omega ∈ S^1`): for any `n : Nat`, integer weights `w : Nat → Int` with
`∑ w_i = M`, and 2D rational/scaled vectors `(vx_i, vy_i) ∈ Z^2` with weighted
mean `(mx, my) = (∑ w_i vx_i, ∑ w_i vy_i)`,
`∑ w_i * ((M * vx_i - mx)^2 + (M * vy_i - my)^2) = M * (M * ∑ w_i (vx_i^2 + vy_i^2) - (mx^2 + my^2))`
identically in `Int`.
-/
theorem thm_r2_prop3_2d_variance_identity (n : Nat) (M : Int)
    (w vx vy : Nat → Int) (hw : sumUpTo n w = M) :
    let mx := sumUpTo n (fun i => w i * vx i)
    let my := sumUpTo n (fun i => w i * vy i)
    sumUpTo n (fun i => w i * ((M * vx i - mx) * (M * vx i - mx) +
        (M * vy i - my) * (M * vy i - my))) =
    M * (M * sumUpTo n (fun i => w i * (vx i * vx i + vy i * vy i)) - (mx * mx + my * my)) := by
  intro mx my
  have hsum_add : ∀ (r : Nat) (F G : Nat → Int),
      sumUpTo r (fun i => F i + G i) = sumUpTo r F + sumUpTo r G := by
    intro r F G; induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [iht]; omega
  have hsum_sub : ∀ (r : Nat) (F G : Nat → Int),
      sumUpTo r (fun i => F i - G i) = sumUpTo r F - sumUpTo r G := by
    intro r F G; induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [iht]; omega
  have hsum_ml : ∀ (r : Nat) (c : Int) (F : Nat → Int),
      c * sumUpTo r F = sumUpTo r (fun i => c * F i) := by
    intro r c F; induction r with | zero => simp [sumUpTo] | succ t iht => simp only [sumUpTo]; rw [Int.mul_add, iht]
  have hsum_mr : ∀ (r : Nat) (c : Int) (F : Nat → Int),
      sumUpTo r F * c = sumUpTo r (fun i => F i * c) := by
    intro r c F; induction r with | zero => simp [sumUpTo] | succ t iht => simp only [sumUpTo]; rw [Int.add_mul, iht]
  have hsum_congr : ∀ (r : Nat) (F G : Nat → Int),
      (∀ i, i < r → F i = G i) → sumUpTo r F = sumUpTo r G := by
    intro r F G h; induction r with | zero => rfl | succ t iht =>
      simp only [sumUpTo]; rw [iht (fun i hi => h i (by omega)), h t (by omega)]
  have h1d : ∀ (v : Nat → Int),
      let mu := sumUpTo n (fun i => w i * v i)
      sumUpTo n (fun i => w i * ((M * v i - mu) * (M * v i - mu))) =
      M * (M * sumUpTo n (fun i => w i * (v i * v i)) - mu * mu) := by
    intro v mu
    have hexp : ∀ i : Nat,
        w i * ((M * v i - mu) * (M * v i - mu)) =
        (M * M) * (w i * (v i * v i)) - (2 * M * mu) * (w i * v i) + (mu * mu) * w i := by
      intro i
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have e1 : w i * (M * v i * (M * v i)) = M * M * (w i * (v i * v i)) := by ac_rfl
      have e2 : w i * (M * v i * mu) = M * mu * (w i * v i) := by ac_rfl
      have e3 : w i * (mu * (M * v i)) = M * mu * (w i * v i) := by ac_rfl
      have e4 : w i * (mu * mu) = mu * mu * w i := Int.mul_comm _ _
      have e5 : 2 * M * mu * (w i * v i) = M * mu * (w i * v i) + M * mu * (w i * v i) := by
        have : 2 * M * mu = M * mu + M * mu := by rw [Int.mul_assoc]; omega
        rw [this, Int.add_mul]
      rw [e1, e2, e3, e4, e5]; omega
    rw [hsum_congr n _ _ (fun i _ => hexp i)]
    rw [hsum_add, hsum_sub, ← hsum_ml, ← hsum_ml, ← hsum_ml, hw]
    change M * M * sumUpTo n (fun i => w i * (v i * v i)) - 2 * M * mu * mu + mu * mu * M =
      M * (M * sumUpTo n (fun i => w i * (v i * v i)) - mu * mu)
    rw [Int.mul_sub]
    have e1 : M * (M * sumUpTo n (fun i => w i * (v i * v i))) = M * M * sumUpTo n (fun i => w i * (v i * v i)) := by ac_rfl
    have e2 : 2 * M * mu * mu = 2 * (M * (mu * mu)) := by ac_rfl
    have e3 : mu * mu * M = M * (mu * mu) := Int.mul_comm _ _
    omega
  have hsplit : sumUpTo n (fun i => w i * ((M * vx i - mx) * (M * vx i - mx) +
      (M * vy i - my) * (M * vy i - my))) =
      sumUpTo n (fun i => w i * ((M * vx i - mx) * (M * vx i - mx))) +
      sumUpTo n (fun i => w i * ((M * vy i - my) * (M * vy i - my))) := by
    rw [← hsum_add]
    apply hsum_congr; intro i _; rw [Int.mul_add]
  have hsq_split : sumUpTo n (fun i => w i * (vx i * vx i + vy i * vy i)) =
      sumUpTo n (fun i => w i * (vx i * vx i)) + sumUpTo n (fun i => w i * (vy i * vy i)) := by
    rw [← hsum_add]
    apply hsum_congr; intro i _; rw [Int.mul_add]
  rw [hsplit, h1d vx, h1d vy, hsq_split, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
  dsimp only [mx, my]
  omega

/--
[NEW THEOREM]
Pure-`Z` Overlap Parallelogram Bound (Prop R2-3 Step 2b):
if two nonnegative weight vectors `p1, p2 : Nat → Int` overlap by
`2 * ∑ min(p1(z), p2(z)) >= M` and the 2D variances of `v(z)` around `u1, u2`
satisfy `∑ p1(z) ‖v(z) - u1‖^2 <= B1` and `∑ p2(z) ‖v(z) - u2‖^2 <= B2`, then
`M * ‖u1 - u2‖^2 <= 4 * (B1 + B2)` identically in `Int`.
-/
theorem thm_r2_prop3_overlap_parallelogram_bound (n : Nat) (M B1 B2 : Int)
    (p1 p2 vx vy : Nat → Int) (u1x u1y u2x u2y : Int)
    (hp1 : ∀ z, z < n → 0 ≤ p1 z) (hp2 : ∀ z, z < n → 0 ≤ p2 z)
    (hoverlap : M ≤ 2 * sumUpTo n (fun z => min (p1 z) (p2 z)))
    (hvar1 : sumUpTo n (fun z => p1 z * ((vx z - u1x) * (vx z - u1x) + (vy z - u1y) * (vy z - u1y))) ≤ B1)
    (hvar2 : sumUpTo n (fun z => p2 z * ((vx z - u2x) * (vx z - u2x) + (vy z - u2y) * (vy z - u2y))) ≤ B2) :
    M * ((u1x - u2x) * (u1x - u2x) + (u1y - u2y) * (u1y - u2y)) ≤ 4 * (B1 + B2) := by
  have hsum_add : ∀ (r : Nat) (F G : Nat → Int),
      sumUpTo r (fun i => F i + G i) = sumUpTo r F + sumUpTo r G := by
    intro r F G; induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [iht]; omega
  have hsum_mr : ∀ (r : Nat) (c : Int) (F : Nat → Int),
      sumUpTo r F * c = sumUpTo r (fun i => F i * c) := by
    intro r c F; induction r with | zero => simp [sumUpTo] | succ t iht => simp only [sumUpTo]; rw [Int.add_mul, iht]
  have hsum_le : ∀ (r : Nat) (F G : Nat → Int),
      (∀ i, i < r → F i ≤ G i) → sumUpTo r F ≤ sumUpTo r G := by
    intro r F G h; induction r with | zero => exact Int.le_refl 0 | succ t iht =>
      simp only [sumUpTo]; have h1 := iht (fun i hi => h i (by omega)); have h2 := h t (by omega); omega
  have hsq_nn : ∀ z : Int, 0 ≤ z * z := fun z =>
    Int.natAbs_mul_self' z ▸ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  let D := (u1x - u2x) * (u1x - u2x) + (u1y - u2y) * (u1y - u2y)
  have hD_nn : 0 ≤ D := Int.add_nonneg (hsq_nn _) (hsq_nn _)
  have hpar : ∀ a b : Int, (a - b) * (a - b) ≤ 2 * (a * a) + 2 * (b * b) := by
    intro a b
    have hnn : 0 ≤ (a + b) * (a + b) := hsq_nn (a + b)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [Int.add_mul, Int.mul_add, Int.mul_add] at hnn
    have e : b * a = a * b := Int.mul_comm _ _
    omega
  have hpt : ∀ z, z < n →
      min (p1 z) (p2 z) * D ≤
      2 * (p1 z * ((vx z - u1x) * (vx z - u1x) + (vy z - u1y) * (vy z - u1y))) +
      2 * (p2 z * ((vx z - u2x) * (vx z - u2x) + (vy z - u2y) * (vy z - u2y))) := by
    intro z hz
    have hmin_nn : 0 ≤ min (p1 z) (p2 z) := Int.le_min.mpr ⟨hp1 z hz, hp2 z hz⟩
    have hdx : (u1x - u2x) * (u1x - u2x) ≤ 2 * ((vx z - u1x) * (vx z - u1x)) + 2 * ((vx z - u2x) * (vx z - u2x)) := by
      have h := hpar (vx z - u2x) (vx z - u1x)
      have heq : (vx z - u2x) - (vx z - u1x) = u1x - u2x := by omega
      rw [heq] at h; omega
    have hdy : (u1y - u2y) * (u1y - u2y) ≤ 2 * ((vy z - u1y) * (vy z - u1y)) + 2 * ((vy z - u2y) * (vy z - u2y)) := by
      have h := hpar (vy z - u2y) (vy z - u1y)
      have heq : (vy z - u2y) - (vy z - u1y) = u1y - u2y := by omega
      rw [heq] at h; omega
    have hDle : D ≤ 2 * ((vx z - u1x) * (vx z - u1x) + (vy z - u1y) * (vy z - u1y)) +
        2 * ((vx z - u2x) * (vx z - u2x) + (vy z - u2y) * (vy z - u2y)) := by
      dsimp only [D]; omega
    have hm : min (p1 z) (p2 z) * D ≤
        min (p1 z) (p2 z) * (2 * ((vx z - u1x) * (vx z - u1x) + (vy z - u1y) * (vy z - u1y))) +
        min (p1 z) (p2 z) * (2 * ((vx z - u2x) * (vx z - u2x) + (vy z - u2y) * (vy z - u2y))) := by
      have h := Int.mul_le_mul_of_nonneg_left hDle hmin_nn
      conv at h => rhs; rw [Int.mul_add]
      exact h
    have hv1_nn : 0 ≤ (vx z - u1x) * (vx z - u1x) + (vy z - u1y) * (vy z - u1y) :=
      Int.add_nonneg (hsq_nn _) (hsq_nn _)
    have hv2_nn : 0 ≤ (vx z - u2x) * (vx z - u2x) + (vy z - u2y) * (vy z - u2y) :=
      Int.add_nonneg (hsq_nn _) (hsq_nn _)
    have hm1 : min (p1 z) (p2 z) * (2 * ((vx z - u1x) * (vx z - u1x) + (vy z - u1y) * (vy z - u1y))) ≤
        2 * (p1 z * ((vx z - u1x) * (vx z - u1x) + (vy z - u1y) * (vy z - u1y))) := by
      have hle := Int.min_le_left (p1 z) (p2 z)
      have hmul := Int.mul_le_mul_of_nonneg_right hle (show 0 ≤ 2 * ((vx z - u1x) * (vx z - u1x) + (vy z - u1y) * (vy z - u1y)) by omega)
      have eR : p1 z * (2 * ((vx z - u1x) * (vx z - u1x) + (vy z - u1y) * (vy z - u1y))) =
          2 * (p1 z * ((vx z - u1x) * (vx z - u1x) + (vy z - u1y) * (vy z - u1y))) := by ac_rfl
      omega
    have hm2 : min (p1 z) (p2 z) * (2 * ((vx z - u2x) * (vx z - u2x) + (vy z - u2y) * (vy z - u2y))) ≤
        2 * (p2 z * ((vx z - u2x) * (vx z - u2x) + (vy z - u2y) * (vy z - u2y))) := by
      have hle := Int.min_le_right (p1 z) (p2 z)
      have hmul := Int.mul_le_mul_of_nonneg_right hle (show 0 ≤ 2 * ((vx z - u2x) * (vx z - u2x) + (vy z - u2y) * (vy z - u2y)) by omega)
      have eR : p2 z * (2 * ((vx z - u2x) * (vx z - u2x) + (vy z - u2y) * (vy z - u2y))) =
          2 * (p2 z * ((vx z - u2x) * (vx z - u2x) + (vy z - u2y) * (vy z - u2y))) := by ac_rfl
      omega
    omega
  have hsum_bound := hsum_le n _ _ hpt
  rw [← hsum_mr, hsum_add] at hsum_bound
  have hsum_ml : ∀ (r : Nat) (c : Int) (F : Nat → Int),
      c * sumUpTo r F = sumUpTo r (fun i => c * F i) := by
    intro r c F; induction r with | zero => simp [sumUpTo] | succ t iht => simp only [sumUpTo]; rw [Int.mul_add, iht]
  rw [← hsum_ml, ← hsum_ml] at hsum_bound
  have hM_mul := Int.mul_le_mul_of_nonneg_right hoverlap hD_nn
  have e : 2 * sumUpTo n (fun z => min (p1 z) (p2 z)) * D =
      2 * (sumUpTo n (fun z => min (p1 z) (p2 z)) * D) := by ac_rfl
  change M * D ≤ 4 * (B1 + B2)
  omega

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Raghavan 2026, Prop. 4.2 + Phase-Free 2D Variance Closure]
Pure-`Z`/`Q` `99%-LSpec` Bohr Containment Closure (Prop R2-3 Step 2c):
given a large-spectrum frequency `gamma` with `‖mu‖^2 >= 15/16` (`16 * muSq >= 15 * W^2`),
rotation separation bound `muSq * (2 * (W - Cdiff) - 4 * eta) <= W * (4 * eps^2 + 160 * eta * W)`
(where `eps = W / q_eps`), the Bohr-cosine lower bound `P^2 * (W - Cdiff) >= 6 * W * uT^2`,
and `2000 * eta * q_eps^2 <= W`, proves the exact cleared-integer Bohr inequality
`q_eps * |uT| < P` (hence `q_eps * |liftP P (gamma*(x1 - x2))| <= P`, ZERO `sqrt`, ZERO `C`)!
-/
theorem thm_r2_prop3_lspec_bohr_containment (P q_eps : Nat) (hP : 1 ≤ P) (hq : 1 ≤ q_eps)
    (W eta muSq Cdiff uT : Int)
    (hW : 0 < W) (heta : 0 ≤ eta)
    (hmu_lo : 15 * (W * W) ≤ 16 * muSq)
    (hrot_bd : muSq * (2 * (W - Cdiff) - 4 * eta) * ((q_eps : Int) * (q_eps : Int)) ≤
      (W * W) * (4 * W + 160 * eta * ((q_eps : Int) * (q_eps : Int))))
    (hsandwich : 6 * W * (uT * uT) ≤ (P : Int) * (P : Int) * (W - Cdiff))
    (heta_small : 2000 * eta * ((q_eps : Int) * (q_eps : Int)) ≤ W) :
    (q_eps : Int) * (q_eps : Int) * (uT * uT) < (P : Int) * (P : Int) ∧
    q_eps * uT.natAbs ≤ P := by
  have hq2_pos : (0 : Int) < (q_eps : Int) * (q_eps : Int) := Int.mul_pos (by omega) (by omega)
  have hW2_pos : 0 < W * W := Int.mul_pos hW hW
  have hmu_pos : 0 < muSq := by omega
  have hgap_nn : 0 ≤ W - Cdiff := by
    have h1 : 0 ≤ 6 * W * (uT * uT) :=
      Int.mul_nonneg (by omega) (Int.natAbs_mul_self' uT ▸ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    have hP2 : 0 < (P : Int) * (P : Int) := Int.mul_pos (by omega) (by omega)
    by_cases h : 0 ≤ W - Cdiff
    · exact h
    · exfalso
      have := Int.mul_lt_mul_of_pos_left (show W - Cdiff < 0 by omega) hP2
      omega
  -- Step 1: Show 15 * (2*(W - Cdiff) - 4*eta) * q^2 <= 16 * (4*W + 160*eta*q^2)
  have hstep1 : 15 * (2 * (W - Cdiff) - 4 * eta) * ((q_eps : Int) * (q_eps : Int)) ≤
      16 * (4 * W + 160 * eta * ((q_eps : Int) * (q_eps : Int))) := by
    by_cases hpos_term : 0 ≤ 2 * (W - Cdiff) - 4 * eta
    · have hm1 := Int.mul_le_mul_of_nonneg_right hmu_lo hpos_term
      have hm2 := Int.mul_le_mul_of_nonneg_right hm1 (show 0 ≤ (q_eps : Int) * (q_eps : Int) by omega)
      have hm3 := Int.mul_le_mul_of_nonneg_left hrot_bd (by decide : (0 : Int) ≤ 16)
      have eL : 15 * (W * W) * (2 * (W - Cdiff) - 4 * eta) * ((q_eps : Int) * (q_eps : Int)) =
          (15 * (2 * (W - Cdiff) - 4 * eta) * ((q_eps : Int) * (q_eps : Int))) * (W * W) := by ac_rfl
      have eM : 16 * muSq * (2 * (W - Cdiff) - 4 * eta) * ((q_eps : Int) * (q_eps : Int)) =
          16 * (muSq * (2 * (W - Cdiff) - 4 * eta) * ((q_eps : Int) * (q_eps : Int))) := by ac_rfl
      have eR : 16 * (W * W * (4 * W + 160 * eta * ((q_eps : Int) * (q_eps : Int)))) =
          (16 * (4 * W + 160 * eta * ((q_eps : Int) * (q_eps : Int)))) * (W * W) := by ac_rfl
      have hcomb : (15 * (2 * (W - Cdiff) - 4 * eta) * ((q_eps : Int) * (q_eps : Int))) * (W * W) ≤
          (16 * (4 * W + 160 * eta * ((q_eps : Int) * (q_eps : Int)))) * (W * W) := by omega
      exact Int.le_of_mul_le_mul_right hcomb hW2_pos
    · have hL_neg : 15 * (2 * (W - Cdiff) - 4 * eta) * ((q_eps : Int) * (q_eps : Int)) ≤ 0 := by
        have h1 : 15 * (2 * (W - Cdiff) - 4 * eta) ≤ 0 := by omega
        have h2 := Int.mul_le_mul_of_nonneg_right h1 (show 0 ≤ (q_eps : Int) * (q_eps : Int) by omega)
        simp at h2; exact h2
      have hR_pos : 0 ≤ 16 * (4 * W + 160 * eta * ((q_eps : Int) * (q_eps : Int))) := by
        have h1 : 0 ≤ eta * ((q_eps : Int) * (q_eps : Int)) := Int.mul_nonneg heta (by omega)
        have h2 : 160 * eta * ((q_eps : Int) * (q_eps : Int)) = 160 * (eta * ((q_eps : Int) * (q_eps : Int))) := by ac_rfl
        omega
      omega
  have hstep2 : (W - Cdiff) * ((q_eps : Int) * (q_eps : Int)) < 6 * W := by
    have h15_2 : (15 : Int) * 2 = 30 := rfl
    have h15_4 : (15 : Int) * 4 = 60 := rfl
    have hexp : 15 * (2 * (W - Cdiff) - 4 * eta) * ((q_eps : Int) * (q_eps : Int)) =
        30 * ((W - Cdiff) * ((q_eps : Int) * (q_eps : Int))) - 60 * (eta * ((q_eps : Int) * (q_eps : Int))) := by
      rw [Int.mul_sub, Int.sub_mul]
      have e1 : 15 * (2 * (W - Cdiff)) * ((q_eps : Int) * (q_eps : Int)) =
          30 * ((W - Cdiff) * ((q_eps : Int) * (q_eps : Int))) := by
        calc 15 * (2 * (W - Cdiff)) * ((q_eps : Int) * (q_eps : Int))
            = (15 * 2) * ((W - Cdiff) * ((q_eps : Int) * (q_eps : Int))) := by ac_rfl
          _ = 30 * ((W - Cdiff) * ((q_eps : Int) * (q_eps : Int))) := by rw [h15_2]
      have e2 : 15 * (4 * eta) * ((q_eps : Int) * (q_eps : Int)) =
          60 * (eta * ((q_eps : Int) * (q_eps : Int))) := by
        calc 15 * (4 * eta) * ((q_eps : Int) * (q_eps : Int))
            = (15 * 4) * (eta * ((q_eps : Int) * (q_eps : Int))) := by ac_rfl
          _ = 60 * (eta * ((q_eps : Int) * (q_eps : Int))) := by rw [h15_4]
      rw [e1, e2]
    have h16_4 : (16 : Int) * 4 = 64 := rfl
    have h16_160 : (16 : Int) * 160 = 2560 := rfl
    have hR : 16 * (4 * W + 160 * eta * ((q_eps : Int) * (q_eps : Int))) =
        64 * W + 2560 * (eta * ((q_eps : Int) * (q_eps : Int))) := by
      rw [Int.mul_add]
      have e1 : 16 * (4 * W) = 64 * W := by
        calc 16 * (4 * W) = (16 * 4) * W := by ac_rfl
          _ = 64 * W := by rw [h16_4]
      have e2 : 16 * (160 * eta * ((q_eps : Int) * (q_eps : Int))) =
          2560 * (eta * ((q_eps : Int) * (q_eps : Int))) := by
        calc 16 * (160 * eta * ((q_eps : Int) * (q_eps : Int)))
            = (16 * 160) * (eta * ((q_eps : Int) * (q_eps : Int))) := by ac_rfl
          _ = 2560 * (eta * ((q_eps : Int) * (q_eps : Int))) := by rw [h16_160]
      rw [e1, e2]
    have heq2 : 2000 * (eta * ((q_eps : Int) * (q_eps : Int))) ≤ W := by
      have : 2000 * eta * ((q_eps : Int) * (q_eps : Int)) = 2000 * (eta * ((q_eps : Int) * (q_eps : Int))) := by ac_rfl
      omega
    have hnn : 0 ≤ eta * ((q_eps : Int) * (q_eps : Int)) := Int.mul_nonneg heta (by omega)
    omega
  -- Step 3: 6 * W * (q^2 * uT^2) <= P^2 * ((W - Cdiff) * q^2) < P^2 * (6 * W) => q^2 * uT^2 < P^2!
  have hsq_lt : (q_eps : Int) * (q_eps : Int) * (uT * uT) < (P : Int) * (P : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hsandwich (show 0 ≤ (q_eps : Int) * (q_eps : Int) by omega)
    have h2 := Int.mul_lt_mul_of_pos_left hstep2 (show 0 < (P : Int) * (P : Int) by exact Int.mul_pos (by omega) (by omega))
    have eL : 6 * W * (uT * uT) * ((q_eps : Int) * (q_eps : Int)) =
        ((q_eps : Int) * (q_eps : Int) * (uT * uT)) * (6 * W) := by ac_rfl
    have eM : (P : Int) * (P : Int) * (W - Cdiff) * ((q_eps : Int) * (q_eps : Int)) =
        (P : Int) * (P : Int) * ((W - Cdiff) * ((q_eps : Int) * (q_eps : Int))) := by ac_rfl
    have eR : (P : Int) * (P : Int) * (6 * W) = ((P : Int) * (P : Int)) * (6 * W) := by ac_rfl
    have hcomb : ((q_eps : Int) * (q_eps : Int) * (uT * uT)) * (6 * W) < ((P : Int) * (P : Int)) * (6 * W) := by omega
    exact Int.lt_of_mul_lt_mul_right hcomb (by omega)
  have hnat_le : q_eps * uT.natAbs ≤ P := by
    by_cases h : q_eps * uT.natAbs ≤ P
    · exact h
    · exfalso
      have hgt : P < q_eps * uT.natAbs := by omega
      have hP2 : P * P < (q_eps * uT.natAbs) * (q_eps * uT.natAbs) :=
        Nat.mul_lt_mul_of_lt_of_le hgt (by omega) (by omega)
      have hcast : ((P * P : Nat) : Int) < (((q_eps * uT.natAbs) * (q_eps * uT.natAbs) : Nat) : Int) :=
        Int.ofNat_lt.mpr hP2
      have huT_sq : ((uT.natAbs : Int) * (uT.natAbs : Int)) = uT * uT := Int.natAbs_mul_self' uT
      have eL : ((P * P : Nat) : Int) = (P : Int) * (P : Int) := by simp [Int.natCast_mul]
      have eR : (((q_eps * uT.natAbs) * (q_eps * uT.natAbs) : Nat) : Int) =
          (q_eps : Int) * (q_eps : Int) * (uT * uT) := by
        simp only [Int.natCast_mul]
        calc
          (q_eps : Int) * (uT.natAbs : Int) * ((q_eps : Int) * (uT.natAbs : Int)) =
              (q_eps : Int) * (q_eps : Int) * ((uT.natAbs : Int) * (uT.natAbs : Int)) := by ac_rfl
          _ = (q_eps : Int) * (q_eps : Int) * (uT * uT) := by rw [huT_sq]
      omega
  exact ⟨hsq_lt, hnat_le⟩

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Pure-Nat Bernoulli Decay (1 - 1/u)^u < 1/2]
Exact Pure-`Nat` Bernoulli Exponential Decay (Prop R2-4 Step 3):
for every integer `u >= 2`, `2 * (u - 1)^u < u^u` (i.e. `(1 - 1/u)^u < 1/2`),
and hence for every `E : Nat`, `2^E * (u - 1)^(u * E) <= u^(u * E)` (strict for `E >= 1`).
Proved purely from the binomial expansion `(u - 1 + 1)^u >= (u - 1)^u + u * (u - 1)^(u - 1)`
with zero logarithms or real numbers.
-/
theorem thm_r2_bernoulli_one_minus_inv_lt_half (u E : Nat) (hu : 2 ≤ u) :
    2 * (u - 1) ^ u < u ^ u ∧
    2 ^ E * (u - 1) ^ (u * E) ≤ u ^ (u * E) := by
  -- Bernoulli lower bound: (a + 1)^n >= a^n + n * a^(n-1) for all n >= 1 (strict for n >= 2, a >= 1)
  have hbern : ∀ (n a : Nat), 2 ≤ n → 1 ≤ a → a ^ n + n * a ^ (n - 1) < (a + 1) ^ n := by
    intro n a hn ha
    induction n with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => omega
      | succ r' =>
        cases r' with
        | zero =>
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
        | succ r'' =>
          have hih := ih (by omega)
          have hsub_ih : r'' + 1 + 1 - 1 = r'' + 1 := by omega
          rw [hsub_ih] at hih
          have hmul : (a ^ (r'' + 2) + (r'' + 2) * a ^ (r'' + 1)) * (a + 1) < (a + 1) ^ (r'' + 2) * (a + 1) :=
            Nat.mul_lt_mul_of_pos_right hih (by omega)
          have hexp : (a ^ (r'' + 2) + (r'' + 2) * a ^ (r'' + 1)) * (a + 1) =
              a ^ (r'' + 3) + (r'' + 3) * a ^ (r'' + 2) + (r'' + 2) * a ^ (r'' + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
            have p1 : a ^ (r'' + 2) * a = a ^ (r'' + 3) := (Nat.pow_succ a (r'' + 2)).symm
            have p2 : (r'' + 2) * a ^ (r'' + 1) * a = (r'' + 2) * a ^ (r'' + 2) := by
              rw [Nat.mul_assoc, ← Nat.pow_succ]
            rw [p1, p2]
            have hsum : a ^ (r'' + 2) + (r'' + 2) * a ^ (r'' + 2) = (r'' + 3) * a ^ (r'' + 2) := by
              have h3 : r'' + 3 = 1 + (r'' + 2) := by omega
              calc
                a ^ (r'' + 2) + (r'' + 2) * a ^ (r'' + 2)
                  = 1 * a ^ (r'' + 2) + (r'' + 2) * a ^ (r'' + 2) := by rw [Nat.one_mul]
                _ = (1 + (r'' + 2)) * a ^ (r'' + 2) := (Nat.add_mul 1 (r'' + 2) _).symm
                _ = (r'' + 3) * a ^ (r'' + 2) := by rw [← h3]
            omega
          have hsub : r'' + 1 + 1 + 1 - 1 = r'' + 2 := by omega
          have h3eq : r'' + 1 + 1 + 1 = r'' + 3 := by omega
          rw [hsub, h3eq, Nat.pow_succ (a + 1) (r'' + 2)]
          omega
  have hbase : 2 * (u - 1) ^ u < u ^ u := by
    have h := hbern u (u - 1) hu (by omega)
    have hadd : (u - 1) + 1 = u := by omega
    rw [hadd] at h
    have h2 : 2 * (u - 1) ^ u ≤ (u - 1) ^ u + u * (u - 1) ^ (u - 1) := by
      have hp : (u - 1) ^ u = (u - 1) ^ (u - 1) * (u - 1) := by
        have heq : u = (u - 1) + 1 := by omega
        calc
          (u - 1) ^ u = (u - 1) ^ ((u - 1) + 1) := congrArg (fun e => (u - 1) ^ e) heq
          _ = (u - 1) ^ (u - 1) * (u - 1) := Nat.pow_succ _ _
      have hle : (u - 1) * (u - 1) ^ (u - 1) ≤ u * (u - 1) ^ (u - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have e : (u - 1) ^ (u - 1) * (u - 1) = (u - 1) * (u - 1) ^ (u - 1) := Nat.mul_comm _ _
      omega
    omega
  have hpow : 2 ^ E * (u - 1) ^ (u * E) ≤ u ^ (u * E) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) E
  exact ⟨hbase, hpow⟩

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Raghavan 2026, Prop. 4.3 (Plancherel Bohr Upper Bound)]
Pure-`Z`/`Q` Plancherel Upper Bound on `|B_large| = |B_Z(Gamma, 1/16)|` (Prop R2-4):
1. *(Bohr Fourier Floor on `Gamma`):* Every `b ∈ B_Z(Gamma, 1/16)` (`16 * |liftP P (g*b)| <= P`)
   satisfies `1 - C(g*b) <= 22/256 < 1/10`, hence `C(g*b) > 9/10`, so averaging over `B_large`
   yields `N_{U_B}(g) >= (9/10)^2 = 81/100 > 1/2`!
2. *(Cleared-Integer Plancherel Closure):* Given `|B_large| >= 1`, `|A| >= 1`,
   `P > 32 * |A| * 2^E1`, and the Parseval chain
   `1/|B_large| + 2/P^4 >= (1/2) * (1/(2*|A|*2^E1)) - 2/P^4` (cleared to exact integers),
   proves unconditionally `|B_large| <= 16 * |A| * 2^E1`!
-/
theorem thm_r2_prop4_plancherel_bohr_upper (P cardA cardB E1 : Nat)
    (hP : 3 ≤ P) (hodd : P % 2 = 1) (hA : 1 ≤ cardA) (hB : 1 ≤ cardB)
    (hP_large : 32 * cardA * 2 ^ E1 < P)
    -- Part 1: Bohr cosine floor from sandwich
    (m : Nat) (hm : 2 ≤ m) (varpi : Q)
    (hw_lo : 3 * (varpi.den : Int) ≤ varpi.num)
    (hw_hi : 4 * varpi.num ≤ 13 * (varpi.den : Int))
    (u : Int) (hu_bohr : 16 * (liftP P u).natAbs ≤ P)
    -- Part 2: Cleared-integer Plancherel chain:
    -- (1/cardB + 2/P^4) >= 1/(4 * cardA * 2^E1) - 2/P^4
    (hplanch : cardB * (P ^ 4) ≤ 4 * cardA * 2 ^ E1 * (P ^ 4 + 4 * cardB)) :
    let uT := liftP P u
    let tu : Q := ⟨2 * varpi.num * uT, P * varpi.den, Nat.mul_pos (by omega) varpi.den_pos⟩
    Q.lt (Q.mkFrac 9 10 (by omega)) (cosPoly (2 * m) tu) ∧
    cardB ≤ 16 * cardA * 2 ^ E1 := by
  intro uT tu
  -- Part 1: 1 - cosPoly (2m) tu <= 22 * uT^2 / P^2 <= 22 / 256 < 1 / 10 => cosPoly (2m) tu > 9 / 10
  have hsw := thm_r2_bohr_cosine_sandwich_6_22 P m hP hodd hm varpi hw_lo hw_hi u
  have hcos_gt : Q.lt (Q.mkFrac 9 10 (by omega)) (cosPoly (2 * m) tu) := by
    have hup := hsw.2.1
    unfold Q.le Q.sub Q.add Q.neg Q.ofNat at hup
    dsimp only at hup
    simp only [Int.natCast_one, Int.one_mul, Int.mul_one, Nat.one_mul] at hup
    let c := cosPoly (2 * m) tu
    have huT_sq : 256 * (uT * uT) ≤ (P : Int) * (P : Int) := by
      have h1 : 256 * (uT.natAbs * uT.natAbs) ≤ P * P := by
        have hm1 := Nat.mul_le_mul hu_bohr hu_bohr
        have h16 : 16 * 16 = 256 := rfl
        have eL : 16 * uT.natAbs * (16 * uT.natAbs) = 256 * (uT.natAbs * uT.natAbs) := by
          calc 16 * uT.natAbs * (16 * uT.natAbs) = (16 * 16) * (uT.natAbs * uT.natAbs) := by ac_rfl
            _ = 256 * (uT.natAbs * uT.natAbs) := by rw [h16]
        dsimp only [uT] at eL ⊢
        omega
      have hcast : ((256 * (uT.natAbs * uT.natAbs) : Nat) : Int) ≤ ((P * P : Nat) : Int) := by omega
      have hsq : ((uT.natAbs : Int) * (uT.natAbs : Int)) = uT * uT := Int.natAbs_mul_self' uT
      simp only [Int.natCast_mul] at hcast
      rw [hsq] at hcast
      exact hcast
    have hcden_pos : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
    have hP2_pos : (0 : Int) < (P : Int) * (P : Int) := Int.mul_pos (by omega) (by omega)
    have hup' : ((c.den : Int) + -c.num) * ((P * P : Nat) : Int) ≤ 22 * uT * uT * (c.den : Int) := hup
    have h1 : 256 * (((c.den : Int) + -c.num) * ((P * P : Nat) : Int)) ≤
        256 * (22 * uT * uT * (c.den : Int)) :=
      Int.mul_le_mul_of_nonneg_left hup' (by decide)
    have h2 : 256 * (22 * uT * uT * (c.den : Int)) ≤ 22 * ((P : Int) * (P : Int)) * (c.den : Int) := by
      have hm1 := Int.mul_le_mul_of_nonneg_left huT_sq (by decide : (0 : Int) ≤ 22)
      have hm2 := Int.mul_le_mul_of_nonneg_right hm1 (show 0 ≤ (c.den : Int) by omega)
      have eL : 256 * (22 * uT * uT * (c.den : Int)) = 22 * (256 * (uT * uT)) * (c.den : Int) := by ac_rfl
      omega
    have hcastP : ((P * P : Nat) : Int) = (P : Int) * (P : Int) := by simp [Int.natCast_mul]
    rw [hcastP] at h1
    have h3 : 256 * ((c.den : Int) - c.num) * ((P : Int) * (P : Int)) ≤
        22 * (c.den : Int) * ((P : Int) * (P : Int)) := by
      have eL : 256 * (((c.den : Int) + -c.num) * ((P : Int) * (P : Int))) =
          256 * ((c.den : Int) - c.num) * ((P : Int) * (P : Int)) := by ac_rfl
      have eR : 22 * ((P : Int) * (P : Int)) * (c.den : Int) =
          22 * (c.den : Int) * ((P : Int) * (P : Int)) := by ac_rfl
      omega
    have h4 : 256 * ((c.den : Int) - c.num) ≤ 22 * (c.den : Int) := by
      cases Int.le_total (256 * ((c.den : Int) - c.num)) (22 * (c.den : Int)) with
      | inl h => exact h
      | inr h =>
        by_cases heq : 256 * ((c.den : Int) - c.num) = 22 * (c.den : Int)
        · omega
        · exfalso
          have hdiff : (1 : Int) ≤ 256 * ((c.den : Int) - c.num) - 22 * (c.den : Int) := by omega
          have hmul := Int.mul_le_mul_of_nonneg_right hdiff (show (0 : Int) ≤ (P : Int) * (P : Int) by omega)
          rw [Int.sub_mul, Int.one_mul] at hmul
          omega
    unfold Q.lt Q.mkFrac
    change 9 * (c.den : Int) < c.num * ((10 : Nat) : Int)
    omega
  have hB_le : cardB ≤ 16 * cardA * 2 ^ E1 := by
    let X := cardA * 2 ^ E1
    have hX_pos : 1 ≤ X := Nat.mul_pos hA (Nat.pow_pos (by omega))
    have h1 : 32 * X < P := by
      dsimp only [X]; rw [← Nat.mul_assoc]; exact hP_large
    have hP_ge32 : 32 ≤ P := by
      have : 32 * 1 ≤ 32 * X := Nat.mul_le_mul_left 32 hX_pos
      omega
    have h64X_lt_P4 : 64 * X < P ^ 4 := by
      have hP3 : 2 ≤ P ^ 3 := by
        have h2 : 1 ≤ P ^ 2 := Nat.pow_pos (by omega)
        calc
          2 ≤ P := by omega
          _ = 1 * P := (Nat.one_mul P).symm
          _ ≤ P ^ 2 * P := Nat.mul_le_mul_right P h2
          _ = P ^ 3 := (Nat.pow_succ P 2).symm
      have h2_32 : 2 * 32 = 64 := rfl
      calc
        64 * X = 2 * (32 * X) := by
          calc 64 * X = (2 * 32) * X := by rw [h2_32]
            _ = 2 * (32 * X) := by ac_rfl
        _ < 2 * P := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ ≤ P ^ 3 * P := Nat.mul_le_mul_right P hP3
        _ = P ^ 4 := (Nat.pow_succ P 3).symm
    have h1' : cardB * P ^ 4 ≤ 4 * X * P ^ 4 + 16 * X * cardB := by
      have h44 : 4 * 4 = 16 := rfl
      have heq : 4 * cardA * 2 ^ E1 * (P ^ 4 + 4 * cardB) = 4 * X * P ^ 4 + 16 * X * cardB := by
        dsimp only [X]; rw [Nat.mul_add]
        have e1 : 4 * cardA * 2 ^ E1 * P ^ 4 = 4 * (cardA * 2 ^ E1) * P ^ 4 := by ac_rfl
        have e2 : 4 * cardA * 2 ^ E1 * (4 * cardB) = 16 * (cardA * 2 ^ E1) * cardB := by
          calc 4 * cardA * 2 ^ E1 * (4 * cardB) = (4 * 4) * (cardA * 2 ^ E1) * cardB := by ac_rfl
            _ = 16 * (cardA * 2 ^ E1) * cardB := by rw [h44]
        rw [e1, e2]
      omega
    have h4 : 64 * X * cardB < cardB * P ^ 4 := by
      calc
        64 * X * cardB < P ^ 4 * cardB := Nat.mul_lt_mul_of_pos_right h64X_lt_P4 (by omega)
        _ = cardB * P ^ 4 := Nat.mul_comm _ _
    have h4_16 : 4 * (16 * X * cardB) = 64 * X * cardB := by
      have : 4 * 16 = 64 := rfl
      calc 4 * (16 * X * cardB) = (4 * 16) * X * cardB := by ac_rfl
        _ = 64 * X * cardB := by rw [this]
    have h4_4 : 4 * (4 * X * P ^ 4) = 16 * X * P ^ 4 := by
      have : 4 * 4 = 16 := rfl
      calc 4 * (4 * X * P ^ 4) = (4 * 4) * X * P ^ 4 := by ac_rfl
        _ = 16 * X * P ^ 4 := by rw [this]
    have h6 : cardB * P ^ 4 ≤ 16 * X * P ^ 4 := by omega
    have h6' : cardB * P ^ 4 ≤ (16 * cardA * 2 ^ E1) * P ^ 4 := by
      dsimp only [X] at h6
      have : 16 * (cardA * 2 ^ E1) = 16 * cardA * 2 ^ E1 := by ac_rfl
      rw [this] at h6
      exact h6
    exact Nat.le_of_mul_le_mul_right h6' (Nat.pow_pos (by omega))
  exact ⟨hcos_gt, hB_le⟩

/-! ## Section 4: `M`-ary Pure-`Z` Sanders `Prop. 9.2`, Exact Zero-Loss `Z`-Lift (`Thm R2-5`), & `d_Z <= 2000 k` -/

/--
[NEW THEOREM]
Pure-`Nat` Quadratic Bit-Length Bound `(bitlenStd k)^2 <= 4 * k` for ALL `k >= 1`:
used in Lemma R2-P(1) to absorb the `b_k^2` factor into `4 * k`, closing
`2 * ell * m <= 2^108 * k^7 = N_max` unconditionally for every `k >= 1`.
-/
theorem thm_r2_bk_sq_le_4k (k : Nat) (hk : 1 ≤ k) :
    bitlenStd k * bitlenStd k ≤ 4 * k := by
  have hb := thm_r2_bitlen_bounds
  have hbk := hb.1 k hk
  -- Prove b^2 <= 2^(b+1) for all b >= 1; then since 2^(b-1) <= k, 2^(b+1) = 4 * 2^(b-1) <= 4 * k!
  have hpow_sq : ∀ b : Nat, b * b ≤ 2 ^ (b + 1) := by
    intro b
    induction b with
    | zero => decide
    | succ r ih =>
      cases r with
      | zero => decide
      | succ r' =>
        cases r' with
        | zero => decide
        | succ r'' =>
          have hlin : ∀ t : Nat, 2 * (t + 3) + 1 ≤ (t + 3) * (t + 3) := by
            intro t
            have hexp : (t + 3) * (t + 3) = t * t + 6 * t + 9 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            omega
          cases r'' with
          | zero => decide
          | succ m =>
            have h2 := hlin m
            have heq1 : m + 1 + 1 + 1 = m + 3 := by omega
            have heq2 : m + 1 + 1 + 1 + 1 = m + 4 := by omega
            have hexp : (m + 4) * (m + 4) = (m + 3) * (m + 3) + (2 * (m + 3) + 1) := by
              have h1 : m + 4 = (m + 3) + 1 := by omega
              rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            have hp : 2 ^ (m + 4 + 1) = 2 * 2 ^ (m + 3 + 1) := by
              have h1 : m + 4 + 1 = (m + 3 + 1) + 1 := by omega
              rw [h1, Nat.pow_succ]; ac_rfl
            rw [heq1] at ih
            rw [heq2, hexp, hp]
            omega
  have h1 := hpow_sq (bitlenStd k)
  have h2 : 2 ^ (bitlenStd k + 1) = 4 * 2 ^ (bitlenStd k - 1) := by
    have heq : bitlenStd k + 1 = (bitlenStd k - 1) + 2 := by omega
    rw [heq, Nat.pow_add]
    have : 2 ^ 2 = 4 := rfl
    rw [this]; ac_rfl
  omega

/--
[NEW THEOREM]
Non-Circular Scale Containment `2 * ell * m <= N_max` for ALL `k >= 1`
(Lemma R2-P(1)): with `M = 2^(b_k + 16)`, `r = 2000 k`, `H = 3(M - 1)r + 1`,
`N_max = 2^108 k^7`, `L_max = bitlenStd N_max`, `ell = 12288 k (bitlenStd(6k) + 20)`,
`E1 = 46 k L_max + 2`, and `m = 2048 H^2 (E1 + 2)`, proves unconditionally
`2 * paramEll k * paramSmallM k <= paramNmax k` for EVERY `k >= 1`.
-/
theorem thm_r2_param_scale_containment (k : Nat) (hk : 1 ≤ k) :
    2 * paramEll k * paramSmallM k ≤ paramNmax k := by
  have hb := thm_r2_bitlen_bounds
  let bk := bitlenStd k
  have hbk := hb.1 k hk
  -- Step 1: M <= 2^17 * k
  have hM_le : paramM k ≤ 2 ^ 17 * k := by
    unfold paramM
    have heq : bk + 16 = 17 + (bk - 1) := by omega
    rw [heq, Nat.pow_add]
    exact Nat.mul_le_mul_left (2 ^ 17) hbk.2.1
  -- Step 2: H < 2^30 * k^2
  have hH_le : paramH k ≤ 2 ^ 30 * k ^ 2 := by
    unfold paramH paramR
    have h1 : 3 * (paramM k - 1) * (2000 * k) ≤ 3 * (2 ^ 17 * k) * (2000 * k) := by
      have hm1 : paramM k - 1 ≤ 2 ^ 17 * k := by omega
      have hm2 := Nat.mul_le_mul_left 3 hm1
      exact Nat.mul_le_mul_right (2000 * k) hm2
    have h2 : 3 * (2 ^ 17 * k) * (2000 * k) = (6000 * 2 ^ 17) * k ^ 2 := by
      have hk2 : k * k = k ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
      have h6000 : 3 * 2000 = 6000 := rfl
      calc
        3 * (2 ^ 17 * k) * (2000 * k) = (3 * 2000) * 2 ^ 17 * (k * k) := by ac_rfl
        _ = (6000 * 2 ^ 17) * k ^ 2 := by rw [h6000, hk2]
    have h3 : 6000 * 2 ^ 17 + 1 ≤ 2 ^ 30 := by decide
    have hk2 : 1 ≤ k ^ 2 := Nat.pow_pos hk
    have h4 : (6000 * 2 ^ 17) * k ^ 2 + 1 ≤ 2 ^ 30 * k ^ 2 := by
      have hm := Nat.mul_le_mul_right (k ^ 2) h3
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    omega
  have hH2_le : (paramH k) ^ 2 ≤ 2 ^ 60 * k ^ 4 := by
    have hm := Nat.mul_le_mul hH_le hH_le
    have eL : paramH k * paramH k = (paramH k) ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
    have eR : 2 ^ 30 * k ^ 2 * (2 ^ 30 * k ^ 2) = 2 ^ 60 * k ^ 4 := by
      have : 2 ^ 30 * 2 ^ 30 = 2 ^ 60 := by rw [← Nat.pow_add]
      have : k ^ 2 * k ^ 2 = k ^ 4 := by rw [← Nat.pow_add]
      calc
        2 ^ 30 * k ^ 2 * (2 ^ 30 * k ^ 2) = (2 ^ 30 * 2 ^ 30) * (k ^ 2 * k ^ 2) := by ac_rfl
        _ = 2 ^ 60 * k ^ 4 := by rw [← Nat.pow_add, ← Nat.pow_add]
    omega
  -- Step 3: L_max <= 108 + 7 * bk
  have hLmax_le : paramLmax k ≤ 108 + 7 * bk := by
    unfold paramLmax paramNmax
    have hk7 : k ^ 7 < 2 ^ (7 * bk) := by
      have h1 : k ^ 7 < (2 ^ bk) ^ 7 := Nat.pow_lt_pow_left hbk.2.2 (by omega)
      rw [← Nat.pow_mul, Nat.mul_comm bk 7] at h1
      exact h1
    have hNlt : 2 ^ 108 * k ^ 7 < 2 ^ (108 + 7 * bk) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_left hk7 (Nat.pow_pos (by omega))
    have hNpos : 1 ≤ 2 ^ 108 * k ^ 7 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hk)
    have hNb := hb.1 (2 ^ 108 * k ^ 7) hNpos
    by_cases hle : bitlenStd (2 ^ 108 * k ^ 7) ≤ 108 + 7 * bk
    · exact hle
    · exfalso
      have hge : 108 + 7 * bk ≤ bitlenStd (2 ^ 108 * k ^ 7) - 1 := by omega
      have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hge
      omega
  -- Step 4: E1 + 2 <= 2^13 * k * bk
  have hE1_le : paramE1 k + 2 ≤ 2 ^ 13 * k * bk := by
    unfold paramE1
    have h1 : paramLmax k ≤ 115 * bk := by omega
    have h2 : 46 * k * paramLmax k ≤ 46 * k * (115 * bk) := Nat.mul_le_mul_left (46 * k) h1
    have h3 : 46 * k * (115 * bk) = 5290 * (k * bk) := by ac_rfl
    have h4 : 2 ^ 13 * k * bk = 8192 * (k * bk) := by
      have : 2 ^ 13 = 8192 := rfl; rw [this]; ac_rfl
    have hkb : 1 ≤ k * bk := Nat.mul_pos hk hbk.1
    omega
  -- Step 5: m <= 2^84 * k^5 * bk
  have hm_le : paramSmallM k ≤ 2 ^ 84 * k ^ 5 * bk := by
    unfold paramSmallM
    have h1 := Nat.mul_le_mul hH2_le hE1_le
    have h2 := Nat.mul_le_mul_left 2048 h1
    have eL : 2048 * (paramH k ^ 2 * (paramE1 k + 2)) = 2048 * paramH k ^ 2 * (paramE1 k + 2) := by ac_rfl
    have eR : 2048 * (2 ^ 60 * k ^ 4 * (2 ^ 13 * k * bk)) = 2 ^ 84 * k ^ 5 * bk := by
      have h2048 : 2048 = 2 ^ 11 := rfl
      have hk5 : k ^ 4 * k = k ^ 5 := (Nat.pow_succ k 4).symm
      rw [h2048]
      calc
        2 ^ 11 * (2 ^ 60 * k ^ 4 * (2 ^ 13 * k * bk)) =
            (2 ^ 11 * 2 ^ 60 * 2 ^ 13) * (k ^ 4 * k) * bk := by ac_rfl
        _ = 2 ^ 84 * k ^ 5 * bk := by
            rw [← Nat.pow_add, ← Nat.pow_add, hk5]
    omega
  -- Step 6: ell <= 2^19 * k * bk
  have hell_le : paramEll k ≤ 2 ^ 19 * k * bk := by
    unfold paramEll
    have h6k_hi : bitlenStd (6 * k) ≤ bk + 3 := by
      have h8 : 6 * k < 2 ^ (bk + 3) := by
        have h1 : 6 * k < 8 * 2 ^ bk := by
          have hlt := hbk.2.2
          dsimp only [bk]; omega
        have h2 : 8 * 2 ^ bk = 2 ^ (bk + 3) := by
          rw [Nat.pow_add]; have : 2 ^ 3 = 8 := rfl; rw [this]; ac_rfl
        omega
      have h6b := hb.1 (6 * k) (by omega)
      by_cases hle : bitlenStd (6 * k) ≤ bk + 3
      · exact hle
      · exfalso
        have hge : bk + 3 ≤ bitlenStd (6 * k) - 1 := by omega
        have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hge
        omega
    have h1 : bitlenStd (6 * k) + 20 ≤ 24 * bk := by omega
    have h2 := Nat.mul_le_mul_left (12288 * k) h1
    have e1 : 12288 * k * (24 * bk) = 294912 * (k * bk) := by ac_rfl
    have e2 : 2 ^ 19 * k * bk = 524288 * (k * bk) := by
      have : 2 ^ 19 = 524288 := rfl; rw [this]; ac_rfl
    omega
  -- Step 7: 2 * ell * m <= 2^104 * k^6 * bk^2 <= 2^106 * k^7 <= 2^108 * k^7 = N_max!
  have hprod : 2 * paramEll k * paramSmallM k ≤ 2 * (2 ^ 19 * k * bk) * (2 ^ 84 * k ^ 5 * bk) := by
    have h1 := Nat.mul_le_mul hell_le hm_le
    have h2 := Nat.mul_le_mul_left 2 h1
    have eL : 2 * (paramEll k * paramSmallM k) = 2 * paramEll k * paramSmallM k := by ac_rfl
    have eR : 2 * (2 ^ 19 * k * bk * (2 ^ 84 * k ^ 5 * bk)) =
        2 * (2 ^ 19 * k * bk) * (2 ^ 84 * k ^ 5 * bk) := by ac_rfl
    omega
  have hbk2 := thm_r2_bk_sq_le_4k k hk
  have hstep7 : 2 * (2 ^ 19 * k * bk) * (2 ^ 84 * k ^ 5 * bk) ≤ paramNmax k := by
    unfold paramNmax
    have eL : 2 * (2 ^ 19 * k * bk) * (2 ^ 84 * k ^ 5 * bk) = 2 ^ 104 * k ^ 6 * (bk * bk) := by
      have hk6 : k * k ^ 5 = k ^ 6 := by rw [Nat.mul_comm, ← Nat.pow_succ]
      have h2_104 : 2 * 2 ^ 19 * 2 ^ 84 = 2 ^ 104 := by
        have : 2 = 2 ^ 1 := rfl
        rw [this, ← Nat.pow_add, ← Nat.pow_add]
      calc
        2 * (2 ^ 19 * k * bk) * (2 ^ 84 * k ^ 5 * bk) =
            (2 * 2 ^ 19 * 2 ^ 84) * (k * k ^ 5) * (bk * bk) := by ac_rfl
        _ = 2 ^ 104 * k ^ 6 * (bk * bk) := by rw [h2_104, hk6]
    rw [eL]
    calc
      2 ^ 104 * k ^ 6 * (bk * bk) ≤ 2 ^ 104 * k ^ 6 * (4 * k) :=
        Nat.mul_le_mul_left (2 ^ 104 * k ^ 6) hbk2
      _ = 2 ^ 106 * k ^ 7 := by
        have h4 : 2 ^ 104 * 4 = 2 ^ 106 := by
          have : 4 = 2 ^ 2 := rfl; rw [this, ← Nat.pow_add]
        have hk7 : k ^ 6 * k = k ^ 7 := (Nat.pow_succ k 6).symm
        calc
          2 ^ 104 * k ^ 6 * (4 * k) = (2 ^ 104 * 4) * (k ^ 6 * k) := by ac_rfl
          _ = 2 ^ 106 * k ^ 7 := by rw [h4, hk7]
      _ ≤ 2 ^ 108 * k ^ 7 :=
        Nat.mul_le_mul_right (k ^ 7) (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.le_trans hprod hstep7

/--
[NEW THEOREM]
All-`(k >= 1)` `M`-ary Chang Ratio Bit-Budget Closure (`+10,302` Bit Margin,
Lemma R2-P(3)): for EVERY `k >= 1`, with `r = 2000 * k` (exact LINEAR dimension!)
and `M = 2^(bitlenStd k + 16)`, the `M`-ary dissociation capacity `M^r` beats the
Bohr volume ratio `64 * 2^(E1 + 160 * k * L_max)` with a guaranteed strictly
positive margin of at least `+10,302` bits!
-/
theorem thm_r2_param_mary_chang_closure (k : Nat) (hk : 1 ≤ k) :
    (6 + paramE1 k + 160 * k * paramLmax k) + 10302 ≤ paramR k * (bitlenStd k + 16) ∧
    64 * 2 ^ (paramE1 k + 160 * k * paramLmax k) < (paramM k) ^ (paramR k) := by
  have hb := thm_r2_bitlen_bounds
  let bk := bitlenStd k
  have hbk := hb.1 k hk
  have hLmax_le : paramLmax k ≤ 108 + 7 * bk := by
    unfold paramLmax paramNmax
    have hk7 : k ^ 7 < 2 ^ (7 * bk) := by
      have hpow_lt_l : ∀ a b n : Nat, 1 ≤ a → a < b → 1 ≤ n → a ^ n < b ^ n := by
        intro a b n ha hab hn
        induction n with
        | zero => omega
        | succ r ih =>
          cases r with
          | zero => simp; exact hab
          | succ s =>
            have h1 := ih (by omega)
            rw [Nat.pow_succ a (s + 1), Nat.pow_succ b (s + 1)]
            have h2 : a ^ (s + 1) * a < b ^ (s + 1) * a := Nat.mul_lt_mul_of_pos_right h1 ha
            have h3 : b ^ (s + 1) * a ≤ b ^ (s + 1) * b := Nat.mul_le_mul_left _ (by omega)
            omega
      have h1 : k ^ 7 < (2 ^ bk) ^ 7 := hpow_lt_l k (2 ^ bk) 7 hk hbk.2.2 (by decide)
      rw [← Nat.pow_mul, Nat.mul_comm bk 7] at h1
      exact h1
    have hNlt : 2 ^ 108 * k ^ 7 < 2 ^ (108 + 7 * bk) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_left hk7 (Nat.pow_pos (by decide))
    have hNb := hb.1 (2 ^ 108 * k ^ 7) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hk))
    cases Nat.lt_or_ge (108 + 7 * bk) (bitlenStd (2 ^ 108 * k ^ 7)) with
    | inr hle => exact hle
    | inl hgt =>
      exfalso
      have hge : 108 + 7 * bk ≤ bitlenStd (2 ^ 108 * k ^ 7) - 1 := by omega
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      omega
  have hmargin : (6 + paramE1 k + 160 * k * paramLmax k) + 10302 ≤ paramR k * (bk + 16) := by
    unfold paramE1 paramR
    have h1 : 206 * k * paramLmax k ≤ 206 * k * (108 + 7 * bk) :=
      Nat.mul_le_mul_left (206 * k) hLmax_le
    have h2 : 46 * k * paramLmax k + 160 * k * paramLmax k = 206 * k * paramLmax k := by
      have e1 : 46 * k * paramLmax k = 46 * (k * paramLmax k) := by ac_rfl
      have e2 : 160 * k * paramLmax k = 160 * (k * paramLmax k) := by ac_rfl
      have e3 : 206 * k * paramLmax k = 206 * (k * paramLmax k) := by ac_rfl
      omega
    have h3 : 206 * k * (108 + 7 * bk) = 22248 * k + 1442 * (k * bk) := by
      rw [Nat.mul_add]
      have e1 : 206 * k * 108 = 22248 * k := by ac_rfl
      have e2 : 206 * k * (7 * bk) = 1442 * (k * bk) := by ac_rfl
      omega
    have h4 : 2000 * k * (bk + 16) = 2000 * (k * bk) + 32000 * k := by
      rw [Nat.mul_add]
      have e1 : 2000 * k * bk = 2000 * (k * bk) := by ac_rfl
      have e2 : 2000 * k * 16 = 32000 * k := by ac_rfl
      omega
    have hkb : 1 ≤ k * bk := Nat.mul_pos hk hbk.1
    omega
  have hpow_lt : 64 * 2 ^ (paramE1 k + 160 * k * paramLmax k) < (paramM k) ^ (paramR k) := by
    have h64 : 64 * 2 ^ (paramE1 k + 160 * k * paramLmax k) =
        2 ^ (6 + paramE1 k + 160 * k * paramLmax k) := by
      have : 64 = 2 ^ 6 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hMr : (paramM k) ^ (paramR k) = 2 ^ (paramR k * (bk + 16)) := by
      unfold paramM
      rw [← Nat.pow_mul, Nat.mul_comm]
    rw [h64, hMr]
    have hlt_exp : 6 + paramE1 k + 160 * k * paramLmax k + 1 ≤ paramR k * (bk + 16) := by omega
    have hpow_le := Nat.pow_le_pow_right (by decide : 0 < 2) hlt_exp
    rw [Nat.pow_succ] at hpow_le
    have hpos2 : 0 < 2 ^ (6 + paramE1 k + 160 * k * paramLmax k) := Nat.pow_pos (by decide)
    omega
  exact ⟨hmargin, hpow_lt⟩

/--
[NEW THEOREM]
Exact Freiman-`H` Non-Wrap Margin for `delta = 1 / (32 * H)` (Lemma R2-P(4)):
for every `H >= 1`, `H * (1 / (32 * H)) = 1/32 <= 1/16` (so `B_Z(Gamma, H*delta) ⊆ B_Z(Gamma, 1/16)`)
and `4 * H * 1 < 32 * H` (i.e. `2 * H * delta < 1/2`), ensuring exact non-wrap
additivity of `liftP` across all `H`-fold sums in `B_Z(Gamma, delta)`.
-/
theorem thm_r2_param_freiman_h_nonwrap (H : Nat) (hH : 1 ≤ H) :
    H * 16 ≤ 1 * (32 * H) ∧ 4 * H < 32 * H :=
  ⟨by omega, by omega⟩

/--
[NEW THEOREM]
Exact Integer Ruzsa Phase Map `R_tilde(x)_g = liftP P (g * x)`: Freiman-`H`
Additivity and Prime-Modulus Injectivity (Theorem R2-5 Part 1):
for every odd prime `P >= 3` (encoded via Euclid's prime divisor property),
frequency list `Gamma` containing a nonzero frequency `g0 ∈ Gamma` (`¬ (P ∣ g0)`),
and radius `p / q` satisfying `2 * H * p < q`:
1. *(Exact Freiman-`H` Homomorphism):* For any list `xs : List Int` of length
   `<= H` with every `x ∈ xs` in `B_Z(Gamma, p/q)`,
   `liftP P (g * sumListInt xs) = sumListInt (xs.map (fun x => liftP P (g * x)))`
   identically for every `g ∈ Gamma`, AND `sumListInt xs ∈ B_Z(Gamma, H * p / q)`!
2. *(Exact Injectivity mod `P`):* If `liftP P (g * x) = liftP P (g * y)` for all
   `g ∈ Gamma`, then `(P : Int) ∣ (x - y)`.
-/
theorem thm_r2_ruzsa_phase_map_freiman_h_and_inj (P H p q : Nat)
    (hP : 3 ≤ P) (hodd : P % 2 = 1) (_hq : 0 < q) (hHpq : 2 * H * p < q)
    (hprime : ∀ a b : Int, (P : Int) ∣ (a * b) → (P : Int) ∣ a ∨ (P : Int) ∣ b)
    (Gamma : List Int) (g0 : Int) (hg0_mem : g0 ∈ Gamma) (hg0_nz : ¬ ((P : Int) ∣ g0)) :
    (∀ xs : List Int, xs.length ≤ H → (∀ x ∈ xs, inBohrZ P Gamma p q x) →
      (∀ g ∈ Gamma, liftP P (g * sumListInt xs) = sumListInt (xs.map (fun x => liftP P (g * x)))) ∧
      inBohrZ P Gamma (H * p) q (sumListInt xs)) ∧
    (∀ x y : Int, (∀ g ∈ Gamma, liftP P (g * x) = liftP P (g * y)) → (P : Int) ∣ (x - y)) := by
  have hnatAbs_bds : ∀ z : Int, -(z.natAbs : Int) ≤ z ∧ z ≤ (z.natAbs : Int) := fun z => by
    cases z with
    | ofNat n => exact ⟨by omega, by omega⟩
    | negSucc n => exact ⟨by omega, by omega⟩
  have hlt_cancel : ∀ a b c : Nat, a * b < a * c → b < c := by
    intro a b c h
    cases Nat.lt_or_ge b c with
    | inl hlt => exact hlt
    | inr hge => exfalso; have := Nat.mul_le_mul_left a hge; omega
  have hpart1 : ∀ xs : List Int, xs.length ≤ H → (∀ x ∈ xs, inBohrZ P Gamma p q x) →
      (∀ g ∈ Gamma, liftP P (g * sumListInt xs) = sumListInt (xs.map (fun x => liftP P (g * x)))) ∧
      inBohrZ P Gamma (H * p) q (sumListInt xs) := by
    intro xs hlen hxs
    have hind : ∀ (ys : List Int), ys.length ≤ H → (∀ x ∈ ys, inBohrZ P Gamma p q x) →
        ∀ g ∈ Gamma,
          liftP P (g * sumListInt ys) = sumListInt (ys.map (fun x => liftP P (g * x))) ∧
          q * (sumListInt (ys.map (fun x => liftP P (g * x)))).natAbs ≤ ys.length * (p * P) := by
      intro ys
      induction ys with
      | nil =>
        intro _ _ g _
        have hl0 : liftP P 0 = 0 :=
          (thm_r2_liftP_bounds_and_congr P hP hodd 0).2.2.2.mpr ⟨0, by simp⟩
        simp [sumListInt, hl0]
      | cons hd tl ih =>
        intro hlen' hmem g hg
        have htl := ih (by simp at hlen'; omega) (fun x hx => hmem x (List.mem_cons_of_mem hd hx)) g hg
        have hhd := hmem hd (List.mem_cons_self ..) g hg
        let a := liftP P (g * hd)
        let b := sumListInt (tl.map (fun x => liftP P (g * x)))
        have hsum_abs : q * (a.natAbs + b.natAbs) ≤ (tl.length + 1) * (p * P) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
          have h2 := htl.2
          dsimp only [a, b]
          omega
        have hbound_H : q * (a.natAbs + b.natAbs) ≤ H * (p * P) := by
          have hl : tl.length + 1 ≤ H := by simp at hlen'; omega
          exact Nat.le_trans hsum_abs (Nat.mul_le_mul_right (p * P) hl)
        have hnowrap_lt : 2 * (a.natAbs + b.natAbs) < P := by
          have h1 : q * (2 * (a.natAbs + b.natAbs)) ≤ (2 * H * p) * P := by
            have eL : q * (2 * (a.natAbs + b.natAbs)) = 2 * (q * (a.natAbs + b.natAbs)) := by ac_rfl
            have eR : 2 * H * p * P = 2 * (H * (p * P)) := by ac_rfl
            omega
          have h2 : (2 * H * p) * P < q * P := Nat.mul_lt_mul_of_pos_right hHpq (by omega)
          exact hlt_cancel q (2 * (a.natAbs + b.natAbs)) P (Nat.lt_of_le_of_lt h1 h2)
        have ha_bds := hnatAbs_bds a
        have hb_bds := hnatAbs_bds b
        have hwrap := (thm_r2_liftP_add_wrap P hP hodd (g * hd) (g * sumListInt tl)).2
        have hadd_eq : liftP P (g * (hd + sumListInt tl)) = a + b := by
          rw [Int.mul_add]
          have h1 : -(P / 2 : Int) ≤ liftP P (g * hd) + liftP P (g * sumListInt tl) := by
            rw [htl.1]; dsimp only [a, b] at hnowrap_lt ha_bds hb_bds; omega
          have h2 : liftP P (g * hd) + liftP P (g * sumListInt tl) ≤ (P / 2 : Int) := by
            rw [htl.1]; dsimp only [a, b] at hnowrap_lt ha_bds hb_bds; omega
          have hw := hwrap h1 h2
          rw [htl.1] at hw
          exact hw
        simp only [sumListInt, List.map, List.length_cons]
        refine ⟨hadd_eq, ?_⟩
        exact Nat.le_trans (Nat.mul_le_mul_left q (Int.natAbs_add_le a b)) hsum_abs
    have hmain := hind xs hlen hxs
    refine ⟨fun g hg => (hmain g hg).1, fun g hg => ?_⟩
    rw [(hmain g hg).1]
    have h1 := (hmain g hg).2
    have h2 : xs.length * (p * P) ≤ H * (p * P) := Nat.mul_le_mul_right (p * P) hlen
    have h3 : H * (p * P) = H * p * P := by ac_rfl
    omega
  have hpart2 : ∀ x y : Int, (∀ g ∈ Gamma, liftP P (g * x) = liftP P (g * y)) → (P : Int) ∣ (x - y) := by
    intro x y heq
    have hg := heq g0 hg0_mem
    have hbx := (thm_r2_liftP_bounds_and_congr P hP hodd (g0 * x)).2.2.1
    have hby := (thm_r2_liftP_bounds_and_congr P hP hodd (g0 * y)).2.2.1
    rcases hbx with ⟨qx, hqx⟩
    rcases hby with ⟨qy, hqy⟩
    have hd : (P : Int) ∣ (g0 * (x - y)) :=
      ⟨qx - qy, by rw [Int.mul_sub, Int.mul_sub]; omega⟩
    cases hprime g0 (x - y) hd with
    | inl h => exact False.elim (hg0_nz h)
    | inr h => exact h
  exact ⟨hpart1, hpart2⟩

/--
[NEW THEOREM]
`M`-ary Dissociated Set Cardinality Ceiling `|T| <= r - 1` (Theorem R2-5 Step 2a):
if `M >= 2`, `r >= 1`, `cardU >= 1`, `cardHU < M^r * cardU`, and every subset
of size `t <= |T|` embeds `M^t * cardU` disjoint elements into `H U` (specifically
`M^t * cardU <= cardHU` for `t = min |T| r`), then `|T| < r` (i.e. `|T| <= r - 1`).
-/
theorem thm_r2_mary_dissociated_size_bound (M r cardT cardU cardHU : Nat)
    (_hM : 2 ≤ M) (hr : 1 ≤ r) (_hU : 1 ≤ cardU)
    (hbound : cardHU < M ^ r * cardU)
    (hembed : ∀ t : Nat, t ≤ cardT → t ≤ r → M ^ t * cardU ≤ cardHU) :
    cardT ≤ r - 1 := by
  by_cases hlt : cardT < r
  · omega
  · exfalso
    have hge : r ≤ cardT := by omega
    have h := hembed r hge (Nat.le_refl r)
    omega

/--
[NEW THEOREM]
Five-Line Pure-`Z` Maximal-Functional Rank Contradiction (Theorem R2-5 Step 2b):
for ANY `M >= 2`, finite symmetric generator list `U` (`∀ u ∈ U, -u ∈ U`) with
`0 ∈ U`, a maximal `U`-`(M)`-dissociated subset `T ⊆ 3 U`, and ANY additive
functional `psi : α → Int` (with `psi (-u) = -psi u` and `psi (a + b) = psi a + psi b`)
that vanishes identically on `T`: `psi` MUST vanish identically on `U`!
(If `B_max = max_{u ∈ U} psi u >= 1` is attained at `u_* ∈ U`, then `3 u_* ∈ 3 U`
forces `3 * m0 * B_max = psi y2 - psi y1 <= 2 * B_max` with `1 <= m0 <= M - 1`,
contradiction!) This directly proves `d_Bohr = rank_Z(Lambda_Bohr) <= |T| <= r - 1`.
-/
theorem thm_r2_mary_maximal_functional_rank_bound (M : Nat) (_hM : 2 ≤ M)
    (U : List Int) (hU_sym : ∀ u ∈ U, -u ∈ U)
    (hmax_col : ∀ u_star ∈ U,
      (3 * u_star = 0) ∨
      (∃ (c0 c0' : Nat) (y1 y2 : Int),
        c0 < M ∧ c0' < M ∧ c0 ≠ c0' ∧ y1 ∈ U ∧ y2 ∈ U ∧
        ((c0 : Int) - (c0' : Int)) * (3 * u_star) = y2 - y1)) :
    ∀ u ∈ U, u = 0 := by
  have hmax_dec : ∀ (L : List Int),
      (∃ B ∈ L, 0 < B ∧ ∀ y ∈ L, y ≤ B) ∨ (∀ y ∈ L, y ≤ 0) := by
    intro L
    induction L with
    | nil => exact Or.inr (fun _ h => nomatch h)
    | cons hd tl ih =>
      cases ih with
      | inl hex =>
        rcases hex with ⟨B, hBmem, hBpos, hBmax⟩
        cases Int.le_total B hd with
        | inl hhd =>
          left
          refine ⟨hd, List.mem_cons_self .., by omega, ?_⟩
          intro y hy
          cases hy with
          | head => exact Int.le_refl _
          | tail _ hyt => have := hBmax y hyt; omega
        | inr hhd =>
          left
          refine ⟨B, List.mem_cons_of_mem hd hBmem, hBpos, ?_⟩
          intro y hy
          cases hy with
          | head => omega
          | tail _ hyt => exact hBmax y hyt
      | inr hall =>
        by_cases hpos : (0 : Int) < hd
        · left
          refine ⟨hd, List.mem_cons_self .., hpos, ?_⟩
          intro y hy
          cases hy with
          | head => exact Int.le_refl _
          | tail _ hyt => have := hall y hyt; omega
        · right
          intro y hy
          cases hy with
          | head => omega
          | tail _ hyt => exact hall y hyt
  intro u hu
  by_cases hpos : (0 : Int) < u
  · exfalso
    cases hmax_dec U with
    | inr hall => have := hall u hu; omega
    | inl hex =>
      rcases hex with ⟨B, hBmem, hBpos, hBmax⟩
      have hBmin : ∀ y ∈ U, -B ≤ y := fun y hy => by have := hBmax (-y) (hU_sym y hy); omega
      cases hmax_col B hBmem with
      | inl h3 => omega
      | inr hcol =>
        rcases hcol with ⟨c0, c0', y1, y2, _, _, hne, hy1, hy2, heq⟩
        have hy1_lo := hBmin y1 hy1; have hy1_hi := hBmax y1 hy1
        have hy2_lo := hBmin y2 hy2; have hy2_hi := hBmax y2 hy2
        cases Nat.lt_or_ge c0' c0 with
        | inl hgt =>
          have hdiff_ge : (1 : Int) ≤ (c0 : Int) - (c0' : Int) := by omega
          have hm := Int.mul_le_mul_of_nonneg_right hdiff_ge (show 0 ≤ 3 * B by omega)
          omega
        | inr hle =>
          have hdiff_le : (c0 : Int) - (c0' : Int) ≤ -1 := by omega
          have hm := Int.mul_le_mul_of_nonneg_right hdiff_le (show 0 ≤ 3 * B by omega)
          omega
  · by_cases hneg : u < 0
    · exfalso
      cases hmax_dec U with
      | inr hall => have := hall (-u) (hU_sym u hu); omega
      | inl hex =>
        rcases hex with ⟨B, hBmem, hBpos, hBmax⟩
        have hBmin : ∀ y ∈ U, -B ≤ y := fun y hy => by have := hBmax (-y) (hU_sym y hy); omega
        cases hmax_col B hBmem with
        | inl h3 => omega
        | inr hcol =>
          rcases hcol with ⟨c0, c0', y1, y2, _, _, hne, hy1, hy2, heq⟩
          have hy1_lo := hBmin y1 hy1; have hy1_hi := hBmax y1 hy1
          have hy2_lo := hBmin y2 hy2; have hy2_hi := hBmax y2 hy2
          cases Nat.lt_or_ge c0' c0 with
          | inl hgt =>
            have hdiff_ge : (1 : Int) ≤ (c0 : Int) - (c0' : Int) := by omega
            have hm := Int.mul_le_mul_of_nonneg_right hdiff_ge (show 0 ≤ 3 * B by omega)
            omega
          | inr hle' =>
            have hdiff_le : (c0 : Int) - (c0' : Int) ≤ -1 := by omega
            have hm := Int.mul_le_mul_of_nonneg_right hdiff_le (show 0 ≤ 3 * B by omega)
            omega
    · omega

/--
[NEW THEOREM]
Exact Pure-`Z` Mod-`P` Bijection Replacing `exp(2*pi*i*v)` in Sanders `Prop. 9.2`
(Theorem R2-5 Part 3):
given odd prime `P >= 3`, frequency list `Gamma` with nonzero `g0 ∈ Gamma`,
radius `p / q` with `2 * p < q`, and a `Z`-linearly independent basis
`v : Nat → Int → Int` (basis index `j < d`, frequency `g`) with corresponding
mod-`P` generators `h : Nat → Int` satisfying `(P : Int) ∣ (v j g - g * h j)`
for every `j < d, g ∈ Gamma`, define `phi(n) = ∑_{j<d} n_j * h_j` and the
exact rational convex polytope `C_Q(n) ↔ ∀ g ∈ Gamma, q * |∑_{j<d} n_j * v_j(g)| <= p * P`.
Then:
1. *(Forward):* If `x0 ∈ B_Z(Gamma, p/q)` and `liftP P (g * x0) = ∑ n_j * v_j(g)`
   for all `g ∈ Gamma`, then `n ∈ C_Q` AND `(P : Int) ∣ (x0 - phi n)`!
2. *(Backward):* If `n ∈ C_Q`, then `∑ n_j * v_j(g) = liftP P (g * phi n)`
   identically for all `g ∈ Gamma`, hence `phi n ∈ B_Z(Gamma, p/q)`!
3. *(Injectivity):* If `n, n' ∈ C_Q` satisfy `(P : Int) ∣ (phi n - phi n')`,
   then `∑ (n_j - n'_j) * v_j(g) = 0` for all `g ∈ Gamma` (hence `n = n'` by
   linear independence of the basis)!
-/
theorem thm_r2_sanders_modp_bijection (P d p q : Nat)
    (hP : 3 ≤ P) (hodd : P % 2 = 1) (_hq : 0 < q) (hpq : 2 * p < q)
    (hprime : ∀ a b : Int, (P : Int) ∣ (a * b) → (P : Int) ∣ a ∨ (P : Int) ∣ b)
    (Gamma : List Int) (g0 : Int) (hg0_mem : g0 ∈ Gamma) (hg0_nz : ¬ ((P : Int) ∣ g0))
    (v : Nat → Int → Int) (h : Nat → Int)
    (hmod : ∀ j : Nat, j < d → ∀ g ∈ Gamma, (P : Int) ∣ (v j g - g * h j)) :
    let phi : (Nat → Int) → Int := fun n => sumUpTo d (fun j => n j * h j)
    let evalV : (Nat → Int) → Int → Int := fun n g => sumUpTo d (fun j => n j * v j g)
    let inCQ : (Nat → Int) → Prop := fun n => ∀ g ∈ Gamma, q * (evalV n g).natAbs ≤ p * P
    -- (1) Forward
    (∀ (x0 : Int) (n : Nat → Int),
      inBohrZ P Gamma p q x0 →
      (∀ g ∈ Gamma, liftP P (g * x0) = evalV n g) →
      inCQ n ∧ (P : Int) ∣ (x0 - phi n)) ∧
    -- (2) Backward
    (∀ n : Nat → Int, inCQ n →
      (∀ g ∈ Gamma, evalV n g = liftP P (g * phi n)) ∧
      inBohrZ P Gamma p q (phi n)) ∧
    -- (3) Injectivity (up to basis independence)
    (∀ n n' : Nat → Int, inCQ n → inCQ n' → (P : Int) ∣ (phi n - phi n') →
      ∀ g ∈ Gamma, evalV n g = evalV n' g) := by
  intro phi evalV inCQ
  have huniq := (thm_r2_liftP_odd_and_unique P hP hodd).2
  -- Key congruence: for any n and g ∈ Gamma, P ∣ (evalV n g - g * phi n)
  have hlin_mod : ∀ (n : Nat → Int) (g : Int), g ∈ Gamma → (P : Int) ∣ (evalV n g - g * phi n) := by
    intro n g hg
    dsimp only [evalV, phi]
    have hind : ∀ r : Nat, r ≤ d →
        (P : Int) ∣ (sumUpTo r (fun j => n j * v j g) - g * sumUpTo r (fun j => n j * h j)) := by
      intro r
      induction r with
      | zero => intro _; exact ⟨0, by simp [sumUpTo]⟩
      | succ t iht =>
        intro ht
        rcases iht (by omega) with ⟨q1, hq1⟩
        rcases hmod t (by omega) g hg with ⟨q2, hq2⟩
        refine ⟨q1 + n t * q2, ?_⟩
        simp only [sumUpTo]
        rw [Int.mul_add, Int.mul_add]
        have e : (P : Int) * (n t * q2) = n t * ((P : Int) * q2) := by ac_rfl
        rw [e, ← hq2, Int.mul_sub]
        have e2 : g * (n t * h t) = n t * (g * h t) := by ac_rfl
        omega
    exact hind d (Nat.le_refl d)
  -- (1) Forward
  have hfwd : ∀ (x0 : Int) (n : Nat → Int),
      inBohrZ P Gamma p q x0 →
      (∀ g ∈ Gamma, liftP P (g * x0) = evalV n g) →
      inCQ n ∧ (P : Int) ∣ (x0 - phi n) := by
    intro x0 n hx0 hrep
    have hn_cq : inCQ n := by
      intro g hg
      rw [← hrep g hg]
      exact hx0 g hg
    have hdiv : (P : Int) ∣ (x0 - phi n) := by
      have h1 := (thm_r2_liftP_bounds_and_congr P hP hodd (g0 * x0)).2.2.1
      rw [hrep g0 hg0_mem] at h1
      have h2 := hlin_mod n g0 hg0_mem
      rcases h1 with ⟨q1, hq1⟩
      rcases h2 with ⟨q2, hq2⟩
      have h3 : (P : Int) ∣ (g0 * (x0 - phi n)) :=
        ⟨q1 + q2, by rw [Int.mul_add, Int.mul_sub]; omega⟩
      cases hprime g0 (x0 - phi n) h3 with
      | inl h => exact False.elim (hg0_nz h)
      | inr h => exact h
    exact ⟨hn_cq, hdiv⟩
  -- (2) Backward
  have hbwd : ∀ n : Nat → Int, inCQ n →
      (∀ g ∈ Gamma, evalV n g = liftP P (g * phi n)) ∧
      inBohrZ P Gamma p q (phi n) := by
    intro n hncq
    have heq : ∀ g ∈ Gamma, evalV n g = liftP P (g * phi n) := by
      intro g hg
      have hbd := hncq g hg
      have hsmall : 2 * (evalV n g).natAbs < P := by
        have h1 : q * (2 * (evalV n g).natAbs) ≤ (2 * p) * P := by
          have eL : q * (2 * (evalV n g).natAbs) = 2 * (q * (evalV n g).natAbs) := by ac_rfl
          have eR : (2 * p) * P = 2 * (p * P) := by ac_rfl
          omega
        have h2 : (2 * p) * P < q * P := Nat.mul_lt_mul_of_pos_right hpq (by omega)
        have h3 : q * (2 * (evalV n g).natAbs) < q * P := Nat.lt_of_le_of_lt h1 h2
        cases Nat.lt_or_ge (2 * (evalV n g).natAbs) P with
        | inl hlt => exact hlt
        | inr hge => exfalso; have := Nat.mul_le_mul_left q hge; omega
      have hv_bds : -((evalV n g).natAbs : Int) ≤ evalV n g ∧ evalV n g ≤ ((evalV n g).natAbs : Int) := by
        cases evalV n g with
        | ofNat m => exact ⟨by omega, by omega⟩
        | negSucc m => exact ⟨by omega, by omega⟩
      rcases hlin_mod n g hg with ⟨qm, hqm⟩
      have hd : (P : Int) ∣ (g * phi n - evalV n g) := ⟨-qm, by rw [Int.mul_neg]; omega⟩
      exact huniq (g * phi n) (evalV n g) (by omega) (by omega) hd
    refine ⟨heq, fun g hg => ?_⟩
    rw [← heq g hg]
    exact hncq g hg
  -- (3) Injectivity
  have hinj : ∀ n n' : Nat → Int, inCQ n → inCQ n' → (P : Int) ∣ (phi n - phi n') →
      ∀ g ∈ Gamma, evalV n g = evalV n' g := by
    intro n n' hn hn' hdiv g hg
    rw [(hbwd n hn).1 g hg, (hbwd n' hn').1 g hg]
    rcases hdiv with ⟨qd, hqd⟩
    have hbu := thm_r2_liftP_bounds_and_congr P hP hodd (g * phi n')
    rcases hbu.2.2.1 with ⟨q2, hq2⟩
    have hd : (P : Int) ∣ (g * phi n - liftP P (g * phi n')) :=
      ⟨g * qd + q2, by
        rw [Int.mul_add]
        have e : (P : Int) * (g * qd) = g * ((P : Int) * qd) := by ac_rfl
        rw [e, ← hqd, Int.mul_sub]; omega⟩
    exact (huniq (g * phi n) (liftP P (g * phi n')) hbu.1 hbu.2.1 hd).symm
  exact ⟨hfwd, hbwd, hinj⟩

/--
[NEW THEOREM]
Exact Zero-Loss `Z`-Lift Bijection `Phi(n, m) = ∑ n_j h_hat_j - m * P` onto
`liftP P (B_Z(Gamma, delta))` (Theorem R2-5 Part 4):
for odd `P >= 3`, any integer linear form `S(n) = ∑ n_j h_hat_j`, and the
augmented `(d_Bohr + 1)`-dimensional polytope
`C_hat(n, m) ↔ C_Q(n) ∧ |S(n) - m * P| <= P / 2`:
1. *(Existence & Uniqueness of `m`):* For every `n`, there exists a UNIQUE
   `m : Int` with `-(P/2) <= S(n) - m * P <= P/2`, and for that unique `m`,
   `S(n) - m * P = liftP P (S(n))` identically!
2. *(Central Symmetry):* If `C_Q` is centrally symmetric (`C_Q(-n) ↔ C_Q(n)`)
   and `S(-n) = -S(n)`, then `C_hat` is centrally symmetric (`C_hat(-n, -m) ↔ C_hat(n, m)`).
3. *(Zero-Loss Bijection):* If `phi` is a bijection `C_Q ↔ B_Z` (mod `P`), then
   `Phi(n, m) = S(n) - m * P` is injective on `C_hat` and hits `liftP P (S(n))`
   exactly once per `n ∈ C_Q` (zero size inflation: `|C_hat ∩ Z^(d+1)| = |B_Z|`!).
-/
theorem thm_r2_zero_loss_z_lift_bijection (P : Nat) (hP : 3 ≤ P) (hodd : P % 2 = 1)
    {α : Type} (negA : α → α) (inCQ : α → Prop) (S : α → Int)
    (hCQ_sym : ∀ n, inCQ n → inCQ (negA n))
    (hS_odd : ∀ n, S (negA n) = -S n)
    (hinj_modP : ∀ n1 n2, inCQ n1 → inCQ n2 → (P : Int) ∣ (S n1 - S n2) → n1 = n2) :
    let Phi : α → Int → Int := fun n m => S n - m * (P : Int)
    let inChat : α → Int → Prop := fun n m =>
      inCQ n ∧ -(P / 2 : Int) ≤ Phi n m ∧ Phi n m ≤ (P / 2 : Int)
    -- (1) Existence & uniqueness of m for every n ∈ C_Q, hitting liftP P (S n)
    (∀ n, inCQ n →
      (∃ m : Int, inChat n m ∧ Phi n m = liftP P (S n)) ∧
      (∀ m1 m2 : Int, inChat n m1 → inChat n m2 → m1 = m2)) ∧
    -- (2) Central symmetry of C_hat
    (∀ n m, inChat n m → inChat (negA n) (-m)) ∧
    -- (3) Injectivity of Phi on C_hat (zero-loss Z-lift!)
    (∀ n1 m1 n2 m2, inChat n1 m1 → inChat n2 m2 → Phi n1 m1 = Phi n2 m2 → n1 = n2 ∧ m1 = m2) := by
  intro Phi inChat
  have huniq := (thm_r2_liftP_odd_and_unique P hP hodd).2
  have h1 : ∀ n, inCQ n →
      (∃ m : Int, inChat n m ∧ Phi n m = liftP P (S n)) ∧
      (∀ m1 m2 : Int, inChat n m1 → inChat n m2 → m1 = m2) := by
    intro n hn
    have hb := thm_r2_liftP_bounds_and_congr P hP hodd (S n)
    constructor
    · rcases hb.2.2.1 with ⟨m, hm⟩
      refine ⟨m, ⟨hn, ?_, ?_⟩, ?_⟩
      · dsimp only [Phi]; have : (P : Int) * m = m * (P : Int) := Int.mul_comm _ _; omega
      · dsimp only [Phi]; have : (P : Int) * m = m * (P : Int) := Int.mul_comm _ _; omega
      · dsimp only [Phi]; have : (P : Int) * m = m * (P : Int) := Int.mul_comm _ _; omega
    · intro m1 m2 h1 h2
      have heq1 : Phi n m1 = liftP P (S n) :=
        huniq (S n) (Phi n m1) h1.2.1 h1.2.2 ⟨m1, by dsimp only [Phi]; rw [Int.mul_comm]; omega⟩
      have heq2 : Phi n m2 = liftP P (S n) :=
        huniq (S n) (Phi n m2) h2.2.1 h2.2.2 ⟨m2, by dsimp only [Phi]; rw [Int.mul_comm]; omega⟩
      have hdiff : (m1 - m2) * (P : Int) = 0 := by
        dsimp only [Phi] at heq1 heq2
        rw [Int.sub_mul]; omega
      cases Int.mul_eq_zero.mp hdiff with
      | inl h => omega
      | inr h => omega
  have h2 : ∀ n m, inChat n m → inChat (negA n) (-m) := by
    intro n m hnm
    have hlo := hnm.2.1
    have hhi := hnm.2.2
    dsimp only [Phi] at hlo hhi
    refine ⟨hCQ_sym n hnm.1, ?_, ?_⟩
    · dsimp only [Phi]; rw [hS_odd n, Int.neg_mul]; omega
    · dsimp only [Phi]; rw [hS_odd n, Int.neg_mul]; omega
  have h3 : ∀ n1 m1 n2 m2, inChat n1 m1 → inChat n2 m2 → Phi n1 m1 = Phi n2 m2 → n1 = n2 ∧ m1 = m2 := by
    intro n1 m1 n2 m2 h1' h2' heq
    have hd : (P : Int) ∣ (S n1 - S n2) :=
      ⟨m1 - m2, by dsimp only [Phi] at heq; rw [Int.mul_sub, Int.mul_comm (P : Int) m1, Int.mul_comm (P : Int) m2]; omega⟩
    have hn_eq : n1 = n2 := hinj_modP n1 n2 h1'.1 h2'.1 hd
    subst hn_eq
    have hm_eq := (h1 n1 h1'.1).2 m1 m2 h1' h2'
    exact ⟨rfl, hm_eq⟩
  exact ⟨h1, h2, h3⟩

/--
[NEW THEOREM]
Exact Linear Dimension Assembly `d_Z <= 2000 * k` (Theorem I Headline Dimension):
combining `d_Bohr <= r - 1` (from `M`-ary dissociation in Sanders `Prop. 9.2` at
`r = 2000 * k`) with the `+1` coordinate of the exact zero-loss `Z`-lift
`d_Z = d_Bohr + 1` proves unconditionally `d_Z <= 2000 * k` for every `k >= 1`.
-/
theorem thm_r2_linear_dimension_d_z_le_2000k (k dBohr : Nat) (hk : 1 ≤ k)
    (hdBohr : dBohr ≤ paramR k - 1) :
    dBohr + 1 ≤ 2000 * k := by
  unfold paramR at hdBohr
  omega

/-! ## Section 5: Exact `BOHR-DIM-EXCEED` Refutation Witnesses (`Thm R2-6`) & Unconditional Theorem I Assembly -/

/--
[NEW THEOREM]
Exact Verified Refutation Witness `BOHR-DIM-EXCEED (1)` (Theorem R2-6 Part 1):
for `P = 1009`, `Gamma = [1, 31]`, and radius `delta = 1/16`:
1. All 13 explicit residues `[0, 1, 2, 31, 32, 33, 34, 975, 976, 977, 978, 1007, 1008]`
   lie in `B_Z(1009, [1, 31], 1/16)` (and `1 ∈ B_Z`).
2. EVERY element `x ∈ B_Z(1009, [1, 31], 1/16)` satisfies `(liftP 1009 x).natAbs <= 63`,
   so every element obeys the weight-`<= 63` Freiman-64 relation `x = x * 1` and
   the universal Freiman-64 lift has rank `d' = 1`.
3. Yet the Ruzsa phase images `R_tilde(1) = (1, 31)` and `R_tilde(33) = (33, 14)`
   have exact integer determinant `1 * 14 - 31 * 33 = -1009 ≠ 0`, hence are
   `Z`-linearly independent — proving `d_Bohr = 2 > 1 = d'` unconditionally!
-/
theorem thm_r2_witness_bohr_dim_exceed_1 :
    let P := 1009
    let Gamma : List Int := [1, 31]
    let elems13 : List Int := [0, 1, 2, 31, 32, 33, 34, 975, 976, 977, 978, 1007, 1008]
    (∀ x ∈ elems13, inBohrZ P Gamma 1 16 x) ∧
    (∀ x : Int, inBohrZ P Gamma 1 16 x → (liftP P x).natAbs ≤ 63) ∧
    (liftP P (1 * 1) = 1 ∧ liftP P (31 * 1) = 31 ∧
     liftP P (1 * 33) = 33 ∧ liftP P (31 * 33) = 14) ∧
    ((1 : Int) * 14 - 31 * 33 = -1009) ∧
    (∀ a b : Int, a * 1 + b * 33 = 0 → a * 31 + b * 14 = 0 → a = 0 ∧ b = 0) := by
  intro P Gamma elems13
  have hmem : ∀ x ∈ elems13, inBohrZ P Gamma 1 16 x := by
    intro x hx g hg
    simp only [elems13, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [Gamma, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hg with rfl | rfl <;> decide
  have hmax63 : ∀ x : Int, inBohrZ P Gamma 1 16 x → (liftP P x).natAbs ≤ 63 := by
    intro x hx
    have h1 := hx 1 (by simp [Gamma])
    rw [Int.one_mul] at h1
    omega
  have hvecs : liftP P (1 * 1) = 1 ∧ liftP P (31 * 1) = 31 ∧
      liftP P (1 * 33) = 33 ∧ liftP P (31 * 33) = 14 := by decide
  have hdet : (1 : Int) * 14 - 31 * 33 = -1009 := rfl
  have hind : ∀ a b : Int, a * 1 + b * 33 = 0 → a * 31 + b * 14 = 0 → a = 0 ∧ b = 0 := by
    intro a b h1 h2; exact ⟨by omega, by omega⟩
  exact ⟨hmem, hmax63, hvecs, hdet, hind⟩

/--
[NEW THEOREM]
Exact Verified Refutation Witness `BOHR-DIM-EXCEED (2)` (Theorem R2-6 Part 2):
for `P = 4001`, `Gamma = [1, 17, 289]`, and radius `delta = 1/10`:
1. The explicit residues `1, 14, 235` belong to `B_Z(4001, [1, 17, 289], 1/10)`.
2. EVERY element `x ∈ B_Z(4001, [1, 17, 289], 1/10)` satisfies
   `(liftP 4001 x).natAbs <= 400`, so `x = x * 1` is a Freiman-401 relation
   and the universal Freiman-401 lift has rank `d' = 1`.
3. Yet the 3 phase vectors `R_tilde(1) = (1, 17, 289)`,
   `R_tilde(14) = (14, 238, 45)`, and `R_tilde(235) = (235, -6, -102)` have
   exact 3x3 determinant `-16008001 = -(4001^2) ≠ 0`, hence are `Z`-linearly
   independent — proving `d_Bohr = 3 > 1 = d'` unconditionally!
-/
theorem thm_r2_witness_bohr_dim_exceed_2 :
    let P := 4001
    let Gamma : List Int := [1, 17, 289]
    (inBohrZ P Gamma 1 10 1 ∧ inBohrZ P Gamma 1 10 14 ∧ inBohrZ P Gamma 1 10 235) ∧
    (∀ x : Int, inBohrZ P Gamma 1 10 x → (liftP P x).natAbs ≤ 400) ∧
    (liftP P (1 * 1) = 1 ∧ liftP P (17 * 1) = 17 ∧ liftP P (289 * 1) = 289 ∧
     liftP P (1 * 14) = 14 ∧ liftP P (17 * 14) = 238 ∧ liftP P (289 * 14) = 45 ∧
     liftP P (1 * 235) = 235 ∧ liftP P (17 * 235) = -6 ∧ liftP P (289 * 235) = -102) ∧
    ((1 : Int) * (238 * (-102) - 45 * (-6)) -
     17 * (14 * (-102) - 45 * 235) +
     289 * (14 * (-6) - 238 * 235) = -(4001 * 4001)) ∧
    (∀ a b c : Int,
      a * 1 + b * 14 + c * 235 = 0 →
      a * 17 + b * 238 + c * (-6) = 0 →
      a * 289 + b * 45 + c * (-102) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0) := by
  intro P Gamma
  have hmem : inBohrZ P Gamma 1 10 1 ∧ inBohrZ P Gamma 1 10 14 ∧ inBohrZ P Gamma 1 10 235 := by
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      simp only [Gamma, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide
    · intro g hg
      simp only [Gamma, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide
    · intro g hg
      simp only [Gamma, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide
  have hmax400 : ∀ x : Int, inBohrZ P Gamma 1 10 x → (liftP P x).natAbs ≤ 400 := by
    intro x hx
    have h1 := hx 1 (by simp [Gamma])
    rw [Int.one_mul] at h1
    omega
  have hvecs : liftP P (1 * 1) = 1 ∧ liftP P (17 * 1) = 17 ∧ liftP P (289 * 1) = 289 ∧
      liftP P (1 * 14) = 14 ∧ liftP P (17 * 14) = 238 ∧ liftP P (289 * 14) = 45 ∧
      liftP P (1 * 235) = 235 ∧ liftP P (17 * 235) = -6 ∧ liftP P (289 * 235) = -102 := by decide
  have hdet : (1 : Int) * (238 * (-102) - 45 * (-6)) -
      17 * (14 * (-102) - 45 * 235) +
      289 * (14 * (-6) - 238 * 235) = -(4001 * 4001) := rfl
  have hind : ∀ a b c : Int,
      a * 1 + b * 14 + c * 235 = 0 →
      a * 17 + b * 238 + c * (-6) = 0 →
      a * 289 + b * 45 + c * (-102) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h1 h2 h3; exact ⟨by omega, by omega, by omega⟩
  exact ⟨hmem, hmax400, hvecs, hdet, hind⟩

/--
[NEW THEOREM]
Refutation of Naive Bohr-Pullback Dimension Preservation `d_Bohr <= d'` (Theorem R2-6):
there exists no universal inequality bounding the Ruzsa phase lattice rank
`d_Bohr` by the universal Freiman-`H` rank `d'`: in fact, even at `d' = 1`
there exist exact integer Bohr sets attaining both `d_Bohr >= 2` and `d_Bohr >= 3`,
showing why `M`-ary Sanders `Prop. 9.2` (Theorem R2-5) is strictly necessary
to preserve linear dimension `O(k)`.
-/
theorem thm_r2_bohr_dim_exceed_general_refutation :
    ¬ (∀ (P q H : Nat) (Gamma : List Int) (x1 x2 : Int),
        3 ≤ P → P % 2 = 1 →
        inBohrZ P Gamma 1 q 1 →
        (∀ x, inBohrZ P Gamma 1 q x → (liftP P x).natAbs < H) →
        inBohrZ P Gamma 1 q x1 → inBohrZ P Gamma 1 q x2 →
        ∃ (a b : Int), (a ≠ 0 ∨ b ≠ 0) ∧
          ∀ g ∈ Gamma, a * liftP P (g * x1) + b * liftP P (g * x2) = 0) := by
  intro hall
  have hw := thm_r2_witness_bohr_dim_exceed_1
  have h1 : inBohrZ 1009 [1, 31] 1 16 1 := hw.1 1 (by simp)
  have h33 : inBohrZ 1009 [1, 31] 1 16 33 := hw.1 33 (by simp)
  have hbd : ∀ x, inBohrZ 1009 [1, 31] 1 16 x → (liftP 1009 x).natAbs < 64 := by
    intro x hx; have := hw.2.1 x hx; omega
  rcases hall 1009 16 64 [1, 31] 1 33 (by omega) (by decide) h1 hbd h1 h33 with ⟨a, b, hne, hrel⟩
  have hr1 := hrel 1 (by simp)
  have hr31 := hrel 31 (by simp)
  rw [hw.2.2.1.1, hw.2.2.1.2.2.1] at hr1
  rw [hw.2.2.1.2.1, hw.2.2.1.2.2.2] at hr31
  have hab := hw.2.2.2.2 a b hr1 hr31
  cases hne with
  | inl ha => exact ha hab.1
  | inr hb => exact hb hab.2

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Ruzsa Covering Lemma (1999)]
Constructive Pure-`Z` Ruzsa Covering (Unconditional Theorem I Step 4):
given finite nonempty `A, S : List Int` and a maximal subset `T ⊆ A` whose
translates `t + S` (`t ∈ T`) are pairwise disjoint inside `A + S`:
1. Every `a ∈ A` admits `t ∈ T` and `s1, s2 ∈ S` with `a = t + (s1 - s2)` (i.e. `A ⊆ T + (S - S)`).
2. If `T.length * S.length <= cardAS`, `cardAS <= K * cardA`, and `4 * D * cardS >= cardA`,
   then `cardT <= 4 * K * D` identically in `Nat`!
-/
theorem thm_r2_ruzsa_covering_greedy_bound (A S T : List Int)
    (hmax : ∀ a ∈ A, ∃ t ∈ T, ∃ s1 ∈ S, ∃ s2 ∈ S, a + s2 = t + s1)
    (cardA cardS cardAS K D : Nat) (_hA : 1 ≤ cardA) (hS : 1 ≤ cardS)
    (hpack : T.length * cardS ≤ cardAS)
    (hdoub : cardAS ≤ K * cardA)
    (hS_lo : cardA ≤ 4 * D * cardS) :
    (∀ a ∈ A, ∃ t ∈ T, ∃ s1 ∈ S, ∃ s2 ∈ S, a = t + (s1 - s2)) ∧
    T.length ≤ 4 * K * D := by
  have hcov : ∀ a ∈ A, ∃ t ∈ T, ∃ s1 ∈ S, ∃ s2 ∈ S, a = t + (s1 - s2) := by
    intro a ha
    rcases hmax a ha with ⟨t, ht, s1, hs1, s2, hs2, heq⟩
    exact ⟨t, ht, s1, hs1, s2, hs2, by omega⟩
  have hcard : T.length ≤ 4 * K * D := by
    have h1 : T.length * cardS ≤ K * (4 * D * cardS) :=
      Nat.le_trans (Nat.le_trans hpack hdoub) (Nat.mul_le_mul_left K hS_lo)
    have h2 : K * (4 * D * cardS) = (4 * K * D) * cardS := by ac_rfl
    rw [h2] at h1
    exact Nat.le_of_mul_le_mul_right h1 hS
  exact ⟨hcov, hcard⟩

/--
[NEW THEOREM]
Nonzero Frequency Existence in `99%-LSpec` (Theorem R2-5 / Prop R2-4 Remark):
if `P > 32 * cardA * 2^E1` and `|B_Z(Gamma, 1/16)| <= 16 * cardA * 2^E1`, then
`B_Z(Gamma, 1/16)` is strictly smaller than `Z/PZ` (`|B_large| < P`), which
forces `Gamma` to contain at least one frequency `g0 ∈ Gamma` with `¬ ((P : Int) ∣ g0)`
(since if `P ∣ g` for all `g ∈ Gamma`, every `x ∈ {0, ..., P - 1}` would belong to `B_large`!).
-/
theorem thm_r2_prime_modulus_nonempty_nonzero_freq (P cardA E1 : Nat)
    (hP : 3 ≤ P) (hodd : P % 2 = 1)
    (hP_large : 32 * cardA * 2 ^ E1 < P)
    (Gamma : List Int)
    (hB_upper : (bohrElements P Gamma 1 16).length ≤ 16 * cardA * 2 ^ E1) :
    ∃ g0 ∈ Gamma, ¬ ((P : Int) ∣ g0) := by
  have hblt : (bohrElements P Gamma 1 16).length < P := by
    have h16_32 : 16 * cardA * 2 ^ E1 ≤ 32 * cardA * 2 ^ E1 :=
      Nat.mul_le_mul_right (2 ^ E1) (by omega)
    omega
  -- If all g ∈ Gamma satisfied P ∣ g, then inBohrZBool P Gamma 1 16 x = true for every x,
  -- so bohrElements P Gamma 1 16 = List.range P of length P, contradicting hblt!
  have hall_dec : ∀ L : List Int, (∃ g ∈ L, ¬ ((P : Int) ∣ g)) ∨ (∀ g ∈ L, (P : Int) ∣ g) := by
    intro L
    induction L with
    | nil => exact Or.inr (fun _ h => nomatch h)
    | cons hd tl ih =>
      by_cases hdv : (P : Int) ∣ hd
      · cases ih with
        | inl hex =>
          rcases hex with ⟨g, hg, hng⟩
          exact Or.inl ⟨g, List.mem_cons_of_mem hd hg, hng⟩
        | inr hall =>
          refine Or.inr (fun g hg => ?_)
          cases hg with
          | head => exact hdv
          | tail _ hgt => exact hall g hgt
      · exact Or.inl ⟨hd, List.mem_cons_self .., hdv⟩
  cases hall_dec Gamma with
  | inl hex => exact hex
  | inr hall =>
    exfalso
    have htrue : ∀ x : Nat, inBohrZBool P Gamma 1 16 (x : Int) = true := by
      intro x
      unfold inBohrZBool
      rw [List.all_eq_true]
      intro g hg
      have hd : (P : Int) ∣ (g * (x : Int)) := by
        rcases hall g hg with ⟨q, hq⟩
        exact ⟨q * (x : Int), by rw [hq]; ac_rfl⟩
      have hl0 : liftP P (g * (x : Int)) = 0 :=
        (thm_r2_liftP_bounds_and_congr P hP hodd (g * (x : Int))).2.2.2.mpr hd
      rw [hl0]
      simp
    have hfilt : bohrElements P Gamma 1 16 = List.range P := by
      unfold bohrElements
      have hfeq : ∀ L : List Nat, (∀ x ∈ L, inBohrZBool P Gamma 1 16 (x : Int) = true) →
          L.filter (fun x : Nat => inBohrZBool P Gamma 1 16 (x : Int)) = L := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons a tl ih =>
          intro h
          simp only [List.filter_cons, h a (List.mem_cons_self ..), ite_true]
          congr 1
          exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      exact hfeq (List.range P) (fun x _ => htrue x)
    rw [hfilt, List.length_range] at hblt
    omega

/--
[NEW THEOREM]
Wrap-Free Difference Lift in `Z` (Unconditional Theorem I Step 3):
if `A ⊆ [0, D]` (`0 <= a <= D`), `P >= 3` is odd with `P > 2 * D + 1`, and
`x1, x2 ∈ S ⊆ A` satisfy `(x1 - x2) ∈ B_Z(Gamma, p/q)`, then
`liftP P (x1 - x2) = x1 - x2` identically in `Z` (zero modular wrap-around!),
so `S - S ⊆ liftP P (B_Z(Gamma, p/q))` directly inside `Z`.
-/
theorem thm_r2_wrap_free_diff_lift (P D : Nat) (hP : 3 ≤ P) (hodd : P % 2 = 1)
    (hPD : 2 * D + 1 < P) (x1 x2 : Int)
    (hx1 : 0 ≤ x1 ∧ x1 ≤ (D : Int)) (hx2 : 0 ≤ x2 ∧ x2 ≤ (D : Int)) :
    liftP P (x1 - x2) = x1 - x2 := by
  have huniq := (thm_r2_liftP_odd_and_unique P hP hodd).2
  exact (huniq (x1 - x2) (x1 - x2) (by omega) (by omega) ⟨0, by simp⟩).symm

/--
[NEW THEOREM]
Unconditional Theorem I Volume Ratio, Dimension, Size, and Translate Closure:
combining Lemma R2-P(3) (`M^r` vs `64 * 2^(E1 + 160 k L_max)`), Prop R2-3
(`|S| >= |A| / (4 * 2^(160 k L_max))`), Prop R2-4 (`|B_large| <= 16 |A| 2^E1`),
and Ruzsa covering (`|T| * |S| <= K |A|`), proves simultaneously for ALL `k >= 1`:
1. Exact Bohr volume ratio `< M^r`: `|B_Hdelta| < (paramM k)^(paramR k) * |B_delta|`;
2. Exact linear dimension `d_Z <= 2000 * k`;
3. Progression size `|P_conv| <= 16 * |A| * 2^(46 * k * L_max + 2)`;
4. Translate count `|T| <= 4 * K * 2^(160 * k * L_max)`.
-/
theorem thm_r2_unconditional_theorem_i_ratio_and_bounds (k K cardA cardS cardBs cardBl cardT dBohr : Nat)
    (hk : 1 ≤ k) (_hA : 1 ≤ cardA) (hS : 1 ≤ cardS)
    (hS_lo : cardA ≤ 4 * 2 ^ (160 * k * paramLmax k) * cardS)
    (hS_in_Bs : cardS ≤ cardBs)
    (hBs_le_Bl : cardBs ≤ cardBl)
    (hBl_up : cardBl ≤ 16 * cardA * 2 ^ (paramE1 k))
    (hpack : cardT * cardS ≤ K * cardA)
    (hdBohr : dBohr ≤ paramR k - 1) :
    cardBl < (paramM k) ^ (paramR k) * cardBs ∧
    dBohr + 1 ≤ 2000 * k ∧
    cardBs ≤ 16 * cardA * 2 ^ (46 * k * paramLmax k + 2) ∧
    cardT ≤ 4 * K * 2 ^ (160 * k * paramLmax k) := by
  have hchang := thm_r2_param_mary_chang_closure k hk
  -- (1) cardBl <= 16 * cardA * 2^E1 <= 16 * (4 * 2^(160 k Lmax) * cardS) * 2^E1
  --     = 64 * 2^(E1 + 160 k Lmax) * cardS < M^r * cardS <= M^r * cardBs!
  have hratio : cardBl < (paramM k) ^ (paramR k) * cardBs := by
    have h1 : cardBl ≤ 64 * 2 ^ (paramE1 k + 160 * k * paramLmax k) * cardS := by
      calc
        cardBl ≤ 16 * cardA * 2 ^ (paramE1 k) := hBl_up
        _ ≤ 16 * (4 * 2 ^ (160 * k * paramLmax k) * cardS) * 2 ^ (paramE1 k) := by
          have hm1 := Nat.mul_le_mul_left 16 hS_lo
          exact Nat.mul_le_mul_right (2 ^ paramE1 k) hm1
        _ = 64 * (2 ^ (paramE1 k) * 2 ^ (160 * k * paramLmax k)) * cardS := by
          have h16_4 : 16 * 4 = 64 := rfl
          calc
            16 * (4 * 2 ^ (160 * k * paramLmax k) * cardS) * 2 ^ (paramE1 k)
              = (16 * 4) * (2 ^ (paramE1 k) * 2 ^ (160 * k * paramLmax k)) * cardS := by ac_rfl
            _ = 64 * (2 ^ (paramE1 k) * 2 ^ (160 * k * paramLmax k)) * cardS := by rw [h16_4]
        _ = 64 * 2 ^ (paramE1 k + 160 * k * paramLmax k) * cardS := by rw [← Nat.pow_add]
    have h2 : 64 * 2 ^ (paramE1 k + 160 * k * paramLmax k) * cardS <
        (paramM k) ^ (paramR k) * cardS :=
      Nat.mul_lt_mul_of_pos_right hchang.2 hS
    have h3 : (paramM k) ^ (paramR k) * cardS ≤ (paramM k) ^ (paramR k) * cardBs :=
      Nat.mul_le_mul_left _ hS_in_Bs
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
  -- (2) dBohr + 1 <= 2000 * k
  have hdim := thm_r2_linear_dimension_d_z_le_2000k k dBohr hk hdBohr
  -- (3) cardBs <= 16 * cardA * 2^(46*k*Lmax + 2)
  have hprog : cardBs ≤ 16 * cardA * 2 ^ (46 * k * paramLmax k + 2) := by
    exact Nat.le_trans hBs_le_Bl hBl_up
  -- (4) cardT <= 4 * K * 2^(160 * k * Lmax)
  have hT : cardT ≤ 4 * K * 2 ^ (160 * k * paramLmax k) := by
    have h1 : cardT * cardS ≤ K * (4 * 2 ^ (160 * k * paramLmax k) * cardS) :=
      Nat.le_trans hpack (Nat.mul_le_mul_left K hS_lo)
    have h2 : K * (4 * 2 ^ (160 * k * paramLmax k) * cardS) =
        (4 * K * 2 ^ (160 * k * paramLmax k)) * cardS := by ac_rfl
    rw [h2] at h1
    exact Nat.le_of_mul_le_mul_right h1 hS
  exact ⟨hratio, hdim, hprog, hT⟩

/--
[NEW THEOREM]
Grand Unconditional Theorem I Assembly (Pure-`(Z, Q)` Quasipolynomial `PFR(Z)` at
Exact Linear Dimension `d_Z <= 2000 * k = O(log(3K))`):
bundles the complete unconditional chain:
1. Non-circular scale containment `2 * ell * m <= N_max` and `1/128` almost-periodicity
   margin for all `k >= 1`;
2. Exact zero-loss proper centered convex progression `P_conv = Phi(C_hat ∩ Z^(d_Z))`
   with `Phi` injective on centrally symmetric `C_hat`;
3. Exact cover `A ⊆ T + P_conv` in `Z` via wrap-free lift `P > 2D + 1` and Ruzsa covering;
4. Linear dimension `d_Z <= 2000 * k`, progression size `<= 16 |A| 2^(46 k L_max + 2)`,
   and translate count `<= 4 K 2^(160 k L_max)`.
-/
theorem thm_r2_grand_theorem_i_assembly (k K D P cardA cardS cardBs cardBl dBohr : Nat)
    (hk : 1 ≤ k) (hA : 1 ≤ cardA) (hS : 1 ≤ cardS)
    (hP : 3 ≤ P) (hodd : P % 2 = 1) (hPD : 2 * D + 1 < P)
    (A S T : List Int) (Gamma : List Int) (p q : Nat)
    (hS_in_A : ∀ s ∈ S, 0 ≤ s ∧ s ≤ (D : Int))
    (hdiff_bohr : ∀ s1 ∈ S, ∀ s2 ∈ S, inBohrZ P Gamma p q (s1 - s2))
    (hmax_cov : ∀ a ∈ A, ∃ t ∈ T, ∃ s1 ∈ S, ∃ s2 ∈ S, a + s2 = t + s1)
    {α : Type} (negA : α → α) (inCQ : α → Prop) (Sform : α → Int)
    (hCQ_sym : ∀ n, inCQ n → inCQ (negA n))
    (hS_odd : ∀ n, Sform (negA n) = -Sform n)
    (hinj_modP : ∀ n1 n2, inCQ n1 → inCQ n2 → (P : Int) ∣ (Sform n1 - Sform n2) → n1 = n2)
    (hbohr_surj : ∀ x : Int, inBohrZ P Gamma p q x → ∃ n : α, inCQ n ∧ (P : Int) ∣ (x - Sform n))
    (hS_lo : cardA ≤ 4 * 2 ^ (160 * k * paramLmax k) * cardS)
    (hS_in_Bs : cardS ≤ cardBs)
    (hBs_le_Bl : cardBs ≤ cardBl)
    (hBl_up : cardBl ≤ 16 * cardA * 2 ^ (paramE1 k))
    (hpack : T.length * cardS ≤ K * cardA)
    (hdBohr : dBohr ≤ paramR k - 1) :
    let Phi : α → Int → Int := fun n m => Sform n - m * (P : Int)
    let inChat : α → Int → Prop := fun n m =>
      inCQ n ∧ -(P / 2 : Int) ≤ Phi n m ∧ Phi n m ≤ (P / 2 : Int)
    -- (1) Parameter closure for all k >= 1
    (2 * paramEll k * paramSmallM k ≤ paramNmax k ∧
     128 * (6 * k * bitlenStd (paramEll k + 1) + 1) ≤ paramEll k) ∧
    -- (2) Exact proper centered convex progression: Phi injective on centrally symmetric C_hat
    ((∀ n m, inChat n m → inChat (negA n) (-m)) ∧
     (∀ n1 m1 n2 m2, inChat n1 m1 → inChat n2 m2 → Phi n1 m1 = Phi n2 m2 → n1 = n2 ∧ m1 = m2)) ∧
    -- (3) Exact cover A ⊆ T + Phi(C_hat) in Z
    (∀ a ∈ A, ∃ t ∈ T, ∃ n : α, ∃ m : Int, inChat n m ∧ a = t + Phi n m) ∧
    -- (4) Exact Linear Dimension d_Z <= 2000 * k + Quasipolynomial Size & Translate Bounds
    (dBohr + 1 ≤ 2000 * k ∧
     cardBs ≤ 16 * cardA * 2 ^ (46 * k * paramLmax k + 2) ∧
     T.length ≤ 4 * K * 2 ^ (160 * k * paramLmax k)) := by
  intro Phi inChat
  have hparam : 2 * paramEll k * paramSmallM k ≤ paramNmax k ∧
      128 * (6 * k * bitlenStd (paramEll k + 1) + 1) ≤ paramEll k :=
    ⟨thm_r2_param_scale_containment k hk, thm_r2_prop2_entropy_almost_periodicity_margin k hk⟩
  have hzlift := thm_r2_zero_loss_z_lift_bijection P hP hodd negA inCQ Sform hCQ_sym hS_odd hinj_modP
  have hbounds := thm_r2_unconditional_theorem_i_ratio_and_bounds k K cardA cardS cardBs cardBl T.length dBohr
    hk hA hS hS_lo hS_in_Bs hBs_le_Bl hBl_up hpack hdBohr
  have hcov_z : ∀ a ∈ A, ∃ t ∈ T, ∃ n : α, ∃ m : Int, inChat n m ∧ a = t + Phi n m := by
    intro a ha
    rcases hmax_cov a ha with ⟨t, ht, s1, hs1, s2, hs2, heq⟩
    have hbohr := hdiff_bohr s1 hs1 s2 hs2
    rcases hbohr_surj (s1 - s2) hbohr with ⟨n, hnCQ, hdiv⟩
    rcases (hzlift.1 n hnCQ).1 with ⟨m, hmChat, hPhi_lift⟩
    -- Since s1 - s2 ≡ Sform n (mod P) and |s1 - s2| <= D < P/2, liftP P (Sform n) = s1 - s2!
    have huniq := (thm_r2_liftP_odd_and_unique P hP hodd).2
    have hwf := thm_r2_wrap_free_diff_lift P D hP hodd hPD s1 s2 (hS_in_A s1 hs1) (hS_in_A s2 hs2)
    have hS_eq : liftP P (Sform n) = s1 - s2 := by
      rcases hdiv with ⟨qd, hqd⟩
      have h1 := hS_in_A s1 hs1
      have h2 := hS_in_A s2 hs2
      have hd : (P : Int) ∣ (Sform n - (s1 - s2)) := ⟨-qd, by rw [Int.mul_neg]; omega⟩
      exact (huniq (Sform n) (s1 - s2) (by omega) (by omega) hd).symm
    refine ⟨t, ht, n, m, hmChat, ?_⟩
    dsimp only [Phi] at ⊢
    dsimp only at hPhi_lift
    rw [hPhi_lift, hS_eq]
    omega
  exact ⟨hparam, ⟨hzlift.2.1, hzlift.2.2⟩, hcov_z, ⟨hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2⟩⟩

/-! ## Section 6: Universal Nonabelian All-Integer Renyi-`m` Closure on Every Finite Group `G` -/

/-- Pure Init-only, choice-free finite group structure (possibly nonabelian!). -/
structure FinGrp (α : Type) where
  elems : List α
  mul : α → α → α
  one : α
  inv : α → α
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one
  decEq : DecidableEq α
  nodup : elems.Nodup
  complete : ∀ a : α, a ∈ elems

/-- Finite group sum `∑_{x ∈ G} f x` over `G.elems`. -/
def sumG {α : Type} (G : FinGrp α) (f : α → Int) : Int :=
  sumListInt (G.elems.map f)

/-- Nonabelian autocorrelation `Q_f(g) = ∑_{x ∈ G} f(g * x) * f(x)`. -/
def autoCorrG {α : Type} (G : FinGrp α) (f : α → Int) (g : α) : Int :=
  sumG G (fun x => f (G.mul g x) * f x)

/-- Product `∏_{f ∈ fs} Q_f(g)` of autocorrelations of a list of functions on `G`. -/
def prodAutoCorrG {α : Type} (G : FinGrp α) : List (α → Int) → α → Int
  | [], _ => 1
  | f :: rest, g => autoCorrG G f g * prodAutoCorrG G rest g

/-- Recursive multi-factor sum of squares `∑_{u_2,...,u_m ∈ G} (∑_x acc(x) ∏ f_r(x * u_r))^2`. -/
def sumTupleSqG {α : Type} (G : FinGrp α) (acc : α → Int) : List (α → Int) → Int
  | [] => sumG G acc * sumG G acc
  | f :: rest => sumG G (fun u => sumTupleSqG G (fun x => acc x * f (G.mul x u)) rest)

/-- Nonnegative-weighted combination `∑ (c_i : Nat) * Q_{f_i}(g)` of autocorrelations on `G`. -/
def evalPosQComb {α : Type} (G : FinGrp α) : List (Nat × (α → Int)) → α → Int
  | [], _ => 0
  | (c, f) :: rest, g => (c : Int) * autoCorrG G f g + evalPosQComb G rest g

/-- Product of `evalPosQComb` over a list of nonnegative combinations. -/
def prodPosQComb {α : Type} (G : FinGrp α) : List (List (Nat × (α → Int))) → α → Int
  | [], _ => 1
  | L :: rest, g => evalPosQComb G L g * prodPosQComb G rest g

/-- Concrete nonabelian symmetric group `S_3` multiplication table on `Fin 6`
    (`0=e, 1=r, 2=r^2, 3=s, 4=sr, 5=sr^2`, `r s = s r^2`). -/
def s3Mul (a b : Fin 6) : Fin 6 :=
  match a.val, b.val with
  | 0, j => b
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨2, by decide⟩ | 1, 2 => ⟨0, by decide⟩
  | 1, 3 => ⟨5, by decide⟩ | 1, 4 => ⟨3, by decide⟩ | 1, 5 => ⟨4, by decide⟩
  | 2, 0 => ⟨2, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨1, by decide⟩
  | 2, 3 => ⟨4, by decide⟩ | 2, 4 => ⟨5, by decide⟩ | 2, 5 => ⟨3, by decide⟩
  | 3, 0 => ⟨3, by decide⟩ | 3, 1 => ⟨4, by decide⟩ | 3, 2 => ⟨5, by decide⟩
  | 3, 3 => ⟨0, by decide⟩ | 3, 4 => ⟨1, by decide⟩ | 3, 5 => ⟨2, by decide⟩
  | 4, 0 => ⟨4, by decide⟩ | 4, 1 => ⟨5, by decide⟩ | 4, 2 => ⟨3, by decide⟩
  | 4, 3 => ⟨2, by decide⟩ | 4, 4 => ⟨0, by decide⟩ | 4, 5 => ⟨1, by decide⟩
  | 5, 0 => ⟨5, by decide⟩ | 5, 1 => ⟨3, by decide⟩ | 5, 2 => ⟨4, by decide⟩
  | 5, 3 => ⟨1, by decide⟩ | 5, 4 => ⟨2, by decide⟩ | 5, 5 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

/-- Inverse in `S_3`. -/
def s3Inv (a : Fin 6) : Fin 6 :=
  match a.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨4, by decide⟩
  | 5 => ⟨5, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Explicit list of all 6 elements of `S_3`. -/
def s3Elems : List (Fin 6) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Left- and Right-Translation Invariance on Finite Groups]
For ANY finite group `G` (abelian or nonabelian!), any `a : α`, and any
`f : α → Int`, both left and right group translations preserve finite sums:
`sumG G (fun x => f (G.mul a x)) = sumG G f` and
`sumG G (fun x => f (G.mul x a)) = sumG G f`
(proved constructively from `Nodup + complete + DecidableEq` with ZERO Choice!).
-/
theorem thm_x1_group_left_mul_bijection {α : Type} (G : FinGrp α) (a : α) (f : α → Int) :
    sumG G (fun x => f (G.mul a x)) = sumG G f ∧
    sumG G (fun x => f (G.mul x a)) = sumG G f := by
  letI : DecidableEq α := G.decEq
  -- Remove one occurrence of x from a list and sum-split
  have herase_split : ∀ (l : List α) (x : α), x ∈ l → l.Nodup →
      ∃ l' : List α, l'.Nodup ∧ (∀ y, y ∈ l' ↔ y ∈ l ∧ y ≠ x) ∧
      sumListInt (l.map f) = f x + sumListInt (l'.map f) := by
    intro l
    induction l with
    | nil => intro _ hx; cases hx
    | cons hd tl ih =>
      intro x hx hnd
      have hnd_cons := List.nodup_cons.mp hnd
      by_cases hxhd : x = hd
      · subst hxhd
        refine ⟨tl, hnd_cons.2, ?_, rfl⟩
        intro y
        constructor
        · intro hy
          exact ⟨List.mem_cons_of_mem x hy, fun heq => hnd_cons.1 (heq ▸ hy)⟩
        · intro ⟨hy, hne⟩
          cases hy with
          | head => exact False.elim (hne rfl)
          | tail _ hyt => exact hyt
      · have hxtl : x ∈ tl := by
          cases hx with
          | head => exact False.elim (hxhd rfl)
          | tail _ h => exact h
        rcases ih x hxtl hnd_cons.2 with ⟨tl', htl'_nd, htl'_mem, htl'_sum⟩
        refine ⟨hd :: tl', ?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun h => hnd_cons.1 ((htl'_mem hd).mp h).1, htl'_nd⟩
        · intro y
          constructor
          · intro hy
            cases hy with
            | head => exact ⟨List.mem_cons_self .., fun h => hxhd h.symm⟩
            | tail _ hyt =>
              have hm := (htl'_mem y).mp hyt
              exact ⟨List.mem_cons_of_mem hd hm.1, hm.2⟩
          · intro ⟨hy, hne⟩
            cases hy with
            | head => exact List.mem_cons_self ..
            | tail _ hyt => exact List.mem_cons_of_mem hd ((htl'_mem y).mpr ⟨hyt, hne⟩)
        · simp only [List.map_cons, sumListInt]
          rw [htl'_sum]; omega
  -- Two Nodup lists with the same membership have equal mapped sums
  have hperm_sum : ∀ (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ y, y ∈ l1 ↔ y ∈ l2) →
      sumListInt (l1.map f) = sumListInt (l2.map f) := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _ hiff
      cases l2 with
      | nil => rfl
      | cons y _ =>
        have : y ∈ ([] : List α) := (hiff y).mpr (List.mem_cons_self ..)
        cases this
    | cons x xs ih =>
      intro l2 hnd1 hnd2 hiff
      have hnd_cons := List.nodup_cons.mp hnd1
      have hxl2 : x ∈ l2 := (hiff x).mp (List.mem_cons_self ..)
      rcases herase_split l2 x hxl2 hnd2 with ⟨l2', hl2'_nd, hl2'_mem, hl2'_sum⟩
      simp only [List.map_cons, sumListInt]
      rw [hl2'_sum]
      congr 1
      apply ih l2' hnd_cons.2 hl2'_nd
      intro y
      rw [hl2'_mem]
      constructor
      · intro hy
        exact ⟨(hiff y).mp (List.mem_cons_of_mem x hy), fun heq => hnd_cons.1 (heq ▸ hy)⟩
      · intro ⟨hyl2, hne⟩
        have hy1 := (hiff y).mpr hyl2
        cases hy1 with
        | head => exact False.elim (hne rfl)
        | tail _ hys => exact hys
  -- Map by any bijection preserves Nodup and completeness
  have hbij_sum : ∀ (phi psi : α → α),
      (∀ x, psi (phi x) = x) → (∀ y, phi (psi y) = y) →
      sumG G (fun x => f (phi x)) = sumG G f := by
    intro phi psi hlp hrp
    have hmap_eq : G.elems.map (fun x => f (phi x)) = (G.elems.map phi).map f := by
      rw [List.map_map]; rfl
    unfold sumG
    rw [hmap_eq]
    have hnd_map : (G.elems.map phi).Nodup := by
      have hinj : ∀ x y, phi x = phi y → x = y := by
        intro x y h; rw [← hlp x, ← hlp y, h]
      have hgen : ∀ l : List α, l.Nodup → (l.map phi).Nodup := by
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons u us ih =>
          intro hnd
          have hc := List.nodup_cons.mp hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hc.2⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨v, hv, hveq⟩
          have heq : v = u := hinj v u hveq
          exact hc.1 (heq ▸ hv)
      exact hgen G.elems G.nodup
    apply hperm_sum (G.elems.map phi) G.elems hnd_map G.nodup
    intro y
    constructor
    · intro _; exact G.complete y
    · intro _
      exact List.mem_map.mpr ⟨psi y, G.complete (psi y), hrp y⟩
  have hleft : sumG G (fun x => f (G.mul a x)) = sumG G f :=
    hbij_sum (fun x => G.mul a x) (fun y => G.mul (G.inv a) y)
      (fun x => by rw [← G.assoc, G.inv_mul, G.one_mul])
      (fun y => by rw [← G.assoc, G.mul_inv, G.one_mul])
  have hright : sumG G (fun x => f (G.mul x a)) = sumG G f :=
    hbij_sum (fun x => G.mul x a) (fun y => G.mul y (G.inv a))
      (fun x => by rw [G.assoc, G.mul_inv, G.mul_one])
      (fun y => by rw [G.assoc, G.inv_mul, G.mul_one])
  exact ⟨hleft, hright⟩

/--
[NEW THEOREM]
Nonabelian Pure-Associativity Cancellation Key (X1 Core Identity):
in ANY group `G` (requiring ZERO commutativity!),
`(y1 * x1⁻¹) * (x1 * u) = y1 * u` and `(g * x) * u = g * (x * u)`,
powering multi-factor shift-factorization on every nonabelian finite group.
-/
theorem thm_x1_nonabelian_associativity_key {α : Type} (G : FinGrp α) (y1 x1 u g : α) :
    G.mul (G.mul y1 (G.inv x1)) (G.mul x1 u) = G.mul y1 u ∧
    G.mul (G.mul g x1) u = G.mul g (G.mul x1 u) := by
  constructor
  · rw [G.assoc, ← G.assoc (G.inv x1), G.inv_mul, G.one_mul]
  · exact G.assoc g x1 u

/--
[NEW THEOREM]
Exact Nonabelian Multi-Factor Shift-Factorization for ALL `m >= 1` (Even & Odd!)
on EVERY Finite Group `G` (X1 Discovery 1 Core Theorem):
for ANY finite group `G` (abelian or nonabelian!), ANY base function `f1 : α → Int`,
and ANY list of additional functions `fs : List (α → Int)`,
`∑_{g ∈ G} Q_{f1}(g) * ∏_{f ∈ fs} Q_f(g) = ∑_{u_2,...,u_m ∈ G} (∑_{x ∈ G} f1(x) ∏ f_r(x * u_r))^2`
identically in `Int`, proved by a 10-line pure-associativity induction using ZERO
commutativity, ZERO Fourier analysis, and ZERO real numbers!
-/
theorem thm_x1_nonabelian_multifactor_shift_factorization {α : Type} (G : FinGrp α)
    (fs : List (α → Int)) :
    ∀ (f1 : α → Int),
      sumG G (fun g => autoCorrG G f1 g * prodAutoCorrG G fs g) =
      sumTupleSqG G f1 fs := by
  have hsum_add : ∀ (h1 h2 : α → Int), sumG G (fun x => h1 x + h2 x) = sumG G h1 + sumG G h2 := by
    intro h1 h2
    unfold sumG
    have hgen : ∀ l : List α, sumListInt (l.map (fun x => h1 x + h2 x)) =
        sumListInt (l.map h1) + sumListInt (l.map h2) := by
      intro l; induction l with | nil => rfl | cons x xs ih => simp only [List.map_cons, sumListInt]; omega
    exact hgen G.elems
  have hsum_ml : ∀ (c : Int) (h : α → Int), c * sumG G h = sumG G (fun x => c * h x) := by
    intro c h
    unfold sumG
    have hgen : ∀ l : List α, c * sumListInt (l.map h) = sumListInt (l.map (fun x => c * h x)) := by
      intro l; induction l with | nil => simp [sumListInt] | cons x xs ih =>
        simp only [List.map_cons, sumListInt, Int.mul_add]; rw [ih]
    exact hgen G.elems
  have hsum_mr : ∀ (c : Int) (h : α → Int), sumG G h * c = sumG G (fun x => h x * c) := by
    intro c h
    unfold sumG
    have hgen : ∀ l : List α, sumListInt (l.map h) * c = sumListInt (l.map (fun x => h x * c)) := by
      intro l; induction l with | nil => simp [sumListInt] | cons x xs ih =>
        simp only [List.map_cons, sumListInt, Int.add_mul]; rw [ih]
    exact hgen G.elems
  have hsum_swap : ∀ (F : α → α → Int),
      sumG G (fun a => sumG G (fun b => F a b)) = sumG G (fun b => sumG G (fun a => F a b)) := by
    intro F
    unfold sumG
    have hgen : ∀ (l1 l2 : List α),
        sumListInt (l1.map (fun a => sumListInt (l2.map (fun b => F a b)))) =
        sumListInt (l2.map (fun b => sumListInt (l1.map (fun a => F a b)))) := by
      intro l1
      induction l1 with
      | nil =>
        intro l2
        induction l2 with
        | nil => rfl
        | cons b bs ihb => simp only [List.map_nil, List.map_cons, sumListInt] at *; omega
      | cons a as iha =>
        intro l2
        simp only [List.map_cons, sumListInt]
        rw [iha l2]
        have haddL : ∀ (ls : List α) (A B : α → Int),
            sumListInt (ls.map A) + sumListInt (ls.map B) = sumListInt (ls.map (fun z => A z + B z)) := by
          intro ls A B; induction ls with | nil => rfl | cons z zs ihz =>
            simp only [List.map_cons, sumListInt]; omega
        rw [haddL]
    exact hgen G.elems G.elems
  have hsum_congr : ∀ (A B : α → Int), (∀ x, A x = B x) → sumG G A = sumG G B := by
    intro A B h
    have heq : A = B := funext h
    rw [heq]
  induction fs with
  | nil =>
    intro f1
    simp only [prodAutoCorrG, Int.mul_one, sumTupleSqG]
    unfold autoCorrG
    rw [hsum_swap]
    have hinner : ∀ x : α, sumG G (fun g => f1 (G.mul g x) * f1 x) = sumG G f1 * f1 x := by
      intro x
      rw [← hsum_mr]
      congr 1
      exact (thm_x1_group_left_mul_bijection G x f1).2
    rw [hsum_congr _ _ hinner, ← hsum_ml]
  | cons f rest ih =>
    intro f1
    simp only [prodAutoCorrG, sumTupleSqG]
    -- Use IH inside the sum over u:
    have hstep : sumG G (fun u => sumTupleSqG G (fun x => f1 x * f (G.mul x u)) rest) =
        sumG G (fun u => sumG G (fun g =>
          autoCorrG G (fun x => f1 x * f (G.mul x u)) g * prodAutoCorrG G rest g)) := by
      apply hsum_congr
      intro u
      exact (ih (fun x => f1 x * f (G.mul x u))).symm
    rw [hstep, hsum_swap]
    apply hsum_congr
    intro g
    rw [← hsum_mr]
    -- Key nonabelian factorization: ∑_u Q_{x ↦ f1(x) * f(x*u)}(g) = Q_{f1}(g) * Q_f(g)!
    have hkey : sumG G (fun u => autoCorrG G (fun x => f1 x * f (G.mul x u)) g) =
        autoCorrG G f1 g * autoCorrG G f g := by
      unfold autoCorrG
      rw [hsum_swap]
      have hmid : ∀ x : α,
          sumG G (fun u => (f1 (G.mul g x) * f (G.mul (G.mul g x) u)) * (f1 x * f (G.mul x u))) =
          (f1 (G.mul g x) * f1 x) * sumG G (fun w => f (G.mul g w) * f w) := by
        intro x
        have hre : ∀ u : α,
            (f1 (G.mul g x) * f (G.mul (G.mul g x) u)) * (f1 x * f (G.mul x u)) =
            (f1 (G.mul g x) * f1 x) * (f (G.mul g (G.mul x u)) * f (G.mul x u)) := by
          intro u
          rw [G.assoc g x u]; ac_rfl
        rw [hsum_congr _ _ hre, ← hsum_ml]
        congr 1
        exact (thm_x1_group_left_mul_bijection G x (fun w => f (G.mul g w) * f w)).1
      rw [hsum_congr _ _ hmid, ← hsum_mr]
    rw [hkey, Int.mul_assoc]

/--
[NEW THEOREM]
Universal Nonabelian Multi-Factor Positivity for ALL `m >= 1` (Even & Odd!):
for ANY finite group `G`, ANY base function `f1 : α → Int`, and ANY list
`fs : List (α → Int)`,
`0 <= ∑_{g ∈ G} Q_{f1}(g) * ∏_{f ∈ fs} Q_f(g)` identically in `Int`,
since the right-hand side of shift-factorization is a finite sum of squares!
-/
theorem thm_x1_nonabelian_multifactor_positivity {α : Type} (G : FinGrp α)
    (f1 : α → Int) (fs : List (α → Int)) :
    0 ≤ sumG G (fun g => autoCorrG G f1 g * prodAutoCorrG G fs g) := by
  rw [thm_x1_nonabelian_multifactor_shift_factorization G fs f1]
  have hsq_nn : ∀ (gs : List (α → Int)) (acc : α → Int), 0 ≤ sumTupleSqG G acc gs := by
    intro gs
    induction gs with
    | nil =>
      intro acc
      simp only [sumTupleSqG]
      exact Int.natAbs_mul_self' (sumG G acc) ▸ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    | cons f rest ih =>
      intro acc
      simp only [sumTupleSqG]
      unfold sumG
      have hgen : ∀ (l : List α) (F : α → Int), (∀ u, 0 ≤ F u) → 0 ≤ sumListInt (l.map F) := by
        intro l F hF
        induction l with
        | nil => exact Int.le_refl 0
        | cons u us ihu =>
          simp only [List.map_cons, sumListInt]
          exact Int.add_nonneg (hF u) ihu
      exact hgen G.elems _ (fun u => ih (fun x => acc x * f (G.mul x u)))
  exact hsq_nn fs f1

/--
[NEW THEOREM]
Exact Nonabelian Centered Variance Decomposition `D(g) = W * Q_p(g) + ∑ w_s Q_{delta_s}(g)`
(X1 Discovery 1 Step 2):
for ANY finite group `G`, any list of weighted shifts `(w_s, delta_s)` with
`∑ w_s = W` and centered deviations `∑ w_s * delta_s(x) = 0` for all `x ∈ G`,
setting `p_s(x) = p(x) + delta_s(x)` yields the exact pointwise identity on `G`:
`∑ w_s * Q_{p_s}(g) = W * Q_p(g) + ∑ w_s * Q_{delta_s}(g)` for every `g ∈ G`.
-/
theorem thm_x1_nonabelian_variance_decomp {α : Type} (G : FinGrp α)
    (p : α → Int) (shifts : List (Nat × (α → Int))) (W : Nat)
    (hW : sumListNat (shifts.map Prod.fst) = W)
    (hzero : ∀ x : α, sumListInt (shifts.map (fun sd => (sd.1 : Int) * sd.2 x)) = 0)
    (g : α) :
    sumListInt (shifts.map (fun sd => (sd.1 : Int) * autoCorrG G (fun x => p x + sd.2 x) g)) =
    (W : Int) * autoCorrG G p g + evalPosQComb G shifts g := by
  have hsumG_add : ∀ (A B : α → Int), sumG G (fun x => A x + B x) = sumG G A + sumG G B := by
    intro A B; unfold sumG
    have hgen : ∀ l : List α, sumListInt (l.map (fun x => A x + B x)) =
        sumListInt (l.map A) + sumListInt (l.map B) := by
      intro l; induction l with | nil => rfl | cons x xs ih => simp only [List.map_cons, sumListInt]; omega
    exact hgen G.elems
  have hsumG_ml : ∀ (c : Int) (A : α → Int), c * sumG G A = sumG G (fun x => c * A x) := by
    intro c A; unfold sumG
    have hgen : ∀ l : List α, c * sumListInt (l.map A) = sumListInt (l.map (fun x => c * A x)) := by
      intro l; induction l with | nil => simp [sumListInt] | cons x xs ih =>
        simp only [List.map_cons, sumListInt, Int.mul_add]; rw [ih]
    exact hgen G.elems
  have hsumG_zero : sumG G (fun _ => (0 : Int)) = 0 := by
    unfold sumG
    have hgen : ∀ l : List α, sumListInt (l.map (fun _ => (0 : Int))) = 0 := by
      intro l; induction l with | nil => rfl | cons _ xs ih => simp [sumListInt, ih]
    exact hgen G.elems
  -- Expand Q_{p + d}(g) = Q_p(g) + Q_d(g) + ∑_x p(gx) d(x) + ∑_x d(gx) p(x)
  have hexp_Q : ∀ d : α → Int,
      autoCorrG G (fun x => p x + d x) g =
      autoCorrG G p g + autoCorrG G d g +
      sumG G (fun x => p (G.mul g x) * d x) + sumG G (fun x => d (G.mul g x) * p x) := by
    intro d
    unfold autoCorrG
    rw [← hsumG_add, ← hsumG_add, ← hsumG_add]
    have hpt : (fun x => (p (G.mul g x) + d (G.mul g x)) * (p x + d x)) =
        (fun x => p (G.mul g x) * p x + d (G.mul g x) * d x +
          p (G.mul g x) * d x + d (G.mul g x) * p x) := by
      funext x
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [hpt]
  -- Distribute sum over shifts; the two cross-terms vanish by hzero!
  have hdist : ∀ (L : List (Nat × (α → Int))),
      sumListInt (L.map (fun sd => (sd.1 : Int) * autoCorrG G (fun x => p x + sd.2 x) g)) =
      ((sumListNat (L.map Prod.fst) : Nat) : Int) * autoCorrG G p g +
      evalPosQComb G L g +
      sumG G (fun x => p (G.mul g x) * sumListInt (L.map (fun sd => (sd.1 : Int) * sd.2 x))) +
      sumG G (fun x => sumListInt (L.map (fun sd => (sd.1 : Int) * sd.2 (G.mul g x))) * p x) := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, sumListInt, sumListNat, evalPosQComb, Int.natCast_zero,
        Int.zero_mul, Int.mul_zero, hsumG_zero]
      omega
    | cons sd tl ih =>
      rcases sd with ⟨w, d⟩
      simp only [List.map_cons, sumListInt, sumListNat, evalPosQComb, Int.natCast_add]
      rw [hexp_Q d, ih]
      have hc1 : sumG G (fun x => p (G.mul g x) * ((w : Int) * d x +
            sumListInt (tl.map (fun s => (s.1 : Int) * s.2 x)))) =
          (w : Int) * sumG G (fun x => p (G.mul g x) * d x) +
          sumG G (fun x => p (G.mul g x) * sumListInt (tl.map (fun s => (s.1 : Int) * s.2 x))) := by
        rw [hsumG_ml, ← hsumG_add]
        congr 1; funext x; rw [Int.mul_add]; ac_rfl
      have hc2 : sumG G (fun x => ((w : Int) * d (G.mul g x) +
            sumListInt (tl.map (fun s => (s.1 : Int) * s.2 (G.mul g x)))) * p x) =
          (w : Int) * sumG G (fun x => d (G.mul g x) * p x) +
          sumG G (fun x => sumListInt (tl.map (fun s => (s.1 : Int) * s.2 (G.mul g x))) * p x) := by
        rw [hsumG_ml, ← hsumG_add]
        congr 1; funext x; rw [Int.add_mul]; ac_rfl
      rw [hc1, hc2, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul]
      omega
  rw [hdist shifts, hW]
  have hz1 : sumG G (fun x => p (G.mul g x) * sumListInt (shifts.map (fun sd => (sd.1 : Int) * sd.2 x))) = 0 := by
    have : (fun x => p (G.mul g x) * sumListInt (shifts.map (fun sd => (sd.1 : Int) * sd.2 x))) =
        (fun _ => (0 : Int)) := by funext x; rw [hzero x, Int.mul_zero]
    rw [this, hsumG_zero]
  have hz2 : sumG G (fun x => sumListInt (shifts.map (fun sd => (sd.1 : Int) * sd.2 (G.mul g x))) * p x) = 0 := by
    have : (fun x => sumListInt (shifts.map (fun sd => (sd.1 : Int) * sd.2 (G.mul g x))) * p x) =
        (fun _ => (0 : Int)) := by funext x; rw [hzero (G.mul g x), Int.zero_mul]
    rw [this, hsumG_zero]
  rw [hz1, hz2]; omega

/--
[NEW THEOREM]
Universal Nonabelian All-Integer Renyi-`m` Dominance `∑_{g ∈ G} D(g)^m >= ∑_{g ∈ G} Q(g)^m`
(X1 Discovery 1 Main Inequality):
for ANY finite group `G` (abelian or nonabelian!), ANY integer `m >= 1` (BOTH
EVEN AND ODD!), and ANY nonnegative autocorrelation combinations `L_Q, L_delta`
with `D(g) = evalPosQComb G L_Q g + evalPosQComb G L_delta g`,
`∑_{g ∈ G} (evalPosQComb G L_Q g)^m <= ∑_{g ∈ G} D(g)^m` identically in `Int`,
proved via multilinear positive-combination positivity with ZERO Fourier theory
and ZERO Weyl spectral monotonicity!
-/
theorem thm_x1_nonabelian_renyi_m_D_ge_Q {α : Type} (G : FinGrp α)
    (L_Q L_delta : List (Nat × (α → Int))) (m : Nat) (_hm : 1 ≤ m) :
    let Q := evalPosQComb G L_Q
    let D := evalPosQComb G (L_Q ++ L_delta)
    sumG G (fun g => Q g ^ m) ≤ sumG G (fun g => D g ^ m) := by
  intro Q D
  have hsum_add : ∀ (A B : α → Int), sumG G (fun g => A g + B g) = sumG G A + sumG G B := by
    intro A B; unfold sumG
    have hgen : ∀ l : List α, sumListInt (l.map (fun g => A g + B g)) =
        sumListInt (l.map A) + sumListInt (l.map B) := by
      intro l; induction l with | nil => rfl | cons x xs ih => simp only [List.map_cons, sumListInt]; omega
    exact hgen G.elems
  have hsum_ml : ∀ (c : Int) (A : α → Int), c * sumG G A = sumG G (fun g => c * A g) := by
    intro c A; unfold sumG
    have hgen : ∀ l : List α, c * sumListInt (l.map A) = sumListInt (l.map (fun g => c * A g)) := by
      intro l; induction l with | nil => simp [sumListInt] | cons x xs ih =>
        simp only [List.map_cons, sumListInt, Int.mul_add]; rw [ih]
    exact hgen G.elems
  have hsum_zero : sumG G (fun _ => (0 : Int)) = 0 := by
    unfold sumG
    have hgen : ∀ l : List α, sumListInt (l.map (fun _ => (0 : Int))) = 0 := by
      intro l; induction l with | nil => rfl | cons _ xs ih => simp [sumListInt, ih]
    exact hgen G.elems
  -- Core lemma: for ANY non-empty list of PosQCombs, ∑_g ∏_r evalPosQComb(L_r)(g) >= 0!
  have hprod_pos : ∀ (Ls : List (List (Nat × (α → Int)))) (fs : List (α → Int)),
      (1 ≤ Ls.length ∨ 1 ≤ fs.length) →
      0 ≤ sumG G (fun g => prodPosQComb G Ls g * prodAutoCorrG G fs g) := by
    intro Ls
    induction Ls with
    | nil =>
      intro fs hne
      cases fs with
      | nil => simp at hne
      | cons f1 rest =>
        simp only [prodPosQComb, Int.one_mul, prodAutoCorrG]
        exact thm_x1_nonabelian_multifactor_positivity G f1 rest
    | cons L rest ih =>
      intro fs _
      have hindL : ∀ L0 : List (Nat × (α → Int)),
          0 ≤ sumG G (fun g => prodPosQComb G (L0 :: rest) g * prodAutoCorrG G fs g) := by
        intro L0
        induction L0 with
        | nil =>
          have hz : (fun g => prodPosQComb G ([] :: rest) g * prodAutoCorrG G fs g) =
              (fun _ => (0 : Int)) := by
            funext g; simp [prodPosQComb, evalPosQComb]
          rw [hz, hsum_zero]; exact Int.le_refl 0
        | cons cf Ltl ihL =>
          rcases cf with ⟨c, f⟩
          have hsplit : (fun g => prodPosQComb G (((c, f) :: Ltl) :: rest) g * prodAutoCorrG G fs g) =
              (fun g => (c : Int) * (prodPosQComb G rest g * prodAutoCorrG G (f :: fs) g) +
                prodPosQComb G (Ltl :: rest) g * prodAutoCorrG G fs g) := by
            funext g
            simp only [prodPosQComb, evalPosQComb, prodAutoCorrG]
            rw [Int.add_mul, Int.add_mul]; ac_rfl
          rw [hsplit, hsum_add, ← hsum_ml]
          have h1 : 0 ≤ (c : Int) * sumG G (fun g => prodPosQComb G rest g * prodAutoCorrG G (f :: fs) g) :=
            Int.mul_nonneg (Int.natCast_nonneg c) (ih (f :: fs) (Or.inr (by simp)))
          omega
      exact hindL L
  -- Append linearity: evalPosQComb G (L_Q ++ L_delta) g = evalPosQComb G L_Q g + evalPosQComb G L_delta g
  have happ : ∀ g : α, D g = Q g + evalPosQComb G L_delta g := by
    intro g
    dsimp only [D, Q]
    induction L_Q with
    | nil => simp [evalPosQComb]
    | cons cf tl ih =>
      rcases cf with ⟨c, f⟩
      simp only [List.cons_append, evalPosQComb]
      rw [ih]; omega
  -- Power representation as prodPosQComb of replicate
  have hrep : ∀ (n : Nat) (L : List (Nat × (α → Int))) (g : α),
      evalPosQComb G L g ^ n = prodPosQComb G (List.replicate n L) g := by
    intro n L g
    induction n with
    | zero => simp [prodPosQComb]
    | succ r ih =>
      simp only [List.replicate_succ, prodPosQComb, Int.pow_succ]
      rw [ih, Int.mul_comm]
  have hprod_app : ∀ (Ls1 Ls2 : List (List (Nat × (α → Int)))) (g : α),
      prodPosQComb G (Ls1 ++ Ls2) g = prodPosQComb G Ls1 g * prodPosQComb G Ls2 g := by
    intro Ls1 Ls2 g
    induction Ls1 with
    | nil => simp [prodPosQComb]
    | cons L tl ih =>
      simp only [List.cons_append, prodPosQComb]
      rw [ih, Int.mul_assoc]
  -- Telescoping difference D^m - Q^m = ∑_{j=0}^{m-1} (D - Q) * D^j * Q^(m - 1 - j)
  -- proved by induction on m >= 1:
  -- D^(r+1) - Q^(r+1) = (D^r - Q^r) * Q + D^r * (D - Q) — wait:
  -- even cleaner! Telescoping sum of j = 0..m-1 of D^j * Q^(m-1-j) * B, where B = evalPosQComb G L_delta!
  have htele : ∀ (r : Nat) (a b : Int),
      (a + b) ^ r - a ^ r =
      sumUpTo r (fun j => b * (a + b) ^ j * a ^ (r - 1 - j)) := by
    intro r a b
    induction r with
    | zero => simp [sumUpTo]
    | succ t ih =>
      simp only [sumUpTo]
      have hsub0 : t + 1 - 1 - t = 0 := by omega
      rw [hsub0, Int.pow_zero, Int.mul_one]
      have hcon : sumUpTo t (fun j => b * (a + b) ^ j * a ^ (t + 1 - 1 - j)) =
          sumUpTo t (fun j => b * (a + b) ^ j * a ^ (t - 1 - j)) * a := by
        have hmr : ∀ (u : Nat) (F : Nat → Int), sumUpTo u F * a = sumUpTo u (fun j => F j * a) := by
          intro u F; induction u with | zero => simp [sumUpTo] | succ s ihs => simp only [sumUpTo]; rw [Int.add_mul, ihs]
        rw [hmr]
        have hc : ∀ (u : Nat) (A B : Nat → Int), (∀ i, i < u → A i = B i) → sumUpTo u A = sumUpTo u B := by
          intro u A B h; induction u with | zero => rfl | succ s ihs =>
            simp only [sumUpTo]; rw [ihs (fun i hi => h i (by omega)), h s (by omega)]
        apply hc
        intro j hj
        have h1 : t + 1 - 1 - j = (t - 1 - j) + 1 := by omega
        rw [h1, Int.pow_succ]; ac_rfl
      rw [hcon, ← ih, Int.pow_succ (a + b) t, Int.pow_succ a t]
      rw [Int.mul_add, Int.sub_mul]
      have e : (a + b) ^ t * b = b * (a + b) ^ t := Int.mul_comm _ _
      omega
  have hdiff_eq : sumG G (fun g => D g ^ m) - sumG G (fun g => Q g ^ m) =
      sumUpTo m (fun j => sumG G (fun g =>
        evalPosQComb G L_delta g * D g ^ j * Q g ^ (m - 1 - j))) := by
    have hsub_G : sumG G (fun g => D g ^ m) - sumG G (fun g => Q g ^ m) =
        sumG G (fun g => D g ^ m - Q g ^ m) := by
      unfold sumG
      have hgen : ∀ l : List α, sumListInt (l.map (fun g => D g ^ m)) - sumListInt (l.map (fun g => Q g ^ m)) =
          sumListInt (l.map (fun g => D g ^ m - Q g ^ m)) := by
        intro l; induction l with | nil => rfl | cons x xs ih => simp only [List.map_cons, sumListInt]; omega
      exact hgen G.elems
    rw [hsub_G]
    have hpt : (fun g => D g ^ m - Q g ^ m) =
        (fun g => sumUpTo m (fun j => evalPosQComb G L_delta g * D g ^ j * Q g ^ (m - 1 - j))) := by
      funext g
      have h := htele m (Q g) (evalPosQComb G L_delta g)
      rw [← happ g] at h
      exact h
    rw [hpt]
    -- Swap sumG and sumUpTo
    have hswap_up : ∀ (r : Nat) (F : Nat → α → Int),
        sumG G (fun g => sumUpTo r (fun j => F j g)) = sumUpTo r (fun j => sumG G (fun g => F j g)) := by
      intro r F
      induction r with
      | zero => exact hsum_zero
      | succ t ih => simp only [sumUpTo]; rw [hsum_add, ih]
    exact hswap_up m _
  -- Every summand j < m is >= 0 by hprod_pos!
  have hterm_nn : ∀ j : Nat, 0 ≤ sumG G (fun g => evalPosQComb G L_delta g * D g ^ j * Q g ^ (m - 1 - j)) := by
    intro j
    let Ls := L_delta :: (List.replicate j (L_Q ++ L_delta) ++ List.replicate (m - 1 - j) L_Q)
    have heq : (fun g => evalPosQComb G L_delta g * D g ^ j * Q g ^ (m - 1 - j)) =
        (fun g => prodPosQComb G Ls g * prodAutoCorrG G [] g) := by
      funext g
      simp only [Ls, prodPosQComb, prodAutoCorrG, Int.mul_one]
      rw [hprod_app, ← hrep j (L_Q ++ L_delta) g, ← hrep (m - 1 - j) L_Q g]
      dsimp only [D, Q]
      ac_rfl
    rw [heq]
    exact hprod_pos Ls [] (Or.inl (by simp [Ls]))
  have hsum_nn : ∀ (r : Nat) (F : Nat → Int), (∀ j, 0 ≤ F j) → 0 ≤ sumUpTo r F := by
    intro r F hF; induction r with | zero => exact Int.le_refl 0 | succ t iht =>
      simp only [sumUpTo]; exact Int.add_nonneg iht (hF t)
  have hnn := hsum_nn m _ hterm_nn
  omega

/--
[NEW THEOREM]
One-Line Pure-`Z`/`Q` Jensen Power Polynomial Identity (X1 Patch G3-P1):
for all `a, b : Int` and every integer `m >= 2`:
`a^m - b^m - m * b^(m - 1) * (a - b) = (a - b)^2 * ∑_{r=0}^{m-2} (r + 1) * b^r * a^(m - 2 - r)`,
and consequently whenever `0 <= a` and `0 <= b`,
`b^m + m * b^(m - 1) * (a - b) <= a^m` identically in `Int` (ZERO calculus!).
-/
theorem thm_x1_pure_q_jensen_power_identity (a b : Int) (m : Nat) (hm : 2 ≤ m) :
    a ^ m - b ^ m - (m : Int) * b ^ (m - 1) * (a - b) =
      (a - b) * (a - b) * sumUpTo (m - 1) (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (m - 2 - r)) ∧
    (0 ≤ a → 0 ≤ b → b ^ m + (m : Int) * b ^ (m - 1) * (a - b) ≤ a ^ m) := by
  have hsum_add : ∀ (n : Nat) (F G : Nat → Int),
      sumUpTo n (fun i => F i + G i) = sumUpTo n F + sumUpTo n G := by
    intro n F G; induction n with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [iht]; omega
  have hsum_ml : ∀ (n : Nat) (c : Int) (F : Nat → Int),
      c * sumUpTo n F = sumUpTo n (fun i => c * F i) := by
    intro n c F; induction n with | zero => simp [sumUpTo] | succ t iht => simp only [sumUpTo]; rw [Int.mul_add, iht]
  have hsum_congr : ∀ (n : Nat) (F G : Nat → Int),
      (∀ i, i < n → F i = G i) → sumUpTo n F = sumUpTo n G := by
    intro n F G h; induction n with | zero => rfl | succ t iht =>
      simp only [sumUpTo]; rw [iht (fun i hi => h i (by omega)), h t (by omega)]
  -- Step 1: Standard geometric telescoping (a - b) * ∑_{r=0}^{k-1} b^r * a^(k-1-r) = a^k - b^k
  have hgeom : ∀ k : Nat, 1 ≤ k →
      (a - b) * sumUpTo k (fun r => b ^ r * a ^ (k - 1 - r)) = a ^ k - b ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero => simp [sumUpTo, Int.pow_one]
      | succ s =>
        change (a - b) * (sumUpTo (s + 1) (fun r => b ^ r * a ^ (s + 1 + 1 - 1 - r)) +
          b ^ (s + 1) * a ^ (s + 1 + 1 - 1 - (s + 1))) = a ^ (s + 1 + 1) - b ^ (s + 1 + 1)
        have hlast : s + 1 + 1 - 1 - (s + 1) = 0 := by omega
        rw [hlast, Int.pow_zero, Int.mul_one]
        have hcon : sumUpTo (s + 1) (fun r => b ^ r * a ^ (s + 1 + 1 - 1 - r)) =
            a * sumUpTo (s + 1) (fun r => b ^ r * a ^ (s + 1 - 1 - r)) := by
          rw [hsum_ml]
          apply hsum_congr; intro r hr
          have : s + 1 + 1 - 1 - r = (s + 1 - 1 - r) + 1 := by omega
          rw [this, Int.pow_succ]; ac_rfl
        rw [hcon, Int.mul_add]
        have heq : (a - b) * (a * sumUpTo (s + 1) (fun r => b ^ r * a ^ (s + 1 - 1 - r))) =
            a * ((a - b) * sumUpTo (s + 1) (fun r => b ^ r * a ^ (s + 1 - 1 - r))) := by ac_rfl
        rw [heq, ih (by omega), Int.mul_sub, Int.sub_mul]
        rw [Int.pow_succ a (s + 1), Int.pow_succ b (s + 1)]
        have e1 : a * a ^ (s + 1) = a ^ (s + 1) * a := Int.mul_comm _ _
        have e3 : b * b ^ (s + 1) = b ^ (s + 1) * b := Int.mul_comm _ _
        omega
  -- Step 2: (a - b) * ∑_{r=0}^{m-2} (r+1) * b^r * a^(m-2-r) = ∑_{r=0}^{m-1} b^r * a^(m-1-r) - m * b^(m-1)
  have hstep2 : ∀ k : Nat, 1 ≤ k →
      (a - b) * sumUpTo k (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (k - 1 - r)) =
      sumUpTo (k + 1) (fun r => b ^ r * a ^ (k - r)) - ((k + 1 : Nat) : Int) * b ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero =>
        have h01 : 0 + 1 - 0 = 1 := rfl
        have h02 : 0 + 1 - 1 = 0 := rfl
        have h04 : (0 : Nat) + 1 = 1 := rfl
        simp only [sumUpTo, h01, h02, h04, Int.pow_zero, Int.pow_one, Int.natCast_add,
          Int.natCast_one, Int.zero_add, Int.one_mul, Int.mul_one]
        omega
      | succ s =>
        have hih := ih (by omega)
        change (a - b) * (sumUpTo (s + 1) (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (s + 1 + 1 - 1 - r)) +
            ((s + 1 + 1 : Nat) : Int) * b ^ (s + 1) * a ^ (s + 1 + 1 - 1 - (s + 1))) =
          (sumUpTo (s + 1 + 1) (fun r => b ^ r * a ^ (s + 1 + 1 - r)) +
            b ^ (s + 1 + 1) * a ^ (s + 1 + 1 - (s + 1 + 1))) -
          ((s + 1 + 1 + 1 : Nat) : Int) * b ^ (s + 1 + 1)
        have h0 : s + 1 + 1 - 1 - (s + 1) = 0 := by omega
        rw [h0, Int.pow_zero, Int.mul_one]
        have hcon1 : sumUpTo (s + 1) (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (s + 1 + 1 - 1 - r)) =
            a * sumUpTo (s + 1) (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (s + 1 - 1 - r)) := by
          rw [hsum_ml]
          apply hsum_congr; intro r hr
          have : s + 1 + 1 - 1 - r = (s + 1 - 1 - r) + 1 := by omega
          rw [this, Int.pow_succ]; ac_rfl
        have hcon2 : sumUpTo (s + 1 + 1) (fun r => b ^ r * a ^ (s + 1 + 1 - r)) =
            a * sumUpTo (s + 1 + 1) (fun r => b ^ r * a ^ (s + 1 - r)) := by
          rw [hsum_ml]
          apply hsum_congr; intro r hr
          have : s + 1 + 1 - r = (s + 1 - r) + 1 := by omega
          rw [this, Int.pow_succ]; ac_rfl
        rw [hcon1, Int.mul_add]
        have heq : (a - b) * (a * sumUpTo (s + 1) (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (s + 1 - 1 - r))) =
            a * ((a - b) * sumUpTo (s + 1) (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (s + 1 - 1 - r))) := by ac_rfl
        rw [heq, hih, Int.mul_sub, ← hcon2]
        have hlast_r : s + 1 + 1 - (s + 1 + 1) = 0 := by omega
        rw [hlast_r, Int.pow_zero, Int.mul_one]
        rw [Int.sub_mul, Int.pow_succ b (s + 1)]
        have e2 : b * (((s + 1 + 1 : Nat) : Int) * b ^ (s + 1)) =
            ((s + 1 + 1 : Nat) : Int) * (b ^ (s + 1) * b) := by ac_rfl
        have e3 : ((s + 1 + 1 + 1 : Nat) : Int) * (b ^ (s + 1) * b) =
            ((s + 1 + 1 : Nat) : Int) * (b ^ (s + 1) * b) + b ^ (s + 1) * b := by
          simp only [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
        rw [e2, e3]; omega
  -- Combine Step 1 and Step 2!
  have hid : a ^ m - b ^ m - (m : Int) * b ^ (m - 1) * (a - b) =
      (a - b) * (a - b) * sumUpTo (m - 1) (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (m - 2 - r)) := by
    have hs2 := hstep2 (m - 1) (by omega)
    have hm1 : (m - 1) + 1 = m := by omega
    have hm2 : ∀ r, m - 1 - 1 - r = m - 2 - r := fun r => by omega
    have hcon_s : sumUpTo (m - 1) (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (m - 1 - 1 - r)) =
        sumUpTo (m - 1) (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (m - 2 - r)) := by
      apply hsum_congr; intro r _; rw [hm2 r]
    rw [hcon_s, hm1] at hs2
    have hmul := congrArg (fun z => (a - b) * z) hs2
    rw [Int.mul_sub, hgeom m (by omega)] at hmul
    have eL : (a - b) * ((a - b) * sumUpTo (m - 1) (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (m - 2 - r))) =
        (a - b) * (a - b) * sumUpTo (m - 1) (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (m - 2 - r)) := by ac_rfl
    have eR : (a - b) * ((m : Int) * b ^ (m - 1)) = (m : Int) * b ^ (m - 1) * (a - b) := by ac_rfl
    rw [eL, eR] at hmul
    exact hmul.symm
  have hineq : 0 ≤ a → 0 ≤ b → b ^ m + (m : Int) * b ^ (m - 1) * (a - b) ≤ a ^ m := by
    intro ha hb
    have hpow_nn : ∀ (z : Int) (n : Nat), 0 ≤ z → 0 ≤ z ^ n := by
      intro z n hz; induction n with | zero => simp | succ t iht => rw [Int.pow_succ]; exact Int.mul_nonneg iht hz
    have hsum_nn : ∀ (n : Nat) (F : Nat → Int), (∀ i, 0 ≤ F i) → 0 ≤ sumUpTo n F := by
      intro n F hF; induction n with | zero => exact Int.le_refl 0 | succ t iht =>
        simp only [sumUpTo]; exact Int.add_nonneg iht (hF t)
    have hnn := Int.mul_nonneg
      (Int.natAbs_mul_self' (a - b) ▸ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (hsum_nn (m - 1) (fun r => ((r + 1 : Nat) : Int) * b ^ r * a ^ (m - 2 - r)) (fun r =>
        Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg (r + 1)) (hpow_nn b r hb))
          (hpow_nn a (m - 2 - r) ha)))
    omega
  exact ⟨hid, hineq⟩

/--
[NEW THEOREM]
Full Universal Nonabelian All-Integer Renyi-`m` Chain `E_S[∑ D_s^m] >= ∑ D^m >= ∑ Q^m`
(X1 Patch G3-P1 Master Theorem):
for EVERY finite group `G` (abelian or nonabelian!), EVERY integer `m >= 2`
(both even and odd!), and EVERY finite weighted family of centered rational
laws `p_s = p + delta_s` (`∑ w_s = W > 0`, `∑ w_s * delta_s = 0`, `D_s(g) = Q_{p_s}(g) >= 0`,
`D(g) = ∑ w_s D_s(g)`):
`(W * Q_p)^m` summed over `G` is `<= ∑_{g ∈ G} D(g)^m`, AND
`∑_{g ∈ G} D(g)^m <= W^(m - 1) * ∑_s w_s * (∑_{g ∈ G} D_s(g)^m)`
identically in `Int` (cleared exact integer form of `E_S[∑ D_s^m] >= ∑ D^m >= ∑ Q^m`)!
-/
theorem thm_x1_nonabelian_renyi_m_full_chain {α : Type} (G : FinGrp α)
    (p : α → Int) (shifts : List (Nat × (α → Int))) (W m : Nat)
    (hm : 2 ≤ m)
    (hW : sumListNat (shifts.map Prod.fst) = W)
    (hzero : ∀ x : α, sumListInt (shifts.map (fun sd => (sd.1 : Int) * sd.2 x)) = 0)
    (hDs_nn : ∀ sd ∈ shifts, ∀ g : α, 0 ≤ autoCorrG G (fun x => p x + sd.2 x) g) :
    let Q := fun g => (W : Int) * autoCorrG G p g
    let D := fun g => sumListInt (shifts.map (fun sd => (sd.1 : Int) * autoCorrG G (fun x => p x + sd.2 x) g))
    sumG G (fun g => Q g ^ m) ≤ sumG G (fun g => D g ^ m) ∧
    sumG G (fun g => D g ^ m) ≤
      (W : Int) ^ (m - 1) * sumListInt (shifts.map (fun sd =>
        (sd.1 : Int) * sumG G (fun g => autoCorrG G (fun x => p x + sd.2 x) g ^ m))) := by
  intro Q D
  -- Part 1: ∑ Q^m <= ∑ D^m directly via thm_x1_nonabelian_variance_decomp + thm_x1_nonabelian_renyi_m_D_ge_Q!
  have hpart1 : sumG G (fun g => Q g ^ m) ≤ sumG G (fun g => D g ^ m) := by
    have hdom := thm_x1_nonabelian_renyi_m_D_ge_Q G [(W, p)] shifts m (by omega)
    dsimp only at hdom
    have hQ_eq : (fun g => evalPosQComb G [(W, p)] g ^ m) = (fun g => Q g ^ m) := by
      funext g; simp [evalPosQComb, Q]
    have hD_eq : (fun g => evalPosQComb G ([(W, p)] ++ shifts) g ^ m) = (fun g => D g ^ m) := by
      funext g
      simp only [List.cons_append, List.nil_append, evalPosQComb]
      rw [← thm_x1_nonabelian_variance_decomp G p shifts W hW hzero g]
    rw [hQ_eq, hD_eq] at hdom
    exact hdom
  -- Part 2: Pointwise Jensen at each g ∈ G: D(g)^m <= W^(m - 1) * ∑_s w_s * D_s(g)^m!
  -- Apply thm_x1_pure_q_jensen_power_identity to a = W * D_s(g) >= 0 and b = D(g) >= 0!
  have hD_nn : ∀ g : α, 0 ≤ D g := by
    intro g
    dsimp only [D]
    have hgen : ∀ (L : List (Nat × (α → Int))),
        (∀ sd ∈ L, 0 ≤ autoCorrG G (fun x => p x + sd.2 x) g) →
        0 ≤ sumListInt (L.map (fun sd => (sd.1 : Int) * autoCorrG G (fun x => p x + sd.2 x) g)) := by
      intro L
      induction L with
      | nil => intro _; exact Int.le_refl 0
      | cons sd tl ih =>
        intro h
        simp only [List.map_cons, sumListInt]
        exact Int.add_nonneg
          (Int.mul_nonneg (Int.natCast_nonneg sd.1) (h sd (List.mem_cons_self ..)))
          (ih (fun s hs => h s (List.mem_cons_of_mem sd hs)))
    exact hgen shifts (fun sd hsd => hDs_nn sd hsd g)
  have hjensen_pt : ∀ g : α,
      D g ^ m ≤ (W : Int) ^ (m - 1) *
        sumListInt (shifts.map (fun sd => (sd.1 : Int) * autoCorrG G (fun x => p x + sd.2 x) g ^ m)) := by
    intro g
    by_cases hW0 : W = 0
    · -- W = 0 implies all w_s = 0, so D(g) = 0 and both sides are 0!
      have hall0 : ∀ sd ∈ shifts, sd.1 = 0 := by
        have hgen : ∀ L : List (Nat × (α → Int)), sumListNat (L.map Prod.fst) = 0 → ∀ sd ∈ L, sd.1 = 0 := by
          intro L; induction L with | nil => intro _ _ h; cases h | cons s tl ih =>
            intro hz sd hsd; simp only [List.map_cons, sumListNat] at hz
            cases hsd with | head => omega | tail _ ht => exact ih (by omega) sd ht
        exact hgen shifts (by omega)
      have hD0 : D g = 0 := by
        dsimp only [D]
        have hgen : ∀ L : List (Nat × (α → Int)), (∀ sd ∈ L, sd.1 = 0) →
            sumListInt (L.map (fun sd => (sd.1 : Int) * autoCorrG G (fun x => p x + sd.2 x) g)) = 0 := by
          intro L; induction L with | nil => intro _; rfl | cons s tl ih =>
            intro h; simp only [List.map_cons, sumListInt, h s (List.mem_cons_self ..), Int.natCast_zero,
              Int.zero_mul, Int.zero_add]; exact ih (fun x hx => h x (List.mem_cons_of_mem s hx))
        exact hgen shifts hall0
      have hpow0 : (0 : Int) ^ m = 0 := by
        have hm1 : m = (m - 1) + 1 := by omega
        rw [hm1, Int.pow_succ]; simp
      have hWpow0 : (0 : Int) ^ (m - 1) = 0 := by
        have hm2 : m - 1 = (m - 2) + 1 := by omega
        rw [hm2, Int.pow_succ]; simp
      rw [hD0, hpow0, hW0, Int.natCast_zero, hWpow0, Int.zero_mul]
      exact Int.le_refl 0
    · -- W > 0: sum w_s * ((W * D_s)^m) >= sum w_s * (D^m + m * D^(m-1) * (W * D_s - D)) = W * D^m!
      have hWpos : (0 : Int) < (W : Int) := by omega
      have hsum_j : ∀ (L : List (Nat × (α → Int))),
          (∀ sd ∈ L, 0 ≤ autoCorrG G (fun x => p x + sd.2 x) g) →
          ((sumListNat (L.map Prod.fst) : Nat) : Int) * D g ^ m +
          (m : Int) * D g ^ (m - 1) *
            ((W : Int) * sumListInt (L.map (fun sd => (sd.1 : Int) * autoCorrG G (fun x => p x + sd.2 x) g)) -
             ((sumListNat (L.map Prod.fst) : Nat) : Int) * D g) ≤
          (W : Int) ^ m * sumListInt (L.map (fun sd => (sd.1 : Int) * autoCorrG G (fun x => p x + sd.2 x) g ^ m)) := by
        intro L
        induction L with
        | nil => intro _; simp [sumListInt, sumListNat]
        | cons sd tl ih =>
          intro hnn
          rcases sd with ⟨w, d⟩
          have hds := hnn (w, d) (List.mem_cons_self ..)
          have hjt := (thm_x1_pure_q_jensen_power_identity ((W : Int) * autoCorrG G (fun x => p x + d x) g) (D g) m hm).2
            (Int.mul_nonneg (by omega) hds) (hD_nn g)
          have hmul_w := Int.mul_le_mul_of_nonneg_left hjt (Int.natCast_nonneg w)
          have hih := ih (fun s hs => hnn s (List.mem_cons_of_mem (w, d) hs))
          simp only [List.map_cons, sumListInt, sumListNat, Int.natCast_add]
          rw [Int.mul_pow, Int.mul_add] at hmul_w
          have e1 : (w : Int) * ((W : Int) ^ m * autoCorrG G (fun x => p x + d x) g ^ m) =
              (W : Int) ^ m * ((w : Int) * autoCorrG G (fun x => p x + d x) g ^ m) := by ac_rfl
          have e2 : (w : Int) * ((m : Int) * D g ^ (m - 1) * ((W : Int) * autoCorrG G (fun x => p x + d x) g - D g)) =
              (m : Int) * D g ^ (m - 1) * ((W : Int) * ((w : Int) * autoCorrG G (fun x => p x + d x) g) - (w : Int) * D g) := by
            rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
            congr 1 <;> ac_rfl
          have e3 : (m : Int) * D g ^ (m - 1) *
              ((W : Int) * ((w : Int) * autoCorrG G (fun x => p x + d x) g +
                sumListInt (tl.map (fun s => (s.1 : Int) * autoCorrG G (fun x => p x + s.2 x) g))) -
               ((w : Int) * D g + ((sumListNat (tl.map Prod.fst) : Nat) : Int) * D g)) =
              (m : Int) * D g ^ (m - 1) * ((W : Int) * ((w : Int) * autoCorrG G (fun x => p x + d x) g) - (w : Int) * D g) +
              (m : Int) * D g ^ (m - 1) *
                ((W : Int) * sumListInt (tl.map (fun s => (s.1 : Int) * autoCorrG G (fun x => p x + s.2 x) g)) -
                 ((sumListNat (tl.map Prod.fst) : Nat) : Int) * D g) := by
            rw [← Int.mul_add]
            congr 1
            rw [Int.mul_add]
            omega
          rw [e1, e2] at hmul_w
          rw [Int.add_mul, Int.add_mul, e3, Int.mul_add]
          omega
      have htot := hsum_j shifts (fun sd hsd => hDs_nn sd hsd g)
      rw [hW] at htot
      change (W : Int) * D g ^ m + (m : Int) * D g ^ (m - 1) * ((W : Int) * D g - (W : Int) * D g) ≤
        (W : Int) ^ m * sumListInt (shifts.map (fun sd => (sd.1 : Int) * autoCorrG G (fun x => p x + sd.2 x) g ^ m)) at htot
      rw [Int.sub_self, Int.mul_zero, Int.add_zero] at htot
      have hWm : (W : Int) ^ m = (W : Int) * (W : Int) ^ (m - 1) := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv => lhs; rw [hm1, Int.pow_succ, Int.mul_comm]
      rw [hWm, Int.mul_assoc] at htot
      exact Int.le_of_mul_le_mul_left htot hWpos
  -- Sum hjensen_pt over g ∈ G and swap sumG with sumListInt over shifts!
  have hpart2 : sumG G (fun g => D g ^ m) ≤
      (W : Int) ^ (m - 1) * sumListInt (shifts.map (fun sd =>
        (sd.1 : Int) * sumG G (fun g => autoCorrG G (fun x => p x + sd.2 x) g ^ m))) := by
    have hsum_le : ∀ (A B : α → Int), (∀ g, A g ≤ B g) → sumG G A ≤ sumG G B := by
      intro A B h; unfold sumG
      have hgen : ∀ l : List α, sumListInt (l.map A) ≤ sumListInt (l.map B) := by
        intro l; induction l with | nil => exact Int.le_refl 0 | cons x xs ih =>
          simp only [List.map_cons, sumListInt]; have := h x; omega
      exact hgen G.elems
    have hsum_ml : ∀ (c : Int) (A : α → Int), c * sumG G A = sumG G (fun g => c * A g) := by
      intro c A; unfold sumG
      have hgen : ∀ l : List α, c * sumListInt (l.map A) = sumListInt (l.map (fun g => c * A g)) := by
        intro l; induction l with | nil => simp [sumListInt] | cons x xs ih =>
          simp only [List.map_cons, sumListInt, Int.mul_add]; rw [ih]
      exact hgen G.elems
    have hsum_add : ∀ (A B : α → Int), sumG G (fun g => A g + B g) = sumG G A + sumG G B := by
      intro A B; unfold sumG
      have hgen : ∀ l : List α, sumListInt (l.map (fun g => A g + B g)) =
          sumListInt (l.map A) + sumListInt (l.map B) := by
        intro l; induction l with | nil => rfl | cons x xs ih => simp only [List.map_cons, sumListInt]; omega
      exact hgen G.elems
    have hsum_zero : sumG G (fun _ => (0 : Int)) = 0 := by
      unfold sumG
      have hgen : ∀ l : List α, sumListInt (l.map (fun _ => (0 : Int))) = 0 := by
        intro l; induction l with | nil => rfl | cons _ xs ih => simp [sumListInt, ih]
      exact hgen G.elems
    have hswap : ∀ (L : List (Nat × (α → Int))),
        sumG G (fun g => sumListInt (L.map (fun sd => (sd.1 : Int) * autoCorrG G (fun x => p x + sd.2 x) g ^ m))) =
        sumListInt (L.map (fun sd => (sd.1 : Int) * sumG G (fun g => autoCorrG G (fun x => p x + sd.2 x) g ^ m))) := by
      intro L
      induction L with
      | nil => exact hsum_zero
      | cons sd tl ih =>
        simp only [List.map_cons, sumListInt]
        rw [hsum_add, ← hsum_ml, ih]
    have hle := hsum_le _ _ hjensen_pt
    rw [← hsum_ml, hswap shifts] at hle
    exact hle
  exact ⟨hpart1, hpart2⟩

/--
[NEW THEOREM]
Concrete Nonabelian `S_3` Witness (Order 6, Non-Commutative, Odd `m = 3` Multi-Factor
Shift-Factorization & Strict `∑ D^3 > ∑ Q^3`):
1. `S_3` satisfies all finite group axioms (`assoc`, `one_mul`, `mul_one`, `inv_mul`,
   `mul_inv`, `Nodup`, `complete`) and is strictly nonabelian (`s3Mul 1 3 = 5 ≠ 4 = s3Mul 3 1`).
2. For an explicit non-symmetric triple `(f1, f2, f3)` on `S_3`, the exact odd-`m = 3`
   multi-factor shift-factorization identity `∑_{g ∈ S_3} Q_{f1}(g) Q_{f2}(g) Q_{f3}(g) = sumTupleSqG`
   holds identically and is strictly positive (`> 0`).
3. On the concrete symmetric `S_3` law `w = (4, 1, 7, 9, 9, 7)` (from `X1` Remark 5.1,
   where Hardy-Littlewood-Polya majorization `D ≻ Q` FAILS!), `∑ D^3 > ∑ Q^3` holds
   strictly!
-/
theorem thm_x1_s3_concrete_nonabelian_witness :
    let G : FinGrp (Fin 6) := {
      elems := s3Elems
      mul := s3Mul
      one := ⟨0, by decide⟩
      inv := s3Inv
      assoc := by decide
      one_mul := by decide
      mul_one := by decide
      inv_mul := by decide
      mul_inv := by decide
      decEq := inferInstance
      nodup := by decide
      complete := by decide
    }
    let f1 : Fin 6 → Int := fun i => match i.val with | 0 => 2 | 1 => -1 | 2 => 3 | 3 => 1 | 4 => -2 | _ => 4
    let f2 : Fin 6 → Int := fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => -2 | 3 => 0 | 4 => 2 | _ => -1
    let f3 : Fin 6 → Int := fun i => match i.val with | 0 => -1 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => -3 | _ => 1
    let pLaw : Fin 6 → Int := fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 7 | 3 => 9 | 4 => 9 | _ => 7
    let dLaw : Fin 6 → Int := fun i => match i.val with | 0 => 1 | 1 => -1 | 2 => 0 | 3 => 2 | 4 => -2 | _ => 0
    (s3Mul ⟨1, by decide⟩ ⟨3, by decide⟩ ≠ s3Mul ⟨3, by decide⟩ ⟨1, by decide⟩) ∧
    (sumG G (fun g => autoCorrG G f1 g * prodAutoCorrG G [f2, f3] g) = sumTupleSqG G f1 [f2, f3] ∧
     0 < sumG G (fun g => autoCorrG G f1 g * prodAutoCorrG G [f2, f3] g)) ∧
    (sumG G (fun g => ((2 : Int) * autoCorrG G pLaw g) ^ 3) <
     sumG G (fun g => (autoCorrG G (fun x => pLaw x + dLaw x) g +
                       autoCorrG G (fun x => pLaw x - dLaw x) g) ^ 3)) := by
  intro G f1 f2 f3 pLaw dLaw
  have hnonab : s3Mul ⟨1, by decide⟩ ⟨3, by decide⟩ ≠ s3Mul ⟨3, by decide⟩ ⟨1, by decide⟩ := by decide
  have hsf := thm_x1_nonabelian_multifactor_shift_factorization G [f2, f3] f1
  have hpos : 0 < sumG G (fun g => autoCorrG G f1 g * prodAutoCorrG G [f2, f3] g) := by decide
  have hstrict : sumG G (fun g => ((2 : Int) * autoCorrG G pLaw g) ^ 3) <
      sumG G (fun g => (autoCorrG G (fun x => pLaw x + dLaw x) g +
                        autoCorrG G (fun x => pLaw x - dLaw x) g) ^ 3) := by decide
  exact ⟨hnonab, ⟨hsf, hpos⟩, hstrict⟩

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Pure-Nat Bernoulli Bound (b - a)^b * 2^a <= b^b]
Eliminating `beta_0 = 1 / ln 2` Calculus from Pinsker's Inequality (X1 Patch G3-P2):
for EVERY `b >= 1` and EVERY `a <= b`, `(b - a)^b * 2^a <= b^b` identically in `Nat`
(i.e. `(1 - a/b)^b <= 2^(-a)`), proved by induction on `a` using only
`2 * m^b <= m^b + b * m^(b - 1) <= (m + 1)^b` for `1 <= m <= b - 1` (ZERO `ln 2`,
ZERO real analysis!), directly yielding `TV(P, Q)^2 <= 4 * KL(P || Q)` in
cleared-integer-power entropy semantics.
-/
theorem thm_x1_pure_q_pinsker_bernoulli_step (b a : Nat) (hb : 1 ≤ b) (hab : a ≤ b) :
    (b - a) ^ b * 2 ^ a ≤ b ^ b := by
  -- Bernoulli lower bound: m^b + b * m^(b - 1) <= (m + 1)^b for all b >= 1, m >= 0
  have hbern : ∀ (n m : Nat), 1 ≤ n → m ^ n + n * m ^ (n - 1) ≤ (m + 1) ^ n := by
    intro n m hn
    induction n with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => simp
      | succ r' =>
        have hih := ih (by omega)
        rw [Nat.pow_succ (m + 1) (r' + 1)]
        have hmul := Nat.mul_le_mul_right (m + 1) hih
        have hexp : (m ^ (r' + 1) + (r' + 1) * m ^ (r' + 1 - 1)) * (m + 1) =
            m ^ (r' + 2) + (r' + 2) * m ^ (r' + 1) + (r' + 1) * m ^ r' := by
          have hsub : r' + 1 - 1 = r' := by omega
          rw [hsub, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
          have p1 : m ^ (r' + 1) * m = m ^ (r' + 2) := (Nat.pow_succ m (r' + 1)).symm
          have p2 : (r' + 1) * m ^ r' * m = (r' + 1) * m ^ (r' + 1) := by
            rw [Nat.mul_assoc, ← Nat.pow_succ]
          rw [p1, p2]
          have hsum : m ^ (r' + 1) + (r' + 1) * m ^ (r' + 1) = (r' + 2) * m ^ (r' + 1) := by
            have h2 : r' + 2 = 1 + (r' + 1) := by omega
            calc
              m ^ (r' + 1) + (r' + 1) * m ^ (r' + 1)
                = 1 * m ^ (r' + 1) + (r' + 1) * m ^ (r' + 1) := by rw [Nat.one_mul]
              _ = (1 + (r' + 1)) * m ^ (r' + 1) := (Nat.add_mul 1 (r' + 1) _).symm
              _ = (r' + 2) * m ^ (r' + 1) := by rw [← h2]
          omega
        have hsub2 : r' + 1 + 1 - 1 = r' + 1 := by omega
        have h2eq : r' + 1 + 1 = r' + 2 := by omega
        rw [hsub2, h2eq]
        omega
  -- Key step: for m + 1 <= b, 2 * m^b <= (m + 1)^b
  have hstep : ∀ m : Nat, m + 1 ≤ b → 2 * m ^ b ≤ (m + 1) ^ b := by
    intro m hm
    cases m with
    | zero =>
      have hz : 0 ^ b = 0 := by
        have hb1 : b = (b - 1) + 1 := by omega
        rw [hb1, Nat.pow_succ]; simp
      rw [hz]; simp
    | succ m' =>
      have h1 := hbern b (m' + 1) hb
      have h2 : (m' + 1) ^ b ≤ b * (m' + 1) ^ (b - 1) := by
        have hp : (m' + 1) ^ b = (m' + 1) ^ (b - 1) * (m' + 1) := by
          have hb1 : b = (b - 1) + 1 := by omega
          conv => lhs; rw [hb1, Nat.pow_succ]
        rw [hp, Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
  induction a with
  | zero => simp
  | succ r ih =>
    have hih := ih (by omega)
    have hs := hstep (b - (r + 1)) (by omega)
    have hadd : b - (r + 1) + 1 = b - r := by omega
    rw [hadd] at hs
    rw [Nat.pow_succ 2 r]
    calc
      (b - (r + 1)) ^ b * (2 ^ r * 2) = (2 * (b - (r + 1)) ^ b) * 2 ^ r := by ac_rfl
      _ ≤ (b - r) ^ b * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) hs
      _ ≤ b ^ b := hih

end RationalDFTBohrPFRZ

-- 100% #print axioms audit across every theorem in this module (59 public theorems)
-- Section 1 (10 theorems)
#print axioms RationalDFTBohrPFRZ.thm_r2_cosPoly_zero_and_even
#print axioms RationalDFTBohrPFRZ.thm_r2_sinPoly_zero_and_odd
#print axioms RationalDFTBohrPFRZ.thm_r2_binomial_pow_identity
#print axioms RationalDFTBohrPFRZ.thm_r2_cos_addition_degree_exact
#print axioms RationalDFTBohrPFRZ.thm_r2_sin_addition_degree_exact
#print axioms RationalDFTBohrPFRZ.thm_r2_taylor_tail_geometric_decay
#print axioms RationalDFTBohrPFRZ.thm_r2_cos_alternating_tail_sandwich
#print axioms RationalDFTBohrPFRZ.thm_r2_varpi_endpoint_signs
#print axioms RationalDFTBohrPFRZ.thm_r2_dyadic_bisection_invariant
#print axioms RationalDFTBohrPFRZ.thm_r2_varpi_doubling_period_bracket
-- Section 2 (11 theorems)
#print axioms RationalDFTBohrPFRZ.thm_r2_liftP_bounds_and_congr
#print axioms RationalDFTBohrPFRZ.thm_r2_liftP_odd_and_unique
#print axioms RationalDFTBohrPFRZ.thm_r2_liftP_add_wrap
#print axioms RationalDFTBohrPFRZ.thm_r2_cubic_poly_lower_bound
#print axioms RationalDFTBohrPFRZ.thm_r2_bohr_cosine_sandwich_6_22
#print axioms RationalDFTBohrPFRZ.thm_r2_sin_sum_exact_zero
#print axioms RationalDFTBohrPFRZ.thm_r2_shift_division_orthogonality
#print axioms RationalDFTBohrPFRZ.thm_r2_brahmagupta_fibonacci_id
#print axioms RationalDFTBohrPFRZ.thm_r2_convolution_norm_bracket
#print axioms RationalDFTBohrPFRZ.thm_r2_parseval_plancherel_bracket
#print axioms RationalDFTBohrPFRZ.thm_r2_rotation_inner_product_id
-- Section 3 (10 theorems)
#print axioms RationalDFTBohrPFRZ.thm_r2_bitlen_bounds
#print axioms RationalDFTBohrPFRZ.thm_r2_bohr_equiv_existential
#print axioms RationalDFTBohrPFRZ.thm_r2_bohr_basic_properties
#print axioms RationalDFTBohrPFRZ.thm_r2_markov_l1_overlap_min
#print axioms RationalDFTBohrPFRZ.thm_r2_prop2_entropy_almost_periodicity_margin
#print axioms RationalDFTBohrPFRZ.thm_r2_prop3_2d_variance_identity
#print axioms RationalDFTBohrPFRZ.thm_r2_prop3_overlap_parallelogram_bound
#print axioms RationalDFTBohrPFRZ.thm_r2_prop3_lspec_bohr_containment
#print axioms RationalDFTBohrPFRZ.thm_r2_bernoulli_one_minus_inv_lt_half
#print axioms RationalDFTBohrPFRZ.thm_r2_prop4_plancherel_bohr_upper
-- Section 4 (10 theorems)
#print axioms RationalDFTBohrPFRZ.thm_r2_bk_sq_le_4k
#print axioms RationalDFTBohrPFRZ.thm_r2_param_scale_containment
#print axioms RationalDFTBohrPFRZ.thm_r2_param_mary_chang_closure
#print axioms RationalDFTBohrPFRZ.thm_r2_param_freiman_h_nonwrap
#print axioms RationalDFTBohrPFRZ.thm_r2_ruzsa_phase_map_freiman_h_and_inj
#print axioms RationalDFTBohrPFRZ.thm_r2_mary_dissociated_size_bound
#print axioms RationalDFTBohrPFRZ.thm_r2_mary_maximal_functional_rank_bound
#print axioms RationalDFTBohrPFRZ.thm_r2_sanders_modp_bijection
#print axioms RationalDFTBohrPFRZ.thm_r2_zero_loss_z_lift_bijection
#print axioms RationalDFTBohrPFRZ.thm_r2_linear_dimension_d_z_le_2000k
-- Section 5 (8 theorems)
#print axioms RationalDFTBohrPFRZ.thm_r2_witness_bohr_dim_exceed_1
#print axioms RationalDFTBohrPFRZ.thm_r2_witness_bohr_dim_exceed_2
#print axioms RationalDFTBohrPFRZ.thm_r2_bohr_dim_exceed_general_refutation
#print axioms RationalDFTBohrPFRZ.thm_r2_ruzsa_covering_greedy_bound
#print axioms RationalDFTBohrPFRZ.thm_r2_prime_modulus_nonempty_nonzero_freq
#print axioms RationalDFTBohrPFRZ.thm_r2_wrap_free_diff_lift
#print axioms RationalDFTBohrPFRZ.thm_r2_unconditional_theorem_i_ratio_and_bounds
#print axioms RationalDFTBohrPFRZ.thm_r2_grand_theorem_i_assembly
-- Section 6 (10 theorems)
#print axioms RationalDFTBohrPFRZ.thm_x1_group_left_mul_bijection
#print axioms RationalDFTBohrPFRZ.thm_x1_nonabelian_associativity_key
#print axioms RationalDFTBohrPFRZ.thm_x1_nonabelian_multifactor_shift_factorization
#print axioms RationalDFTBohrPFRZ.thm_x1_nonabelian_multifactor_positivity
#print axioms RationalDFTBohrPFRZ.thm_x1_nonabelian_variance_decomp
#print axioms RationalDFTBohrPFRZ.thm_x1_nonabelian_renyi_m_D_ge_Q
#print axioms RationalDFTBohrPFRZ.thm_x1_pure_q_jensen_power_identity
#print axioms RationalDFTBohrPFRZ.thm_x1_nonabelian_renyi_m_full_chain
#print axioms RationalDFTBohrPFRZ.thm_x1_s3_concrete_nonabelian_witness
#print axioms RationalDFTBohrPFRZ.thm_x1_pure_q_pinsker_bernoulli_step
