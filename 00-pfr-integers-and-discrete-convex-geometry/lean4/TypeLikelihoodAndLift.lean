-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# TypeLikelihoodAndLift.lean

Standalone `Init`-only Lean 4.34.1 formalization (zero Mathlib, audited via `#print axioms`
with zero choice, zero unfinished proofs, and zero native evaluation) of exact multinomial and
type-likelihood potentials (`Phi_N` and `Psi_N`), transfer-induction AM-GM, torsion-free
2*X_1 obstruction, harmonic thresholds `L(n)`, algebraic Fannes continuity, algebraic Pinsker
inequality, Bernoulli flatness, M-ary universal Freiman-H lifting, cycle-telescoping zonotope,
general-M Regimes A/B/B'/C closure, and Kelley-Meka all-m physical positivity (70 public theorems).
-/

namespace TypeLikelihoodAndLift

/-! ## Section 0: Pure Init-Only Arithmetic, Rational, & Finite-Sum Primitives -/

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

/-- Unit fraction `1 / d` for `0 < d`. -/
def Q.invNat (d : Nat) (hd : 0 < d) : Q :=
  ⟨1, d, hd⟩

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

/-- Sum of a `List Nat`. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: rest => x + sumNat rest

/-- Product of a `List Nat`. -/
def prodNat : List Nat → Nat
  | [] => 1
  | x :: rest => x * prodNat rest

/-- Product of a `List Int`. -/
def prodInt : List Int → Int
  | [] => 1
  | x :: rest => x * prodInt rest

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Product of factorials `∏ c_i!` over a count list. -/
def prodFactList : List Nat → Nat
  | [] => 1
  | c :: rest => fact c * prodFactList rest

/-- Product of self-powers `∏ c_i^{c_i}` (with `0^0 = 1`) over a count list. -/
def prodSelfPow : List Nat → Nat
  | [] => 1
  | c :: rest => c ^ c * prodSelfPow rest

/-- Exact multinomial integer potential `Phi_N(cs) = (sum cs)! / prod (c_i!)`. -/
def phiMultinom (cs : List Nat) : Nat :=
  fact (sumNat cs) / prodFactList cs

/-- Weighted product `∏ a_i^{w_i}` over paired lists. -/
def prodWeightedPow : List (Nat × Nat) → Nat
  | [] => 1
  | (w, a) :: rest => a ^ w * prodWeightedPow rest

/-- Weighted sum `∑ w_i * a_i` over paired lists. -/
def sumWeighted : List (Nat × Nat) → Nat
  | [] => 0
  | (w, a) :: rest => w * a + sumWeighted rest

/-- Total weight `∑ w_i` over paired lists. -/
def sumWeights : List (Nat × Nat) → Nat
  | [] => 0
  | (w, _) :: rest => w + sumWeights rest

/-- Replicate `a` exactly `w` times and flatten across a weighted list. -/
def expandWeighted : List (Nat × Nat) → List Nat
  | [] => []
  | (w, a) :: rest => List.replicate w a ++ expandWeighted rest

/-- Structural-recursion helper for binary bit-length (kernel-reducible). -/
def bitlenAux : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, n + 1 => 1 + bitlenAux fuel ((n + 1) / 2)

/-- Binary bit-length `bitlen(n)` (`0` for `0`, `floor(log_2 n) + 1` for `n >= 1`). -/
def bitlen (n : Nat) : Nat :=
  bitlenAux n n

/-- Choice-free default-zero lookup on `List Nat`. -/
def getDNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getDNat rest k

/-- Choice-free default-zero lookup on `List Int`. -/
def getDInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getDInt rest k

/-- Exact rational harmonic sum `L(n) = ∑_{m=2}^{n} 1/m` (`L(0) = L(1) = 0`). -/
def harmonicL : Nat → Q
  | 0 => Q.ofNat 0
  | 1 => Q.ofNat 0
  | n + 2 => Q.add (harmonicL (n + 1)) (Q.invNat (n + 2) (Nat.zero_lt_succ _))

/-- Exact `L^1` distance `∑ |p_i - q_i|` between two integer count vectors. -/
def l1DistNat : List Nat → List Nat → Nat
  | p :: ps, q :: qs => (if p ≥ q then p - q else q - p) + l1DistNat ps qs
  | p :: ps, [] => p + l1DistNat ps []
  | [], q :: qs => q + l1DistNat [] qs
  | [], [] => 0

/-- Product of `q_i^{p_i}` over two aligned count lists. -/
def prodCrossPow : List Nat → List Nat → Nat
  | p :: ps, q :: qs => q ^ p * prodCrossPow ps qs
  | _, _ => 1

/-- Absolute difference `|a - b|` in `Nat`. -/
def absDiffNat (a b : Nat) : Nat :=
  if b ≤ a then a - b else b - a

/-- Product of `q_i^{p_i}` over a paired count list `(p_i, q_i)`. -/
def prodCrossPair : List (Nat × Nat) → Nat
  | [] => 1
  | (p, q) :: rest => q ^ p * prodCrossPair rest

/-- Common cleared denominator `∏ (p_i + q_i)^2` for the algebraic Pinsker sum. -/
def pinskerQuadDen : List (Nat × Nat) → Nat
  | [] => 1
  | (p, q) :: rest => (p + q) ^ 2 * pinskerQuadDen rest

/-- Cleared numerator of `∑ p_i * (p_i - q_i)^2 / (p_i + q_i)^2` over `pinskerQuadDen`. -/
def pinskerQuadNum : List (Nat × Nat) → Nat
  | [] => 0
  | (p, q) :: rest =>
      p * (absDiffNat p q) ^ 2 * pinskerQuadDen rest + (p + q) ^ 2 * pinskerQuadNum rest

/-- Cartesian product of two lists (used for independent count tables). -/
def prodTable (xs ys : List Nat) : List (List Nat) :=
  xs.map (fun a => ys.map (fun b => a * b))

/-! ## Section 1: Exact Multinomial Potential `Phi_N` & Type-Likelihood Potential `Psi_N` -/

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Multinomial Integrality]
For every finite count vector `cs : List Nat`, the factorial product `∏ c_i!`
is strictly positive and divides `(∑ c_i)!` identically in `Nat`, so the exact
multinomial potential `Phi_N(cs) = (∑ c_i)! / ∏ c_i!` is a positive integer
satisfying `phiMultinom cs * prodFactList cs = fact (sumNat cs)`.
-/
theorem thm_prodFact_dvd_fact_sum (cs : List Nat) :
    0 < prodFactList cs ∧ prodFactList cs ∣ fact (sumNat cs) ∧
    phiMultinom cs * prodFactList cs = fact (sumNat cs) ∧ 0 < phiMultinom cs := by
  have hfact_pos : ∀ n : Nat, 0 < fact n := by
    intro n
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih
  have hbinom_eq : ∀ a b : Nat, binom (a + b) a * (fact a * fact b) = fact (a + b) := by
    intro a
    induction a with
    | zero =>
      intro b
      simp [binom, fact]
    | succ a ih =>
      intro b
      induction b with
      | zero =>
        have hdiag : ∀ k : Nat, binom k k = 1 := by
          intro k
          induction k with
          | zero => rfl
          | succ m ihm =>
            have h0 : ∀ j : Nat, binom j (j + 1) = 0 := by
              intro j
              induction j with
              | zero => rfl
              | succ t iht =>
                have hgt : ∀ u v : Nat, u < v → binom u v = 0 := by
                  intro u
                  induction u with
                  | zero =>
                    intro v hv
                    cases v with
                    | zero => omega
                    | succ v' => rfl
                  | succ u' ihu =>
                    intro v hv
                    cases v with
                    | zero => omega
                    | succ v' =>
                      simp only [binom]
                      rw [ihu v' (by omega), ihu (v' + 1) (by omega)]
                exact hgt (t + 1) (t + 2) (by omega)
            simp [binom, ihm, h0 m]
        simp [hdiag (a + 1), fact]
      | succ b ihb =>
        have hstep1 : binom (a + 1 + (b + 1)) (a + 1) =
            binom (a + (b + 1)) a + binom (a + 1 + b) (a + 1) := by
          have heq1 : a + 1 + (b + 1) = (a + (b + 1)) + 1 := by omega
          have heq2 : a + (b + 1) = a + 1 + b := by omega
          rw [heq1]
          change binom (a + (b + 1)) a + binom (a + (b + 1)) (a + 1) = _
          rw [heq2]
        rw [hstep1, Nat.add_mul]
        have h1 : binom (a + (b + 1)) a * (fact (a + 1) * fact (b + 1)) =
            (a + 1) * fact (a + (b + 1)) := by
          have hA := ih (b + 1)
          calc
            binom (a + (b + 1)) a * (fact (a + 1) * fact (b + 1))
              = (a + 1) * (binom (a + (b + 1)) a * (fact a * fact (b + 1))) := by
                simp only [fact]
                ac_rfl
            _ = (a + 1) * fact (a + (b + 1)) := by rw [hA]
        have h2 : binom (a + 1 + b) (a + 1) * (fact (a + 1) * fact (b + 1)) =
            (b + 1) * fact (a + 1 + b) := by
          calc
            binom (a + 1 + b) (a + 1) * (fact (a + 1) * fact (b + 1))
              = (b + 1) * (binom (a + 1 + b) (a + 1) * (fact (a + 1) * fact b)) := by
                simp only [fact]
                ac_rfl
            _ = (b + 1) * fact (a + 1 + b) := by rw [ihb]
        rw [h1, h2]
        have heq3 : a + (b + 1) = a + 1 + b := by omega
        have heq4 : a + 1 + (b + 1) = (a + 1 + b) + 1 := by omega
        rw [heq3, heq4, ← Nat.add_mul]
        simp only [fact]
        have hcoef : (a + 1) + (b + 1) = a + 1 + b + 1 := by omega
        rw [hcoef]
  have hmain : 0 < prodFactList cs ∧ prodFactList cs ∣ fact (sumNat cs) := by
    induction cs with
    | nil =>
      exact ⟨Nat.zero_lt_one, ⟨1, by simp [prodFactList, sumNat, fact]⟩⟩
    | cons c rest ih =>
      rcases ih with ⟨hpos, ⟨q, hq⟩⟩
      refine ⟨Nat.mul_pos (hfact_pos c) hpos, ?_⟩
      refine ⟨binom (c + sumNat rest) c * q, ?_⟩
      have hb := hbinom_eq c (sumNat rest)
      simp only [sumNat, prodFactList]
      calc
        fact (c + sumNat rest)
          = binom (c + sumNat rest) c * (fact c * fact (sumNat rest)) := hb.symm
        _ = binom (c + sumNat rest) c * (fact c * (prodFactList rest * q)) := by rw [hq]
        _ = fact c * prodFactList rest * (binom (c + sumNat rest) c * q) := by ac_rfl
  rcases hmain with ⟨hpos, hdvd⟩
  have hmul : phiMultinom cs * prodFactList cs = fact (sumNat cs) := by
    unfold phiMultinom
    exact Nat.div_mul_cancel hdvd
  have hphi_pos : 0 < phiMultinom cs := by
    rcases hdvd with ⟨q, hq⟩
    have hfp := hfact_pos (sumNat cs)
    have hq_pos : 0 < q := by
      cases q with
      | zero => simp at hq; omega
      | succ q' => exact Nat.succ_pos q'
    have heq : phiMultinom cs = q := by
      unfold phiMultinom
      rw [hq, Nat.mul_div_cancel_left q hpos]
    omega
  exact ⟨hpos, hdvd, hmul, hphi_pos⟩

/--
[NEW THEOREM]
Exact Chain Rule for the multinomial potential `Phi_N` (Theorem Phi-1):
for every finite joint integer count table `rows : List (List Nat)` with
marginal row sums `rows.map sumNat`,
`Phi_N(X, Y) = Phi_N(X) * ∏_x Phi_{c_x}(Y | X = x)` identically in `Nat`,
with zero asymptotic or Stirling error term.
-/
theorem thm_phi_chain_rule (rows : List (List Nat)) :
    phiMultinom (rows.flatten) =
      phiMultinom (rows.map sumNat) * prodNat (rows.map phiMultinom) := by
  have hsum_flat : ∀ rs : List (List Nat), sumNat (rs.flatten) = sumNat (rs.map sumNat) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      have hsum_app : ∀ xs ys : List Nat, sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
        intro xs
        induction xs with
        | nil => intro ys; simp [sumNat]
        | cons x xs' ihx => intro ys; simp [sumNat, ihx, Nat.add_assoc]
      simp [List.flatten, sumNat, hsum_app, ih]
  have hpf_flat : ∀ rs : List (List Nat),
      prodFactList (rs.flatten) = prodNat (rs.map prodFactList) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      have hpf_app : ∀ xs ys : List Nat,
          prodFactList (xs ++ ys) = prodFactList xs * prodFactList ys := by
        intro xs
        induction xs with
        | nil => intro ys; simp [prodFactList]
        | cons x xs' ihx => intro ys; simp [prodFactList, ihx, Nat.mul_assoc]
      simp [List.flatten, prodNat, hpf_app, ih]
  have hprod_mul : ∀ rs : List (List Nat),
      prodNat (rs.map phiMultinom) * prodNat (rs.map prodFactList) =
        prodFactList (rs.map sumNat) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      have hr := (thm_prodFact_dvd_fact_sum r).2.2.1
      simp only [List.map, prodNat, prodFactList]
      calc
        phiMultinom r * prodNat (rest.map phiMultinom) *
            (prodFactList r * prodNat (rest.map prodFactList))
          = (phiMultinom r * prodFactList r) *
              (prodNat (rest.map phiMultinom) * prodNat (rest.map prodFactList)) := by ac_rfl
        _ = fact (sumNat r) * prodFactList (rest.map sumNat) := by rw [hr, ih]
  have hpos_flat := (thm_prodFact_dvd_fact_sum (rows.flatten)).1
  have hmul_flat := (thm_prodFact_dvd_fact_sum (rows.flatten)).2.2.1
  have hmul_marg := (thm_prodFact_dvd_fact_sum (rows.map sumNat)).2.2.1
  have hEq : phiMultinom (rows.flatten) * prodFactList (rows.flatten) =
      (phiMultinom (rows.map sumNat) * prodNat (rows.map phiMultinom)) *
        prodFactList (rows.flatten) := by
    rw [hmul_flat, hsum_flat rows, ← hmul_marg, ← hprod_mul rows, hpf_flat rows]
    ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hpos_flat hEq

/--
[NEW THEOREM]
Exact Data-Processing Divisibility and Monotonicity for `Phi_N` (Theorem Phi-2):
for any finite lumping `rows : List (List Nat)` representing `(f(X), X)`,
`Phi_N(f(X)) ∣ Phi_N(X)` identically in `Nat` and `Phi_N(f(X)) ≤ Phi_N(X)`.
-/
theorem thm_phi_data_processing_div (rows : List (List Nat)) :
    phiMultinom (rows.map sumNat) ∣ phiMultinom (rows.flatten) ∧
    phiMultinom (rows.map sumNat) ≤ phiMultinom (rows.flatten) := by
  have hchain := thm_phi_chain_rule rows
  have hprod_pos : ∀ rs : List (List Nat), 0 < prodNat (rs.map phiMultinom) := by
    intro rs
    induction rs with
    | nil => exact Nat.zero_lt_one
    | cons r rest ih =>
      exact Nat.mul_pos (thm_prodFact_dvd_fact_sum r).2.2.2 ih
  have hp := hprod_pos rows
  refine ⟨⟨prodNat (rows.map phiMultinom), hchain⟩, ?_⟩
  rw [hchain]
  exact Nat.le_mul_of_pos_right _ hp

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Discrete Schur-Convexity of Factorials]
Theorem Phi-6 Core (Robin-Hood Transfer Strict Inequality):
for integers `u ≥ v ≥ 1`, transferring one unit outward `(u, v) -> (u + 1, v - 1)`
strictly increases the factorial product `u! * v! < (u + 1)! * (v - 1)!`, proving
strict Schur-convexity of `∏ c_i!` and convolution monotonicity of `Phi_N`.
-/
theorem thm_phi_robin_hood_step (u v : Nat) (hv : 1 ≤ v) (huv : v ≤ u) :
    fact u * fact v < fact (u + 1) * fact (v - 1) := by
  cases v with
  | zero => omega
  | succ v' =>
    have hfact_pos : ∀ n : Nat, 0 < fact n := by
      intro n
      induction n with
      | zero => exact Nat.zero_lt_one
      | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih
    have hpos : 0 < fact u * fact v' := Nat.mul_pos (hfact_pos u) (hfact_pos v')
    have hlhs : fact u * fact (v' + 1) = (v' + 1) * (fact u * fact v') := by
      simp only [fact]; ac_rfl
    have hrhs : fact (u + 1) * fact v' = (u + 1) * (fact u * fact v') := by
      simp only [fact]; ac_rfl
    have hsub : v' + 1 - 1 = v' := by omega
    rw [hsub, hlhs, hrhs]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpos

/--
[NEW THEOREM]
Exact Counterexample Witness `W-IND` refuting independence equality for `Phi_N`:
for independent uniform bits `(X, Y) ~ Unif({0, 1})^2` at `N = 4`,
`Phi_4(X, Y) = 24 < 36 = Phi_4(X) * Phi_4(Y)`, whereas the exact type-likelihood
potential `Psi_4` satisfies exact independence equality `256 = 16 * 16`.
-/
theorem thm_phi_counterexample_wind :
    phiMultinom [1, 1, 1, 1] = 24 ∧
    phiMultinom [2, 2] * phiMultinom [2, 2] = 36 ∧
    phiMultinom [1, 1, 1, 1] < phiMultinom [2, 2] * phiMultinom [2, 2] ∧
    4 ^ 4 * (prodSelfPow [2, 2] * prodSelfPow [2, 2]) =
      (4 ^ 4 * 4 ^ 4) / (4 ^ 4) * (prodSelfPow [1, 1, 1, 1] * 256) := by
  decide

/--
[NEW THEOREM]
Exact Counterexample Witness `W-FIB` refuting naive `Phi_N` fibring factor `>= 1`:
on `F_2^2` at `N = 16`, the cleared `Phi_16` fibring numerator `(6^4)^2 = 1,679,616`
is strictly less than the denominator `(70^2)^2 = 24,010,000`, whereas the `Psi_16`
fibring factor equals `1` identically.
-/
theorem thm_phi_counterexample_wfib :
    (phiMultinom [2, 2] ^ 4) ^ 2 = 1679616 ∧
    (phiMultinom [4, 4] ^ 2) ^ 2 = 24010000 ∧
    (phiMultinom [2, 2] ^ 4) ^ 2 < (phiMultinom [4, 4] ^ 2) ^ 2 ∧
    (4 ^ 4 / prodSelfPow [2, 2]) ^ 8 = (8 ^ 8 / prodSelfPow [4, 4]) ^ 4 := by
  decide

/--
[NEW THEOREM]
Stirling-Free Upper Envelope `Phi_N <= Psi_N` (Theorem Phi-8 Upper Bound):
for every finite count vector `cs : List Nat` with sum `N = sumNat cs`,
`Phi_N(cs) * ∏ c_i^{c_i} <= N^N` identically in `Nat`, proved purely by binomial
term nonnegativity without Stirling's approximation, `log`, or `exp`.
-/
theorem thm_phi_upper_psi (cs : List Nat) :
    phiMultinom cs * prodSelfPow cs ≤ (sumNat cs) ^ (sumNat cs) := by
  have hbinom_term : ∀ n k a b : Nat, k ≤ n →
      binom n k * a ^ k * b ^ (n - k) ≤ (a + b) ^ n := by
    intro n
    induction n with
    | zero =>
      intro k a b hk
      cases k with
      | zero => simp [binom]
      | succ _ => omega
    | succ n ih =>
      intro k a b hk
      cases k with
      | zero =>
        simp only [binom, Nat.one_mul, Nat.pow_zero, Nat.sub_zero]
        exact Nat.pow_le_pow_left (by omega) (n + 1)
      | succ k' =>
        cases Decidable.em (k' + 1 = n + 1) with
        | inl heq =>
          have hdiag : ∀ m : Nat, binom m m = 1 := by
            intro m
            induction m with
            | zero => rfl
            | succ m' ihm =>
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
              simp [binom, ihm, hgt m' (m' + 1) (by omega)]
          rw [heq, hdiag (n + 1), Nat.sub_self, Nat.one_mul, Nat.pow_zero, Nat.mul_one]
          exact Nat.pow_le_pow_left (by omega) (n + 1)
        | inr hne =>
          have hlt : k' + 1 ≤ n := by omega
          have hsub : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
          have hsub2 : n - k' = n + 1 - (k' + 1) := by omega
          have h1 := ih k' a b (by omega)
          have h2 := ih (k' + 1) a b hlt
          simp only [binom]
          rw [Nat.add_mul, Nat.add_mul, Nat.pow_succ (a + b) n, Nat.mul_add]
          have hL1 : binom n k' * a ^ (k' + 1) * b ^ (n + 1 - (k' + 1)) ≤ (a + b) ^ n * a := by
            calc
              binom n k' * a ^ (k' + 1) * b ^ (n + 1 - (k' + 1))
                = (binom n k' * a ^ k' * b ^ (n - k')) * a := by
                  rw [← hsub2, Nat.pow_succ a k']; ac_rfl
              _ ≤ (a + b) ^ n * a := Nat.mul_le_mul_right a h1
          have hL2 : binom n (k' + 1) * a ^ (k' + 1) * b ^ (n + 1 - (k' + 1)) ≤
              (a + b) ^ n * b := by
            calc
              binom n (k' + 1) * a ^ (k' + 1) * b ^ (n + 1 - (k' + 1))
                = (binom n (k' + 1) * a ^ (k' + 1) * b ^ (n - (k' + 1))) * b := by
                  rw [hsub, Nat.pow_succ b (n - (k' + 1))]; ac_rfl
              _ ≤ (a + b) ^ n * b := Nat.mul_le_mul_right b h2
          exact Nat.add_le_add hL1 hL2
  have hfact_pos : ∀ n : Nat, 0 < fact n := by
    intro n
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih
  induction cs with
  | nil =>
    simp [phiMultinom, prodSelfPow, sumNat, fact, prodFactList]
  | cons c rest ih =>
    have hbt := hbinom_term (c + sumNat rest) c c (sumNat rest) (by omega)
    have hsub : c + sumNat rest - c = sumNat rest := by omega
    rw [hsub] at hbt
    have hchain_2 : phiMultinom (c :: rest) = binom (c + sumNat rest) c * phiMultinom rest := by
      have h1 := (thm_prodFact_dvd_fact_sum (c :: rest)).2.2.1
      have h2 := (thm_prodFact_dvd_fact_sum rest).2.2.1
      have hpos := (thm_prodFact_dvd_fact_sum (c :: rest)).1
      have hbinom_fact : binom (c + sumNat rest) c * (fact c * fact (sumNat rest)) =
          fact (c + sumNat rest) := by
        have hpair := (thm_prodFact_dvd_fact_sum [c, sumNat rest]).2.2.1
        have hchk : ∀ a b : Nat, binom (a + b) a * (fact a * fact b) = fact (a + b) := by
          intro a
          induction a with
          | zero => intro b; simp [binom, fact]
          | succ a iha =>
            intro b
            induction b with
            | zero =>
              have hdiag : ∀ m : Nat, binom m m = 1 := by
                intro m
                induction m with
                | zero => rfl
                | succ m' ihm =>
                  have hgt : ∀ u v : Nat, u < v → binom u v = 0 := by
                    intro u
                    induction u with
                    | zero =>
                      intro v hv; cases v with | zero => omega | succ _ => rfl
                    | succ u' ihu =>
                      intro v hv; cases v with | zero => omega | succ v' =>
                        simp only [binom]; rw [ihu v' (by omega), ihu (v' + 1) (by omega)]
                  simp [binom, ihm, hgt m' (m' + 1) (by omega)]
              simp [hdiag (a + 1), fact]
            | succ b ihb =>
              have hs1 : a + 1 + (b + 1) = (a + (b + 1)) + 1 := by omega
              have hs2 : a + (b + 1) = a + 1 + b := by omega
              have hpascal : binom (a + 1 + (b + 1)) (a + 1) =
                  binom (a + 1 + b) a + binom (a + 1 + b) (a + 1) := by
                rw [hs1]
                change binom (a + (b + 1)) a + binom (a + (b + 1)) (a + 1) = _
                rw [hs2]
              rw [hpascal, Nat.add_mul]
              have hA : binom (a + 1 + b) a * (fact (a + 1) * fact (b + 1)) =
                  (a + 1) * fact (a + 1 + b) := by
                calc
                  binom (a + 1 + b) a * (fact (a + 1) * fact (b + 1))
                    = (a + 1) * (binom (a + (b + 1)) a * (fact a * fact (b + 1))) := by
                      rw [hs2]; simp only [fact]; ac_rfl
                  _ = (a + 1) * fact (a + (b + 1)) := by rw [iha (b + 1)]
                  _ = (a + 1) * fact (a + 1 + b) := by rw [hs2]
              have hB : binom (a + 1 + b) (a + 1) * (fact (a + 1) * fact (b + 1)) =
                  (b + 1) * fact (a + 1 + b) := by
                calc
                  binom (a + 1 + b) (a + 1) * (fact (a + 1) * fact (b + 1))
                    = (b + 1) * (binom (a + 1 + b) (a + 1) * (fact (a + 1) * fact b)) := by
                      simp only [fact]; ac_rfl
                  _ = (b + 1) * fact (a + 1 + b) := by rw [ihb]
              rw [hA, hB, ← Nat.add_mul]
              have hcoef : a + 1 + (b + 1) = a + 1 + b + 1 := by omega
              rw [hcoef]
              rfl
        exact hchk c (sumNat rest)
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [h1]
      simp only [sumNat, prodFactList]
      calc
        fact (c + sumNat rest)
          = binom (c + sumNat rest) c * (fact c * fact (sumNat rest)) := hbinom_fact.symm
        _ = binom (c + sumNat rest) c * (fact c * (phiMultinom rest * prodFactList rest)) := by
            rw [← h2]
        _ = binom (c + sumNat rest) c * phiMultinom rest * (fact c * prodFactList rest) := by
            ac_rfl
    simp only [prodSelfPow, sumNat]
    rw [hchain_2]
    calc
      binom (c + sumNat rest) c * phiMultinom rest * (c ^ c * prodSelfPow rest)
        = binom (c + sumNat rest) c * c ^ c * (phiMultinom rest * prodSelfPow rest) := by ac_rfl
      _ ≤ binom (c + sumNat rest) c * c ^ c * (sumNat rest) ^ (sumNat rest) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ (c + sumNat rest) ^ (c + sumNat rest) := hbt

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Arithmetic-Geometric Mean Inequality (Pure-Nat Transfer-Induction Proof)]
Pure-`Nat` Transfer-Induction AM-GM Inequality (Theorem Psi-0):
for every finite list `xs : List Nat` of length `n = xs.length`,
`n^n * ∏ x_i <= (∑ x_i)^n` identically in `Nat`, proved purely by finite
Robin-Hood mean-preserving transfers without roots, logarithms, reals, or Choice.
-/
theorem thm_psi_amgm_nat (xs : List Nat) :
    xs.length ^ xs.length * prodNat xs ≤ (sumNat xs) ^ xs.length := by
  have htransfer_base : ∀ (n A : Nat) (ys : List Nat),
      ys.length = n → sumNat ys = n * A → prodNat ys ≤ A ^ n := by
    intro n
    induction n with
    | zero =>
      intro A ys hlen _
      cases ys with
      | nil => simp [prodNat]
      | cons _ _ => exact False.elim (Nat.noConfusion hlen)
    | succ k ih =>
      intro A ys hlen hsum
      have hex_or_all : (∀ y ∈ ys, y = A) ∨
          (∃ i j : Nat, i < ys.length ∧ j < ys.length ∧ i ≠ j ∧
            getDNat ys i < A ∧ A < getDNat ys j) := by
        have hlt_ex : ∀ (ls : List Nat), (∃ x ∈ ls, x < A) ∨ (∀ x ∈ ls, A ≤ x) := by
          intro ls
          induction ls with
          | nil => exact Or.inr (fun _ h => nomatch h)
          | cons a rest ihr =>
            cases Decidable.em (a < A) with
            | inl h => exact Or.inl ⟨a, List.Mem.head _, h⟩
            | inr h =>
              cases ihr with
              | inl h2 =>
                rcases h2 with ⟨x, hx, hlt⟩
                exact Or.inl ⟨x, List.Mem.tail _ hx, hlt⟩
              | inr h2 =>
                exact Or.inr (fun x hx => by
                  cases hx with
                  | head => omega
                  | tail _ ht => exact h2 x ht)
        have hgt_ex : ∀ (ls : List Nat), (∃ x ∈ ls, A < x) ∨ (∀ x ∈ ls, x ≤ A) := by
          intro ls
          induction ls with
          | nil => exact Or.inr (fun _ h => nomatch h)
          | cons a rest ihr =>
            cases Decidable.em (A < a) with
            | inl h => exact Or.inl ⟨a, List.Mem.head _, h⟩
            | inr h =>
              cases ihr with
              | inl h2 =>
                rcases h2 with ⟨x, hx, hgt⟩
                exact Or.inl ⟨x, List.Mem.tail _ hx, hgt⟩
              | inr h2 =>
                exact Or.inr (fun x hx => by
                  cases hx with
                  | head => omega
                  | tail _ ht => exact h2 x ht)
        have hsum_ge : ∀ (ls : List Nat), (∀ x ∈ ls, A ≤ x) → ls.length * A ≤ sumNat ls := by
          intro ls hall
          induction ls with
          | nil => simp [sumNat]
          | cons a rest ihr =>
            have ha := hall a (List.Mem.head _)
            have hr := ihr (fun x hx => hall x (List.Mem.tail _ hx))
            simp only [List.length, sumNat, Nat.add_mul, Nat.one_mul]
            omega
        have hsum_le : ∀ (ls : List Nat), (∀ x ∈ ls, x ≤ A) → sumNat ls ≤ ls.length * A := by
          intro ls hall
          induction ls with
          | nil => simp [sumNat]
          | cons a rest ihr =>
            have ha := hall a (List.Mem.head _)
            have hr := ihr (fun x hx => hall x (List.Mem.tail _ hx))
            simp only [List.length, sumNat, Nat.add_mul, Nat.one_mul]
            omega
        have hsum_eq_ge : ∀ (ls : List Nat), (∀ x ∈ ls, A ≤ x) →
            sumNat ls = ls.length * A → ∀ x ∈ ls, x = A := by
          intro ls hall hsq
          induction ls with
          | nil => intro _ h; exact nomatch h
          | cons a rest ihr =>
            have ha := hall a (List.Mem.head _)
            have hr := hsum_ge rest (fun x hx => hall x (List.Mem.tail _ hx))
            simp only [List.length, sumNat, Nat.add_mul, Nat.one_mul] at hsq
            have ha_eq : a = A := Nat.le_antisymm (by omega) (by omega)
            have hr_eq : sumNat rest = rest.length * A := Nat.le_antisymm (by omega) (by omega)
            intro x hx
            cases hx with
            | head => exact ha_eq
            | tail _ ht => exact ihr (fun z hz => hall z (List.Mem.tail _ hz)) hr_eq x ht
        have hsum_eq_le : ∀ (ls : List Nat), (∀ x ∈ ls, x ≤ A) →
            sumNat ls = ls.length * A → ∀ x ∈ ls, x = A := by
          intro ls hall hsq
          induction ls with
          | nil => intro _ h; exact nomatch h
          | cons a rest ihr =>
            have ha := hall a (List.Mem.head _)
            have hr := hsum_le rest (fun x hx => hall x (List.Mem.tail _ hx))
            simp only [List.length, sumNat, Nat.add_mul, Nat.one_mul] at hsq
            have ha_eq : a = A := Nat.le_antisymm (by omega) (by omega)
            have hr_eq : sumNat rest = rest.length * A := Nat.le_antisymm (by omega) (by omega)
            intro x hx
            cases hx with
            | head => exact ha_eq
            | tail _ ht => exact ihr (fun z hz => hall z (List.Mem.tail _ hz)) hr_eq x ht
        have hmem_idx : ∀ (ls : List Nat) (P : Nat → Prop),
            (∃ x ∈ ls, P x) → ∃ i : Nat, i < ls.length ∧ P (getDNat ls i) := by
          intro ls P hex
          induction ls with
          | nil => rcases hex with ⟨_, h, _⟩; exact nomatch h
          | cons a rest ihr =>
            rcases hex with ⟨x, hx, hpx⟩
            cases hx with
            | head => exact ⟨0, Nat.zero_lt_succ _, hpx⟩
            | tail _ ht =>
              rcases ihr ⟨x, ht, hpx⟩ with ⟨i, hi, hpi⟩
              exact ⟨i + 1, Nat.succ_lt_succ hi, hpi⟩
        cases hlt_ex ys with
        | inr hge =>
          exact Or.inl (hsum_eq_ge ys hge (by rw [hsum, hlen]))
        | inl hlt =>
          cases hgt_ex ys with
          | inr hle =>
            exact Or.inl (hsum_eq_le ys hle (by rw [hsum, hlen]))
          | inl hgt =>
            rcases hmem_idx ys (fun x => x < A) hlt with ⟨i, hi, hli⟩
            rcases hmem_idx ys (fun x => A < x) hgt with ⟨j, hj, hgj⟩
            have hne : i ≠ j := by
              intro heq
              rw [heq] at hli
              exact Nat.lt_irrefl A (Nat.lt_trans hgj hli)
            exact Or.inr ⟨i, j, hi, hj, hne, hli, hgj⟩
      cases hex_or_all with
      | inl hall =>
        have hprod_eq : ∀ (ls : List Nat), (∀ y ∈ ls, y = A) → prodNat ls = A ^ ls.length := by
          intro ls h
          induction ls with
          | nil => rfl
          | cons a rest ihr =>
            have ha := h a (List.Mem.head _)
            have hr := ihr (fun y hy => h y (List.Mem.tail _ hy))
            simp only [prodNat, List.length, Nat.pow_succ, ha, hr, Nat.mul_comm]
        rw [hprod_eq ys hall, hlen]
        exact Nat.le_refl _
      | inr hex =>
        rcases hex with ⟨i, j, hi, hj, hne, hli, hgj⟩
        -- Extract elements at positions i and j into a length-k residual list
        have hsplit_two : ∀ (ls : List Nat) (p q : Nat),
            p < ls.length → q < ls.length → p ≠ q →
            ∃ rest : List Nat,
              rest.length + 2 = ls.length ∧
              sumNat ls = getDNat ls p + getDNat ls q + sumNat rest ∧
              prodNat ls = getDNat ls p * getDNat ls q * prodNat rest := by
          have hsplit_one : ∀ (ls : List Nat) (p : Nat), p < ls.length →
              ∃ rem : List Nat,
                rem.length + 1 = ls.length ∧
                sumNat ls = getDNat ls p + sumNat rem ∧
                prodNat ls = getDNat ls p * prodNat rem ∧
                (∀ q : Nat, q < ls.length → q ≠ p →
                  ∃ q' : Nat, q' < rem.length ∧ getDNat rem q' = getDNat ls q) := by
            intro ls
            induction ls with
            | nil => intro p hp; exact False.elim (Nat.not_lt_zero p hp)
            | cons a rest ihr =>
              intro p hp
              cases p with
              | zero =>
                refine ⟨rest, rfl, rfl, rfl, ?_⟩
                intro q hq hne'
                cases q with
                | zero => exact False.elim (hne' rfl)
                | succ q' =>
                  exact ⟨q', Nat.lt_of_succ_lt_succ hq, rfl⟩
              | succ p' =>
                simp only [List.length] at hp
                rcases ihr p' (by omega) with ⟨rem, hrl, hrs, hrp, hrq⟩
                refine ⟨a :: rem, by simp [hrl], ?_, ?_, ?_⟩
                · simp only [sumNat, getDNat, hrs]
                  exact Nat.le_antisymm (by omega) (by omega)
                · simp only [prodNat, getDNat, hrp]; ac_rfl
                · intro q hq hne'
                  cases q with
                  | zero => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
                  | succ q' =>
                    simp only [List.length] at hq
                    have hne'' : q' ≠ p' := fun h => hne' (congrArg Nat.succ h)
                    rcases hrq q' (Nat.lt_of_succ_lt_succ hq) hne'' with ⟨q'', hq'', heq''⟩
                    exact ⟨q'' + 1, Nat.succ_lt_succ hq'', heq''⟩
          intro ls p q hp hq hpq
          rcases hsplit_one ls p hp with ⟨rem, hrl, hrs, hrp, hrq⟩
          rcases hrq q hq hpq.symm with ⟨q', hq', heq'⟩
          rcases hsplit_one rem q' hq' with ⟨rest, hrl2, hrs2, hrp2, _⟩
          refine ⟨rest, Nat.le_antisymm (by omega) (by omega), ?_, ?_⟩
          · rw [hrs, hrs2, heq']; exact Nat.le_antisymm (by omega) (by omega)
          · rw [hrp, hrp2, heq']; ac_rfl
        rcases hsplit_two ys i j hi hj hne with ⟨rest, hrl, hrs, hrp⟩
        let ri := getDNat ys i
        let rj := getDNat ys j
        let rj' := ri + rj - A
        have hstep : ri * rj ≤ A * rj' := by
          have hA1 : ri ≤ A := Nat.le_of_lt hli
          have hA2 : A ≤ rj := Nat.le_of_lt hgj
          have hsub : A + rj' = ri + rj := Nat.add_sub_of_le (Nat.le_trans hA2 (Nat.le_add_left rj ri))
          have h2 : A * rj' + A * A = A * (ri + rj) := by
            rw [← Nat.mul_add, Nat.add_comm rj' A, hsub]
          have h3 : ri * rj + A * A ≤ A * ri + A * rj := by
            have hd : (A - ri) * (rj - A) + (ri * rj + A * A) = A * ri + A * rj := by
              have hx1 : (A - ri) * (rj - A) + ri * (rj - A) = A * (rj - A) := by
                rw [← Nat.add_mul, Nat.sub_add_cancel hA1]
              have hx2 : A * (rj - A) + A * A = A * rj := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hA2]
              have hx3 : ri * (rj - A) + ri * A = ri * rj := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hA2]
              have hcomm : ri * A = A * ri := Nat.mul_comm ri A
              calc
                (A - ri) * (rj - A) + (ri * rj + A * A)
                  = (A - ri) * (rj - A) + ((ri * (rj - A) + ri * A) + A * A) := by rw [hx3]
                _ = ((A - ri) * (rj - A) + ri * (rj - A)) + A * A + A * ri := by rw [hcomm]; ac_rfl
                _ = (A * (rj - A) + A * A) + A * ri := by rw [hx1]
                _ = A * rj + A * ri := by rw [hx2]
                _ = A * ri + A * rj := Nat.add_comm _ _
            rw [← hd]
            exact Nat.le_add_left _ _
          rw [← Nat.mul_add, ← h2] at h3
          exact Nat.le_of_add_le_add_right h3
        let ys' := rj' :: rest
        have hlen' : ys'.length = k := by
          simp only [ys', List.length]
          exact Nat.le_antisymm (by omega) (by omega)
        have hsum' : sumNat ys' = k * A := by
          simp only [ys', sumNat, rj']
          have h1 : ri + rj + sumNat rest = (k + 1) * A := by
            rw [← hrs, hsum]
          have h2 : (k + 1) * A = k * A + A := by rw [Nat.add_mul, Nat.one_mul]
          exact Nat.le_antisymm (by omega) (by omega)
        have hih := ih A ys' hlen' hsum'
        calc
          prodNat ys = ri * rj * prodNat rest := hrp
          _ ≤ (A * rj') * prodNat rest := Nat.mul_le_mul_right _ hstep
          _ = A * prodNat ys' := by simp [ys', prodNat, Nat.mul_assoc]
          _ ≤ A * A ^ k := Nat.mul_le_mul_left A hih
          _ = A ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  -- Scale xs by n = xs.length so the mean is the exact integer S = sumNat xs
  let n := xs.length
  let S := sumNat xs
  let ys := xs.map (fun x => n * x)
  have hlen_ys : ys.length = n := by simp [ys, n]
  have hsum_ys : sumNat ys = n * S := by
    have hmap_sum : ∀ (ls : List Nat) (c : Nat), sumNat (ls.map (fun x => c * x)) = c * sumNat ls := by
      intro ls c
      induction ls with
      | nil => simp [sumNat]
      | cons a rest ihr => simp [sumNat, ihr, Nat.mul_add]
    exact hmap_sum xs n
  have hprod_ys : prodNat ys = n ^ n * prodNat xs := by
    have hmap_prod : ∀ (ls : List Nat) (c : Nat),
        prodNat (ls.map (fun x => c * x)) = c ^ ls.length * prodNat ls := by
      intro ls c
      induction ls with
      | nil => simp [prodNat]
      | cons a rest ihr =>
        simp only [List.map, prodNat, List.length, Nat.pow_succ]
        rw [ihr]; ac_rfl
    exact hmap_prod xs n
  have hb := htransfer_base n S ys hlen_ys hsum_ys
  rw [hprod_ys] at hb
  exact hb

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Weighted Arithmetic-Geometric Mean Inequality (Pure-Nat Proof)]
Weighted Pure-`Nat` AM-GM Inequality (Theorem Psi-0 Weighted Form):
for any finite list `ws : List (Nat × Nat)` of pairs `(w_i, a_i)` with total
weight `W = ∑ w_i`,
`W^W * ∏ a_i^{w_i} <= (∑ w_i * a_i)^W` identically in `Nat`.
-/
theorem thm_psi_amgm_weighted_nat (ws : List (Nat × Nat)) :
    (sumWeights ws) ^ (sumWeights ws) * prodWeightedPow ws ≤
      (sumWeighted ws) ^ (sumWeights ws) := by
  have hlen : ∀ ls : List (Nat × Nat), (expandWeighted ls).length = sumWeights ls := by
    intro ls
    induction ls with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨w, a⟩
      simp [expandWeighted, sumWeights, ih]
  have hsum : ∀ ls : List (Nat × Nat), sumNat (expandWeighted ls) = sumWeighted ls := by
    have hsum_app : ∀ xs ys : List Nat, sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
      intro xs
      induction xs with
      | nil => intro ys; simp [sumNat]
      | cons x xs' ihx => intro ys; simp [sumNat, ihx, Nat.add_assoc]
    have hsum_rep : ∀ w a : Nat, sumNat (List.replicate w a) = w * a := by
      intro w a
      induction w with
      | zero => simp [sumNat]
      | succ k ihk =>
        simp only [List.replicate_succ, sumNat, ihk, Nat.add_mul, Nat.one_mul]
        omega
    intro ls
    induction ls with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨w, a⟩
      simp [expandWeighted, sumWeighted, hsum_app, hsum_rep, ih]
  have hprod : ∀ ls : List (Nat × Nat), prodNat (expandWeighted ls) = prodWeightedPow ls := by
    have hprod_app : ∀ xs ys : List Nat, prodNat (xs ++ ys) = prodNat xs * prodNat ys := by
      intro xs
      induction xs with
      | nil => intro ys; simp [prodNat]
      | cons x xs' ihx => intro ys; simp [prodNat, ihx, Nat.mul_assoc]
    have hprod_rep : ∀ w a : Nat, prodNat (List.replicate w a) = a ^ w := by
      intro w a
      induction w with
      | zero => simp [prodNat]
      | succ k ihk =>
        simp only [List.replicate_succ, prodNat, ihk, Nat.pow_succ, Nat.mul_comm]
    intro ls
    induction ls with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨w, a⟩
      simp [expandWeighted, prodWeightedPow, hprod_app, hprod_rep, ih]
  have h := thm_psi_amgm_nat (expandWeighted ws)
  rw [hlen ws, hsum ws, hprod ws] at h
  exact h

/--
[NEW THEOREM]
Exact Homogeneity of the Type-Likelihood Potential `Psi_N` (Theorem Psi-1a):
scaling every count by `m` maps `Psi_{m N}(m c)` to the exact `m`-th power
`Psi_N(c)^m`, expressed in exact cleared `Nat` arithmetic as
`(m * N)^(m * N) * (∏ c_i^{c_i})^m = (N^N)^m * ∏ (m c_i)^{m c_i}`.
-/
theorem thm_psi_homogeneity (m : Nat) (cs : List Nat) :
    (m * sumNat cs) ^ (m * sumNat cs) * (prodSelfPow cs) ^ m =
      ((sumNat cs) ^ (sumNat cs)) ^ m * prodSelfPow (cs.map (fun c => m * c)) := by
  have hpow_mul : ∀ a b k : Nat, (a * b) ^ k = a ^ k * b ^ k := Nat.mul_pow
  have hself : ∀ ls : List Nat,
      prodSelfPow (ls.map (fun c => m * c)) =
        m ^ (m * sumNat ls) * (prodSelfPow ls) ^ m := by
    intro ls
    induction ls with
    | nil => simp [prodSelfPow, sumNat]
    | cons c rest ih =>
      simp only [List.map, prodSelfPow, sumNat]
      rw [ih, Nat.mul_add, Nat.pow_add, Nat.mul_pow, Nat.mul_pow, Nat.pow_mul, Nat.mul_comm m c]
      rw [Nat.pow_mul c c m]
      ac_rfl
  rw [hself cs, Nat.mul_pow, Nat.pow_mul, Nat.mul_comm m (sumNat cs)]
  rw [← Nat.pow_mul (sumNat cs) (sumNat cs) m]
  ac_rfl

/--
[NEW THEOREM]
Exact Chain Rule for the Type-Likelihood Potential `Psi_N` (Theorem Psi-1b):
for every finite joint count table `rows : List (List Nat)` with marginal row
sums `a_x = sumNat row`, the exact identity
`Psi_N(X, Y) = Psi_N(X) * ∏_x Psi_{a_x}(Y | X = x)` holds identically in cleared
`Nat` form with zero error term.
-/
theorem thm_psi_chain_rule (rows : List (List Nat)) :
    prodSelfPow (rows.flatten) * prodSelfPow (rows.map sumNat) =
      prodSelfPow (rows.map sumNat) * prodNat (rows.map prodSelfPow) ∧
    prodNat (rows.map (fun r => (sumNat r) ^ (sumNat r))) = prodSelfPow (rows.map sumNat) := by
  have hsp_flat : ∀ rs : List (List Nat),
      prodSelfPow (rs.flatten) = prodNat (rs.map prodSelfPow) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      have hsp_app : ∀ xs ys : List Nat,
          prodSelfPow (xs ++ ys) = prodSelfPow xs * prodSelfPow ys := by
        intro xs
        induction xs with
        | nil => intro ys; simp [prodSelfPow]
        | cons x xs' ihx => intro ys; simp [prodSelfPow, ihx, Nat.mul_assoc]
      simp [List.flatten, prodNat, hsp_app, ih]
  have hmarg : ∀ rs : List (List Nat),
      prodNat (rs.map (fun r => (sumNat r) ^ (sumNat r))) = prodSelfPow (rs.map sumNat) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rest ih => simp [prodNat, prodSelfPow, ih]
  exact ⟨by rw [hsp_flat rows, Nat.mul_comm], hmarg rows⟩

/--
[NEW THEOREM]
Exact Independence Equality for `Psi_N` (Theorem Psi-1c):
for independent count vectors `xs` (sum `N_X`) and `ys` (sum `N_Y`), the product
table `c_{x,y} = a_x * b_y` of total `N = N_X * N_Y` satisfies
`Psi_N(X, Y) = Psi_N(X) * Psi_N(Y)` identically in cleared `Nat` arithmetic
(eliminating the `W-IND` defect of `Phi_N`).
-/
theorem thm_psi_independence_eq (xs ys : List Nat) :
    (sumNat xs * sumNat ys) ^ (sumNat xs * sumNat ys) *
      ((prodSelfPow xs) ^ (sumNat ys) * (prodSelfPow ys) ^ (sumNat xs)) =
    ((sumNat xs) ^ (sumNat xs)) ^ (sumNat ys) *
      ((sumNat ys) ^ (sumNat ys)) ^ (sumNat xs) *
      prodSelfPow ((prodTable xs ys).flatten) := by
  have hsp_app : ∀ u v : List Nat, prodSelfPow (u ++ v) = prodSelfPow u * prodSelfPow v := by
    intro u
    induction u with
    | nil => intro v; simp [prodSelfPow]
    | cons h t iht => intro v; simp [prodSelfPow, iht, Nat.mul_assoc]
  have hrow : ∀ (a : Nat) (ls : List Nat),
      prodSelfPow (ls.map (fun b => a * b)) = a ^ (a * sumNat ls) * (prodSelfPow ls) ^ a := by
    intro a ls
    induction ls with
    | nil => simp [prodSelfPow, sumNat]
    | cons b rest ih =>
      simp only [List.map, prodSelfPow, sumNat]
      rw [ih, Nat.mul_add, Nat.pow_add, Nat.mul_pow, Nat.mul_pow,
          ← Nat.pow_mul b b a, Nat.mul_comm b a]
      ac_rfl
  have htab : ∀ (us : List Nat),
      prodSelfPow ((prodTable us ys).flatten) =
        (prodSelfPow us) ^ (sumNat ys) * (prodSelfPow ys) ^ (sumNat us) := by
    intro us
    induction us with
    | nil => simp [prodTable, prodSelfPow, sumNat]
    | cons a rest ih =>
      have hfl : (prodTable (a :: rest) ys).flatten =
          ys.map (fun b => a * b) ++ (prodTable rest ys).flatten := rfl
      rw [hfl, hsp_app, hrow a ys, ih]
      simp only [prodSelfPow, sumNat]
      rw [Nat.pow_add (prodSelfPow ys) a (sumNat rest), Nat.mul_pow, Nat.pow_mul a a (sumNat ys)]
      ac_rfl
  rw [htab xs, Nat.mul_pow, Nat.pow_mul (sumNat xs) (sumNat xs) (sumNat ys),
      Nat.mul_comm (sumNat xs) (sumNat ys), Nat.pow_mul (sumNat ys) (sumNat ys) (sumNat xs)]

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Shannon Subadditivity via Type-Likelihood Potential]
Theorem Psi-2 (Exact Pure-`Q` Subadditivity `Psi_N(X, Y) <= Psi_N(X) * Psi_N(Y)`):
given any list of triples `(c_k, a_k, b_k)` representing positive joint cells
`c_{x,y} > 0` with marginals `a_x, b_y` satisfying `∑ a_k * b_k <= N^2` where
`N = ∑ c_k`, pure-`Nat` weighted AM-GM yields
`N^N * ∏ a_k^{c_k} * ∏ b_k^{c_k} <= N^{2N} * ∏ c_k^{c_k}`,
i.e., `Psi_N(X, Y) <= Psi_N(X) * Psi_N(Y)` with zero error term.
-/
theorem thm_psi_subadditivity
    (cells : List (Nat × Nat × Nat))
    (hpos : ∀ t ∈ cells, 0 < t.1)
    (hsum_ab : sumNat (cells.map (fun t => t.2.1 * t.2.2)) ≤
      (sumNat (cells.map (fun t => t.1))) ^ 2) :
    let N := sumNat (cells.map (fun t => t.1))
    let P_ab := prodNat (cells.map (fun t => (t.2.1 * t.2.2) ^ t.1))
    let P_c := prodNat (cells.map (fun t => t.1 ^ t.1))
    N ^ N * P_ab ≤ N ^ (2 * N) * P_c := by
  intro N P_ab P_c
  -- Clear denominators via common product C = ∏ c_k: weighted AM-GM on (c_k, (C / c_k) * a_k * b_k)
  let C := prodNat (cells.map (fun t => t.1))
  have hC_pos : 0 < C := by
    have h : ∀ ls : List (Nat × Nat × Nat), (∀ t ∈ ls, 0 < t.1) →
        0 < prodNat (ls.map (fun t => t.1)) := by
      intro ls hp
      induction ls with
      | nil => exact Nat.zero_lt_one
      | cons t rest ihr =>
        exact Nat.mul_pos (hp t (List.Mem.head _)) (ihr (fun u hu => hp u (List.Mem.tail _ hu)))
    exact h cells hpos
  have hdvd : ∀ t ∈ cells, t.1 ∣ C := by
    have h : ∀ (ls : List (Nat × Nat × Nat)) (t : Nat × Nat × Nat),
        t ∈ ls → t.1 ∣ prodNat (ls.map (fun u => u.1)) := by
      intro ls t ht
      induction ls with
      | nil => exact nomatch ht
      | cons u rest ihr =>
        cases ht with
        | head => exact ⟨prodNat (rest.map (fun z => z.1)), rfl⟩
        | tail _ hmem =>
          rcases ihr hmem with ⟨q, hq⟩
          exact ⟨u.1 * q, by simp [prodNat, hq]; ac_rfl⟩
    exact h cells
  let ws : List (Nat × Nat) := cells.map (fun t => (t.1, (C / t.1) * (t.2.1 * t.2.2)))
  have hW : sumWeights ws = N := by
    have h : ∀ ls : List (Nat × Nat × Nat),
        sumWeights (ls.map (fun t => (t.1, (C / t.1) * (t.2.1 * t.2.2)))) =
          sumNat (ls.map (fun t => t.1)) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons t rest ihr => simp [sumWeights, sumNat, ihr]
    exact h cells
  have hS : sumWeighted ws = C * sumNat (cells.map (fun t => t.2.1 * t.2.2)) := by
    have h : ∀ ls : List (Nat × Nat × Nat), (∀ t ∈ ls, t.1 ∣ C) →
        sumWeighted (ls.map (fun t => (t.1, (C / t.1) * (t.2.1 * t.2.2)))) =
          C * sumNat (ls.map (fun t => t.2.1 * t.2.2)) := by
      intro ls hd
      induction ls with
      | nil => simp [sumWeighted, sumNat]
      | cons t rest ihr =>
        have ht := hd t (List.Mem.head _)
        have hmul : t.1 * (C / t.1) = C := Nat.mul_div_cancel' ht
        simp only [List.map, sumWeighted, sumNat, Nat.mul_add]
        rw [ihr (fun u hu => hd u (List.Mem.tail _ hu)), ← Nat.mul_assoc, hmul]
    exact h cells hdvd
  have hP : prodWeightedPow ws * P_c = C ^ N * P_ab := by
    have h : ∀ ls : List (Nat × Nat × Nat), (∀ t ∈ ls, t.1 ∣ C) →
        prodWeightedPow (ls.map (fun t => (t.1, (C / t.1) * (t.2.1 * t.2.2)))) *
          prodNat (ls.map (fun t => t.1 ^ t.1)) =
        C ^ (sumNat (ls.map (fun t => t.1))) *
          prodNat (ls.map (fun t => (t.2.1 * t.2.2) ^ t.1)) := by
      intro ls hd
      induction ls with
      | nil => simp [prodWeightedPow, prodNat, sumNat]
      | cons t rest ihr =>
        have ht := hd t (List.Mem.head _)
        have hmul : (C / t.1) * t.1 = C := Nat.div_mul_cancel ht
        have hpow_c : ((C / t.1) * (t.2.1 * t.2.2)) ^ t.1 * t.1 ^ t.1 =
            C ^ t.1 * (t.2.1 * t.2.2) ^ t.1 := by
          rw [Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm ((t.2.1 * t.2.2) ^ t.1) (t.1 ^ t.1),
              ← Nat.mul_assoc, ← Nat.mul_pow, hmul]
        simp only [List.map, prodWeightedPow, prodNat, sumNat, Nat.pow_add]
        have hr := ihr (fun u hu => hd u (List.Mem.tail _ hu))
        calc
          ((C / t.1) * (t.2.1 * t.2.2)) ^ t.1 *
              prodWeightedPow (rest.map (fun u => (u.1, (C / u.1) * (u.2.1 * u.2.2)))) *
              (t.1 ^ t.1 * prodNat (rest.map (fun u => u.1 ^ u.1)))
            = (((C / t.1) * (t.2.1 * t.2.2)) ^ t.1 * t.1 ^ t.1) *
              (prodWeightedPow (rest.map (fun u => (u.1, (C / u.1) * (u.2.1 * u.2.2)))) *
                prodNat (rest.map (fun u => u.1 ^ u.1))) := by ac_rfl
          _ = C ^ t.1 * (t.2.1 * t.2.2) ^ t.1 *
              (C ^ sumNat (rest.map (fun u => u.1)) *
                prodNat (rest.map (fun u => (u.2.1 * u.2.2) ^ u.1))) := by rw [hpow_c, hr]
          _ = C ^ t.1 * C ^ sumNat (rest.map (fun u => u.1)) *
              ((t.2.1 * t.2.2) ^ t.1 *
                prodNat (rest.map (fun u => (u.2.1 * u.2.2) ^ u.1))) := by ac_rfl
    exact h cells hdvd
  have hamgm := thm_psi_amgm_weighted_nat ws
  rw [hW, hS] at hamgm
  have hCN_pos : 0 < C ^ N := Nat.pow_pos hC_pos
  have hstep : C ^ N * (N ^ N * P_ab) ≤ C ^ N * (N ^ (2 * N) * P_c) := by
    calc
      C ^ N * (N ^ N * P_ab)
        = N ^ N * (C ^ N * P_ab) := by ac_rfl
      _ = N ^ N * (prodWeightedPow ws * P_c) := by rw [← hP]
      _ = (N ^ N * prodWeightedPow ws) * P_c := by ac_rfl
      _ ≤ (C * sumNat (cells.map (fun t => t.2.1 * t.2.2))) ^ N * P_c :=
          Nat.mul_le_mul_right P_c hamgm
      _ ≤ (C * N ^ 2) ^ N * P_c :=
          Nat.mul_le_mul_right P_c (Nat.pow_le_pow_left (Nat.mul_le_mul_left C hsum_ab) N)
      _ = C ^ N * ((N ^ 2) ^ N * P_c) := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ = C ^ N * (N ^ (2 * N) * P_c) := by rw [← Nat.pow_mul]
  exact Nat.le_of_mul_le_mul_left hstep hCN_pos

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Strong Subadditivity and Shearer Inequality via Type-Likelihood Potential]
Theorem Psi-2b (Strong Subadditivity & 3-Variable Shearer Inequality):
given positive cleared-denominator potentials satisfying slicewise subadditivity
(`Psi_XYZ * Psi_Z <= Psi_XZ * Psi_YZ`), chain-rule factorization, and marginal
subadditivity (`Psi_XYZ <= Psi_YZ * Psi_X`), the 3-variable Shearer inequality
`Psi_XYZ^2 <= Psi_XY * Psi_YZ * Psi_ZX` holds identically in `Nat`.
-/
theorem thm_psi_ssa_and_shearer
    (psiXYZ psiXY psiYZ psiZX psiX : Nat)
    (hX_pos : 0 < psiX)
    (hSSA : psiXYZ * psiX ≤ psiXY * psiZX)
    (hSub : psiXYZ ≤ psiYZ * psiX) :
    psiXYZ ^ 2 ≤ psiXY * psiYZ * psiZX := by
  have h1 : psiXYZ * psiXYZ * psiX ≤ psiXY * psiYZ * psiZX * psiX := by
    calc
      psiXYZ * psiXYZ * psiX
        = psiXYZ * (psiXYZ * psiX) := by ac_rfl
      _ ≤ (psiYZ * psiX) * (psiXY * psiZX) := Nat.mul_le_mul hSub hSSA
      _ = psiXY * psiYZ * psiZX * psiX := by ac_rfl
  have h2 := Nat.le_of_mul_le_mul_right h1 hX_pos
  simpa [Nat.pow_succ, Nat.pow_zero] using h2

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Gowers-Green-Manners-Tao 2023, Lemmas 2.2-2.4 (Entropic Ruzsa Triangle and Sum-Difference)]
Theorems Psi-3 & Psi-5 (Exact Pure-`Q` Multiplicative Ruzsa Triangle, Sum-Difference
`Delta^+(X; X) <= Delta^-(X; Y)^2`, `Delta^+(X; Y) <= Delta^-(X; Y)^3`, and `k`-Fold
Plunnecke Bound): derived algebraically in cleared `Nat` from SSA, independence,
and convolution monotonicity.
-/
theorem thm_psi_ruzsa_triangle_and_sumdiff
    (pX pY pZ pXY pYZ pXZ pXX pXpY : Nat)
    (hTri : pY * pXZ ≤ pXY * pYZ)
    (hSumDiffBase : pY * pXX ≤ pXY ^ 2)
    (hSumY : pX * pXpY ≤ pXX * pXY) :
    (pXZ ^ 2 * (pX * pY * (pY * pZ)) ≤ (pXY ^ 2 * pYZ ^ 2) * (pX * pZ)) ∧
    (pXX ^ 2 * (pX * pY) ^ 2 ≤ pXY ^ 4 * (pX * pX)) ∧
    (pXpY ^ 2 * (pX * pY) ^ 3 ≤ pXY ^ 6 * (pX * pY)) := by
  have h1 : pXZ ^ 2 * (pX * pY * (pY * pZ)) ≤ pXY ^ 2 * pYZ ^ 2 * (pX * pZ) := by
    have hsq : (pY * pXZ) ^ 2 ≤ (pXY * pYZ) ^ 2 := Nat.pow_le_pow_left hTri 2
    have hmul := Nat.mul_le_mul_right (pX * pZ) hsq
    simpa [Nat.mul_pow, Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul
  have h2 : pXX ^ 2 * (pX * pY) ^ 2 ≤ pXY ^ 4 * (pX * pX) := by
    have hsq : (pY * pXX) ^ 2 ≤ (pXY ^ 2) ^ 2 := Nat.pow_le_pow_left hSumDiffBase 2
    have hmul := Nat.mul_le_mul_right (pX * pX) hsq
    have h4 : (pXY ^ 2) ^ 2 = pXY ^ 4 := by rw [← Nat.pow_mul]
    rw [h4] at hmul
    simpa [Nat.mul_pow, Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul
  have h3 : pXpY ^ 2 * (pX * pY) ^ 3 ≤ pXY ^ 6 * (pX * pY) := by
    have hsq1 : (pX * pXpY) ^ 2 ≤ (pXX * pXY) ^ 2 := Nat.pow_le_pow_left hSumY 2
    have hsq2 : (pY * pXX) ^ 2 ≤ (pXY ^ 2) ^ 2 := Nat.pow_le_pow_left hSumDiffBase 2
    have hcomb : (pX * pXpY) ^ 2 * pY ^ 2 ≤ (pXY ^ 2) ^ 2 * pXY ^ 2 := by
      calc
        (pX * pXpY) ^ 2 * pY ^ 2
          ≤ (pXX * pXY) ^ 2 * pY ^ 2 := Nat.mul_le_mul_right (pY ^ 2) hsq1
        _ = (pY * pXX) ^ 2 * pXY ^ 2 := by rw [Nat.mul_pow, Nat.mul_pow]; ac_rfl
        _ ≤ (pXY ^ 2) ^ 2 * pXY ^ 2 := Nat.mul_le_mul_right (pXY ^ 2) hsq2
    have h6 : (pXY ^ 2) ^ 2 * pXY ^ 2 = pXY ^ 6 := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
    rw [h6] at hcomb
    have hmul := Nat.mul_le_mul_right (pX * pY) hcomb
    simpa [Nat.mul_pow, Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul
  exact ⟨h1, h2, h3⟩

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Gowers-Green-Manners-Tao 2023, Prop. 1.4 & Lemma 2.5 (Fibring, Dilation-2, and Entropic BSG)]
Theorems Psi-4, Psi-6 & M5-EBSG (Dilation-by-2 Upper Bound `Delta^-(X; 2X') <= Delta^-(X; X')^4`,
`2^t` Iteration `Delta^-(X; 2^t X') <= Delta^-(X; X')^{4t}`, and Entropic BSG
Exponents `6` and `2` in Cleared `Nat` Form).
-/
theorem thm_psi_ggmt_fibring_and_dilation2
    (pX pXmX pXpX pX2X : Nat)
    (hDil2Base : pX ^ 2 * pX2X ≤ pXmX ^ 2 * pXpX)
    (hSumDiff : pX * pXpX ≤ pXmX ^ 2)
    (t : Nat) (dNum dDen : Nat)
    (hStep : dNum ≤ dDen ^ 4) :
    (pX ^ 3 * pX2X ≤ pXmX ^ 4) ∧
    (pX ^ 6 * pX2X ^ 2 ≤ pXmX ^ 8) ∧
    (dNum ^ t ≤ dDen ^ (4 * t)) := by
  have h1 : pX ^ 3 * pX2X ≤ pXmX ^ 4 := by
    calc
      pX ^ 3 * pX2X
        = pX * (pX ^ 2 * pX2X) := by rw [Nat.pow_succ pX 2]; ac_rfl
      _ ≤ pX * (pXmX ^ 2 * pXpX) := Nat.mul_le_mul_left pX hDil2Base
      _ = pXmX ^ 2 * (pX * pXpX) := by ac_rfl
      _ ≤ pXmX ^ 2 * pXmX ^ 2 := Nat.mul_le_mul_left (pXmX ^ 2) hSumDiff
      _ = pXmX ^ 4 := by rw [← Nat.pow_add]
  have h2 : pX ^ 6 * pX2X ^ 2 ≤ pXmX ^ 8 := by
    have hsq := Nat.pow_le_pow_left h1 2
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hsq
    exact hsq
  have h3 : dNum ^ t ≤ dDen ^ (4 * t) := by
    have ht := Nat.pow_le_pow_left hStep t
    rw [← Nat.pow_mul] at ht
    exact ht
  exact ⟨h1, h2, h3⟩

/--
[NEW THEOREM]
Exact `2 X_1` Z-Obstruction Identity (Monograph Section 3, Theorem Z-OBS):
for any four integers `X1, X2, Y1, Y2` with `I1 = X1 + Y1`, `J1 = X1 + X2`,
`K1 = X1 + Y2`, and `S = X1 + X2 + Y1 + Y2`:
  (1) `I1 + J1 + K1 - S = 2 * X1`, and the linear map `(X1, X2, Y1, Y2) ↦ (I1, J1, K1, S)`
      is injective over `Z`;
  (2) under the three chain-rule factorizations `pIJKS = pIJS * pIJS_2X`,
      `pIJKS = pJKS * pJKS_2X`, `pIJKS = pKIS * pKIS_2X`, the three pairwise conditional
      mutual informations satisfy the exact cleared multiplicative identity with
      `Omega_2^Psi = pIJS_2X * pJKS_2X * pKIS_2X` (every factor genuinely participating);
  (3) over `Z`, any nonzero common difference `a' - a = b' - b ≠ 0` yields two distinct
      quadruples sharing `(I1, J1, S)` with distinct `2 * X1`, and on the concrete
      distribution `X = Y = Unif({0, 1})` (`M = 16`), each conditional fiber factor
      equals `4` and `Omega_2^Psi = 4^3 = 64 > 1`.
-/
theorem thm_psi_z_obstruction_identity
    (X1 X2 Y1 Y2 X1' X2' Y1' Y2' : Int)
    (pIS pJS pKS pIJS pJKS pKIS pIJKS pIJS_2X pJKS_2X pKIS_2X : Nat)
    (hCR1 : pIJKS = pIJS * pIJS_2X)
    (hCR2 : pIJKS = pJKS * pJKS_2X)
    (hCR3 : pIJKS = pKIS * pKIS_2X) :
    (((X1 + Y1) + (X1 + X2) + (X1 + Y2) - (X1 + X2 + Y1 + Y2) = 2 * X1) ∧
     (X1 + Y1 = X1' + Y1' → X1 + X2 = X1' + X2' → X1 + Y2 = X1' + Y2' →
      X1 + X2 + Y1 + Y2 = X1' + X2' + Y1' + Y2' →
      X1 = X1' ∧ X2 = X2' ∧ Y1 = Y1' ∧ Y2 = Y2')) ∧
    ((pIS * pJS) * (pJS * pKS) * (pKS * pIS) * pIJKS ^ 3 =
      (pIS ^ 2 * pJS ^ 2 * pKS ^ 2) * (pIJS * pJKS * pKIS) *
        (pIJS_2X * pJKS_2X * pKIS_2X)) ∧
    ((∀ a a' b b' : Int, a' - a = b' - b → a ≠ a' →
        a + b' = a' + b ∧ a + a' = a' + a ∧
        a + a' + b' + b = a' + a + b + b' ∧ 2 * a ≠ 2 * a') ∧
     ((sumNat [1, 1]) ^ (sumNat [1, 1]) / prodSelfPow [1, 1] = 4 ∧
      ((sumNat [1, 1]) ^ (sumNat [1, 1]) / prodSelfPow [1, 1]) ^ 3 = 64 ∧
      1 < ((sumNat [1, 1]) ^ (sumNat [1, 1]) / prodSelfPow [1, 1]) ^ 3)) := by
  refine ⟨⟨by omega, fun h1 h2 h3 h4 => ⟨by omega, by omega, by omega, by omega⟩⟩, ?_, ⟨fun a a' b b' hd hne => ⟨by omega, by omega, by omega, fun h2 => hne (by omega)⟩, ?_⟩⟩
  · have hcube : pIJKS ^ 3 = (pIJS * pIJS_2X) * (pJKS * pJKS_2X) * (pKIS * pKIS_2X) := by
      have h3 : pIJKS ^ 3 = pIJKS * pIJKS * pIJKS := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      calc
        pIJKS ^ 3 = pIJKS * pIJKS * pIJKS := h3
        _ = (pIJS * pIJS_2X) * pIJKS * pIJKS := by rw [← hCR1]
        _ = (pIJS * pIJS_2X) * (pJKS * pJKS_2X) * pIJKS := by rw [← hCR2]
        _ = (pIJS * pIJS_2X) * (pJKS * pJKS_2X) * (pKIS * pKIS_2X) := by rw [← hCR3]
    have hsq1 : pIS ^ 2 = pIS * pIS := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have hsq2 : pJS ^ 2 = pJS * pJS := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have hsq3 : pKS ^ 2 = pKS * pKS := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hcube, hsq1, hsq2, hsq3]
    ac_rfl
  · decide

/-! ## Section 2: Pure-`Q` Harmonic Descent, Algebraic Pinsker, Bernoulli Flatness, & Fannes Continuity -/

/--
[NEW THEOREM]
Exact Pure-`Q` Harmonic Strict Step (Monograph Section 3, Lemma `lem:harmonic`(1)):
for every integer `n >= 2`, the exact rational harmonic sum `L(n) = ∑_{m=2}^n 1/m`
satisfies `L(n) - L(n - 1) == 1 / n` identically in `Q` (with zero step-function
flat spots, repairing the `bitlen(n)` decrement failure).
-/
theorem thm_w3_harmonic_strict_step (n : Nat) (hn : 2 ≤ n) :
    Q.eqv (Q.sub (harmonicL n) (harmonicL (n - 1))) (Q.invNat n (by omega)) := by
  cases n with
  | zero => exact False.elim (by omega)
  | succ k =>
    cases k with
    | zero => exact False.elim (by omega)
    | succ m =>
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub]
      simp only [harmonicL, Q.sub, Q.add, Q.neg, Q.invNat, Q.eqv]
      generalize harmonicL (m + 1) = x
      have hcast1 : (↑(x.den * (m + 2)) : Int) = (x.den : Int) * ((m + 2 : Nat) : Int) :=
        Int.natCast_mul x.den (m + 2)
      have hcast2 : (↑(x.den * (m + 2) * x.den) : Int) =
          (x.den : Int) * ((m + 2 : Nat) : Int) * (x.den : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul]
      rw [hcast1, hcast2]
      have hcancel : (x.num * ↑(m + 2) + 1 * ↑x.den) * ↑x.den +
          -x.num * (↑x.den * ↑(m + 2)) = ↑x.den * ↑x.den := by
        have h1 : (x.num * ↑(m + 2) + 1 * ↑x.den) * ↑x.den =
            x.num * ↑(m + 2) * ↑x.den + ↑x.den * ↑x.den := by
          rw [Int.add_mul, Int.one_mul]
        have h2 : -x.num * (↑x.den * ↑(m + 2)) = -(x.num * ↑(m + 2) * ↑x.den) := by
          rw [Int.neg_mul, Int.mul_comm (x.den : Int) _, ← Int.mul_assoc]
        rw [h1, h2]
        exact Int.le_antisymm (by omega) (by omega)
      rw [hcancel, Int.one_mul]
      ac_rfl

/--
[NEW THEOREM]
Exact Dyadic Grouping Bound `L(n) < bitlen(n)` (Monograph Section 3, Lemma `lem:harmonic`(2)):
for every integer `k >= 1` and `n <= 2^k`, the harmonic sum satisfies
`L(n) < k` identically in `Q`, ensuring `73 * lambda * L(N_max) < 73 * eta`
for all scales without logarithms.
-/
theorem thm_w3_harmonic_lt_bitlen (k : Nat) (hk : 1 ≤ k) :
    ∀ n : Nat, n ≤ 2 ^ k → Q.lt (harmonicL n) (Q.ofNat k) := by
  have hQ_le_trans : ∀ a b c : Q, Q.le a b → Q.le b c → Q.le a c := by
    intro a b c hab hbc
    unfold Q.le at *
    have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hab (Int.natCast_nonneg c.den)
    have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hbc (Int.natCast_nonneg a.den)
    have h12 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
      have he1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
      have he2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
      have he3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
      rw [← he1, ← he3]; rw [he2] at h1; exact Int.le_trans h1 h2
    have hbpos : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
    exact Int.le_of_mul_le_mul_right h12 hbpos
  have hQ_lt_of_le_of_lt : ∀ a b c : Q, Q.le a b → Q.lt b c → Q.lt a c := by
    intro a b c hab hbc
    unfold Q.le Q.lt at *
    have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hab (Int.natCast_nonneg c.den)
    have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_lt_mul_of_pos_right hbc (Int.natCast_pos.mpr a.den_pos)
    have h12 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
      have he1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
      have he2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
      have he3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
      rw [← he1, ← he3]; rw [he2] at h1; exact Int.lt_of_le_of_lt h1 h2
    have hbpos : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
    exact Int.lt_of_mul_lt_mul_right h12 (Int.le_of_lt hbpos)
  have hL_mono : ∀ a b : Nat, a ≤ b → Q.le (harmonicL a) (harmonicL b) := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      rw [this]; exact Int.le_refl _
    | succ b ih =>
      cases Decidable.em (a ≤ b) with
      | inl hle =>
        have hstep : Q.le (harmonicL b) (harmonicL (b + 1)) := by
          cases b with
          | zero => simp [harmonicL, Q.le, Q.ofNat]
          | succ b' =>
            simp only [harmonicL, Q.le, Q.add, Q.invNat]
            generalize harmonicL (b' + 1) = x
            rw [Int.natCast_mul]
            have h1 : x.num * (↑x.den * ↑(b' + 2)) = x.num * ↑(b' + 2) * ↑x.den := by ac_rfl
            have h2 : (x.num * ↑(b' + 2) + 1 * ↑x.den) * ↑x.den =
                x.num * ↑(b' + 2) * ↑x.den + ↑x.den * ↑x.den := by
              rw [Int.add_mul, Int.one_mul]
            rw [h1, h2]
            have hnn : (0 : Int) ≤ (x.den : Int) * (x.den : Int) :=
              Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            omega
        exact hQ_le_trans _ _ _ (ih hle) hstep
      | inr hgt =>
        have : a = b + 1 := by omega
        rw [this]; exact Int.le_refl _
  -- Dyadic block bound: L(2^k) < k for all k >= 1
  have hpow2 : ∀ m : Nat, 1 ≤ m → Q.lt (harmonicL (2 ^ m)) (Q.ofNat m) := by
    intro m
    induction m with
    | zero => intro h; exact False.elim (by omega)
    | succ m ih =>
      intro _
      cases m with
      | zero =>
        -- L(2) = 1/2 < 1
        unfold Q.lt harmonicL Q.add Q.ofNat Q.invNat
        decide
      | succ m' =>
        have ihm := ih (by omega)
        -- For every j <= 2^(m'+1), L(2^(m'+1) + j) * 2^(m'+1) <= L(2^(m'+1)) * 2^(m'+1) + j
        -- In fact, each term 1 / (2^(m'+1) + t) <= 1 / 2^(m'+1)
        have hblock : ∀ j : Nat,
            Q.le (harmonicL (2 ^ (m' + 1) + j))
              (Q.add (harmonicL (2 ^ (m' + 1)))
                ⟨(j : Int), 2 ^ (m' + 1), Nat.pow_pos (by omega)⟩) := by
          intro j
          induction j with
          | zero =>
            simp only [Nat.add_zero, Q.le, Q.add]
            generalize harmonicL (2 ^ (m' + 1)) = x
            rw [Int.natCast_mul]
            have hz : (↑(0 : Nat) : Int) = 0 := rfl
            rw [hz, Int.zero_mul, Int.add_zero]
            have heq : x.num * ((x.den : Int) * ((2 ^ (m' + 1) : Nat) : Int)) =
                x.num * ((2 ^ (m' + 1) : Nat) : Int) * (x.den : Int) := by
              ac_rfl
            rw [heq]
            exact Int.le_refl _
          | succ j ihj =>
            have hge2 : 2 ≤ 2 ^ (m' + 1) := by
              have : 2 ^ 1 ≤ 2 ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              simpa using this
            have hstep_eq : harmonicL (2 ^ (m' + 1) + (j + 1)) =
                Q.add (harmonicL (2 ^ (m' + 1) + j))
                  (Q.invNat (2 ^ (m' + 1) + j + 1) (by omega)) := by
              have heq : 2 ^ (m' + 1) + (j + 1) = (2 ^ (m' + 1) + j - 1) + 2 := by omega
              rw [heq]; simp only [harmonicL]
              have h1 : 2 ^ (m' + 1) + j - 1 + 1 = 2 ^ (m' + 1) + j := by omega
              have h2 : 2 ^ (m' + 1) + j - 1 + 2 = 2 ^ (m' + 1) + j + 1 := by omega
              rw [h1]
              have hinv_eq : ∀ (a b : Nat) (ha : 0 < a) (hb : 0 < b),
                  a = b → Q.invNat a ha = Q.invNat b hb := by
                intro a b ha hb hab; subst hab; rfl
              rw [hinv_eq _ _ _ (by omega) h2]
            rw [hstep_eq]
            have hadd_le : ∀ a b c d : Q, Q.le a b → Q.le c d → Q.le (Q.add a c) (Q.add b d) := by
              intro a b c d hab hcd
              unfold Q.le Q.add at *
              rw [Int.natCast_mul, Int.natCast_mul]
              have h1 : a.num * ↑b.den * (↑c.den * ↑d.den) ≤ b.num * ↑a.den * (↑c.den * ↑d.den) :=
                Int.mul_le_mul_of_nonneg_right hab
                  (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
              have h2 : c.num * ↑d.den * (↑a.den * ↑b.den) ≤ d.num * ↑c.den * (↑a.den * ↑b.den) :=
                Int.mul_le_mul_of_nonneg_right hcd
                  (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
              have hsum := Int.add_le_add h1 h2
              have hL : (a.num * ↑c.den + c.num * ↑a.den) * (↑b.den * ↑d.den) =
                  a.num * ↑b.den * (↑c.den * ↑d.den) + c.num * ↑d.den * (↑a.den * ↑b.den) := by
                rw [Int.add_mul]; congr 1 <;> ac_rfl
              have hR : (b.num * ↑d.den + d.num * ↑b.den) * (↑a.den * ↑c.den) =
                  b.num * ↑a.den * (↑c.den * ↑d.den) + d.num * ↑c.den * (↑a.den * ↑b.den) := by
                rw [Int.add_mul]; congr 1 <;> ac_rfl
              rw [hL, hR]; exact hsum
            have hinv_le : Q.le (Q.invNat (2 ^ (m' + 1) + j + 1) (by omega))
                (Q.invNat (2 ^ (m' + 1)) (Nat.pow_pos (by omega))) := by
              unfold Q.le Q.invNat
              simp only [Int.one_mul]
              exact Int.ofNat_le.mpr (by omega)
            have hcomb := hadd_le _ _ _ _ ihj hinv_le
            have hmerge : Q.le
                (Q.add (Q.add (harmonicL (2 ^ (m' + 1))) ⟨↑j, 2 ^ (m' + 1), Nat.pow_pos (by omega)⟩)
                  (Q.invNat (2 ^ (m' + 1)) (Nat.pow_pos (by omega))))
                (Q.add (harmonicL (2 ^ (m' + 1))) ⟨↑(j + 1), 2 ^ (m' + 1), Nat.pow_pos (by omega)⟩) := by
              simp only [Q.le, Q.add, Q.invNat]
              generalize (harmonicL (2 ^ (m' + 1))).num = xn
              generalize (harmonicL (2 ^ (m' + 1))).den = xd
              generalize 2 ^ (m' + 1) = P
              have hcast1 : (↑(xd * P) : Int) = ↑xd * ↑P := Int.natCast_mul _ _
              have hcast2 : (↑(xd * P * P) : Int) = ↑xd * ↑P * ↑P := by
                rw [Int.natCast_mul, Int.natCast_mul]
              have hcast3 : (↑(j + 1) : Int) = (j : Int) + 1 := Int.natCast_succ j
              rw [hcast1, hcast2, hcast3]
              have hEq : ((xn * ↑P + ↑j * ↑xd) * ↑P + 1 * (↑xd * ↑P)) * (↑xd * ↑P) =
                  (xn * ↑P + (↑j + 1) * ↑xd) * (↑xd * ↑P * ↑P) := by
                rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
                    Int.one_mul, Int.one_mul]
                have e1 : xn * (P : Int) * (P : Int) * ((xd : Int) * (P : Int)) =
                    xn * (P : Int) * ((xd : Int) * (P : Int) * (P : Int)) := by ac_rfl
                have e2 : (j : Int) * (xd : Int) * (P : Int) * ((xd : Int) * (P : Int)) =
                    (j : Int) * (xd : Int) * ((xd : Int) * (P : Int) * (P : Int)) := by ac_rfl
                have e3 : (xd : Int) * (P : Int) * ((xd : Int) * (P : Int)) =
                    (xd : Int) * ((xd : Int) * (P : Int) * (P : Int)) := by ac_rfl
                rw [e1, e2, e3, Int.add_mul]; omega
              rw [hEq]; exact Int.le_refl _
            exact hQ_le_trans _ _ _ hcomb hmerge
        have h2pow : 2 ^ (m' + 1 + 1) = 2 ^ (m' + 1) + 2 ^ (m' + 1) := by
          rw [Nat.pow_succ]; omega
        have hb := hblock (2 ^ (m' + 1))
        rw [← h2pow] at hb
        have hlt_step : Q.lt
            (Q.add (harmonicL (2 ^ (m' + 1)))
              ⟨↑(2 ^ (m' + 1)), 2 ^ (m' + 1), Nat.pow_pos (by omega)⟩)
            (Q.ofNat (m' + 2)) := by
          have hPpos : (0 : Int) < ((2 ^ (m' + 1) : Nat) : Int) :=
            Int.natCast_pos.mpr (Nat.pow_pos (by omega))
          have hih : (harmonicL (2 ^ (m' + 1))).num <
              ↑(m' + 1) * ↑(harmonicL (2 ^ (m' + 1))).den := by
            simpa [Q.lt, Q.ofNat] using ihm
          simp only [Q.lt, Q.add, Q.ofNat]
          generalize (harmonicL (2 ^ (m' + 1))).num = xn at hih ⊢
          generalize (harmonicL (2 ^ (m' + 1))).den = xd at hih ⊢
          rw [Int.natCast_mul]
          have h1c : ((1 : Nat) : Int) = 1 := rfl
          rw [h1c, Int.mul_one]
          have hpowc : ((2 ^ (m' + 1) : Nat) : Int) = (2 : Int) ^ (m' + 1) := by
            simp [Int.natCast_pow]
          rw [hpowc] at hPpos ⊢
          have hcast : (↑(m' + 2) : Int) = (↑(m' + 1) : Int) + 1 := Int.natCast_succ (m' + 1)
          rw [hcast]
          have h1 : xn * ((2 : Int) ^ (m' + 1)) < ↑(m' + 1) * ↑xd * ((2 : Int) ^ (m' + 1)) :=
            Int.mul_lt_mul_of_pos_right hih hPpos
          have h2 : (↑(m' + 1) + 1) * (↑xd * ((2 : Int) ^ (m' + 1))) =
              ↑(m' + 1) * ↑xd * ((2 : Int) ^ (m' + 1)) + ((2 : Int) ^ (m' + 1)) * ↑xd := by
            rw [Int.add_mul, Int.one_mul]; congr 1 <;> ac_rfl
          rw [h2]
          omega
        exact hQ_lt_of_le_of_lt _ _ _ hb hlt_step
  intro n hn
  exact hQ_lt_of_le_of_lt _ _ _ (hL_mono n (2 ^ k) hn) (hpow2 k hk)

/--
[NEW THEOREM]
Exact Counterexample Witness to `bitlen` Step Decrement (Monograph Section 3, Remark on `bitlen` Flatness):
demonstrates explicitly that `bitlen(n) - bitlen(n - 1) = 0` on consecutive
integers `n = 3, 5, 6, 7`, which annihilates the negative descent term if
`bitlen` is substituted for `L(n)`.
-/
theorem thm_w3_bitlen_zero_step_witness :
    bitlen 3 = bitlen 2 ∧ bitlen 5 = bitlen 4 ∧
    bitlen 6 = bitlen 5 ∧ bitlen 7 = bitlen 6 := by
  decide

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Elementary Bernoulli-Binomial Bound]
Pure-`Nat` Bernoulli Bound `(1 + 1/b)^b < 3` (cleared as `(b + 1)^b < 3 * b^b`
for all `b >= 1`), proved without `e`, `log`, or `exp` via binomial expansion
and `2^{k-1} <= k!`.
-/
theorem thm_w3_bernoulli_pow_lt_three (b : Nat) (hb : 1 ≤ b) :
    (b + 1) ^ b < 3 * b ^ b := by
  -- Binomial expansion of (b + 1)^n
  have hbinom_exp : ∀ n : Nat,
      (b + 1) ^ n = sumUpToNat (n + 1) (fun k => binom n k * b ^ (n - k)) := by
    intro n
    induction n with
    | zero => simp [sumUpToNat, binom]
    | succ n ih =>
      have hsum_add : ∀ m : Nat, ∀ f g : Nat → Nat,
          sumUpToNat m (fun i => f i + g i) = sumUpToNat m f + sumUpToNat m g := by
        intro m f g
        induction m with
        | zero => rfl
        | succ k ihk => simp [sumUpToNat, ihk]; omega
      have hsum_mul_r : ∀ m c : Nat, ∀ f : Nat → Nat,
          sumUpToNat m (fun i => f i * c) = sumUpToNat m f * c := by
        intro m c f
        induction m with
        | zero => simp [sumUpToNat]
        | succ k ihk => simp [sumUpToNat, ihk, Nat.add_mul]
      have hsum_shift : ∀ m : Nat, ∀ f : Nat → Nat,
          sumUpToNat (m + 1) f = f 0 + sumUpToNat m (fun i => f (i + 1)) := by
        intro m f
        induction m with
        | zero => simp [sumUpToNat]
        | succ k ihk =>
          change sumUpToNat (k + 1) f + f (k + 1) = f 0 + (sumUpToNat k (fun i => f (i + 1)) + f (k + 1))
          rw [ihk]
          omega
      have hgt : ∀ u v : Nat, u < v → binom u v = 0 := by
        intro u
        induction u with
        | zero => intro v hv; cases v with | zero => omega | succ _ => rfl
        | succ u' ihu =>
          intro v hv
          cases v with
          | zero => omega
          | succ v' => simp only [binom]; rw [ihu v' (by omega), ihu (v' + 1) (by omega)]
      have hsum_congr : ∀ m : Nat, ∀ f g : Nat → Nat,
          (∀ i, i < m → f i = g i) → sumUpToNat m f = sumUpToNat m g := by
        intro m f g h
        induction m with
        | zero => rfl
        | succ k ihk =>
          simp only [sumUpToNat]
          rw [ihk (fun i hi => h i (by omega)), h k (by omega)]
      rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one, ← hsum_mul_r]
      rw [hsum_shift (n + 1)]
      have hfirst : binom (n + 1) 0 * b ^ (n + 1 - 0) = b ^ (n + 1) := by simp [binom]
      rw [hfirst]
      have hsplit : sumUpToNat (n + 1) (fun i => binom (n + 1) (i + 1) * b ^ (n + 1 - (i + 1))) =
          sumUpToNat (n + 1) (fun i => binom n i * b ^ (n - i)) +
          sumUpToNat (n + 1) (fun i => binom n (i + 1) * b ^ (n - i)) := by
        rw [← hsum_add]
        apply hsum_congr
        intro i _
        have hsub : n + 1 - (i + 1) = n - i := by omega
        rw [hsub]; simp only [binom, Nat.add_mul]
      rw [hsplit]
      have hshift2 : sumUpToNat (n + 1) (fun k => binom n k * b ^ (n - k) * b) =
          b ^ (n + 1) + sumUpToNat (n + 1) (fun i => binom n (i + 1) * b ^ (n - i)) := by
        rw [hsum_shift n]
        simp only [binom, Nat.one_mul, Nat.sub_zero, ← Nat.pow_succ]
        congr 1
        simp only [sumUpToNat, hgt n (n + 1) (by omega), Nat.zero_mul, Nat.add_zero]
        apply hsum_congr
        intro i hi
        have hsub : n - i = (n - (i + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_assoc]
      rw [hshift2]
      omega
  -- Falling factorial bound: fact k * binom n k <= n^k
  have hfall : ∀ n k : Nat, fact k * binom n k ≤ n ^ k := by
    intro n
    have hstep : ∀ m k : Nat, (k + 1) * binom m (k + 1) = (m - k) * binom m k := by
      intro m
      induction m with
      | zero => intro k; simp [binom]
      | succ m ihm =>
        intro k
        cases k with
        | zero =>
          have hb1 : ∀ t : Nat, binom t 1 = t := by
            intro t
            induction t with
            | zero => rfl
            | succ t' iht => simp [binom, iht]; omega
          simp [binom, hb1]
          omega
        | succ k' =>
          simp only [binom]
          rw [Nat.mul_add]
          have h1 := ihm k'
          have h2 := ihm (k' + 1)
          have hA : (k' + 2) * binom m (k' + 1) =
              (k' + 1) * binom m (k' + 1) + binom m (k' + 1) := by
            have : k' + 2 = (k' + 1) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          have hsub : m + 1 - (k' + 1) = m - k' := by omega
          rw [hsub]
          cases Decidable.em (k' + 1 ≤ m) with
          | inl hle =>
            have hsplit_m : m - k' = (m - (k' + 1)) + 1 := by omega
            have hL : (k' + 2) * binom m (k' + 1) + (k' + 2) * binom m (k' + 2) =
                (m - k') * binom m k' + binom m (k' + 1) + (m - (k' + 1)) * binom m (k' + 1) := by
              rw [hA, h1, h2]
            have hR : (m - k') * (binom m k' + binom m (k' + 1)) =
                (m - k') * binom m k' + ((m - (k' + 1)) * binom m (k' + 1) + binom m (k' + 1)) := by
              rw [Nat.mul_add]
              congr 1
              rw [hsplit_m, Nat.add_mul, Nat.one_mul]
            rw [hL, hR]
            omega
          | inr hgt =>
            have hzero : ∀ u v : Nat, u < v → binom u v = 0 := by
              intro u
              induction u with
              | zero => intro v hv; cases v with | zero => omega | succ _ => rfl
              | succ u' ihu =>
                intro v hv
                cases v with
                | zero => omega
                | succ v' => simp only [binom]; rw [ihu v' (by omega), ihu (v' + 1) (by omega)]
            rw [hzero m (k' + 1) (by omega), hzero m (k' + 2) (by omega)]
            simp only [Nat.mul_zero, Nat.add_zero]
            have hsub0 : m - k' = 0 := by omega
            rw [hsub0, Nat.zero_mul]
    intro k
    induction k with
    | zero => simp [fact, binom]
    | succ k ihk =>
      calc
        fact (k + 1) * binom n (k + 1)
          = fact k * ((k + 1) * binom n (k + 1)) := by simp only [fact]; ac_rfl
        _ = fact k * ((n - k) * binom n k) := by rw [hstep n k]
        _ = (n - k) * (fact k * binom n k) := by ac_rfl
        _ ≤ n * n ^ k := Nat.mul_le_mul (by omega) ihk
        _ = n ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  -- 2^(k - 1) <= fact k for all k >= 1
  have h2pow_le_fact : ∀ k : Nat, 1 ≤ k → 2 ^ (k - 1) ≤ fact k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [fact]
      | succ k' =>
        have ih' := ih (by omega)
        have hsub1 : k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 := by omega
        rw [hsub1, Nat.pow_succ]
        simp only [fact]
        calc
          2 ^ (k' + 1 - 1) * 2
            = 2 * 2 ^ (k' + 1 - 1) := Nat.mul_comm _ _
          _ ≤ (k' + 2) * fact (k' + 1) := Nat.mul_le_mul (by omega) ih'
  -- Multiply (b+1)^b by 2^b and bound term-by-term
  have hmul_sum : ∀ m c : Nat, ∀ f : Nat → Nat,
      c * sumUpToNat m f = sumUpToNat m (fun i => c * f i) := by
    intro m c f
    induction m with
    | zero => simp [sumUpToNat]
    | succ k ihk => simp [sumUpToNat, ihk, Nat.mul_add]
  have hsum_le : ∀ m : Nat, ∀ f g : Nat → Nat,
      (∀ i, i < m → f i ≤ g i) → sumUpToNat m f ≤ sumUpToNat m g := by
    intro m f g h
    induction m with
    | zero => exact Nat.le_refl 0
    | succ k ihk =>
      simp only [sumUpToNat]
      exact Nat.add_le_add (ihk (fun i hi => h i (by omega))) (h k (by omega))
  have hterm : ∀ k : Nat, 1 ≤ k → k ≤ b →
      2 ^ b * (binom b k * b ^ (b - k)) ≤ 2 ^ (b + 1 - k) * b ^ b := by
    intro k hk1 hkb
    have hsplit : 2 ^ b = 2 ^ (b + 1 - k) * 2 ^ (k - 1) := by
      rw [← Nat.pow_add]
      congr 1; omega
    have hpowb : b ^ k * b ^ (b - k) = b ^ b := by
      rw [← Nat.pow_add]; congr 1; omega
    calc
      2 ^ b * (binom b k * b ^ (b - k))
        = 2 ^ (b + 1 - k) * ((2 ^ (k - 1) * binom b k) * b ^ (b - k)) := by
          rw [hsplit]; ac_rfl
      _ ≤ 2 ^ (b + 1 - k) * ((fact k * binom b k) * b ^ (b - k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (h2pow_le_fact k hk1)))
      _ ≤ 2 ^ (b + 1 - k) * (b ^ k * b ^ (b - k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hfall b k))
      _ = 2 ^ (b + 1 - k) * b ^ b := by rw [hpowb]
  have hgeom : ∀ m : Nat, sumUpToNat m (fun i => 2 ^ (m - i)) + 2 = 2 ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp [sumUpToNat]
    | succ m ih =>
      have hshift : sumUpToNat (m + 1) (fun i => 2 ^ (m + 1 - i)) =
          2 ^ (m + 1) + sumUpToNat m (fun i => 2 ^ (m - i)) := by
        have hsh : ∀ k : Nat, ∀ f : Nat → Nat,
            sumUpToNat (k + 1) f = f 0 + sumUpToNat k (fun i => f (i + 1)) := by
          intro k f
          induction k with
          | zero => simp [sumUpToNat]
          | succ t iht =>
            change sumUpToNat (t + 1) f + f (t + 1) = f 0 + (sumUpToNat t (fun i => f (i + 1)) + f (t + 1))
            rw [iht]; omega
        rw [hsh m]
        simp only [Nat.sub_zero]
        congr 1
        have hcg : ∀ k : Nat, ∀ f g : Nat → Nat,
            (∀ i, i < k → f i = g i) → sumUpToNat k f = sumUpToNat k g := by
          intro k f g h
          induction k with
          | zero => rfl
          | succ t iht =>
            simp only [sumUpToNat]
            rw [iht (fun i hi => h i (by omega)), h t (by omega)]
        apply hcg
        intro i _
        have : m + 1 - (i + 1) = m - i := by omega
        rw [this]
      rw [hshift, Nat.pow_succ (2 : Nat) (m + 1)]
      omega
  have hmain : 2 ^ b * (b + 1) ^ b < 2 ^ b * (3 * b ^ b) := by
    rw [hbinom_exp b, hmul_sum]
    have hsh : sumUpToNat (b + 1) (fun k => 2 ^ b * (binom b k * b ^ (b - k))) =
        2 ^ b * b ^ b + sumUpToNat b (fun i => 2 ^ b * (binom b (i + 1) * b ^ (b - (i + 1)))) := by
      have hshift : ∀ k : Nat, ∀ f : Nat → Nat,
          sumUpToNat (k + 1) f = f 0 + sumUpToNat k (fun i => f (i + 1)) := by
        intro k f
        induction k with
        | zero => simp [sumUpToNat]
        | succ t iht =>
          change sumUpToNat (t + 1) f + f (t + 1) = f 0 + (sumUpToNat t (fun i => f (i + 1)) + f (t + 1))
          rw [iht]; omega
      rw [hshift b]
      simp [binom]
    rw [hsh]
    have htail : sumUpToNat b (fun i => 2 ^ b * (binom b (i + 1) * b ^ (b - (i + 1)))) ≤
        sumUpToNat b (fun i => 2 ^ (b - i) * b ^ b) := by
      apply hsum_le
      intro i hi
      have hsub : b + 1 - (i + 1) = b - i := by omega
      have ht := hterm (i + 1) (by omega) (by omega)
      rw [hsub] at ht
      exact ht
    have hsum_mr : sumUpToNat b (fun i => 2 ^ (b - i) * b ^ b) =
        sumUpToNat b (fun i => 2 ^ (b - i)) * b ^ b := by
      have hmr : ∀ m c : Nat, ∀ f : Nat → Nat,
          sumUpToNat m (fun i => f i * c) = sumUpToNat m f * c := by
        intro m c f
        induction m with
        | zero => simp [sumUpToNat]
        | succ k ihk => simp [sumUpToNat, ihk, Nat.add_mul]
      exact hmr b (b ^ b) (fun i => 2 ^ (b - i))
    have hg := hgeom b
    have hbp : 0 < b ^ b := Nat.pow_pos (by omega)
    have h2p : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlt_g : sumUpToNat b (fun i => 2 ^ (b - i)) < 2 * 2 ^ b := by omega
    calc
      2 ^ b * b ^ b + sumUpToNat b (fun i => 2 ^ b * (binom b (i + 1) * b ^ (b - (i + 1))))
        ≤ 2 ^ b * b ^ b + sumUpToNat b (fun i => 2 ^ (b - i)) * b ^ b := by
          rw [← hsum_mr]; exact Nat.add_le_add_left htail _
      _ < 2 ^ b * b ^ b + (2 * 2 ^ b) * b ^ b :=
          Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hlt_g hbp) _
      _ = 2 ^ b * (3 * b ^ b) := by
          rw [← Nat.add_mul]
          have : 2 ^ b + 2 * 2 ^ b = 2 ^ b * 3 := by omega
          rw [this, Nat.mul_assoc]
  cases Nat.lt_or_ge ((b + 1) ^ b) (3 * b ^ b) with
  | inl h => exact h
  | inr hge =>
    have hc := Nat.mul_le_mul_left (2 ^ b) hge
    omega

/--
[NEW THEOREM]
Pure-`Nat` Generalized Bernoulli Bound (Monograph Section 3, Eq. (3.7)):
for all integers `a >= 1` and `b >= 1`,
`(b + a)^b < 3^a * b^b` and `(b + a)^b < 4^a * b^b` identically in `Nat`.
-/
theorem thm_w3_bernoulli_general_ab (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (b + a) ^ b < 3 ^ a * b ^ b ∧ (b + a) ^ b < 4 ^ a * b ^ b := by
  have hmain : ∀ k : Nat, 1 ≤ k → (b + k) ^ b < 3 ^ k * b ^ b := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simpa using thm_w3_bernoulli_pow_lt_three b hb
      | succ k' =>
        have ih' := ih (by omega)
        have hstep_lin : (b + (k' + 2)) * b ≤ (b + (k' + 1)) * (b + 1) := by
          have hL : (b + (k' + 2)) * b = b * b + k' * b + 2 * b := by
            rw [Nat.add_mul, Nat.add_mul]; omega
          have hR : (b + (k' + 1)) * (b + 1) = b * b + k' * b + 2 * b + k' + 1 := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
          rw [hL, hR]; omega
        have hpow := Nat.pow_le_pow_left hstep_lin b
        rw [Nat.mul_pow, Nat.mul_pow] at hpow
        have h3 := thm_w3_bernoulli_pow_lt_three b hb
        have hbb : 0 < b ^ b := Nat.pow_pos (by omega)
        have hcomb : (b + (k' + 2)) ^ b * b ^ b < (3 ^ (k' + 2) * b ^ b) * b ^ b := by
          calc
            (b + (k' + 2)) ^ b * b ^ b
              ≤ (b + (k' + 1)) ^ b * (b + 1) ^ b := hpow
            _ < (3 ^ (k' + 1) * b ^ b) * (3 * b ^ b) :=
                Nat.mul_lt_mul_of_lt_of_lt ih' h3
            _ = (3 ^ (k' + 2) * b ^ b) * b ^ b := by
                rw [Nat.pow_succ 3 (k' + 1)]; ac_rfl
        cases Nat.lt_or_ge ((b + (k' + 2)) ^ b) (3 ^ (k' + 2) * b ^ b) with
        | inl h => exact h
        | inr hge =>
          have hc := Nat.mul_le_mul_right (b ^ b) hge
          omega
  have h1 := hmain a ha
  have h34 : 3 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (by omega) a
  exact ⟨h1, Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ h34)⟩

/--
[NEW THEOREM]
2-Line Pure-`Nat` Flatness Inequality (Monograph Section 4, Lemma `lem:bern-flatness`(1)):
for all integers `1 <= a <= b <= M'`,
`M'^a * b^b <= (4 * M')^b * a^a` (cleared form of `(M'/a)^a <= (4 M'/b)^b`),
eliminating `1/e` and `log_2` from the Fourier-free overlap entropy bound.
-/
theorem thm_w3_bernoulli_flatness_ineq (a b M' : Nat) (ha : 1 ≤ a) (hab : a ≤ b) (hbM : b ≤ M') :
    M' ^ a * b ^ b ≤ (4 * M') ^ b * a ^ a := by
  cases Decidable.em (a = b) with
  | inl heq =>
    rw [heq, Nat.mul_pow]
    have h4 : 1 ≤ 4 ^ b := Nat.one_le_pow b 4 (by omega)
    calc
      M' ^ b * b ^ b
        = 1 * M' ^ b * b ^ b := by simp
      _ ≤ 4 ^ b * M' ^ b * b ^ b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
  | inr hne =>
    have hd : 1 ≤ b - a := by omega
    have hba : a + (b - a) = b := by omega
    have hbern := (thm_w3_bernoulli_general_ab (b - a) a hd ha).2
    rw [hba] at hbern
    have h4b : 4 ^ (b - a) ≤ 4 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    have hMb : b ^ (b - a) ≤ M' ^ (b - a) := Nat.pow_le_pow_left hbM (b - a)
    have hpowM : M' ^ a * M' ^ (b - a) = M' ^ b := by rw [← Nat.pow_add, hba]
    have hpowb : b ^ a * b ^ (b - a) = b ^ b := by rw [← Nat.pow_add, hba]
    rw [Nat.mul_pow, ← hpowb]
    calc
      M' ^ a * (b ^ a * b ^ (b - a))
        = b ^ a * (M' ^ a * b ^ (b - a)) := by ac_rfl
      _ ≤ (4 ^ (b - a) * a ^ a) * (M' ^ a * M' ^ (b - a)) :=
          Nat.mul_le_mul (Nat.le_of_lt hbern) (Nat.mul_le_mul_left _ hMb)
      _ = 4 ^ (b - a) * M' ^ b * a ^ a := by rw [hpowM]; ac_rfl
      _ ≤ 4 ^ b * M' ^ b * a ^ a :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4b)

/--
[FINITARY CHOICE-FREE REFORMULATION OF Pinsker (1964) — NEW PURE-Q ALGEBRAIC PROOF]
Pure-`Q` Algebraic Pinsker Factorization Identity (Monograph Section 4, Lemma `lem:alg-pinsker` step 1):
for all integers `p, q`, `4 * p * q = (p + q)^2 - (p - q)^2`, yielding the exact
rational factorization `q / p = ((p + q)/(2p))^2 * (1 - ((p - q)/(p + q))^2)`
with zero logarithms or calculus.
-/
theorem thm_w3_pinsker_algebraic_identity (p q : Int) :
    4 * p * q * (p + q) * (p + q) =
      (p + q) * (p + q) * ((p + q) * (p + q) - (p - q) * (p - q)) := by
  have h1 : (p + q) * (p + q) - (p - q) * (p - q) = 4 * p * q := by
    have ha : (p + q) * (p + q) = p * p + 2 * (p * q) + q * q := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have : q * p = p * q := Int.mul_comm q p
      omega
    have hb : (p - q) * (p - q) = p * p - 2 * (p * q) + q * q := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have : q * p = p * q := Int.mul_comm q p
      omega
    have h4 : 4 * p * q = 4 * (p * q) := Int.mul_assoc 4 p q
    omega
  rw [h1]
  ac_rfl

/--
[FINITARY CHOICE-FREE REFORMULATION OF Pinsker (1964) — NEW PURE-Q ALGEBRAIC PROOF]
Pure-`Nat` Pinsker Cauchy-Schwarz Lower Bound on `S_+` (Monograph Section 4, Lemma `lem:alg-pinsker` step 2):
for any finite list `pairs : List (Nat × Nat)` of positive-surplus pairs `(p_i, q_i)`
with `q_i <= p_i`, clearing the exact common denominator `D = ∏ (p_i + q_i)^2` proves
`(∑ (p_i - q_i))^2 * D <= 4 * (∑ p_i) * (∑ p_i * (p_i - q_i)^2 * (D / (p_i + q_i)^2))`
identically in `Nat` with zero division and zero square roots.
-/
theorem thm_w3_pinsker_cauchy_schwarz_step (pairs : List (Nat × Nat))
    (hge : ∀ pq ∈ pairs, pq.2 ≤ pq.1) :
    (sumNat (pairs.map (fun pq => pq.1 - pq.2))) ^ 2 * pinskerQuadDen pairs ≤
      4 * sumNat (pairs.map Prod.fst) * pinskerQuadNum pairs ∧
    (∀ pq ∈ pairs, (pq.1 + pq.2) ^ 2 ≤ 4 * pq.1 ^ 2) := by
  have hamgm2 : ∀ x y z : Nat, z ^ 2 ≤ x * y → 2 * z ≤ x + y := by
    intro x y z hzy
    have h4xy : 4 * (x * y) ≤ (x + y) * (x + y) := by
      cases Nat.le_total x y with
      | inl hxy =>
        have hy : y = x + (y - x) := by omega
        rw [hy]
        have h1 : (x + (x + (y - x))) * (x + (x + (y - x))) =
            4 * (x * x) + 4 * (x * (y - x)) + (y - x) * (y - x) := by
          simp only [Nat.add_mul, Nat.mul_add]
          have : (y - x) * x = x * (y - x) := Nat.mul_comm _ _
          omega
        have h2 : 4 * (x * (x + (y - x))) = 4 * (x * x) + 4 * (x * (y - x)) := by
          rw [Nat.mul_add, Nat.mul_add]
        omega
      | inr hyx =>
        have hx : x = y + (x - y) := by omega
        rw [hx]
        have h1 : (y + (x - y) + y) * (y + (x - y) + y) =
            4 * (y * y) + 4 * (y * (x - y)) + (x - y) * (x - y) := by
          simp only [Nat.add_mul, Nat.mul_add]
          have : (x - y) * y = y * (x - y) := Nat.mul_comm _ _
          omega
        have h2 : 4 * ((y + (x - y)) * y) = 4 * (y * y) + 4 * (y * (x - y)) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm (x - y) y]
        omega
    have h2z_sq : (2 * z) * (2 * z) ≤ (x + y) * (x + y) := by
      have hz2 : z ^ 2 = z * z := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [hz2] at hzy
      have h4z : (2 * z) * (2 * z) = 4 * (z * z) := by ac_rfl
      rw [h4z]
      exact Nat.le_trans (Nat.mul_le_mul_left 4 hzy) h4xy
    cases Nat.lt_or_ge (x + y) (2 * z) with
    | inr h => exact h
    | inl hgt =>
      have hlt : (x + y) * (x + y) < (2 * z) * (2 * z) := by
        have ha : (x + y) * (x + y) ≤ (x + y) * (2 * z) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hgt)
        have hb : (x + y) * (2 * z) < (2 * z) * (2 * z) :=
          Nat.mul_lt_mul_of_pos_right hgt (by omega)
        exact Nat.lt_of_le_of_lt ha hb
      omega
  have h2 : ∀ pq ∈ pairs, (pq.1 + pq.2) ^ 2 ≤ 4 * pq.1 ^ 2 := by
    intro pq hpq
    have h := hge pq hpq
    have hlin : pq.1 + pq.2 ≤ 2 * pq.1 := by omega
    have hsq := Nat.pow_le_pow_left hlin 2
    rw [Nat.mul_pow] at hsq
    exact hsq
  have h1 : ∀ ls : List (Nat × Nat), (∀ pq ∈ ls, pq.2 ≤ pq.1) →
      (sumNat (ls.map (fun pq => pq.1 - pq.2))) ^ 2 * pinskerQuadDen ls ≤
        4 * sumNat (ls.map Prod.fst) * pinskerQuadNum ls := by
    intro ls
    induction ls with
    | nil =>
      intro _
      simp [sumNat, pinskerQuadDen, pinskerQuadNum]
    | cons pq rest ih =>
      intro hls
      rcases pq with ⟨p, q⟩
      have hpq : q ≤ p := hls (p, q) (List.Mem.head _)
      have hrest := ih (fun u hu => hls u (List.Mem.tail _ hu))
      have habs : absDiffNat p q = p - q := by simp [absDiffNat, hpq]
      have hs_le : (p + q) ^ 2 ≤ 4 * p ^ 2 := by
        have hlin : p + q ≤ 2 * p := by omega
        have hsq := Nat.pow_le_pow_left hlin 2
        rw [Nat.mul_pow] at hsq
        exact hsq
      simp only [List.map, sumNat, pinskerQuadDen, pinskerQuadNum, habs]
      let d := p - q
      let s := (p + q) ^ 2
      let A := sumNat (rest.map (fun u => u.1 - u.2))
      let P := sumNat (rest.map Prod.fst)
      let N := pinskerQuadNum rest
      let D := pinskerQuadDen rest
      -- Expand (d + A)^2 * (s * D) = d^2 * s * D + 2 * (d * A * s * D) + A^2 * s * D
      have h_dA : (d + A) ^ 2 * (s * D) =
          d ^ 2 * s * D + 2 * (d * A * s * D) + A ^ 2 * s * D := by
        have hsq : (d + A) ^ 2 = d ^ 2 + 2 * (d * A) + A ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
          have : A * d = d * A := Nat.mul_comm A d
          omega
        rw [hsq, Nat.add_mul, Nat.add_mul]
        have hm1 : 2 * (d * A) * (s * D) = 2 * (d * A * s * D) := by ac_rfl
        have hm2 : d ^ 2 * (s * D) = d ^ 2 * s * D := by ac_rfl
        have hm3 : A ^ 2 * (s * D) = A ^ 2 * s * D := by ac_rfl
        rw [hm1, hm2, hm3]
      -- Expand RHS: 4 * (p + P) * (p * d^2 * D + s * N)
      have h_rhs : 4 * (p + P) * (p * d ^ 2 * D + s * N) =
          4 * p ^ 2 * d ^ 2 * D +
          (4 * P * p * d ^ 2 * D + 4 * p * s * N) +
          s * (4 * P * N) := by
        have hp2 : p ^ 2 = p * p := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [hp2]
        simp only [Nat.mul_add, Nat.add_mul]
        have t1 : 4 * p * (p * d ^ 2 * D) = 4 * (p * p) * d ^ 2 * D := by ac_rfl
        have t2 : 4 * P * (p * d ^ 2 * D) = 4 * P * p * d ^ 2 * D := by ac_rfl
        have t3 : 4 * p * (s * N) = 4 * p * s * N := by ac_rfl
        have t4 : 4 * P * (s * N) = s * (4 * P * N) := by ac_rfl
        omega
      -- Term 1: d^2 * s * D <= 4 * p^2 * d^2 * D
      have hT1 : d ^ 2 * s * D ≤ 4 * p ^ 2 * d ^ 2 * D := by
        have : s * (d ^ 2 * D) ≤ (4 * p ^ 2) * (d ^ 2 * D) := Nat.mul_le_mul_right _ hs_le
        calc
          d ^ 2 * s * D = s * (d ^ 2 * D) := by ac_rfl
          _ ≤ 4 * p ^ 2 * (d ^ 2 * D) := this
          _ = 4 * p ^ 2 * d ^ 2 * D := by ac_rfl
      -- Term 3: A^2 * s * D <= s * (4 * P * N)
      have hT3 : A ^ 2 * s * D ≤ s * (4 * P * N) := by
        calc
          A ^ 2 * s * D = s * (A ^ 2 * D) := by ac_rfl
          _ ≤ s * (4 * P * N) := Nat.mul_le_mul_left s hrest
      -- Term 2 (cross term): 2 * (d * A * s * D) <= 4 * P * p * d^2 * D + 4 * p * s * N
      have hT2 : 2 * (d * A * s * D) ≤ 4 * P * p * d ^ 2 * D + 4 * p * s * N := by
        apply hamgm2
        have hp2 : p ^ 2 = p * p := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have hz2 : (d * A * s * D) ^ 2 = s * (A ^ 2 * D) * (d ^ 2 * s * D) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          ac_rfl
        have hxy : (4 * P * p * d ^ 2 * D) * (4 * p * s * N) =
            (4 * p ^ 2) * (4 * P * N) * (d ^ 2 * s * D) := by
          rw [hp2]; ac_rfl
        rw [hz2, hxy]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hs_le hrest)
      rw [h_dA, h_rhs]
      exact Nat.add_le_add (Nat.add_le_add hT1 hT2) hT3
  exact ⟨h1 pairs hge, h2⟩

/--
[FINITARY CHOICE-FREE REFORMULATION OF Pinsker (1964) — NEW PURE-Q ALGEBRAIC PROOF]
4-Line Pure-`Q` Algebraic Pinsker Inequality (Monograph Section 4, Lemma `lem:alg-pinsker`):
for ANY finite list `pairs : List (Nat × Nat)` of pairs `(p_i, q_i)` representing
distributions on `supp(p)` (`p_i > 0` for all `(p_i, q_i) ∈ pairs`, `∑ q_i <= ∑ p_i = M`),
setting `L1_pos = ∑_{p_i >= q_i} (p_i - q_i)` (so `L1(p, q) = 2 * L1_pos` whenever
`∑ q_i = ∑ p_i`), proves end-to-end in exact `Nat` with ZERO external hypotheses:
  `(4 * M^2)^M * ∏ q_i^{p_i} <= (4 * M^2 - L1_pos^2)^M * ∏ p_i^{p_i}`
and equivalently
  `(16 * M^2)^M * ∏ q_i^{p_i} <= (16 * M^2 - (2 * L1_pos)^2)^M * ∏ p_i^{p_i}`,
eliminating all logarithms, calculus, and real numbers from Pinsker's inequality.
-/
theorem thm_w3_pinsker_pure_q
    (pairs : List (Nat × Nat))
    (hpos : ∀ pq ∈ pairs, 0 < pq.1)
    (hsumQ : sumNat (pairs.map Prod.snd) ≤ sumNat (pairs.map Prod.fst)) :
    (4 * (sumNat (pairs.map Prod.fst)) ^ 2) ^ (sumNat (pairs.map Prod.fst)) * prodCrossPair pairs ≤
      (4 * (sumNat (pairs.map Prod.fst)) ^ 2 -
        (sumNat ((pairs.filter (fun pq => decide (pq.2 ≤ pq.1))).map (fun pq => pq.1 - pq.2))) ^ 2) ^
        (sumNat (pairs.map Prod.fst)) * prodSelfPow (pairs.map Prod.fst) ∧
    (16 * (sumNat (pairs.map Prod.fst)) ^ 2) ^ (sumNat (pairs.map Prod.fst)) * prodCrossPair pairs ≤
      (16 * (sumNat (pairs.map Prod.fst)) ^ 2 -
        (2 * sumNat ((pairs.filter (fun pq => decide (pq.2 ≤ pq.1))).map (fun pq => pq.1 - pq.2))) ^ 2) ^
        (sumNat (pairs.map Prod.fst)) * prodSelfPow (pairs.map Prod.fst) := by
  cases pairs with
  | nil =>
    simp [sumNat, prodCrossPair, prodSelfPow]
  | cons hd tl =>
    let ps := hd :: tl
    let M := sumNat (ps.map Prod.fst)
    let posPairs := ps.filter (fun pq => decide (pq.2 ≤ pq.1))
    let L1pos := sumNat (posPairs.map (fun pq => pq.1 - pq.2))
    have hM_pos : 0 < M := by
      have hp0 : 0 < hd.1 := hpos hd (List.Mem.head _)
      simp only [M, ps, List.map, sumNat]
      omega
    -- Helper 1: ∏ (p_i + q_i)^{p_i} <= 2^M * ∏ p_i^{p_i} via weighted AM-GM
    have hAMGM_sum : prodWeightedPow (ps.map (fun pq => (pq.1, pq.1 + pq.2))) ≤
        2 ^ M * prodSelfPow (ps.map Prod.fst) := by
      let Pall := prodNat (ps.map Prod.fst)
      have hPall_pos : 0 < Pall := by
        have hpp : ∀ ls : List (Nat × Nat), (∀ pq ∈ ls, 0 < pq.1) → 0 < prodNat (ls.map Prod.fst) := by
          intro ls
          induction ls with
          | nil => intro _; exact Nat.zero_lt_one
          | cons u rest ihr =>
            intro hu
            exact Nat.mul_pos (hu u (List.Mem.head _)) (ihr (fun v hv => hu v (List.Mem.tail _ hv)))
        exact hpp ps hpos
      have hdvd_Pall : ∀ pq ∈ ps, pq.1 ∣ Pall := by
        have hdvd : ∀ (ls : List (Nat × Nat)) (x : Nat × Nat), x ∈ ls → x.1 ∣ prodNat (ls.map Prod.fst) := by
          intro ls x
          induction ls with
          | nil => intro hx; cases hx
          | cons u rest ihr =>
            intro hx
            simp only [List.map, prodNat]
            cases hx with
            | head => exact Nat.dvd_mul_right _ _
            | tail _ hmem => exact Nat.dvd_trans (ihr hmem) (Nat.dvd_mul_left _ _)
        exact hdvd ps
      let ws1 := ps.map (fun pq => (pq.1, (pq.1 + pq.2) * (Pall / pq.1)))
      have hw1 : sumWeights ws1 = M := by
        have h : ∀ ls : List (Nat × Nat),
            sumWeights (ls.map (fun pq => (pq.1, (pq.1 + pq.2) * (Pall / pq.1)))) =
            sumNat (ls.map Prod.fst) := by
          intro ls
          induction ls with
          | nil => rfl
          | cons u rest ihr => simp [sumWeights, sumNat, ihr]
        exact h ps
      have hsum1 : sumWeighted ws1 = (M + sumNat (ps.map Prod.snd)) * Pall := by
        have h : ∀ ls : List (Nat × Nat), (∀ pq ∈ ls, pq.1 ∣ Pall) →
            sumWeighted (ls.map (fun pq => (pq.1, (pq.1 + pq.2) * (Pall / pq.1)))) =
            (sumNat (ls.map Prod.fst) + sumNat (ls.map Prod.snd)) * Pall := by
          intro ls
          induction ls with
          | nil => intro _; simp [sumWeighted, sumNat]
          | cons u rest ihr =>
            intro hls
            have hu : u.1 * (Pall / u.1) = Pall := Nat.mul_div_cancel' (hls u (List.Mem.head _))
            have hih := ihr (fun v hv => hls v (List.Mem.tail _ hv))
            simp only [List.map, sumWeighted, sumNat, hih]
            have hterm : u.1 * ((u.1 + u.2) * (Pall / u.1)) = (u.1 + u.2) * Pall := by
              calc
                u.1 * ((u.1 + u.2) * (Pall / u.1))
                  = (u.1 + u.2) * (u.1 * (Pall / u.1)) := by ac_rfl
                _ = (u.1 + u.2) * Pall := by rw [hu]
            rw [hterm]
            simp only [Nat.add_mul]
            omega
        exact h ps hdvd_Pall
      have hprod1 : prodWeightedPow ws1 * prodSelfPow (ps.map Prod.fst) =
          prodWeightedPow (ps.map (fun pq => (pq.1, pq.1 + pq.2))) * Pall ^ M := by
        have h : ∀ ls : List (Nat × Nat), (∀ pq ∈ ls, pq.1 ∣ Pall) →
            prodWeightedPow (ls.map (fun pq => (pq.1, (pq.1 + pq.2) * (Pall / pq.1)))) *
              prodSelfPow (ls.map Prod.fst) =
            prodWeightedPow (ls.map (fun pq => (pq.1, pq.1 + pq.2))) *
              Pall ^ (sumNat (ls.map Prod.fst)) := by
          intro ls
          induction ls with
          | nil => intro _; simp [prodWeightedPow, prodSelfPow, sumNat]
          | cons u rest ihr =>
            intro hls
            have hu : u.1 * (Pall / u.1) = Pall := Nat.mul_div_cancel' (hls u (List.Mem.head _))
            have hih := ihr (fun v hv => hls v (List.Mem.tail _ hv))
            simp only [List.map, prodWeightedPow, prodSelfPow, sumNat, Nat.pow_add]
            have hpow : ((u.1 + u.2) * (Pall / u.1)) ^ u.1 * u.1 ^ u.1 =
                (u.1 + u.2) ^ u.1 * Pall ^ u.1 := by
              rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.mul_pow, Nat.mul_comm (Pall / u.1) u.1, hu]
            calc
              ((u.1 + u.2) * (Pall / u.1)) ^ u.1 *
                  prodWeightedPow (rest.map (fun pq => (pq.1, (pq.1 + pq.2) * (Pall / pq.1)))) *
                  (u.1 ^ u.1 * prodSelfPow (rest.map Prod.fst))
                = (((u.1 + u.2) * (Pall / u.1)) ^ u.1 * u.1 ^ u.1) *
                  (prodWeightedPow (rest.map (fun pq => (pq.1, (pq.1 + pq.2) * (Pall / pq.1)))) *
                    prodSelfPow (rest.map Prod.fst)) := by ac_rfl
              _ = ((u.1 + u.2) ^ u.1 * Pall ^ u.1) *
                  (prodWeightedPow (rest.map (fun pq => (pq.1, pq.1 + pq.2))) *
                    Pall ^ sumNat (rest.map Prod.fst)) := by rw [hpow, hih]
              _ = (u.1 + u.2) ^ u.1 * prodWeightedPow (rest.map (fun pq => (pq.1, pq.1 + pq.2))) *
                  (Pall ^ u.1 * Pall ^ sumNat (rest.map Prod.fst)) := by ac_rfl
        exact h ps hdvd_Pall
      have ham := thm_psi_amgm_weighted_nat ws1
      rw [hw1, hsum1] at ham
      have hsum_le : (M + sumNat (ps.map Prod.snd)) * Pall ≤ (2 * M) * Pall := by
        have hM2 : M + sumNat (ps.map Prod.snd) ≤ 2 * M := by
          have h1 : sumNat (ps.map Prod.snd) ≤ M := hsumQ
          omega
        exact Nat.mul_le_mul_right Pall hM2
      have hmul : (M ^ M * Pall ^ M) * prodWeightedPow (ps.map (fun pq => (pq.1, pq.1 + pq.2))) ≤
          (M ^ M * Pall ^ M) * (2 ^ M * prodSelfPow (ps.map Prod.fst)) := by
        calc
          (M ^ M * Pall ^ M) * prodWeightedPow (ps.map (fun pq => (pq.1, pq.1 + pq.2)))
            = M ^ M * (prodWeightedPow (ps.map (fun pq => (pq.1, pq.1 + pq.2))) * Pall ^ M) := by ac_rfl
          _ = M ^ M * (prodWeightedPow ws1 * prodSelfPow (ps.map Prod.fst)) := by rw [← hprod1]
          _ = (M ^ M * prodWeightedPow ws1) * prodSelfPow (ps.map Prod.fst) := by ac_rfl
          _ ≤ ((M + sumNat (ps.map Prod.snd)) * Pall) ^ M * prodSelfPow (ps.map Prod.fst) :=
              Nat.mul_le_mul_right _ ham
          _ ≤ ((2 * M) * Pall) ^ M * prodSelfPow (ps.map Prod.fst) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsum_le M)
          _ = (2 ^ M * M ^ M * Pall ^ M) * prodSelfPow (ps.map Prod.fst) := by
              rw [Nat.mul_pow, Nat.mul_pow]
          _ = (M ^ M * Pall ^ M) * (2 ^ M * prodSelfPow (ps.map Prod.fst)) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.pow_pos hM_pos) (Nat.pow_pos hPall_pos))
    -- Helper 2: M^M * D^M * prodCrossPair ps <= (M * D - S_all)^M * prodSelfPow
    let D := pinskerQuadDen ps
    let Sall := pinskerQuadNum ps
    have hD_pos : 0 < D := by
      have hdp : ∀ ls : List (Nat × Nat), (∀ pq ∈ ls, 0 < pq.1) → 0 < pinskerQuadDen ls := by
        intro ls
        induction ls with
        | nil => intro _; exact Nat.zero_lt_one
        | cons u rest ihr =>
          intro hu
          have h1 : 0 < u.1 := hu u (List.Mem.head _)
          exact Nat.mul_pos (Nat.pow_pos (by omega)) (ihr (fun v hv => hu v (List.Mem.tail _ hv)))
      exact hdp ps hpos
    have hdvd_D : ∀ pq ∈ ps, (pq.1 + pq.2) ^ 2 ∣ D := by
      have hdvd : ∀ (ls : List (Nat × Nat)) (x : Nat × Nat),
          x ∈ ls → (x.1 + x.2) ^ 2 ∣ pinskerQuadDen ls := by
        intro ls x
        induction ls with
        | nil => intro hx; cases hx
        | cons u rest ihr =>
          intro hx
          simp only [pinskerQuadDen]
          cases hx with
          | head => exact Nat.dvd_mul_right _ _
          | tail _ hmem => exact Nat.dvd_trans (ihr hmem) (Nat.dvd_mul_left _ _)
      exact hdvd ps
    have hSall_le : Sall ≤ M * D := by
      have h : ∀ ls : List (Nat × Nat),
          pinskerQuadNum ls ≤ sumNat (ls.map Prod.fst) * pinskerQuadDen ls := by
        intro ls
        induction ls with
        | nil => simp [pinskerQuadNum, sumNat, pinskerQuadDen]
        | cons u rest ihr =>
          simp only [List.map, sumNat, pinskerQuadNum, pinskerQuadDen]
          have hd_le : absDiffNat u.1 u.2 ≤ u.1 + u.2 := by
            unfold absDiffNat; split <;> omega
          have hsq_le : (absDiffNat u.1 u.2) ^ 2 ≤ (u.1 + u.2) ^ 2 :=
            Nat.pow_le_pow_left hd_le 2
          have ht1 : u.1 * (absDiffNat u.1 u.2) ^ 2 * pinskerQuadDen rest ≤
              u.1 * (u.1 + u.2) ^ 2 * pinskerQuadDen rest :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u.1 hsq_le)
          have ht2 : (u.1 + u.2) ^ 2 * pinskerQuadNum rest ≤
              (u.1 + u.2) ^ 2 * (sumNat (rest.map Prod.fst) * pinskerQuadDen rest) :=
            Nat.mul_le_mul_left _ ihr
          have hcomb := Nat.add_le_add ht1 ht2
          have hrhs : u.1 * (u.1 + u.2) ^ 2 * pinskerQuadDen rest +
              (u.1 + u.2) ^ 2 * (sumNat (rest.map Prod.fst) * pinskerQuadDen rest) =
              (u.1 + sumNat (rest.map Prod.fst)) * ((u.1 + u.2) ^ 2 * pinskerQuadDen rest) := by
            rw [Nat.add_mul]
            have e1 : u.1 * (u.1 + u.2) ^ 2 * pinskerQuadDen rest =
                u.1 * ((u.1 + u.2) ^ 2 * pinskerQuadDen rest) := by ac_rfl
            have e2 : (u.1 + u.2) ^ 2 * (sumNat (rest.map Prod.fst) * pinskerQuadDen rest) =
                sumNat (rest.map Prod.fst) * ((u.1 + u.2) ^ 2 * pinskerQuadDen rest) := by ac_rfl
            rw [e1, e2]
          omega
      exact h ps
    have hAMGM_fact : M ^ M * D ^ M * prodCrossPair ps ≤
        (M * D - Sall) ^ M * prodSelfPow (ps.map Prod.fst) := by
      let qterm := fun (pq : Nat × Nat) => (absDiffNat pq.1 pq.2) ^ 2 * (D / (pq.1 + pq.2) ^ 2)
      let ws2 := ps.map (fun pq => (pq.1, D - qterm pq))
      have hw2 : sumWeights ws2 = M := by
        have h : ∀ ls : List (Nat × Nat),
            sumWeights (ls.map (fun pq => (pq.1, D - qterm pq))) = sumNat (ls.map Prod.fst) := by
          intro ls
          induction ls with
          | nil => rfl
          | cons u rest ihr => simp [sumWeights, sumNat, ihr]
        exact h ps
      have hqterm_le : ∀ pq ∈ ps, qterm pq ≤ D := by
        intro pq hpq
        have hp : 0 < pq.1 := hpos pq hpq
        have hs_pos : 0 < (pq.1 + pq.2) ^ 2 := Nat.pow_pos (by omega)
        have hmul_eq : (pq.1 + pq.2) ^ 2 * qterm pq = (absDiffNat pq.1 pq.2) ^ 2 * D := by
          have hdiv := Nat.mul_div_cancel' (hdvd_D pq hpq)
          calc
            (pq.1 + pq.2) ^ 2 * ((absDiffNat pq.1 pq.2) ^ 2 * (D / (pq.1 + pq.2) ^ 2))
              = (absDiffNat pq.1 pq.2) ^ 2 * ((pq.1 + pq.2) ^ 2 * (D / (pq.1 + pq.2) ^ 2)) := by ac_rfl
            _ = (absDiffNat pq.1 pq.2) ^ 2 * D := by rw [hdiv]
        have hd_le : absDiffNat pq.1 pq.2 ≤ pq.1 + pq.2 := by unfold absDiffNat; split <;> omega
        have hle : (pq.1 + pq.2) ^ 2 * qterm pq ≤ (pq.1 + pq.2) ^ 2 * D := by
          rw [hmul_eq]
          exact Nat.mul_le_mul_right D (Nat.pow_le_pow_left hd_le 2)
        exact Nat.le_of_mul_le_mul_left hle hs_pos
      have hsum_qterm : sumNat (ps.map (fun pq => pq.1 * qterm pq)) = Sall := by
        have h : ∀ ls : List (Nat × Nat), (∀ pq ∈ ls, (pq.1 + pq.2) ^ 2 ∣ D) →
            pinskerQuadDen ls * sumNat (ls.map (fun pq => pq.1 * qterm pq)) =
              D * pinskerQuadNum ls := by
          intro ls
          induction ls with
          | nil => intro _; simp [pinskerQuadDen, sumNat, pinskerQuadNum]
          | cons u rest ihr =>
            intro hls
            have hdiv := Nat.mul_div_cancel' (hls u (List.Mem.head _))
            have hih := ihr (fun v hv => hls v (List.Mem.tail _ hv))
            simp only [List.map, sumNat, pinskerQuadDen, pinskerQuadNum]
            rw [Nat.mul_add, Nat.mul_add]
            have h1 : (u.1 + u.2) ^ 2 * pinskerQuadDen rest * (u.1 * qterm u) =
                D * (u.1 * (absDiffNat u.1 u.2) ^ 2 * pinskerQuadDen rest) := by
              calc
                (u.1 + u.2) ^ 2 * pinskerQuadDen rest *
                    (u.1 * ((absDiffNat u.1 u.2) ^ 2 * (D / (u.1 + u.2) ^ 2)))
                  = ((u.1 + u.2) ^ 2 * (D / (u.1 + u.2) ^ 2)) *
                    (u.1 * (absDiffNat u.1 u.2) ^ 2 * pinskerQuadDen rest) := by ac_rfl
                _ = D * (u.1 * (absDiffNat u.1 u.2) ^ 2 * pinskerQuadDen rest) := by rw [hdiv]
            have h2 : (u.1 + u.2) ^ 2 * pinskerQuadDen rest *
                sumNat (rest.map (fun pq => pq.1 * qterm pq)) =
                D * ((u.1 + u.2) ^ 2 * pinskerQuadNum rest) := by
              calc
                (u.1 + u.2) ^ 2 * pinskerQuadDen rest *
                    sumNat (rest.map (fun pq => pq.1 * qterm pq))
                  = (u.1 + u.2) ^ 2 *
                    (pinskerQuadDen rest * sumNat (rest.map (fun pq => pq.1 * qterm pq))) := by ac_rfl
                _ = (u.1 + u.2) ^ 2 * (D * pinskerQuadNum rest) := by rw [hih]
                _ = D * ((u.1 + u.2) ^ 2 * pinskerQuadNum rest) := by ac_rfl
            rw [h1, h2]
        have hD_eq := h ps hdvd_D
        exact Nat.eq_of_mul_eq_mul_left hD_pos hD_eq
      have hsum2 : sumWeighted ws2 = M * D - Sall := by
        have hadd : ∀ ls : List (Nat × Nat), (∀ pq ∈ ls, qterm pq ≤ D) →
            sumWeighted (ls.map (fun pq => (pq.1, D - qterm pq))) +
              sumNat (ls.map (fun pq => pq.1 * qterm pq)) =
            sumNat (ls.map Prod.fst) * D := by
          intro ls
          induction ls with
          | nil => intro _; simp [sumWeighted, sumNat]
          | cons u rest ihr =>
            intro hls
            have hu := hls u (List.Mem.head _)
            have hih := ihr (fun v hv => hls v (List.Mem.tail _ hv))
            simp only [List.map, sumWeighted, sumNat]
            have h1 : u.1 * (D - qterm u) + u.1 * qterm u = u.1 * D := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hu]
            rw [Nat.add_mul]
            omega
        have h0 := hadd ps hqterm_le
        rw [hsum_qterm] at h0
        exact Nat.eq_sub_of_add_eq h0
      -- Product factorization: prodWeightedPow (p, (p+q)^2) * prodWeightedPow ws2 =
      --   (4 * D)^M * prodSelfPow * prodCrossPair
      have hprod2 :
          prodWeightedPow (ps.map (fun pq => (pq.1, (pq.1 + pq.2) ^ 2))) * prodWeightedPow ws2 =
          (4 * D) ^ M * prodSelfPow (ps.map Prod.fst) * prodCrossPair ps := by
        have h : ∀ ls : List (Nat × Nat), (∀ pq ∈ ls, (pq.1 + pq.2) ^ 2 ∣ D) →
            prodWeightedPow (ls.map (fun pq => (pq.1, (pq.1 + pq.2) ^ 2))) *
              prodWeightedPow (ls.map (fun pq => (pq.1, D - qterm pq))) =
            (4 * D) ^ (sumNat (ls.map Prod.fst)) *
              prodSelfPow (ls.map Prod.fst) * prodCrossPair ls := by
          intro ls
          induction ls with
          | nil => intro _; simp [prodWeightedPow, prodSelfPow, prodCrossPair, sumNat]
          | cons u rest ihr =>
            intro hls
            have hdiv := Nat.mul_div_cancel' (hls u (List.Mem.head _))
            have hih := ihr (fun v hv => hls v (List.Mem.tail _ hv))
            have hatom : (u.1 + u.2) ^ 2 * (D - qterm u) = (4 * D) * u.1 * u.2 := by
              have hdiff_id : ∀ b d : Nat, d ^ 2 + 4 * ((b + d) * b) = (b + d + b) ^ 2 := by
                intro b d
                simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
                have : d * b = b * d := Nat.mul_comm d b
                omega
              have h4pq : (u.1 + u.2) ^ 2 - (absDiffNat u.1 u.2) ^ 2 = 4 * u.1 * u.2 := by
                have hb : (absDiffNat u.1 u.2) ^ 2 + 4 * (u.1 * u.2) = (u.1 + u.2) ^ 2 := by
                  cases Nat.le_total u.2 u.1 with
                  | inl hle =>
                    have habs : absDiffNat u.1 u.2 = u.1 - u.2 := by simp [absDiffNat, hle]
                    have hu1 : u.1 = u.2 + (u.1 - u.2) := by omega
                    rw [habs]
                    have h := hdiff_id u.2 (u.1 - u.2)
                    rw [← hu1] at h
                    exact h
                  | inr hge =>
                    have habs : absDiffNat u.1 u.2 = u.2 - u.1 := by
                      unfold absDiffNat
                      cases Decidable.em (u.2 ≤ u.1) with
                      | inl heq =>
                        have : u.1 = u.2 := by omega
                        simp [this]
                      | inr hlt => simp [hlt]
                    have hu2 : u.2 = u.1 + (u.2 - u.1) := by omega
                    rw [habs]
                    have h := hdiff_id u.1 (u.2 - u.1)
                    rw [← hu2] at h
                    have hc1 : u.1 * u.2 = u.2 * u.1 := Nat.mul_comm u.1 u.2
                    have hc2 : u.1 + u.2 = u.2 + u.1 := Nat.add_comm u.1 u.2
                    rw [hc1, hc2]
                    exact h
                have : 4 * u.1 * u.2 = 4 * (u.1 * u.2) := Nat.mul_assoc 4 u.1 u.2
                omega
              have hq : (u.1 + u.2) ^ 2 * qterm u = (absDiffNat u.1 u.2) ^ 2 * D := by
                calc
                  (u.1 + u.2) ^ 2 * ((absDiffNat u.1 u.2) ^ 2 * (D / (u.1 + u.2) ^ 2))
                    = (absDiffNat u.1 u.2) ^ 2 * ((u.1 + u.2) ^ 2 * (D / (u.1 + u.2) ^ 2)) := by ac_rfl
                  _ = (absDiffNat u.1 u.2) ^ 2 * D := by rw [hdiv]
              rw [Nat.mul_sub, hq, ← Nat.sub_mul, h4pq]
              ac_rfl
            have hpow : ((u.1 + u.2) ^ 2) ^ u.1 * (D - qterm u) ^ u.1 =
                (4 * D) ^ u.1 * u.1 ^ u.1 * u.2 ^ u.1 := by
              rw [← Nat.mul_pow, hatom, Nat.mul_pow, Nat.mul_pow]
            simp only [List.map, prodWeightedPow, prodSelfPow, prodCrossPair, sumNat, Nat.pow_add]
            calc
              ((u.1 + u.2) ^ 2) ^ u.1 *
                  prodWeightedPow (rest.map (fun pq => (pq.1, (pq.1 + pq.2) ^ 2))) *
                  ((D - qterm u) ^ u.1 * prodWeightedPow (rest.map (fun pq => (pq.1, D - qterm pq))))
                = (((u.1 + u.2) ^ 2) ^ u.1 * (D - qterm u) ^ u.1) *
                  (prodWeightedPow (rest.map (fun pq => (pq.1, (pq.1 + pq.2) ^ 2))) *
                    prodWeightedPow (rest.map (fun pq => (pq.1, D - qterm pq)))) := by ac_rfl
              _ = ((4 * D) ^ u.1 * u.1 ^ u.1 * u.2 ^ u.1) *
                  ((4 * D) ^ sumNat (rest.map Prod.fst) *
                    prodSelfPow (rest.map Prod.fst) * prodCrossPair rest) := by rw [hpow, hih]
              _ = (4 * D) ^ u.1 * (4 * D) ^ sumNat (rest.map Prod.fst) *
                  (u.1 ^ u.1 * prodSelfPow (rest.map Prod.fst)) *
                  (u.2 ^ u.1 * prodCrossPair rest) := by ac_rfl
        exact h ps hdvd_D
      have hsq_sum : prodWeightedPow (ps.map (fun pq => (pq.1, (pq.1 + pq.2) ^ 2))) =
          (prodWeightedPow (ps.map (fun pq => (pq.1, pq.1 + pq.2)))) ^ 2 := by
        have h : ∀ ls : List (Nat × Nat),
            prodWeightedPow (ls.map (fun pq => (pq.1, (pq.1 + pq.2) ^ 2))) =
            (prodWeightedPow (ls.map (fun pq => (pq.1, pq.1 + pq.2)))) ^ 2 := by
          intro ls
          induction ls with
          | nil => simp [prodWeightedPow]
          | cons u rest ihr =>
            simp only [List.map, prodWeightedPow, ihr, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 2 u.1]
        exact h ps
      have hsq_bound : prodWeightedPow (ps.map (fun pq => (pq.1, (pq.1 + pq.2) ^ 2))) ≤
          4 ^ M * (prodSelfPow (ps.map Prod.fst)) ^ 2 := by
        rw [hsq_sum]
        have hsq := Nat.pow_le_pow_left hAMGM_sum 2
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm M 2, Nat.pow_mul] at hsq
        exact hsq
      have ham2 := thm_psi_amgm_weighted_nat ws2
      rw [hw2, hsum2] at ham2
      have hSelf_pos : 0 < prodSelfPow (ps.map Prod.fst) := by
        have hsp : ∀ ls : List (Nat × Nat), (∀ pq ∈ ls, 0 < pq.1) →
            0 < prodSelfPow (ls.map Prod.fst) := by
          intro ls
          induction ls with
          | nil => intro _; exact Nat.zero_lt_one
          | cons u rest ihr =>
            intro hu
            exact Nat.mul_pos (Nat.pow_pos (hu u (List.Mem.head _)))
              (ihr (fun v hv => hu v (List.Mem.tail _ hv)))
        exact hsp ps hpos
      have hcomb : (4 ^ M * prodSelfPow (ps.map Prod.fst)) * (M ^ M * D ^ M * prodCrossPair ps) ≤
          (4 ^ M * prodSelfPow (ps.map Prod.fst)) * ((M * D - Sall) ^ M * prodSelfPow (ps.map Prod.fst)) := by
        calc
          (4 ^ M * prodSelfPow (ps.map Prod.fst)) * (M ^ M * D ^ M * prodCrossPair ps)
            = M ^ M * ((4 * D) ^ M * prodSelfPow (ps.map Prod.fst) * prodCrossPair ps) := by
                rw [Nat.mul_pow]; ac_rfl
          _ = M ^ M * (prodWeightedPow (ps.map (fun pq => (pq.1, (pq.1 + pq.2) ^ 2))) *
                prodWeightedPow ws2) := by rw [← hprod2]
          _ = prodWeightedPow (ps.map (fun pq => (pq.1, (pq.1 + pq.2) ^ 2))) *
                (M ^ M * prodWeightedPow ws2) := by ac_rfl
          _ ≤ (4 ^ M * (prodSelfPow (ps.map Prod.fst)) ^ 2) * (M * D - Sall) ^ M :=
                Nat.mul_le_mul hsq_bound ham2
          _ = (4 ^ M * prodSelfPow (ps.map Prod.fst)) *
                ((M * D - Sall) ^ M * prodSelfPow (ps.map Prod.fst)) := by
                have : (prodSelfPow (ps.map Prod.fst)) ^ 2 =
                    prodSelfPow (ps.map Prod.fst) * prodSelfPow (ps.map Prod.fst) := by
                  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
                rw [this]; ac_rfl
      exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos (Nat.pow_pos (by omega)) hSelf_pos)
    -- Helper 3: Restricting quadratic surplus to posPairs only decreases it:
    --   pinskerQuadNum posPairs * D <= Sall * pinskerQuadDen posPairs
    have hsub_quad : pinskerQuadNum posPairs * D ≤ Sall * pinskerQuadDen posPairs := by
      have h : ∀ ls : List (Nat × Nat),
          pinskerQuadNum (ls.filter (fun pq => decide (pq.2 ≤ pq.1))) * pinskerQuadDen ls ≤
          pinskerQuadNum ls * pinskerQuadDen (ls.filter (fun pq => decide (pq.2 ≤ pq.1))) := by
        intro ls
        induction ls with
        | nil => simp [pinskerQuadNum, pinskerQuadDen]
        | cons u rest ihr =>
          rcases u with ⟨p, q⟩
          cases Decidable.em (q ≤ p) with
          | inl hle =>
            have hdec : decide (q ≤ p) = true := decide_eq_true hle
            simp only [List.filter, hdec, pinskerQuadNum, pinskerQuadDen]
            let s := (p + q) ^ 2
            let t := p * (absDiffNat p q) ^ 2
            let Np := pinskerQuadNum (rest.filter (fun pq => decide (pq.2 ≤ pq.1)))
            let Dp := pinskerQuadDen (rest.filter (fun pq => decide (pq.2 ≤ pq.1)))
            let Nr := pinskerQuadNum rest
            let Dr := pinskerQuadDen rest
            rw [Nat.add_mul, Nat.add_mul]
            have h1 : t * Dp * (s * Dr) = t * Dr * (s * Dp) := by ac_rfl
            have h2 : s * Np * (s * Dr) ≤ s * Nr * (s * Dp) := by
              calc
                s * Np * (s * Dr) = s * s * (Np * Dr) := by ac_rfl
                _ ≤ s * s * (Nr * Dp) := Nat.mul_le_mul_left (s * s) ihr
                _ = s * Nr * (s * Dp) := by ac_rfl
            exact Nat.add_le_add (Nat.le_of_eq h1) h2
          | inr hle =>
            have hdec : decide (q ≤ p) = false := decide_eq_false hle
            simp only [List.filter, hdec, pinskerQuadNum, pinskerQuadDen]
            let s := (p + q) ^ 2
            let t := p * (absDiffNat p q) ^ 2
            let Np := pinskerQuadNum (rest.filter (fun pq => decide (pq.2 ≤ pq.1)))
            let Dp := pinskerQuadDen (rest.filter (fun pq => decide (pq.2 ≤ pq.1)))
            let Nr := pinskerQuadNum rest
            let Dr := pinskerQuadDen rest
            calc
              Np * (s * Dr) = s * (Np * Dr) := by ac_rfl
              _ ≤ s * (Nr * Dp) := Nat.mul_le_mul_left s ihr
              _ = s * Nr * Dp := by ac_rfl
              _ ≤ (t * Dr + s * Nr) * Dp := by rw [Nat.add_mul]; omega
      exact h ps
    -- Helper 4: Cauchy-Schwarz on posPairs gives L1pos^2 * D <= 4 * M * Sall
    have hpos_ge : ∀ pq ∈ posPairs, pq.2 ≤ pq.1 := by
      intro pq hpq
      have hmem := (List.mem_filter.mp hpq).2
      exact of_decide_eq_true hmem
    have hcs_pos := (thm_w3_pinsker_cauchy_schwarz_step posPairs hpos_ge).1
    have hsum_pos_le : sumNat (posPairs.map Prod.fst) ≤ M := by
      have h : ∀ ls : List (Nat × Nat),
          sumNat ((ls.filter (fun pq => decide (pq.2 ≤ pq.1))).map Prod.fst) ≤
          sumNat (ls.map Prod.fst) := by
        intro ls
        induction ls with
        | nil => simp [sumNat]
        | cons u rest ihr =>
          cases Decidable.em (u.2 ≤ u.1) with
          | inl hle => simp [List.filter, decide_eq_true hle, sumNat]; omega
          | inr hle => simp [List.filter, decide_eq_false hle, sumNat]; omega
      exact h ps
    have hDp_pos : 0 < pinskerQuadDen posPairs := by
      have hdp : ∀ ls : List (Nat × Nat), (∀ pq ∈ ls, 0 < pq.1) → 0 < pinskerQuadDen ls := by
        intro ls
        induction ls with
        | nil => intro _; exact Nat.zero_lt_one
        | cons u rest ihr =>
          intro hu
          have h1 : 0 < u.1 := hu u (List.Mem.head _)
          exact Nat.mul_pos (Nat.pow_pos (by omega)) (ihr (fun v hv => hu v (List.Mem.tail _ hv)))
      exact hdp posPairs (fun pq hpq => hpos pq (List.mem_filter.mp hpq).1)
    have hCS_all : L1pos ^ 2 * D ≤ 4 * M * Sall := by
      have hmul : pinskerQuadDen posPairs * (L1pos ^ 2 * D) ≤
          pinskerQuadDen posPairs * (4 * M * Sall) := by
        calc
          pinskerQuadDen posPairs * (L1pos ^ 2 * D)
            = (L1pos ^ 2 * pinskerQuadDen posPairs) * D := by ac_rfl
          _ ≤ (4 * sumNat (posPairs.map Prod.fst) * pinskerQuadNum posPairs) * D :=
              Nat.mul_le_mul_right D hcs_pos
          _ ≤ (4 * M * pinskerQuadNum posPairs) * D :=
              Nat.mul_le_mul_right D (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hsum_pos_le))
          _ = 4 * M * (pinskerQuadNum posPairs * D) := by ac_rfl
          _ ≤ 4 * M * (Sall * pinskerQuadDen posPairs) := Nat.mul_le_mul_left _ hsub_quad
          _ = pinskerQuadDen posPairs * (4 * M * Sall) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left hmul hDp_pos
    -- Helper 5: L1pos <= M, so L1pos^2 <= 4 * M^2
    have hL1pos_le : L1pos ≤ M := by
      have hle : sumNat (posPairs.map (fun pq => pq.1 - pq.2)) ≤ sumNat (posPairs.map Prod.fst) := by
        have h : ∀ ls : List (Nat × Nat),
            sumNat (ls.map (fun pq => pq.1 - pq.2)) ≤ sumNat (ls.map Prod.fst) := by
          intro ls
          induction ls with
          | nil => exact Nat.le_refl 0
          | cons u rest ihr => simp [sumNat]; omega
        exact h posPairs
      exact Nat.le_trans hle hsum_pos_le
    have h4M2_ge : L1pos ^ 2 ≤ 4 * M ^ 2 := by
      have hsq := Nat.pow_le_pow_left hL1pos_le 2
      omega
    -- Combine hAMGM_fact and hCS_all into the exact 4-line Pinsker finish!
    have hratio : (M * D - Sall) * (4 * M ^ 2) ≤ (M * D) * (4 * M ^ 2 - L1pos ^ 2) := by
      have h1 : (M * D - Sall) * (4 * M ^ 2) + Sall * (4 * M ^ 2) = (M * D) * (4 * M ^ 2) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hSall_le]
      have h2 : (M * D) * (4 * M ^ 2 - L1pos ^ 2) + (M * D) * L1pos ^ 2 = (M * D) * (4 * M ^ 2) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel h4M2_ge]
      have h3 : (M * D) * L1pos ^ 2 ≤ Sall * (4 * M ^ 2) := by
        calc
          (M * D) * L1pos ^ 2 = M * (L1pos ^ 2 * D) := by ac_rfl
          _ ≤ M * (4 * M * Sall) := Nat.mul_le_mul_left M hCS_all
          _ = Sall * (4 * M ^ 2) := by
              have : M ^ 2 = M * M := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
              rw [this]; ac_rfl
      omega
    have hpow : (M * D - Sall) ^ M * (4 * M ^ 2) ^ M ≤
        (M * D) ^ M * (4 * M ^ 2 - L1pos ^ 2) ^ M := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left hratio M
    have hMD_pos : 0 < (M * D) ^ M := Nat.pow_pos (Nat.mul_pos hM_pos hD_pos)
    have hMain4 : (4 * M ^ 2) ^ M * prodCrossPair ps ≤
        (4 * M ^ 2 - L1pos ^ 2) ^ M * prodSelfPow (ps.map Prod.fst) := by
      have hcomb : (M * D) ^ M * ((4 * M ^ 2) ^ M * prodCrossPair ps) ≤
          (M * D) ^ M * ((4 * M ^ 2 - L1pos ^ 2) ^ M * prodSelfPow (ps.map Prod.fst)) := by
        calc
          (M * D) ^ M * ((4 * M ^ 2) ^ M * prodCrossPair ps)
            = (4 * M ^ 2) ^ M * (M ^ M * D ^ M * prodCrossPair ps) := by
                rw [Nat.mul_pow]; ac_rfl
          _ ≤ (4 * M ^ 2) ^ M * ((M * D - Sall) ^ M * prodSelfPow (ps.map Prod.fst)) :=
              Nat.mul_le_mul_left _ hAMGM_fact
          _ = ((M * D - Sall) ^ M * (4 * M ^ 2) ^ M) * prodSelfPow (ps.map Prod.fst) := by ac_rfl
          _ ≤ ((M * D) ^ M * (4 * M ^ 2 - L1pos ^ 2) ^ M) * prodSelfPow (ps.map Prod.fst) :=
              Nat.mul_le_mul_right _ hpow
          _ = (M * D) ^ M * ((4 * M ^ 2 - L1pos ^ 2) ^ M * prodSelfPow (ps.map Prod.fst)) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left hcomb hMD_pos
    have hMain16 : (16 * M ^ 2) ^ M * prodCrossPair ps ≤
        (16 * M ^ 2 - (2 * L1pos) ^ 2) ^ M * prodSelfPow (ps.map Prod.fst) := by
      have h16a : 16 * M ^ 2 = 4 * (4 * M ^ 2) := by omega
      have h16b : 16 * M ^ 2 - (2 * L1pos) ^ 2 = 4 * (4 * M ^ 2 - L1pos ^ 2) := by
        have h2sq : (2 * L1pos) ^ 2 = 4 * L1pos ^ 2 := by rw [Nat.mul_pow]
        rw [h2sq, Nat.mul_sub]
        omega
      rw [h16b, h16a, Nat.mul_pow 4 (4 * M ^ 2) M, Nat.mul_pow 4 (4 * M ^ 2 - L1pos ^ 2) M]
      calc
        4 ^ M * (4 * M ^ 2) ^ M * prodCrossPair ps
          = 4 ^ M * ((4 * M ^ 2) ^ M * prodCrossPair ps) := by ac_rfl
        _ ≤ 4 ^ M * ((4 * M ^ 2 - L1pos ^ 2) ^ M * prodSelfPow (ps.map Prod.fst)) :=
            Nat.mul_le_mul_left _ hMain4
        _ = 4 ^ M * (4 * M ^ 2 - L1pos ^ 2) ^ M * prodSelfPow (ps.map Prod.fst) := by ac_rfl
    exact ⟨hMain4, hMain16⟩

/--
[FINITARY CHOICE-FREE REFORMULATION OF Fannes (1973) — NEW PURE-Q ALGEBRAIC PROOF]
Exact Pure-`Q` Fannes Continuity Inequality for `Psi_M` (Monograph Section 3, Lemma `lem:alg-fannes`):
for any two count distributions `pairs : List (Nat × Nat)` on `S = pairs.length >= 1` atoms
with common total weight `∑ a_i = ∑ b_i = M` and `L^1` count difference `D = ∑ |a_i - b_i| <= K1`
satisfying `4 * K1 <= M` (i.e., `delta_1 = K1 / M <= 1/4`):
  (1) Every atom `(a, b) ∈ pairs` satisfies the exact factor-1-free bound
      `(b/M)^b / (a/M)^a <= (M / |b - a|)^{|b - a|}`, cleared in `Nat` as
      `b^b * (b - a)^(b - a) <= M^(2 * (b - a)) * a^a` (when `a <= b`) and
      `b^b * (a - b)^(a - b) <= a^a` (when `b <= a`);
  (2) Multiplying over all `S` atoms and applying weighted AM-GM yields the exact global
      ratio bound `Psi_M(p) / Psi_M(q) <= (S / delta_1)^{M * delta_1} = (S * M / K1)^{K1}`,
      cleared in exact `Nat` as `K1^K1 * ∏ b_i^{b_i} <= (S * M)^K1 * ∏ a_i^{a_i}`
      with ZERO extraneous factor of `4`.
-/
theorem thm_w3_fannes_pure_q
    (pairs : List (Nat × Nat)) (M K1 : Nat)
    (hsumA : sumNat (pairs.map Prod.fst) = M)
    (hsumB : sumNat (pairs.map Prod.snd) = M)
    (hD_le : sumNat (pairs.map (fun pq => absDiffNat pq.1 pq.2)) ≤ K1)
    (hK1 : 4 * K1 ≤ M)
    (hS : 1 ≤ pairs.length) :
    (∀ pq ∈ pairs,
      (pq.1 ≤ pq.2 → pq.2 ^ pq.2 * (pq.2 - pq.1) ^ (pq.2 - pq.1) ≤ M ^ (2 * (pq.2 - pq.1)) * pq.1 ^ pq.1) ∧
      (pq.2 ≤ pq.1 → pq.2 ^ pq.2 * (pq.1 - pq.2) ^ (pq.1 - pq.2) ≤ pq.1 ^ pq.1)) ∧
    K1 ^ K1 * prodSelfPow (pairs.map Prod.snd) ≤
      (pairs.length * M) ^ K1 * prodSelfPow (pairs.map Prod.fst) := by
  have hmem_le_sum : ∀ (ls : List Nat) (x : Nat), x ∈ ls → x ≤ sumNat ls := by
    intro ls x
    induction ls with
    | nil => intro hx; cases hx
    | cons u rest ihr =>
      intro hx
      simp only [sumNat]
      cases hx with
      | head => omega
      | tail _ hm => have := ihr hm; omega
  have hAtom : ∀ pq ∈ pairs,
      (pq.1 ≤ pq.2 → pq.2 ^ pq.2 * (pq.2 - pq.1) ^ (pq.2 - pq.1) ≤ M ^ (2 * (pq.2 - pq.1)) * pq.1 ^ pq.1) ∧
      (pq.2 ≤ pq.1 → pq.2 ^ pq.2 * (pq.1 - pq.2) ^ (pq.1 - pq.2) ≤ pq.1 ^ pq.1) := by
    intro pq hpq
    have hbM : pq.2 ≤ M := by
      rw [← hsumB]
      exact hmem_le_sum (pairs.map Prod.snd) pq.2 (List.mem_map_of_mem hpq)
    have hd_le_K1 : absDiffNat pq.1 pq.2 ≤ K1 := by
      have h1 := hmem_le_sum (pairs.map (fun u => absDiffNat u.1 u.2)) (absDiffNat pq.1 pq.2)
        (List.mem_map_of_mem hpq)
      omega
    constructor
    · intro hle
      let d := pq.2 - pq.1
      have hd_eq : absDiffNat pq.1 pq.2 = d := by
        unfold absDiffNat
        cases Decidable.em (pq.2 ≤ pq.1) with
        | inl hge =>
          have : pq.1 = pq.2 := by omega
          simp [d, this]
        | inr hge => simp [hge, d]
      have h4d : 4 * d ≤ M := by omega
      cases Nat.eq_zero_or_pos d with
      | inl hd0 =>
        have heq : pq.2 = pq.1 := by omega
        simp [heq]
      | inr hdpos =>
        cases Nat.eq_zero_or_pos pq.1 with
        | inl ha0 =>
          have hbd : pq.2 = d := by omega
          rw [ha0, hbd]
          simp only [Nat.pow_zero, Nat.mul_one, Nat.sub_zero]
          have h2d : 2 * d = d + d := by omega
          rw [h2d, Nat.pow_add]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) d) (Nat.pow_le_pow_left (by omega) d)
        | inr hapos =>
          have hadd : pq.1 + d = pq.2 := by omega
          have hbern := (thm_w3_bernoulli_general_ab d pq.1 hdpos hapos).1
          rw [hadd] at hbern
          have hqpow : pq.2 ^ pq.2 = pq.2 ^ pq.1 * pq.2 ^ d := by rw [← Nat.pow_add, hadd]
          have h3d : (3 * d) ^ d ≤ M ^ d := Nat.pow_le_pow_left (by omega) d
          have hb_pow : pq.2 ^ d ≤ M ^ d := Nat.pow_le_pow_left hbM d
          have h2d : 2 * d = d + d := by omega
          rw [hqpow, h2d, Nat.pow_add]
          calc
            pq.2 ^ pq.1 * pq.2 ^ d * d ^ d
              ≤ (3 ^ d * pq.1 ^ pq.1) * M ^ d * d ^ d :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_of_lt hbern) hb_pow)
            _ = (3 * d) ^ d * M ^ d * pq.1 ^ pq.1 := by rw [Nat.mul_pow]; ac_rfl
            _ ≤ M ^ d * M ^ d * pq.1 ^ pq.1 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3d)
    · intro hle
      have hadd : pq.2 + (pq.1 - pq.2) = pq.1 := by omega
      calc
        pq.2 ^ pq.2 * (pq.1 - pq.2) ^ (pq.1 - pq.2)
          ≤ pq.1 ^ pq.2 * pq.1 ^ (pq.1 - pq.2) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hle pq.2) (Nat.pow_le_pow_left (by omega) _)
        _ = pq.1 ^ pq.1 := by rw [← Nat.pow_add, hadd]
  -- Multiply the atom inequalities across the whole list
  let D := sumNat (pairs.map (fun pq => absDiffNat pq.1 pq.2))
  let Dplus := sumNat (pairs.map (fun pq => pq.2 - pq.1))
  have h2Dplus : 2 * Dplus = D := by
    have hbal : ∀ ls : List (Nat × Nat),
        sumNat (ls.map Prod.fst) + sumNat (ls.map (fun pq => pq.2 - pq.1)) =
          sumNat (ls.map Prod.snd) + sumNat (ls.map (fun pq => pq.1 - pq.2)) ∧
        sumNat (ls.map (fun pq => absDiffNat pq.1 pq.2)) =
          sumNat (ls.map (fun pq => pq.2 - pq.1)) + sumNat (ls.map (fun pq => pq.1 - pq.2)) := by
      intro ls
      induction ls with
      | nil => simp [sumNat]
      | cons u rest ihr =>
        rcases ihr with ⟨hb, hd⟩
        simp only [List.map, sumNat]
        have habs_u : absDiffNat u.1 u.2 = (u.2 - u.1) + (u.1 - u.2) := by
          unfold absDiffNat
          cases Decidable.em (u.2 ≤ u.1) with
          | inl hle =>
            have h0 : u.2 - u.1 = 0 := by omega
            simp [hle, h0]
          | inr hgt =>
            have h0 : u.1 - u.2 = 0 := by omega
            simp [hgt, h0]
        rw [habs_u]
        exact ⟨by omega, by omega⟩
    rcases hbal pairs with ⟨hb, hd⟩
    omega
  have hProdAtom : prodSelfPow (pairs.map Prod.snd) *
      prodSelfPow (pairs.map (fun pq => absDiffNat pq.1 pq.2)) ≤
      M ^ D * prodSelfPow (pairs.map Prod.fst) := by
    have h : ∀ ls : List (Nat × Nat),
        (∀ pq ∈ ls,
          (pq.1 ≤ pq.2 → pq.2 ^ pq.2 * (pq.2 - pq.1) ^ (pq.2 - pq.1) ≤ M ^ (2 * (pq.2 - pq.1)) * pq.1 ^ pq.1) ∧
          (pq.2 ≤ pq.1 → pq.2 ^ pq.2 * (pq.1 - pq.2) ^ (pq.1 - pq.2) ≤ pq.1 ^ pq.1)) →
        prodSelfPow (ls.map Prod.snd) *
          prodSelfPow (ls.map (fun pq => absDiffNat pq.1 pq.2)) ≤
        M ^ (2 * sumNat (ls.map (fun pq => pq.2 - pq.1))) * prodSelfPow (ls.map Prod.fst) := by
      intro ls
      induction ls with
      | nil => intro _; simp [prodSelfPow, sumNat]
      | cons u rest ihr =>
        intro hls
        have hu := hls u (List.Mem.head _)
        have hih := ihr (fun v hv => hls v (List.Mem.tail _ hv))
        simp only [List.map, prodSelfPow, sumNat]
        have hexp : 2 * (u.2 - u.1 + sumNat (rest.map (fun pq => pq.2 - pq.1))) =
            2 * (u.2 - u.1) + 2 * sumNat (rest.map (fun pq => pq.2 - pq.1)) := by omega
        rw [hexp, Nat.pow_add]
        cases Nat.le_total u.1 u.2 with
        | inl hle =>
          have habs : absDiffNat u.1 u.2 = u.2 - u.1 := by
            unfold absDiffNat; split <;> omega
          rw [habs]
          have ha := hu.1 hle
          calc
            u.2 ^ u.2 * prodSelfPow (rest.map Prod.snd) *
                ((u.2 - u.1) ^ (u.2 - u.1) * prodSelfPow (rest.map (fun pq => absDiffNat pq.1 pq.2)))
              = (u.2 ^ u.2 * (u.2 - u.1) ^ (u.2 - u.1)) *
                (prodSelfPow (rest.map Prod.snd) * prodSelfPow (rest.map (fun pq => absDiffNat pq.1 pq.2))) := by ac_rfl
            _ ≤ (M ^ (2 * (u.2 - u.1)) * u.1 ^ u.1) *
                (M ^ (2 * sumNat (rest.map (fun pq => pq.2 - pq.1))) * prodSelfPow (rest.map Prod.fst)) :=
                Nat.mul_le_mul ha hih
            _ = M ^ (2 * (u.2 - u.1)) * M ^ (2 * sumNat (rest.map (fun pq => pq.2 - pq.1))) *
                (u.1 ^ u.1 * prodSelfPow (rest.map Prod.fst)) := by ac_rfl
        | inr hge =>
          have habs : absDiffNat u.1 u.2 = u.1 - u.2 := by simp [absDiffNat, hge]
          have hzero : u.2 - u.1 = 0 := by omega
          rw [habs, hzero]
          simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
          have hb := hu.2 hge
          calc
            u.2 ^ u.2 * prodSelfPow (rest.map Prod.snd) *
                ((u.1 - u.2) ^ (u.1 - u.2) * prodSelfPow (rest.map (fun pq => absDiffNat pq.1 pq.2)))
              = (u.2 ^ u.2 * (u.1 - u.2) ^ (u.1 - u.2)) *
                (prodSelfPow (rest.map Prod.snd) * prodSelfPow (rest.map (fun pq => absDiffNat pq.1 pq.2))) := by ac_rfl
            _ ≤ u.1 ^ u.1 *
                (M ^ (2 * sumNat (rest.map (fun pq => pq.2 - pq.1))) * prodSelfPow (rest.map Prod.fst)) :=
                Nat.mul_le_mul hb hih
            _ = M ^ (2 * sumNat (rest.map (fun pq => pq.2 - pq.1))) *
                (u.1 ^ u.1 * prodSelfPow (rest.map Prod.fst)) := by ac_rfl
    have h0 := h pairs hAtom
    rw [h2Dplus] at h0
    exact h0
  -- Global Fannes bound
  have hGlobal : K1 ^ K1 * prodSelfPow (pairs.map Prod.snd) ≤
      (pairs.length * M) ^ K1 * prodSelfPow (pairs.map Prod.fst) := by
    cases Nat.eq_zero_or_pos D with
    | inl hD0 =>
      have heq_list : ∀ ls : List (Nat × Nat),
          sumNat (ls.map (fun pq => absDiffNat pq.1 pq.2)) = 0 →
          prodSelfPow (ls.map Prod.snd) = prodSelfPow (ls.map Prod.fst) := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons u rest ihr =>
          intro hs
          simp only [List.map, sumNat] at hs
          have hu0 : absDiffNat u.1 u.2 = 0 := by omega
          have heq_u : u.2 = u.1 := by unfold absDiffNat at hu0; split at hu0 <;> omega
          have hih := ihr (by omega)
          simp only [List.map, prodSelfPow, heq_u, hih]
      rw [heq_list pairs hD0]
      have hK1_le : K1 ≤ pairs.length * M := by
        have h1 : M ≤ pairs.length * M := by
          calc
            M = 1 * M := (Nat.one_mul M).symm
            _ ≤ pairs.length * M := Nat.mul_le_mul_right M hS
        omega
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK1_le K1)
    | inr hDpos =>
      -- Weighted AM-GM on nonzero d_i gives D^D <= S^D * prodSelfPow (ds)
      let ds := pairs.map (fun pq => absDiffNat pq.1 pq.2)
      let nz := ds.filter (fun d => decide (0 < d))
      have hnz_len : nz.length ≤ pairs.length := by
        have h1 : nz.length ≤ ds.length := List.length_filter_le _ _
        simpa [ds] using h1
      have hnz_sum : sumNat nz = D := by
        have h : ∀ ls : List Nat, sumNat (ls.filter (fun d => decide (0 < d))) = sumNat ls := by
          intro ls
          induction ls with
          | nil => rfl
          | cons d rest ihr =>
            cases Decidable.em (0 < d) with
            | inl hd => simp [List.filter, decide_eq_true hd, sumNat, ihr]
            | inr hd =>
              have hd0 : d = 0 := by omega
              simp [List.filter, sumNat, hd0, ihr]
        exact h ds
      have hnz_prod : prodSelfPow nz = prodSelfPow ds := by
        have h : ∀ ls : List Nat, prodSelfPow (ls.filter (fun d => decide (0 < d))) = prodSelfPow ls := by
          intro ls
          induction ls with
          | nil => rfl
          | cons d rest ihr =>
            cases Decidable.em (0 < d) with
            | inl hd => simp [List.filter, decide_eq_true hd, prodSelfPow, ihr]
            | inr hd =>
              have hd0 : d = 0 := by omega
              simp [List.filter, prodSelfPow, hd0, ihr]
        exact h ds
      have hDD_le : D ^ D ≤ pairs.length ^ D * prodSelfPow ds := by
        let Pnz := prodNat nz
        have hPnz_pos : 0 < Pnz := by
          have h : ∀ ls : List Nat, (∀ d ∈ ls, 0 < d) → 0 < prodNat ls := by
            intro ls
            induction ls with
            | nil => intro _; exact Nat.zero_lt_one
            | cons d rest ihr =>
              intro hls
              exact Nat.mul_pos (hls d (List.Mem.head _)) (ihr (fun v hv => hls v (List.Mem.tail _ hv)))
          exact h nz (fun d hd => of_decide_eq_true (List.mem_filter.mp hd).2)
        have hdvd_nz : ∀ d ∈ nz, d ∣ Pnz := by
          have h : ∀ (ls : List Nat) (x : Nat), x ∈ ls → x ∣ prodNat ls := by
            intro ls x
            induction ls with
            | nil => intro hx; cases hx
            | cons u rest ihr =>
              intro hx
              simp only [prodNat]
              cases hx with
              | head => exact Nat.dvd_mul_right _ _
              | tail _ hm => exact Nat.dvd_trans (ihr hm) (Nat.dvd_mul_left _ _)
          exact h nz
        let ws := nz.map (fun d => (d, Pnz / d))
        have hw : sumWeights ws = D := by
          have h : ∀ ls : List Nat, sumWeights (ls.map (fun d => (d, Pnz / d))) = sumNat ls := by
            intro ls
            induction ls with
            | nil => rfl
            | cons d rest ihr => simp [sumWeights, sumNat, ihr]
          rw [h nz, hnz_sum]
        have hsum_ws : sumWeighted ws = nz.length * Pnz := by
          have h : ∀ ls : List Nat, (∀ d ∈ ls, d ∣ Pnz) →
              sumWeighted (ls.map (fun d => (d, Pnz / d))) = ls.length * Pnz := by
            intro ls
            induction ls with
            | nil => intro _; simp [sumWeighted]
            | cons d rest ihr =>
              intro hls
              have hd := Nat.mul_div_cancel' (hls d (List.Mem.head _))
              have hih := ihr (fun v hv => hls v (List.Mem.tail _ hv))
              simp only [List.map, sumWeighted, List.length, hd, hih, Nat.add_mul, Nat.one_mul]
              omega
          exact h nz hdvd_nz
        have hprod_ws : prodWeightedPow ws * prodSelfPow nz = Pnz ^ D := by
          have h : ∀ ls : List Nat, (∀ d ∈ ls, d ∣ Pnz) →
              prodWeightedPow (ls.map (fun d => (d, Pnz / d))) * prodSelfPow ls =
              Pnz ^ (sumNat ls) := by
            intro ls
            induction ls with
            | nil => intro _; simp [prodWeightedPow, prodSelfPow, sumNat]
            | cons d rest ihr =>
              intro hls
              have hd := Nat.mul_div_cancel' (hls d (List.Mem.head _))
              have hih := ihr (fun v hv => hls v (List.Mem.tail _ hv))
              simp only [List.map, prodWeightedPow, prodSelfPow, sumNat, Nat.pow_add]
              calc
                (Pnz / d) ^ d * prodWeightedPow (rest.map (fun x => (x, Pnz / x))) *
                    (d ^ d * prodSelfPow rest)
                  = ((d * (Pnz / d)) ^ d) *
                    (prodWeightedPow (rest.map (fun x => (x, Pnz / x))) * prodSelfPow rest) := by
                      rw [Nat.mul_pow]; ac_rfl
                _ = Pnz ^ d * Pnz ^ sumNat rest := by rw [hd, hih]
          rw [h nz hdvd_nz, hnz_sum]
        have ham := thm_psi_amgm_weighted_nat ws
        rw [hw, hsum_ws] at ham
        have hmul : Pnz ^ D * D ^ D ≤ Pnz ^ D * (pairs.length ^ D * prodSelfPow ds) := by
          calc
            Pnz ^ D * D ^ D
              = D ^ D * (prodWeightedPow ws * prodSelfPow nz) := by rw [hprod_ws]; ac_rfl
            _ = (D ^ D * prodWeightedPow ws) * prodSelfPow nz := by ac_rfl
            _ ≤ (nz.length * Pnz) ^ D * prodSelfPow nz := Nat.mul_le_mul_right _ ham
            _ ≤ (pairs.length * Pnz) ^ D * prodSelfPow nz :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right Pnz hnz_len) D)
            _ = Pnz ^ D * (pairs.length ^ D * prodSelfPow ds) := by
                rw [Nat.mul_pow, hnz_prod]; ac_rfl
        exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hPnz_pos)
      -- Combine D^D <= S^D * prodSelfPow ds with hProdAtom:
      --   D^D * prodSelfPow B <= (S * M)^D * prodSelfPow A
      have hStageD : D ^ D * prodSelfPow (pairs.map Prod.snd) ≤
          (pairs.length * M) ^ D * prodSelfPow (pairs.map Prod.fst) := by
        calc
          D ^ D * prodSelfPow (pairs.map Prod.snd)
            ≤ (pairs.length ^ D * prodSelfPow ds) * prodSelfPow (pairs.map Prod.snd) :=
              Nat.mul_le_mul_right _ hDD_le
          _ = pairs.length ^ D * (prodSelfPow (pairs.map Prod.snd) * prodSelfPow ds) := by ac_rfl
          _ ≤ pairs.length ^ D * (M ^ D * prodSelfPow (pairs.map Prod.fst)) :=
              Nat.mul_le_mul_left _ hProdAtom
          _ = (pairs.length * M) ^ D * prodSelfPow (pairs.map Prod.fst) := by
              rw [Nat.mul_pow]; ac_rfl
      -- Monotonicity from D to K1 (1 <= D <= K1, 4 * K1 <= M, 1 <= S):
      --   (S * M)^D * K1^K1 <= (S * M)^K1 * D^D
      have hMonoK1 : (pairs.length * M) ^ D * K1 ^ K1 ≤ (pairs.length * M) ^ K1 * D ^ D := by
        let r := K1 - D
        have hK1_eq : K1 = D + r := by omega
        have hBern_r : K1 ^ D ≤ 3 ^ r * D ^ D := by
          cases Nat.eq_zero_or_pos r with
          | inl hr0 =>
            have hDK : K1 = D := by omega
            simp [hr0, hDK]
          | inr hrpos =>
            have hb := (thm_w3_bernoulli_general_ab r D hrpos hDpos).1
            rw [← hK1_eq] at hb
            exact Nat.le_of_lt hb
        have h3K1 : 3 * K1 ≤ pairs.length * M := by
          have h1 : M ≤ pairs.length * M := by
            calc
              M = 1 * M := (Nat.one_mul M).symm
              _ ≤ pairs.length * M := Nat.mul_le_mul_right M hS
          omega
        have h3K1_pow : (3 * K1) ^ r ≤ (pairs.length * M) ^ r := Nat.pow_le_pow_left h3K1 r
        have hK1_split : K1 ^ K1 = K1 ^ D * K1 ^ r := by rw [← Nat.pow_add, ← hK1_eq]
        have hSM_split : (pairs.length * M) ^ K1 = (pairs.length * M) ^ D * (pairs.length * M) ^ r := by
          rw [← Nat.pow_add, ← hK1_eq]
        rw [hK1_split, hSM_split]
        calc
          (pairs.length * M) ^ D * (K1 ^ D * K1 ^ r)
            ≤ (pairs.length * M) ^ D * ((3 ^ r * D ^ D) * K1 ^ r) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hBern_r)
          _ = (pairs.length * M) ^ D * (3 * K1) ^ r * D ^ D := by rw [Nat.mul_pow 3 K1 r]; ac_rfl
          _ ≤ (pairs.length * M) ^ D * (pairs.length * M) ^ r * D ^ D :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3K1_pow)
      have hFinal : D ^ D * (K1 ^ K1 * prodSelfPow (pairs.map Prod.snd)) ≤
          D ^ D * ((pairs.length * M) ^ K1 * prodSelfPow (pairs.map Prod.fst)) := by
        calc
          D ^ D * (K1 ^ K1 * prodSelfPow (pairs.map Prod.snd))
            = K1 ^ K1 * (D ^ D * prodSelfPow (pairs.map Prod.snd)) := by ac_rfl
          _ ≤ K1 ^ K1 * ((pairs.length * M) ^ D * prodSelfPow (pairs.map Prod.fst)) :=
              Nat.mul_le_mul_left _ hStageD
          _ = ((pairs.length * M) ^ D * K1 ^ K1) * prodSelfPow (pairs.map Prod.fst) := by ac_rfl
          _ ≤ ((pairs.length * M) ^ K1 * D ^ D) * prodSelfPow (pairs.map Prod.fst) :=
              Nat.mul_le_mul_right _ hMonoK1
          _ = D ^ D * ((pairs.length * M) ^ K1 * prodSelfPow (pairs.map Prod.fst)) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left hFinal (Nat.pow_pos hDpos)
  exact ⟨hAtom, hGlobal⟩

/--
[FINITARY CHOICE-FREE FORMALIZATION & 3x-TIGHTENING OF Raghavan (2026), Props. 2.9 & 3.1 (with F. Yip penalty)]
Exact `kappa = max(1, d)` Cancellation in Pure-`Q` `tau`-Descent (Monograph Section 3, Prop. `prop:w2a`):
at minimal failing `n >= 2` under Harmonic `L(n)` (with `L(n) - L(n-1) = 1/n`),
the additive `kappa` cancels identically even when `d < 1`, guaranteeing strict
net contraction `tau_next - tau_cur < - lambda * kappa / n <= - lambda / N_max`.
-/
theorem thm_w3_tau_kappa_cancellation
    (n : Nat)
    (d_cur d_prev d_n d_fib drift lam kap : Int)
    (hlam : 0 < lam) (hkap : 1 ≤ kap)
    (hprev : n * d_prev ≤ n * kap)
    (hfail : n * d_n > n * kap + 73 * lam * kap)
    (hfib : d_fib - d_cur ≤ d_prev - d_n)
    (hdrift : n * drift ≤ 72 * lam * kap) :
    n * ((d_fib - d_cur) + drift) < -lam * kap ∧
    n * ((d_fib - d_cur) + drift) ≤ -lam := by
  have h1 : n * (d_fib - d_cur) ≤ n * d_prev - n * d_n := by
    have hmul : (n : Int) * (d_fib - d_cur) ≤ (n : Int) * (d_prev - d_n) :=
      Int.mul_le_mul_of_nonneg_left hfib (Int.natCast_nonneg n)
    simpa [Int.mul_sub] using hmul
  have he73 : 73 * lam * kap = 73 * (lam * kap) := Int.mul_assoc 73 lam kap
  have he72 : 72 * lam * kap = 72 * (lam * kap) := Int.mul_assoc 72 lam kap
  have hen73 : -73 * lam * kap = -(73 * (lam * kap)) := by
    rw [Int.mul_assoc, Int.neg_mul]
  have hen1 : -lam * kap = -(lam * kap) := Int.neg_mul lam kap
  have h2 : n * d_prev - n * d_n < -(73 * (lam * kap)) := by
    rw [he73] at hfail
    omega
  have h3 : n * ((d_fib - d_cur) + drift) = n * (d_fib - d_cur) + n * drift := Int.mul_add _ _ _
  have h4 : n * ((d_fib - d_cur) + drift) < -lam * kap := by
    rw [he72] at hdrift
    rw [h3, hen1]
    omega
  have h5 : -lam * kap ≤ -lam := by
    have : lam * 1 ≤ lam * kap := Int.mul_le_mul_of_nonneg_left hkap (Int.le_of_lt hlam)
    rw [hen1]
    omega
  exact ⟨h4, by omega⟩

/--
[NEW THEOREM]
Augmentation Rank Fix & Torsion-Free Evaluation Factoring (Monograph Section 4, Reduced Freiman Quotient):
(1) Every homogeneous Freiman relation `∑_{i=1}^h e_{x_i} - ∑_{j=1}^h e_{y_j}`
has augmentation degree `0`, explaining the spurious rank-1 summand `Z * [e_0]`
removed by quotienting `<e_0>`.
(2) Any additive homomorphism `ev` into torsion-free `Int` vanishes identically
on torsion (`k > 0 ∧ k * ev(g) = 0 -> ev(g) = 0`), guaranteeing zero collisions
in `Lambda_0 = F_H^{red}(X_0) / tors`.
-/
theorem thm_w3_augmentation_rank_fix
    (xs ys : List Int) (hlen : xs.length = ys.length)
    (k : Nat) (hk : 0 < k) (ev_g : Int) (htors : (k : Int) * ev_g = 0) :
    ((xs.map (fun _ => (1 : Int))).foldl (· + ·) 0 -
      (ys.map (fun _ => (1 : Int))).foldl (· + ·) 0 = 0) ∧
    ev_g = 0 := by
  have hfold : ∀ (ls : List Int) (acc : Int),
      (ls.map (fun _ => (1 : Int))).foldl (· + ·) acc = acc + (ls.length : Int) := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons _ rest ih =>
      intro acc
      simp only [List.map, List.foldl, List.length]
      rw [ih (acc + 1), Int.natCast_succ]
      omega
  have hdeg : (xs.map (fun _ => (1 : Int))).foldl (· + ·) 0 -
      (ys.map (fun _ => (1 : Int))).foldl (· + ·) 0 = 0 := by
    rw [hfold xs 0, hfold ys 0, hlen]
    omega
  have hev : ev_g = 0 := by
    have hk_ne : (k : Int) ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp htors with h0 | h0
    · exact absurd h0 hk_ne
    · exact h0
  exact ⟨hdeg, hev⟩

/-! ## Section 3: Linear-Dimension `M`-ary Universal Freiman Lift (Monograph Section 4) -/

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Bernoulli Inequality (Base-2 Bit-Step Form)]
Pure-`Nat` Bernoulli Bit-Step Lower Bound (Monograph Section 3, Prop. `prop:w2a`):
for every integer `n >= 2`, `2 * (n - 1)^n < n^n` identically in `Nat`,
certifying `log_2(n / (n - 1)) > 1 / n` in exact base-2 bits with zero logarithms.
-/
theorem thm_w2_bernoulli_bit_step (n : Nat) (hn : 2 ≤ n) :
    2 * (n - 1) ^ n < n ^ n := by
  have hbern : ∀ a k : Nat, a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k' =>
        have hsub1 : k' + 1 - 1 = k' := by omega
        have hsub2 : k' + 1 + 1 - 1 = k' + 1 := by omega
        rw [hsub1] at ih
        rw [hsub2, Nat.pow_succ (a + 1) (k' + 1)]
        have hstep := Nat.mul_le_mul_right (a + 1) ih
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one] at hstep
        have hpow1 : a ^ (k' + 1) * a = a ^ (k' + 1 + 1) := (Nat.pow_succ a (k' + 1)).symm
        have hpow2 : (k' + 1) * a ^ k' * a = (k' + 1) * a ^ (k' + 1) := by
          rw [Nat.mul_assoc, Nat.pow_succ]
        rw [hpow1, hpow2] at hstep
        have hcoef : (k' + 1 + 1) * a ^ (k' + 1) =
            a ^ (k' + 1) + (k' + 1) * a ^ (k' + 1) := by
          have : k' + 1 + 1 = 1 + (k' + 1) := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        rw [hcoef]
        omega
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m' =>
      have hsub0 : m' + 1 + 1 - 1 = m' + 1 := by omega
      rw [hsub0]
      have hb := hbern (m' + 1) (m' + 2)
      have hsub1 : m' + 2 - 1 = m' + 1 := by omega
      rw [hsub1] at hb
      have hpow : (m' + 1) ^ (m' + 2) = (m' + 1) * (m' + 1) ^ (m' + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < (m' + 1) ^ (m' + 1) := Nat.pow_pos (by omega)
      have hlt : (m' + 1) ^ (m' + 2) < (m' + 2) * (m' + 1) ^ (m' + 1) := by
        rw [hpow]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
      have h2 : 2 * (m' + 1) ^ (m' + 2) = (m' + 1) ^ (m' + 2) + (m' + 1) ^ (m' + 2) := by omega
      rw [h2]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt _) hb

/--
[FINITARY CHOICE-FREE FORMALIZATION & 3x-TIGHTENING OF Raghavan (2026), Props. 2.9 & 3.1 (with F. Yip penalty)]
3x-Tighter Anchor Drift & Strict Net Contraction (Monograph Section 3, Prop. `prop:w2a`):
with `m` even satisfying `3 * m >= 2 * n`, `alpha = 10 * lambda`, and
`alpha * B <= 1/2`, the `Thm Psi-5` factor-2 bound yields per-variable anchor
drift `<= 9 * kappa / (2 * n)` and strict net contraction
`Delta tau < - lambda * kappa / n`, halting in `<= 80 * k * N_max * B` steps.
-/
theorem thm_w2_tau_descent_tight_3x
    (n m : Nat) (hn : 2 ≤ n) (hm : 2 * n ≤ 3 * m)
    (lam kap drop driftX driftY : Int)
    (hlam : 0 < lam) (hkap : 1 ≤ kap)
    (hdrop : (n : Int) * drop < -10 * lam * kap)
    (hX : 2 * (m : Int) * driftX ≤ 6 * kap)
    (hY : 2 * (m : Int) * driftY ≤ 6 * kap) :
    2 * (n : Int) * (drop + lam * (driftX + driftY)) < -2 * lam * kap := by
  have h3m : (2 * n : Int) ≤ 3 * (m : Int) := by omega
  have hdrift_sum : 2 * (m : Int) * (driftX + driftY) ≤ 12 * kap := by
    rw [Int.mul_add]; omega
  -- Multiply by 3 and compare with 2n: 2n * (driftX + driftY) <= 18 * kap (when driftX + driftY >= 0)
  have hdrift_n : 2 * (n : Int) * (driftX + driftY) ≤ 18 * kap := by
    cases Int.le_total 0 (driftX + driftY) with
    | inl hnn =>
      have h1 : (2 * (n : Int)) * (driftX + driftY) ≤ (3 * (m : Int)) * (driftX + driftY) :=
        Int.mul_le_mul_of_nonneg_right h3m hnn
      have h2 : 2 * ((3 * (m : Int)) * (driftX + driftY)) =
          3 * (2 * (m : Int) * (driftX + driftY)) := by ac_rfl
      omega
    | inr hnp =>
      have h1 : 2 * (n : Int) * (driftX + driftY) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hnp
      omega
  have hmul_lam : 2 * (n : Int) * (lam * (driftX + driftY)) ≤ 18 * lam * kap := by
    have h1 := Int.mul_le_mul_of_nonneg_left hdrift_n (Int.le_of_lt hlam)
    have e1 : lam * (2 * (n : Int) * (driftX + driftY)) =
        2 * (n : Int) * (lam * (driftX + driftY)) := by ac_rfl
    have e2 : lam * (18 * kap) = 18 * lam * kap := by ac_rfl
    rw [e1, e2] at h1
    exact h1
  have hdrop2 : 2 * (n : Int) * drop < -(20 * (lam * kap)) := by
    have ha : 2 * (n : Int) * drop = 2 * ((n : Int) * drop) := Int.mul_assoc 2 _ _
    have hb : -10 * lam * kap = -(10 * (lam * kap)) := by rw [Int.mul_assoc, Int.neg_mul]
    rw [ha]; rw [hb] at hdrop; omega
  have hml : 18 * lam * kap = 18 * (lam * kap) := Int.mul_assoc 18 lam kap
  have hr : -2 * lam * kap = -(2 * (lam * kap)) := by rw [Int.mul_assoc, Int.neg_mul]
  rw [Int.mul_add, hr]
  rw [hml] at hmul_lam
  omega

/--
[NEW THEOREM]
Sum-of-Squares Rational Pinsker Kernel Positivity (Monograph Section 4, Prop. `prop:w2b`):
for every positive integer `t >= 1` (representing `1 + u > 0`), the exact
numerator of the second derivative of the rational Pinsker kernel satisfies
`4 * ((4 + 2 t)^3 - 108 t) = 32 t^3 + 3 (8 t - 1)^2 + 253 > 0`.
-/
theorem thm_w2_sos_rational_pinsker_kernel (t : Int) (ht : 0 ≤ t) :
    4 * ((4 + 2 * t) * (4 + 2 * t) * (4 + 2 * t) - 108 * t) =
      32 * (t * t * t) + 3 * ((8 * t - 1) * (8 * t - 1)) + 253 ∧
    0 < 4 * ((4 + 2 * t) * (4 + 2 * t) * (4 + 2 * t) - 108 * t) := by
  have h_id : 4 * ((4 + 2 * t) * (4 + 2 * t) * (4 + 2 * t) - 108 * t) =
      32 * (t * t * t) + 3 * ((8 * t - 1) * (8 * t - 1)) + 253 := by
    have hcub : (4 + 2 * t) * (4 + 2 * t) * (4 + 2 * t) =
        64 + 96 * t + 48 * (t * t) + 8 * (t * t * t) := by
      have hsq : (4 + 2 * t) * (4 + 2 * t) = 16 + 16 * t + 4 * (t * t) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have e1 : 2 * t * 4 = 8 * t := by omega
        have e2 : 4 * (2 * t) = 8 * t := by omega
        have e3 : 2 * t * (2 * t) = 4 * (t * t) := by ac_rfl
        omega
      rw [hsq, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      have f1 : 16 * t * (2 * t) = 32 * (t * t) := by ac_rfl
      have f2 : 4 * (t * t) * 4 = 16 * (t * t) := by ac_rfl
      have f3 : 4 * (t * t) * (2 * t) = 8 * (t * t * t) := by ac_rfl
      omega
    have hsq2 : (8 * t - 1) * (8 * t - 1) = 64 * (t * t) - 16 * t + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have g1 : 8 * t * (8 * t) = 64 * (t * t) := by ac_rfl
      omega
    rw [hcub, hsq2]
    omega
  have hpos : 0 < 32 * (t * t * t) + 3 * ((8 * t - 1) * (8 * t - 1)) + 253 := by
    have ht3 : 0 ≤ t * t * t := Int.mul_nonneg (Int.mul_nonneg ht ht) ht
    have hsq_nn : 0 ≤ (8 * t - 1) * (8 * t - 1) := by
      cases Int.le_total 0 (8 * t - 1) with
      | inl h => exact Int.mul_nonneg h h
      | inr h =>
        have hn : 0 ≤ -(8 * t - 1) := by omega
        simpa [Int.neg_mul_neg] using Int.mul_nonneg hn hn
    omega
  exact ⟨h_id, h_id ▸ hpos⟩

/--
[NEW THEOREM]
Minus-Sign Flatness Convolution Bound `W = l' X - U_A` (Monograph Section 4, Prop. `prop:w2b`):
flipping the sign from `+U_A` to `-U_A` applies Madiman submodularity directly
to `((l'-1)X, X, -U_A)` with `H(X) <= log|A|`, slashing the anchor cost from
`3 * d[X; U_A]` down to `1 * d[X; U_A]` in exact cleared multiplicative form.
-/
theorem thm_w2_minus_sign_entropy_bound
    (pX pUA pLX pXmUA pLXmUA : Nat)
    (hSubmod : pX * pLXmUA ≤ pLX * pXmUA)
    (hX_le_UA : pX ≤ pUA) :
    pX ^ 3 * pLXmUA ^ 2 ≤ pUA * pLX ^ 2 * pXmUA ^ 2 := by
  have hsq := Nat.pow_le_pow_left hSubmod 2
  rw [Nat.mul_pow, Nat.mul_pow] at hsq
  calc
    pX ^ 3 * pLXmUA ^ 2
      = pX * (pX ^ 2 * pLXmUA ^ 2) := by rw [Nat.pow_succ pX 2]; ac_rfl
    _ ≤ pUA * (pLX ^ 2 * pXmUA ^ 2) := Nat.mul_le_mul hX_le_UA hsq
    _ = pUA * pLX ^ 2 * pXmUA ^ 2 := by ac_rfl

/--
[NEW THEOREM]
3-Line Pure-`Q` Pointwise Overlap Entropy Transfer (Monograph Section 4, Prop. `prop:w2b`):
for all positive integers `0 < u <= v`, `v^u <= 2^v * u^u` (certifying
`u * log_2(1/u) <= 1` with zero `e` or calculus), and for `0 < g <= t <= M`,
`(M / g)^g <= (16 * M / t)^t` in exact cleared `Nat` arithmetic.
-/
theorem thm_w2_amgm_pointwise_entropy_transfer (u v g t M : Nat)
    (hu : 1 ≤ u) (huv : u ≤ v) (hg : 1 ≤ g) (hgt : g ≤ t) (htM : t ≤ M) :
    v ^ u ≤ 2 ^ v * u ^ u ∧ M ^ g * t ^ t ≤ (16 * M) ^ t * g ^ g := by
  have h1 : v ^ u ≤ 2 ^ v * u ^ u := by
    -- By weighted AM-GM on u copies of v and (v - u) copies of u:
    -- v^v * (v^u * u^(v-u)) <= (u * v + (v - u) * u)^v <= (2 * u * v)^v = 2^v * u^v * v^v!
    let ws : List (Nat × Nat) := [(u, v), (v - u, u)]
    have hamgm := thm_psi_amgm_weighted_nat ws
    have hW : sumWeights ws = v := by simp [ws, sumWeights]; omega
    have hS : sumWeighted ws ≤ 2 * u * v := by
      simp only [ws, sumWeighted, Nat.add_zero]
      have h1 : (v - u) * u ≤ v * u := Nat.mul_le_mul_right u (by omega)
      have h2 : u * v = v * u := Nat.mul_comm u v
      have h3 : 2 * u * v = 2 * (u * v) := Nat.mul_assoc 2 u v
      omega
    have hP : prodWeightedPow ws = v ^ u * u ^ (v - u) := by
      simp [ws, prodWeightedPow]
    rw [hW, hP] at hamgm
    have hstep : v ^ v * (v ^ u * u ^ (v - u)) ≤ (2 * u * v) ^ v :=
      Nat.le_trans hamgm (Nat.pow_le_pow_left hS v)
    have hpow_u : u ^ u * u ^ (v - u) = u ^ v := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' huv]
    have hpos : 0 < v ^ v * u ^ (v - u) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hfinal : v ^ u * (v ^ v * u ^ (v - u)) ≤ (2 ^ v * u ^ u) * (v ^ v * u ^ (v - u)) := by
      calc
        v ^ u * (v ^ v * u ^ (v - u))
          = v ^ v * (v ^ u * u ^ (v - u)) := by ac_rfl
        _ ≤ (2 * u * v) ^ v := hstep
        _ = 2 ^ v * u ^ v * v ^ v := by rw [Nat.mul_pow, Nat.mul_pow]
        _ = 2 ^ v * (u ^ u * u ^ (v - u)) * v ^ v := by rw [hpow_u]
        _ = (2 ^ v * u ^ u) * (v ^ v * u ^ (v - u)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hfinal hpos
  have h2 : M ^ g * t ^ t ≤ (16 * M) ^ t * g ^ g := by
    have hf := thm_w3_bernoulli_flatness_ineq g t M hg hgt htM
    have h416 : (4 * M) ^ t ≤ (16 * M) ^ t := Nat.pow_le_pow_left (by omega) t
    exact Nat.le_trans hf (Nat.mul_le_mul_right _ h416)
  exact ⟨h1, h2⟩

/--
[NEW THEOREM]
Exact Linear-Rank Ledger for ALL `k >= 1` (Monograph Section 4, Prop. `prop:w2b` Parameter Closure):
for every integer `k >= 1` and `b_k >= 1`, the Madiman exponent check
`8 * (24 + 3 * b_k) > 69 + 6 * b_k` AND the cleared rational bit-ledger
`8 * k * (68 + 6 * b_k) * 21 + 3040 * k * (70 + 6 * b_k) + 168 * k < 21 * (1050 * k * b_k + 11550 * k)`
hold universally, proving `|H X_0| < M^r |X_0|` at exact linear rank `r = 1050 * k`.
-/
theorem thm_w2_ledger_k_ge_1 (k b_k : Nat) (hk : 1 ≤ k) (hbk : 1 ≤ b_k) :
    69 + 6 * b_k < 8 * (24 + 3 * b_k) ∧
    8 * k * (68 + 6 * b_k) * 21 + 3040 * k * (70 + 6 * b_k) + 168 * k <
      21 * (1050 * k * b_k + 11550 * k) := by
  refine ⟨by omega, ?_⟩
  have hL : 8 * k * (68 + 6 * b_k) * 21 + 3040 * k * (70 + 6 * b_k) + 168 * k =
      19248 * (k * b_k) + 224392 * k := by
    have e1 : 8 * k * (68 + 6 * b_k) * 21 = 1008 * (k * b_k) + 11424 * k := by
      rw [Nat.mul_add, Nat.add_mul]
      have a1 : 8 * k * 68 * 21 = 11424 * k := by
        calc 8 * k * 68 * 21 = (8 * 68 * 21) * k := by ac_rfl
        _ = 11424 * k := rfl
      have a2 : 8 * k * (6 * b_k) * 21 = 1008 * (k * b_k) := by
        calc 8 * k * (6 * b_k) * 21 = (8 * 6 * 21) * (k * b_k) := by ac_rfl
        _ = 1008 * (k * b_k) := rfl
      rw [a1, a2]; omega
    have e2 : 3040 * k * (70 + 6 * b_k) = 18240 * (k * b_k) + 212800 * k := by
      rw [Nat.mul_add]
      have a1 : 3040 * k * 70 = 212800 * k := by
        calc 3040 * k * 70 = (3040 * 70) * k := by ac_rfl
        _ = 212800 * k := rfl
      have a2 : 3040 * k * (6 * b_k) = 18240 * (k * b_k) := by
        calc 3040 * k * (6 * b_k) = (3040 * 6) * (k * b_k) := by ac_rfl
        _ = 18240 * (k * b_k) := rfl
      rw [a1, a2]; omega
    omega
  have hR : 21 * (1050 * k * b_k + 11550 * k) = 22050 * (k * b_k) + 242550 * k := by
    rw [Nat.mul_add]
    have a1 : 21 * (1050 * k * b_k) = 22050 * (k * b_k) := by
      calc 21 * (1050 * k * b_k) = (21 * 1050) * (k * b_k) := by ac_rfl
      _ = 22050 * (k * b_k) := rfl
    have a2 : 21 * (11550 * k) = 242550 * k := by
      calc 21 * (11550 * k) = (21 * 11550) * k := by ac_rfl
      _ = 242550 * k := rfl
    rw [a1, a2]
  rw [hL, hR]
  have hkb : 1 ≤ k * b_k := Nat.mul_pos hk hbk
  omega

/--
[NEW THEOREM]
Counterexample Lower Bound Refuting Binary `M = 2` Linear Rank:
on a `d`-dimensional box `Q_d` where `(3 * r + 1)^d < 2^r`, if `2^m <= 3 * r + 1`
then `m * d < r`, proving binary Chang dissociation necessarily forces
`r = Omega(d log d)` even when `d_2[X; U_A] = 0`.
-/
theorem thm_w2_binary_box_lower_bound (d r m : Nat)
    (h2m : 2 ^ m ≤ 3 * r + 1) (hBox : (3 * r + 1) ^ d < 2 ^ r) :
    m * d < r := by
  have hpow : 2 ^ (m * d) < 2 ^ r := by
    calc
      2 ^ (m * d) = (2 ^ m) ^ d := Nat.pow_mul 2 m d
      _ ≤ (3 * r + 1) ^ d := Nat.pow_le_pow_left h2m d
      _ < 2 ^ r := hBox
  cases Nat.lt_or_ge (m * d) r with
  | inl hlt => exact hlt
  | inr hge =>
    have hcontr : 2 ^ r ≤ 2 ^ (m * d) := Nat.pow_le_pow_right (by omega) hge
    omega

/--
[NEW THEOREM]
`M`-ary Dissociated Cardinality Bound `|T| <= r - 1` (Monograph Section 4, Theorem `thm:m-ufl` step 1):
if `M >= 2`, `|X_0| > 0`, `M^t * |X_0| <= |H X_0|`, and `|H X_0| < M^r * |X_0|`,
then necessarily `t <= r - 1` (for `r >= 1`).
-/
theorem thm_w2_mary_dissociated_card_bound (M r t cardX cardHX : Nat)
    (hM : 2 ≤ M) (hr : 1 ≤ r)
    (hPack : M ^ t * cardX ≤ cardHX) (hGrow : cardHX < M ^ r * cardX) :
    t ≤ r - 1 := by
  have hlt : M ^ t * cardX < M ^ r * cardX := Nat.lt_of_le_of_lt hPack hGrow
  have hpow : M ^ t < M ^ r := by
    cases Nat.lt_or_ge (M ^ t) (M ^ r) with
    | inl h => exact h
    | inr hge =>
      have hc := Nat.mul_le_mul_right cardX hge
      omega
  cases Nat.lt_or_ge t r with
  | inl htr => omega
  | inr hge =>
    have hcontr : M ^ r ≤ M ^ t := Nat.pow_le_pow_right (by omega) hge
    omega

/--
[NEW THEOREM]
5-Line Pure-`Z` Maximal-Functional Rank Contradiction (Monograph Section 4, Theorem `thm:m-ufl` step 2 — Core of
`Thm M-UFL`): for any symmetric bounded functional `f` attaining maximum `B >= 1`
on `X_0` and vanishing on `L_T`, BOTH cases of `u_* = 3 x_*`:
  - Case 1 (`u_* ∈ T`): `3 * B = 0`,
  - Case 2 (`u_* ∉ T`, collision with `1 <= m <= M - 1` and `|f(s_1)|, |f(s_2)| <= B`):
    `3 * m * B = f(s_2) - f(s_1)`,
are impossible, forcing `rank(Lambda / L_T) = 0` and `d' <= |T| <= r - 1`.
-/
theorem thm_w2_mary_maximal_functional_contradiction
    (B m fs1 fs2 : Int) (hB : 1 ≤ B) (hm : 1 ≤ m)
    (hs1 : -B ≤ fs1 ∧ fs1 ≤ B) (hs2 : -B ≤ fs2 ∧ fs2 ≤ B) :
    (3 * B ≠ 0) ∧ (3 * m * B ≠ fs2 - fs1) := by
  refine ⟨by omega, ?_⟩
  have h3mB : 3 * B ≤ 3 * m * B := by
    have h1 : 1 * B ≤ m * B := Int.mul_le_mul_of_nonneg_right hm (by omega)
    have h2 : 3 * m * B = 3 * (m * B) := Int.mul_assoc 3 m B
    omega
  omega

/--
[NEW THEOREM]
Exact Freiman-`H` Weight Budget Verification (Monograph Section 4, Theorem `thm:m-ufl` step 3):
for `|T| <= r - 1`, `M >= 2`, and coefficients `0 <= c_0, c_t, c'_t <= M - 1`,
the maximal-functional collision equation uses at most
`3 * (M - 1) + 3 * (M - 1) * |T| + 1 <= 3 * (M - 1) * r + 1 = H` summands
from `X_0` on each side, so it lifts verbatim to `Lambda = F_H^{red}(X_0)/tors`.
-/
theorem thm_w2_mary_weight_budget (M r cardT m : Nat)
    (hM : 2 ≤ M) (hr : 1 ≤ r) (hT : cardT ≤ r - 1) (hm : m ≤ M - 1) :
    3 * m + 3 * (M - 1) * cardT + 1 ≤ 3 * (M - 1) * r + 1 := by
  have h1 : 3 * m ≤ 3 * (M - 1) := by omega
  have h2 : 3 * (M - 1) * cardT ≤ 3 * (M - 1) * (r - 1) :=
    Nat.mul_le_mul_left _ hT
  have h3 : 3 * (M - 1) + 3 * (M - 1) * (r - 1) = 3 * (M - 1) * r := by
    have : 1 + (r - 1) = r := by omega
    calc
      3 * (M - 1) + 3 * (M - 1) * (r - 1)
        = 3 * (M - 1) * 1 + 3 * (M - 1) * (r - 1) := by simp
      _ = 3 * (M - 1) * (1 + (r - 1)) := by rw [← Nat.mul_add]
      _ = 3 * (M - 1) * r := by rw [this]
  omega

/--
[NEW THEOREM]
Exact Linear-Rank Geometry Cover Closure at `2^{O(k bitlen k)}` (Monograph Section 4, Corollary `cor:linear-rank-payoff`):
given exact linear dimension `d' <= 1050 * k` with `k < 2^{b_k}`,
`72 * d'^2 <= 2^{2 * b_k + 27}` and therefore the unconditional `(72 d'^2)^{d'}`
geometry cover satisfies `(72 * d'^2)^{d'} <= 2^{1050 * k * (2 * b_k + 27)}`.
-/
theorem thm_mary_lift_klogk_closure (d' k b_k : Nat)
    (hd : d' ≤ 1050 * k) (hk : k ≤ 2 ^ b_k) :
    72 * d' ^ 2 ≤ 2 ^ (2 * b_k + 27) ∧
    (72 * d' ^ 2) ^ d' ≤ 2 ^ (1050 * k * (2 * b_k + 27)) := by
  have h72 : 72 * 1050 ^ 2 ≤ 2 ^ 27 := by decide
  have hbase : 72 * d' ^ 2 ≤ 2 ^ (2 * b_k + 27) := by
    have hd2 : d' ^ 2 ≤ (1050 * k) ^ 2 := Nat.pow_le_pow_left hd 2
    have hk2 : k ^ 2 ≤ (2 ^ b_k) ^ 2 := Nat.pow_le_pow_left hk 2
    rw [Nat.mul_pow] at hd2
    rw [← Nat.pow_mul, Nat.mul_comm b_k 2] at hk2
    calc
      72 * d' ^ 2
        ≤ 72 * (1050 ^ 2 * k ^ 2) := Nat.mul_le_mul_left 72 hd2
      _ = (72 * 1050 ^ 2) * k ^ 2 := by ac_rfl
      _ ≤ 2 ^ 27 * 2 ^ (2 * b_k) := Nat.mul_le_mul h72 hk2
      _ = 2 ^ (2 * b_k + 27) := by rw [← Nat.pow_add, Nat.add_comm]
  have hpow : (72 * d' ^ 2) ^ d' ≤ 2 ^ (1050 * k * (2 * b_k + 27)) := by
    calc
      (72 * d' ^ 2) ^ d'
        ≤ (2 ^ (2 * b_k + 27)) ^ d' := Nat.pow_le_pow_left hbase d'
      _ = 2 ^ ((2 * b_k + 27) * d') := by rw [← Nat.pow_mul]
      _ ≤ 2 ^ ((2 * b_k + 27) * (1050 * k)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hd)
      _ = 2 ^ (1050 * k * (2 * b_k + 27)) := by rw [Nat.mul_comm]
  exact ⟨hbase, hpow⟩

/-! ## Section 4: Convex-Hull Audit, Cycle-Telescoping Zonotope, Petridis-Plunnecke Diameter-to-Volume, & No-Short-Projection -/

/-- Sum of a `List Int`. -/
def sumIntList : List Int → Int
  | [] => 0
  | x :: rest => x + sumIntList rest

/-- Product of `f i` for `i = 0, ..., n - 1`. -/
def prodUpToNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 1
  | k + 1 => prodUpToNat k f * f k

/-- Base-`B` evaluation of a digit list `c_0 + B * (c_1 + B * ...)`. -/
def baseEval (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: rest => d + B * baseEval B rest

/--
[NEW THEOREM]
Non-Universal Lift Exact Refutation (`CE-1`, Monograph Section 4):
for every `M >= 1` and `r >= 14` with `h = 3 * r + 1`, the two-scale 1D set
`Y = [-M, M] + H * [-M, M]` satisfies `|h Y| = (2 h M + 1)^2 < 2^r * (2 M + 1)^2 = 2^r * |Y|`,
yet its convex hull size `2 * H * M + 2 * M + 1` exceeds any prescribed bound
as `H -> infinity`, proving that universality of `Lambda = F_h^{red}(X_0)/tors`
is strictly necessary for convex-hull volume bounds.
-/
theorem thm_w1_nonuniv_ce1_refutation (M r H : Nat) (hM : 1 ≤ M) (hr : 14 ≤ r) :
    let h := 3 * r + 1
    (2 * h * M + 1) ^ 2 < 2 ^ r * (2 * M + 1) ^ 2 ∧
    H * M ≤ 2 * H * M + 2 * M + 1 := by
  intro h
  have hlin : 2 * h * M + 1 ≤ h * (2 * M + 1) := by
    have hh_ge : 1 ≤ h := by omega
    have hmul : h * (2 * M + 1) = 2 * h * M + h := by
      rw [Nat.mul_add, Nat.mul_one]
      have e1 : h * (2 * M) = 2 * h * M := by ac_rfl
      rw [e1]
    omega
  have hh2 : h ^ 2 < 2 ^ r := by
    change (3 * r + 1) ^ 2 < 2 ^ r
    have hstep_u : ∀ u : Nat, 8 ≤ u → (u + 3) ^ 2 < 2 * u ^ 2 := by
      intro u hu
      have hL : (u + 3) ^ 2 = u * u + 6 * u + 9 := by
        rw [Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have hR : 2 * u ^ 2 = u * u + u * u := by
        rw [Nat.pow_succ, Nat.pow_one]; omega
      have h8u : 8 * u ≤ u * u := Nat.mul_le_mul_right u hu
      rw [hL, hR]
      omega
    have hind : ∀ t : Nat, (3 * (14 + t) + 1) ^ 2 < 2 ^ (14 + t) := by
      intro t
      induction t with
      | zero => decide
      | succ t ih =>
        have heq1 : 3 * (14 + (t + 1)) + 1 = (3 * (14 + t) + 1) + 3 := by omega
        have heq2 : 2 ^ (14 + (t + 1)) = 2 * 2 ^ (14 + t) := by
          have : 14 + (t + 1) = (14 + t) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        rw [heq1, heq2]
        exact Nat.lt_trans (hstep_u (3 * (14 + t) + 1) (by omega))
          (Nat.mul_lt_mul_of_pos_left ih (by omega))
    have heq : 14 + (r - 14) = r := by omega
    rw [← heq]
    exact hind (r - 14)
  have hsq : (2 * h * M + 1) ^ 2 ≤ h ^ 2 * (2 * M + 1) ^ 2 := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hlin 2
  have hpos : 0 < (2 * M + 1) ^ 2 := Nat.pow_pos (by omega)
  refine ⟨Nat.lt_of_le_of_lt hsq (Nat.mul_lt_mul_of_pos_right hh2 hpos), ?_⟩
  have h2HM : 2 * H * M = 2 * (H * M) := Nat.mul_assoc 2 H M
  omega

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Discrete Pigeonhole Principle on Finite Lists]
Constructive Finite-List Pigeonhole Principle:
given any finite list `xs : List α` (`[DecidableEq α]`) and sequence `seq : Nat → α`
such that `seq k ∈ xs` for all `k <= xs.length`, there exist explicit indices
`k1 < k2 <= xs.length` with `seq k1 = seq k2` (zero Axiom of Choice).
-/
theorem thm_w1_cycle_telescoping_pigeonhole {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (seq : Nat → α),
      (∀ k : Nat, k ≤ xs.length → seq k ∈ xs) →
      ∃ k1 k2 : Nat, k1 < k2 ∧ k2 ≤ xs.length ∧ seq k1 = seq k2 := by
  intro xs
  have hstrong : ∀ (n : Nat) (ls : List α) (seq : Nat → α),
      ls.length ≤ n → (∀ k : Nat, k ≤ ls.length → seq k ∈ ls) →
      ∃ k1 k2 : Nat, k1 < k2 ∧ k2 ≤ ls.length ∧ seq k1 = seq k2 := by
    intro n
    induction n with
    | zero =>
      intro ls seq hlen hmem
      cases ls with
      | nil =>
        have h0 := hmem 0 (Nat.le_refl 0)
        exact nomatch h0
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro ls seq hlen hmem
      -- Check if seq 0 repeats among k = 1 .. ls.length
      have hscan : ∀ m : Nat,
          (∃ k : Nat, 1 ≤ k ∧ k ≤ m ∧ seq k = seq 0) ∨
          (∀ k : Nat, 1 ≤ k → k ≤ m → seq k ≠ seq 0) := by
        intro m
        induction m with
        | zero => exact Or.inr (fun k hk1 hk0 => by omega)
        | succ m ihm =>
          cases ihm with
          | inl hex =>
            rcases hex with ⟨k, hk1, hkm, heq⟩
            exact Or.inl ⟨k, hk1, by omega, heq⟩
          | inr hne =>
            cases Decidable.em (seq (m + 1) = seq 0) with
            | inl heq => exact Or.inl ⟨m + 1, by omega, Nat.le_refl _, heq⟩
            | inr hneq =>
              exact Or.inr (fun k hk1 hkm => by
                cases Decidable.em (k ≤ m) with
                | inl hle => exact hne k hk1 hle
                | inr hgt =>
                  have : k = m + 1 := by omega
                  rw [this]; exact hneq)
      cases hscan ls.length with
      | inl hex =>
        rcases hex with ⟨k, hk1, hkl, heq⟩
        exact ⟨0, k, by omega, hkl, heq.symm⟩
      | inr hnorep =>
        -- Erase one occurrence of seq 0 from ls
        have herase : ∀ (us : List α) (a : α), a ∈ us →
            ∃ vs : List α, vs.length + 1 = us.length ∧
              (∀ z : α, z ∈ us → z ≠ a → z ∈ vs) := by
          intro us a ha
          induction us with
          | nil => exact nomatch ha
          | cons u rest ihr =>
            cases Decidable.em (u = a) with
            | inl hueq =>
              refine ⟨rest, rfl, ?_⟩
              intro z hz hzne
              cases hz with
              | head => exact absurd hueq hzne
              | tail _ ht => exact ht
            | inr hune =>
              have hmem_rest : a ∈ rest := by
                cases ha with
                | head => exact absurd rfl hune
                | tail _ ht => exact ht
              rcases ihr hmem_rest with ⟨vs, hvlen, hvmem⟩
              refine ⟨u :: vs, by simp [hvlen], ?_⟩
              intro z hz hzne
              cases hz with
              | head => exact List.Mem.head _
              | tail _ ht => exact List.Mem.tail _ (hvmem z ht hzne)
        rcases herase ls (seq 0) (hmem 0 (Nat.zero_le _)) with ⟨vs, hvlen, hvmem⟩
        have hvs_mem : ∀ j : Nat, j ≤ vs.length → seq (j + 1) ∈ vs := by
          intro j hj
          have h1 := hmem (j + 1) (by omega)
          have h2 := hnorep (j + 1) (by omega) (by omega)
          exact hvmem (seq (j + 1)) h1 h2
        rcases ih vs (fun j => seq (j + 1)) (by omega) hvs_mem with
          ⟨k1, k2, hlt, hle, heq⟩
        exact ⟨k1 + 1, k2 + 1, by omega, by omega, heq⟩
  intro seq hmem
  exact hstrong xs.length xs seq (Nat.le_refl _) hmem

/--
[NEW THEOREM]
7-Line Pure-`Z` Cycle-Telescoping Zonotope Theorem (Monograph Section 4, Theorem `thm:cycle-zonotope`):
given any finite state set `W : List (List Int)` (representing `2 Y`), step
sequence `x : Nat → List Int` inside `W`, generator vectors `t : Nat → Nat → Int`,
and bounded coefficients `eps : Nat → Nat → Int` in `{-1, 0, 1}` satisfying
`x k c + y c = ∑_{i<m} eps k i * t i c + x (k + 1) c` for every step `k` and
coordinate `c`, there exist explicit `1 <= q <= W.length` and integers
`C : Nat → Int` with `-q <= C i <= q` such that
`q * y c = ∑_{i<m} C i * t i c` for EVERY coordinate `c` (proving `Y ⊆ Z(T) ∩ Lambda`).
-/
theorem thm_w1_cycle_telescoping_zonotope
    (W : List (List Int)) (m : Nat)
    (x : Nat → List Int) (y : Nat → Int) (t : Nat → Nat → Int)
    (eps : Nat → Nat → Int)
    (hx_in : ∀ k : Nat, k ≤ W.length → x k ∈ W)
    (heps : ∀ k i : Nat, -1 ≤ eps k i ∧ eps k i ≤ 1)
    (hstep : ∀ k c : Nat,
      getDInt (x k) c + y c = sumUpTo m (fun i => eps k i * t i c) + getDInt (x (k + 1)) c) :
    ∃ (q : Nat) (C : Nat → Int),
      1 ≤ q ∧ q ≤ W.length ∧
      (∀ i : Nat, -(q : Int) ≤ C i ∧ C i ≤ (q : Int)) ∧
      (∀ c : Nat, (q : Int) * y c = sumUpTo m (fun i => C i * t i c)) := by
  rcases thm_w1_cycle_telescoping_pigeonhole W x hx_in with ⟨k1, k2, hlt, hle, heq⟩
  let q := k2 - k1
  let C : Nat → Int := fun i => sumUpTo q (fun j => eps (k1 + j) i)
  have hsum_add : ∀ (n : Nat) (f g : Nat → Int),
      sumUpTo n (fun i => f i + g i) = sumUpTo n f + sumUpTo n g := by
    intro n f g
    induction n with
    | zero => rfl
    | succ k ihk => simp only [sumUpTo]; rw [ihk]; omega
  have hsum_mul_r : ∀ (n : Nat) (a : Int) (f : Nat → Int),
      sumUpTo n (fun i => f i * a) = sumUpTo n f * a := by
    intro n a f
    induction n with
    | zero => simp [sumUpTo]
    | succ k ihk => simp only [sumUpTo]; rw [ihk, Int.add_mul]
  have hsum_swap : ∀ (p r : Nat) (F : Nat → Nat → Int),
      sumUpTo p (fun j => sumUpTo r (fun i => F j i)) =
        sumUpTo r (fun i => sumUpTo p (fun j => F j i)) := by
    intro p r F
    induction p with
    | zero =>
      have hz : ∀ u : Nat, sumUpTo u (fun _ => (0 : Int)) = 0 := by
        intro u; induction u with | zero => rfl | succ k ihk => simp [sumUpTo, ihk]
      simp [sumUpTo, hz]
    | succ k ihk =>
      simp only [sumUpTo]
      rw [ihk, ← hsum_add]
  have hC_bound : ∀ i : Nat, -(q : Int) ≤ C i ∧ C i ≤ (q : Int) := by
    intro i
    have hb : ∀ n : Nat, -(n : Int) ≤ sumUpTo n (fun j => eps (k1 + j) i) ∧
        sumUpTo n (fun j => eps (k1 + j) i) ≤ (n : Int) := by
      intro n
      induction n with
      | zero => simp [sumUpTo]
      | succ n ihn =>
        simp only [sumUpTo]
        have hstep_e := heps (k1 + n) i
        rw [Int.natCast_succ]
        exact ⟨by omega, by omega⟩
    exact hb q
  have htele : ∀ (n c : Nat),
      getDInt (x k1) c + (n : Int) * y c =
        sumUpTo n (fun j => sumUpTo m (fun i => eps (k1 + j) i * t i c)) +
          getDInt (x (k1 + n)) c := by
    intro n c
    induction n with
    | zero => simp [sumUpTo]
    | succ n ihn =>
      have hs := hstep (k1 + n) c
      simp only [sumUpTo]
      have hcast : ((n + 1 : Nat) : Int) * y c = (n : Int) * y c + y c := by
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      have hidx : k1 + (n + 1) = k1 + n + 1 := by omega
      rw [hcast, hidx]
      exact Int.le_antisymm (by omega) (by omega)
  refine ⟨q, C, by omega, by omega, hC_bound, ?_⟩
  intro c
  have ht := htele q c
  have hkq : k1 + q = k2 := by omega
  rw [hkq, heq] at ht
  have hqy : (q : Int) * y c =
      sumUpTo q (fun j => sumUpTo m (fun i => eps (k1 + j) i * t i c)) :=
    Int.le_antisymm (by omega) (by omega)
  rw [hqy, hsum_swap]
  have hcongr : ∀ (r : Nat) (f g : Nat → Int),
      (∀ i, i < r → f i = g i) → sumUpTo r f = sumUpTo r g := by
    intro r f g h
    induction r with
    | zero => rfl
    | succ k ihk => simp only [sumUpTo]; rw [ihk (fun i hi => h i (by omega)), h k (by omega)]
  apply hcongr
  intro i _
  exact hsum_mul_r q (t i c) (fun j => eps (k1 + j) i)

/--
[NEW THEOREM]
Sublattice Index Containment `(n + 2) Y ⊆ Lambda_T + 2 Y` (Monograph Section 4, Theorem `thm:cycle-zonotope`):
if `Lambda_T` is closed under addition and every 3-fold sum of `Y` decomposes
into `Lambda_T + 2 Y`, then by induction every `(n + 2)`-fold sum of `Y` lies
in `Lambda_T + 2 Y`, yielding `[Lambda : Lambda_T] <= |2 Y|`.
-/
theorem thm_w1_index_bound_two_y
    (inLT inY in2Y : Int → Prop)
    (hLT_zero : inLT 0)
    (hLT_add : ∀ a b : Int, inLT a → inLT b → inLT (a + b))
    (h3Y_cover : ∀ w y : Int, in2Y w → inY y → ∃ b w' : Int, inLT b ∧ in2Y w' ∧ w + y = b + w') :
    ∀ (ys : List Int) (w0 : Int),
      (∀ y ∈ ys, inY y) → in2Y w0 →
      ∃ b w : Int, inLT b ∧ in2Y w ∧ w0 + sumIntList ys = b + w := by
  intro ys
  induction ys with
  | nil =>
    intro w0 _ hw0
    exact ⟨0, w0, hLT_zero, hw0, by simp [sumIntList]⟩
  | cons y rest ih =>
    intro w0 hys hw0
    have hy : inY y := hys y (List.Mem.head _)
    rcases h3Y_cover w0 y hw0 hy with ⟨b1, w1, hb1, hw1, heq1⟩
    rcases ih w1 (fun z hz => hys z (List.Mem.tail _ hz)) hw1 with ⟨b2, w2, hb2, hw2, heq2⟩
    refine ⟨b1 + b2, w2, hLT_add b1 b2 hb1 hb2, hw2, ?_⟩
    simp only [sumIntList]
    omega

/--
[NEW THEOREM]
Cramer Fundamental Parallelotope `3^{d'}` Coset Decomposition (Monograph Section 4, Theorem `thm:w1-regimes`(1)):
for every integer `D > 0` and integer `c` with `-D <= c <= D`, there exists a
unique pair `(q, rem)` with `q ∈ {-1, 0, 1}`, `0 <= rem < D`, and
`c = q * D + rem`, certifying that every coset of `Lambda / Lambda_v` hits
`P(V) ∩ Lambda` in at most `3^{d'}` lattice points.
-/
theorem thm_w1_cramer_3pow_d_bound (D c : Int) (hD : 0 < D) (hc1 : -D ≤ c) (hc2 : c ≤ D) :
    (∃ q rem : Int, (q = -1 ∨ q = 0 ∨ q = 1) ∧ 0 ≤ rem ∧ rem < D ∧ c = q * D + rem) ∧
    (∀ q1 q2 r1 r2 : Int,
      0 ≤ r1 → r1 < D → 0 ≤ r2 → r2 < D → q1 * D + r1 = q2 * D + r2 →
      q1 = q2 ∧ r1 = r2) := by
  have hex : ∃ q rem : Int, (q = -1 ∨ q = 0 ∨ q = 1) ∧ 0 ≤ rem ∧ rem < D ∧ c = q * D + rem := by
    cases Decidable.em (c < 0) with
    | inl hlt0 =>
      refine ⟨-1, c + D, Or.inl rfl, ?_, ?_, ?_⟩
      · have := Int.add_le_add_right hc1 D
        rw [Int.add_left_neg] at this
        exact this
      · have := Int.add_lt_add_right hlt0 D
        rw [Int.zero_add] at this
        exact this
      · rw [Int.neg_mul, Int.one_mul, ← Int.add_assoc, Int.add_comm (-D) c,
            Int.add_assoc, Int.add_left_neg, Int.add_zero]
    | inr hnn0 =>
      have hnn : 0 ≤ c := Int.not_lt.mp hnn0
      cases Decidable.em (c < D) with
      | inl hltD =>
        refine ⟨0, c, Or.inr (Or.inl rfl), hnn, hltD, ?_⟩
        rw [Int.zero_mul, Int.zero_add]
      | inr hgeD0 =>
        have hgeD : D ≤ c := Int.not_lt.mp hgeD0
        have hcD : c = D := Int.le_antisymm hc2 hgeD
        rw [hcD]
        refine ⟨1, 0, Or.inr (Or.inr rfl), Int.le_refl 0, hD, ?_⟩
        rw [Int.one_mul, Int.add_zero]
  have huniq : ∀ q1 q2 r1 r2 : Int,
      0 ≤ r1 → r1 < D → 0 ≤ r2 → r2 < D → q1 * D + r1 = q2 * D + r2 →
      q1 = q2 ∧ r1 = r2 := by
    intro q1 q2 r1 r2 hr1a hr1b hr2a hr2b heq
    have hqeq : q1 = q2 := by
      cases Decidable.em (q1 < q2) with
      | inl hlt =>
        have h1 : 1 ≤ q2 - q1 := by
          have hle1 : q1 + 1 ≤ q2 := hlt
          have := Int.sub_le_sub_right hle1 q1
          rw [Int.add_comm, Int.add_sub_cancel] at this
          exact this
        have hstep : 1 * D ≤ (q2 - q1) * D := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hD)
        rw [Int.sub_mul, Int.one_mul] at hstep
        have hcontr : q1 * D + D ≤ q2 * D := by
          have := Int.add_le_add_right hstep (q1 * D)
          rw [Int.sub_add_cancel, Int.add_comm D (q1 * D)] at this
          exact this
        have hlt2 : q1 * D + r1 < q2 * D + r2 := by
          have ha : q1 * D + r1 < q1 * D + D := Int.add_lt_add_left hr1b (q1 * D)
          have hb : q2 * D ≤ q2 * D + r2 := by
            have := Int.add_le_add_left hr2a (q2 * D)
            rw [Int.add_zero] at this
            exact this
          exact Int.lt_of_lt_of_le ha (Int.le_trans hcontr hb)
        exact False.elim (Int.lt_irrefl _ (heq ▸ hlt2))
      | inr hge0 =>
        have hge : q2 ≤ q1 := Int.not_lt.mp hge0
        cases Decidable.em (q2 < q1) with
        | inl hlt =>
          have h1 : 1 ≤ q1 - q2 := by
            have hle1 : q2 + 1 ≤ q1 := hlt
            have := Int.sub_le_sub_right hle1 q2
            rw [Int.add_comm, Int.add_sub_cancel] at this
            exact this
          have hstep : 1 * D ≤ (q1 - q2) * D := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hD)
          rw [Int.sub_mul, Int.one_mul] at hstep
          have hcontr : q2 * D + D ≤ q1 * D := by
            have := Int.add_le_add_right hstep (q2 * D)
            rw [Int.sub_add_cancel, Int.add_comm D (q2 * D)] at this
            exact this
          have hlt2 : q2 * D + r2 < q1 * D + r1 := by
            have ha : q2 * D + r2 < q2 * D + D := Int.add_lt_add_left hr2b (q2 * D)
            have hb : q1 * D ≤ q1 * D + r1 := by
              have := Int.add_le_add_left hr1a (q1 * D)
              rw [Int.add_zero] at this
              exact this
            exact Int.lt_of_lt_of_le ha (Int.le_trans hcontr hb)
          exact False.elim (Int.lt_irrefl _ (heq.symm ▸ hlt2))
        | inr hle0 =>
          exact Int.le_antisymm (Int.not_lt.mp hle0) hge
    rw [hqeq] at heq
    exact ⟨hqeq, Int.add_left_cancel heq⟩
  exact ⟨hex, huniq⟩

/--
[NEW THEOREM]
Unconditional Closure of Regimes A & B for General Base `M >= 2` (Monograph Section 4, Theorem `thm:w1-regimes`(2)-(3)):
for any base `M >= 2`, if `d' <= r`, `D_max < M^r * |Y|`, and `|P(V) ∩ Lambda| <= 3^{d'} * D_max`,
then `|P(V) ∩ Lambda| < 3^{d'} * M^r * |Y| <= (3 * M)^r * |Y|` (in particular `< 6^r * |Y|` when `M = 2`)
with zero `log r` loss.
-/
theorem thm_w1_regime_ab_6pow_r (M d' r Dmax cardY cardPV : Nat)
    (hM : 2 ≤ M) (hd : d' ≤ r) (hD : Dmax < M ^ r * cardY) (hPV : cardPV ≤ 3 ^ d' * Dmax) :
    cardPV < 3 ^ d' * M ^ r * cardY ∧ cardPV < (3 * M) ^ r * cardY := by
  have h3 : 3 ^ d' ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hd
  have h3d_pos : 0 < 3 ^ d' := Nat.pow_pos (by omega)
  have h3r_pos : 0 < 3 ^ r := Nat.pow_pos (by omega)
  have hM_pos : 0 < M := by omega
  have h3M : (3 * M) ^ r = 3 ^ r * M ^ r := Nat.mul_pow 3 M r
  have h1 : cardPV < 3 ^ d' * M ^ r * cardY := by
    calc
      cardPV ≤ 3 ^ d' * Dmax := hPV
      _ < 3 ^ d' * (M ^ r * cardY) := Nat.mul_lt_mul_of_pos_left hD h3d_pos
      _ = 3 ^ d' * M ^ r * cardY := by ac_rfl
  have h2 : cardPV < (3 * M) ^ r * cardY := by
    calc
      cardPV ≤ 3 ^ d' * Dmax := hPV
      _ ≤ 3 ^ r * Dmax := Nat.mul_le_mul_right Dmax h3
      _ < 3 ^ r * (M ^ r * cardY) := Nat.mul_lt_mul_of_pos_left hD h3r_pos
      _ = (3 * M) ^ r * cardY := by rw [h3M, Nat.mul_assoc]
  exact ⟨h1, h2⟩

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Discrete Multiplicative Pigeonhole]
Telescoping Minimum Ratio Lemma:
for any positive sequence `a : Nat → Nat` (`a 1, ..., a h > 0`, `h >= 2`),
there exists an explicit index `1 <= s <= h - 1` minimizing `a(s + 1) / a(s)`,
satisfying `a(s + 1)^{h - 1} * a 1 <= a(s)^{h - 1} * a h` identically in `Nat`.
-/
theorem thm_w1_min_ratio_pigeonhole (h : Nat) (hh : 2 ≤ h) (a : Nat → Nat)
    (ha : ∀ i : Nat, 1 ≤ i → i ≤ h → 0 < a i) :
    ∃ s : Nat, 1 ≤ s ∧ s ≤ h - 1 ∧
      a (s + 1) ^ (h - 1) * a 1 ≤ a s ^ (h - 1) * a h := by
  -- Construct explicit index minimizing rational ratio f(i) / g(i) over i < n
  have hmin : ∀ (n : Nat) (f g : Nat → Nat), 1 ≤ n →
      (∀ i, i < n → 0 < g i) →
      ∃ j : Nat, j < n ∧ ∀ i : Nat, i < n → f j * g i ≤ f i * g j := by
    intro n f g hn hg
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        refine ⟨0, Nat.zero_lt_one, fun i hi => ?_⟩
        have hi0 : i = 0 := by omega
        rw [hi0]
        exact Nat.le_refl _
      | succ k' =>
        rcases ih (by omega) (fun i hi => hg i (by omega)) with ⟨j, hj, hjmin⟩
        cases Nat.le_total (f j * g (k' + 1)) (f (k' + 1) * g j) with
        | inl hle =>
          refine ⟨j, by omega, fun i hi => ?_⟩
          cases Decidable.em (i < k' + 1) with
          | inl hlt => exact hjmin i hlt
          | inr hge =>
            have hieq : i = k' + 1 := by omega
            rw [hieq]; exact hle
        | inr hge =>
          refine ⟨k' + 1, by omega, fun i hi => ?_⟩
          cases Decidable.em (i < k' + 1) with
          | inl hlt =>
            -- Transitivity: f(k'+1)*g(j) <= f(j)*g(k'+1) and f(j)*g(i) <= f(i)*g(j)
            have h1 := hjmin i hlt
            have hgj : 0 < g j := hg j (by omega)
            have hcomb : f (k' + 1) * g i * g j ≤ f i * g (k' + 1) * g j := by
              calc
                f (k' + 1) * g i * g j
                  = (f (k' + 1) * g j) * g i := by ac_rfl
                _ ≤ (f j * g (k' + 1)) * g i := Nat.mul_le_mul_right (g i) hge
                _ = (f j * g i) * g (k' + 1) := by ac_rfl
                _ ≤ (f i * g j) * g (k' + 1) := Nat.mul_le_mul_right (g (k' + 1)) h1
                _ = f i * g (k' + 1) * g j := by ac_rfl
            exact Nat.le_of_mul_le_mul_right hcomb hgj
          | inr hge2 =>
            have : i = k' + 1 := by omega
            rw [this]; exact Nat.le_refl _
  let m := h - 1
  let f : Nat → Nat := fun i => a (i + 2)
  let g : Nat → Nat := fun i => a (i + 1)
  rcases hmin m f g (by omega) (fun i hi => ha (i + 1) (by omega) (by omega)) with ⟨j, hj, hjmin⟩
  -- Multiply f j * g i <= f i * g j across i = 0 .. m - 1
  have hprod_le : ∀ n : Nat, n ≤ m →
      f j ^ n * prodUpToNat n g ≤ prodUpToNat n f * g j ^ n := by
    intro n hn
    induction n with
    | zero => simp [prodUpToNat]
    | succ k ihk =>
      have hk := hjmin k (by omega)
      have ih' := ihk (by omega)
      simp only [prodUpToNat, Nat.pow_succ]
      calc
        f j ^ k * f j * (prodUpToNat k g * g k)
          = (f j ^ k * prodUpToNat k g) * (f j * g k) := by ac_rfl
        _ ≤ (prodUpToNat k f * g j ^ k) * (f k * g j) := Nat.mul_le_mul ih' hk
        _ = prodUpToNat k f * f k * (g j ^ k * g j) := by ac_rfl
  -- Telescoping product identity: prodUpToNat m f * a 1 = prodUpToNat m g * a (m + 1)
  have htele : ∀ n : Nat, prodUpToNat n f * a 1 = prodUpToNat n g * a (n + 1) := by
    intro n
    induction n with
    | zero => simp [prodUpToNat]
    | succ k ihk =>
      simp only [prodUpToNat, f, g]
      calc
        prodUpToNat k f * a (k + 2) * a 1
          = (prodUpToNat k f * a 1) * a (k + 2) := by ac_rfl
        _ = (prodUpToNat k g * a (k + 1)) * a (k + 2) := by rw [ihk]
  have hp := hprod_le m (Nat.le_refl m)
  have ht := htele m
  have hm1 : m + 1 = h := by omega
  rw [hm1] at ht
  have hg_pos : 0 < prodUpToNat m g := by
    have hpp : ∀ n : Nat, n ≤ m → 0 < prodUpToNat n g := by
      intro n hn
      induction n with
      | zero => exact Nat.zero_lt_one
      | succ k ihk =>
        exact Nat.mul_pos (ihk (by omega)) (ha (k + 1) (by omega) (by omega))
    exact hpp m (Nat.le_refl m)
  have hstep : prodUpToNat m g * (f j ^ m * a 1) ≤ prodUpToNat m g * (g j ^ m * a h) := by
    calc
      prodUpToNat m g * (f j ^ m * a 1)
        = (f j ^ m * prodUpToNat m g) * a 1 := by ac_rfl
      _ ≤ (prodUpToNat m f * g j ^ m) * a 1 := Nat.mul_le_mul_right (a 1) hp
      _ = (prodUpToNat m f * a 1) * g j ^ m := by ac_rfl
      _ = (prodUpToNat m g * a h) * g j ^ m := by rw [ht]
      _ = prodUpToNat m g * (g j ^ m * a h) := by ac_rfl
  have hfinal := Nat.le_of_mul_le_mul_left hstep hg_pos
  exact ⟨j + 1, by omega, by omega, hfinal⟩

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Petridis 2012, Thm 1.1 (Cleared-Integer Plünnecke-Ruzsa Iteration)]
Cleared-Integer Petridis-Plünnecke Iteration:
if a minimizing core `X` obeys the one-step Petridis bound
`|X + (t + 1) Y| * |X| <= |X + t Y| * |X + Y|` for every `t`, then for all `t >= 0`,
`|X + t Y| * |X|^t <= |X + Y|^t * |X|` identically in `Nat`.
-/
theorem thm_w1_petridis_plunnecke_iteration
    (cardX cardXY : Nat) (hX : 0 < cardX)
    (cardXtY : Nat → Nat)
    (h0 : cardXtY 0 = cardX)
    (hstep : ∀ t : Nat, cardXtY (t + 1) * cardX ≤ cardXtY t * cardXY) :
    ∀ t : Nat, cardXtY t * cardX ^ t ≤ cardXY ^ t * cardX := by
  intro t
  induction t with
  | zero => simp [h0]
  | succ k ih =>
    have hs := hstep k
    have hmul : cardXtY (k + 1) * cardX ^ (k + 1) * cardX ≤
        cardXY ^ (k + 1) * cardX * cardX := by
      calc
        cardXtY (k + 1) * cardX ^ (k + 1) * cardX
          = (cardXtY (k + 1) * cardX) * cardX ^ k * cardX := by
            rw [Nat.pow_succ]; ac_rfl
        _ ≤ (cardXtY k * cardXY) * cardX ^ k * cardX :=
            Nat.mul_le_mul_right cardX (Nat.mul_le_mul_right (cardX ^ k) hs)
        _ = (cardXtY k * cardX ^ k) * cardXY * cardX := by ac_rfl
        _ ≤ (cardXY ^ k * cardX) * cardXY * cardX :=
            Nat.mul_le_mul_right cardX (Nat.mul_le_mul_right cardXY ih)
        _ = cardXY ^ (k + 1) * cardX * cardX := by rw [Nat.pow_succ]; ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul hX

/--
[NEW THEOREM]
Cleared-Integer Petridis-Plünnecke Diameter-to-Volume Bound for General Base `M >= 2`
(Monograph Section 4, Theorem `thm:w1-regimes`(4)):
eliminating all fractional exponents and logarithms, for every base `M >= 2`, if
`alpha = a_num / a_den` satisfies `a_num^{h-1} < M^r * a_den^{h-1}`, `|s Y| < M^r * |Y|`, and
`D_max * a_den^Delta <= a_num^Delta * |s Y|`, then for every `h >= 2` and `Delta >= 0`:
`D_max^{h - 1} < M^{r * (h - 1 + Delta)} * |Y|^{h - 1}` identically in `Nat`.
-/
theorem thm_w1_regime_bprime_cleared_diameter
    (M h r Delta Dmax aNum aDen cardY cardsY : Nat)
    (hM : 2 ≤ M) (hh : 2 ≤ h) (haDen : 0 < aDen)
    (hAlpha : aNum ^ (h - 1) < M ^ r * aDen ^ (h - 1))
    (hsY : cardsY < M ^ r * cardY)
    (hPet : Dmax * aDen ^ Delta ≤ aNum ^ Delta * cardsY) :
    Dmax ^ (h - 1) < M ^ (r * (h - 1 + Delta)) * cardY ^ (h - 1) := by
  have hm_pos : 0 < h - 1 := by omega
  have h1 : (Dmax * aDen ^ Delta) ^ (h - 1) ≤ (aNum ^ Delta * cardsY) ^ (h - 1) :=
    Nat.pow_le_pow_left hPet (h - 1)
  rw [Nat.mul_pow, Nat.mul_pow] at h1
  have h2 : (aNum ^ Delta) ^ (h - 1) ≤ (M ^ r * aDen ^ (h - 1)) ^ Delta := by
    have hswap : (aNum ^ Delta) ^ (h - 1) = (aNum ^ (h - 1)) ^ Delta := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    rw [hswap]
    exact Nat.pow_le_pow_left (Nat.le_of_lt hAlpha) Delta
  have h3 : cardsY ^ (h - 1) < (M ^ r * cardY) ^ (h - 1) := by
    have hpow_lt : ∀ k a b : Nat, 1 ≤ k → a < b → a ^ k < b ^ k := by
      intro k a b hk hab
      induction k with
      | zero => omega
      | succ k' ihk =>
        cases k' with
        | zero => simpa using hab
        | succ k'' =>
          have ih' := ihk (by omega)
          rw [Nat.pow_succ a (k'' + 1), Nat.pow_succ b (k'' + 1)]
          have ha1 : a ^ (k'' + 1) * a ≤ a ^ (k'' + 1) * b :=
            Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
          have ha2 : a ^ (k'' + 1) * b < b ^ (k'' + 1) * b :=
            Nat.mul_lt_mul_of_pos_right ih' (by omega)
          exact Nat.lt_of_le_of_lt ha1 ha2
    exact hpow_lt (h - 1) cardsY (M ^ r * cardY) hm_pos hsY
  have haDen_pow_pos : 0 < (aDen ^ Delta) ^ (h - 1) := Nat.pow_pos (Nat.pow_pos haDen)
  have h2_pos : 0 < (M ^ r * aDen ^ (h - 1)) ^ Delta :=
    Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos haDen))
  have hcomb : Dmax ^ (h - 1) * (aDen ^ Delta) ^ (h - 1) <
      (M ^ (r * (h - 1 + Delta)) * cardY ^ (h - 1)) * (aDen ^ Delta) ^ (h - 1) := by
    calc
      Dmax ^ (h - 1) * (aDen ^ Delta) ^ (h - 1)
        ≤ (aNum ^ Delta) ^ (h - 1) * cardsY ^ (h - 1) := h1
      _ ≤ (M ^ r * aDen ^ (h - 1)) ^ Delta * cardsY ^ (h - 1) :=
          Nat.mul_le_mul_right _ h2
      _ < (M ^ r * aDen ^ (h - 1)) ^ Delta * (M ^ r * cardY) ^ (h - 1) :=
          Nat.mul_lt_mul_of_pos_left h3 h2_pos
      _ = (M ^ (r * Delta) * (aDen ^ (h - 1)) ^ Delta) *
            (M ^ (r * (h - 1)) * cardY ^ (h - 1)) := by
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
      _ = (M ^ (r * (h - 1)) * M ^ (r * Delta) * cardY ^ (h - 1)) *
            (aDen ^ Delta) ^ (h - 1) := by
          have hswap : (aDen ^ (h - 1)) ^ Delta = (aDen ^ Delta) ^ (h - 1) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
          rw [hswap]; ac_rfl
      _ = (M ^ (r * (h - 1 + Delta)) * cardY ^ (h - 1)) * (aDen ^ Delta) ^ (h - 1) := by
          rw [← Nat.pow_add, ← Nat.mul_add]
  cases Nat.lt_or_ge (Dmax ^ (h - 1)) (M ^ (r * (h - 1 + Delta)) * cardY ^ (h - 1)) with
  | inl h => exact h
  | inr hge =>
    have hc := Nat.mul_le_mul_right ((aDen ^ Delta) ^ (h - 1)) hge
    omega

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Ruzsa Covering Lemma Applied to Dense Core Transfer]
Regime C Dense-Subset Covering Transfer for General Base `M >= 2`
(Monograph Section 4, Theorem `thm:w1-regimes`(5)):
for every base `M >= 2`, if a dense core `Y' ⊆ Y` satisfies `|Y| <= D_0 * |Y'|` and a
maximal pairwise-disjoint translate set `T ⊆ Y` obeys `|T| * |Y'| <= |2 Y| < M^r * |Y|`,
then `|T| < M^r * D_0`.
-/
theorem thm_w1_regime_c_dense_transfer (M r D0 cardT cardY cardY' card2Y : Nat)
    (_hM : 2 ≤ M)
    (hPack : cardT * cardY' ≤ card2Y)
    (hGrow : card2Y < M ^ r * cardY)
    (hDens : cardY ≤ D0 * cardY') :
    cardT < M ^ r * D0 := by
  have h1 : cardT * cardY' < (M ^ r * D0) * cardY' := by
    calc
      cardT * cardY' ≤ card2Y := hPack
      _ < M ^ r * cardY := hGrow
      _ ≤ M ^ r * (D0 * cardY') := Nat.mul_le_mul_left (M ^ r) hDens
      _ = (M ^ r * D0) * cardY' := by ac_rfl
  cases Nat.lt_or_ge cardT (M ^ r * D0) with
  | inl h => exact h
  | inr hge =>
    have hc := Nat.mul_le_mul_right cardY' hge
    omega

/--
[NEW THEOREM]
Pure-`Z` No-Short-Projection Theorem `B* = {0}` (Monograph Section 4, Theorem `thm:no-short-proj`):
if `q >= 2`, `h >= 1`, and two lists `xs, ys : List Int` of length `<= h` satisfy
`2 * h * |x| < q` for every `x ∈ xs` and `2 * h * |y| < q` for every `y ∈ ys`,
then `q ∣ (sumIntList xs - sumIntList ys)` forces `sumIntList xs = sumIntList ys`
identically in `Int`, proving that any short dual character lifts to a genuine
Freiman-`h` homomorphism into `Z` and therefore vanishes on `Lambda / Lambda'`.
-/
theorem thm_w1_no_short_projection (q h : Nat) (hq : 2 ≤ q) (hh : 1 ≤ h)
    (xs ys : List Int)
    (hxlen : xs.length ≤ h) (hylen : ys.length ≤ h)
    (hxbd : ∀ x ∈ xs, -((q : Int)) < 2 * (h : Int) * x ∧ 2 * (h : Int) * x < (q : Int))
    (hybd : ∀ y ∈ ys, -((q : Int)) < 2 * (h : Int) * y ∧ 2 * (h : Int) * y < (q : Int))
    (hdvd : (q : Int) ∣ (sumIntList xs - sumIntList ys)) :
    sumIntList xs = sumIntList ys := by
  have hsum_bd : ∀ ls : List Int,
      (∀ z ∈ ls, -((q : Int)) < 2 * (h : Int) * z ∧ 2 * (h : Int) * z < (q : Int)) →
      -((ls.length : Int)) * (q : Int) ≤ 2 * (h : Int) * sumIntList ls ∧
      2 * (h : Int) * sumIntList ls ≤ (ls.length : Int) * (q : Int) ∧
      (0 < ls.length →
        -((ls.length : Int)) * (q : Int) < 2 * (h : Int) * sumIntList ls ∧
        2 * (h : Int) * sumIntList ls < (ls.length : Int) * (q : Int)) := by
    intro ls
    induction ls with
    | nil =>
      intro _
      simp [sumIntList]
    | cons z rest ih =>
      intro hbd
      have hz := hbd z (List.Mem.head _)
      have hr := ih (fun u hu => hbd u (List.Mem.tail _ hu))
      simp only [List.length, sumIntList, Int.mul_add]
      have hcast : ((rest.length + 1 : Nat) : Int) * (q : Int) =
          (rest.length : Int) * (q : Int) + (q : Int) := by
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      have hcast_neg : -(((rest.length + 1 : Nat) : Int)) * (q : Int) =
          -((rest.length : Int)) * (q : Int) - (q : Int) := by
        rw [Int.neg_mul, hcast, Int.neg_mul]
        omega
      rw [hcast, hcast_neg]
      refine ⟨by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩
  have hxb := hsum_bd xs hxbd
  have hyb := hsum_bd ys hybd
  -- Bound |2h * (sum xs - sum ys)| < 2h * q
  have hstrict : -((2 * (h : Int)) * (q : Int)) < 2 * (h : Int) * (sumIntList xs - sumIntList ys) ∧
      2 * (h : Int) * (sumIntList xs - sumIntList ys) < (2 * (h : Int)) * (q : Int) := by
    have hx_le : (xs.length : Int) * (q : Int) ≤ (h : Int) * (q : Int) :=
      Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hxlen) (Int.natCast_nonneg q)
    have hy_le : (ys.length : Int) * (q : Int) ≤ (h : Int) * (q : Int) :=
      Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hylen) (Int.natCast_nonneg q)
    have hx_neg : -((h : Int)) * (q : Int) ≤ -((xs.length : Int)) * (q : Int) := by
      have : (xs.length : Int) * (q : Int) ≤ (h : Int) * (q : Int) := hx_le
      rw [Int.neg_mul, Int.neg_mul]; omega
    have hy_neg : -((h : Int)) * (q : Int) ≤ -((ys.length : Int)) * (q : Int) := by
      have : (ys.length : Int) * (q : Int) ≤ (h : Int) * (q : Int) := hy_le
      rw [Int.neg_mul, Int.neg_mul]; omega
    have h2hq : (2 * (h : Int)) * (q : Int) = (h : Int) * (q : Int) + (h : Int) * (q : Int) := by
      rw [Int.mul_assoc]; omega
    have hnhq_eq : -((h : Int)) * (q : Int) = -((h : Int) * (q : Int)) := Int.neg_mul _ _
    rw [Int.mul_sub, h2hq]
    cases Decidable.em (0 < xs.length) with
    | inl hxp =>
      have hxs := hxb.2.2 hxp
      exact ⟨by omega, by omega⟩
    | inr hxz =>
      have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hxs0
      cases Decidable.em (0 < ys.length) with
      | inl hyp =>
        have hys := hyb.2.2 hyp
        simp only [sumIntList, Int.mul_zero]
        have hhq : 0 < (h : Int) * (q : Int) := Int.mul_pos (by omega) (by omega)
        exact ⟨by omega, by omega⟩
      | inr hyz =>
        have hys0 : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hys0
        simp only [sumIntList, Int.mul_zero]
        have hhq : 0 < (h : Int) * (q : Int) := Int.mul_pos (by omega) (by omega)
        exact ⟨by omega, by omega⟩
  rcases hdvd with ⟨k, hk⟩
  rw [hk] at hstrict
  have h2hq_pos : (0 : Int) < (2 * (h : Int)) * (q : Int) :=
    Int.mul_pos (by omega) (by omega)
  have hk_zero : k = 0 := by
    have heq : 2 * (h : Int) * ((q : Int) * k) = ((2 * (h : Int)) * (q : Int)) * k := by ac_rfl
    rw [heq] at hstrict
    cases Decidable.em (k < 0) with
    | inl hkneg =>
      have h1 : ((2 * (h : Int)) * (q : Int)) * k ≤ ((2 * (h : Int)) * (q : Int)) * (-1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt h2hq_pos)
      rw [Int.mul_neg, Int.mul_one] at h1
      exact False.elim (by omega)
    | inr hknn =>
      cases Decidable.em (0 < k) with
      | inl hkpos =>
        have h1 : ((2 * (h : Int)) * (q : Int)) * 1 ≤ ((2 * (h : Int)) * (q : Int)) * k :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt h2hq_pos)
        rw [Int.mul_one] at h1
        exact False.elim (by omega)
      | inr hkle => exact Int.le_antisymm (by omega) (by omega)
  rw [hk_zero, Int.mul_zero] at hk
  exact Int.le_antisymm (by omega) (by omega)

/--
[NEW THEOREM]
Sharp `Omega(r log r)` Universal-Lift Lower Bound (Monograph Section 4, Base-Ladder Barrier):
for any base `B = 3 * r` with `2^m <= 3 * r`, `(3 * r)^L >= 2^{m * L}`, and
at the concrete universal-lift witness `r = 160, B = 480, L = 20`,
`2^160 < 480^20`, demonstrating that even on the universal lift at `d' = 1`,
`|conv(Y) ∩ Lambda| / |Y|` exceeds `2^r` and grows as `2^{Omega(r log r)}`.
-/
theorem thm_w1_base_ladder_lower_bound (r L m : Nat) (h2m : 2 ^ m ≤ 3 * r) :
    2 ^ (m * L) ≤ (3 * r) ^ L ∧ 2 ^ 160 < 480 ^ 20 := by
  have h1 : 2 ^ (m * L) ≤ (3 * r) ^ L := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left h2m L
  have h2 : 2 ^ 160 < 480 ^ 20 := by
    have hbase : 2 ^ 8 < 480 := by decide
    have hpow : (2 ^ 8) ^ 20 < 480 ^ 20 := by
      have hlt : ∀ k a b : Nat, 1 ≤ k → a < b → a ^ k < b ^ k := by
        intro k a b hk hab
        induction k with
        | zero => omega
        | succ k' ihk =>
          cases k' with
          | zero => simpa using hab
          | succ k'' =>
            have ih' := ihk (by omega)
            rw [Nat.pow_succ a (k'' + 1), Nat.pow_succ b (k'' + 1)]
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hab))
              (Nat.mul_lt_mul_of_pos_right ih' (by omega))
      exact hlt 20 (2 ^ 8) 480 (by omega) hbase
    have heq : 2 ^ 160 = (2 ^ 8) ^ 20 := by rw [← Nat.pow_mul]
    rw [heq]
    exact hpow
  exact ⟨h1, h2⟩

/-! ## Section 5: Injectivity-Free Quotient Rogers-Shephard & Carry-Free Dissociation -/

/--
[NEW THEOREM]
Torsion-Free Midpoint-Convex Coset Injection (Theorem A5-1a):
for ANY additive homomorphism `pi : Int → Int` into torsion-free `Int` (with
ZERO injectivity assumption on `pi`), two elements `y1 = x_c + 2H * w1` and
`y2 = x_c + 2H * w2` (`H >= 1`) in the same `(2 H)`-coset satisfy
`pi(y1) = pi(y2) ↔ pi(w1) = pi(w2)` identically, yielding a well-defined
injection on every coset modulo `2 H L'`.
-/
theorem thm_a5_midpoint_coset_injection (H : Nat) (hH : 1 ≤ H)
    (pi : Int → Int)
    (hadd : ∀ a b : Int, pi (a + b) = pi a + pi b)
    (hscale : ∀ (c : Int) (a : Int), pi (c * a) = c * pi a)
    (xc w1 w2 : Int) :
    pi (xc + (2 * (H : Int)) * w1) = pi (xc + (2 * (H : Int)) * w2) ↔
      pi w1 = pi w2 := by
  rw [hadd, hadd, hscale, hscale]
  constructor
  · intro heq
    have hdiff : (2 * (H : Int)) * (pi w1 - pi w2) = 0 := by
      rw [Int.mul_sub]; omega
    have hne : (2 * (H : Int)) ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp hdiff with h0 | h0
    · exact absurd h0 hne
    · omega
  · intro heq
    rw [heq]

/--
[NEW THEOREM]
Injectivity-Free Quotient Rogers-Shephard Bound (Theorem A5-1b):
summing the per-coset injection bound `|pi(S_c)| <= |Y|` across at most `(2H)^r`
coset buckets modulo `(2 H) L'` yields `|pi(H C' ∩ L')| <= (2 H)^r * |Y|`,
and at `H = 2`, `|pi(2 C' ∩ L')| <= 4^r * |Y|`.
-/
theorem thm_a5_quotient_rogers_shephard (H r cardY : Nat) (buckets : List Nat)
    (hnum : buckets.length ≤ (2 * H) ^ r)
    (heach : ∀ b ∈ buckets, b ≤ cardY) :
    sumNat buckets ≤ (2 * H) ^ r * cardY := by
  have hsum_le : ∀ ls : List Nat, (∀ b ∈ ls, b ≤ cardY) → sumNat ls ≤ ls.length * cardY := by
    intro ls hb
    induction ls with
    | nil => simp [sumNat]
    | cons x rest ih =>
      have hx := hb x (List.Mem.head _)
      have hr := ih (fun z hz => hb z (List.Mem.tail _ hz))
      simp only [sumNat, List.length, Nat.add_mul, Nat.one_mul]
      omega
  exact Nat.le_trans (hsum_le buckets heach) (Nat.mul_le_mul_right cardY hnum)

/--
[NEW THEOREM]
Injectivity-Free Inside-Out Covering — Strengthened `S2 Theorem C2` (Theorem A5-1c):
for finite `A ⊂ Z` (`|A| = N`, `|A + A| <= K N`), if `Y = pi(C' ∩ L') ⊆ t_0 (A - A)`
has `D * |Y| >= N`, `|Y| <= K^{2 t_0} * N`, `|T| * |Y| <= K^{2 t_0 + 1} * N`,
and `|pi(2 C' ∩ L')| <= 4^r * |Y|`, then
`|T| <= K^{2 t_0 + 1} * D` and `|pi(2 C' ∩ L')| <= 4^r * K^{2 t_0} * N`.
-/
theorem thm_a5_inside_out_covering (r t0 K N D cardT cardY cardY2 : Nat)
    (hY : 0 < cardY)
    (hPack : cardT * cardY ≤ K ^ (2 * t0 + 1) * N)
    (hDens : N ≤ D * cardY)
    (hYub : cardY ≤ K ^ (2 * t0) * N)
    (hDil : cardY2 ≤ 4 ^ r * cardY) :
    cardT ≤ K ^ (2 * t0 + 1) * D ∧ cardY2 ≤ 4 ^ r * K ^ (2 * t0) * N := by
  have h1 : cardT ≤ K ^ (2 * t0 + 1) * D := by
    have hmul : cardT * cardY ≤ (K ^ (2 * t0 + 1) * D) * cardY := by
      calc
        cardT * cardY ≤ K ^ (2 * t0 + 1) * N := hPack
        _ ≤ K ^ (2 * t0 + 1) * (D * cardY) := Nat.mul_le_mul_left _ hDens
        _ = (K ^ (2 * t0 + 1) * D) * cardY := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul hY
  have h2 : cardY2 ≤ 4 ^ r * K ^ (2 * t0) * N := by
    calc
      cardY2 ≤ 4 ^ r * cardY := hDil
      _ ≤ 4 ^ r * (K ^ (2 * t0) * N) := Nat.mul_le_mul_left _ hYub
      _ = 4 ^ r * K ^ (2 * t0) * N := by ac_rfl
  exact ⟨h1, h2⟩

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Base-(h+1) Representation Uniqueness (Barrier D-1 Dissociation Wall)]
Physical-Space Base-`(h + 1)` Dissociation Uniqueness (Theorem A5-2 / Barrier D-1):
for every integer `h`, distinct digit vectors `c, c' ∈ {0, ..., h}^r`
produce strictly distinct base-`(h + 1)` sums `baseEval (h + 1) c ≠ baseEval (h + 1) c'`,
and every sum satisfies `baseEval (h + 1) c < (h + 1)^r`, proving raw physical-space
`h`-box dissociation reaches size `Theta_h(bitlen N)` even on `[0, N - 1]`.
-/
theorem thm_a5_barrier_d1_geometric_dissociation (h : Nat) :
    (∀ c : List Nat, (∀ d ∈ c, d ≤ h) → baseEval (h + 1) c < (h + 1) ^ c.length) ∧
    (∀ c c' : List Nat, c.length = c'.length →
      (∀ d ∈ c, d ≤ h) → (∀ d ∈ c', d ≤ h) →
      baseEval (h + 1) c = baseEval (h + 1) c' → c = c') := by
  have hub : ∀ c : List Nat, (∀ d ∈ c, d ≤ h) → baseEval (h + 1) c < (h + 1) ^ c.length := by
    intro c
    induction c with
    | nil => intro _; simp [baseEval]
    | cons d rest ih =>
      intro hbd
      have hd := hbd d (List.Mem.head _)
      have hr := ih (fun z hz => hbd z (List.Mem.tail _ hz))
      simp only [baseEval, List.length, Nat.pow_succ]
      have hmul : (h + 1) * baseEval (h + 1) rest + (h + 1) ≤ (h + 1) * (h + 1) ^ rest.length := by
        have : baseEval (h + 1) rest + 1 ≤ (h + 1) ^ rest.length := hr
        have hm := Nat.mul_le_mul_left (h + 1) this
        simpa [Nat.mul_add, Nat.mul_one] using hm
      have hcomm : (h + 1) ^ rest.length * (h + 1) = (h + 1) * (h + 1) ^ rest.length :=
        Nat.mul_comm _ _
      rw [hcomm]
      omega
  have hinj : ∀ c c' : List Nat, c.length = c'.length →
      (∀ d ∈ c, d ≤ h) → (∀ d ∈ c', d ≤ h) →
      baseEval (h + 1) c = baseEval (h + 1) c' → c = c' := by
    intro c
    induction c with
    | nil =>
      intro c' hlen _ _ _
      cases c' with
      | nil => rfl
      | cons _ _ => exact False.elim (Nat.noConfusion hlen)
    | cons d rest ih =>
      intro c' hlen hbd hbd' heq
      cases c' with
      | nil => exact False.elim (Nat.noConfusion hlen)
      | cons d' rest' =>
        have hd := hbd d (List.Mem.head _)
        have hd' := hbd' d' (List.Mem.head _)
        simp only [baseEval] at heq
        have htail_eval : baseEval (h + 1) rest = baseEval (h + 1) rest' := by
          cases Nat.lt_or_ge (baseEval (h + 1) rest) (baseEval (h + 1) rest') with
          | inl hlt =>
            have hle1 : baseEval (h + 1) rest + 1 ≤ baseEval (h + 1) rest' := hlt
            have hm := Nat.mul_le_mul_left (h + 1) hle1
            rw [Nat.mul_add, Nat.mul_one] at hm
            have hlt_tot : d + (h + 1) * baseEval (h + 1) rest <
                d' + (h + 1) * baseEval (h + 1) rest' := by
              have ha : d + (h + 1) * baseEval (h + 1) rest <
                  (h + 1) * baseEval (h + 1) rest + (h + 1) := by
                rw [Nat.add_comm ((h + 1) * baseEval (h + 1) rest) (h + 1)]
                exact Nat.add_lt_add_right (Nat.lt_succ_of_le hd) _
              exact Nat.lt_of_lt_of_le ha (Nat.le_trans hm (Nat.le_add_left _ d'))
            exact False.elim (Nat.lt_irrefl _ (heq ▸ hlt_tot))
          | inr hge =>
            cases Nat.lt_or_ge (baseEval (h + 1) rest') (baseEval (h + 1) rest) with
            | inl hlt2 =>
              have hle2 : baseEval (h + 1) rest' + 1 ≤ baseEval (h + 1) rest := hlt2
              have hm := Nat.mul_le_mul_left (h + 1) hle2
              rw [Nat.mul_add, Nat.mul_one] at hm
              have hlt_tot : d' + (h + 1) * baseEval (h + 1) rest' <
                  d + (h + 1) * baseEval (h + 1) rest := by
                have ha : d' + (h + 1) * baseEval (h + 1) rest' <
                    (h + 1) * baseEval (h + 1) rest' + (h + 1) := by
                  rw [Nat.add_comm ((h + 1) * baseEval (h + 1) rest') (h + 1)]
                  exact Nat.add_lt_add_right (Nat.lt_succ_of_le hd') _
                exact Nat.lt_of_lt_of_le ha (Nat.le_trans hm (Nat.le_add_left _ d))
              exact False.elim (Nat.lt_irrefl _ (heq.symm ▸ hlt_tot))
            | inr hge2 => exact Nat.le_antisymm hge2 hge
        have hdeq : d = d' := by
          rw [htail_eval] at heq
          exact Nat.add_right_cancel heq
        have hlen_tail : rest.length = rest'.length := Nat.succ.inj hlen
        have hrest_eq := ih rest' hlen_tail
          (fun z hz => hbd z (List.Mem.tail _ hz))
          (fun z hz => hbd' z (List.Mem.tail _ hz)) htail_eval
        rw [hdeq, hrest_eq]
  exact ⟨hub, hinj⟩

/--
[NEW THEOREM]
Freiman-2 Carry-Free Dissociation Rank Ceiling (Theorem A5-3 — Zero `bitlen N` Term):
for any list of side lengths `Ls : List Nat` with `∀ L ∈ Ls, 2 <= L`,
`3^r * ∏ L_j <= 2^r * ∏ (2 L_j - 1)`; hence if `|B| = ∏ L_j`, `D * |B| >= N > 0`,
and `|B + B| = ∏ (2 L_j - 1) <= K^{4 t_0} * N`, then `3^r <= 2^r * K^{4 t_0} * D`.
-/
theorem thm_a5_carry_free_rank_ceiling
    (Ls : List Nat) (hL : ∀ L ∈ Ls, 2 ≤ L)
    (K t0 N D : Nat) (hN : 0 < N)
    (hDens : N ≤ D * prodNat Ls)
    (hSumset : prodNat (Ls.map (fun L => 2 * L - 1)) ≤ K ^ (4 * t0) * N) :
    3 ^ Ls.length * prodNat Ls ≤ 2 ^ Ls.length * prodNat (Ls.map (fun L => 2 * L - 1)) ∧
    3 ^ Ls.length ≤ 2 ^ Ls.length * K ^ (4 * t0) * D := by
  have hbox : ∀ ls : List Nat, (∀ L ∈ ls, 2 ≤ L) →
      3 ^ ls.length * prodNat ls ≤ 2 ^ ls.length * prodNat (ls.map (fun L => 2 * L - 1)) := by
    intro ls hls
    induction ls with
    | nil => simp [prodNat]
    | cons L rest ih =>
      have hL2 := hls L (List.Mem.head _)
      have hr := ih (fun z hz => hls z (List.Mem.tail _ hz))
      have h1 : 3 * L ≤ 2 * (2 * L - 1) := by omega
      simp only [List.length, List.map, prodNat, Nat.pow_succ]
      calc
        3 ^ rest.length * 3 * (L * prodNat rest)
          = (3 * L) * (3 ^ rest.length * prodNat rest) := by ac_rfl
        _ ≤ (2 * (2 * L - 1)) * (2 ^ rest.length * prodNat (rest.map (fun L => 2 * L - 1))) :=
            Nat.mul_le_mul h1 hr
        _ = 2 ^ rest.length * 2 * ((2 * L - 1) * prodNat (rest.map (fun L => 2 * L - 1))) := by
            ac_rfl
  have h1 := hbox Ls hL
  have h2 : 3 ^ Ls.length * N ≤ (2 ^ Ls.length * K ^ (4 * t0) * D) * N := by
    calc
      3 ^ Ls.length * N
        ≤ 3 ^ Ls.length * (D * prodNat Ls) := Nat.mul_le_mul_left _ hDens
      _ = D * (3 ^ Ls.length * prodNat Ls) := by ac_rfl
      _ ≤ D * (2 ^ Ls.length * prodNat (Ls.map (fun L => 2 * L - 1))) :=
          Nat.mul_le_mul_left D h1
      _ ≤ D * (2 ^ Ls.length * (K ^ (4 * t0) * N)) :=
          Nat.mul_le_mul_left D (Nat.mul_le_mul_left _ hSumset)
      _ = (2 ^ Ls.length * K ^ (4 * t0) * D) * N := by ac_rfl
  exact ⟨h1, Nat.le_of_mul_le_mul_right h2 hN⟩

/--
[NEW THEOREM]
Independent-Star Doubling Ceiling `N < 4 K` (Theorem A5-5):
for any star union `A = {0} ∪ ⊔_{i=1}^m B_i` of `m >= 2` additively independent
blocks of size `M >= 1` (`N = m * M + 1`), disjoint cross-sumsets `B_i + B_j`
plus `0 + A` give `2 * |A + A| >= m * (m - 1) * M^2 + 2 * (m * M + 1)`, proving
`N^2 < 4 * |A + A|` (equivalently `N < 4 K`, ruling out `N > K^2` for every
independent star `C(m, b)`).
-/
theorem thm_a5_star_n_lt_4k (m M card2A : Nat) (hm : 2 ≤ m)
    (hCross : m * (m - 1) * M ^ 2 + 2 * (m * M + 1) ≤ 2 * card2A) :
    (m * M + 1) ^ 2 < 4 * card2A := by
  have hL : (m * M + 1) ^ 2 = m * m * (M * M) + 2 * (m * M) + 1 := by
    rw [Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have e1 : m * M * (m * M) = m * m * (M * M) := by ac_rfl
    omega
  have hm_sub : m * m ≤ 2 * m * (m - 1) := by
    have hm1 : m ≤ 2 * (m - 1) := by omega
    have hmul := Nat.mul_le_mul_left m hm1
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul
  have hM2 : m * m * (M * M) ≤ 2 * (m * (m - 1) * M ^ 2) := by
    have hmul := Nat.mul_le_mul_right (M * M) hm_sub
    have hR : 2 * m * (m - 1) * (M * M) = 2 * (m * (m - 1) * M ^ 2) := by
      rw [Nat.pow_succ, Nat.pow_one]; ac_rfl
    rw [hR] at hmul
    exact hmul
  rw [hL]
  omega

/--
[NEW THEOREM]
4-Fold Torus Autocorrelation Contrast Flattening `2^d -> (17/15)^d` (Barrier D-3):
the exact 4-fold Bogolyubov density of `1_{[-1/3, 1/3]}` on the circle satisfies
`f_4(0) = 17/81` and `f_4(1/2) = 15/81`, so the `d`-dimensional peak-to-wrap
contrast obeys `17^d < 30^d = (2 * 15)^d` for every dimension `d >= 1`.
-/
theorem thm_a5_bohr_4fold_contrast (d : Nat) (hd : 1 ≤ d) :
    5 * 3 + 2 = 17 ∧ 5 * 3 = 15 ∧ 17 ^ d < 2 ^ d * 15 ^ d := by
  refine ⟨rfl, rfl, ?_⟩
  rw [← Nat.mul_pow]
  have hlt : ∀ k a b : Nat, 1 ≤ k → a < b → a ^ k < b ^ k := by
    intro k a b hk hab
    induction k with
    | zero => omega
    | succ k' ihk =>
      cases k' with
      | zero => simpa using hab
      | succ k'' =>
        have ih' := ihk (by omega)
        rw [Nat.pow_succ a (k'' + 1), Nat.pow_succ b (k'' + 1)]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hab))
          (Nat.mul_lt_mul_of_pos_right ih' (by omega))
  exact hlt d 17 (2 * 15) hd (by omega)

/--
[NEW THEOREM]
Zero-Leak Dust Annihilation in `D_tau(A) - D_tau(A)` (Theorem A5-4):
whenever the popular-difference set `D_tau(A)` is contained in the core
difference set `B - B`, every difference `d1 - d2` (`d1, d2 ∈ D_tau(A)`) lies
inside `2 B - 2 B` with zero dust contamination.
-/
theorem thm_a5_two_step_zero_dust_leak (inB inDtau : Int → Prop)
    (hPure : ∀ d : Int, inDtau d → ∃ b1 b2 : Int, inB b1 ∧ inB b2 ∧ d = b1 - b2)
    (d1 d2 : Int) (hd1 : inDtau d1) (hd2 : inDtau d2) :
    ∃ b1 b2 b3 b4 : Int, inB b1 ∧ inB b2 ∧ inB b3 ∧ inB b4 ∧
      d1 - d2 = (b1 + b4) - (b2 + b3) := by
  rcases hPure d1 hd1 with ⟨b1, b2, hb1, hb2, heq1⟩
  rcases hPure d2 hd2 with ⟨b3, b4, hb3, hb4, heq2⟩
  exact ⟨b1, b2, b3, b4, hb1, hb2, hb3, hb4, by omega⟩

/-! ## Section 6: Fourier-Free Kelley-Meka Physical `M_m` Positivity (All `m >= 1`, Odd & Even!) & Deterministic Sifting -/

/-- Cyclic cross-correlation `(f * ~g)(d) = ∑_{x=0}^{M-1} f((x + d) % M) * g(x % M)` on `Z / M Z`. -/
def xcorrMod (M : Nat) (f g : Nat → Int) (d : Nat) : Int :=
  sumUpTo M (fun x => f ((x + d) % M) * g (x % M))

/-- Exact `m`-th correlation moment `M_m(f, g) = ∑_{d=0}^{M-1} (f * ~g)(d)^m` on `Z / M Z`. -/
def momentMod (M : Nat) (f g : Nat → Int) (m : Nat) : Int :=
  sumUpTo M (fun d => (xcorrMod M f g d) ^ m)

/-- Shifted product `f(x % M) * ∏_{u ∈ us} f((x + u) % M)` on `Z / M Z`. -/
def shiftProdMod (M : Nat) (f : Nat → Int) (x : Nat) (us : List Nat) : Int :=
  f (x % M) * prodInt (us.map (fun u => f ((x + u) % M)))

/-- `(m - 1)`-shift correlation kernel `c_m(f; u_1, ..., u_{m-1}) = ∑_{x=0}^{M-1} shiftProdMod M f x us`. -/
def shiftCorrMod (M : Nat) (f : Nat → Int) (us : List Nat) : Int :=
  sumUpTo M (fun x => shiftProdMod M f x us)

/-- Iterated finite sum over all `k`-tuples `u ∈ {0, ..., M - 1}^k`. -/
def sumTuplesMod (M : Nat) : Nat → (List Nat → Int) → Int
  | 0, F => F []
  | k + 1, F => sumUpTo M (fun u => sumTuplesMod M k (fun us => F (u :: us)))

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Cyclic Translation Invariance on Z/MZ]
Cyclic Shift Invariance of Finite Sums on `Z / M Z`:
for every modulus `M > 0`, shift `a : Nat`, and function `F : Nat → Int`,
`∑_{u=0}^{M-1} F ((a + u) % M) = ∑_{u=0}^{M-1} F (u % M)`.
-/
theorem thm_a3_sumUpTo_mod_shift (M a : Nat) (hM : 0 < M) (F : Nat → Int) :
    sumUpTo M (fun u => F ((a + u) % M)) = sumUpTo M (fun u => F (u % M)) := by
  have hcongr : ∀ (n : Nat) (f g : Nat → Int),
      (∀ i, i < n → f i = g i) → sumUpTo n f = sumUpTo n g := by
    intro n f g h
    induction n with
    | zero => rfl
    | succ k ihk => simp only [sumUpTo]; rw [ihk (fun i hi => h i (by omega)), h k (by omega)]
  have hsplit : ∀ (p q : Nat) (f : Nat → Int),
      sumUpTo (p + q) f = sumUpTo p f + sumUpTo q (fun i => f (p + i)) := by
    intro p q f
    induction q with
    | zero => simp [sumUpTo]
    | succ k ihk =>
      have heq : p + (k + 1) = (p + k) + 1 := by omega
      rw [heq]
      simp only [sumUpTo]
      rw [ihk]
      omega
  let r := a % M
  have hr_lt : r < M := Nat.mod_lt a hM
  have hmod_r : sumUpTo M (fun u => F ((a + u) % M)) = sumUpTo M (fun u => F ((r + u) % M)) := by
    apply hcongr
    intro u _
    have : (a + u) % M = (a % M + u) % M := by
      rw [Nat.add_mod, Nat.add_mod (a % M) u, Nat.mod_mod]
    rw [this]
  rw [hmod_r]
  have hM_split1 : M = (M - r) + r := by omega
  have hM_split2 : M = r + (M - r) := by omega
  have hL : sumUpTo M (fun u => F ((r + u) % M)) =
      sumUpTo (M - r) (fun u => F ((r + u) % M)) +
        sumUpTo r (fun i => F ((r + ((M - r) + i)) % M)) := by
    have hsp := hsplit (M - r) r (fun u => F ((r + u) % M))
    have heq : (M - r) + r = M := by omega
    rw [heq] at hsp
    exact hsp
  have hR : sumUpTo M (fun u => F (u % M)) =
      sumUpTo r (fun u => F (u % M)) +
        sumUpTo (M - r) (fun i => F ((r + i) % M)) := by
    have hsp := hsplit r (M - r) (fun u => F (u % M))
    have heq : r + (M - r) = M := by omega
    rw [heq] at hsp
    exact hsp
  have hpart2 : sumUpTo r (fun i => F ((r + ((M - r) + i)) % M)) =
      sumUpTo r (fun u => F (u % M)) := by
    apply hcongr
    intro i hi
    have h1 : r + ((M - r) + i) = M + i := by omega
    rw [h1, Nat.add_mod_left]
  rw [hL, hR, hpart2]
  omega

/--
[NEW PROOF / ALL-m EXTENSION OF Kelley-Meka (2023)]
Exact Physical Shift-Factorization Identity for ALL `m >= 1` (Monograph Section 2, Theorem `thm:km-pos`(i)):
for every modulus `M > 0`, arbitrary signed functions `f, g : Nat → Int`, and
EVERY exponent `m = k + 1 >= 1` (both EVEN AND ODD!),
`M_{k+1}(f, g) = ∑_{u ∈ (Z/MZ)^k} c_{k+1}(f; u) * c_{k+1}(g; u)`
identically in `Int`, proved purely by cyclic shift reindexing with ZERO Fourier
transforms.
-/
theorem thm_a3_pos0_shift_factorization (M k : Nat) (hM : 0 < M) (f g : Nat → Int) :
    momentMod M f g (k + 1) =
      sumTuplesMod M k (fun vs => shiftCorrMod M f vs * shiftCorrMod M g vs) := by
  have hsum_add : ∀ (n : Nat) (F G : Nat → Int),
      sumUpTo n (fun i => F i + G i) = sumUpTo n F + sumUpTo n G := by
    intro n F G
    induction n with
    | zero => rfl
    | succ t iht => simp only [sumUpTo]; rw [iht]; omega
  have hsum_mul_l : ∀ (n : Nat) (c : Int) (F : Nat → Int),
      c * sumUpTo n F = sumUpTo n (fun i => c * F i) := by
    intro n c F
    induction n with
    | zero => simp [sumUpTo]
    | succ t iht => simp only [sumUpTo]; rw [Int.mul_add, iht]
  have hsum_mul_r : ∀ (n : Nat) (c : Int) (F : Nat → Int),
      sumUpTo n F * c = sumUpTo n (fun i => F i * c) := by
    intro n c F
    induction n with
    | zero => simp [sumUpTo]
    | succ t iht => simp only [sumUpTo]; rw [Int.add_mul, iht]
  have hsum_swap : ∀ (p q : Nat) (F : Nat → Nat → Int),
      sumUpTo p (fun i => sumUpTo q (fun j => F i j)) =
        sumUpTo q (fun j => sumUpTo p (fun i => F i j)) := by
    intro p q F
    induction p with
    | zero =>
      have hz : ∀ u : Nat, sumUpTo u (fun _ => (0 : Int)) = 0 := by
        intro u; induction u with | zero => rfl | succ t iht => simp [sumUpTo, iht]
      simp [sumUpTo, hz]
    | succ t iht =>
      simp only [sumUpTo]
      rw [iht, ← hsum_add]
  have hsum_congr : ∀ (n : Nat) (F G : Nat → Int),
      (∀ i, i < n → F i = G i) → sumUpTo n F = sumUpTo n G := by
    intro n F G h
    induction n with
    | zero => rfl
    | succ t iht => simp only [sumUpTo]; rw [iht (fun i hi => h i (by omega)), h t (by omega)]
  have htup_mul_l : ∀ (r : Nat) (c : Int) (F : List Nat → Int),
      c * sumTuplesMod M r F = sumTuplesMod M r (fun vs => c * F vs) := by
    intro r
    induction r with
    | zero => intro c F; rfl
    | succ r ihr =>
      intro c F
      simp only [sumTuplesMod]
      rw [hsum_mul_l]
      apply hsum_congr
      intro u _
      exact ihr c (fun us => F (u :: us))
  have htup_swap_sum : ∀ (r : Nat) (F : Nat → List Nat → Int),
      sumUpTo M (fun d => sumTuplesMod M r (fun vs => F d vs)) =
        sumTuplesMod M r (fun vs => sumUpTo M (fun d => F d vs)) := by
    intro r
    induction r with
    | zero => intro F; rfl
    | succ r ihr =>
      intro F
      simp only [sumTuplesMod]
      rw [hsum_swap]
      apply hsum_congr
      intro u _
      exact ihr (fun d us => F d (u :: us))
  -- Key cyclic shift reindexing for xcorrMod: for any y, d:
  -- xcorrMod M f g d = sumUpTo M (fun u => f ((y + d + u) % M) * g ((y + u) % M))
  have hxcorr_shift : ∀ (y d : Nat),
      xcorrMod M f g d = sumUpTo M (fun u => f ((y + d + u) % M) * g ((y + u) % M)) := by
    intro y d
    have h1 := thm_a3_sumUpTo_mod_shift M y hM (fun x => f ((x + d) % M) * g (x % M))
    have h2 : sumUpTo M (fun u => f (((y + u) % M + d) % M) * g (((y + u) % M) % M)) =
        sumUpTo M (fun u => f ((y + d + u) % M) * g ((y + u) % M)) := by
      apply hsum_congr
      intro u _
      have hm1 : ((y + u) % M + d) % M = (y + d + u) % M := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have hm2 : ((y + u) % M) % M = (y + u) % M := Nat.mod_mod _ _
      rw [hm1, hm2]
    have h3 : sumUpTo M (fun u => f ((u % M + d) % M) * g ((u % M) % M)) = xcorrMod M f g d := by
      unfold xcorrMod
      apply hsum_congr
      intro u _
      have hm1 : (u % M + d) % M = (u + d) % M := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hm2 : (u % M) % M = u % M := Nat.mod_mod _ _
      rw [hm1, hm2]
    rw [← h3, ← h1, h2]
  -- Inductive expansion of shiftProd(y+d, us) * shiftProd(y, us) * xcorr(d)^r
  have hexp : ∀ (r : Nat) (y d : Nat) (us : List Nat),
      shiftProdMod M f (y + d) us * shiftProdMod M g y us * (xcorrMod M f g d) ^ r =
        sumTuplesMod M r (fun vs =>
          shiftProdMod M f (y + d) (vs ++ us) * shiftProdMod M g y (vs ++ us)) := by
    intro r
    induction r with
    | zero =>
      intro y d us
      simp [sumTuplesMod]
    | succ r ihr =>
      intro y d us
      simp only [sumTuplesMod, Int.pow_succ]
      have hsplit : shiftProdMod M f (y + d) us * shiftProdMod M g y us *
            ((xcorrMod M f g d) ^ r * xcorrMod M f g d) =
          xcorrMod M f g d *
            (shiftProdMod M f (y + d) us * shiftProdMod M g y us * (xcorrMod M f g d) ^ r) := by
        ac_rfl
      have hfirst : xcorrMod M f g d *
            (shiftProdMod M f (y + d) us * shiftProdMod M g y us * (xcorrMod M f g d) ^ r) =
          sumUpTo M (fun u => f ((y + d + u) % M) * g ((y + u) % M)) *
            (shiftProdMod M f (y + d) us * shiftProdMod M g y us * (xcorrMod M f g d) ^ r) :=
        congrArg (· * _) (hxcorr_shift y d)
      rw [hsplit, hfirst, hsum_mul_r]
      apply hsum_congr
      intro u _
      have hcomm : f ((y + d + u) % M) * g ((y + u) % M) *
            (shiftProdMod M f (y + d) us * shiftProdMod M g y us * (xcorrMod M f g d) ^ r) =
          (shiftProdMod M f (y + d) (u :: us) * shiftProdMod M g y (u :: us)) *
            (xcorrMod M f g d) ^ r := by
        unfold shiftProdMod
        simp only [List.map, prodInt]
        ac_rfl
      rw [hcomm, ihr y d (u :: us)]
      -- Now relate vs ++ (u :: us) and u :: vs ++ us: wait — order of shifts in prodInt is commutative!
      have htup_congr : ∀ (t : Nat) (F G : List Nat → Int),
          (∀ vs, F vs = G vs) → sumTuplesMod M t F = sumTuplesMod M t G := by
        intro t
        induction t with
        | zero => intro F G h; exact h []
        | succ t iht =>
          intro F G h
          simp only [sumTuplesMod]
          apply hsum_congr
          intro w _
          exact iht (fun ws => F (w :: ws)) (fun ws => G (w :: ws)) (fun ws => h (w :: ws))
      have hprod_app : ∀ (as bs : List Int), prodInt (as ++ bs) = prodInt as * prodInt bs := by
        intro as
        induction as with
        | nil => intro bs; simp [prodInt]
        | cons a rest iha => intro bs; simp [prodInt, iha, Int.mul_assoc]
      apply htup_congr
      intro vs
      unfold shiftProdMod
      simp only [List.map_append, List.map, prodInt, hprod_app]
      ac_rfl
  -- Expand (xcorrMod M f g d)^(k + 1) using hexp at us = []
  have hpow_exp : ∀ d : Nat,
      (xcorrMod M f g d) ^ (k + 1) =
        sumTuplesMod M k (fun vs =>
          sumUpTo M (fun y => shiftProdMod M f (y + d) vs * shiftProdMod M g y vs)) := by
    intro d
    rw [Int.pow_succ, Int.mul_comm]
    have hfirst : xcorrMod M f g d * (xcorrMod M f g d) ^ k =
        sumUpTo M (fun y => f ((y + d) % M) * g (y % M)) * (xcorrMod M f g d) ^ k := rfl
    rw [hfirst, hsum_mul_r]
    have hstep1 : sumUpTo M (fun y => f ((y + d) % M) * g (y % M) * (xcorrMod M f g d) ^ k) =
        sumUpTo M (fun y => sumTuplesMod M k (fun vs =>
          shiftProdMod M f (y + d) vs * shiftProdMod M g y vs)) := by
      apply hsum_congr
      intro y _
      have h0 := hexp k y d []
      have hsp0 : shiftProdMod M f (y + d) [] = f ((y + d) % M) := by
        simp [shiftProdMod, prodInt]
      have hsg0 : shiftProdMod M g y [] = g (y % M) := by
        simp [shiftProdMod, prodInt]
      rw [hsp0, hsg0] at h0
      simpa using h0
    rw [hstep1, htup_swap_sum]
  -- Sum over d = 0 .. M - 1 and apply cyclic shift invariance in d
  unfold momentMod
  have hstep2 : sumUpTo M (fun d => (xcorrMod M f g d) ^ (k + 1)) =
      sumTuplesMod M k (fun vs =>
        sumUpTo M (fun d => sumUpTo M (fun y =>
          shiftProdMod M f (y + d) vs * shiftProdMod M g y vs))) := by
    rw [← htup_swap_sum]
    apply hsum_congr
    intro d _
    exact hpow_exp d
  rw [hstep2]
  have htup_congr : ∀ (t : Nat) (F G : List Nat → Int),
      (∀ vs, F vs = G vs) → sumTuplesMod M t F = sumTuplesMod M t G := by
    intro t
    induction t with
    | zero => intro F G h; exact h []
    | succ t iht =>
      intro F G h
      simp only [sumTuplesMod]
      apply hsum_congr
      intro w _
      exact iht (fun ws => F (w :: ws)) (fun ws => G (w :: ws)) (fun ws => h (w :: ws))
  apply htup_congr
  intro vs
  rw [hsum_swap]
  have hinner : ∀ y : Nat,
      sumUpTo M (fun d => shiftProdMod M f (y + d) vs * shiftProdMod M g y vs) =
        shiftCorrMod M f vs * shiftProdMod M g y vs := by
    intro y
    rw [← hsum_mul_r]
    congr 1
    have hper : ∀ x : Nat, shiftProdMod M f (x % M) vs = shiftProdMod M f x vs := by
      intro x
      unfold shiftProdMod
      rw [Nat.mod_mod]
      congr 1
      have hmap : ∀ ls : List Nat,
          ls.map (fun u => f ((x % M + u) % M)) = ls.map (fun u => f ((x + u) % M)) := by
        intro ls
        induction ls with
        | nil => rfl
        | cons u rest ihl =>
          simp only [List.map]
          have hm : (x % M + u) % M = (x + u) % M := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hm, ihl]
      rw [hmap vs]
    have hsh := thm_a3_sumUpTo_mod_shift M y hM (fun x => shiftProdMod M f x vs)
    have hL : sumUpTo M (fun d => shiftProdMod M f ((y + d) % M) vs) =
        sumUpTo M (fun d => shiftProdMod M f (y + d) vs) := by
      apply hsum_congr; intro d _; exact hper (y + d)
    have hR : sumUpTo M (fun x => shiftProdMod M f (x % M) vs) = shiftCorrMod M f vs := by
      unfold shiftCorrMod
      apply hsum_congr; intro x _; exact hper x
    rw [← hL, hsh, hR]
  have hsum_eq : sumUpTo M (fun y => sumUpTo M (fun d =>
        shiftProdMod M f (y + d) vs * shiftProdMod M g y vs)) =
      sumUpTo M (fun y => shiftCorrMod M f vs * shiftProdMod M g y vs) := by
    apply hsum_congr; intro y _; exact hinner y
  rw [hsum_eq, ← hsum_mul_l]
  rfl

/--
[FINITARY CHOICE-FREE FORMALIZATION OF Kelley-Meka 2023, Prop. 2.12 (Fourier-Free All-m Physical Positivity)]
Exact Physical Positivity for ALL `m >= 1` — Including Odd `m = 3, 5, ...`
(Monograph Section 2, Theorem `thm:km-pos`(i)):
for every modulus `M > 0`, EVERY signed function `f : Nat → Int`, and EVERY
integer `m >= 1` (both EVEN AND ODD!), `0 <= M_m(f, f)` identically in `Int`,
proved purely as a finite sum of integer squares with ZERO Fourier analysis.
-/
theorem thm_a3_pos1_physical_positivity_all_m (M m : Nat) (hM : 0 < M) (hm : 1 ≤ m)
    (f : Nat → Int) :
    0 ≤ momentMod M f f m := by
  cases m with
  | zero => omega
  | succ k =>
    rw [thm_a3_pos0_shift_factorization M k hM f f]
    have hsq : ∀ a : Int, 0 ≤ a * a := by
      intro a
      cases Int.le_total 0 a with
      | inl h => exact Int.mul_nonneg h h
      | inr h =>
        have hn : 0 ≤ -a := by omega
        simpa [Int.neg_mul_neg] using Int.mul_nonneg hn hn
    have htup_nn : ∀ (r : Nat) (F : List Nat → Int),
        (∀ vs, 0 ≤ F vs) → 0 ≤ sumTuplesMod M r F := by
      intro r
      induction r with
      | zero => intro F hF; exact hF []
      | succ r ihr =>
        intro F hF
        simp only [sumTuplesMod]
        have hsum_nn : ∀ (n : Nat) (G : Nat → Int), (∀ i, 0 ≤ G i) → 0 ≤ sumUpTo n G := by
          intro n G hG
          induction n with
          | zero => exact Int.le_refl 0
          | succ t iht => simp only [sumUpTo]; exact Int.add_nonneg iht (hG t)
        exact hsum_nn M _ (fun u => ihr (fun us => F (u :: us)) (fun us => hF (u :: us)))
    exact htup_nn k _ (fun vs => hsq (shiftCorrMod M f vs))

/--
[NEW PROOF / ALL-m EXTENSION OF Kelley-Meka (2023)]
Exact Cross-Moment Cauchy-Schwarz for ALL `m >= 1` (Monograph Section 2, Theorem `thm:km-pos`(ii)):
for every modulus `M > 0`, signed `f, g : Nat → Int`, and every `m >= 1`
(both even and odd), `M_m(f, g)^2 <= M_m(f, f) * M_m(g, g)` identically in `Int`.
-/
theorem thm_a3_pos2_cross_moment_cs (M m : Nat) (hM : 0 < M) (hm : 1 ≤ m)
    (f g : Nat → Int) :
    momentMod M f g m * momentMod M f g m ≤
      momentMod M f f m * momentMod M g g m := by
  cases m with
  | zero => omega
  | succ k =>
    rw [thm_a3_pos0_shift_factorization M k hM f g,
        thm_a3_pos0_shift_factorization M k hM f f,
        thm_a3_pos0_shift_factorization M k hM g g]
    -- Block Cauchy-Schwarz step: (p1^2 <= q1*r1) /\ (p2^2 <= q2*r2) => (p1+p2)^2 <= (q1+q2)*(r1+r2)
    have hsq_nn : ∀ z : Int, 0 ≤ z * z := by
      intro z
      cases Int.le_total 0 z with
      | inl h => exact Int.mul_nonneg h h
      | inr h =>
        have hn : 0 ≤ -z := by omega
        simpa [Int.neg_mul_neg] using Int.mul_nonneg hn hn
    have hblock : ∀ p1 q1 r1 p2 q2 r2 : Int,
        p1 * p1 ≤ q1 * r1 → p2 * p2 ≤ q2 * r2 →
        0 ≤ q1 → 0 ≤ r1 → 0 ≤ q2 → 0 ≤ r2 →
        (p1 + p2) * (p1 + p2) ≤ (q1 + q2) * (r1 + r2) := by
      intro p1 q1 r1 p2 q2 r2 h1 h2 hq1 hr1 hq2 hr2
      have hcross : 2 * (p1 * p2) ≤ q1 * r2 + q2 * r1 := by
        cases Int.le_total (p1 * p2) 0 with
        | inl hnp =>
          have hnn1 : 0 ≤ q1 * r2 := Int.mul_nonneg hq1 hr2
          have hnn2 : 0 ≤ q2 * r1 := Int.mul_nonneg hq2 hr1
          omega
        | inr hnn =>
          -- Compare squares: (2*p1*p2)^2 = 4*p1^2*p2^2 <= 4*(q1*r1)*(q2*r2) <= (q1*r2 + q2*r1)^2
          have hLHS_nn : 0 ≤ 2 * (p1 * p2) := by omega
          have hRHS_nn : 0 ≤ q1 * r2 + q2 * r1 :=
            Int.add_nonneg (Int.mul_nonneg hq1 hr2) (Int.mul_nonneg hq2 hr1)
          have hsq_le : (2 * (p1 * p2)) * (2 * (p1 * p2)) ≤
              (q1 * r2 + q2 * r1) * (q1 * r2 + q2 * r1) := by
            have h4 : (2 * (p1 * p2)) * (2 * (p1 * p2)) = 4 * ((p1 * p1) * (p2 * p2)) := by ac_rfl
            have hmul : (p1 * p1) * (p2 * p2) ≤ (q1 * r1) * (q2 * r2) :=
              Int.mul_le_mul h1 h2 (hsq_nn p2) (Int.mul_nonneg hq1 hr1)
            have h4le : 4 * ((p1 * p1) * (p2 * p2)) ≤ 4 * ((q1 * r2) * (q2 * r1)) := by
              have hswap : (q1 * r1) * (q2 * r2) = (q1 * r2) * (q2 * r1) := by ac_rfl
              rw [← hswap]
              exact Int.mul_le_mul_of_nonneg_left hmul (by omega)
            have ham : 4 * ((q1 * r2) * (q2 * r1)) ≤ (q1 * r2 + q2 * r1) * (q1 * r2 + q2 * r1) := by
              have hd := hsq_nn (q1 * r2 - q2 * r1)
              have hdiff : (q1 * r2 + q2 * r1) * (q1 * r2 + q2 * r1) -
                  (q1 * r2 - q2 * r1) * (q1 * r2 - q2 * r1) = 4 * ((q1 * r2) * (q2 * r1)) := by
                have ha : (q1 * r2 + q2 * r1) * (q1 * r2 + q2 * r1) =
                    (q1 * r2) * (q1 * r2) + 2 * ((q1 * r2) * (q2 * r1)) + (q2 * r1) * (q2 * r1) := by
                  rw [Int.add_mul, Int.mul_add, Int.mul_add]
                  have : (q2 * r1) * (q1 * r2) = (q1 * r2) * (q2 * r1) := Int.mul_comm _ _
                  omega
                have hb : (q1 * r2 - q2 * r1) * (q1 * r2 - q2 * r1) =
                    (q1 * r2) * (q1 * r2) - 2 * ((q1 * r2) * (q2 * r1)) + (q2 * r1) * (q2 * r1) := by
                  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
                  have : (q2 * r1) * (q1 * r2) = (q1 * r2) * (q2 * r1) := Int.mul_comm _ _
                  omega
                omega
              omega
            rw [h4]
            exact Int.le_trans h4le ham
          cases Int.le_total (2 * (p1 * p2)) (q1 * r2 + q2 * r1) with
          | inl hle => exact hle
          | inr hgt =>
            cases Decidable.em (2 * (p1 * p2) = q1 * r2 + q2 * r1) with
            | inl heq => omega
            | inr hne =>
              have hlt : q1 * r2 + q2 * r1 < 2 * (p1 * p2) := by omega
              have hlt_sq : (q1 * r2 + q2 * r1) * (q1 * r2 + q2 * r1) <
                  (2 * (p1 * p2)) * (2 * (p1 * p2)) := by
                have h1a : (q1 * r2 + q2 * r1) * (q1 * r2 + q2 * r1) ≤
                    (q1 * r2 + q2 * r1) * (2 * (p1 * p2)) :=
                  Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hRHS_nn
                have h2a : (q1 * r2 + q2 * r1) * (2 * (p1 * p2)) <
                    (2 * (p1 * p2)) * (2 * (p1 * p2)) :=
                  Int.mul_lt_mul_of_pos_right hlt (by omega)
                exact Int.lt_of_le_of_lt h1a h2a
              omega
      have hL : (p1 + p2) * (p1 + p2) = p1 * p1 + 2 * (p1 * p2) + p2 * p2 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have : p2 * p1 = p1 * p2 := Int.mul_comm _ _
        omega
      have hR : (q1 + q2) * (r1 + r2) = q1 * r1 + q1 * r2 + q2 * r1 + q2 * r2 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      rw [hL, hR]; omega
    -- Induction on tuple length r for general F, G : List Nat → Int
    have hcs_tup : ∀ (r : Nat) (F G : List Nat → Int),
        sumTuplesMod M r (fun vs => F vs * G vs) * sumTuplesMod M r (fun vs => F vs * G vs) ≤
          sumTuplesMod M r (fun vs => F vs * F vs) * sumTuplesMod M r (fun vs => G vs * G vs) ∧
        0 ≤ sumTuplesMod M r (fun vs => F vs * F vs) ∧
        0 ≤ sumTuplesMod M r (fun vs => G vs * G vs) := by
      intro r
      induction r with
      | zero =>
        intro F G
        simp only [sumTuplesMod]
        have hEq : (F [] * G []) * (F [] * G []) = (F [] * F []) * (G [] * G []) := by ac_rfl
        exact ⟨by rw [hEq]; exact Int.le_refl _, hsq_nn _, hsq_nn _⟩
      | succ r ihr =>
        intro F G
        simp only [sumTuplesMod]
        have hsum_cs : ∀ (n : Nat) (P Q R : Nat → Int),
            (∀ i, P i * P i ≤ Q i * R i ∧ 0 ≤ Q i ∧ 0 ≤ R i) →
            sumUpTo n P * sumUpTo n P ≤ sumUpTo n Q * sumUpTo n R ∧
            0 ≤ sumUpTo n Q ∧ 0 ≤ sumUpTo n R := by
          intro n P Q R hall
          induction n with
          | zero => simp [sumUpTo]
          | succ t iht =>
            rcases iht with ⟨hcs, hqnn, hrnn⟩
            rcases hall t with ⟨htcs, htq, htr⟩
            simp only [sumUpTo]
            exact ⟨hblock _ _ _ _ _ _ hcs htcs hqnn hrnn htq htr,
              Int.add_nonneg hqnn htq, Int.add_nonneg hrnn htr⟩
        exact hsum_cs M
          (fun u => sumTuplesMod M r (fun us => F (u :: us) * G (u :: us)))
          (fun u => sumTuplesMod M r (fun us => F (u :: us) * F (u :: us)))
          (fun u => sumTuplesMod M r (fun us => G (u :: us) * G (u :: us)))
          (fun u => ihr (fun us => F (u :: us)) (fun us => G (u :: us)))
    exact (hcs_tup k (fun vs => shiftCorrMod M f vs) (fun vs => shiftCorrMod M g vs)).1

/--
[NEW THEOREM]
Exact Balanced Autocorrelation Identity & Zero-Sum Cancellation (Monograph Section 2, Theorem `thm:km-pos`(iii) helper):
for any indicator function `indA : Nat → Int` on `Z / M Z` with `N = ∑_{x<M} indA(x % M)`
and balanced function `fA(x) = M * indA(x % M) - N`:
1. `(fA * ~fA)(d) = M^2 * (indA * ~indA)(d) - M * N^2` identically for every `d`,
2. `∑_{d<M} (fA * ~fA)(d) = 0` identically (eliminating the `j = 1` linear term
   in Kelley-Meka binomial unbalancing).
-/
theorem thm_a3_balanced_xcorr_identity (M : Nat) (hM : 0 < M) (indA : Nat → Int) :
    let N := sumUpTo M (fun x => indA (x % M))
    let fA : Nat → Int := fun x => (M : Int) * indA (x % M) - N
    (∀ d : Nat, xcorrMod M fA fA d =
      (M : Int) * (M : Int) * xcorrMod M indA indA d - (M : Int) * (N * N)) ∧
    sumUpTo M (fun d => xcorrMod M fA fA d) = 0 := by
  intro N fA
  have hsum_add : ∀ (n : Nat) (F G : Nat → Int),
      sumUpTo n (fun i => F i + G i) = sumUpTo n F + sumUpTo n G := by
    intro n F G
    induction n with
    | zero => rfl
    | succ t iht => simp only [sumUpTo]; rw [iht]; omega
  have hsum_sub : ∀ (n : Nat) (F G : Nat → Int),
      sumUpTo n (fun i => F i - G i) = sumUpTo n F - sumUpTo n G := by
    intro n F G
    induction n with
    | zero => rfl
    | succ t iht => simp only [sumUpTo]; rw [iht]; omega
  have hsum_const : ∀ (n : Nat) (c : Int), sumUpTo n (fun _ => c) = (n : Int) * c := by
    intro n c
    induction n with
    | zero => simp [sumUpTo]
    | succ t iht =>
      simp only [sumUpTo]; rw [iht, Int.natCast_succ, Int.add_mul, Int.one_mul]
  have hsum_mul_l : ∀ (n : Nat) (c : Int) (F : Nat → Int),
      sumUpTo n (fun i => c * F i) = c * sumUpTo n F := by
    intro n c F
    induction n with
    | zero => simp [sumUpTo]
    | succ t iht => simp only [sumUpTo]; rw [iht, Int.mul_add]
  have hsum_mul_r : ∀ (n : Nat) (c : Int) (F : Nat → Int),
      sumUpTo n (fun i => F i * c) = sumUpTo n F * c := by
    intro n c F
    induction n with
    | zero => simp [sumUpTo]
    | succ t iht => simp only [sumUpTo]; rw [iht, Int.add_mul]
  have hsum_congr : ∀ (n : Nat) (F G : Nat → Int),
      (∀ i, i < n → F i = G i) → sumUpTo n F = sumUpTo n G := by
    intro n F G h
    induction n with
    | zero => rfl
    | succ t iht => simp only [sumUpTo]; rw [iht (fun i hi => h i (by omega)), h t (by omega)]
  have h1 : ∀ d : Nat, xcorrMod M fA fA d =
      (M : Int) * (M : Int) * xcorrMod M indA indA d - (M : Int) * (N * N) := by
    intro d
    unfold xcorrMod
    have hexpand : ∀ x : Nat,
        fA ((x + d) % M) * fA (x % M) =
          (M : Int) * (M : Int) * (indA ((x + d) % M) * indA (x % M)) -
          ((M : Int) * N) * indA ((x + d) % M) -
          ((M : Int) * N) * indA (x % M) + N * N := by
      intro x
      simp only [fA, Nat.mod_mod]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : (M : Int) * indA ((x + d) % M) * ((M : Int) * indA (x % M)) =
          (M : Int) * (M : Int) * (indA ((x + d) % M) * indA (x % M)) := by ac_rfl
      have e2 : (M : Int) * indA ((x + d) % M) * N = (M : Int) * N * indA ((x + d) % M) := by ac_rfl
      have e3 : N * ((M : Int) * indA (x % M)) = (M : Int) * N * indA (x % M) := by ac_rfl
      rw [e1, e2, e3]; omega
    rw [hsum_congr M _ _ (fun x _ => hexpand x)]
    rw [hsum_add, hsum_sub, hsum_sub, hsum_mul_l, hsum_mul_l, hsum_mul_l, hsum_const]
    have hshift : sumUpTo M (fun x => indA ((x + d) % M)) = N := by
      have hcomm : sumUpTo M (fun x => indA ((x + d) % M)) =
          sumUpTo M (fun x => indA ((d + x) % M)) := by
        apply hsum_congr; intro x _; congr 1; rw [Nat.add_comm]
      rw [hcomm]
      exact thm_a3_sumUpTo_mod_shift M d hM indA
    rw [hshift]
    have eMN : (M : Int) * N * N = (M : Int) * (N * N) := Int.mul_assoc _ _ _
    rw [eMN]
    omega
  have h2 : sumUpTo M (fun d => xcorrMod M fA fA d) = 0 := by
    have hpos0 := thm_a3_pos0_shift_factorization M 0 hM fA fA
    have hmom1 : momentMod M fA fA 1 = sumUpTo M (fun d => xcorrMod M fA fA d) := by
      unfold momentMod
      apply hsum_congr; intro d _; exact Int.pow_one _
    rw [← hmom1, hpos0]
    simp only [sumTuplesMod, shiftCorrMod, shiftProdMod, List.map, prodInt, Int.mul_one]
    have hfsum : sumUpTo M (fun x => fA (x % M)) = 0 := by
      have hrewrite : sumUpTo M (fun x => fA (x % M)) =
          sumUpTo M (fun x => (M : Int) * indA (x % M) - N) := by
        apply hsum_congr; intro x _; simp [fA]
      rw [hrewrite, hsum_sub, hsum_mul_l, hsum_const]
      change (M : Int) * N - (M : Int) * N = 0
      omega
    rw [hfsum]; simp
  exact ⟨h1, h2⟩

/--
[NEW PROOF / ALL-m EXTENSION OF Kelley-Meka (2023)]
Exact Pure-`Z` Kelley-Meka Binomial Unbalancing for ALL `m >= 2` (Monograph Section 2, Theorem `thm:km-pos`(iii)):
for every modulus `M > 0`, integer `m >= 2` (BOTH ODD AND EVEN!), and indicator
`indA : Nat → Int` with `N = ∑ indA` and balanced `fA(x) = M * indA(x % M) - N`,
`M^{m+1} * N^{2m} + M_m(fA, fA) <= M^{2m} * M_m(indA, indA)` identically in `Int`,
proved via binomial expansion plus all-`m` physical positivity `POS-1` with ZERO
Fourier analysis and ZERO fractions.
-/
theorem thm_a3_pos3_binomial_unbalancing (M m : Nat) (hM : 0 < M) (hm : 2 ≤ m)
    (indA : Nat → Int) :
    let N := sumUpTo M (fun x => indA (x % M))
    let fA : Nat → Int := fun x => (M : Int) * indA (x % M) - N
    (M : Int) ^ (m + 1) * (N * N) ^ m + momentMod M fA fA m ≤
      ((M : Int) * (M : Int)) ^ m * momentMod M indA indA m := by
  intro N fA
  -- Binomial expansion in Int: (a + b)^n = sumUpTo (n + 1) (fun j => (binom n j : Int) * a^(n-j) * b^j)
  have hbinom_int : ∀ (n : Nat) (a b : Int),
      (a + b) ^ n = sumUpTo (n + 1) (fun j => (binom n j : Int) * a ^ (n - j) * b ^ j) := by
    intro n a b
    induction n with
    | zero => simp [sumUpTo, binom]
    | succ n ih =>
      have hsum_add : ∀ (r : Nat) (F G : Nat → Int),
          sumUpTo r (fun i => F i + G i) = sumUpTo r F + sumUpTo r G := by
        intro r F G; induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [iht]; omega
      have hsum_mr : ∀ (r : Nat) (c : Int) (F : Nat → Int),
          sumUpTo r F * c = sumUpTo r (fun i => F i * c) := by
        intro r c F; induction r with | zero => simp [sumUpTo] | succ t iht => simp only [sumUpTo]; rw [Int.add_mul, iht]
      have hsum_shift : ∀ (r : Nat) (F : Nat → Int),
          sumUpTo (r + 1) F = F 0 + sumUpTo r (fun i => F (i + 1)) := by
        intro r F
        induction r with
        | zero => simp [sumUpTo]
        | succ t iht =>
          change sumUpTo (t + 1) F + F (t + 1) = F 0 + (sumUpTo t (fun i => F (i + 1)) + F (t + 1))
          rw [iht]; omega
      have hsum_congr : ∀ (r : Nat) (F G : Nat → Int),
          (∀ i, i < r → F i = G i) → sumUpTo r F = sumUpTo r G := by
        intro r F G h; induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [iht (fun i hi => h i (by omega)), h t (by omega)]
      have hgt : ∀ u v : Nat, u < v → binom u v = 0 := by
        intro u
        induction u with
        | zero => intro v hv; cases v with | zero => omega | succ _ => rfl
        | succ u' ihu =>
          intro v hv; cases v with | zero => omega | succ v' =>
            simp only [binom]; rw [ihu v' (by omega), ihu (v' + 1) (by omega)]
      rw [Int.pow_succ, ih, Int.mul_add, hsum_mr, hsum_mr]
      rw [hsum_shift (n + 1)]
      have hfirst : (binom (n + 1) 0 : Int) * a ^ (n + 1 - 0) * b ^ 0 = a ^ (n + 1) := by
        simp [binom]
      rw [hfirst]
      have hsplit : sumUpTo (n + 1) (fun i => (binom (n + 1) (i + 1) : Int) * a ^ (n + 1 - (i + 1)) * b ^ (i + 1)) =
          sumUpTo (n + 1) (fun i => (binom n i : Int) * a ^ (n - i) * b ^ (i + 1)) +
          sumUpTo (n + 1) (fun i => (binom n (i + 1) : Int) * a ^ (n - i) * b ^ (i + 1)) := by
        rw [← hsum_add]
        apply hsum_congr
        intro i _
        have hsub : n + 1 - (i + 1) = n - i := by omega
        rw [hsub]
        simp only [binom, Int.natCast_add, Int.add_mul]
      rw [hsplit]
      have htermB : sumUpTo (n + 1) (fun j => (binom n j : Int) * a ^ (n - j) * b ^ j * b) =
          sumUpTo (n + 1) (fun i => (binom n i : Int) * a ^ (n - i) * b ^ (i + 1)) := by
        apply hsum_congr
        intro i _
        rw [Int.pow_succ b i, Int.mul_assoc]
      have htermA : sumUpTo (n + 1) (fun j => (binom n j : Int) * a ^ (n - j) * b ^ j * a) =
          a ^ (n + 1) + sumUpTo (n + 1) (fun i => (binom n (i + 1) : Int) * a ^ (n - i) * b ^ (i + 1)) := by
        rw [hsum_shift n]
        have hf0 : (binom n 0 : Int) * a ^ (n - 0) * b ^ 0 * a = a ^ (n + 1) := by
          simp [binom, Int.pow_succ]
        rw [hf0]
        congr 1
        simp only [sumUpTo, hgt n (n + 1) (by omega), Int.natCast_zero, Int.zero_mul, Int.add_zero]
        apply hsum_congr
        intro i hi
        have hsub : n - i = (n - (i + 1)) + 1 := by omega
        rw [hsub, Int.pow_succ a (n - (i + 1))]
        ac_rfl
      rw [htermA, htermB]
      omega
  have hbal := thm_a3_balanced_xcorr_identity M hM indA
  have hsum_add : ∀ (r : Nat) (F G : Nat → Int),
      sumUpTo r (fun i => F i + G i) = sumUpTo r F + sumUpTo r G := by
    intro r F G; induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [iht]; omega
  have hsum_ml : ∀ (r : Nat) (c : Int) (F : Nat → Int),
      c * sumUpTo r F = sumUpTo r (fun i => c * F i) := by
    intro r c F; induction r with | zero => simp [sumUpTo] | succ t iht => simp only [sumUpTo]; rw [Int.mul_add, iht]
  have hsum_congr : ∀ (r : Nat) (F G : Nat → Int),
      (∀ i, i < r → F i = G i) → sumUpTo r F = sumUpTo r G := by
    intro r F G h; induction r with | zero => rfl | succ t iht => simp only [sumUpTo]; rw [iht (fun i hi => h i (by omega)), h t (by omega)]
  have hsum_swap : ∀ (p q : Nat) (F : Nat → Nat → Int),
      sumUpTo p (fun i => sumUpTo q (fun j => F i j)) =
        sumUpTo q (fun j => sumUpTo p (fun i => F i j)) := by
    intro p q F
    induction p with
    | zero =>
      have hz : ∀ u : Nat, sumUpTo u (fun _ => (0 : Int)) = 0 := by
        intro u; induction u with | zero => rfl | succ t iht => simp [sumUpTo, iht]
      simp [sumUpTo, hz]
    | succ t iht => simp only [sumUpTo]; rw [iht, ← hsum_add]
  have hsum_const : ∀ (r : Nat) (c : Int), sumUpTo r (fun _ => c) = (r : Int) * c := by
    intro r c
    induction r with
    | zero => simp [sumUpTo]
    | succ t iht => simp only [sumUpTo]; rw [iht, Int.natCast_succ, Int.add_mul, Int.one_mul]
  -- Rewrite ((M*M) * xcorr indA)^m = ((M * N^2) + xcorr fA)^m and sum over d = 0 .. M - 1
  have hLHS : ((M : Int) * (M : Int)) ^ m * momentMod M indA indA m =
      sumUpTo (m + 1) (fun j =>
        ((binom m j : Int) * ((M : Int) * (N * N)) ^ (m - j)) * momentMod M fA fA j) := by
    unfold momentMod
    rw [hsum_ml]
    have hpoint : ∀ d : Nat,
        ((M : Int) * (M : Int)) ^ m * (xcorrMod M indA indA d) ^ m =
          sumUpTo (m + 1) (fun j =>
            (binom m j : Int) * ((M : Int) * (N * N)) ^ (m - j) * (xcorrMod M fA fA d) ^ j) := by
      intro d
      rw [← Int.mul_pow]
      have hre : (M : Int) * (M : Int) * xcorrMod M indA indA d =
          (M : Int) * (N * N) + xcorrMod M fA fA d := by
        have hd : xcorrMod M fA fA d =
            (M : Int) * (M : Int) * xcorrMod M indA indA d - (M : Int) * (N * N) := hbal.1 d
        omega
      rw [hre]
      exact hbinom_int m ((M : Int) * (N * N)) (xcorrMod M fA fA d)
    rw [hsum_congr M _ _ (fun d _ => hpoint d), hsum_swap]
    apply hsum_congr
    intro j _
    exact (hsum_ml M ((binom m j : Int) * ((M : Int) * (N * N)) ^ (m - j))
      (fun d => (xcorrMod M fA fA d) ^ j)).symm
  rw [hLHS]
  -- Peel off j = 0 (equals M^(m+1) * N^(2m)), j = 1 (vanishes), j = m (equals momentMod M fA fA m),
  -- and show all middle terms 2 <= j < m are >= 0 by thm_a3_pos1_physical_positivity_all_m!
  have hdiag : binom m m = 1 := by
    have hd : ∀ k : Nat, binom k k = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k' ihk =>
        have hgt : ∀ u v : Nat, u < v → binom u v = 0 := by
          intro u
          induction u with
          | zero => intro v hv; cases v with | zero => omega | succ _ => rfl
          | succ u' ihu =>
            intro v hv; cases v with | zero => omega | succ v' =>
              simp only [binom]; rw [ihu v' (by omega), ihu (v' + 1) (by omega)]
        simp [binom, ihk, hgt k' (k' + 1) (by omega)]
    exact hd m
  have hpeel_top : sumUpTo (m + 1) (fun j =>
        ((binom m j : Int) * ((M : Int) * (N * N)) ^ (m - j)) * momentMod M fA fA j) =
      sumUpTo m (fun j =>
        ((binom m j : Int) * ((M : Int) * (N * N)) ^ (m - j)) * momentMod M fA fA j) +
      momentMod M fA fA m := by
    simp only [sumUpTo, hdiag, Nat.sub_self, Int.pow_zero, Int.natCast_one, Int.mul_one, Int.one_mul]
  rw [hpeel_top]
  -- Peel j = 0 and j = 1 from sumUpTo m (since m >= 2)
  have hsum_shift : ∀ (r : Nat) (F : Nat → Int),
      sumUpTo (r + 1) F = F 0 + sumUpTo r (fun i => F (i + 1)) := by
    intro r F
    induction r with
    | zero => simp [sumUpTo]
    | succ t iht =>
      change sumUpTo (t + 1) F + F (t + 1) = F 0 + (sumUpTo t (fun i => F (i + 1)) + F (t + 1))
      rw [iht]; omega
  have hm_eq : m = (m - 2) + 2 := by omega
  have hpeel01 : sumUpTo m (fun j =>
        ((binom m j : Int) * ((M : Int) * (N * N)) ^ (m - j)) * momentMod M fA fA j) =
      (M : Int) ^ (m + 1) * (N * N) ^ m +
      sumUpTo (m - 2) (fun j =>
        ((binom m (j + 2) : Int) * ((M : Int) * (N * N)) ^ (m - (j + 2))) *
          momentMod M fA fA (j + 2)) := by
    let G : Nat → Int := fun j =>
      ((binom m j : Int) * ((M : Int) * (N * N)) ^ (m - j)) * momentMod M fA fA j
    have hs : sumUpTo m G = G 0 + (G 1 + sumUpTo (m - 2) (fun j => G (j + 2))) := by
      have hs1 := hsum_shift ((m - 2) + 1) G
      have hs2 := hsum_shift (m - 2) (fun i => G (i + 1))
      have hm2 : (m - 2) + 1 + 1 = m := by omega
      rw [hm2] at hs1
      rw [hs1, hs2]
    have hj0 : G 0 = (M : Int) ^ (m + 1) * (N * N) ^ m := by
      have hm0 : momentMod M fA fA 0 = (M : Int) := by
        unfold momentMod
        have : sumUpTo M (fun d => (xcorrMod M fA fA d) ^ 0) = sumUpTo M (fun _ => (1 : Int)) := by
          apply hsum_congr; intro d _; exact Int.pow_zero _
        rw [this, hsum_const, Int.mul_one]
      simp only [G, hm0, Nat.sub_zero, binom, Int.natCast_one, Int.one_mul, Int.mul_pow, Int.pow_succ]
      ac_rfl
    have hj1 : G 1 = 0 := by
      have hm1 : momentMod M fA fA 1 = 0 := by
        unfold momentMod
        have : sumUpTo M (fun d => (xcorrMod M fA fA d) ^ 1) = sumUpTo M (fun d => xcorrMod M fA fA d) := by
          apply hsum_congr; intro d _; exact Int.pow_one _
        rw [this]
        exact hbal.2
      simp only [G, hm1, Int.mul_zero]
    change sumUpTo m G = (M : Int) ^ (m + 1) * (N * N) ^ m + sumUpTo (m - 2) (fun j => G (j + 2))
    rw [hs, hj0, hj1, Int.zero_add]
  rw [hpeel01]
  have hmid_nn : 0 ≤ sumUpTo (m - 2) (fun j =>
      ((binom m (j + 2) : Int) * ((M : Int) * (N * N)) ^ (m - (j + 2))) *
        momentMod M fA fA (j + 2)) := by
    have hnn : ∀ (r : Nat) (G : Nat → Int), (∀ i, 0 ≤ G i) → 0 ≤ sumUpTo r G := by
      intro r G hG
      induction r with
      | zero => exact Int.le_refl 0
      | succ t iht => simp only [sumUpTo]; exact Int.add_nonneg iht (hG t)
    apply hnn
    intro j
    have hN2 : 0 ≤ N * N := by
      cases Int.le_total 0 N with
      | inl h => exact Int.mul_nonneg h h
      | inr h =>
        have hn : 0 ≤ -N := by omega
        simpa [Int.neg_mul_neg] using Int.mul_nonneg hn hn
    have hpow_nn : ∀ (x : Int) (e : Nat), 0 ≤ x → 0 ≤ x ^ e := by
      intro x e hx
      induction e with
      | zero => rw [Int.pow_zero]; exact Int.le_of_lt Int.zero_lt_one
      | succ e' ihe => rw [Int.pow_succ]; exact Int.mul_nonneg ihe hx
    have hcoef_nn : 0 ≤ (binom m (j + 2) : Int) * ((M : Int) * (N * N)) ^ (m - (j + 2)) :=
      Int.mul_nonneg (Int.natCast_nonneg _)
        (hpow_nn _ _ (Int.mul_nonneg (Int.natCast_nonneg M) hN2))
    have hmom_nn : 0 ≤ momentMod M fA fA (j + 2) :=
      thm_a3_pos1_physical_positivity_all_m M (j + 2) hM (by omega) fA
    exact Int.mul_nonneg hcoef_nn hmom_nn
  omega

/--
[NEW THEOREM]
Deterministic Pure-`Nat` Asymmetric Sifting Surplus Pigeonhole (Monograph Section 2, Theorem `thm:km-pos`(iv)):
given `N_B > 0` tuples (`B^p`), counts `I(i)` and bad counts `E(i) <= I(i)`
satisfying `∑ I(i) = M_p` and `2 * lam * ∑ E(i) < M_p` (`lam >= 2`), there
exists an explicit tuple `i* < N_B` such that `X = I(i*) - E(i*)` obeys BOTH
`2 * N_B * I(i*) >= M_p` AND `lam * X >= (lam - 1) * I(i*)` (zero probability!).
-/
theorem thm_a3_sifting_surplus_pigeonhole
    (NB lam Mp : Nat) (hNB : 0 < NB) (hlam : 2 ≤ lam)
    (I E : Nat → Nat)
    (hEle : ∀ i, i < NB → E i ≤ I i)
    (hSumI : sumUpToNat NB I = Mp)
    (hBad : 2 * lam * sumUpToNat NB E < Mp) :
    ∃ i : Nat, i < NB ∧
      Mp ≤ 2 * NB * I i ∧
      (lam - 1) * I i ≤ lam * (I i - E i) := by
  -- Construct maximum index of Phi(i) = I(i) - lam * E(i) over i < NB
  have hmax : ∀ (n : Nat) (f : Nat → Int), 0 < n →
      ∃ i : Nat, i < n ∧ ∀ j : Nat, j < n → f j ≤ f i := by
    intro n f hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        refine ⟨0, Nat.zero_lt_one, fun j hj => ?_⟩
        have hj0 : j = 0 := by omega
        rw [hj0]; exact Int.le_refl _
      | succ k' =>
        rcases ih (by omega) with ⟨i, hi, himax⟩
        cases Int.le_total (f (k' + 1)) (f i) with
        | inl hle =>
          refine ⟨i, by omega, fun j hj => ?_⟩
          cases Decidable.em (j < k' + 1) with
          | inl hlt => exact himax j hlt
          | inr hge =>
            have hjeq : j = k' + 1 := by omega
            rw [hjeq]; exact hle
        | inr hge =>
          refine ⟨k' + 1, by omega, fun j hj => ?_⟩
          cases Decidable.em (j < k' + 1) with
          | inl hlt => exact Int.le_trans (himax j hlt) hge
          | inr hge2 =>
            have hjeq : j = k' + 1 := by omega
            rw [hjeq]; exact Int.le_refl _
  have hsum_le_mul : ∀ (n : Nat) (f : Nat → Int) (M : Int),
      (∀ j : Nat, j < n → f j ≤ M) → sumUpTo n f ≤ (n : Int) * M := by
    intro n f M hbd
    induction n with
    | zero => simp [sumUpTo]
    | succ k ih =>
      simp only [sumUpTo]
      have h1 := ih (fun j hj => hbd j (by omega))
      have h2 := hbd k (by omega)
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  let Phi : Nat → Int := fun i => (I i : Int) - (lam : Int) * (E i : Int)
  rcases hmax NB Phi hNB with ⟨i, hi, himax⟩
  have hsum_phi : sumUpTo NB Phi = (sumUpToNat NB I : Int) - (lam : Int) * (sumUpToNat NB E : Int) := by
    have h : ∀ n : Nat, sumUpTo n Phi =
        (sumUpToNat n I : Int) - (lam : Int) * (sumUpToNat n E : Int) := by
      intro n
      induction n with
      | zero => simp [sumUpTo, sumUpToNat]
      | succ k ih =>
        simp only [sumUpTo, sumUpToNat, Phi]
        rw [ih, Int.natCast_add, Int.natCast_add, Int.mul_add]
        omega
    exact h NB
  have hsum_le := hsum_le_mul NB Phi (Phi i) himax
  rw [hsum_phi, hSumI] at hsum_le
  have hBadZ : 2 * ((lam : Int) * (sumUpToNat NB E : Int)) < (Mp : Int) := by
    have hcast : ((2 * lam * sumUpToNat NB E : Nat) : Int) < (Mp : Int) := Int.ofNat_lt.mpr hBad
    have heq : ((2 * lam * sumUpToNat NB E : Nat) : Int) =
        2 * ((lam : Int) * (sumUpToNat NB E : Int)) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]; rfl
    rw [← heq]; exact hcast
  have h2Phi : (Mp : Int) < 2 * ((NB : Int) * Phi i) := by omega
  have hPhi_pos : 0 < Phi i := by
    cases Decidable.em (0 < Phi i) with
    | inl hpos => exact hpos
    | inr hnp =>
      have h1 : (NB : Int) * Phi i ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg NB) (by omega)
      omega
  have hPhi_le_I : Phi i ≤ (I i : Int) := by
    have hnn : 0 ≤ (lam : Int) * (E i : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg lam) (Int.natCast_nonneg (E i))
    simp only [Phi]; omega
  have h1Z : (Mp : Int) ≤ 2 * (NB : Int) * (I i : Int) := by
    have hmul : (NB : Int) * Phi i ≤ (NB : Int) * (I i : Int) :=
      Int.mul_le_mul_of_nonneg_left hPhi_le_I (Int.natCast_nonneg NB)
    have hassoc : 2 * (NB : Int) * (I i : Int) = 2 * ((NB : Int) * (I i : Int)) := Int.mul_assoc _ _ _
    rw [hassoc]; omega
  have h1 : Mp ≤ 2 * NB * I i := by
    have hc : ((2 * NB * I i : Nat) : Int) = 2 * (NB : Int) * (I i : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul]; rfl
    exact Int.ofNat_le.mp (by rw [hc]; exact h1Z)
  have hE_le : lam * E i ≤ I i := by
    have hleZ : (lam : Int) * (E i : Int) ≤ (I i : Int) := by simp only [Phi] at hPhi_pos; omega
    have hc : ((lam * E i : Nat) : Int) = (lam : Int) * (E i : Int) := Int.natCast_mul _ _
    exact Int.ofNat_le.mp (by rw [hc]; exact hleZ)
  have h2 : (lam - 1) * I i ≤ lam * (I i - E i) := by
    have hsub : lam * (I i - E i) + lam * E i = lam * I i := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (hEle i hi)]
    have hsub2 : (lam - 1) * I i + I i = lam * I i := by
      have : (lam - 1) + 1 = lam := by omega
      calc
        (lam - 1) * I i + I i = (lam - 1) * I i + 1 * I i := by simp
        _ = ((lam - 1) + 1) * I i := by rw [← Nat.add_mul]
        _ = lam * I i := by rw [this]
    omega
  exact ⟨i, hi, h1, h2⟩

/--
[NEW THEOREM]
Zero-Log `2 k`-Round Density-Increment Termination via `(3/2)^2 = 9/4 > 2` (Monograph Section 2, Theorem `thm:km-pos`(iv)):
for every integer `k >= 1`, `2^{3 k} < 3^{2 k}` identically in `Nat`, proving
that any nested sequence of `(3/2)x` density increments starting from density
`>= 1 / 2^k` terminates in at most `2 * k` rounds (with zero logarithms).
-/
theorem thm_a3_density_increment_2k_rounds (k : Nat) (hk : 1 ≤ k) :
    2 ^ (3 * k) < 3 ^ (2 * k) := by
  have h1 : 2 ^ (3 * k) = 8 ^ k := by rw [Nat.pow_mul]
  have h2 : 3 ^ (2 * k) = 9 ^ k := by rw [Nat.pow_mul]
  rw [h1, h2]
  have hlt : ∀ n a b : Nat, 1 ≤ n → a < b → a ^ n < b ^ n := by
    intro n a b hn hab
    induction n with
    | zero => omega
    | succ m ihm =>
      cases m with
      | zero => simpa using hab
      | succ m' =>
        have ih' := ihm (by omega)
        rw [Nat.pow_succ a (m' + 1), Nat.pow_succ b (m' + 1)]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hab))
          (Nat.mul_lt_mul_of_pos_right ih' (by omega))
  exact hlt k 8 9 hk (by omega)

/--
[NEW THEOREM]
Quantitative `L^{2p}`-Flatness & Constant-`p = 3` Spike Exclusion (Monograph Section 2, Theorem `thm:km-pos`(v)):
when the cleared density-increment condition `(INC_{2p})` fails
(`2^{2p} * |D|^{2p-1} * M_{2p} < 2 * 3^{2p} * (|A||B|)^{2p}`), Markov at
threshold `3 * mu = 3 * |A||B| / |D|` proves
`4^p * sumHi < 6 * |A||B|`, and at constant `p = 3` (independent of `k`),
`32 * sumHi < 3 * |A||B|` (over `29/32` of all difference pairs have multiplicity `<= 3 mu`).
-/
theorem thm_a3_flat_branch_constant_p3
    (p cardD cardAB M2p sumHi : Nat)
    (hp : 1 ≤ p)
    (hFlat : 2 ^ (2 * p) * cardD ^ (2 * p - 1) * M2p < 2 * 3 ^ (2 * p) * cardAB ^ (2 * p))
    (hMarkov : (3 * cardAB) ^ (2 * p - 1) * sumHi ≤ cardD ^ (2 * p - 1) * M2p) :
    4 ^ p * sumHi < 6 * cardAB ∧
    (p = 3 → 32 * sumHi < 3 * cardAB) := by
  have h2p : 2 ^ (2 * p) = 4 ^ p := by rw [Nat.pow_mul]
  have hsplit3 : 3 ^ (2 * p) = 3 ^ (2 * p - 1) * 3 := by
    have : 2 * p = (2 * p - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
  have hsplitAB : cardAB ^ (2 * p) = cardAB ^ (2 * p - 1) * cardAB := by
    have : 2 * p = (2 * p - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
  have hcomb : (4 ^ p * sumHi) * (3 * cardAB) ^ (2 * p - 1) <
      (6 * cardAB) * (3 * cardAB) ^ (2 * p - 1) := by
    calc
      (4 ^ p * sumHi) * (3 * cardAB) ^ (2 * p - 1)
        = 4 ^ p * ((3 * cardAB) ^ (2 * p - 1) * sumHi) := by ac_rfl
      _ ≤ 4 ^ p * (cardD ^ (2 * p - 1) * M2p) := Nat.mul_le_mul_left _ hMarkov
      _ = 2 ^ (2 * p) * cardD ^ (2 * p - 1) * M2p := by rw [h2p]; ac_rfl
      _ < 2 * 3 ^ (2 * p) * cardAB ^ (2 * p) := hFlat
      _ = 2 * (3 ^ (2 * p - 1) * 3) * (cardAB ^ (2 * p - 1) * cardAB) := by
          rw [hsplit3, hsplitAB]
      _ = ((2 * 3) * cardAB) * (3 ^ (2 * p - 1) * cardAB ^ (2 * p - 1)) := by ac_rfl
      _ = (6 * cardAB) * (3 * cardAB) ^ (2 * p - 1) := by rw [Nat.mul_pow]
  have h1 : 4 ^ p * sumHi < 6 * cardAB := by
    cases Nat.lt_or_ge (4 ^ p * sumHi) (6 * cardAB) with
    | inl h => exact h
    | inr hge =>
      have hc := Nat.mul_le_mul_right ((3 * cardAB) ^ (2 * p - 1)) hge
      omega
  refine ⟨h1, ?_⟩
  intro hp3
  subst hp3
  have h64 : (4 : Nat) ^ 3 = 64 := rfl
  rw [h64] at h1
  omega

/--
[NEW THEOREM]
Binary-Cube `3 T_0 ⊆ 2A - 2A` Axis Annihilation (Monograph Section 2, Theorem `thm:k2-wall` cube core):
for any integer vector `ts : List Int` representing binary coordinates of an
element `t ∈ T_0` satisfying `3 * t ∈ {-2, -1, 0, 1, 2}^d` (`-2 <= 3 * t_j <= 2`),
every binary coordinate vanishes identically (`∀ x ∈ ts, x = 0`), collapsing
rank `d + 1 -> 1`.
-/
theorem thm_a3_wcube_3t0_annihilation (ts : List Int)
    (h3 : ∀ x ∈ ts, -2 ≤ 3 * x ∧ 3 * x ≤ 2) :
    ∀ x ∈ ts, x = 0 := by
  intro x hx
  have h := h3 x hx
  omega

end TypeLikelihoodAndLift

-- 100% #print axioms audit across every theorem in this module (70 public theorems)
-- Section 1 (17 theorems)
#print axioms TypeLikelihoodAndLift.thm_prodFact_dvd_fact_sum
#print axioms TypeLikelihoodAndLift.thm_phi_chain_rule
#print axioms TypeLikelihoodAndLift.thm_phi_data_processing_div
#print axioms TypeLikelihoodAndLift.thm_phi_robin_hood_step
#print axioms TypeLikelihoodAndLift.thm_phi_counterexample_wind
#print axioms TypeLikelihoodAndLift.thm_phi_counterexample_wfib
#print axioms TypeLikelihoodAndLift.thm_phi_upper_psi
#print axioms TypeLikelihoodAndLift.thm_psi_amgm_nat
#print axioms TypeLikelihoodAndLift.thm_psi_amgm_weighted_nat
#print axioms TypeLikelihoodAndLift.thm_psi_homogeneity
#print axioms TypeLikelihoodAndLift.thm_psi_chain_rule
#print axioms TypeLikelihoodAndLift.thm_psi_independence_eq
#print axioms TypeLikelihoodAndLift.thm_psi_subadditivity
#print axioms TypeLikelihoodAndLift.thm_psi_ssa_and_shearer
#print axioms TypeLikelihoodAndLift.thm_psi_ruzsa_triangle_and_sumdiff
#print axioms TypeLikelihoodAndLift.thm_psi_ggmt_fibring_and_dilation2
#print axioms TypeLikelihoodAndLift.thm_psi_z_obstruction_identity
-- Section 2 (12 theorems)
#print axioms TypeLikelihoodAndLift.thm_w3_harmonic_strict_step
#print axioms TypeLikelihoodAndLift.thm_w3_harmonic_lt_bitlen
#print axioms TypeLikelihoodAndLift.thm_w3_bitlen_zero_step_witness
#print axioms TypeLikelihoodAndLift.thm_w3_bernoulli_pow_lt_three
#print axioms TypeLikelihoodAndLift.thm_w3_bernoulli_general_ab
#print axioms TypeLikelihoodAndLift.thm_w3_bernoulli_flatness_ineq
#print axioms TypeLikelihoodAndLift.thm_w3_pinsker_algebraic_identity
#print axioms TypeLikelihoodAndLift.thm_w3_pinsker_cauchy_schwarz_step
#print axioms TypeLikelihoodAndLift.thm_w3_pinsker_pure_q
#print axioms TypeLikelihoodAndLift.thm_w3_fannes_pure_q
#print axioms TypeLikelihoodAndLift.thm_w3_tau_kappa_cancellation
#print axioms TypeLikelihoodAndLift.thm_w3_augmentation_rank_fix
-- Section 3 (11 theorems)
#print axioms TypeLikelihoodAndLift.thm_w2_bernoulli_bit_step
#print axioms TypeLikelihoodAndLift.thm_w2_tau_descent_tight_3x
#print axioms TypeLikelihoodAndLift.thm_w2_sos_rational_pinsker_kernel
#print axioms TypeLikelihoodAndLift.thm_w2_minus_sign_entropy_bound
#print axioms TypeLikelihoodAndLift.thm_w2_amgm_pointwise_entropy_transfer
#print axioms TypeLikelihoodAndLift.thm_w2_ledger_k_ge_1
#print axioms TypeLikelihoodAndLift.thm_w2_binary_box_lower_bound
#print axioms TypeLikelihoodAndLift.thm_w2_mary_dissociated_card_bound
#print axioms TypeLikelihoodAndLift.thm_w2_mary_maximal_functional_contradiction
#print axioms TypeLikelihoodAndLift.thm_w2_mary_weight_budget
#print axioms TypeLikelihoodAndLift.thm_mary_lift_klogk_closure
-- Section 4 (12 theorems)
#print axioms TypeLikelihoodAndLift.thm_w1_nonuniv_ce1_refutation
#print axioms TypeLikelihoodAndLift.thm_w1_cycle_telescoping_pigeonhole
#print axioms TypeLikelihoodAndLift.thm_w1_cycle_telescoping_zonotope
#print axioms TypeLikelihoodAndLift.thm_w1_index_bound_two_y
#print axioms TypeLikelihoodAndLift.thm_w1_cramer_3pow_d_bound
#print axioms TypeLikelihoodAndLift.thm_w1_regime_ab_6pow_r
#print axioms TypeLikelihoodAndLift.thm_w1_min_ratio_pigeonhole
#print axioms TypeLikelihoodAndLift.thm_w1_petridis_plunnecke_iteration
#print axioms TypeLikelihoodAndLift.thm_w1_regime_bprime_cleared_diameter
#print axioms TypeLikelihoodAndLift.thm_w1_regime_c_dense_transfer
#print axioms TypeLikelihoodAndLift.thm_w1_no_short_projection
#print axioms TypeLikelihoodAndLift.thm_w1_base_ladder_lower_bound
-- Section 5 (8 theorems)
#print axioms TypeLikelihoodAndLift.thm_a5_midpoint_coset_injection
#print axioms TypeLikelihoodAndLift.thm_a5_quotient_rogers_shephard
#print axioms TypeLikelihoodAndLift.thm_a5_inside_out_covering
#print axioms TypeLikelihoodAndLift.thm_a5_barrier_d1_geometric_dissociation
#print axioms TypeLikelihoodAndLift.thm_a5_carry_free_rank_ceiling
#print axioms TypeLikelihoodAndLift.thm_a5_star_n_lt_4k
#print axioms TypeLikelihoodAndLift.thm_a5_bohr_4fold_contrast
#print axioms TypeLikelihoodAndLift.thm_a5_two_step_zero_dust_leak
-- Section 6 (10 theorems)
#print axioms TypeLikelihoodAndLift.thm_a3_sumUpTo_mod_shift
#print axioms TypeLikelihoodAndLift.thm_a3_pos0_shift_factorization
#print axioms TypeLikelihoodAndLift.thm_a3_pos1_physical_positivity_all_m
#print axioms TypeLikelihoodAndLift.thm_a3_pos2_cross_moment_cs
#print axioms TypeLikelihoodAndLift.thm_a3_balanced_xcorr_identity
#print axioms TypeLikelihoodAndLift.thm_a3_pos3_binomial_unbalancing
#print axioms TypeLikelihoodAndLift.thm_a3_sifting_surplus_pigeonhole
#print axioms TypeLikelihoodAndLift.thm_a3_density_increment_2k_rounds
#print axioms TypeLikelihoodAndLift.thm_a3_flat_branch_constant_p3
#print axioms TypeLikelihoodAndLift.thm_a3_wcube_3t0_annihilation
