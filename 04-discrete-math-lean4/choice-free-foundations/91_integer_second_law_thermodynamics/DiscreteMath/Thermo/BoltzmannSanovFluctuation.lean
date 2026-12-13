-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Boltzmann Counting, a Finite Counting Form of Sanov, and Crooks ⇒ Jarzynski (Finite Identity)

Core Lean 4 (`Init` only).

1. Exact multinomial microstate counts `W(n) = N! / ∏ n_i!`, their multiplicative
   composition, and the strict increase of `W` when a partition between two non-empty
   boxes is removed.
2. The multinomial theorem over `Nat` and two-sided method-of-types bounds for every
   finite `N` (finite counting form of Sanov):
   `W(ns) * ∏ q_i^{n_i} ≤ (∑ q_i)^N` and
   `N^N ≤ (N + 1)^k * W(ns) * ∏ n_i^{n_i}`. No asymptotic statement is made.
3. Macrostate dominance: explicit ratio bounds for two boxes, and strict maximality of
   the uniform macrostate among `k`-box macrostates.
4. Integer and rational weighted AM–GM; a finite reversible protocol over non-negative
   rationals with rational Boltzmann factor `r = u / v`; the finite Crooks identity per
   work bin; Crooks ⇒ Jarzynski (finite identity) `∑_γ P_F(γ) r^{W_F(γ)} = r^{ΔF}`; and
   the resulting second-law inequality `⟨W⟩ ≥ ΔF` at positive temperature (`u < v`).
5. Concrete witnesses: a 2-level bit-flip protocol and a 3-state quench with `ΔF = 1`.

Scope: the Crooks and Jarzynski statements are finite identities for a protocol whose
microscopic-reversibility relation is a hypothesis; trajectories, work values and
probabilities are finite and rational.
-/

namespace DiscreteMath.Thermo.BoltzmannSanovFluctuation

/-! ==========================================================================
    SECTION 0: EXACT NATURAL-NUMBER FACTORIALS, BINOMIALS, AND LIST SUMS
    ========================================================================== -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem fact_ne_zero (n : Nat) : fact n ≠ 0 :=
  Nat.ne_of_gt (fact_pos n)

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right : ∀ n : Nat, choose n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    simp [choose, choose_eq_zero_of_lt h1, choose_eq_zero_of_lt h2]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [choose, choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_mul_fact : ∀ (n k : Nat), k ≤ n →
    choose n k * (fact k * fact (n - k)) = fact n
  | 0, 0, _ => by simp [choose, fact]
  | 0, k + 1, h => by omega
  | n + 1, 0, _ => by simp [choose, fact]
  | n + 1, k + 1, h => by
    have hk : k ≤ n := Nat.le_of_succ_le_succ h
    cases Nat.eq_or_lt_of_le hk with
    | inl hEq =>
      subst hEq
      simp [choose_self, fact]
    | inr hLt =>
      have hk1 : k + 1 ≤ n := hLt
      have ih1 := choose_mul_fact n k hk
      have ih2 := choose_mul_fact n (k + 1) hk1
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hfact_sub : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        rw [hsub]; rfl
      have h1 : choose n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
        calc
          choose n k * (fact (k + 1) * fact (n - k))
              = (k + 1) * (choose n k * (fact k * fact (n - k))) := by
                simp only [fact]
                ac_rfl
          _ = (k + 1) * fact n := by rw [ih1]
      have h2 : choose n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
        calc
          choose n (k + 1) * (fact (k + 1) * fact (n - k))
              = (n - k) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
                rw [hfact_sub]
                ac_rfl
          _ = (n - k) * fact n := by rw [ih2]
      have hadd : (k + 1) + (n - k) = n + 1 := by omega
      calc
        choose (n + 1) (k + 1) * (fact (k + 1) * fact (n + 1 - (k + 1)))
            = (choose n k + choose n (k + 1)) * (fact (k + 1) * fact (n - k)) := by
              simp [choose]
        _ = choose n k * (fact (k + 1) * fact (n - k))
            + choose n (k + 1) * (fact (k + 1) * fact (n - k)) := Nat.add_mul _ _ _
        _ = (k + 1) * fact n + (n - k) * fact n := by rw [h1, h2]
        _ = ((k + 1) + (n - k)) * fact n := (Nat.add_mul _ _ _).symm
        _ = (n + 1) * fact n := by rw [hadd]
        _ = fact (n + 1) := rfl

theorem choose_pos (n k : Nat) (h : k ≤ n) : 0 < choose n k := by
  have hm := choose_mul_fact n k h
  have hp := fact_pos n
  rw [← hm] at hp
  exact Nat.pos_of_mul_pos_right hp

theorem choose_symm (n k : Nat) (h : k ≤ n) : choose n k = choose n (n - k) := by
  have h1 := choose_mul_fact n k h
  have h2 := choose_mul_fact n (n - k) (Nat.sub_le n k)
  have hsub : n - (n - k) = k := Nat.sub_sub_self h
  rw [hsub, Nat.mul_comm (fact (n - k)) (fact k)] at h2
  have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Nat.add_assoc]

theorem listProd_append (xs ys : List Nat) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp [listProd, ih, Nat.mul_assoc]

theorem listSum_map_mul_left (c : Nat) (xs : List α) (f : α → Nat) :
    listSum (xs.map (fun x => c * f x)) = c * listSum (xs.map f) := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Nat.mul_add]

theorem listSum_map_mul_right (c : Nat) (xs : List α) (f : α → Nat) :
    listSum (xs.map (fun x => f x * c)) = listSum (xs.map f) * c := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Nat.add_mul]

theorem listSum_map_add (xs : List α) (f g : α → Nat) :
    listSum (xs.map (fun x => f x + g x)) = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map, listSum, ih]
    omega

theorem listSum_map_congr {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x = g x) :
    listSum (xs.map f) = listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, listSum]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem listSum_map_le {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map, listSum]
    exact Nat.add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem listSum_map_const (xs : List α) (c : Nat) :
    listSum (xs.map (fun _ => c)) = xs.length * c := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Nat.succ_mul, Nat.add_comm]

theorem listSum_flatMap (xs : List α) (f : α → List β) (g : β → Nat) :
    listSum ((xs.flatMap f).map g) = listSum (xs.map (fun x => listSum ((f x).map g))) := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, listSum_append, List.map_cons, listSum, ih]

theorem le_listSum_of_mem {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ listSum xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [listSum]
    cases h with
    | head => exact Nat.le_add_right x (listSum ys)
    | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_add_left _ y)

theorem listSum_replicate (k m : Nat) : listSum (List.replicate k m) = k * m := by
  induction k with
  | zero => simp [List.replicate, listSum]
  | succ k ih =>
    simp [List.replicate, listSum, ih, Nat.succ_mul, Nat.add_comm]

/-- Sum of `f 0 + f 1 + ... + f n`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n + 1, f => sumRange n f + f (n + 1)

theorem sumRange_eq_listSum_range (n : Nat) (f : Nat → Nat) :
    sumRange n f = listSum ((List.range (n + 1)).map f) := by
  induction n with
  | zero => simp [sumRange, List.range, List.range.loop, listSum]
  | succ n ih =>
    rw [List.range_succ, List.map_append, listSum_append]
    simp [sumRange, ih, listSum]

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i ≤ n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl _)]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_mul_left (c n : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih, Nat.mul_add]

theorem sumRange_shift (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange] at ih ⊢
    rw [ih, Nat.add_assoc]

/-- Exact Binomial Theorem over `Nat`: `(a + b)^n = ∑_{k=0}^n C(n,k) a^k b^(n-k)`. -/
theorem binomial_theorem (a b : Nat) : ∀ n : Nat,
    sumRange n (fun k => choose n k * a ^ k * b ^ (n - k)) = (a + b) ^ n
  | 0 => by simp [sumRange, choose]
  | n + 1 => by
    have ih := binomial_theorem a b n
    have hsplit :
        sumRange (n + 1) (fun k => choose (n + 1) k * a ^ k * b ^ (n + 1 - k))
          = b ^ (n + 1)
            + sumRange n (fun k => choose n k * a ^ (k + 1) * b ^ (n - k))
            + sumRange n (fun k => choose n (k + 1) * a ^ (k + 1) * b ^ (n - k)) := by
      rw [sumRange_shift]
      have h0 : choose (n + 1) 0 * a ^ 0 * b ^ (n + 1 - 0) = b ^ (n + 1) := by
        simp [choose_zero_right]
      rw [h0]
      have hbody :
          sumRange n (fun k => choose (n + 1) (k + 1) * a ^ (k + 1) * b ^ (n + 1 - (k + 1)))
            = sumRange n (fun k => choose n k * a ^ (k + 1) * b ^ (n - k)
                                 + choose n (k + 1) * a ^ (k + 1) * b ^ (n - k)) := by
        apply sumRange_congr
        intro k _
        simp only [choose, Nat.add_sub_add_right]
        rw [Nat.add_mul, Nat.add_mul]
      rw [hbody, sumRange_add, Nat.add_assoc]
    have hpartA :
        sumRange n (fun k => choose n k * a ^ (k + 1) * b ^ (n - k))
          = a * (a + b) ^ n := by
      rw [← ih, ← sumRange_mul_left]
      apply sumRange_congr
      intro k _
      rw [Nat.pow_succ]
      ac_rfl
    have hpartB :
        b ^ (n + 1) + sumRange n (fun k => choose n (k + 1) * a ^ (k + 1) * b ^ (n - k))
          = b * (a + b) ^ n := by
      cases n with
      | zero =>
        simp [sumRange, choose, Nat.pow_succ, Nat.mul_comm]
      | succ m =>
        rw [← ih, ← sumRange_mul_left]
        have hlast : choose (m + 1) (m + 1 + 1) * a ^ (m + 1 + 1) * b ^ (m + 1 - (m + 1)) = 0 := by
          simp [choose_eq_zero_of_lt (Nat.lt_succ_self (m + 1))]
        have hsum_drop :
            sumRange (m + 1) (fun k => choose (m + 1) (k + 1) * a ^ (k + 1) * b ^ (m + 1 - k))
              = sumRange m (fun k => choose (m + 1) (k + 1) * a ^ (k + 1) * b ^ (m + 1 - k)) := by
          simp only [sumRange, hlast, Nat.add_zero]
        rw [hsum_drop]
        symm
        rw [sumRange_shift]
        have hzero : b * (choose (m + 1) 0 * a ^ 0 * b ^ (m + 1 - 0)) = b ^ (m + 1 + 1) := by
          simp [choose_zero_right, Nat.pow_succ, Nat.mul_comm]
        rw [hzero]
        congr 1
        apply sumRange_congr
        intro k hk
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        have hsub2 : m + 1 - (k + 1) = m - k := by omega
        have h1 : b ^ (m + 1 - k) = b ^ (m - k) * b := by rw [hsub, Nat.pow_succ]
        rw [h1, hsub2]
        ac_rfl
    calc
      sumRange (n + 1) (fun k => choose (n + 1) k * a ^ k * b ^ (n + 1 - k))
          = (b ^ (n + 1) + sumRange n (fun k => choose n (k + 1) * a ^ (k + 1) * b ^ (n - k)))
            + sumRange n (fun k => choose n k * a ^ (k + 1) * b ^ (n - k)) := by
              rw [hsplit]; omega
      _ = b * (a + b) ^ n + a * (a + b) ^ n := by rw [hpartB, hpartA]
      _ = (a + b) * (a + b) ^ n := by
            rw [Nat.add_comm (b * _), ← Nat.add_mul]
      _ = (a + b) ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem sum_choose_eq_two_pow (n : Nat) :
    sumRange n (fun k => choose n k) = 2 ^ n := by
  have h := binomial_theorem 1 1 n
  simpa using h

/-! ==========================================================================
    SECTION 1: EXACT BOLTZMANN MULTINOMIAL MICROSTATE COUNT W(n)
               & MULTIPLICATIVE COMPOSITION
    ========================================================================== -/

/-- Product of factorials `∏ n_i!` for a macrostate occupation vector `ns`. -/
def prodFact : List Nat → Nat
  | [] => 1
  | n :: ns => fact n * prodFact ns

theorem prodFact_pos : ∀ ns : List Nat, 0 < prodFact ns
  | [] => Nat.zero_lt_one
  | n :: ns => Nat.mul_pos (fact_pos n) (prodFact_pos ns)

theorem prodFact_append (xs ys : List Nat) :
    prodFact (xs ++ ys) = prodFact xs * prodFact ys := by
  induction xs with
  | nil => simp [prodFact]
  | cons x xs ih =>
    simp [prodFact, ih, Nat.mul_assoc]

theorem prodFact_replicate (k m : Nat) :
    prodFact (List.replicate k m) = (fact m) ^ k := by
  induction k with
  | zero => simp [List.replicate, prodFact]
  | succ k ih =>
    simp [List.replicate, prodFact, ih, Nat.pow_succ, Nat.mul_comm]

/-- Constructive exact Boltzmann microstate count `W(n_1, ..., n_k) = N! / ∏ n_i!`. -/
def multinomial : List Nat → Nat
  | [] => 1
  | n :: ns => choose (n + listSum ns) n * multinomial ns

/-- Fundamental exact integer identity: `W(ns) * ∏ n_i! = (∑ n_i)!`. -/
theorem multinomial_mul_prodFact : ∀ ns : List Nat,
    multinomial ns * prodFact ns = fact (listSum ns)
  | [] => by simp [multinomial, prodFact, listSum, fact]
  | n :: ns => by
    have ih := multinomial_mul_prodFact ns
    have hch := choose_mul_fact (n + listSum ns) n (Nat.le_add_right n (listSum ns))
    have hsub : n + listSum ns - n = listSum ns := Nat.add_sub_cancel_left n (listSum ns)
    rw [hsub] at hch
    calc
      multinomial (n :: ns) * prodFact (n :: ns)
          = choose (n + listSum ns) n * fact n * (multinomial ns * prodFact ns) := by
            simp only [multinomial, prodFact]
            ac_rfl
      _ = choose (n + listSum ns) n * (fact n * fact (listSum ns)) := by
            rw [ih]
            ac_rfl
      _ = fact (n + listSum ns) := hch
      _ = fact (listSum (n :: ns)) := rfl

/-- Constructive divisibility: `∏ n_i! ∣ (∑ n_i)!` with exact witness `W(ns)`. -/
theorem prodFact_dvd_fact_sum (ns : List Nat) : prodFact ns ∣ fact (listSum ns) :=
  ⟨multinomial ns, by rw [Nat.mul_comm, multinomial_mul_prodFact]⟩

/-- Every macrostate has strictly positive microstate count `W(ns) > 0`. -/
theorem multinomial_pos (ns : List Nat) : 0 < multinomial ns := by
  have hm := multinomial_mul_prodFact ns
  have hp := fact_pos (listSum ns)
  rw [← hm] at hp
  exact Nat.pos_of_mul_pos_right hp

/-- Exact division characterization: `W(ns) = N! / ∏ n_i!`. -/
theorem multinomial_eq_div (ns : List Nat) :
    multinomial ns = fact (listSum ns) / prodFact ns := by
  rw [← multinomial_mul_prodFact ns, Nat.mul_div_cancel _ (prodFact_pos ns)]

theorem multinomial_two (a b : Nat) : multinomial [a, b] = choose (a + b) a := by
  simp [multinomial, listSum, choose_self]

theorem multinomial_swap (a b : Nat) (rest : List Nat) :
    multinomial (a :: b :: rest) = multinomial (b :: a :: rest) := by
  have h1 := multinomial_mul_prodFact (a :: b :: rest)
  have h2 := multinomial_mul_prodFact (b :: a :: rest)
  have hsum : listSum (a :: b :: rest) = listSum (b :: a :: rest) := by
    simp only [listSum]; omega
  have hpf : prodFact (a :: b :: rest) = prodFact (b :: a :: rest) := by
    simp only [prodFact]; ac_rfl
  rw [hsum, hpf] at h1
  exact Nat.eq_of_mul_eq_mul_right (prodFact_pos _) (h1.trans h2.symm)

/-- Joint microstate count of two independent separated subsystems A and B.
    Boltzmann's `S = k_B ln W` merely turns this exact integer product into a sum. -/
def jointMicrostates (nsA nsB : List Nat) : Nat :=
  multinomial nsA * multinomial nsB

/-- Exact Gibbs-Boltzmann Partition-Removal Mixing Identity:
    Merging two boxes with total counts `N_A` and `N_B` multiplies the
    joint microstate count by the exact binomial mixing factor `C(N_A + N_B, N_A)`. -/
theorem boltzmann_mixing_identity (nsA nsB : List Nat) :
    multinomial (nsA ++ nsB)
      = choose (listSum nsA + listSum nsB) (listSum nsA)
        * (multinomial nsA * multinomial nsB) := by
  have hL := multinomial_mul_prodFact (nsA ++ nsB)
  have hA := multinomial_mul_prodFact nsA
  have hB := multinomial_mul_prodFact nsB
  have hch := choose_mul_fact (listSum nsA + listSum nsB) (listSum nsA)
                (Nat.le_add_right _ _)
  have hsub : listSum nsA + listSum nsB - listSum nsA = listSum nsB :=
    Nat.add_sub_cancel_left _ _
  rw [hsub] at hch
  have hEq :
      multinomial (nsA ++ nsB) * prodFact (nsA ++ nsB)
        = (choose (listSum nsA + listSum nsB) (listSum nsA)
            * (multinomial nsA * multinomial nsB))
          * prodFact (nsA ++ nsB) := by
    rw [hL, listSum_append, prodFact_append]
    calc
      fact (listSum nsA + listSum nsB)
          = choose (listSum nsA + listSum nsB) (listSum nsA)
              * (fact (listSum nsA) * fact (listSum nsB)) := hch.symm
      _ = choose (listSum nsA + listSum nsB) (listSum nsA)
              * ((multinomial nsA * prodFact nsA) * (multinomial nsB * prodFact nsB)) := by
            rw [← hA, ← hB]
      _ = choose (listSum nsA + listSum nsB) (listSum nsA)
              * (multinomial nsA * multinomial nsB)
              * (prodFact nsA * prodFact nsB) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right (prodFact_pos _) hEq

/-- Combinatorial Second Law of Partition Removal: removing a partition between
    two non-empty boxes strictly increases the microstate count. -/
theorem boltzmann_mixing_strict_increase (nsA nsB : List Nat)
    (hA : 0 < listSum nsA) (hB : 0 < listSum nsB) :
    jointMicrostates nsA nsB < multinomial (nsA ++ nsB) := by
  rw [boltzmann_mixing_identity, jointMicrostates]
  have hWpos : 0 < multinomial nsA * multinomial nsB :=
    Nat.mul_pos (multinomial_pos nsA) (multinomial_pos nsB)
  have hch_gt : 1 < choose (listSum nsA + listSum nsB) (listSum nsA) := by
    have hmul := choose_mul_fact (listSum nsA + listSum nsB) (listSum nsA)
                   (Nat.le_add_right _ _)
    have hsub : listSum nsA + listSum nsB - listSum nsA = listSum nsB :=
      Nat.add_sub_cancel_left _ _
    rw [hsub] at hmul
    have hfact_gt : fact (listSum nsA) * fact (listSum nsB)
                    < fact (listSum nsA + listSum nsB) := by
      generalize ha : listSum nsA = a at hA ⊢
      generalize hb : listSum nsB = b at hB ⊢
      cases b with
      | zero => omega
      | succ b' =>
        clear hb hB
        induction b' with
        | zero =>
          have h1 : 1 < a + 1 := by omega
          calc
            fact a * fact 1 = 1 * fact a := by simp [fact]
            _ < (a + 1) * fact a := Nat.mul_lt_mul_of_pos_right h1 (fact_pos a)
            _ = fact (a + 1) := rfl
        | succ m ih =>
          have hstep : (a + (m + 1) + 1) * (fact a * fact (m + 1))
                        < (a + (m + 1) + 1) * fact (a + (m + 1)) :=
            Nat.mul_lt_mul_of_pos_left ih (Nat.succ_pos _)
          have hle : (m + 2) * (fact a * fact (m + 1))
                      ≤ (a + (m + 1) + 1) * (fact a * fact (m + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
          calc
            fact a * fact (m + 2)
                = (m + 2) * (fact a * fact (m + 1)) := by
                  simp only [fact]; ac_rfl
            _ ≤ (a + (m + 1) + 1) * (fact a * fact (m + 1)) := hle
            _ < (a + (m + 1) + 1) * fact (a + (m + 1)) := hstep
            _ = fact (a + (m + 2)) := rfl
    rw [← hmul] at hfact_gt
    cases Nat.lt_or_ge 1 (choose (listSum nsA + listSum nsB) (listSum nsA)) with
    | inl hlt => exact hlt
    | inr hle1 =>
      have hle2 : choose (listSum nsA + listSum nsB) (listSum nsA)
                    * (fact (listSum nsA) * fact (listSum nsB))
                  ≤ 1 * (fact (listSum nsA) * fact (listSum nsB)) :=
        Nat.mul_le_mul_right _ hle1
      rw [Nat.one_mul] at hle2
      omega
  calc
    multinomial nsA * multinomial nsB
        = 1 * (multinomial nsA * multinomial nsB) := (Nat.one_mul _).symm
    _ < choose (listSum nsA + listSum nsB) (listSum nsA)
        * (multinomial nsA * multinomial nsB) :=
      Nat.mul_lt_mul_of_pos_right hch_gt hWpos

/-! ==========================================================================
    SECTION 2: EXACT MULTINOMIAL THEOREM & TWO-SIDED TYPE-CLASS BOUNDS
    ========================================================================== -/

/-- Exact product of powers `∏ q_i^{n_i}` over two parallel lists. -/
def prodPow : List Nat → List Nat → Nat
  | [], _ => 1
  | _, [] => 1
  | q :: qs, n :: ns => q ^ n * prodPow qs ns

theorem prodPow_replicate_one (k : Nat) (ns : List Nat) :
    prodPow (List.replicate k 1) ns = 1 := by
  induction k generalizing ns with
  | zero => simp [List.replicate, prodPow]
  | succ k ih =>
    cases ns with
    | nil => simp [List.replicate, prodPow]
    | cons n ns => simp [List.replicate, prodPow, ih]

/-- All weak compositions of `N` into `k` non-negative integer parts. -/
def compositions : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | k + 1, N =>
    (List.range (N + 1)).flatMap (fun a =>
      (compositions k (N - a)).map (fun rest => a :: rest))

theorem mem_compositions_iff : ∀ (k N : Nat) (ns : List Nat),
    ns ∈ compositions k N ↔ ns.length = k ∧ listSum ns = N
  | 0, 0, [] => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => List.Mem.head _⟩
  | 0, 0, _ :: _ =>
    ⟨fun h => (by cases h with | tail _ h' => cases h'),
     fun h => (by cases h.1)⟩
  | 0, N + 1, [] =>
    ⟨fun h => (by cases h),
     fun h => (by cases h.2)⟩
  | 0, N + 1, _ :: _ =>
    ⟨fun h => (by cases h),
     fun h => (by cases h.1)⟩
  | k + 1, N, [] =>
    ⟨fun h => (by
      rw [compositions, List.mem_flatMap] at h
      rcases h with ⟨_, _, h2⟩
      rw [List.mem_map] at h2
      rcases h2 with ⟨_, _, hEq⟩
      cases hEq),
     fun h => (by cases h.1)⟩
  | k + 1, N, a :: rest => by
    constructor
    · intro h
      rw [compositions, List.mem_flatMap] at h
      rcases h with ⟨a', ha', h2⟩
      rw [List.mem_map] at h2
      rcases h2 with ⟨ms, hms, hEq⟩
      cases hEq
      have ha_lt : a < N + 1 := List.mem_range.mp ha'
      have hsub := (mem_compositions_iff k (N - a) rest).mp hms
      refine ⟨congrArg Nat.succ hsub.1, ?_⟩
      change a + listSum rest = N
      rw [hsub.2]
      omega
    · rintro ⟨hlen, hsum⟩
      have hlen' : rest.length = k := Nat.succ.inj hlen
      change a + listSum rest = N at hsum
      have ha : a < N + 1 := by omega
      have hrest : listSum rest = N - a := by omega
      rw [compositions, List.mem_flatMap]
      refine ⟨a, List.mem_range.mpr ha, ?_⟩
      rw [List.mem_map]
      exact ⟨rest, (mem_compositions_iff k (N - a) rest).mpr ⟨hlen', hrest⟩, rfl⟩

theorem compositions_length_le_pow : ∀ (k N : Nat),
    (compositions k N).length ≤ (N + 1) ^ k
  | 0, 0 => by simp [compositions]
  | 0, N + 1 => by simp [compositions]
  | k + 1, N => by
    have hlen :
        (compositions (k + 1) N).length
          = listSum ((List.range (N + 1)).map (fun a => (compositions k (N - a)).length)) := by
      simp only [compositions]
      have hflat : ∀ (xs : List Nat) (f : Nat → List (List Nat)),
          (xs.flatMap f).length = listSum (xs.map (fun a => (f a).length)) := by
        intro xs f
        induction xs with
        | nil => simp [listSum]
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.map_cons, listSum, ih]
      rw [hflat]
      apply listSum_map_congr
      intro a _
      simp
    rw [hlen]
    have hbound :
        listSum ((List.range (N + 1)).map (fun a => (compositions k (N - a)).length))
          ≤ listSum ((List.range (N + 1)).map (fun _ => (N + 1) ^ k)) := by
      apply listSum_map_le
      intro a _
      exact Nat.le_trans (compositions_length_le_pow k (N - a))
        (Nat.pow_le_pow_left (by omega) k)
    rw [listSum_map_const, List.length_range] at hbound
    simpa [Nat.pow_succ, Nat.mul_comm] using hbound

/-- EXACT GENERAL MULTINOMIAL THEOREM OVER `Nat`:
    For EVERY dimension `k = qs.length`, EVERY `N : Nat`, and EVERY weight vector `qs`:
    `∑_{ns ∈ compositions k N} W(ns) * ∏ q_i^{n_i} = (∑ q_i)^N`. -/
theorem multinomial_theorem (qs : List Nat) : ∀ N : Nat,
    listSum ((compositions qs.length N).map (fun ns => multinomial ns * prodPow qs ns))
      = (listSum qs) ^ N := by
  induction qs with
  | nil =>
    intro N
    cases N with
    | zero => simp [compositions, multinomial, prodPow, listSum]
    | succ N => simp [compositions, listSum]
  | cons q rest ih =>
    intro N
    simp only [List.length, compositions, listSum_flatMap, List.map_map]
    have hcongr :
        listSum ((List.range (N + 1)).map (fun a =>
          listSum ((compositions rest.length (N - a)).map
            ((fun ns => multinomial ns * prodPow (q :: rest) ns) ∘ (fun ms => a :: ms)))))
        = listSum ((List.range (N + 1)).map (fun a =>
            choose N a * q ^ a * (listSum rest) ^ (N - a))) := by
      apply listSum_map_congr
      intro a ha
      have ha_le : a ≤ N := by
        simp only [List.mem_range] at ha
        omega
      have hterm :
          listSum ((compositions rest.length (N - a)).map
            ((fun ns => multinomial ns * prodPow (q :: rest) ns) ∘ (fun ms => a :: ms)))
          = listSum ((compositions rest.length (N - a)).map (fun ms =>
              (choose N a * q ^ a) * (multinomial ms * prodPow rest ms))) := by
        apply listSum_map_congr
        intro ms hms
        have hsum_ms : listSum ms = N - a :=
          ((mem_compositions_iff rest.length (N - a) ms).mp hms).2
        have ha_add : a + listSum ms = N := by omega
        simp only [Function.comp, multinomial, prodPow, ha_add]
        ac_rfl
      rw [hterm, listSum_map_mul_left, ih (N - a)]
    rw [hcongr, ← sumRange_eq_listSum_range, binomial_theorem q (listSum rest) N]
    rfl

/-- Exact Total Microstate Partition Identity:
    The sum of Boltzmann microstate counts `W(ns)` over ALL `k`-box macrostates
    of `N` particles equals `k^N`. -/
theorem sum_multinomial_eq_pow (k N : Nat) :
    listSum ((compositions k N).map multinomial) = k ^ N := by
  have h := multinomial_theorem (List.replicate k 1) N
  simp only [List.length_replicate, listSum_replicate, Nat.mul_one] at h
  have hcongr :
      listSum ((compositions k N).map (fun ns => multinomial ns * prodPow (List.replicate k 1) ns))
        = listSum ((compositions k N).map multinomial) := by
    apply listSum_map_congr
    intro ns _
    rw [prodPow_replicate_one, Nat.mul_one]
  rw [hcongr] at h
  exact h

/-- EXACT SINGLE TYPE-CLASS WEIGHT UPPER BOUND:
    For EVERY macrostate `ns` and EVERY integer reference distribution `qs` of the same length:
    `W(ns) * ∏ q_i^{n_i} ≤ (∑ q_i)^N`. -/
theorem type_class_weight_le_total (ns qs : List Nat) (hlen : ns.length = qs.length) :
    multinomial ns * prodPow qs ns ≤ (listSum qs) ^ (listSum ns) := by
  rw [← multinomial_theorem qs (listSum ns)]
  apply le_listSum_of_mem
  apply List.mem_map_of_mem
  exact (mem_compositions_iff qs.length (listSum ns) ns).mpr ⟨hlen, rfl⟩

/-- EXACT STIRLING-FREE ENTROPY BRIDGE (UPPER BOUND):
    Setting `qs := ns` in `type_class_weight_le_total` gives `W(ns) * ∏ n_i^{n_i} ≤ N^N`
    for every finite `N` and every `k`, without a Stirling approximation. -/
theorem exact_stirling_free_entropy_upper (ns : List Nat) :
    multinomial ns * prodPow ns ns ≤ (listSum ns) ^ (listSum ns) :=
  type_class_weight_le_total ns ns rfl

/-- Core elementary factorial-power lemma for the exact type-class lower bound:
    For ALL `n, m : Nat`, `n! * n^m ≤ m! * n^n`. -/
theorem fact_mul_pow_le : ∀ n m : Nat, fact n * n ^ m ≤ fact m * n ^ n := by
  intro n m
  cases Nat.le_total n m with
  | inl hle =>
    have hstep : ∀ d : Nat, fact n * n ^ d ≤ fact (n + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        calc
          fact n * n ^ (d + 1)
              = (fact n * n ^ d) * n := by rw [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ fact (n + d) * n := Nat.mul_le_mul_right n ih
          _ ≤ fact (n + d) * (n + d + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = fact (n + (d + 1)) := by rw [Nat.mul_comm]; rfl
    have hd := hstep (m - n)
    have hm : n + (m - n) = m := Nat.add_sub_of_le hle
    rw [hm] at hd
    calc
      fact n * n ^ m
          = (fact n * n ^ (m - n)) * n ^ n := by
            rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hle]
      _ ≤ fact m * n ^ n := Nat.mul_le_mul_right _ hd
  | inr hge =>
    have hstep : ∀ d : Nat, m + d ≤ n → fact (m + d) ≤ fact m * n ^ d := by
      intro d hmd
      induction d with
      | zero => simp
      | succ d ih =>
        have ih' := ih (by omega)
        calc
          fact (m + (d + 1))
              = (m + d + 1) * fact (m + d) := rfl
          _ ≤ n * fact (m + d) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ n * (fact m * n ^ d) := Nat.mul_le_mul_left n ih'
          _ = fact m * n ^ (d + 1) := by rw [Nat.pow_succ]; ac_rfl
    have hd := hstep (n - m) (by omega)
    have hn : m + (n - m) = n := Nat.add_sub_of_le hge
    rw [hn] at hd
    calc
      fact n * n ^ m
          ≤ (fact m * n ^ (n - m)) * n ^ m := Nat.mul_le_mul_right _ hd
      _ = fact m * n ^ n := by
            rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hge]

theorem prodFact_mul_prodPow_le : ∀ (ns ms : List Nat), ns.length = ms.length →
    prodFact ns * prodPow ns ms ≤ prodFact ms * prodPow ns ns
  | [], [], _ => Nat.le_refl 1
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | n :: ns, m :: ms, h => by
    have hlen : ns.length = ms.length := Nat.succ.inj h
    have ih := prodFact_mul_prodPow_le ns ms hlen
    have h1 := fact_mul_pow_le n m
    calc
      prodFact (n :: ns) * prodPow (n :: ns) (m :: ms)
          = (fact n * n ^ m) * (prodFact ns * prodPow ns ms) := by
            simp only [prodFact, prodPow]; ac_rfl
      _ ≤ (fact m * n ^ n) * (prodFact ms * prodPow ns ns) :=
            Nat.mul_le_mul h1 ih
      _ = prodFact (m :: ms) * prodPow (n :: ns) (n :: ns) := by
            simp only [prodFact, prodPow]; ac_rfl

/-- Maximum-likelihood type dominance: under empirical weights `ns`, the type `ns`
    itself maximizes `W(ms) * ∏ n_i^{m_i}` over ALL types `ms` of the same total `N`. -/
theorem empirical_type_maximizes_term (ns ms : List Nat)
    (hlen : ns.length = ms.length) (hsum : listSum ns = listSum ms) :
    multinomial ms * prodPow ns ms ≤ multinomial ns * prodPow ns ns := by
  have h1 := prodFact_mul_prodPow_le ns ms hlen
  have hWm := multinomial_mul_prodFact ms
  have hWn := multinomial_mul_prodFact ns
  have hmul :
      multinomial ms * prodPow ns ms * fact (listSum ns)
        ≤ multinomial ns * prodPow ns ns * fact (listSum ns) := by
    calc
      multinomial ms * prodPow ns ms * fact (listSum ns)
          = multinomial ms * prodPow ns ms * (multinomial ns * prodFact ns) := by
            rw [hWn]
      _ = (multinomial ns * multinomial ms) * (prodFact ns * prodPow ns ms) := by ac_rfl
      _ ≤ (multinomial ns * multinomial ms) * (prodFact ms * prodPow ns ns) :=
            Nat.mul_le_mul_left _ h1
      _ = multinomial ns * prodPow ns ns * (multinomial ms * prodFact ms) := by ac_rfl
      _ = multinomial ns * prodPow ns ns * fact (listSum ms) := by rw [hWm]
      _ = multinomial ns * prodPow ns ns * fact (listSum ns) := by rw [hsum]
  exact Nat.le_of_mul_le_mul_right hmul (fact_pos (listSum ns))

/-- EXACT STIRLING-FREE ENTROPY BRIDGE (LOWER BOUND WITH EXACT TYPE COUNT):
    `N^N ≤ |T_{k,N}| * W(ns) * ∏ n_i^{n_i}` for EVERY macrostate `ns`. -/
theorem exact_stirling_free_entropy_lower (ns : List Nat) :
    (listSum ns) ^ (listSum ns)
      ≤ (compositions ns.length (listSum ns)).length
        * (multinomial ns * prodPow ns ns) := by
  rw [← multinomial_theorem ns (listSum ns)]
  have hle :
      listSum ((compositions ns.length (listSum ns)).map
        (fun ms => multinomial ms * prodPow ns ms))
      ≤ listSum ((compositions ns.length (listSum ns)).map
        (fun _ => multinomial ns * prodPow ns ns)) := by
    apply listSum_map_le
    intro ms hms
    have hprop := (mem_compositions_iff ns.length (listSum ns) ms).mp hms
    exact empirical_type_maximizes_term ns ms hprop.1.symm hprop.2.symm
  rw [listSum_map_const] at hle
  exact hle

/-- EXACT TWO-SIDED FINITE TYPE-CLASS KL-RATE SANDWICH (METHOD OF TYPES):
    `N^N ≤ (N + 1)^k * (W(ns) * ∏ n_i^{n_i})` AND `W(ns) * ∏ n_i^{n_i} ≤ N^N`,
    AND for any reference distribution `qs`, exact KL-ratio upper AND lower bounds:
    `(W(ns) * ∏ q_i^{n_i}) * ∏ n_i^{n_i} ≤ N^N * ∏ q_i^{n_i}` (upper type-class KL-rate bound)
    and
    `N^N * ∏ q_i^{n_i} ≤ (N + 1)^k * (W(ns) * ∏ q_i^{n_i}) * ∏ n_i^{n_i}` (lower type-class KL-rate bound). -/
theorem type_class_prob_kl_sandwich (ns qs : List Nat) :
    ((multinomial ns * prodPow qs ns) * prodPow ns ns
      ≤ (listSum ns) ^ (listSum ns) * prodPow qs ns)
    ∧
    ((listSum ns) ^ (listSum ns) * prodPow qs ns
      ≤ (listSum ns + 1) ^ ns.length
        * ((multinomial ns * prodPow qs ns) * prodPow ns ns)) := by
  constructor
  · calc
      (multinomial ns * prodPow qs ns) * prodPow ns ns
          = (multinomial ns * prodPow ns ns) * prodPow qs ns := by ac_rfl
      _ ≤ (listSum ns) ^ (listSum ns) * prodPow qs ns :=
            Nat.mul_le_mul_right _ (exact_stirling_free_entropy_upper ns)
  · have hlow := exact_stirling_free_entropy_lower ns
    have hcard := compositions_length_le_pow ns.length (listSum ns)
    have h1 : (listSum ns) ^ (listSum ns)
              ≤ (listSum ns + 1) ^ ns.length * (multinomial ns * prodPow ns ns) :=
      Nat.le_trans hlow (Nat.mul_le_mul_right _ hcard)
    calc
      (listSum ns) ^ (listSum ns) * prodPow qs ns
          ≤ ((listSum ns + 1) ^ ns.length * (multinomial ns * prodPow ns ns))
            * prodPow qs ns := Nat.mul_le_mul_right _ h1
      _ = (listSum ns + 1) ^ ns.length
          * ((multinomial ns * prodPow qs ns) * prodPow ns ns) := by ac_rfl

theorem prodPow_self_pos : ∀ ns : List Nat, 0 < prodPow ns ns
  | [] => Nat.zero_lt_one
  | n :: ns => by
    simp only [prodPow]
    have h1 : 0 < n ^ n := by
      cases n with
      | zero => exact Nat.zero_lt_one
      | succ m => exact Nat.pow_pos (Nat.succ_pos m)
    exact Nat.mul_pos h1 (prodPow_self_pos ns)

/-- EXACT FINITE-SAMPLE SANOV TYPE-SET UPPER BOUND (ARBITRARY DECIDABLE SET OF TYPES `E`):
    For any decidable set of types `E = (compositions qs.length N).filter pred`
    and any cleared rational upper bound `A / B` such that every type `ns ∈ E`
    satisfies `N^N * (∏ q_i^{n_i}) * B ≤ A * ∏ n_i^{n_i}`:
    `(∑_{ns ∈ E} W(ns) * ∏ q_i^{n_i}) * B ≤ (N + 1)^k * A`. -/
theorem finite_sanov_type_set_upper (qs : List Nat) (N A B : Nat)
    (pred : List Nat → Bool)
    (hbound : ∀ ns ∈ (compositions qs.length N).filter pred,
      N ^ N * prodPow qs ns * B ≤ A * prodPow ns ns) :
    listSum (((compositions qs.length N).filter pred).map
      (fun ns => multinomial ns * prodPow qs ns)) * B
      ≤ (N + 1) ^ qs.length * A := by
  let E := (compositions qs.length N).filter pred
  have hterm : ∀ ns ∈ E, multinomial ns * prodPow qs ns * B ≤ A := by
    intro ns hns
    have hmem : ns ∈ compositions qs.length N := (List.mem_filter.mp hns).1
    have hsum : listSum ns = N := ((mem_compositions_iff qs.length N ns).mp hmem).2
    have hsand := (type_class_prob_kl_sandwich ns qs).1
    rw [hsum] at hsand
    have h1 : (multinomial ns * prodPow qs ns * B) * prodPow ns ns
              ≤ A * prodPow ns ns := by
      calc
        (multinomial ns * prodPow qs ns * B) * prodPow ns ns
            = ((multinomial ns * prodPow qs ns) * prodPow ns ns) * B := by ac_rfl
        _ ≤ (N ^ N * prodPow qs ns) * B := Nat.mul_le_mul_right B hsand
        _ ≤ A * prodPow ns ns := hbound ns hns
    exact Nat.le_of_mul_le_mul_right h1 (prodPow_self_pos ns)
  have hsum_le : listSum (E.map (fun ns => multinomial ns * prodPow qs ns * B))
                 ≤ E.length * A := by
    rw [← listSum_map_const E A]
    exact listSum_map_le hterm
  rw [listSum_map_mul_right] at hsum_le
  have hlen : E.length ≤ (N + 1) ^ qs.length :=
    Nat.le_trans (List.length_filter_le pred _) (compositions_length_le_pow qs.length N)
  exact Nat.le_trans hsum_le (Nat.mul_le_mul_right A hlen)

/-! ==========================================================================
    SECTION 3: EXACT EXPONENTIAL MACROSTATE DOMINANCE & EQUILIBRIUM MAXIMALITY
    ========================================================================== -/

/-- Rising product `∏_{j=1}^d (m + j)`. -/
def risingProd (m : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => risingProd m d * (m + d + 1)

/-- Falling product `∏_{j=1}^d (m - j + 1)`. -/
def fallingProd (m : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => fallingProd m d * (m - d)

theorem risingProd_mul_fact (m : Nat) : ∀ d : Nat,
    fact m * risingProd m d = fact (m + d)
  | 0 => by simp [risingProd]
  | d + 1 => by
    calc
      fact m * risingProd m (d + 1)
          = (fact m * risingProd m d) * (m + d + 1) := by
            simp only [risingProd]; ac_rfl
      _ = fact (m + d) * (m + d + 1) := by rw [risingProd_mul_fact m d]
      _ = fact (m + (d + 1)) := by rw [Nat.mul_comm]; rfl

theorem fallingProd_mul_fact (m : Nat) : ∀ d : Nat, d ≤ m →
    fact (m - d) * fallingProd m d = fact m
  | 0, _ => by simp [fallingProd]
  | d + 1, hd => by
    have hsub : m - d = (m - (d + 1)) + 1 := by omega
    calc
      fact (m - (d + 1)) * fallingProd m (d + 1)
          = ((m - d) * fact (m - (d + 1))) * fallingProd m d := by
            simp only [fallingProd]; ac_rfl
      _ = fact (m - d) * fallingProd m d := by
            rw [hsub]; rfl
      _ = fact m := fallingProd_mul_fact m d (by omega)

/-- Exact 2-Box Equilibrium-to-Biased Ratio Identity (cleared integers):
    `W(m, m) * ∏_{j=1}^d (m - j + 1) = W(m + d, m - d) * ∏_{j=1}^d (m + j)`. -/
theorem two_box_ratio_identity (m d : Nat) (hd : d ≤ m) :
    multinomial [m, m] * fallingProd m d
      = multinomial [m + d, m - d] * risingProd m d := by
  have hsum1 : listSum [m, m] = 2 * m := by simp [listSum]; omega
  have hsum2 : listSum [m + d, m - d] = 2 * m := by simp [listSum]; omega
  have hW1 := multinomial_mul_prodFact [m, m]
  have hW2 := multinomial_mul_prodFact [m + d, m - d]
  rw [hsum1] at hW1
  rw [hsum2] at hW2
  simp only [prodFact, Nat.mul_one] at hW1 hW2
  have hR := risingProd_mul_fact m d
  have hF := fallingProd_mul_fact m d hd
  have hpos : 0 < fact m * fact (m - d) := Nat.mul_pos (fact_pos m) (fact_pos (m - d))
  have hEq :
      (multinomial [m, m] * fallingProd m d) * (fact m * fact (m - d))
        = (multinomial [m + d, m - d] * risingProd m d) * (fact m * fact (m - d)) := by
    calc
      (multinomial [m, m] * fallingProd m d) * (fact m * fact (m - d))
          = multinomial [m, m] * (fact m * (fact (m - d) * fallingProd m d)) := by ac_rfl
      _ = multinomial [m, m] * (fact m * fact m) := by rw [hF]
      _ = fact (2 * m) := hW1
      _ = multinomial [m + d, m - d] * (fact (m + d) * fact (m - d)) := hW2.symm
      _ = multinomial [m + d, m - d] * ((fact m * risingProd m d) * fact (m - d)) := by rw [hR]
      _ = (multinomial [m + d, m - d] * risingProd m d) * (fact m * fact (m - d)) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hpos hEq

theorem risingProd_ge_pow (m : Nat) : ∀ d : Nat, (m + 1) ^ d ≤ risingProd m d
  | 0 => by simp [risingProd]
  | d + 1 => by
    simp only [risingProd, Nat.pow_succ]
    exact Nat.mul_le_mul (risingProd_ge_pow m d) (by omega)

theorem fallingProd_le_pow (m : Nat) : ∀ d : Nat, fallingProd m d ≤ m ^ d
  | 0 => by simp [fallingProd]
  | d + 1 => by
    simp only [fallingProd, Nat.pow_succ]
    exact Nat.mul_le_mul (fallingProd_le_pow m d) (by omega)

/-- Exact 2-Box Separation Bound:
    `W(m + d, m - d) * (m + 1)^d ≤ W(m, m) * m^d` for all `d ≤ m`. -/
theorem two_box_exponential_separation (m d : Nat) (hd : d ≤ m) :
    multinomial [m + d, m - d] * (m + 1) ^ d ≤ multinomial [m, m] * m ^ d := by
  calc
    multinomial [m + d, m - d] * (m + 1) ^ d
        ≤ multinomial [m + d, m - d] * risingProd m d :=
          Nat.mul_le_mul_left _ (risingProd_ge_pow m d)
    _ = multinomial [m, m] * fallingProd m d := (two_box_ratio_identity m d hd).symm
    _ ≤ multinomial [m, m] * m ^ d := Nat.mul_le_mul_left _ (fallingProd_le_pow m d)

/-- Exponential Macrostate Dominance for Fixed Fractional Bias:
    Splitting `d = 2 * r ≤ m` into the inner `r` steps (each ≥ 1) and outer `r` steps
    (each ≥ `(m + r) / (m - r)`), equilibrium dominates by AT LEAST `((m + r)/(m - r))^r`. -/
theorem two_box_true_exponential_dominance (m r : Nat) (hr : 2 * r ≤ m) :
    multinomial [m + 2 * r, m - 2 * r] * (m + r) ^ r
      ≤ multinomial [m, m] * (m - r) ^ r := by
  have haux : ∀ k : Nat, r + k ≤ m →
      fallingProd m (r + k) * (m + r) ^ k ≤ risingProd m (r + k) * (m - r) ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
      have hle : ∀ t : Nat, fallingProd m t ≤ risingProd m t := by
        intro t
        induction t with
        | zero => simp [fallingProd, risingProd]
        | succ t iht =>
          simp only [fallingProd, risingProd]
          exact Nat.mul_le_mul iht (by omega)
      exact hle r
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have h1 : m - (r + k) ≤ m - r := by omega
      have h2 : m + r ≤ m + (r + k) + 1 := by omega
      have hstep : (m - (r + k)) * (m + r) ≤ (m + (r + k) + 1) * (m - r) := by
        calc
          (m - (r + k)) * (m + r)
              ≤ (m - r) * (m + r) := Nat.mul_le_mul_right _ h1
          _ ≤ (m - r) * (m + (r + k) + 1) := Nat.mul_le_mul_left _ h2
          _ = (m + (r + k) + 1) * (m - r) := Nat.mul_comm _ _
      calc
        fallingProd m (r + (k + 1)) * (m + r) ^ (k + 1)
            = (fallingProd m (r + k) * (m + r) ^ k) * ((m - (r + k)) * (m + r)) := by
              rw [← Nat.add_assoc]; simp only [fallingProd, Nat.pow_succ]; ac_rfl
        _ ≤ (risingProd m (r + k) * (m - r) ^ k) * ((m + (r + k) + 1) * (m - r)) :=
              Nat.mul_le_mul ih' hstep
        _ = risingProd m (r + (k + 1)) * (m - r) ^ (k + 1) := by
              rw [← Nat.add_assoc]; simp only [risingProd, Nat.pow_succ]; ac_rfl
  have hmain := haux r (by omega)
  have h2r : r + r = 2 * r := by omega
  rw [h2r] at hmain
  have hrat := two_box_ratio_identity m (2 * r) hr
  have hRpos : 0 < risingProd m (2 * r) := by
    have hge := risingProd_ge_pow m (2 * r)
    exact Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos m)) hge
  have hmul :
      (multinomial [m + 2 * r, m - 2 * r] * (m + r) ^ r) * risingProd m (2 * r)
        ≤ (multinomial [m, m] * (m - r) ^ r) * risingProd m (2 * r) := by
    calc
      (multinomial [m + 2 * r, m - 2 * r] * (m + r) ^ r) * risingProd m (2 * r)
          = (multinomial [m + 2 * r, m - 2 * r] * risingProd m (2 * r)) * (m + r) ^ r := by ac_rfl
      _ = (multinomial [m, m] * fallingProd m (2 * r)) * (m + r) ^ r := by rw [hrat]
      _ = multinomial [m, m] * (fallingProd m (2 * r) * (m + r) ^ r) := by ac_rfl
      _ ≤ multinomial [m, m] * (risingProd m (2 * r) * (m - r) ^ r) :=
            Nat.mul_le_mul_left _ hmain
      _ = (multinomial [m, m] * (m - r) ^ r) * risingProd m (2 * r) := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hmul hRpos

/-- Explicit Fixed-Bias Exponential Irreversibility Corollary:
    In a 2-box gas of `N = 8 * r` particles, the 50/50 equilibrium macrostate
    `[4r, 4r]` outnumbers the 75/25 imbalanced macrostate `[6r, 2r]` by AT LEAST
    `(5/3)^r` (cleared integer form: `W(6r, 2r) * 5^r ≤ W(4r, 4r) * 3^r`). -/
theorem two_box_macroscopic_exponential_suppression (r : Nat) :
    multinomial [6 * r, 2 * r] * 5 ^ r ≤ multinomial [4 * r, 4 * r] * 3 ^ r := by
  cases r with
  | zero => simp [multinomial]
  | succ r' =>
    let r := r' + 1
    have hdom := two_box_true_exponential_dominance (4 * r) r (by omega)
    have h1 : 4 * r + 2 * r = 6 * r := by omega
    have h2 : 4 * r - 2 * r = 2 * r := by omega
    have h3 : 4 * r + r = 5 * r := by omega
    have h4 : 4 * r - r = 3 * r := by omega
    rw [h1, h2, h3, h4, Nat.mul_pow, Nat.mul_pow] at hdom
    have hpos : 0 < r ^ r := Nat.pow_pos (Nat.succ_pos r')
    have hdom' :
        (multinomial [6 * r, 2 * r] * 5 ^ r) * r ^ r
          ≤ (multinomial [4 * r, 4 * r] * 3 ^ r) * r ^ r := by
      simpa [Nat.mul_assoc] using hdom
    exact Nat.le_of_mul_le_mul_right hdom' hpos

/-- Helper for general `k`-box strict equilibrium maximality:
    For ALL `m, n : Nat`, `m! * (m + 1)^n ≤ n! * (m + 1)^m`, with STRICT `<` when `n < m`. -/
theorem fact_convex_bound (m n : Nat) :
    fact m * (m + 1) ^ n ≤ fact n * (m + 1) ^ m := by
  cases Nat.le_total m n with
  | inl hle =>
    have hstep : ∀ d : Nat, fact m * (m + 1) ^ d ≤ fact (m + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        calc
          fact m * (m + 1) ^ (d + 1)
              = (fact m * (m + 1) ^ d) * (m + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ fact (m + d) * (m + 1) := Nat.mul_le_mul_right _ ih
          _ ≤ fact (m + d) * (m + d + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = fact (m + (d + 1)) := by rw [Nat.mul_comm]; rfl
    have hd := hstep (n - m)
    rw [Nat.add_sub_of_le hle] at hd
    calc
      fact m * (m + 1) ^ n
          = (fact m * (m + 1) ^ (n - m)) * (m + 1) ^ m := by
            rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hle]
      _ ≤ fact n * (m + 1) ^ m := Nat.mul_le_mul_right _ hd
  | inr hge =>
    have hstep : ∀ d : Nat, n + d ≤ m → fact (n + d) ≤ fact n * (m + 1) ^ d := by
      intro d hnd
      induction d with
      | zero => simp
      | succ d ih =>
        have ih' := ih (by omega)
        calc
          fact (n + (d + 1))
              = (n + d + 1) * fact (n + d) := rfl
          _ ≤ (m + 1) * fact (n + d) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (m + 1) * (fact n * (m + 1) ^ d) := Nat.mul_le_mul_left _ ih'
          _ = fact n * (m + 1) ^ (d + 1) := by rw [Nat.pow_succ]; ac_rfl
    have hd := hstep (m - n) (by omega)
    rw [Nat.add_sub_of_le hge] at hd
    calc
      fact m * (m + 1) ^ n
          ≤ (fact n * (m + 1) ^ (m - n)) * (m + 1) ^ n := Nat.mul_le_mul_right _ hd
      _ = fact n * (m + 1) ^ m := by
            rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hge]

theorem fact_convex_bound_strict (m n : Nat) (hlt : n < m) :
    fact m * (m + 1) ^ n < fact n * (m + 1) ^ m := by
  have hstep : ∀ d : Nat, 0 < d → n + d ≤ m → fact (n + d) < fact n * (m + 1) ^ d := by
    intro d hd hnd
    cases d with
    | zero => exact False.elim (Nat.lt_irrefl 0 hd)
    | succ d' =>
      clear hd
      induction d' with
      | zero =>
        have hlt1 : n + 1 < m + 1 := by omega
        calc
          fact (n + 1) = (n + 1) * fact n := rfl
          _ < (m + 1) * fact n := Nat.mul_lt_mul_of_pos_right hlt1 (fact_pos n)
          _ = fact n * (m + 1) ^ 1 := by rw [Nat.pow_one, Nat.mul_comm]
      | succ d'' ih =>
        have ih' := ih (by omega)
        calc
          fact (n + (d'' + 2))
              = (n + d'' + 2) * fact (n + (d'' + 1)) := rfl
          _ ≤ (m + 1) * fact (n + (d'' + 1)) := Nat.mul_le_mul_right _ (by omega)
          _ < (m + 1) * (fact n * (m + 1) ^ (d'' + 1)) :=
                Nat.mul_lt_mul_of_pos_left ih' (Nat.succ_pos m)
          _ = fact n * (m + 1) ^ (d'' + 2) := by
                have hpow : (m + 1) ^ (d'' + 2) = (m + 1) ^ (d'' + 1) * (m + 1) :=
                  Nat.pow_succ (m + 1) (d'' + 1)
                rw [hpow]
                ac_rfl
  have hd := hstep (m - n) (by omega) (by omega)
  rw [Nat.add_sub_of_le (Nat.le_of_lt hlt)] at hd
  calc
    fact m * (m + 1) ^ n
        < (fact n * (m + 1) ^ (m - n)) * (m + 1) ^ n :=
          Nat.mul_lt_mul_of_pos_right hd (Nat.pow_pos (Nat.succ_pos m))
    _ = fact n * (m + 1) ^ m := by
          rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]

theorem prodFact_uniform_le (m : Nat) : ∀ ns : List Nat,
    (fact m) ^ ns.length * (m + 1) ^ (listSum ns)
      ≤ prodFact ns * (m + 1) ^ (ns.length * m)
  | [] => by simp [prodFact, listSum]
  | n :: ns => by
    have ih := prodFact_uniform_le m ns
    have h1 := fact_convex_bound m n
    have hmul := Nat.mul_le_mul h1 ih
    have hexp1 : n + listSum ns = listSum (n :: ns) := rfl
    have hexp2 : m + ns.length * m = (ns.length + 1) * m := by
      rw [Nat.succ_mul, Nat.add_comm]
    calc
      (fact m) ^ (n :: ns).length * (m + 1) ^ (listSum (n :: ns))
          = (fact m * (m + 1) ^ n) * ((fact m) ^ ns.length * (m + 1) ^ (listSum ns)) := by
            simp only [List.length, listSum, Nat.pow_succ, Nat.pow_add]
            ac_rfl
      _ ≤ (fact n * (m + 1) ^ m) * (prodFact ns * (m + 1) ^ (ns.length * m)) := hmul
      _ = prodFact (n :: ns) * (m + 1) ^ ((n :: ns).length * m) := by
            simp only [prodFact, List.length]
            rw [← hexp2, Nat.pow_add]
            ac_rfl

theorem prodFact_uniform_lt_of_exists_lt (m : Nat) : ∀ ns : List Nat,
    (∃ x ∈ ns, x < m) →
    (fact m) ^ ns.length * (m + 1) ^ (listSum ns)
      < prodFact ns * (m + 1) ^ (ns.length * m)
  | [], ⟨_, hmem, _⟩ => by cases hmem
  | n :: ns, ⟨x, hmem, hlt⟩ => by
    have hexp2 : m + ns.length * m = (ns.length + 1) * m := by
      rw [Nat.succ_mul, Nat.add_comm]
    cases hmem with
    | head =>
      have h1 := fact_convex_bound_strict m n hlt
      have ih := prodFact_uniform_le m ns
      have hpos : 0 < (fact m) ^ ns.length * (m + 1) ^ (listSum ns) :=
        Nat.mul_pos (Nat.pow_pos (fact_pos m)) (Nat.pow_pos (Nat.succ_pos m))
      have hmul :
          (fact m * (m + 1) ^ n) * ((fact m) ^ ns.length * (m + 1) ^ (listSum ns))
            < (fact n * (m + 1) ^ m) * (prodFact ns * (m + 1) ^ (ns.length * m)) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hpos)
          (Nat.mul_le_mul_left _ ih)
      calc
        (fact m) ^ (n :: ns).length * (m + 1) ^ (listSum (n :: ns))
            = (fact m * (m + 1) ^ n) * ((fact m) ^ ns.length * (m + 1) ^ (listSum ns)) := by
              simp only [List.length, listSum, Nat.pow_succ, Nat.pow_add]; ac_rfl
        _ < (fact n * (m + 1) ^ m) * (prodFact ns * (m + 1) ^ (ns.length * m)) := hmul
        _ = prodFact (n :: ns) * (m + 1) ^ ((n :: ns).length * m) := by
              simp only [prodFact, List.length]; rw [← hexp2, Nat.pow_add]; ac_rfl
    | tail _ hmem' =>
      have h1 := fact_convex_bound m n
      have ih := prodFact_uniform_lt_of_exists_lt m ns ⟨x, hmem', hlt⟩
      have hpos : 0 < fact n * (m + 1) ^ m :=
        Nat.mul_pos (fact_pos n) (Nat.pow_pos (Nat.succ_pos m))
      have hmul :
          (fact m * (m + 1) ^ n) * ((fact m) ^ ns.length * (m + 1) ^ (listSum ns))
            < (fact n * (m + 1) ^ m) * (prodFact ns * (m + 1) ^ (ns.length * m)) :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h1)
          (Nat.mul_lt_mul_of_pos_left ih hpos)
      calc
        (fact m) ^ (n :: ns).length * (m + 1) ^ (listSum (n :: ns))
            = (fact m * (m + 1) ^ n) * ((fact m) ^ ns.length * (m + 1) ^ (listSum ns)) := by
              simp only [List.length, listSum, Nat.pow_succ, Nat.pow_add]; ac_rfl
        _ < (fact n * (m + 1) ^ m) * (prodFact ns * (m + 1) ^ (ns.length * m)) := hmul
        _ = prodFact (n :: ns) * (m + 1) ^ ((n :: ns).length * m) := by
              simp only [prodFact, List.length]; rw [← hexp2, Nat.pow_add]; ac_rfl

theorem exists_lt_of_ne_replicate (k m : Nat) : ∀ ns : List Nat,
    ns.length = k → listSum ns = k * m → ns ≠ List.replicate k m → ∃ x ∈ ns, x < m := by
  induction k with
  | zero =>
    intro ns hlen _ hne
    cases ns with
    | nil => exact absurd rfl hne
    | cons _ _ => cases hlen
  | succ k ih =>
    intro ns hlen hsum hne
    cases ns with
    | nil => cases hlen
    | cons n rest =>
      have hlen' : rest.length = k := Nat.succ.inj hlen
      change n + listSum rest = (k + 1) * m at hsum
      cases Nat.lt_or_ge n m with
      | inl hlt => exact ⟨n, List.Mem.head _, hlt⟩
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq =>
          have hsum' : listSum rest = k * m := by
            rw [Nat.succ_mul] at hsum; omega
          have hne' : rest ≠ List.replicate k m := by
            intro hreq
            apply hne
            rw [List.replicate_succ, ← heq, ← hreq]
          rcases ih rest hlen' hsum' hne' with ⟨x, hmem, hlt⟩
          exact ⟨x, List.Mem.tail _ hmem, hlt⟩
        | inr hgt =>
          have hsum_lt : listSum rest < k * m := by
            rw [Nat.succ_mul] at hsum; omega
          have haux : ∀ (xs : List Nat), listSum xs < xs.length * m → ∃ x ∈ xs, x < m := by
            intro xs
            induction xs with
            | nil =>
              intro h
              change 0 < 0 * m at h
              rw [Nat.zero_mul] at h
              exact False.elim (Nat.not_lt_zero 0 h)
            | cons y ys ihy =>
              intro h
              change y + listSum ys < (ys.length + 1) * m at h
              rw [Nat.succ_mul] at h
              cases Nat.lt_or_ge y m with
              | inl hlt => exact ⟨y, List.Mem.head _, hlt⟩
              | inr hge' =>
                rcases ihy (by omega) with ⟨x, hm, hl⟩
                exact ⟨x, List.Mem.tail _ hm, hl⟩
          rw [← hlen'] at hsum_lt
          rcases haux rest hsum_lt with ⟨x, hmem, hlt⟩
          exact ⟨x, List.Mem.tail _ hmem, hlt⟩

/-- GENERAL `k`-BOX EQUILIBRIUM MAXIMALITY THEOREM:
    Among ALL `k`-box macrostates with total `N = k * m` particles,
    the uniform equilibrium macrostate `(m, m, ..., m)` maximizes `W(ns)`. -/
theorem k_box_uniform_maximizes_multinomial (k m : Nat) (ns : List Nat)
    (hlen : ns.length = k) (hsum : listSum ns = k * m) :
    multinomial ns ≤ multinomial (List.replicate k m) := by
  have hpf := prodFact_uniform_le m ns
  rw [hlen, hsum] at hpf
  have hpf' : (fact m) ^ k ≤ prodFact ns :=
    Nat.le_of_mul_le_mul_right hpf (Nat.pow_pos (Nat.succ_pos m))
  have hW1 := multinomial_mul_prodFact ns
  have hW2 := multinomial_mul_prodFact (List.replicate k m)
  rw [listSum_replicate, prodFact_replicate] at hW2
  rw [hsum] at hW1
  have hmul : multinomial ns * (fact m) ^ k ≤ multinomial (List.replicate k m) * (fact m) ^ k := by
    calc
      multinomial ns * (fact m) ^ k
          ≤ multinomial ns * prodFact ns := Nat.mul_le_mul_left _ hpf'
      _ = fact (k * m) := hW1
      _ = multinomial (List.replicate k m) * (fact m) ^ k := hW2.symm
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (fact_pos m))

/-- Constructive cancellation for strict multiplication inequality on `Nat`. -/
theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => hlt
  | Or.inr hge => False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right c hge) h)

/-- STRICT `k`-BOX EQUILIBRIUM MAXIMALITY THEOREM:
    Every non-uniform `k`-box macrostate has STRICTLY fewer microstates than equilibrium. -/
theorem k_box_uniform_strictly_maximizes_multinomial (k m : Nat) (ns : List Nat)
    (hlen : ns.length = k) (hsum : listSum ns = k * m)
    (hne : ns ≠ List.replicate k m) :
    multinomial ns < multinomial (List.replicate k m) := by
  have hex := exists_lt_of_ne_replicate k m ns hlen hsum hne
  have hpf := prodFact_uniform_lt_of_exists_lt m ns hex
  rw [hlen, hsum] at hpf
  have hpf' : (fact m) ^ k < prodFact ns :=
    nat_lt_of_mul_lt_mul_right hpf
  have hW1 := multinomial_mul_prodFact ns
  have hW2 := multinomial_mul_prodFact (List.replicate k m)
  rw [listSum_replicate, prodFact_replicate] at hW2
  rw [hsum] at hW1
  have hmul : multinomial ns * (fact m) ^ k < multinomial (List.replicate k m) * (fact m) ^ k := by
    calc
      multinomial ns * (fact m) ^ k
          < multinomial ns * prodFact ns :=
            Nat.mul_lt_mul_of_pos_left hpf' (multinomial_pos ns)
      _ = fact (k * m) := hW1
      _ = multinomial (List.replicate k m) * (fact m) ^ k := hW2.symm
  exact nat_lt_of_mul_lt_mul_right hmul

/-! ==========================================================================
    SECTION 4: EXACT RATIONAL ARITHMETIC, EXACT INTEGER WEIGHTED AM-GM,
               CROOKS ⇒ JARZYNSKI (FINITE IDENTITY), AND
               NON-EQUILIBRIUM SECOND LAW
    ========================================================================== -/

/-- Exact non-negative rational number `num / den` with `0 < den`. -/
structure QNN where
  num : Nat
  den : Nat
  hden : 0 < den

namespace QNN

def ofNat (n : Nat) : QNN := ⟨n, 1, Nat.zero_lt_one⟩

def zero : QNN := ofNat 0
def one : QNN := ofNat 1

def eq (a b : QNN) : Prop := a.num * b.den = b.num * a.den
def le (a b : QNN) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : QNN) : Prop := a.num * b.den < b.num * a.den

def add (a b : QNN) : QNN :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def mul (a b : QNN) : QNN :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def pow (a : QNN) : Nat → QNN
  | 0 => one
  | n + 1 => mul (pow a n) a

theorem eq_refl (a : QNN) : eq a a := rfl

theorem eq_symm {a b : QNN} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : QNN} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  unfold eq at h1 h2 ⊢
  have h : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc
      (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right b.hden h

theorem add_comm (a b : QNN) : eq (add a b) (add b a) := by
  simp only [eq, add]
  have h1 : a.num * b.den + b.num * a.den = b.num * a.den + a.num * b.den := Nat.add_comm _ _
  have h2 : a.den * b.den = b.den * a.den := Nat.mul_comm _ _
  rw [h1, h2]

theorem add_zero (a : QNN) : eq (add a zero) a := by
  simp [eq, add, zero, ofNat]

theorem zero_add (a : QNN) : eq (add zero a) a := by
  simp [eq, add, zero, ofNat]

theorem add_assoc (a b c : QNN) : eq (add (add a b) c) (add a (add b c)) := by
  simp only [eq, add]
  have h1 :
      (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)
        = a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    simp only [Nat.add_mul]
    have t1 : a.num * b.den * c.den = a.num * (b.den * c.den) := Nat.mul_assoc _ _ _
    have t2 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    have t3 : c.num * (a.den * b.den) = c.num * b.den * a.den := by ac_rfl
    rw [t1, t2, t3, Nat.add_assoc]
  rw [h1, Nat.mul_assoc a.den b.den c.den]

theorem add_congr {a1 a2 b1 b2 : QNN} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (add a1 b1) (add a2 b2) := by
  simp only [eq, add] at ha hb ⊢
  calc
    (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by
          rw [Nat.add_mul]; congr 1 <;> ac_rfl
    _ = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by
          rw [ha, hb]
    _ = (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by
          rw [Nat.add_mul]; congr 1 <;> ac_rfl

theorem mul_comm (a b : QNN) : eq (mul a b) (mul b a) := by
  simp only [eq, mul]; ac_rfl

theorem mul_one (a : QNN) : eq (mul a one) a := by
  simp [eq, mul, one, ofNat]

theorem one_mul (a : QNN) : eq (mul one a) a := by
  simp [eq, mul, one, ofNat]

theorem mul_zero (a : QNN) : eq (mul a zero) zero := by
  simp [eq, mul, zero, ofNat]

theorem mul_assoc (a b c : QNN) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  simp only [eq, mul]; ac_rfl

theorem mul_congr {a1 a2 b1 b2 : QNN} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (mul a1 b1) (mul a2 b2) := by
  simp only [eq, mul] at ha hb ⊢
  calc
    a1.num * b1.num * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.num * b2.den) := by ac_rfl
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (a1.den * b1.den) := by ac_rfl

theorem add_mul (a b c : QNN) : eq (mul (add a b) c) (add (mul a c) (mul b c)) := by
  simp only [eq, add, mul]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  congr 1 <;> ac_rfl

theorem le_of_eq {a b : QNN} (h : eq a b) : le a b := Nat.le_of_eq h

theorem le_trans {a b c : QNN} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at h1 h2 ⊢
  have h : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    calc
      (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h b.hden

theorem pow_num_den (a : QNN) : ∀ n : Nat,
    (pow a n).num = a.num ^ n ∧ (pow a n).den = a.den ^ n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    have ih := pow_num_den a n
    exact ⟨by simp [pow, mul, ih.1, Nat.pow_succ], by simp [pow, mul, ih.2, Nat.pow_succ]⟩

theorem pow_congr {a b : QNN} (h : eq a b) : ∀ n : Nat, eq (pow a n) (pow b n)
  | 0 => eq_refl one
  | n + 1 => mul_congr (pow_congr h n) h

/-- Exact rational sum over a list. -/
def sum : List QNN → QNN
  | [] => zero
  | x :: xs => add x (sum xs)

theorem sum_append (xs ys : List QNN) : eq (sum (xs ++ ys)) (add (sum xs) (sum ys)) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, sum]
    exact eq_symm (zero_add (sum ys))
  | cons x xs ih =>
    simp only [List.cons_append, sum]
    exact eq_trans (add_congr (eq_refl x) ih) (eq_symm (add_assoc x (sum xs) (sum ys)))

theorem sum_perm {xs ys : List QNN} (hp : xs.Perm ys) : eq (sum xs) (sum ys) := by
  induction hp with
  | nil => exact eq_refl zero
  | cons x _ ih => exact add_congr (eq_refl x) ih
  | swap x y l =>
    simp only [sum]
    exact eq_trans (eq_symm (add_assoc y x (sum l)))
      (eq_trans (add_congr (add_comm y x) (eq_refl _)) (add_assoc x y (sum l)))
  | trans _ _ ih1 ih2 => exact eq_trans ih1 ih2

theorem sum_map_congr {xs : List α} {f g : α → QNN} (h : ∀ x ∈ xs, eq (f x) (g x)) :
    eq (sum (xs.map f)) (sum (xs.map g)) := by
  induction xs with
  | nil => exact eq_refl zero
  | cons x xs ih =>
    simp only [List.map, sum]
    exact add_congr (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem sum_map_mul_right (xs : List α) (f : α → QNN) (c : QNN) :
    eq (sum (xs.map (fun x => mul (f x) c))) (mul (sum (xs.map f)) c) := by
  induction xs with
  | nil =>
    simp only [List.map, sum]
    exact eq_symm (eq_trans (mul_comm zero c) (mul_zero c))
  | cons x xs ih =>
    simp only [List.map, sum]
    exact eq_trans (add_congr (eq_refl _) ih) (eq_symm (add_mul _ _ c))

/-- Exact integer power `r^z` for `r = u / v ∈ Q_{>0}` and `z : Int`.
    Exact positive denominator for every `z ∈ Z`. -/
def zpow (u v : Nat) (hu : 0 < u) (hv : 0 < v) : Int → QNN
  | Int.ofNat n => ⟨u ^ n, v ^ n, Nat.pow_pos hv⟩
  | Int.negSucc n => ⟨v ^ (n + 1), u ^ (n + 1), Nat.pow_pos hu⟩

theorem zpow_zero (u v : Nat) (hu : 0 < u) (hv : 0 < v) :
    eq (zpow u v hu hv 0) one := by
  simp [eq, zpow, one, ofNat]

theorem zpow_add (u v : Nat) (hu : 0 < u) (hv : 0 < v) (a b : Int) :
    eq (zpow u v hu hv (a + b)) (mul (zpow u v hu hv a) (zpow u v hu hv b)) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show u ^ (m + n) * (v ^ m * v ^ n) = (u ^ m * u ^ n) * v ^ (m + n)
      rw [Nat.pow_add, Nat.pow_add]
    | negSucc n =>
      cases Nat.le_total (n + 1) m with
      | inl hle =>
        have hEq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [hEq]
        show u ^ (m - (n + 1)) * (v ^ m * u ^ (n + 1))
             = (u ^ m * v ^ (n + 1)) * v ^ (m - (n + 1))
        calc
          u ^ (m - (n + 1)) * (v ^ m * u ^ (n + 1))
              = (u ^ (m - (n + 1)) * u ^ (n + 1)) * v ^ m := by ac_rfl
          _ = u ^ m * v ^ m := by rw [← Nat.pow_add, Nat.sub_add_cancel hle]
          _ = u ^ m * (v ^ (n + 1) * v ^ (m - (n + 1))) := by
                rw [← Nat.pow_add, Nat.add_comm (n + 1), Nat.sub_add_cancel hle]
          _ = (u ^ m * v ^ (n + 1)) * v ^ (m - (n + 1)) := by ac_rfl
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl hEqNat =>
          have hEq : Int.ofNat m + Int.negSucc n = Int.ofNat 0 := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [hEq, hEqNat]
          show 1 * (v ^ (n + 1) * u ^ (n + 1)) = (u ^ (n + 1) * v ^ (n + 1)) * 1
          ac_rfl
        | inr hlt =>
          have hEq : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [hEq]
          have hk : n - m + 1 = n + 1 - m := by omega
          show v ^ (n - m + 1) * (v ^ m * u ^ (n + 1))
               = (u ^ m * v ^ (n + 1)) * u ^ (n - m + 1)
          rw [hk]
          calc
            v ^ (n + 1 - m) * (v ^ m * u ^ (n + 1))
                = (v ^ (n + 1 - m) * v ^ m) * u ^ (n + 1) := by ac_rfl
            _ = v ^ (n + 1) * u ^ (n + 1) := by
                  rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
            _ = v ^ (n + 1) * (u ^ m * u ^ (n + 1 - m)) := by
                  rw [← Nat.pow_add, Nat.add_comm m, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
            _ = (u ^ m * v ^ (n + 1)) * u ^ (n + 1 - m) := by ac_rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases Nat.le_total (m + 1) n with
      | inl hle =>
        have hEq : Int.negSucc m + Int.ofNat n = Int.ofNat (n - (m + 1)) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [hEq]
        show u ^ (n - (m + 1)) * (u ^ (m + 1) * v ^ n)
             = (v ^ (m + 1) * u ^ n) * v ^ (n - (m + 1))
        calc
          u ^ (n - (m + 1)) * (u ^ (m + 1) * v ^ n)
              = (u ^ (n - (m + 1)) * u ^ (m + 1)) * v ^ n := by ac_rfl
          _ = u ^ n * v ^ n := by rw [← Nat.pow_add, Nat.sub_add_cancel hle]
          _ = u ^ n * (v ^ (m + 1) * v ^ (n - (m + 1))) := by
                rw [← Nat.pow_add, Nat.add_comm (m + 1), Nat.sub_add_cancel hle]
          _ = (v ^ (m + 1) * u ^ n) * v ^ (n - (m + 1)) := by ac_rfl
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl hEqNat =>
          have hEq : Int.negSucc m + Int.ofNat n = Int.ofNat 0 := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [hEq, hEqNat]
          show 1 * (u ^ (m + 1) * v ^ (m + 1)) = (v ^ (m + 1) * u ^ (m + 1)) * 1
          ac_rfl
        | inr hlt =>
          have hEq : Int.negSucc m + Int.ofNat n = Int.negSucc (m - n) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [hEq]
          have hk : m - n + 1 = m + 1 - n := by omega
          show v ^ (m - n + 1) * (u ^ (m + 1) * v ^ n)
               = (v ^ (m + 1) * u ^ n) * u ^ (m - n + 1)
          rw [hk]
          calc
            v ^ (m + 1 - n) * (u ^ (m + 1) * v ^ n)
                = (v ^ (m + 1 - n) * v ^ n) * u ^ (m + 1) := by ac_rfl
            _ = v ^ (m + 1) * u ^ (m + 1) := by
                  rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
            _ = v ^ (m + 1) * (u ^ n * u ^ (m + 1 - n)) := by
                  rw [← Nat.pow_add, Nat.add_comm n, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
            _ = (v ^ (m + 1) * u ^ n) * u ^ (m + 1 - n) := by ac_rfl
    | negSucc n =>
      have hEq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        simp only [Int.negSucc_eq]; omega
      rw [hEq]
      have hk : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      show v ^ (m + n + 1 + 1) * (u ^ (m + 1) * u ^ (n + 1))
           = (v ^ (m + 1) * v ^ (n + 1)) * u ^ (m + n + 1 + 1)
      rw [hk, Nat.pow_add v (m + 1) (n + 1), Nat.pow_add u (m + 1) (n + 1)]

theorem zpow_mul_nat (u v : Nat) (hu : 0 < u) (hv : 0 < v) (z : Int) : ∀ k : Nat,
    eq (pow (zpow u v hu hv z) k) (zpow u v hu hv (Int.ofNat k * z))
  | 0 => by
    have h0 : Int.ofNat 0 * z = 0 := Int.zero_mul z
    rw [h0]
    exact eq_symm (zpow_zero u v hu hv)
  | k + 1 => by
    have ih := zpow_mul_nat u v hu hv z k
    have hmul : Int.ofNat (k + 1) * z = Int.ofNat k * z + z := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    rw [hmul]
    exact eq_trans (mul_congr ih (eq_refl _)) (eq_symm (zpow_add u v hu hv _ z))

/-- For positive temperature `0 < u < v` (i.e. `r = u/v < 1`), `r^a ≤ r^b` implies `b ≤ a`. -/
theorem int_le_of_zpow_le {u v : Nat} (hu : 0 < u) (hv : 0 < v) (huv : u < v)
    {a b : Int} (h : le (zpow u v hu hv a) (zpow u v hu hv b)) : b ≤ a := by
  if hle : b ≤ a then
    exact hle
  else
    have hlt : a < b := by omega
    have hpos_diff : ∃ d : Nat, b = a + Int.ofNat (d + 1) := by
      refine ⟨Int.toNat (b - a - 1), ?_⟩
      simp only [Int.ofNat_eq_natCast]
      omega
    rcases hpos_diff with ⟨d, hEq⟩
    rw [hEq] at h
    have hadd := zpow_add u v hu hv a (Int.ofNat (d + 1))
    have hle1 : le (zpow u v hu hv a) (mul (zpow u v hu hv a) (zpow u v hu hv (Int.ofNat (d + 1)))) :=
      le_trans h (le_of_eq hadd)
    have hnum_pos : 0 < (zpow u v hu hv a).num := by
      cases a with
      | ofNat m => exact Nat.pow_pos hu
      | negSucc m => exact Nat.pow_pos hv
    have hden_pos : 0 < (zpow u v hu hv a).den := (zpow u v hu hv a).hden
    have hlt_pow : u ^ (d + 1) < v ^ (d + 1) := Nat.pow_lt_pow_left huv (Nat.succ_ne_zero d)
    have hstrict :
        (zpow u v hu hv a).num * u ^ (d + 1) * (zpow u v hu hv a).den
          < (zpow u v hu hv a).num * ((zpow u v hu hv a).den * v ^ (d + 1)) := by
      have hp := Nat.mul_pos hnum_pos hden_pos
      have h1 := Nat.mul_lt_mul_of_pos_left hlt_pow hp
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    have hle2 :
        (zpow u v hu hv a).num * ((zpow u v hu hv a).den * v ^ (d + 1))
          ≤ (zpow u v hu hv a).num * u ^ (d + 1) * (zpow u v hu hv a).den := hle1
    omega

/-- Strict version: for `0 < u < v`, `r^a < r^b` implies `b < a`. -/
theorem int_lt_of_zpow_lt {u v : Nat} (hu : 0 < u) (hv : 0 < v) (huv : u < v)
    {a b : Int} (h : lt (zpow u v hu hv a) (zpow u v hu hv b)) : b < a := by
  have hle : b ≤ a := int_le_of_zpow_le hu hv huv (Nat.le_of_lt h)
  cases Int.lt_or_eq_of_le hle with
  | inl hlt => exact hlt
  | inr heq =>
    subst heq
    exact absurd h (Nat.lt_irrefl _)

end QNN

/-! Exact Integer AM-GM (5-line induction via `C^{m+1} + m A^{m+1} ≥ (m+1) C A^m`) -/

theorem pow_cross_le (A C m : Nat) :
    C ^ (m + 1) * A + C * A ^ (m + 1) ≤ C ^ (m + 2) + A ^ (m + 2) := by
  cases Nat.le_total A C with
  | inl hle =>
    have hp : A ^ (m + 1) ≤ C ^ (m + 1) := Nat.pow_le_pow_left hle (m + 1)
    have hmul : (C - A) * A ^ (m + 1) ≤ (C - A) * C ^ (m + 1) :=
      Nat.mul_le_mul_left (C - A) hp
    rw [Nat.sub_mul, Nat.sub_mul] at hmul
    have h1 : A * A ^ (m + 1) ≤ C * A ^ (m + 1) := Nat.mul_le_mul_right _ hle
    have h2 : A * C ^ (m + 1) ≤ C * C ^ (m + 1) := Nat.mul_le_mul_right _ hle
    have hC2 : C ^ (m + 2) = C * C ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hA2 : A ^ (m + 2) = A * A ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hcomm : C ^ (m + 1) * A = A * C ^ (m + 1) := Nat.mul_comm _ _
    rw [hC2, hA2, hcomm]
    omega
  | inr hge =>
    have hp : C ^ (m + 1) ≤ A ^ (m + 1) := Nat.pow_le_pow_left hge (m + 1)
    have hmul : (A - C) * C ^ (m + 1) ≤ (A - C) * A ^ (m + 1) :=
      Nat.mul_le_mul_left (A - C) hp
    rw [Nat.sub_mul, Nat.sub_mul] at hmul
    have h1 : C * C ^ (m + 1) ≤ A * C ^ (m + 1) := Nat.mul_le_mul_right _ hge
    have h2 : C * A ^ (m + 1) ≤ A * A ^ (m + 1) := Nat.mul_le_mul_right _ hge
    have hC2 : C ^ (m + 2) = C * C ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hA2 : A ^ (m + 2) = A * A ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hcomm : C ^ (m + 1) * A = A * C ^ (m + 1) := Nat.mul_comm _ _
    rw [hC2, hA2, hcomm]
    omega

theorem pow_cross_lt (A C m : Nat) (hne : A ≠ C) :
    C ^ (m + 1) * A + C * A ^ (m + 1) < C ^ (m + 2) + A ^ (m + 2) := by
  cases Nat.lt_or_gt_of_ne hne with
  | inl hlt =>
    have hp : A ^ (m + 1) < C ^ (m + 1) := Nat.pow_lt_pow_left hlt (Nat.succ_ne_zero m)
    have hpos : 0 < C - A := by omega
    have hmul : (C - A) * A ^ (m + 1) < (C - A) * C ^ (m + 1) :=
      Nat.mul_lt_mul_of_pos_left hp hpos
    rw [Nat.sub_mul, Nat.sub_mul] at hmul
    have h1 : A * A ^ (m + 1) ≤ C * A ^ (m + 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    have h2 : A * C ^ (m + 1) ≤ C * C ^ (m + 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    have hC2 : C ^ (m + 2) = C * C ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hA2 : A ^ (m + 2) = A * A ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hcomm : C ^ (m + 1) * A = A * C ^ (m + 1) := Nat.mul_comm _ _
    rw [hC2, hA2, hcomm]
    omega
  | inr hgt =>
    have hp : C ^ (m + 1) < A ^ (m + 1) := Nat.pow_lt_pow_left hgt (Nat.succ_ne_zero m)
    have hpos : 0 < A - C := by omega
    have hmul : (A - C) * C ^ (m + 1) < (A - C) * A ^ (m + 1) :=
      Nat.mul_lt_mul_of_pos_left hp hpos
    rw [Nat.sub_mul, Nat.sub_mul] at hmul
    have h1 : C * C ^ (m + 1) ≤ A * C ^ (m + 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hgt)
    have h2 : C * A ^ (m + 1) ≤ A * A ^ (m + 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hgt)
    have hC2 : C ^ (m + 2) = C * C ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hA2 : A ^ (m + 2) = A * A ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hcomm : C ^ (m + 1) * A = A * C ^ (m + 1) := Nat.mul_comm _ _
    rw [hC2, hA2, hcomm]
    omega

/-- Exact Integer Young / Bernoulli Inequality:
    `(m + 1) * C * A^m ≤ C^{m+1} + m * A^{m+1}` for all `A, C, m : Nat`. -/
theorem young_nat (A C : Nat) : ∀ m : Nat,
    (m + 1) * C * A ^ m ≤ C ^ (m + 1) + m * A ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := young_nat A C m
    have h1 : (m + 1) * C * A ^ (m + 1) ≤ C ^ (m + 1) * A + m * A ^ (m + 2) := by
      have hm := Nat.mul_le_mul_right A ih
      calc
        (m + 1) * C * A ^ (m + 1)
            = ((m + 1) * C * A ^ m) * A := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (C ^ (m + 1) + m * A ^ (m + 1)) * A := hm
        _ = C ^ (m + 1) * A + m * A ^ (m + 2) := by
              rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ]
    have h2 := pow_cross_le A C m
    calc
      (m + 2) * C * A ^ (m + 1)
          = (m + 1) * C * A ^ (m + 1) + C * A ^ (m + 1) := by
            rw [Nat.succ_mul, Nat.add_mul]
      _ ≤ (C ^ (m + 1) * A + m * A ^ (m + 2)) + C * A ^ (m + 1) :=
            Nat.add_le_add_right h1 _
      _ = (C ^ (m + 1) * A + C * A ^ (m + 1)) + m * A ^ (m + 2) := by omega
      _ ≤ (C ^ (m + 2) + A ^ (m + 2)) + m * A ^ (m + 2) :=
            Nat.add_le_add_right h2 _
      _ = C ^ (m + 2) + (m + 1) * A ^ (m + 2) := by
            rw [Nat.succ_mul, Nat.add_comm (m * _)]; omega

theorem young_nat_strict (A C m : Nat) (hm : 0 < m) (hne : A ≠ C) :
    (m + 1) * C * A ^ m < C ^ (m + 1) + m * A ^ (m + 1) := by
  cases m with
  | zero => omega
  | succ m' =>
    have ih := young_nat A C m'
    have h1 : (m' + 1) * C * A ^ (m' + 1) ≤ C ^ (m' + 1) * A + m' * A ^ (m' + 2) := by
      have hm' := Nat.mul_le_mul_right A ih
      calc
        (m' + 1) * C * A ^ (m' + 1)
            = ((m' + 1) * C * A ^ m') * A := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (C ^ (m' + 1) + m' * A ^ (m' + 1)) * A := hm'
        _ = C ^ (m' + 1) * A + m' * A ^ (m' + 2) := by
              rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ]
    have h2 := pow_cross_lt A C m' hne
    calc
      (m' + 2) * C * A ^ (m' + 1)
          = (m' + 1) * C * A ^ (m' + 1) + C * A ^ (m' + 1) := by
            rw [Nat.succ_mul, Nat.add_mul]
      _ ≤ (C ^ (m' + 1) * A + m' * A ^ (m' + 2)) + C * A ^ (m' + 1) :=
            Nat.add_le_add_right h1 _
      _ = (C ^ (m' + 1) * A + C * A ^ (m' + 1)) + m' * A ^ (m' + 2) := by omega
      _ < (C ^ (m' + 2) + A ^ (m' + 2)) + m' * A ^ (m' + 2) :=
            Nat.add_lt_add_right h2 _
      _ = C ^ (m' + 2) + (m' + 1) * A ^ (m' + 2) := by
            rw [Nat.succ_mul, Nat.add_comm (m' * _)]; omega

/-- Exact 2-variable AM-GM inductive step:
    `(n + 1)^(n + 1) * y * S^n ≤ n^n * (S + y)^(n + 1)` for all `n ≥ 1`, `S, y : Nat`. -/
theorem am_gm_step_nat (n S y : Nat) (hn : 0 < n) :
    (n + 1) ^ (n + 1) * y * S ^ n ≤ n ^ n * (S + y) ^ (n + 1) := by
  have hy := young_nat ((n + 1) * S) (n * (S + y)) n
  have hLHS :
      (n + 1) * (n * (S + y)) * ((n + 1) * S) ^ n
        = n * ((n + 1) ^ (n + 1) * y * S ^ n) + n * ((n + 1) * S) ^ (n + 1) := by
    calc
      (n + 1) * (n * (S + y)) * ((n + 1) * S) ^ n
          = n * ((n + 1) * (S + y) * ((n + 1) ^ n * S ^ n)) := by
            rw [Nat.mul_pow]; ac_rfl
      _ = n * ((n + 1) * S * ((n + 1) ^ n * S ^ n)
               + (n + 1) * y * ((n + 1) ^ n * S ^ n)) := by
            rw [Nat.mul_add, Nat.add_mul]
      _ = n * ((n + 1) * y * ((n + 1) ^ n * S ^ n))
          + n * ((n + 1) * S * ((n + 1) ^ n * S ^ n)) := by
            rw [Nat.mul_add, Nat.add_comm]
      _ = n * ((n + 1) ^ (n + 1) * y * S ^ n) + n * ((n + 1) * S) ^ (n + 1) := by
            congr 1
            · rw [Nat.pow_succ]; ac_rfl
            · rw [Nat.mul_pow, Nat.pow_succ, Nat.pow_succ]; ac_rfl
  rw [hLHS] at hy
  have hsub : n * ((n + 1) ^ (n + 1) * y * S ^ n) ≤ (n * (S + y)) ^ (n + 1) := by omega
  have hpow : (n * (S + y)) ^ (n + 1) = n * (n ^ n * (S + y) ^ (n + 1)) := by
    rw [Nat.mul_pow, Nat.pow_succ]; ac_rfl
  rw [hpow] at hsub
  exact Nat.le_of_mul_le_mul_left hsub hn

/-- Exact Integer AM-GM Inequality:
    For EVERY list `xs : List Nat`:
    `xs.length ^ xs.length * ∏ xs ≤ (∑ xs) ^ xs.length`. -/
theorem am_gm_nat : ∀ xs : List Nat,
    xs.length ^ xs.length * listProd xs ≤ (listSum xs) ^ xs.length
  | [] => by simp [listProd, listSum]
  | [x] => by simp [listProd, listSum]
  | x :: y :: rest => by
    let tail := y :: rest
    have hlen : 0 < tail.length := Nat.succ_pos rest.length
    have ih := am_gm_nat tail
    have hstep := am_gm_step_nat tail.length (listSum tail) x hlen
    have hpos : 0 < tail.length ^ tail.length := Nat.pow_pos hlen
    have hmul :
        tail.length ^ tail.length * ((tail.length + 1) ^ (tail.length + 1) * (x * listProd tail))
          ≤ tail.length ^ tail.length * (x + listSum tail) ^ (tail.length + 1) := by
      calc
        tail.length ^ tail.length * ((tail.length + 1) ^ (tail.length + 1) * (x * listProd tail))
            = ((tail.length + 1) ^ (tail.length + 1) * x)
                * (tail.length ^ tail.length * listProd tail) := by ac_rfl
        _ ≤ ((tail.length + 1) ^ (tail.length + 1) * x) * (listSum tail) ^ tail.length :=
              Nat.mul_le_mul_left _ ih
        _ = (tail.length + 1) ^ (tail.length + 1) * x * (listSum tail) ^ tail.length := by
              rw [Nat.mul_assoc]
        _ ≤ tail.length ^ tail.length * (listSum tail + x) ^ (tail.length + 1) := hstep
        _ = tail.length ^ tail.length * (x + listSum tail) ^ (tail.length + 1) := by
              rw [Nat.add_comm]
    exact Nat.le_of_mul_le_mul_left hmul hpos

/-- Exact Integer Weighted AM-GM via replication:
    For integer weights `ws : List Nat` and values `vs : List Nat` with `D = ∑ ws`:
    `D^D * ∏ v_i^{w_i} ≤ (∑ w_i * v_i)^D`. -/
def repeatExpand : List (Nat × Nat) → List Nat
  | [] => []
  | (w, v) :: rest => List.replicate w v ++ repeatExpand rest

def weightedSum : List (Nat × Nat) → Nat
  | [] => 0
  | (w, v) :: rest => w * v + weightedSum rest

def weightedProd : List (Nat × Nat) → Nat
  | [] => 1
  | (w, v) :: rest => v ^ w * weightedProd rest

def weightTotal : List (Nat × Nat) → Nat
  | [] => 0
  | (w, _) :: rest => w + weightTotal rest

theorem repeatExpand_length : ∀ ps : List (Nat × Nat),
    (repeatExpand ps).length = weightTotal ps
  | [] => rfl
  | (w, v) :: rest => by
    simp [repeatExpand, weightTotal, List.length_append, List.length_replicate,
          repeatExpand_length rest]

theorem repeatExpand_sum : ∀ ps : List (Nat × Nat),
    listSum (repeatExpand ps) = weightedSum ps
  | [] => rfl
  | (w, v) :: rest => by
    simp [repeatExpand, weightedSum, listSum_append, listSum_replicate,
          repeatExpand_sum rest]

theorem listProd_replicate (w v : Nat) : listProd (List.replicate w v) = v ^ w := by
  induction w with
  | zero => simp [List.replicate, listProd]
  | succ w ih => simp [List.replicate, listProd, ih, Nat.pow_succ, Nat.mul_comm]

theorem repeatExpand_prod : ∀ ps : List (Nat × Nat),
    listProd (repeatExpand ps) = weightedProd ps
  | [] => rfl
  | (w, v) :: rest => by
    simp [repeatExpand, weightedProd, listProd_append, listProd_replicate,
          repeatExpand_prod rest]

/-- EXACT INTEGER WEIGHTED AM-GM THEOREM:
    For any list of `(weight, value)` pairs with total weight `D = weightTotal ps`:
    `D^D * ∏ v_i^{w_i} ≤ (∑ w_i * v_i)^D`. -/
theorem exact_integer_weighted_am_gm (ps : List (Nat × Nat)) :
    (weightTotal ps) ^ (weightTotal ps) * weightedProd ps
      ≤ (weightedSum ps) ^ (weightTotal ps) := by
  have h := am_gm_nat (repeatExpand ps)
  rw [repeatExpand_length, repeatExpand_sum, repeatExpand_prod] at h
  exact h

/-! Crooks ⇒ Jarzynski (finite identity) over exact rationals -/

/-- Exact Bijection / Involution Permutation Lemma on `List.finRange n`:
    If `rev : Fin n → Fin n` is an involution (`rev (rev i) = i`), then
    `(List.finRange n).map rev` is a permutation of `List.finRange n`. -/
theorem nodup_map_involution {n : Nat} (rev : Fin n → Fin n)
    (hinv : ∀ i, rev (rev i) = i) (xs : List (Fin n)) (hnd : xs.Nodup) :
    (xs.map rev).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    have hxy : y = x := by
      have := congrArg rev heq
      rwa [hinv y, hinv x] at this
    subst hxy
    exact hnd.1 hy

/-- Constructive first-occurrence removal using `DecidableEq`. -/
def eraseDec {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseDec x ys

theorem perm_cons_eraseDec {α : Type} [DecidableEq α] {x : α} :
    ∀ {ys : List α}, x ∈ ys → ys.Perm (x :: eraseDec x ys)
  | [], h => by cases h
  | y :: ys, h => by
    simp only [eraseDec]
    if hyx : y = x then
      subst hyx
      simp only [ite_true]
      exact List.Perm.refl _
    else
      simp only [hyx, ite_false]
      cases h with
      | head => exact absurd rfl hyx
      | tail _ h' =>
        have ih := perm_cons_eraseDec h'
        exact List.Perm.trans (List.Perm.cons y ih) (List.Perm.swap x y (eraseDec x ys))

theorem mem_eraseDec_of_ne {α : Type} [DecidableEq α] {x a : α} (hne : a ≠ x) :
    ∀ {ys : List α}, a ∈ ys → a ∈ eraseDec x ys
  | [], h => by cases h
  | y :: ys, h => by
    simp only [eraseDec]
    if hyx : y = x then
      simp only [hyx, ite_true]
      cases h with
      | head => exact absurd hyx hne
      | tail _ h' => exact h'
    else
      simp only [hyx, ite_false]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail y (mem_eraseDec_of_ne hne h')

theorem mem_of_mem_eraseDec {α : Type} [DecidableEq α] {x a : α} :
    ∀ {ys : List α}, a ∈ eraseDec x ys → a ∈ ys
  | [], h => by cases h
  | y :: ys, h => by
    simp only [eraseDec] at h
    if hyx : y = x then
      simp only [hyx, ite_true] at h
      exact List.Mem.tail y h
    else
      simp only [hyx, ite_false] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail y (mem_of_mem_eraseDec h')

theorem perm_of_nodup_same_mem {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons y ys' =>
      have : y ∈ ([] : List α) := (hmem y).mpr (List.Mem.head _)
      cases this
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    have hx_in_ys : x ∈ ys := (hmem x).mp (List.Mem.head _)
    have hp_ys : ys.Perm (x :: eraseDec x ys) := perm_cons_eraseDec hx_in_ys
    have hnd_cons : (x :: eraseDec x ys).Nodup := hp_ys.nodup_iff.mp hy
    rw [List.nodup_cons] at hnd_cons
    have hmem' : ∀ a, a ∈ xs ↔ a ∈ eraseDec x ys := by
      intro a
      constructor
      · intro ha
        have hne : a ≠ x := fun h => hx.1 (h ▸ ha)
        have hay : a ∈ ys := (hmem a).mp (List.Mem.tail _ ha)
        exact mem_eraseDec_of_ne hne hay
      · intro ha
        have hne : a ≠ x := fun h => hnd_cons.1 (h ▸ ha)
        have hay : a ∈ ys := mem_of_mem_eraseDec ha
        have hax : a ∈ x :: xs := (hmem a).mpr hay
        cases hax with
        | head => exact absurd rfl hne
        | tail _ h => exact h
    exact List.Perm.trans (List.Perm.cons x (ih hx.2 hnd_cons.2 hmem')) hp_ys.symm

theorem finRange_map_involution_perm {n : Nat} (rev : Fin n → Fin n)
    (hinv : ∀ i, rev (rev i) = i) :
    ((List.finRange n).map rev).Perm (List.finRange n) := by
  apply perm_of_nodup_same_mem
  · exact nodup_map_involution rev hinv (List.finRange n) (List.nodup_finRange n)
  · exact List.nodup_finRange n
  · intro i
    constructor
    · intro _; exact List.mem_finRange i
    · intro _
      rw [List.mem_map]
      exact ⟨rev i, List.mem_finRange (rev i), hinv i⟩

theorem filter_map_involution_perm {n : Nat} (rev : Fin n → Fin n)
    (hinv : ∀ i, rev (rev i) = i) (p q : Fin n → Bool)
    (hpq : ∀ i, p i = q (rev i)) :
    (((List.finRange n).filter p).map rev).Perm ((List.finRange n).filter q) := by
  apply perm_of_nodup_same_mem
  · exact nodup_map_involution rev hinv _ ((List.nodup_finRange n).filter p)
  · exact (List.nodup_finRange n).filter q
  · intro j
    constructor
    · intro h
      rw [List.mem_map] at h
      rcases h with ⟨i, hi, heq⟩
      rw [List.mem_filter] at hi ⊢
      refine ⟨List.mem_finRange j, ?_⟩
      rw [← heq, ← hpq i]
      exact hi.2
    · intro h
      rw [List.mem_filter] at h
      rw [List.mem_map]
      refine ⟨rev j, ?_, hinv j⟩
      rw [List.mem_filter]
      refine ⟨List.mem_finRange (rev j), ?_⟩
      rw [hpq (rev j), hinv j]
      exact h.2

/-- A Finite Reversible Non-Equilibrium Protocol over Exact Rationals `QNN`
    with exact positive rational Boltzmann factor `r = u / v ∈ Q_{>0}` (`e^{-β}`),
    integer trajectory works `wF, wR : Fin n → Int`, exact free-energy change `dF : Int`,
    and exact time-reversal involution `rev : Fin n → Fin n`. -/
structure ReversibleProtocol (n : Nat) where
  u : Nat
  v : Nat
  hu : 0 < u
  hv : 0 < v
  dF : Int
  rev : Fin n → Fin n
  hinv : ∀ i, rev (rev i) = i
  wF : Fin n → Int
  wR : Fin n → Int
  hwork_rev : ∀ i, wR (rev i) = - wF i
  pF : Fin n → QNN
  pR : Fin n → QNN
  hpF_norm : QNN.eq (QNN.sum ((List.finRange n).map pF)) QNN.one
  hpR_norm : QNN.eq (QNN.sum ((List.finRange n).map pR)) QNN.one
  /-- Microscopic Reversibility (Crooks Detailed Balance, cleared denominators):
      `P_F(γ) * r^{W_F(γ)} = P_R(rev γ) * r^{ΔF}`. -/
  hmicro_rev : ∀ i : Fin n,
    QNN.eq (QNN.mul (pF i) (QNN.zpow u v hu hv (wF i)))
           (QNN.mul (pR (rev i)) (QNN.zpow u v hu hv dF))

/-- Forward work-bin probability `P_F(W_F = w)`. -/
def ReversibleProtocol.forwardWorkProb {n : Nat} (P : ReversibleProtocol n) (w : Int) : QNN :=
  QNN.sum (((List.finRange n).filter (fun i => decide (P.wF i = w))).map P.pF)

/-- Reverse work-bin probability `P_R(W_R = w)`. -/
def ReversibleProtocol.reverseWorkProb {n : Nat} (P : ReversibleProtocol n) (w : Int) : QNN :=
  QNN.sum (((List.finRange n).filter (fun i => decide (P.wR i = w))).map P.pR)

/-- Finite Crooks identity over exact rationals:
    For EVERY integer work bin `w : Int`:
    `P_F(W_F = w) * r^w = P_R(W_R = -w) * r^{ΔF}`
    (i.e. `P_F(w) / P_R(-w) = r^{-(w - ΔF)} = e^{β (w - ΔF)}`). -/
theorem exact_rational_crooks_theorem {n : Nat} (P : ReversibleProtocol n) (w : Int) :
    QNN.eq
      (QNN.mul (P.forwardWorkProb w) (QNN.zpow P.u P.v P.hu P.hv w))
      (QNN.mul (P.reverseWorkProb (-w)) (QNN.zpow P.u P.v P.hu P.hv P.dF)) := by
  unfold ReversibleProtocol.forwardWorkProb ReversibleProtocol.reverseWorkProb
  let Lf := (List.finRange n).filter (fun i => decide (P.wF i = w))
  let Lr := (List.finRange n).filter (fun j => decide (P.wR j = -w))
  have h1 : QNN.eq
      (QNN.mul (QNN.sum (Lf.map P.pF)) (QNN.zpow P.u P.v P.hu P.hv w))
      (QNN.sum (Lf.map (fun i => QNN.mul (P.pF i) (QNN.zpow P.u P.v P.hu P.hv w)))) :=
    QNN.eq_symm (QNN.sum_map_mul_right Lf P.pF _)
  have h2 : QNN.eq
      (QNN.sum (Lf.map (fun i => QNN.mul (P.pF i) (QNN.zpow P.u P.v P.hu P.hv w))))
      (QNN.sum (Lf.map (fun i => QNN.mul (P.pR (P.rev i)) (QNN.zpow P.u P.v P.hu P.hv P.dF)))) := by
    apply QNN.sum_map_congr
    intro i hi
    have hwi : P.wF i = w := by
      have hf := (List.mem_filter.mp hi).2
      exact of_decide_eq_true hf
    rw [← hwi]
    exact P.hmicro_rev i
  have h3 : QNN.eq
      (QNN.sum (Lf.map (fun i => QNN.mul (P.pR (P.rev i)) (QNN.zpow P.u P.v P.hu P.hv P.dF))))
      (QNN.mul (QNN.sum (Lf.map (fun i => P.pR (P.rev i)))) (QNN.zpow P.u P.v P.hu P.hv P.dF)) :=
    QNN.sum_map_mul_right Lf (fun i => P.pR (P.rev i)) _
  have hperm : (Lf.map P.rev).Perm Lr := by
    apply filter_map_involution_perm P.rev P.hinv
    intro i
    have hr := P.hwork_rev i
    cases h : decide (P.wF i = w) with
    | true =>
      have heq : P.wF i = w := of_decide_eq_true h
      have : P.wR (P.rev i) = -w := by omega
      simp [this]
    | false =>
      have hne : P.wF i ≠ w := of_decide_eq_false h
      have : P.wR (P.rev i) ≠ -w := by omega
      simp [this]
  have h4 : QNN.eq
      (QNN.sum (Lf.map (fun i => P.pR (P.rev i))))
      (QNN.sum (Lr.map P.pR)) := by
    have hmap : Lf.map (fun i => P.pR (P.rev i)) = (Lf.map P.rev).map P.pR := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact QNN.sum_perm (hperm.map P.pR)
  exact QNN.eq_trans h1
    (QNN.eq_trans h2
      (QNN.eq_trans h3 (QNN.mul_congr h4 (QNN.eq_refl _))))

/-- Crooks ⇒ Jarzynski (finite identity), from the microscopic-reversibility hypothesis:
    `∑_γ P_F(γ) * r^{W_F(γ)} = r^{ΔF}`. -/
theorem exact_rational_jarzynski_equality {n : Nat} (P : ReversibleProtocol n) :
    QNN.eq
      (QNN.sum ((List.finRange n).map (fun i =>
        QNN.mul (P.pF i) (QNN.zpow P.u P.v P.hu P.hv (P.wF i)))))
      (QNN.zpow P.u P.v P.hu P.hv P.dF) := by
  have h1 : QNN.eq
      (QNN.sum ((List.finRange n).map (fun i =>
        QNN.mul (P.pF i) (QNN.zpow P.u P.v P.hu P.hv (P.wF i)))))
      (QNN.sum ((List.finRange n).map (fun i =>
        QNN.mul (P.pR (P.rev i)) (QNN.zpow P.u P.v P.hu P.hv P.dF)))) := by
    apply QNN.sum_map_congr
    intro i _
    exact P.hmicro_rev i
  have h2 : QNN.eq
      (QNN.sum ((List.finRange n).map (fun i =>
        QNN.mul (P.pR (P.rev i)) (QNN.zpow P.u P.v P.hu P.hv P.dF))))
      (QNN.mul (QNN.sum ((List.finRange n).map (fun i => P.pR (P.rev i))))
               (QNN.zpow P.u P.v P.hu P.hv P.dF)) :=
    QNN.sum_map_mul_right _ (fun i => P.pR (P.rev i)) _
  have hperm := finRange_map_involution_perm P.rev P.hinv
  have h3 : QNN.eq
      (QNN.sum ((List.finRange n).map (fun i => P.pR (P.rev i))))
      (QNN.sum ((List.finRange n).map P.pR)) := by
    have hmap : (List.finRange n).map (fun i => P.pR (P.rev i))
                = ((List.finRange n).map P.rev).map P.pR := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact QNN.sum_perm (hperm.map P.pR)
  have h4 := QNN.eq_trans h3 P.hpR_norm
  exact QNN.eq_trans h1
    (QNN.eq_trans h2
      (QNN.eq_trans (QNN.mul_congr h4 (QNN.eq_refl _)) (QNN.one_mul _)))

/-! Exact Non-Equilibrium Second Law (Jarzynski -> Clausius `<W> >= dF`) via Integer AM-GM -/

/-- Exact rational AM-GM for integer-weighted `QNN` values with common denominator `D = ∑ w_i`:
    `∏ (q_i)^{w_i} ≤ ( (1/D) ∑ w_i * q_i )^D` (cleared integer form on `QNN`). -/
def qnnWeightedProd : List (Nat × QNN) → QNN
  | [] => QNN.one
  | (w, q) :: rest => QNN.mul (QNN.pow q w) (qnnWeightedProd rest)

def qnnWeightedSum : List (Nat × QNN) → QNN
  | [] => QNN.zero
  | (w, q) :: rest => QNN.add (QNN.mul (QNN.ofNat w) q) (qnnWeightedSum rest)

def qnnWeightTotal : List (Nat × QNN) → Nat
  | [] => 0
  | (w, _) :: rest => w + qnnWeightTotal rest

def qnnDenProd : List (Nat × QNN) → Nat
  | [] => 1
  | (_, q) :: rest => q.den * qnnDenProd rest

theorem qnnDenProd_pos : ∀ ps : List (Nat × QNN), 0 < qnnDenProd ps
  | [] => Nat.zero_lt_one
  | (_, q) :: rest => Nat.mul_pos q.hden (qnnDenProd_pos rest)

/-- Scaling a list of `QNN`s by the product of all denominators `M` yields exact naturals
    `v_i = q_i.num * (M / q_i.den)` satisfying `q_i = v_i / M`. -/
def scaleByDen (M : Nat) : List (Nat × QNN) → List (Nat × Nat)
  | [] => []
  | (w, q) :: rest => (w, q.num * (M / q.den)) :: scaleByDen M rest

theorem scaleByDen_weightTotal (M : Nat) : ∀ ps : List (Nat × QNN),
    weightTotal (scaleByDen M ps) = qnnWeightTotal ps
  | [] => rfl
  | (w, q) :: rest => by
    simp [scaleByDen, weightTotal, qnnWeightTotal, scaleByDen_weightTotal M rest]

theorem qnn_of_scaled_mul (M : Nat) (q : QNN) (hdvd : q.den ∣ M) :
    (q.num * (M / q.den)) * q.den = q.num * M := by
  calc
    (q.num * (M / q.den)) * q.den = q.num * ((M / q.den) * q.den) := Nat.mul_assoc _ _ _
    _ = q.num * M := by rw [Nat.div_mul_cancel hdvd]

theorem scaleByDen_sum_eq (M : Nat) (hM : 0 < M) : ∀ ps : List (Nat × QNN),
    (∀ p ∈ ps, p.2.den ∣ M) →
    QNN.eq (qnnWeightedSum ps) ⟨weightedSum (scaleByDen M ps), M, hM⟩
  | [], _ => by simp [qnnWeightedSum, scaleByDen, weightedSum, QNN.eq, QNN.zero, QNN.ofNat]
  | (w, q) :: rest, hdvd => by
    have hq_dvd : q.den ∣ M := hdvd (w, q) (List.Mem.head _)
    have ih := scaleByDen_sum_eq M hM rest (fun p hp => hdvd p (List.Mem.tail _ hp))
    have hterm : QNN.eq (QNN.mul (QNN.ofNat w) q) ⟨w * (q.num * (M / q.den)), M, hM⟩ := by
      simp only [QNN.eq, QNN.mul, QNN.ofNat, Nat.one_mul]
      calc
        w * q.num * M = w * (q.num * M) := Nat.mul_assoc _ _ _
        _ = w * ((q.num * (M / q.den)) * q.den) := by rw [qnn_of_scaled_mul M q hq_dvd]
        _ = w * (q.num * (M / q.den)) * q.den := (Nat.mul_assoc _ _ _).symm
    have hadd : QNN.eq
        (QNN.add ⟨w * (q.num * (M / q.den)), M, hM⟩ ⟨weightedSum (scaleByDen M rest), M, hM⟩)
        ⟨w * (q.num * (M / q.den)) + weightedSum (scaleByDen M rest), M, hM⟩ := by
      simp only [QNN.eq, QNN.add, Nat.add_mul]
      ac_rfl
    exact QNN.eq_trans (QNN.add_congr hterm ih) hadd

theorem scaleByDen_prod_eq (M : Nat) (hM : 0 < M) : ∀ ps : List (Nat × QNN),
    (∀ p ∈ ps, p.2.den ∣ M) →
    QNN.eq (qnnWeightedProd ps)
           ⟨weightedProd (scaleByDen M ps), M ^ (qnnWeightTotal ps), Nat.pow_pos hM⟩
  | [], _ => by simp [qnnWeightedProd, scaleByDen, weightedProd, qnnWeightTotal, QNN.eq, QNN.one, QNN.ofNat]
  | (w, q) :: rest, hdvd => by
    have hq_dvd : q.den ∣ M := hdvd (w, q) (List.Mem.head _)
    have ih := scaleByDen_prod_eq M hM rest (fun p hp => hdvd p (List.Mem.tail _ hp))
    have hpow_q : QNN.eq (QNN.pow q w) ⟨(q.num * (M / q.den)) ^ w, M ^ w, Nat.pow_pos hM⟩ := by
      have hnd := QNN.pow_num_den q w
      simp only [QNN.eq, hnd.1, hnd.2]
      calc
        q.num ^ w * M ^ w = (q.num * M) ^ w := (Nat.mul_pow _ _ _).symm
        _ = ((q.num * (M / q.den)) * q.den) ^ w := by rw [qnn_of_scaled_mul M q hq_dvd]
        _ = (q.num * (M / q.den)) ^ w * q.den ^ w := Nat.mul_pow _ _ _
    have hmul : QNN.eq
        (QNN.mul ⟨(q.num * (M / q.den)) ^ w, M ^ w, Nat.pow_pos hM⟩
                 ⟨weightedProd (scaleByDen M rest), M ^ (qnnWeightTotal rest), Nat.pow_pos hM⟩)
        ⟨(q.num * (M / q.den)) ^ w * weightedProd (scaleByDen M rest),
         M ^ (w + qnnWeightTotal rest), Nat.pow_pos hM⟩ := by
      simp only [QNN.eq, QNN.mul, Nat.pow_add]
    exact QNN.eq_trans (QNN.mul_congr hpow_q ih) hmul

theorem den_dvd_qnnDenProd : ∀ (ps : List (Nat × QNN)) (p : Nat × QNN),
    p ∈ ps → p.2.den ∣ qnnDenProd ps
  | [], _, h => by cases h
  | (w, q) :: rest, p, h => by
    simp only [qnnDenProd]
    cases h with
    | head => exact Nat.dvd_mul_right q.den (qnnDenProd rest)
    | tail _ h' => exact Nat.dvd_trans (den_dvd_qnnDenProd rest p h') (Nat.dvd_mul_left _ _)

/-- EXACT RATIONAL WEIGHTED AM-GM THEOREM ON `QNN`:
    For any list of `(weight w_i, rational q_i)` with total weight `D = ∑ w_i > 0`:
    `∏ q_i^{w_i} ≤ ( (∑ w_i * q_i) / D )^D`
    (equivalently `D^D * ∏ q_i^{w_i} ≤ (∑ w_i * q_i)^D`). -/
theorem exact_qnn_weighted_am_gm (ps : List (Nat × QNN)) (_hD : 0 < qnnWeightTotal ps) :
    QNN.le
      (QNN.mul (QNN.ofNat ((qnnWeightTotal ps) ^ (qnnWeightTotal ps))) (qnnWeightedProd ps))
      (QNN.pow (qnnWeightedSum ps) (qnnWeightTotal ps)) := by
  let M := qnnDenProd ps
  have hM : 0 < M := qnnDenProd_pos ps
  have hdvd : ∀ p ∈ ps, p.2.den ∣ M := den_dvd_qnnDenProd ps
  have hsum := scaleByDen_sum_eq M hM ps hdvd
  have hprod := scaleByDen_prod_eq M hM ps hdvd
  have hD_eq : weightTotal (scaleByDen M ps) = qnnWeightTotal ps :=
    scaleByDen_weightTotal M ps
  have hamgm := exact_integer_weighted_am_gm (scaleByDen M ps)
  rw [hD_eq] at hamgm
  let D := qnnWeightTotal ps
  have hL : QNN.eq
      (QNN.mul (QNN.ofNat (D ^ D)) (qnnWeightedProd ps))
      ⟨D ^ D * weightedProd (scaleByDen M ps), M ^ D, Nat.pow_pos hM⟩ := by
    have h1 := QNN.mul_congr (QNN.eq_refl (QNN.ofNat (D ^ D))) hprod
    refine QNN.eq_trans h1 ?_
    simp [D, QNN.eq, QNN.mul, QNN.ofNat]
  have hR : QNN.eq
      (QNN.pow (qnnWeightedSum ps) D)
      ⟨(weightedSum (scaleByDen M ps)) ^ D, M ^ D, Nat.pow_pos hM⟩ := by
    have h1 := QNN.pow_congr hsum D
    have hnd := QNN.pow_num_den ⟨weightedSum (scaleByDen M ps), M, hM⟩ D
    refine QNN.eq_trans h1 ?_
    simp only [QNN.eq, hnd.1, hnd.2]
  have hmid : QNN.le
      ⟨D ^ D * weightedProd (scaleByDen M ps), M ^ D, Nat.pow_pos hM⟩
      ⟨(weightedSum (scaleByDen M ps)) ^ D, M ^ D, Nat.pow_pos hM⟩ := by
    simp only [QNN.le]
    exact Nat.mul_le_mul_right (M ^ D) hamgm
  exact QNN.le_trans (QNN.le_of_eq hL) (QNN.le_trans hmid (QNN.le_of_eq (QNN.eq_symm hR)))

/-- Integer weighted work sum `∑ w_i * W_i`. -/
def intWeightedSum : List (Nat × Int) → Int
  | [] => 0
  | (w, z) :: rest => Int.ofNat w * z + intWeightedSum rest

theorem qnnWeightedProd_zpow (u v : Nat) (hu : 0 < u) (hv : 0 < v) :
    ∀ ps : List (Nat × Int),
    QNN.eq
      (qnnWeightedProd (ps.map (fun p => (p.1, QNN.zpow u v hu hv p.2))))
      (QNN.zpow u v hu hv (intWeightedSum ps))
  | [] => by
    simp only [List.map, qnnWeightedProd, intWeightedSum]
    exact QNN.eq_symm (QNN.zpow_zero u v hu hv)
  | (w, z) :: rest => by
    simp only [List.map, qnnWeightedProd, intWeightedSum]
    have ih := qnnWeightedProd_zpow u v hu hv rest
    have hpow := QNN.zpow_mul_nat u v hu hv z w
    exact QNN.eq_trans (QNN.mul_congr hpow ih) (QNN.eq_symm (QNN.zpow_add u v hu hv _ _))

/-- Non-equilibrium second law from the finite Jarzynski identity:
    Given ANY finite rational forward distribution `P_F(i) = w_i / D` (`∑ w_i = D > 0`)
    satisfying the finite Jarzynski identity
    `∑ (w_i / D) * r^{W_i} = r^{ΔF}` at positive temperature (`0 < u < v`, i.e., `r = u/v < 1`),
    the exact expected work satisfies Clausius's Non-Equilibrium Second Law:
    `D * ΔF ≤ ∑ w_i * W_i`  (i.e. `<W> ≥ ΔF`). -/
theorem exact_jarzynski_implies_second_law
    (u v : Nat) (hu : 0 < u) (hv : 0 < v) (huv : u < v)
    (dF : Int) (ps : List (Nat × Int))
    (hD : 0 < qnnWeightTotal (ps.map (fun p => (p.1, QNN.zpow u v hu hv p.2))))
    (hJarz :
      QNN.eq
        (qnnWeightedSum (ps.map (fun p => (p.1, QNN.zpow u v hu hv p.2))))
        (QNN.mul (QNN.ofNat (qnnWeightTotal (ps.map (fun p => (p.1, QNN.zpow u v hu hv p.2)))))
                 (QNN.zpow u v hu hv dF))) :
    Int.ofNat (qnnWeightTotal (ps.map (fun p => (p.1, QNN.zpow u v hu hv p.2)))) * dF
      ≤ intWeightedSum ps := by
  let qps := ps.map (fun p => (p.1, QNN.zpow u v hu hv p.2))
  let D := qnnWeightTotal qps
  have hamgm := exact_qnn_weighted_am_gm qps hD
  have hprod := qnnWeightedProd_zpow u v hu hv ps
  have hRHS_eq : QNN.eq
      (QNN.pow (qnnWeightedSum qps) D)
      (QNN.mul (QNN.ofNat (D ^ D)) (QNN.zpow u v hu hv (Int.ofNat D * dF))) := by
    have h1 := QNN.pow_congr hJarz D
    have hpow_mul : ∀ (a b : QNN) (k : Nat),
        QNN.eq (QNN.pow (QNN.mul a b) k) (QNN.mul (QNN.pow a k) (QNN.pow b k)) := by
      intro a b k
      induction k with
      | zero => exact QNN.eq_symm (QNN.one_mul QNN.one)
      | succ k ih =>
        simp only [QNN.pow]
        have hstep := QNN.mul_congr ih (QNN.eq_refl (QNN.mul a b))
        refine QNN.eq_trans hstep ?_
        simp only [QNN.eq, QNN.mul]; ac_rfl
    have h2 := hpow_mul (QNN.ofNat D) (QNN.zpow u v hu hv dF) D
    have hDpow : QNN.eq (QNN.pow (QNN.ofNat D) D) (QNN.ofNat (D ^ D)) := by
      have hnd := QNN.pow_num_den (QNN.ofNat D) D
      unfold QNN.eq
      rw [hnd.1, hnd.2]
      simp [QNN.ofNat]
    have h3 := QNN.mul_congr hDpow (QNN.zpow_mul_nat u v hu hv dF D)
    exact QNN.eq_trans h1 (QNN.eq_trans h2 h3)
  have hle_scaled : QNN.le
      (QNN.mul (QNN.ofNat (D ^ D)) (QNN.zpow u v hu hv (intWeightedSum ps)))
      (QNN.mul (QNN.ofNat (D ^ D)) (QNN.zpow u v hu hv (Int.ofNat D * dF))) :=
    QNN.le_trans
      (QNN.le_of_eq (QNN.mul_congr (QNN.eq_refl _) (QNN.eq_symm hprod)))
      (QNN.le_trans hamgm (QNN.le_of_eq hRHS_eq))
  have hle_zpow : QNN.le
      (QNN.zpow u v hu hv (intWeightedSum ps))
      (QNN.zpow u v hu hv (Int.ofNat D * dF)) := by
    unfold QNN.le QNN.mul QNN.ofNat at hle_scaled
    unfold QNN.le
    simp only [Nat.one_mul] at hle_scaled
    have hDD : 0 < D ^ D := Nat.pow_pos hD
    have hrearr :
        D ^ D * ((QNN.zpow u v hu hv (intWeightedSum ps)).num
                  * (QNN.zpow u v hu hv (Int.ofNat D * dF)).den)
        ≤ D ^ D * ((QNN.zpow u v hu hv (Int.ofNat D * dF)).num
                  * (QNN.zpow u v hu hv (intWeightedSum ps)).den) := by
      simpa [Nat.mul_assoc] using hle_scaled
    exact Nat.le_of_mul_le_mul_left hrearr hDD
  exact QNN.int_le_of_zpow_le hu hv huv hle_zpow

/-- End-to-end bridge: any `ReversibleProtocol` at positive temperature `u < v`
    whose forward probabilities are `pF i = w_i / D` satisfies
    the non-equilibrium second law `D * ΔF ≤ ∑ w_i * W_F(i)`. -/
theorem protocol_satisfies_second_law {n : Nat} (P : ReversibleProtocol n)
    (huv : P.u < P.v) (D : Nat) (hDpos : 0 < D) (w : Fin n → Nat)
    (hpF_eq : ∀ i : Fin n, QNN.eq (P.pF i) ⟨w i, D, hDpos⟩)
    (hsum_w : qnnWeightTotal ((List.finRange n).map (fun i => (w i, QNN.zpow P.u P.v P.hu P.hv (P.wF i)))) = D) :
    Int.ofNat D * P.dF
      ≤ intWeightedSum ((List.finRange n).map (fun i => (w i, P.wF i))) := by
  let ps := (List.finRange n).map (fun i => (w i, P.wF i))
  have hmap_eq : ps.map (fun p => (p.1, QNN.zpow P.u P.v P.hu P.hv p.2))
                 = (List.finRange n).map (fun i => (w i, QNN.zpow P.u P.v P.hu P.hv (P.wF i))) := by
    rw [List.map_map]; rfl
  have hJ := exact_rational_jarzynski_equality P
  have hsum_rel : ∀ xs : List (Fin n),
      QNN.eq
        (qnnWeightedSum (xs.map (fun i => (w i, QNN.zpow P.u P.v P.hu P.hv (P.wF i)))))
        (QNN.mul (QNN.ofNat D)
          (QNN.sum (xs.map (fun i => QNN.mul (P.pF i) (QNN.zpow P.u P.v P.hu P.hv (P.wF i)))))) := by
    intro xs
    induction xs with
    | nil =>
      simp only [List.map, qnnWeightedSum, QNN.sum]
      exact QNN.eq_symm (QNN.mul_zero _)
    | cons i xs ih =>
      simp only [List.map, qnnWeightedSum, QNN.sum]
      have hterm : QNN.eq
          (QNN.mul (QNN.ofNat (w i)) (QNN.zpow P.u P.v P.hu P.hv (P.wF i)))
          (QNN.mul (QNN.ofNat D) (QNN.mul (P.pF i) (QNN.zpow P.u P.v P.hu P.hv (P.wF i)))) := by
        have hDpF : QNN.eq (QNN.mul (QNN.ofNat D) (P.pF i)) (QNN.ofNat (w i)) := by
          have h1 := QNN.mul_congr (QNN.eq_refl (QNN.ofNat D)) (hpF_eq i)
          refine QNN.eq_trans h1 ?_
          simp only [QNN.eq, QNN.mul, QNN.ofNat]
          ac_rfl
        exact QNN.eq_trans
          (QNN.mul_congr (QNN.eq_symm hDpF) (QNN.eq_refl _))
          (QNN.mul_assoc _ _ _)
      have hdist : QNN.eq
          (QNN.mul (QNN.ofNat D) (QNN.add (QNN.mul (P.pF i) (QNN.zpow P.u P.v P.hu P.hv (P.wF i)))
                                          (QNN.sum (xs.map (fun j => QNN.mul (P.pF j) (QNN.zpow P.u P.v P.hu P.hv (P.wF j)))))))
          (QNN.add (QNN.mul (QNN.ofNat D) (QNN.mul (P.pF i) (QNN.zpow P.u P.v P.hu P.hv (P.wF i))))
                   (QNN.mul (QNN.ofNat D) (QNN.sum (xs.map (fun j => QNN.mul (P.pF j) (QNN.zpow P.u P.v P.hu P.hv (P.wF j))))))) :=
        QNN.eq_trans (QNN.mul_comm _ _)
          (QNN.eq_trans (QNN.add_mul _ _ _)
            (QNN.add_congr (QNN.mul_comm _ _) (QNN.mul_comm _ _)))
      exact QNN.eq_trans (QNN.add_congr hterm ih) (QNN.eq_symm hdist)
  have hJ_scaled : QNN.eq
      (qnnWeightedSum (ps.map (fun p => (p.1, QNN.zpow P.u P.v P.hu P.hv p.2))))
      (QNN.mul (QNN.ofNat D) (QNN.zpow P.u P.v P.hu P.hv P.dF)) := by
    rw [hmap_eq]
    exact QNN.eq_trans (hsum_rel (List.finRange n))
      (QNN.mul_congr (QNN.eq_refl (QNN.ofNat D)) hJ)
  have htot : qnnWeightTotal (ps.map (fun p => (p.1, QNN.zpow P.u P.v P.hu P.hv p.2))) = D := by
    rw [hmap_eq]; exact hsum_w
  have hres := exact_jarzynski_implies_second_law P.u P.v P.hu P.hv huv P.dF ps
    (by rw [htot]; exact hDpos)
    (by rw [htot]; exact hJ_scaled)
  rw [htot] at hres
  exact hres

/-! ==========================================================================
    SECTION 5: CONCRETE WITNESSES
    ========================================================================== -/

/-- Witness 1: Exact 2-box (N=6) and 3-box (N=6) Boltzmann counting & total sums. -/
theorem witness_boltzmann_counts :
    multinomial [3, 3] = 20
    ∧ multinomial [4, 2] = 15
    ∧ multinomial [2, 2, 2] = 90
    ∧ listSum ((compositions 2 6).map multinomial) = 64
    ∧ listSum ((compositions 3 6).map multinomial) = 729 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · exact sum_multinomial_eq_pow 2 6
  · exact sum_multinomial_eq_pow 3 6

/-- Witness 2: Exact Gibbs-Boltzmann Mixing & Macroscopic 75/25 Exponential Suppression (N=24). -/
theorem witness_mixing_and_exponential_suppression :
    multinomial ([1, 1] ++ [1, 1]) = 24
    ∧ jointMicrostates [1, 1] [1, 1] = 4
    ∧ multinomial [12, 12] = 2704156
    ∧ multinomial [18, 6] = 134596
    ∧ multinomial [18, 6] * 5 ^ 3 ≤ multinomial [12, 12] * 3 ^ 3 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact two_box_macroscopic_exponential_suppression 3

/-- Witness 3: Explicit 2-Level Non-Equilibrium Bit-Flip Protocol with Exact Rational `r = 1/2`
    and 4 Markov-jump trajectories `(x_0, x_1) ∈ {0, 1}^2` under non-trivial time reversal
    `rev (x_0, x_1) = (x_1, x_0)`.
    - Initial Hamiltonian `H_A = (0, 1)`, `Z_A = 3/2`, `p_A = (2/3, 1/3)`.
    - Final Hamiltonian `H_B = (1, 0)`, `Z_B = 3/2`, `p_B = (1/3, 2/3)`, `ΔF = 0`.
    - Detailed-balance thermal step in `H_B`: `T_B(0→0)=1/3, T_B(0→1)=2/3, T_B(1→0)=1/3, T_B(1→1)=2/3`.
    - Trajectories indexed by `Fin 4`: `0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1)`, `rev: 0↦0, 1↦2, 2↦1, 3↦3`.
    - Finite Jarzynski identity `⟨r^{W_F}⟩ = 1 = r^0`, exact Crooks on `W = +1` and `W = -1`,
      transient negative-work fluctuation `P_F(W = -1) = 1/3`, AND strict dissipation `⟨W_F⟩ = 1/3 > 0 = ΔF`. -/
def twoLevelMarkovProtocol : ReversibleProtocol 4 where
  u := 1
  v := 2
  hu := Nat.zero_lt_one
  hv := Nat.zero_lt_succ 1
  dF := 0
  rev := fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
  hinv := fun i =>
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  wF := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 1
    | 2 => -1
    | _ => -1
  wR := fun i =>
    match i.val with
    | 0 => -1
    | 1 => 1
    | 2 => -1
    | _ => 1
  hwork_rev := fun i =>
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  pF := fun i =>
    match i.val with
    | 0 => ⟨2, 9, by decide⟩
    | 1 => ⟨4, 9, by decide⟩
    | 2 => ⟨1, 9, by decide⟩
    | _ => ⟨2, 9, by decide⟩
  pR := fun i =>
    match i.val with
    | 0 => ⟨1, 9, by decide⟩
    | 1 => ⟨2, 9, by decide⟩
    | 2 => ⟨2, 9, by decide⟩
    | _ => ⟨4, 9, by decide⟩
  hpF_norm := by
    simp [List.finRange, QNN.sum, QNN.add, QNN.eq, QNN.one, QNN.zero, QNN.ofNat]
  hpR_norm := by
    simp [List.finRange, QNN.sum, QNN.add, QNN.eq, QNN.one, QNN.zero, QNN.ofNat]
  hmicro_rev := fun i =>
    match i with
    | ⟨0, _⟩ => by dsimp [QNN.eq, QNN.mul, QNN.zpow]; decide
    | ⟨1, _⟩ => by dsimp [QNN.eq, QNN.mul, QNN.zpow]; decide
    | ⟨2, _⟩ => by dsimp [QNN.eq, QNN.mul, QNN.zpow]; decide
    | ⟨3, _⟩ => by dsimp [QNN.eq, QNN.mul, QNN.zpow]; decide

theorem witness_twoLevel_crooks_and_jarzynski :
    QNN.eq
      (QNN.mul (twoLevelMarkovProtocol.forwardWorkProb 1)
               (QNN.zpow 1 2 Nat.zero_lt_one (Nat.zero_lt_succ 1) 1))
      (QNN.mul (twoLevelMarkovProtocol.reverseWorkProb (-1))
               (QNN.zpow 1 2 Nat.zero_lt_one (Nat.zero_lt_succ 1) 0))
    ∧
    QNN.eq
      (QNN.sum ((List.finRange 4).map (fun i =>
        QNN.mul (twoLevelMarkovProtocol.pF i)
                (QNN.zpow 1 2 Nat.zero_lt_one (Nat.zero_lt_succ 1) (twoLevelMarkovProtocol.wF i)))))
      QNN.one
    ∧
    QNN.eq (twoLevelMarkovProtocol.forwardWorkProb (-1)) ⟨1, 3, by decide⟩
    ∧
    intWeightedSum ((List.finRange 4).map (fun i => ((twoLevelMarkovProtocol.pF i).num, twoLevelMarkovProtocol.wF i))) = 3
    ∧
    Int.ofNat 9 * twoLevelMarkovProtocol.dF
      < intWeightedSum ((List.finRange 4).map (fun i => ((twoLevelMarkovProtocol.pF i).num, twoLevelMarkovProtocol.wF i))) := by
  refine ⟨exact_rational_crooks_theorem twoLevelMarkovProtocol 1, ?_, rfl, rfl, by decide⟩
  exact QNN.eq_trans (exact_rational_jarzynski_equality twoLevelMarkovProtocol)
    (QNN.zpow_zero 1 2 Nat.zero_lt_one (Nat.zero_lt_succ 1))

/-- Direct instantiation of `protocol_satisfies_second_law` on `twoLevelMarkovProtocol`. -/
theorem witness_twoLevel_second_law :
    Int.ofNat 9 * twoLevelMarkovProtocol.dF
      ≤ intWeightedSum ((List.finRange 4).map (fun i => ((twoLevelMarkovProtocol.pF i).num, twoLevelMarkovProtocol.wF i))) :=
  protocol_satisfies_second_law twoLevelMarkovProtocol
    (by decide) 9 (by decide)
    (fun i => (twoLevelMarkovProtocol.pF i).num)
    (fun i => match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl)
    rfl

/-- Witness 4: Explicit 3-State Non-Zero Free-Energy Quench (`ΔF = 1`, `r = 1/2`)
    with `H_A = (0, 1, 1) → H_B = (2, 1, 2)`, `Z_A = 2 → Z_B = 1`,
    `p_F = (1/2, 1/4, 1/4)`, `p_R = (1/4, 1/2, 1/4)`, `w_F = (2, 0, 1)`:
    finite Jarzynski identity `⟨(1/2)^{W_F}⟩ = 1/2 = (1/2)^1` and strict dissipation `⟨W_F⟩ = 5/4 > 1 = ΔF`. -/
def threeStateQuenchProtocol : ReversibleProtocol 3 where
  u := 1
  v := 2
  hu := Nat.zero_lt_one
  hv := Nat.zero_lt_succ 1
  dF := 1
  rev := id
  hinv := fun _ => rfl
  wF := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | _ => 1
  wR := fun i =>
    match i.val with
    | 0 => -2
    | 1 => 0
    | _ => -1
  hwork_rev := fun i =>
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  pF := fun i =>
    match i.val with
    | 0 => ⟨2, 4, by decide⟩
    | 1 => ⟨1, 4, by decide⟩
    | _ => ⟨1, 4, by decide⟩
  pR := fun i =>
    match i.val with
    | 0 => ⟨1, 4, by decide⟩
    | 1 => ⟨2, 4, by decide⟩
    | _ => ⟨1, 4, by decide⟩
  hpF_norm := by
    simp [List.finRange, QNN.sum, QNN.add, QNN.eq, QNN.one, QNN.zero, QNN.ofNat]
  hpR_norm := by
    simp [List.finRange, QNN.sum, QNN.add, QNN.eq, QNN.one, QNN.zero, QNN.ofNat]
  hmicro_rev := fun i =>
    match i with
    | ⟨0, _⟩ => by dsimp [QNN.eq, QNN.mul, QNN.zpow]; decide
    | ⟨1, _⟩ => by dsimp [QNN.eq, QNN.mul, QNN.zpow]; decide
    | ⟨2, _⟩ => by dsimp [QNN.eq, QNN.mul, QNN.zpow]; decide

theorem witness_threeState_jarzynski_and_strict_dissipation :
    QNN.eq
      (QNN.sum ((List.finRange 3).map (fun i =>
        QNN.mul (threeStateQuenchProtocol.pF i)
                (QNN.zpow 1 2 Nat.zero_lt_one (Nat.zero_lt_succ 1) (threeStateQuenchProtocol.wF i)))))
      ⟨1, 2, Nat.zero_lt_succ 1⟩
    ∧
    Int.ofNat 4 * threeStateQuenchProtocol.dF
      < intWeightedSum ((List.finRange 3).map (fun i => ((threeStateQuenchProtocol.pF i).num, threeStateQuenchProtocol.wF i)))
    ∧
    threeStateQuenchProtocol.wF ⟨1, by decide⟩ = 0
    ∧
    threeStateQuenchProtocol.wF ⟨1, by decide⟩ < threeStateQuenchProtocol.dF := by
  refine ⟨?_, by decide, rfl, by decide⟩
  exact exact_rational_jarzynski_equality threeStateQuenchProtocol

end DiscreteMath.Thermo.BoltzmannSanovFluctuation
