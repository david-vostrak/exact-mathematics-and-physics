-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import BooleanComplexityQuartet.Basic

namespace BooleanComplexityQuartet

/-- Walsh character `χ_S(x) = (-1)^{⟨S, x⟩}` on `{0, 1}^n`. -/
def chi : {n : Nat} → BoolVec n → BoolVec n → Int
  | 0, _, _ => 1
  | _ + 1, S, x =>
      (if headBit S && headBit x then (-1 : Int) else 1) * chi (tailBits S) (tailBits x)

@[simp] theorem chi_consBit {n : Nat} (a b : Bool) (S x : BoolVec n) :
    chi (consBit a S) (consBit b x) = (if a && b then (-1 : Int) else 1) * chi S x := by
  cases a <;> cases b <;> simp [chi]

@[simp] theorem chi_zero_left : {n : Nat} → (x : BoolVec n) → chi zeroVec x = 1
  | 0, _ => rfl
  | n + 1, x => by
    simp [chi, chi_zero_left (n := n)]

@[simp] theorem chi_zero_right : {n : Nat} → (S : BoolVec n) → chi S zeroVec = 1
  | 0, _ => rfl
  | n + 1, S => by
    simp [chi, chi_zero_right (n := n)]

theorem chi_comm : {n : Nat} → (S x : BoolVec n) → chi S x = chi x S
  | 0, _, _ => rfl
  | n + 1, S, x => by
    simp only [chi]
    rw [Bool.and_comm, chi_comm (n := n)]

theorem chi_pm : {n : Nat} → (S x : BoolVec n) → chi S x = 1 ∨ chi S x = -1
  | 0, _, _ => Or.inl rfl
  | n + 1, S, x => by
    simp only [chi]
    rcases chi_pm (n := n) (tailBits S) (tailBits x) with h | h
    · rw [h]; cases headBit S <;> cases headBit x <;> simp
    · rw [h]; cases headBit S <;> cases headBit x <;> simp

@[simp] theorem chi_sq {n : Nat} (S x : BoolVec n) : chi S x * chi S x = 1 := by
  rcases chi_pm S x with h | h <;> rw [h] <;> rfl

theorem chi_mul_left : {n : Nat} → (S T x : BoolVec n) →
    chi S x * chi T x = chi (xorVec S T) x
  | 0, _, _, _ => rfl
  | n + 1, S, T, x => by
    rw [← consBit_head_tail S, ← consBit_head_tail T, ← consBit_head_tail x, xorVec_consBit]
    simp only [chi_consBit]
    have ih := chi_mul_left (n := n) (tailBits S) (tailBits T) (tailBits x)
    have hrearr :
        ((if headBit S && headBit x then (-1 : Int) else 1) * chi (tailBits S) (tailBits x)) *
        ((if headBit T && headBit x then (-1 : Int) else 1) * chi (tailBits T) (tailBits x)) =
        ((if headBit S && headBit x then (-1 : Int) else 1) *
         (if headBit T && headBit x then (-1 : Int) else 1)) *
        (chi (tailBits S) (tailBits x) * chi (tailBits T) (tailBits x)) := by ac_rfl
    rw [hrearr, ih]
    congr 1
    cases headBit S <;> cases headBit T <;> cases headBit x <;> rfl

theorem chi_mul_right {n : Nat} (S x y : BoolVec n) :
    chi S x * chi S y = chi S (xorVec x y) := by
  rw [chi_comm S x, chi_comm S y, chi_mul_left, chi_comm]

theorem chi_singleton : {n : Nat} → (i : Fin n) → (x : BoolVec n) →
    chi (singletonVec i) x = if x i then -1 else 1
  | 0, i, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, x => by
    rw [singletonVec_zero, ← consBit_head_tail x, chi_consBit, chi_zero_left]
    cases headBit x <;> rfl
  | _ + 1, ⟨j + 1, h⟩, x => by
    rw [singletonVec_succ ⟨j, Nat.lt_of_succ_lt_succ h⟩, ← consBit_head_tail x, chi_consBit]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    exact chi_singleton ⟨j, Nat.lt_of_succ_lt_succ h⟩ (tailBits x)

theorem chi_flipBit {n : Nat} (S x : BoolVec n) (i : Fin n) :
    chi S (flipBit i x) = (if S i then -1 else 1) * chi S x := by
  rw [flipBit_eq_xor_singleton, ← chi_mul_right, chi_comm S (singletonVec i),
      chi_singleton, Int.mul_comm]

theorem sumCube_chi : {n : Nat} → (S : BoolVec n) →
    sumCube (fun x => chi S x) = if S = zeroVec then (2 ^ n : Nat) else 0
  | 0, S => by
    have h : S = zeroVec := boolVec_zero_eq S zeroVec
    simp [sumCube, chi, h]
  | n + 1, S => by
    rw [← consBit_head_tail S]
    simp only [sumCube, chi_consBit]
    cases hhd : headBit S
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      rw [sumCube_chi (n := n) (tailBits S)]
      by_cases htl : tailBits S = zeroVec
      · rw [htl, consBit_false_zeroVec]; simp only [↓reduceIte]
        rw [Nat.pow_succ]; omega
      · have hS : consBit false (tailBits S) ≠ zeroVec := by
          intro heq; apply htl
          have := congrArg tailBits heq
          simpa using this
        simp only [htl, hS, ↓reduceIte]; rfl
    · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      have hneg : sumCube (fun x => (-1 : Int) * chi (tailBits S) x) =
          -sumCube (fun x => chi (tailBits S) x) := by
        rw [sumCube_mul_left, Int.neg_one_mul]
      rw [hneg]
      have hS : consBit true (tailBits S) ≠ zeroVec := by
        intro heq
        have := congrArg headBit heq
        simp at this
      simp only [hS, ↓reduceIte]
      exact Int.add_right_neg _

/-- Exact integer Walsh-Fourier coefficient `f̂(S) = ∑_x f(x) χ_S(x)`. -/
def walsh {n : Nat} (f : BoolVec n → Int) (S : BoolVec n) : Int :=
  sumCube (fun x => f x * chi S x)

theorem walsh_congr {n : Nat} {f g : BoolVec n → Int} (h : ∀ x, f x = g x) (S : BoolVec n) :
    walsh f S = walsh g S :=
  sumCube_congr (fun x => by rw [h x])

theorem walsh_zero {n : Nat} (S : BoolVec n) :
    walsh (fun (_ : BoolVec n) => (0 : Int)) S = 0 := by
  unfold walsh
  calc sumCube (fun x => 0 * chi S x) = sumCube (fun (_ : BoolVec n) => (0 : Int)) := by
        apply sumCube_congr; intro x; simp
    _ = 0 := sumCube_zero

theorem walsh_add {n : Nat} (f g : BoolVec n → Int) (S : BoolVec n) :
    walsh (fun x => f x + g x) S = walsh f S + walsh g S := by
  unfold walsh
  rw [← sumCube_add]
  apply sumCube_congr
  intro x
  exact Int.add_mul (f x) (g x) (chi S x)

theorem walsh_sub {n : Nat} (f g : BoolVec n → Int) (S : BoolVec n) :
    walsh (fun x => f x - g x) S = walsh f S - walsh g S := by
  unfold walsh
  rw [← sumCube_sub]
  apply sumCube_congr
  intro x
  exact Int.sub_mul (f x) (g x) (chi S x)

theorem walsh_neg {n : Nat} (f : BoolVec n → Int) (S : BoolVec n) :
    walsh (fun x => -f x) S = -walsh f S := by
  unfold walsh
  rw [← sumCube_neg]
  apply sumCube_congr
  intro x
  exact Int.neg_mul (f x) (chi S x)

theorem walsh_mul_left {n : Nat} (c : Int) (f : BoolVec n → Int) (S : BoolVec n) :
    walsh (fun x => c * f x) S = c * walsh f S := by
  unfold walsh
  rw [← sumCube_mul_left]
  apply sumCube_congr
  intro x
  exact Int.mul_assoc c (f x) (chi S x)

theorem walsh_zeroVec {n : Nat} (f : BoolVec n → Int) :
    walsh f zeroVec = sumCube f := by
  unfold walsh
  apply sumCube_congr
  intro x
  rw [chi_zero_left, Int.mul_one]

theorem walsh_const {n : Nat} (c : Int) (S : BoolVec n) :
    walsh (fun _ => c) S = if S = zeroVec then (2 ^ n : Nat) * c else 0 := by
  unfold walsh
  rw [sumCube_mul_left, sumCube_chi]
  split
  · exact Int.mul_comm c _
  · simp

theorem walsh_chi {n : Nat} (T S : BoolVec n) :
    walsh (fun x => chi T x) S = if S = T then (2 ^ n : Nat) else 0 := by
  unfold walsh
  have h1 : sumCube (fun x => chi T x * chi S x) = sumCube (fun x => chi (xorVec T S) x) :=
    sumCube_congr (fun x => chi_mul_left T S x)
  rw [h1, sumCube_chi]
  by_cases h : S = T
  · subst h; simp [xorVec_self]
  · have hne : xorVec T S ≠ zeroVec := by
      intro hz
      apply h
      have h2 : xorVec (xorVec T S) T = xorVec zeroVec T := congrArg (fun v => xorVec v T) hz
      rw [xorVec_comm T S, xorVec_involutive, xorVec_zero_left] at h2
      exact h2
    simp [h, hne]

theorem walsh_mul_chi {n : Nat} (f : BoolVec n → Int) (T S : BoolVec n) :
    walsh (fun x => f x * chi T x) S = walsh f (xorVec S T) := by
  unfold walsh
  apply sumCube_congr
  intro x
  rw [Int.mul_assoc, chi_mul_left, xorVec_comm]

theorem walsh_xor_shift {n : Nat} (f : BoolVec n → Int) (a S : BoolVec n) :
    walsh (fun x => f (xorVec x a)) S = chi S a * walsh f S := by
  unfold walsh
  rw [← sumCube_mul_left]
  have h1 := sumCube_xor_shift a (fun x => f x * chi S (xorVec x a))
  have h2 : sumCube (fun x => f (xorVec x a) * chi S x) =
      sumCube (fun x => f (xorVec x a) * chi S (xorVec (xorVec x a) a)) := by
    apply sumCube_congr; intro x; rw [xorVec_involutive]
  rw [h2, h1]
  apply sumCube_congr
  intro x
  rw [← chi_mul_right]
  ac_rfl

/-- Fast Walsh-Hadamard butterfly (even/sum branch). -/
theorem walsh_consBit_false {n : Nat} (f : BoolVec (n + 1) → Int) (S : BoolVec n) :
    walsh f (consBit false S) =
      walsh (fun x => f (consBit false x)) S + walsh (fun x => f (consBit true x)) S := by
  unfold walsh
  simp only [sumCube, chi_consBit, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.one_mul]

/-- Fast Walsh-Hadamard butterfly (odd/difference branch). -/
theorem walsh_consBit_true {n : Nat} (f : BoolVec (n + 1) → Int) (S : BoolVec n) :
    walsh f (consBit true S) =
      walsh (fun x => f (consBit false x)) S - walsh (fun x => f (consBit true x)) S := by
  unfold walsh
  simp only [sumCube, chi_consBit, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
  have hneg : sumCube (fun x => f (consBit true x) * (-1 * chi S x)) =
      -sumCube (fun x => f (consBit true x) * chi S x) := by
    rw [← sumCube_neg]
    apply sumCube_congr
    intro x
    have : f (consBit true x) * (-1 * chi S x) = -(f (consBit true x) * chi S x) := by
      rw [← Int.mul_assoc, Int.mul_comm (f (consBit true x)) (-1), Int.mul_assoc,
          Int.neg_one_mul]
    exact this
  rw [hneg]
  omega

/-- Exact Integer Plancherel Identity for ALL `n : Nat`. -/
theorem plancherel : {n : Nat} → (f g : BoolVec n → Int) →
    sumCube (fun S => walsh f S * walsh g S) =
      (2 ^ n : Nat) * sumCube (fun x => f x * g x)
  | 0, f, g => by
    simp [sumCube, walsh, chi]
  | n + 1, f, g => by
    simp only [sumCube]
    have hc : sumCube (fun S => walsh f (consBit false S) * walsh g (consBit false S)) +
              sumCube (fun S => walsh f (consBit true S) * walsh g (consBit true S)) =
              2 * (sumCube (fun S => walsh (fun x => f (consBit false x)) S *
                                     walsh (fun x => g (consBit false x)) S) +
                   sumCube (fun S => walsh (fun x => f (consBit true x)) S *
                                     walsh (fun x => g (consBit true x)) S)) := by
      rw [← sumCube_add, ← sumCube_add, ← sumCube_mul_left]
      apply sumCube_congr
      intro S
      rw [walsh_consBit_false, walsh_consBit_false, walsh_consBit_true, walsh_consBit_true]
      let a := walsh (fun x => f (consBit false x)) S
      let b := walsh (fun x => f (consBit true x)) S
      let c := walsh (fun x => g (consBit false x)) S
      let d := walsh (fun x => g (consBit true x)) S
      change (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c + b * d)
      have e1 : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have e2 : (a - b) * (c - d) = a * c - a * d - b * c + b * d := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      rw [e1, e2]
      omega
    rw [hc, plancherel (n := n), plancherel (n := n)]
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      rw [Nat.pow_succ]; omega
    rw [hpow, ← Int.mul_add, Int.mul_assoc]

/-- Exact Integer Parseval Identity for ALL `n : Nat`. -/
theorem parseval {n : Nat} (f : BoolVec n → Int) :
    sumCube (fun S => walsh f S * walsh f S) =
      (2 ^ n : Nat) * sumCube (fun x => f x * f x) :=
  plancherel f f

/-- Boolean `{±1}`-valued predicate. -/
def IsBooleanPM {n : Nat} (f : BoolVec n → Int) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

theorem IsBooleanPM.sq_eq_one {n : Nat} {f : BoolVec n → Int} (hf : IsBooleanPM f) (x : BoolVec n) :
    f x * f x = 1 := by
  rcases hf x with h | h <;> rw [h] <;> rfl

/-- Exact Integer Parseval Identity for Boolean `{±1}` functions: `∑_S f̂(S)^2 = 4^n`. -/
theorem parseval_boolean {n : Nat} {f : BoolVec n → Int} (hf : IsBooleanPM f) :
    sumCube (fun S => walsh f S * walsh f S) = (4 ^ n : Nat) := by
  rw [parseval]
  have h1 : sumCube (fun x => f x * f x) = (2 ^ n : Nat) := by
    calc sumCube (fun x => f x * f x)
        = sumCube (fun (_ : BoolVec n) => (1 : Int)) := sumCube_congr (fun x => hf.sq_eq_one x)
      _ = (2 ^ n : Nat) * 1 := sumCube_const 1
      _ = (2 ^ n : Nat) := Int.mul_one _
  rw [h1]
  have hpow : (2 ^ n : Nat) * (2 ^ n : Nat) = 4 ^ n := by
    rw [← Nat.mul_pow]
  exact_mod_cast hpow

/-- Exact Integer Walsh Inversion Formula for ALL `n : Nat`. -/
theorem walsh_inversion : {n : Nat} → (f : BoolVec n → Int) → (x : BoolVec n) →
    sumCube (fun S => walsh f S * chi S x) = (2 ^ n : Nat) * f x
  | 0, f, x => by
    simp only [sumCube, walsh, chi]
    rw [boolVec_zero_eq x (fun i => Fin.elim0 i)]
    omega
  | n + 1, f, x => by
    rw [← consBit_head_tail x]
    simp only [sumCube, chi_consBit]
    cases headBit x
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      have h1 : sumCube (fun S => walsh f (consBit false S) * chi S (tailBits x)) +
                sumCube (fun S => walsh f (consBit true S) * chi S (tailBits x)) =
                2 * sumCube (fun S => walsh (fun y => f (consBit false y)) S * chi S (tailBits x)) := by
        rw [← sumCube_add, ← sumCube_mul_left]
        apply sumCube_congr
        intro S
        rw [walsh_consBit_false, walsh_consBit_true]
        rw [Int.add_mul, Int.sub_mul]
        omega
      rw [h1, walsh_inversion (n := n)]
      have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
        rw [Nat.pow_succ]; omega
      rw [hpow, Int.mul_assoc]
    · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      have h1 : sumCube (fun S => walsh f (consBit false S) * chi S (tailBits x)) +
                sumCube (fun S => walsh f (consBit true S) * (-1 * chi S (tailBits x))) =
                2 * sumCube (fun S => walsh (fun y => f (consBit true y)) S * chi S (tailBits x)) := by
        rw [← sumCube_add, ← sumCube_mul_left]
        apply sumCube_congr
        intro S
        rw [walsh_consBit_false, walsh_consBit_true]
        have hneg : (walsh (fun y => f (consBit false y)) S - walsh (fun y => f (consBit true y)) S) *
            (-1 * chi S (tailBits x)) =
            -((walsh (fun y => f (consBit false y)) S - walsh (fun y => f (consBit true y)) S) *
              chi S (tailBits x)) := by
          rw [← Int.mul_assoc, Int.mul_comm _ (-1), Int.mul_assoc, Int.neg_one_mul]
        rw [hneg, Int.add_mul, Int.sub_mul]
        omega
      rw [h1, walsh_inversion (n := n)]
      have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
        rw [Nat.pow_succ]; omega
      rw [hpow, Int.mul_assoc]

/-- Uniqueness of Walsh-Fourier representation. -/
theorem eq_of_walsh_eq {n : Nat} {f g : BoolVec n → Int} (h : ∀ S, walsh f S = walsh g S) :
    ∀ x, f x = g x := by
  intro x
  have h1 := walsh_inversion f x
  have h2 := walsh_inversion g x
  have h3 : sumCube (fun S => walsh f S * chi S x) = sumCube (fun S => walsh g S * chi S x) :=
    sumCube_congr (fun S => by rw [h S])
  rw [h1, h2] at h3
  have hpos : (0 : Int) < (2 ^ n : Nat) := by
    have : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
    omega
  exact Int.eq_of_mul_eq_mul_left (by omega) h3

/-- Predicate: Fourier degree of `f` is at most `d`. -/
def HasDegLe {n : Nat} (f : BoolVec n → Int) (d : Nat) : Prop :=
  ∀ S, weight S > d → walsh f S = 0

/-- Constructive exact Fourier degree `deg(f)` on `{0, 1}^n`. -/
def fourierDeg {n : Nat} (f : BoolVec n → Int) : Nat :=
  maxCube (fun S => if walsh f S = 0 then 0 else weight S)

theorem weight_le_fourierDeg_of_ne_zero {n : Nat} {f : BoolVec n → Int} {S : BoolVec n}
    (h : walsh f S ≠ 0) : weight S ≤ fourierDeg f := by
  have hle := le_maxCube (fun T => if walsh f T = 0 then 0 else weight T) S
  simpa [fourierDeg, h] using hle

theorem hasDegLe_fourierDeg {n : Nat} (f : BoolVec n → Int) : HasDegLe f (fourierDeg f) := by
  intro S hgt
  by_cases h0 : walsh f S = 0
  · exact h0
  · exfalso
    have hle := weight_le_fourierDeg_of_ne_zero h0
    omega

theorem fourierDeg_le_of_hasDegLe {n : Nat} {f : BoolVec n → Int} {d : Nat}
    (h : HasDegLe f d) : fourierDeg f ≤ d := by
  apply maxCube_le
  intro S
  by_cases h0 : walsh f S = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hle : weight S ≤ d
    · exact hle
    · exfalso; exact h0 (h S (by omega))

theorem fourierDeg_le_n {n : Nat} (f : BoolVec n → Int) : fourierDeg f ≤ n := by
  apply maxCube_le
  intro S
  split
  · exact Nat.zero_le n
  · exact weight_le_n S

theorem hasDegLe_mono {n : Nat} {f : BoolVec n → Int} {d1 d2 : Nat}
    (h : HasDegLe f d1) (hle : d1 ≤ d2) : HasDegLe f d2 :=
  fun S hgt => h S (by omega)

/-- Coordinate discrete Dirichlet energy `∑_x (f(x) - f(x^{⊕ i}))^2`. -/
def coordDirichlet {n : Nat} (f : BoolVec n → Int) (i : Fin n) : Int :=
  sumCube (fun x => (f x - f (flipBit i x)) * (f x - f (flipBit i x)))

/-- Exact integer-scaled coordinate influence `4^n · Inf_i(f) = ∑_{S : i ∈ S} f̂(S)^2`. -/
def coordInfScaled {n : Nat} (f : BoolVec n → Int) (i : Fin n) : Int :=
  sumCube (fun S => if S i then walsh f S * walsh f S else 0)

/-- Exact integer-scaled total influence `4^n · I[f] = ∑_S |S| · f̂(S)^2`. -/
def totalInfScaled {n : Nat} (f : BoolVec n → Int) : Int :=
  sumCube (fun S => (weight S : Int) * (walsh f S * walsh f S))

/-- Exact integer-scaled variance `4^n · Var(f) = 2^n ∑_x f(x)^2 - (∑_x f(x))^2`. -/
def varScaled {n : Nat} (f : BoolVec n → Int) : Int :=
  (2 ^ n : Nat) * sumCube (fun x => f x * f x) - walsh f zeroVec * walsh f zeroVec

theorem varScaled_eq_sumCube_ne_zero {n : Nat} (f : BoolVec n → Int) :
    varScaled f = sumCube (fun S => if S = zeroVec then 0 else walsh f S * walsh f S) := by
  unfold varScaled
  rw [← parseval f]
  have hsplit : sumCube (fun S => walsh f S * walsh f S) =
      sumCube (fun S => if S = zeroVec then walsh f S * walsh f S else 0) +
      sumCube (fun S => if S = zeroVec then 0 else walsh f S * walsh f S) := by
    rw [← sumCube_add]
    apply sumCube_congr
    intro S
    by_cases h : S = zeroVec <;> simp [h]
  rw [hsplit, sumCube_ite_eq zeroVec (fun S => walsh f S * walsh f S)]
  omega

/-- Exact Coordinate Influence Fourier Identity (ALL `n : Nat`, ALL `f`, ALL `i`):
    `2^n ∑_x (f(x) - f(x^{⊕ i}))^2 = 4 ∑_{S : i ∈ S} f̂(S)^2`. -/
theorem coord_dirichlet_eq_walsh : {n : Nat} → (f : BoolVec n → Int) → (i : Fin n) →
    (2 ^ n : Nat) * coordDirichlet f i = 4 * coordInfScaled f i
  | 0, _, i => Fin.elim0 i
  | n + 1, f, ⟨0, _⟩ => by
    unfold coordDirichlet coordInfScaled
    simp only [sumCube]
    have h0 : sumCube (fun x => (f (consBit false x) - f (flipBit ⟨0, Nat.zero_lt_succ n⟩ (consBit false x))) *
                                (f (consBit false x) - f (flipBit ⟨0, Nat.zero_lt_succ n⟩ (consBit false x)))) =
              sumCube (fun x => (f (consBit false x) - f (consBit true x)) *
                                (f (consBit false x) - f (consBit true x))) := by
      apply sumCube_congr; intro x; rw [flipBit_zero_consBit]; rfl
    have h1 : sumCube (fun x => (f (consBit true x) - f (flipBit ⟨0, Nat.zero_lt_succ n⟩ (consBit true x))) *
                                (f (consBit true x) - f (flipBit ⟨0, Nat.zero_lt_succ n⟩ (consBit true x)))) =
              sumCube (fun x => (f (consBit false x) - f (consBit true x)) *
                                (f (consBit false x) - f (consBit true x))) := by
      apply sumCube_congr; intro x; rw [flipBit_zero_consBit]
      show (f (consBit true x) - f (consBit false x)) * (f (consBit true x) - f (consBit false x)) = _
      have ha : f (consBit true x) - f (consBit false x) = -(f (consBit false x) - f (consBit true x)) := by omega
      rw [ha, Int.neg_mul_neg]
    have hr0 : sumCube (fun S => if consBit false S ⟨0, Nat.zero_lt_succ n⟩ = true then
                                   walsh f (consBit false S) * walsh f (consBit false S) else 0) = 0 := by
      calc _ = sumCube (fun (_ : BoolVec n) => (0 : Int)) := by
            apply sumCube_congr; intro S; rfl
        _ = 0 := sumCube_zero
    have hr1 : sumCube (fun S => if consBit true S ⟨0, Nat.zero_lt_succ n⟩ = true then
                                   walsh f (consBit true S) * walsh f (consBit true S) else 0) =
               sumCube (fun S => walsh (fun x => f (consBit false x) - f (consBit true x)) S *
                                 walsh (fun x => f (consBit false x) - f (consBit true x)) S) := by
      apply sumCube_congr; intro S
      show walsh f (consBit true S) * walsh f (consBit true S) = _
      rw [walsh_consBit_true, walsh_sub]
    rw [h0, h1, hr0, hr1, Int.zero_add, parseval]
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      rw [Nat.pow_succ]; omega
    rw [hpow]
    let X := sumCube (fun x => (f (consBit false x) - f (consBit true x)) *
                               (f (consBit false x) - f (consBit true x)))
    change 2 * ((2 ^ n : Nat) : Int) * (X + X) = 4 * (((2 ^ n : Nat) : Int) * X)
    rw [← Int.two_mul X]
    have h22 : (2 : Int) * 2 = 4 := rfl
    calc 2 * ((2 ^ n : Nat) : Int) * (2 * X)
        = (2 * 2) * (((2 ^ n : Nat) : Int) * X) := by ac_rfl
      _ = 4 * (((2 ^ n : Nat) : Int) * X) := by rw [h22]
  | n + 1, f, ⟨j + 1, hj⟩ => by
    let idx : Fin n := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    let f0 : BoolVec n → Int := fun x => f (consBit false x)
    let f1 : BoolVec n → Int := fun x => f (consBit true x)
    have ih0 := coord_dirichlet_eq_walsh f0 idx
    have ih1 := coord_dirichlet_eq_walsh f1 idx
    have hL : coordDirichlet f ⟨j + 1, hj⟩ = coordDirichlet f0 idx + coordDirichlet f1 idx := by
      unfold coordDirichlet
      simp only [sumCube]
      congr 1
      · apply sumCube_congr; intro x; rw [flipBit_succ_consBit idx false x]
      · apply sumCube_congr; intro x; rw [flipBit_succ_consBit idx true x]
    have hR : coordInfScaled f ⟨j + 1, hj⟩ = 2 * (coordInfScaled f0 idx + coordInfScaled f1 idx) := by
      unfold coordInfScaled
      simp only [sumCube]
      rw [← sumCube_add, ← sumCube_add, ← sumCube_mul_left]
      apply sumCube_congr
      intro S
      change (if S idx = true then walsh f (consBit false S) * walsh f (consBit false S) else 0) +
             (if S idx = true then walsh f (consBit true S) * walsh f (consBit true S) else 0) =
             2 * ((if S idx = true then walsh f0 S * walsh f0 S else 0) +
                  (if S idx = true then walsh f1 S * walsh f1 S else 0))
      cases S idx
      · simp
      · simp only [↓reduceIte]
        rw [walsh_consBit_false, walsh_consBit_true]
        let a := walsh f0 S
        let b := walsh f1 S
        change (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b)
        have e1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
        have e2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        rw [e1, e2]
        omega
    rw [hL, hR]
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      rw [Nat.pow_succ]; omega
    rw [hpow, Int.mul_add, Int.mul_assoc, Int.mul_assoc, ih0, ih1]
    omega

theorem sumFin_coordInfScaled_eq_totalInfScaled {n : Nat} (f : BoolVec n → Int) :
    sumFin (fun i => coordInfScaled f i) = totalInfScaled f := by
  unfold coordInfScaled totalInfScaled
  rw [sumFin_swap_sumCube]
  apply sumCube_congr
  intro S
  have h1 : sumFin (fun i => if S i then walsh f S * walsh f S else 0) =
      sumFin (fun i => (if S i then (1 : Int) else 0) * (walsh f S * walsh f S)) := by
    apply sumFin_congr
    intro i; cases S i <;> simp
  rw [h1]
  have h2 : sumFin (fun i => (if S i then (1 : Int) else 0) * (walsh f S * walsh f S)) =
      sumFin (fun i => if S i then (1 : Int) else 0) * (walsh f S * walsh f S) := by
    have hcomm : sumFin (fun i => (if S i then (1 : Int) else 0) * (walsh f S * walsh f S)) =
        sumFin (fun i => (walsh f S * walsh f S) * (if S i then (1 : Int) else 0)) :=
      sumFin_congr (fun i => Int.mul_comm _ _)
    rw [hcomm, sumFin_mul_left, Int.mul_comm]
  rw [h2, sumFin_weight]

/-- Exact Total Influence Dirichlet-Fourier Identity (ALL `n : Nat`, ALL `f`). -/
theorem total_dirichlet_eq_walsh {n : Nat} (f : BoolVec n → Int) :
    (2 ^ n : Nat) * sumFin (fun i => coordDirichlet f i) = 4 * totalInfScaled f := by
  rw [← sumFin_mul_left, ← sumFin_coordInfScaled_eq_totalInfScaled, ← sumFin_mul_left]
  exact sumFin_congr (fun i => coord_dirichlet_eq_walsh f i)

/-- Exact Discrete Poincaré Inequality on `{0, 1}^n` (ALL `n : Nat`, ALL `f : BoolVec n → Int`):
    `Var(f) ≤ I[f]`, proved as `varScaled f ≤ totalInfScaled f`. -/
theorem poincare_inequality {n : Nat} (f : BoolVec n → Int) :
    varScaled f ≤ totalInfScaled f := by
  rw [varScaled_eq_sumCube_ne_zero]
  unfold totalInfScaled
  apply sumCube_le_sumCube
  intro S
  by_cases h : S = zeroVec
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hpos : 1 ≤ weight S := weight_pos_of_ne_zero h
    have hsq : 0 ≤ walsh f S * walsh f S := int_sq_nonneg _
    have hmul : (1 : Int) * (walsh f S * walsh f S) ≤ (weight S : Int) * (walsh f S * walsh f S) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hsq
    simpa using hmul

/-- Exact Physical-Space Discrete Poincaré Inequality (ALL `n : Nat`, ALL `f`). -/
theorem poincare_dirichlet_form {n : Nat} (f : BoolVec n → Int) :
    4 * varScaled f ≤ (2 ^ n : Nat) * sumFin (fun i => coordDirichlet f i) := by
  rw [total_dirichlet_eq_walsh]
  have hp := poincare_inequality f
  omega

/-- Exact Equality Characterization of Discrete Poincaré Inequality:
    `Var(f) = I[f] ↔ deg(f) ≤ 1` (ALL `n : Nat`, ALL `f : BoolVec n → Int`). -/
theorem poincare_eq_iff_deg_le_one {n : Nat} (f : BoolVec n → Int) :
    varScaled f = totalInfScaled f ↔ HasDegLe f 1 := by
  rw [varScaled_eq_sumCube_ne_zero]
  unfold totalInfScaled
  have hdiff :
      sumCube (fun S => (weight S : Int) * (walsh f S * walsh f S)) -
      sumCube (fun S => if S = zeroVec then 0 else walsh f S * walsh f S) =
      sumCube (fun S => if S = zeroVec then 0 else ((weight S : Int) - 1) * (walsh f S * walsh f S)) := by
    rw [← sumCube_sub]
    apply sumCube_congr
    intro S
    by_cases h : S = zeroVec
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [Int.sub_mul, Int.one_mul]
  have hnn : ∀ S, 0 ≤ (if S = zeroVec then (0 : Int) else ((weight S : Int) - 1) * (walsh f S * walsh f S)) := by
    intro S
    by_cases h : S = zeroVec
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hpos : 1 ≤ weight S := weight_pos_of_ne_zero h
      exact Int.mul_nonneg (by omega) (int_sq_nonneg _)
  constructor
  · intro heq S hgt
    have hz : sumCube (fun T => if T = zeroVec then 0 else ((weight T : Int) - 1) * (walsh f T * walsh f T)) = 0 := by
      rw [← hdiff, heq]; omega
    have hpt := sumCube_eq_zero_of_nonneg hnn hz S
    have hne : S ≠ zeroVec := by
      intro h0; rw [h0, weight_zeroVec] at hgt; omega
    simp only [hne, ↓reduceIte] at hpt
    rcases Int.mul_eq_zero.mp hpt with hw | hsq
    · omega
    · exact (int_sq_eq_zero_iff _).mp hsq
  · intro hdeg
    have hz : sumCube (fun T => if T = zeroVec then 0 else ((weight T : Int) - 1) * (walsh f T * walsh f T)) = 0 := by
      calc _ = sumCube (fun (_ : BoolVec n) => (0 : Int)) := by
            apply sumCube_congr
            intro S
            by_cases h0 : S = zeroVec
            · simp [h0]
            · simp only [h0, ↓reduceIte]
              have hpos : 1 ≤ weight S := weight_pos_of_ne_zero h0
              by_cases hw : weight S = 1
              · simp [hw]
              · have hgt : weight S > 1 := by omega
                rw [hdeg S hgt]; simp
        _ = 0 := sumCube_zero
    rw [hz] at hdiff
    omega

end BooleanComplexityQuartet
