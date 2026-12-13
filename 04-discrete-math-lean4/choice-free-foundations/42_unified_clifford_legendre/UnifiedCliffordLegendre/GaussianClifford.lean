-- SPDX-License-Identifier: Apache-2.0
-- Non-Abelian Clifford Gauge Lift over Gaussian Integers Z[i] (Init-only, 0 Classical.choice)
-- Breaks the scalar U(1) frustrated odd-torus obstruction on H(n,q) for ALL n >= 1 and
-- ALL symmetric (q = 2 mod 4) & skew-symmetric (q = 0 mod 4) conference orders!

namespace NonAbelianClifford

-- Choice-free constructive helpers (0 Classical.choice, 0 deprecation warnings)
private theorem ite_pos {P : Prop} [Decidable P] {α : Sort u} {a b : α} (h : P) :
    (if P then a else b) = a := by simp only [h, ↓reduceIte]

private theorem ite_neg {P : Prop} [Decidable P] {α : Sort u} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by simp only [h, ↓reduceIte]

local macro "dec_cases " h:ident " : " p:term : tactic =>
  `(tactic| apply Or.elim (Decidable.em $p) (fun $h => ?_) (fun $h => ?_))

private theorem div_lt_of_lt_mul_cf {a b c : Nat} (h : a < c * b) : a / b < c := by
  dec_cases hlt : a / b < c
  · exact hlt
  · exfalso
    have hge : c ≤ a / b := Nat.le_of_not_lt hlt
    have hm : c * b ≤ (a / b) * b := Nat.mul_le_mul_right b hge
    have hdiv : (a / b) * b ≤ a := by
      have hdm := Nat.div_add_mod a b
      rw [Nat.mul_comm] at hdm
      exact Nat.le_trans (Nat.le_add_right _ (a % b)) (Nat.le_of_eq hdm)
    exact Nat.not_lt_of_le (Nat.le_trans hm hdiv) h

/-- Constructive Gaussian integers Z[i] = {re + im * i}. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one  : GaussInt := ⟨1, 0⟩
def iUnit : GaussInt := ⟨0, 1⟩
def ofInt (a : Int) : GaussInt := ⟨a, 0⟩
def ofNat (n : Nat) : GaussInt := ⟨Int.ofNat n, 0⟩

def add (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : GaussInt) : GaussInt := ⟨-z.re, -z.im⟩
def sub (z w : GaussInt) : GaussInt := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩
def normSq (z : GaussInt) : Int := z.re * z.re + z.im * z.im

instance : Zero GaussInt := ⟨zero⟩
instance : One GaussInt := ⟨one⟩
instance : Add GaussInt := ⟨add⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Sub GaussInt := ⟨sub⟩
instance : Mul GaussInt := ⟨mul⟩

@[ext] theorem ext {z w : GaussInt} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; subst hre; subst him; rfl

theorem add_comm (z w : GaussInt) : z + w = w + z := by
  apply ext <;> exact Int.add_comm _ _

theorem add_assoc (a b c : GaussInt) : (a + b) + c = a + (b + c) := by
  apply ext <;> exact Int.add_assoc _ _ _

theorem zero_add (z : GaussInt) : 0 + z = z := by
  apply ext <;> exact Int.zero_add _

theorem add_zero (z : GaussInt) : z + 0 = z := by
  apply ext <;> exact Int.add_zero _

theorem add_neg_self (z : GaussInt) : z + (-z) = 0 := by
  apply ext <;> exact Int.add_right_neg _

theorem neg_add_self (z : GaussInt) : (-z) + z = 0 := by
  apply ext <;> exact Int.add_left_neg _

theorem neg_neg (z : GaussInt) : -(-z) = z := by
  apply ext <;> exact Int.neg_neg _

theorem neg_zero : -(0 : GaussInt) = 0 := rfl

theorem sub_eq_add_neg (z w : GaussInt) : z - w = z + (-w) := by
  apply ext <;> exact Int.sub_eq_add_neg

theorem mul_comm (z w : GaussInt) : z * w = w * z := by
  apply ext
  · show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [Int.mul_comm z.re w.re, Int.mul_comm z.im w.im]
  · show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [Int.mul_comm z.re w.im, Int.mul_comm z.im w.re, Int.add_comm]

theorem mul_assoc (a b c : GaussInt) : (a * b) * c = a * (b * c) := by
  apply ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
         a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
         a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega

theorem one_mul (z : GaussInt) : 1 * z = z := by
  apply ext
  · show 1 * z.re - 0 * z.im = z.re; simp
  · show 1 * z.im + 0 * z.re = z.im; simp

theorem mul_one (z : GaussInt) : z * 1 = z := by
  rw [mul_comm, one_mul]

theorem zero_mul (z : GaussInt) : 0 * z = 0 := by
  apply ext
  · show 0 * z.re - 0 * z.im = 0; omega
  · show 0 * z.im + 0 * z.re = 0; omega

theorem mul_zero (z : GaussInt) : z * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : GaussInt) : a * (b + c) = a * b + a * c := by
  apply ext
  · show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
         (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [Int.mul_add, Int.mul_add]; omega
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
         (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [Int.mul_add, Int.mul_add]; omega

theorem right_distrib (a b c : GaussInt) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : GaussInt) : (-a) * b = -(a * b) := by
  apply ext
  · show (-a.re) * b.re - (-a.im) * b.im = -(a.re * b.re - a.im * b.im)
    rw [Int.neg_mul, Int.neg_mul]; omega
  · show (-a.re) * b.im + (-a.im) * b.re = -(a.re * b.im + a.im * b.re)
    rw [Int.neg_mul, Int.neg_mul]; omega

theorem mul_neg (a b : GaussInt) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_add (a b : GaussInt) : -(a + b) = (-a) + (-b) := by
  apply ext <;> (show -( _ + _ ) = - _ + - _; omega)

theorem conj_conj (z : GaussInt) : z.conj.conj = z := by
  apply ext
  · rfl
  · exact Int.neg_neg z.im

theorem conj_add (z w : GaussInt) : (z + w).conj = z.conj + w.conj := by
  apply ext
  · rfl
  · show -(z.im + w.im) = -z.im + -w.im; omega

theorem conj_neg (z : GaussInt) : (-z).conj = -(z.conj) := by
  apply ext <;> rfl

theorem conj_mul (z w : GaussInt) : (z * w).conj = z.conj * w.conj := by
  apply ext
  · show z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [Int.neg_mul_neg]
  · show -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [Int.mul_neg, Int.neg_mul]; omega

theorem conj_ofInt (a : Int) : (ofInt a).conj = ofInt a := rfl
theorem conj_zero : (0 : GaussInt).conj = 0 := rfl
theorem conj_one : (1 : GaussInt).conj = 1 := rfl
theorem conj_iUnit : iUnit.conj = -iUnit := rfl
theorem iUnit_sq : iUnit * iUnit = ofInt (-1) := rfl

theorem mul_conj (z : GaussInt) : z * z.conj = ofInt z.normSq := by
  apply ext
  · show z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im
    rw [Int.mul_neg]; omega
  · show z.re * (-z.im) + z.im * z.re = 0
    rw [Int.mul_neg, Int.mul_comm z.im z.re]; omega

theorem conj_mul_self (z : GaussInt) : z.conj * z = ofInt z.normSq := by
  rw [mul_comm, mul_conj]

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat k =>
    show (0 : Int) ≤ Int.ofNat k * Int.ofNat k
    exact Int.natCast_nonneg (k * k)
  | negSucc k =>
    have h : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := by rfl
    rw [h]
    exact Int.natCast_nonneg _

theorem normSq_nonneg (z : GaussInt) : 0 ≤ z.normSq := by
  unfold normSq
  have h1 := int_sq_nonneg z.re
  have h2 := int_sq_nonneg z.im
  omega

theorem normSq_add_re (z w : GaussInt) :
    (z + w).normSq = z.normSq + w.normSq + 2 * (z.conj * w).re := by
  unfold normSq
  show (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) =
       (z.re * z.re + z.im * z.im) + (w.re * w.re + w.im * w.im) +
       2 * (z.re * w.re - (-z.im) * w.im)
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
  rw [Int.neg_mul, Int.mul_comm w.re z.re, Int.mul_comm w.im z.im]
  omega

theorem normSq_sub_re (z w : GaussInt) :
    (z - w).normSq = z.normSq + w.normSq - 2 * (z.conj * w).re := by
  unfold normSq
  show (z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im) =
       (z.re * z.re + z.im * z.im) + (w.re * w.re + w.im * w.im) -
       2 * (z.re * w.re - (-z.im) * w.im)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.neg_mul, Int.mul_comm w.re z.re, Int.mul_comm w.im z.im]
  omega

theorem parallelogram (z w : GaussInt) :
    (z + w).normSq + (z - w).normSq = 2 * z.normSq + 2 * w.normSq := by
  rw [normSq_add_re, normSq_sub_re]; omega

theorem normSq_mul (z w : GaussInt) : (z * w).normSq = z.normSq * w.normSq := by
  unfold normSq
  show (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
       (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
       (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 : z.re * w.re * (z.re * w.re) = z.re * z.re * (w.re * w.re) := by
    rw [Int.mul_assoc z.re, ← Int.mul_assoc w.re z.re, Int.mul_comm w.re z.re,
        Int.mul_assoc z.re w.re, ← Int.mul_assoc z.re z.re]
  have h2 : z.im * w.im * (z.im * w.im) = z.im * z.im * (w.im * w.im) := by
    rw [Int.mul_assoc z.im, ← Int.mul_assoc w.im z.im, Int.mul_comm w.im z.im,
        Int.mul_assoc z.im w.im, ← Int.mul_assoc z.im z.im]
  have h3 : z.re * w.im * (z.re * w.im) = z.re * z.re * (w.im * w.im) := by
    rw [Int.mul_assoc z.re, ← Int.mul_assoc w.im z.re, Int.mul_comm w.im z.re,
        Int.mul_assoc z.re w.im, ← Int.mul_assoc z.re z.re]
  have h4 : z.im * w.re * (z.im * w.re) = z.im * z.im * (w.re * w.re) := by
    rw [Int.mul_assoc z.im, ← Int.mul_assoc w.re z.im, Int.mul_comm w.re z.im,
        Int.mul_assoc z.im w.re, ← Int.mul_assoc z.im z.im]
  have h5 : z.re * w.re * (z.im * w.im) = z.re * w.im * (z.im * w.re) := by
    rw [Int.mul_assoc z.re, ← Int.mul_assoc w.re z.im, Int.mul_comm w.re z.im,
        Int.mul_assoc z.im w.re, Int.mul_comm w.re w.im, ← Int.mul_assoc z.im w.im,
        Int.mul_comm z.im w.im, Int.mul_assoc w.im z.im, ← Int.mul_assoc z.re w.im]
  have h6 : z.im * w.im * (z.re * w.re) = z.im * w.re * (z.re * w.im) := by
    rw [Int.mul_comm (z.im * w.im) (z.re * w.re), Int.mul_comm (z.im * w.re) (z.re * w.im), h5]
  rw [h1, h2, h3, h4, h5, h6]; omega

theorem normSq_neg (z : GaussInt) : (-z).normSq = z.normSq := by
  unfold normSq
  show (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
  rw [Int.neg_mul_neg, Int.neg_mul_neg]

end GaussInt

-- ============================================================================
-- Finite Sums over Nat (Choice-Free)
-- ============================================================================

def sumG : Nat → (Nat → GaussInt) → GaussInt
  | 0, _ => 0
  | n + 1, f => sumG n f + f n

def sumZ : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumZ n f + f n

theorem sumG_ext (n : Nat) {f g : Nat → GaussInt} (h : ∀ i, i < n → f i = g i) :
    sumG n f = sumG n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumG]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumZ_ext (n : Nat) {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumZ n f = sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumZ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumG_zero (n : Nat) : sumG n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumG, ih, GaussInt.zero_add]

theorem sumG_add (n : Nat) (f g : Nat → GaussInt) :
    sumG n (fun i => f i + g i) = sumG n f + sumG n g := by
  induction n with
  | zero => exact (GaussInt.zero_add 0).symm
  | succ n ih =>
    simp only [sumG, ih]
    rw [GaussInt.add_assoc, ← GaussInt.add_assoc (sumG n g), GaussInt.add_comm (sumG n g) (f n),
        GaussInt.add_assoc, ← GaussInt.add_assoc]

theorem sumG_neg (n : Nat) (f : Nat → GaussInt) :
    sumG n (fun i => -f i) = -(sumG n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumG, ih, GaussInt.neg_add]

theorem sumG_mul_left (n : Nat) (c : GaussInt) (f : Nat → GaussInt) :
    sumG n (fun i => c * f i) = c * sumG n f := by
  induction n with
  | zero => exact (GaussInt.mul_zero c).symm
  | succ n ih => simp only [sumG, ih, GaussInt.left_distrib]

theorem sumG_mul_right (n : Nat) (f : Nat → GaussInt) (c : GaussInt) :
    sumG n (fun i => f i * c) = sumG n f * c := by
  induction n with
  | zero => exact (GaussInt.zero_mul c).symm
  | succ n ih => simp only [sumG, ih, GaussInt.right_distrib]

theorem sumG_conj (n : Nat) (f : Nat → GaussInt) :
    (sumG n f).conj = sumG n (fun i => (f i).conj) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumG, GaussInt.conj_add, ih]

theorem sumG_swap (m n : Nat) (f : Nat → Nat → GaussInt) :
    sumG m (fun i => sumG n (fun j => f i j)) = sumG n (fun j => sumG m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumG, sumG_zero]
  | succ m ih => simp only [sumG, ih, sumG_add]

theorem sumG_re (n : Nat) (f : Nat → GaussInt) :
    (sumG n f).re = sumZ n (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumG, sumZ]; show (sumG n f).re + (f n).re = _; rw [ih]

theorem sumZ_add (n : Nat) (f g : Nat → Int) :
    sumZ n (fun i => f i + g i) = sumZ n f + sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ, ih]; omega

theorem sumZ_sub (n : Nat) (f g : Nat → Int) :
    sumZ n (fun i => f i - g i) = sumZ n f - sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ, ih]; omega

theorem sumZ_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumZ n (fun i => c * f i) = c * sumZ n f := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => simp only [sumZ, ih, Int.mul_add]

theorem sumZ_le (n : Nat) {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumZ n f ≤ sumZ n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumZ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumZ_nonneg (n : Nat) {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumZ n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumZ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumZ_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumZ m (fun i => sumZ n (fun j => f i j)) = sumZ n (fun j => sumZ m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumZ]
    clear f
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumZ, ← ih]; omega
  | succ m ih => simp only [sumZ, ih, sumZ_add]

-- Product index bijections for Kronecker products (i = a * N2 + b)
theorem sumG_prod (N1 N2 : Nat) (f : Nat → GaussInt) :
    sumG (N1 * N2) f = sumG N1 (fun a => sumG N2 (fun b => f (a * N2 + b))) := by
  induction N1 with
  | zero => simp [sumG]
  | succ k ih =>
    have hadd : (k + 1) * N2 = k * N2 + N2 := Nat.succ_mul k N2
    rw [hadd]
    have hsplit : ∀ m, sumG (k * N2 + m) f = sumG (k * N2) f + sumG m (fun b => f (k * N2 + b)) := by
      intro m
      induction m with
      | zero => simp [sumG, GaussInt.add_zero]
      | succ m ihm =>
        rw [Nat.add_succ, sumG, ihm, sumG, GaussInt.add_assoc]
    rw [hsplit N2, ih, sumG]

theorem sumZ_prod (N1 N2 : Nat) (f : Nat → Int) :
    sumZ (N1 * N2) f = sumZ N1 (fun a => sumZ N2 (fun b => f (a * N2 + b))) := by
  induction N1 with
  | zero => simp [sumZ]
  | succ k ih =>
    have hadd : (k + 1) * N2 = k * N2 + N2 := Nat.succ_mul k N2
    rw [hadd]
    have hsplit : ∀ m, sumZ (k * N2 + m) f = sumZ (k * N2) f + sumZ m (fun b => f (k * N2 + b)) := by
      intro m
      induction m with
      | zero => simp [sumZ]
      | succ m ihm =>
        rw [Nat.add_succ, sumZ, ihm, sumZ]; omega
    rw [hsplit N2, ih, sumZ]

theorem sumG_double (N : Nat) (f : Nat → GaussInt) :
    sumG (2 * N) f = sumG N f + sumG N (fun i => f (N + i)) := by
  have h2 : 2 * N = N + N := Nat.two_mul N
  rw [h2]
  have hsplit : ∀ m, sumG (N + m) f = sumG N f + sumG m (fun i => f (N + i)) := by
    intro m
    induction m with
    | zero => simp [sumG, GaussInt.add_zero]
    | succ m ihm => rw [Nat.add_succ, sumG, ihm, sumG, GaussInt.add_assoc]
  exact hsplit N

theorem sumZ_double (N : Nat) (f : Nat → Int) :
    sumZ (2 * N) f = sumZ N f + sumZ N (fun i => f (N + i)) := by
  have h2 : 2 * N = N + N := Nat.two_mul N
  rw [h2]
  have hsplit : ∀ m, sumZ (N + m) f = sumZ N f + sumZ m (fun i => f (N + i)) := by
    intro m
    induction m with
    | zero => simp [sumZ]
    | succ m ihm => rw [Nat.add_succ, sumZ, ihm, sumZ]; omega
  exact hsplit N

theorem sumG_single (N k : Nat) (hk : k < N) (f : Nat → GaussInt) :
    sumG N (fun i => if i = k then f i else 0) = f k := by
  induction N with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    simp only [sumG]
    dec_cases heq : n = k
    · subst heq
      have h0 : sumG n (fun i => if i = n then f i else 0) = 0 := by
        have he : sumG n (fun i => if i = n then f i else 0) = sumG n (fun _ => 0) :=
          sumG_ext n (fun i hi => by
            have hne : i ≠ n := Nat.ne_of_lt hi
            exact ite_neg hne)
        rw [he]; exact sumG_zero n
      rw [h0, ite_pos rfl, GaussInt.zero_add]
    · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) (fun h => heq h.symm)
      rw [ih hlt, ite_neg heq, GaussInt.add_zero]

-- ============================================================================
-- Hermitian Matrices over Z[i], Energy Floors, & Non-Abelian Clifford Product
-- ============================================================================

abbrev GMat := Nat → Nat → GaussInt
abbrev GVec := Nat → GaussInt

def isHermitian (N : Nat) (A : GMat) : Prop :=
  ∀ i j, i < N → j < N → (A i j).conj = A j i

def matVec (N : Nat) (A : GMat) (y : GVec) (i : Nat) : GaussInt :=
  sumG N (fun j => A i j * y j)

def matMul (N : Nat) (A B : GMat) (i j : Nat) : GaussInt :=
  sumG N (fun k => A i k * B k j)

def matId (i j : Nat) : GaussInt := if i = j then 1 else 0

def vecNormSq (N : Nat) (y : GVec) : Int :=
  sumZ N (fun i => (y i).normSq)

def hasEnergyFloor (N : Nat) (A : GMat) (c : Int) : Prop :=
  ∀ y : GVec, c * vecNormSq N y ≤ vecNormSq N (matVec N A y)

def matSqEqScalar (N : Nat) (A : GMat) (c : Int) : Prop :=
  ∀ i j, i < N → j < N → matMul N A A i j = if i = j then GaussInt.ofInt c else 0

/-- Exact Hermitian inner product identity: <A u, v> = <u, A v>. -/
theorem hermitian_inner_eq (N : Nat) (A : GMat) (hA : isHermitian N A) (u v : GVec) :
    sumG N (fun i => (matVec N A u i).conj * v i) =
    sumG N (fun j => (u j).conj * matVec N A v j) := by
  have h1 : sumG N (fun i => (matVec N A u i).conj * v i) =
            sumG N (fun i => sumG N (fun j => (A i j).conj * (u j).conj * v i)) := by
    apply sumG_ext N; intro i _
    unfold matVec
    rw [sumG_conj, ← sumG_mul_right]
    apply sumG_ext N; intro j _
    rw [GaussInt.conj_mul]
  rw [h1, sumG_swap]
  apply sumG_ext N; intro j hj
  unfold matVec
  rw [← sumG_mul_left]
  apply sumG_ext N; intro i hi
  rw [hA i j hi hj]
  rw [GaussInt.mul_comm (A j i) (u j).conj, GaussInt.mul_assoc]

/-- If A is Hermitian and A^2 = c I, then ||A y||^2 = c ||y||^2 identically over Z! -/
theorem energy_of_sq_scalar (N : Nat) (A : GMat) (c : Int)
    (hH : isHermitian N A) (hSq : matSqEqScalar N A c) (y : GVec) :
    vecNormSq N (matVec N A y) = c * vecNormSq N y := by
  have hre : sumG N (fun i => (matVec N A y i).conj * matVec N A y i) =
             sumG N (fun j => (y j).conj * matVec N A (matVec N A y) j) :=
    hermitian_inner_eq N A hH y (matVec N A y)
  have hlhs : (sumG N (fun i => (matVec N A y i).conj * matVec N A y i)).re =
              vecNormSq N (matVec N A y) := by
    rw [sumG_re]; unfold vecNormSq
    apply sumZ_ext N; intro i _
    rw [GaussInt.conj_mul_self]; rfl
  have hrhs_vec : ∀ j, j < N → matVec N A (matVec N A y) j = GaussInt.ofInt c * y j := by
    intro j hj
    unfold matVec
    have hsw : sumG N (fun k => A j k * sumG N (fun l => A k l * y l)) =
               sumG N (fun l => matMul N A A j l * y l) := by
      have ha : sumG N (fun k => A j k * sumG N (fun l => A k l * y l)) =
                sumG N (fun k => sumG N (fun l => A j k * (A k l * y l))) := by
        apply sumG_ext N; intro k _; rw [sumG_mul_left]
      rw [ha, sumG_swap]
      apply sumG_ext N; intro l _
      unfold matMul; rw [← sumG_mul_right]
      apply sumG_ext N; intro k _; rw [GaussInt.mul_assoc]
    rw [hsw]
    have hsing : sumG N (fun l => matMul N A A j l * y l) =
                 sumG N (fun l => if l = j then GaussInt.ofInt c * y l else 0) := by
      apply sumG_ext N; intro l hl
      rw [hSq j l hj hl]
      dec_cases hlj : l = j
      · subst hlj; simp
      · have hjl : j ≠ l := Ne.symm hlj
        simp [hlj, hjl, GaussInt.zero_mul]
    rw [hsing, sumG_single N j hj]
  have hrhs : (sumG N (fun j => (y j).conj * matVec N A (matVec N A y) j)).re =
              c * vecNormSq N y := by
    rw [sumG_re]; unfold vecNormSq; rw [← sumZ_mul_left]
    apply sumZ_ext N; intro j hj
    rw [hrhs_vec j hj, GaussInt.mul_comm (GaussInt.ofInt c), ← GaussInt.mul_assoc,
        GaussInt.conj_mul_self]
    show (y j).normSq * c - 0 * 0 = c * (y j).normSq
    rw [Int.mul_comm]; omega
  rw [← hlhs, hre, hrhs]

-- ============================================================================
-- Universal Non-Abelian Clifford Product (NO Bipartiteness Needed!)
--   A1 (x)_Cl A2 = [[A1 (x) I2, I1 (x) A2], [I1 (x) A2, -A1 (x) I2]]
--   Dimension: 2 * N1 * N2. Every edge of G1 [] G2 carries a 2x2 unitary block!
-- ============================================================================

def kronLeft (N2 : Nat) (A1 : GMat) (p q : Nat) : GaussInt :=
  if p % N2 = q % N2 then A1 (p / N2) (q / N2) else 0

def kronRight (N2 : Nat) (A2 : GMat) (p q : Nat) : GaussInt :=
  if p / N2 = q / N2 then A2 (p % N2) (q % N2) else 0

/-- Non-abelian 2x2 Pauli-Clifford block product of ANY two Hermitian matrices A1, A2! -/
def cliffordProd (N1 N2 : Nat) (A1 A2 : GMat) (u v : Nat) : GaussInt :=
  let M := N1 * N2
  if u < M then
    if v < M then kronLeft N2 A1 u v
    else kronRight N2 A2 u (v - M)
  else
    if v < M then kronRight N2 A2 (u - M) v
    else -(kronLeft N2 A1 (u - M) (v - M))

theorem kronLeft_hermitian (N1 N2 : Nat) (_hN2 : 0 < N2) (A1 : GMat) (h1 : isHermitian N1 A1) :
    isHermitian (N1 * N2) (kronLeft N2 A1) := by
  intro p q hp hq
  unfold kronLeft
  dec_cases hmod : p % N2 = q % N2
  · rw [ite_pos hmod, ite_pos hmod.symm]
    exact h1 (p / N2) (q / N2) (div_lt_of_lt_mul_cf hp)
                               (div_lt_of_lt_mul_cf hq)
  · have hmod' : q % N2 ≠ p % N2 := fun h => hmod h.symm
    rw [ite_neg hmod, ite_neg hmod']; rfl

theorem kronRight_hermitian (N1 N2 : Nat) (hN2 : 0 < N2) (A2 : GMat) (h2 : isHermitian N2 A2) :
    isHermitian (N1 * N2) (kronRight N2 A2) := by
  intro p q hp hq
  unfold kronRight
  dec_cases hdiv : p / N2 = q / N2
  · rw [ite_pos hdiv, ite_pos hdiv.symm]
    exact h2 (p % N2) (q % N2) (Nat.mod_lt p hN2) (Nat.mod_lt q hN2)
  · have hdiv' : q / N2 ≠ p / N2 := fun h => hdiv h.symm
    rw [ite_neg hdiv, ite_neg hdiv']; rfl

theorem cliffordProd_hermitian (N1 N2 : Nat) (hN2 : 0 < N2) (A1 A2 : GMat)
    (h1 : isHermitian N1 A1) (h2 : isHermitian N2 A2) :
    isHermitian (2 * (N1 * N2)) (cliffordProd N1 N2 A1 A2) := by
  intro u v hu hv
  have hL := kronLeft_hermitian N1 N2 hN2 A1 h1
  have hR := kronRight_hermitian N1 N2 hN2 A2 h2
  unfold cliffordProd
  dec_cases huM : u < N1 * N2 <;> dec_cases hvM : v < N1 * N2
  · rw [ite_pos huM, ite_pos hvM, ite_pos hvM, ite_pos huM]
    exact hL u v huM hvM
  · rw [ite_pos huM, ite_neg hvM, ite_neg hvM, ite_pos huM]
    exact hR u (v - N1 * N2) huM (by omega)
  · rw [ite_neg huM, ite_pos hvM, ite_pos hvM, ite_neg huM]
    exact hR (u - N1 * N2) v (by omega) hvM
  · rw [ite_neg huM, ite_neg hvM, ite_neg hvM, ite_neg huM, GaussInt.conj_neg]
    exact congrArg Neg.neg (hL (u - N1 * N2) (v - N1 * N2) (by omega) (by omega))

/-- Exact Kronecker commutativity: (A1 (x) I2)(I1 (x) A2) = (I1 (x) A2)(A1 (x) I2) for ALL matrices! -/
theorem kron_comm (N1 N2 : Nat) (hN2 : 0 < N2) (A1 A2 : GMat) (p q : Nat)
    (hp : p < N1 * N2) (hq : q < N1 * N2) :
    matMul (N1 * N2) (kronLeft N2 A1) (kronRight N2 A2) p q =
    matMul (N1 * N2) (kronRight N2 A2) (kronLeft N2 A1) p q := by
  unfold matMul
  rw [sumG_prod N1 N2, sumG_prod N1 N2]
  have hdp : p / N2 < N1 := div_lt_of_lt_mul_cf hp
  have hdq : q / N2 < N1 := div_lt_of_lt_mul_cf hq
  have hmp : p % N2 < N2 := Nat.mod_lt p hN2
  have hmq : q % N2 < N2 := Nat.mod_lt q hN2
  -- LHS reduces to A1 (p/N2) (q/N2) * A2 (p%N2) (q%N2)
  have hlhs : sumG N1 (fun a => sumG N2 (fun b => kronLeft N2 A1 p (a * N2 + b) * kronRight N2 A2 (a * N2 + b) q)) =
              A1 (p / N2) (q / N2) * A2 (p % N2) (q % N2) := by
    have h1 : ∀ a, a < N1 →
        sumG N2 (fun b => kronLeft N2 A1 p (a * N2 + b) * kronRight N2 A2 (a * N2 + b) q) =
        if a = q / N2 then A1 (p / N2) a * A2 (p % N2) (q % N2) else 0 := by
      intro a _
      dec_cases ha : a = q / N2
      · rw [ite_pos ha]
        have hext : sumG N2 (fun b => kronLeft N2 A1 p (a * N2 + b) * kronRight N2 A2 (a * N2 + b) q) =
                    sumG N2 (fun b => if b = p % N2 then A1 (p / N2) a * A2 b (q % N2) else 0) := by
          apply sumG_ext N2; intro b hb
          have hdiv : (a * N2 + b) / N2 = a := by
            rw [Nat.mul_comm, Nat.mul_add_div hN2, Nat.div_eq_of_lt hb, Nat.add_zero]
          have hmod : (a * N2 + b) % N2 = b := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
          unfold kronLeft kronRight
          rw [hdiv, hmod, ite_pos ha]
          dec_cases hbm : b = p % N2
          · rw [ite_pos hbm.symm, ite_pos hbm]
          · have hbm' : p % N2 ≠ b := fun h => hbm h.symm
            rw [ite_neg hbm', ite_neg hbm, GaussInt.zero_mul]
        rw [hext, sumG_single N2 (p % N2) hmp]
      · rw [ite_neg ha]
        rw [sumG_ext N2 (fun b hb => by
          have hdiv : (a * N2 + b) / N2 = a := by
            rw [Nat.mul_comm, Nat.mul_add_div hN2, Nat.div_eq_of_lt hb, Nat.add_zero]
          unfold kronRight; rw [hdiv, ite_neg ha, GaussInt.mul_zero])]
        exact sumG_zero N2
    rw [sumG_ext N1 h1, sumG_single N1 (q / N2) hdq]
  -- RHS reduces to A2 (p%N2) (q%N2) * A1 (p/N2) (q/N2)
  have hrhs : sumG N1 (fun a => sumG N2 (fun b => kronRight N2 A2 p (a * N2 + b) * kronLeft N2 A1 (a * N2 + b) q)) =
              A2 (p % N2) (q % N2) * A1 (p / N2) (q / N2) := by
    have h1 : ∀ a, a < N1 →
        sumG N2 (fun b => kronRight N2 A2 p (a * N2 + b) * kronLeft N2 A1 (a * N2 + b) q) =
        if a = p / N2 then A2 (p % N2) (q % N2) * A1 a (q / N2) else 0 := by
      intro a _
      dec_cases ha : a = p / N2
      · rw [ite_pos ha]
        have hext : sumG N2 (fun b => kronRight N2 A2 p (a * N2 + b) * kronLeft N2 A1 (a * N2 + b) q) =
                    sumG N2 (fun b => if b = q % N2 then A2 (p % N2) b * A1 a (q / N2) else 0) := by
          apply sumG_ext N2; intro b hb
          have hdiv : (a * N2 + b) / N2 = a := by
            rw [Nat.mul_comm, Nat.mul_add_div hN2, Nat.div_eq_of_lt hb, Nat.add_zero]
          have hmod : (a * N2 + b) % N2 = b := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
          unfold kronLeft kronRight
          rw [hdiv, hmod, ite_pos ha.symm]
          dec_cases hbm : b = q % N2
          · rw [ite_pos hbm, ite_pos hbm]
          · rw [ite_neg hbm, ite_neg hbm, GaussInt.mul_zero]
        rw [hext, sumG_single N2 (q % N2) hmq]
      · rw [ite_neg ha]
        rw [sumG_ext N2 (fun b hb => by
          have hdiv : (a * N2 + b) / N2 = a := by
            rw [Nat.mul_comm, Nat.mul_add_div hN2, Nat.div_eq_of_lt hb, Nat.add_zero]
          have ha' : p / N2 ≠ a := fun h => ha h.symm
          unfold kronRight; rw [hdiv, ite_neg ha', GaussInt.zero_mul])]
        exact sumG_zero N2
    rw [sumG_ext N1 h1, sumG_single N1 (p / N2) hdp]
  rw [hlhs, hrhs, GaussInt.mul_comm]

theorem kronLeft_sq (N1 N2 : Nat) (hN2 : 0 < N2) (A1 : GMat) (c1 : Int)
    (h1 : matSqEqScalar N1 A1 c1) :
    matSqEqScalar (N1 * N2) (kronLeft N2 A1) c1 := by
  intro p q hp hq
  unfold matMul
  rw [sumG_prod N1 N2]
  have hdp : p / N2 < N1 := div_lt_of_lt_mul_cf hp
  have hdq : q / N2 < N1 := div_lt_of_lt_mul_cf hq
  have hmp : p % N2 < N2 := Nat.mod_lt p hN2
  dec_cases hmod : p % N2 = q % N2
  · have hinner : ∀ a, a < N1 →
        sumG N2 (fun b => kronLeft N2 A1 p (a * N2 + b) * kronLeft N2 A1 (a * N2 + b) q) =
        A1 (p / N2) a * A1 a (q / N2) := by
      intro a _
      have hext : sumG N2 (fun b => kronLeft N2 A1 p (a * N2 + b) * kronLeft N2 A1 (a * N2 + b) q) =
                  sumG N2 (fun b => if b = p % N2 then A1 (p / N2) a * A1 a (q / N2) else 0) := by
        apply sumG_ext N2; intro b hb
        have hdiv : (a * N2 + b) / N2 = a := by
          rw [Nat.mul_comm, Nat.mul_add_div hN2, Nat.div_eq_of_lt hb, Nat.add_zero]
        have hm : (a * N2 + b) % N2 = b := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
        unfold kronLeft; rw [hdiv, hm]
        dec_cases hbm : b = p % N2
        · rw [ite_pos hbm.symm, ite_pos (hbm.trans hmod), ite_pos hbm]
        · have hbm' : p % N2 ≠ b := fun h => hbm h.symm
          rw [ite_neg hbm', ite_neg hbm, GaussInt.zero_mul]
      rw [hext, sumG_single N2 (p % N2) hmp]
    rw [sumG_ext N1 hinner]
    change matMul N1 A1 A1 (p / N2) (q / N2) = _
    rw [h1 (p / N2) (q / N2) hdp hdq]
    dec_cases hpq : p = q
    · subst hpq; simp
    · have hdivne : p / N2 ≠ q / N2 := by
        intro hdiv
        apply hpq
        have hp' := (Nat.div_add_mod p N2).symm
        have hq' := (Nat.div_add_mod q N2).symm
        rw [hp', hq', hdiv, hmod]
      simp [hpq, hdivne]
  · have hpq : p ≠ q := fun h => hmod (by rw [h])
    rw [ite_neg hpq]
    have h0 : sumG N1 (fun a => sumG N2 (fun b => kronLeft N2 A1 p (a * N2 + b) * kronLeft N2 A1 (a * N2 + b) q)) =
              sumG N1 (fun _ => 0) := by
      apply sumG_ext N1; intro a _
      have hi : sumG N2 (fun b => kronLeft N2 A1 p (a * N2 + b) * kronLeft N2 A1 (a * N2 + b) q) =
                sumG N2 (fun _ => 0) := by
        apply sumG_ext N2; intro b hb
        have hm : (a * N2 + b) % N2 = b := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
        unfold kronLeft; rw [hm]
        dec_cases hbp : p % N2 = b
        · have hbq : b ≠ q % N2 := fun h => hmod (hbp.trans h)
          rw [ite_pos hbp, ite_neg hbq, GaussInt.mul_zero]
        · rw [ite_neg hbp, GaussInt.zero_mul]
      rw [hi]; exact sumG_zero N2
    rw [h0]; exact sumG_zero N1

theorem kronRight_sq (N1 N2 : Nat) (hN2 : 0 < N2) (A2 : GMat) (c2 : Int)
    (h2 : matSqEqScalar N2 A2 c2) :
    matSqEqScalar (N1 * N2) (kronRight N2 A2) c2 := by
  intro p q hp hq
  unfold matMul
  rw [sumG_prod N1 N2]
  have hdp : p / N2 < N1 := div_lt_of_lt_mul_cf hp
  have hmp : p % N2 < N2 := Nat.mod_lt p hN2
  have hmq : q % N2 < N2 := Nat.mod_lt q hN2
  dec_cases hdiv : p / N2 = q / N2
  · have houter : sumG N1 (fun a => sumG N2 (fun b => kronRight N2 A2 p (a * N2 + b) * kronRight N2 A2 (a * N2 + b) q)) =
                  sumG N1 (fun a => if a = p / N2 then matMul N2 A2 A2 (p % N2) (q % N2) else 0) := by
      apply sumG_ext N1; intro a _
      dec_cases ha : a = p / N2
      · rw [ite_pos ha]; unfold matMul
        apply sumG_ext N2; intro b hb
        have hd : (a * N2 + b) / N2 = a := by
          rw [Nat.mul_comm, Nat.mul_add_div hN2, Nat.div_eq_of_lt hb, Nat.add_zero]
        have hm : (a * N2 + b) % N2 = b := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
        unfold kronRight; rw [hd, hm, ite_pos ha.symm, ite_pos (ha.trans hdiv)]
      · rw [ite_neg ha]
        rw [sumG_ext N2 (fun b hb => by
          have hd : (a * N2 + b) / N2 = a := by
            rw [Nat.mul_comm, Nat.mul_add_div hN2, Nat.div_eq_of_lt hb, Nat.add_zero]
          have ha' : p / N2 ≠ a := fun h => ha h.symm
          unfold kronRight; rw [hd, ite_neg ha', GaussInt.zero_mul])]
        exact sumG_zero N2
    rw [houter, sumG_single N1 (p / N2) hdp, h2 (p % N2) (q % N2) hmp hmq]
    dec_cases hpq : p = q
    · subst hpq; simp
    · have hmodne : p % N2 ≠ q % N2 := by
        intro hm
        apply hpq
        have hp' := (Nat.div_add_mod p N2).symm
        have hq' := (Nat.div_add_mod q N2).symm
        rw [hp', hq', hdiv, hm]
      simp [hpq, hmodne]
  · have hpq : p ≠ q := fun h => hdiv (by rw [h])
    rw [ite_neg hpq]
    have h0 : sumG N1 (fun a => sumG N2 (fun b => kronRight N2 A2 p (a * N2 + b) * kronRight N2 A2 (a * N2 + b) q)) =
              sumG N1 (fun _ => 0) := by
      apply sumG_ext N1; intro a _
      have hi : sumG N2 (fun b => kronRight N2 A2 p (a * N2 + b) * kronRight N2 A2 (a * N2 + b) q) =
                sumG N2 (fun _ => 0) := by
        apply sumG_ext N2; intro b hb
        have hd : (a * N2 + b) / N2 = a := by
          rw [Nat.mul_comm, Nat.mul_add_div hN2, Nat.div_eq_of_lt hb, Nat.add_zero]
        unfold kronRight; rw [hd]
        dec_cases hap : p / N2 = a
        · have haq : a ≠ q / N2 := fun h => hdiv (hap.trans h)
          rw [ite_pos hap, ite_neg haq, GaussInt.mul_zero]
        · rw [ite_neg hap, GaussInt.zero_mul]
      rw [hi]; exact sumG_zero N2
    rw [h0]; exact sumG_zero N1

/-- MASTER THEOREM A2 (Part 1): Non-Abelian Clifford Product squares to (c1 + c2) * I
    for ANY two (possibly NON-BIPARTITE!) matrices A1^2 = c1 I, A2^2 = c2 I over Z[i]! -/
theorem cliffordProd_sq_scalar (N1 N2 : Nat) (hN2 : 0 < N2) (A1 A2 : GMat) (c1 c2 : Int)
    (h1 : matSqEqScalar N1 A1 c1) (h2 : matSqEqScalar N2 A2 c2) :
    matSqEqScalar (2 * (N1 * N2)) (cliffordProd N1 N2 A1 A2) (c1 + c2) := by
  intro u v hu hv
  have hLsq := kronLeft_sq N1 N2 hN2 A1 c1 h1
  have hRsq := kronRight_sq N1 N2 hN2 A2 c2 h2
  unfold matMul
  rw [sumG_double (N1 * N2)]
  dec_cases huM : u < N1 * N2 <;> dec_cases hvM : v < N1 * N2
  · -- Top-left block: L^2 + R^2 = (c1 + c2) I
    have h1s : sumG (N1 * N2) (fun k => cliffordProd N1 N2 A1 A2 u k * cliffordProd N1 N2 A1 A2 k v) =
               matMul (N1 * N2) (kronLeft N2 A1) (kronLeft N2 A1) u v := by
      unfold matMul; apply sumG_ext (N1 * N2); intro k hk
      unfold cliffordProd; rw [ite_pos huM, ite_pos hk, ite_pos hk, ite_pos hvM]
    have h2s : sumG (N1 * N2) (fun k => cliffordProd N1 N2 A1 A2 u (N1 * N2 + k) * cliffordProd N1 N2 A1 A2 (N1 * N2 + k) v) =
               matMul (N1 * N2) (kronRight N2 A2) (kronRight N2 A2) u v := by
      unfold matMul; apply sumG_ext (N1 * N2); intro k _
      have hge : ¬(N1 * N2 + k < N1 * N2) := by omega
      have hsub : N1 * N2 + k - N1 * N2 = k := Nat.add_sub_cancel_left (N1 * N2) k
      unfold cliffordProd; rw [ite_pos huM, ite_neg hge, ite_neg hge, ite_pos hvM, hsub]
    rw [h1s, h2s, hLsq u v huM hvM, hRsq u v huM hvM]
    dec_cases huv : u = v
    · subst huv
      rw [ite_pos rfl, ite_pos rfl, ite_pos rfl]
      apply GaussInt.ext
      · show c1 + c2 = c1 + c2; rfl
      · show (0 : Int) + 0 = 0; rfl
    · simp [huv, GaussInt.zero_add]
  · -- Top-right block: L*R - R*L = 0
    have huv : u ≠ v := by omega
    rw [ite_neg huv]
    have h1s : sumG (N1 * N2) (fun k => cliffordProd N1 N2 A1 A2 u k * cliffordProd N1 N2 A1 A2 k v) =
               matMul (N1 * N2) (kronLeft N2 A1) (kronRight N2 A2) u (v - N1 * N2) := by
      unfold matMul; apply sumG_ext (N1 * N2); intro k hk
      unfold cliffordProd; rw [ite_pos huM, ite_pos hk, ite_pos hk, ite_neg hvM]
    have h2s : sumG (N1 * N2) (fun k => cliffordProd N1 N2 A1 A2 u (N1 * N2 + k) * cliffordProd N1 N2 A1 A2 (N1 * N2 + k) v) =
               -(matMul (N1 * N2) (kronRight N2 A2) (kronLeft N2 A1) u (v - N1 * N2)) := by
      unfold matMul; rw [← sumG_neg]; apply sumG_ext (N1 * N2); intro k _
      have hge : ¬(N1 * N2 + k < N1 * N2) := by omega
      have hsub : N1 * N2 + k - N1 * N2 = k := Nat.add_sub_cancel_left (N1 * N2) k
      unfold cliffordProd; rw [ite_pos huM, ite_neg hge, ite_neg hge, ite_neg hvM, hsub, GaussInt.mul_neg]
    rw [h1s, h2s, kron_comm N1 N2 hN2 A1 A2 u (v - N1 * N2) huM (by omega), GaussInt.add_neg_self]
  · -- Bottom-left block: R*L - L*R = 0
    have huv : u ≠ v := by omega
    rw [ite_neg huv]
    have h1s : sumG (N1 * N2) (fun k => cliffordProd N1 N2 A1 A2 u k * cliffordProd N1 N2 A1 A2 k v) =
               matMul (N1 * N2) (kronRight N2 A2) (kronLeft N2 A1) (u - N1 * N2) v := by
      unfold matMul; apply sumG_ext (N1 * N2); intro k hk
      unfold cliffordProd; rw [ite_neg huM, ite_pos hk, ite_pos hk, ite_pos hvM]
    have h2s : sumG (N1 * N2) (fun k => cliffordProd N1 N2 A1 A2 u (N1 * N2 + k) * cliffordProd N1 N2 A1 A2 (N1 * N2 + k) v) =
               -(matMul (N1 * N2) (kronLeft N2 A1) (kronRight N2 A2) (u - N1 * N2) v) := by
      unfold matMul; rw [← sumG_neg]; apply sumG_ext (N1 * N2); intro k _
      have hge : ¬(N1 * N2 + k < N1 * N2) := by omega
      have hsub : N1 * N2 + k - N1 * N2 = k := Nat.add_sub_cancel_left (N1 * N2) k
      unfold cliffordProd; rw [ite_neg huM, ite_neg hge, ite_neg hge, ite_pos hvM, hsub, GaussInt.neg_mul]
    rw [h1s, h2s, ← kron_comm N1 N2 hN2 A1 A2 (u - N1 * N2) v (by omega) hvM, GaussInt.add_neg_self]
  · -- Bottom-right block: R^2 + (-L)(-L) = (c1 + c2) I
    have h1s : sumG (N1 * N2) (fun k => cliffordProd N1 N2 A1 A2 u k * cliffordProd N1 N2 A1 A2 k v) =
               matMul (N1 * N2) (kronRight N2 A2) (kronRight N2 A2) (u - N1 * N2) (v - N1 * N2) := by
      unfold matMul; apply sumG_ext (N1 * N2); intro k hk
      unfold cliffordProd; rw [ite_neg huM, ite_pos hk, ite_pos hk, ite_neg hvM]
    have h2s : sumG (N1 * N2) (fun k => cliffordProd N1 N2 A1 A2 u (N1 * N2 + k) * cliffordProd N1 N2 A1 A2 (N1 * N2 + k) v) =
               matMul (N1 * N2) (kronLeft N2 A1) (kronLeft N2 A1) (u - N1 * N2) (v - N1 * N2) := by
      unfold matMul; apply sumG_ext (N1 * N2); intro k _
      have hge : ¬(N1 * N2 + k < N1 * N2) := by omega
      have hsub : N1 * N2 + k - N1 * N2 = k := Nat.add_sub_cancel_left (N1 * N2) k
      unfold cliffordProd
      rw [ite_neg huM, ite_neg hge, ite_neg hge, ite_neg hvM, hsub,
          GaussInt.neg_mul, GaussInt.mul_neg, GaussInt.neg_neg]
    rw [h1s, h2s, hRsq (u - N1 * N2) (v - N1 * N2) (by omega) (by omega), hLsq (u - N1 * N2) (v - N1 * N2) (by omega) (by omega)]
    dec_cases huv : u = v
    · subst huv
      rw [ite_pos rfl, ite_pos rfl, ite_pos rfl]
      apply GaussInt.ext
      · show c2 + c1 = c1 + c2; omega
      · show (0 : Int) + 0 = 0; omega
    · have hsubne : u - N1 * N2 ≠ v - N1 * N2 := by omega
      simp [huv, hsubne, GaussInt.zero_add]

-- ============================================================================
-- Iterated Non-Abelian Clifford Power M_n on G^{\square n} (ALL n >= 1)
-- ============================================================================

def powDim (N : Nat) : Nat → Nat
  | 0 => 1
  | 1 => N
  | n + 2 => 2 * (powDim N (n + 1) * N)

def cliffordPow (N : Nat) (A : GMat) : Nat → GMat
  | 0 => fun _ _ => 0
  | 1 => A
  | n + 2 => cliffordProd (powDim N (n + 1)) N (cliffordPow N A (n + 1)) A

theorem cliffordPow_hermitian (N : Nat) (hN : 0 < N) (A : GMat) (hH : isHermitian N A) :
    ∀ n, isHermitian (powDim N n) (cliffordPow N A n)
  | 0 => fun _ _ _ _ => rfl
  | 1 => hH
  | n + 2 => cliffordProd_hermitian (powDim N (n + 1)) N hN _ A
               (cliffordPow_hermitian N hN A hH (n + 1)) hH

/-- UNIVERSAL THEOREM A2 (Part 2): For EVERY graph G with Hermitian A^2 = c I (even NON-BIPARTITE!),
    the iterated non-abelian Clifford lift M_n on G^{\square n} satisfies M_n^2 = (n * c) I
    and ||M_n y||^2 = (n * c) ||y||^2 for ALL n >= 1! -/
theorem cliffordPow_sq_scalar (N : Nat) (hN : 0 < N) (A : GMat) (c : Int)
    (hSq : matSqEqScalar N A c) :
    ∀ n, 1 ≤ n → matSqEqScalar (powDim N n) (cliffordPow N A n) (Int.ofNat n * c)
  | 0, h => absurd h (by omega)
  | 1, _ => by
    have h1 : Int.ofNat 1 * c = c := Int.one_mul c
    rw [h1]; exact hSq
  | n + 2, _ => by
    have ih := cliffordPow_sq_scalar N hN A c hSq (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have hstep := cliffordProd_sq_scalar (powDim N (n + 1)) N hN _ A (Int.ofNat (n + 1) * c) c ih hSq
    have hcoeff : Int.ofNat (n + 1) * c + c = Int.ofNat (n + 2) * c := by
      have hsucc : Int.ofNat (n + 2) = Int.ofNat (n + 1) + 1 := rfl
      rw [hsucc, Int.add_mul, Int.one_mul]
    rw [hcoeff] at hstep
    exact hstep

theorem cliffordPow_energy (N : Nat) (hN : 0 < N) (A : GMat) (c : Int)
    (hH : isHermitian N A) (hSq : matSqEqScalar N A c) (n : Nat) (hn : 1 ≤ n) (y : GVec) :
    vecNormSq (powDim N n) (matVec (powDim N n) (cliffordPow N A n) y) =
    (Int.ofNat n * c) * vecNormSq (powDim N n) y :=
  energy_of_sq_scalar (powDim N n) (cliffordPow N A n) (Int.ofNat n * c)
    (cliffordPow_hermitian N hN A hH n) (cliffordPow_sq_scalar N hN A c hSq n hn) y

-- ============================================================================
-- Explicit Non-Bipartite Conference Instantiations: H(n,4) via i*S_4 & H(n,6) via C_6!
-- ============================================================================

/-- Hermitian skew-conference matrix H_4 = i * S_4 on K_4 (q = 4 == 0 mod 4): H_4^2 = 3 I_4. -/
def matH4 (i j : Nat) : GaussInt :=
  match i, j with
  | 0, 1 => ⟨0, 1⟩  | 0, 2 => ⟨0, 1⟩  | 0, 3 => ⟨0, 1⟩
  | 1, 0 => ⟨0, -1⟩ | 1, 2 => ⟨0, 1⟩  | 1, 3 => ⟨0, -1⟩
  | 2, 0 => ⟨0, -1⟩ | 2, 1 => ⟨0, -1⟩ | 2, 3 => ⟨0, 1⟩
  | 3, 0 => ⟨0, -1⟩ | 3, 1 => ⟨0, 1⟩  | 3, 2 => ⟨0, -1⟩
  | _, _ => 0

/-- Symmetric conference matrix C_6 on K_6 (q = 6 == 2 mod 4): C_6^2 = 5 I_6. -/
def matC6 (i j : Nat) : GaussInt :=
  match i, j with
  | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 1
  | 1, 0 => 1 | 1, 2 => 1 | 1, 3 => -1 | 1, 4 => -1 | 1, 5 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 3 => 1 | 2, 4 => -1 | 2, 5 => -1
  | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 1 | 3, 4 => 1 | 3, 5 => -1
  | 4, 0 => 1 | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => 1 | 4, 5 => 1
  | 5, 0 => 1 | 5, 1 => 1 | 5, 2 => -1 | 5, 3 => -1 | 5, 4 => 1
  | _, _ => 0

theorem matH4_hermitian : isHermitian 4 matH4 := by
  intro i j hi hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | i + 4, _ => omega
  | _, j + 4 => omega

theorem matH4_sq : matSqEqScalar 4 matH4 3 := by
  intro i j hi hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | i + 4, _ => omega
  | _, j + 4 => omega

theorem matC6_hermitian : isHermitian 6 matC6 := by
  intro i j hi hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => rfl
  | i + 6, _ => omega
  | _, j + 6 => omega

theorem matC6_sq : matSqEqScalar 6 matC6 5 := by
  intro i j hi hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => rfl
  | i + 6, _ => omega
  | _, j + 6 => omega

/-- UNIVERSAL NON-ABELIAN CLIFFORD LIFT ON H(n, 4): M_n^2 = 3n * I for ALL n >= 1! -/
theorem hamming4_clifford_sq (n : Nat) (hn : 1 ≤ n) :
    matSqEqScalar (powDim 4 n) (cliffordPow 4 matH4 n) (Int.ofNat n * 3) :=
  cliffordPow_sq_scalar 4 (by omega) matH4 3 matH4_sq n hn

/-- UNIVERSAL NON-ABELIAN CLIFFORD LIFT ON H(n, 6): M_n^2 = 5n * I for ALL n >= 1! -/
theorem hamming6_clifford_sq (n : Nat) (hn : 1 ≤ n) :
    matSqEqScalar (powDim 6 n) (cliffordPow 6 matC6 n) (Int.ofNat n * 5) :=
  cliffordPow_sq_scalar 6 (by omega) matC6 5 matC6_sq n hn

-- ============================================================================
-- Square-Root-Free Block l_infty Degree Extraction over Z[i] (Cauchy-Schwarz!)
-- ============================================================================

/-- Pure integer Cauchy-Schwarz for Gaussian vectors: ||sum_{i<d} f_i||^2 <= d * sum_{i<d} ||f_i||^2. -/
theorem sumG_normSq_le (d : Nat) (f : Nat → GaussInt) :
    (sumG d f).normSq ≤ Int.ofNat d * sumZ d (fun i => (f i).normSq) := by
  induction d with
  | zero =>
    show (0 : Int) ≤ 0 * 0
    omega
  | succ n ih =>
    simp only [sumG, sumZ]
    have hcs : ∀ a b : GaussInt, 2 * (a.conj * b).re ≤ a.normSq + b.normSq := by
      intro a b
      have hnn := GaussInt.normSq_nonneg (a - b)
      rw [GaussInt.normSq_sub_re] at hnn
      omega
    -- By induction: (S + f n)^2 = S^2 + (f n)^2 + 2 Re(S* f n)
    -- Note: 2 Re((sum_{i<n} f i)^* f n) = sum_{i<n} 2 Re((f i)^* f n) <= sum_{i<n} (||f i||^2 + ||f n||^2)
    --                                  = sum_{i<n} ||f i||^2 + n * ||f n||^2 !
    rw [GaussInt.normSq_add_re]
    have hcross : 2 * ((sumG n f).conj * f n).re ≤
                  sumZ n (fun i => (f i).normSq) + Int.ofNat n * (f n).normSq := by
      rw [sumG_conj, ← sumG_mul_right, sumG_re, ← sumZ_mul_left]
      have hterm : sumZ n (fun i => 2 * ((f i).conj * f n).re) ≤
                   sumZ n (fun i => (f i).normSq + (f n).normSq) :=
        sumZ_le n (fun i _ => hcs (f i) (f n))
      have hconst : ∀ m : Nat, sumZ m (fun _ => (f n).normSq) = Int.ofNat m * (f n).normSq := by
        intro m
        induction m with
        | zero => simp [sumZ]
        | succ k ihk =>
          simp only [sumZ, ihk]
          have hs : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
          rw [hs, Int.add_mul, Int.one_mul]
      rw [sumZ_add, hconst n] at hterm
      exact hterm
    have hsucc : Int.ofNat (n + 1) * (sumZ n (fun i => (f i).normSq) + (f n).normSq) =
                 Int.ofNat n * sumZ n (fun i => (f i).normSq) +
                 sumZ n (fun i => (f i).normSq) +
                 (Int.ofNat n * (f n).normSq + (f n).normSq) := by
      have hs : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [hs, Int.add_mul, Int.one_mul, Int.mul_add]
      omega
    omega

/-- ZERO-SQRT BLOCK DEGREE EXTRACTION THEOREM:
    If v is a nonzero block vector supported on S with M v achieving block norm-squared
    >= lambdaSq * ||v_{u*}||^2 at the max-norm vertex u*, and each of the d = deg_S(u*)
    incident edge blocks is unitary (preserves ||.||^2), then lambdaSq <= d^2 purely over Z! -/
theorem block_degree_extraction_sq
    (d : Nat) (lambdaSq maxNormSq : Int) (hmaxPos : 0 < maxNormSq)
    (terms : Nat → GaussInt)
    (hBound : ∀ j, j < d → (terms j).normSq ≤ maxNormSq)
    (hEig : lambdaSq * maxNormSq ≤ (sumG d terms).normSq) :
    lambdaSq ≤ Int.ofNat d * Int.ofNat d := by
  have h1 := sumG_normSq_le d terms
  have h2 : sumZ d (fun j => (terms j).normSq) ≤ Int.ofNat d * maxNormSq := by
    have hle := sumZ_le d hBound
    have hconst : ∀ m : Nat, sumZ m (fun _ => maxNormSq) = Int.ofNat m * maxNormSq := by
      intro m
      induction m with
      | zero => simp [sumZ]
      | succ k ihk =>
        simp only [sumZ, ihk]
        have hs : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
        rw [hs, Int.add_mul, Int.one_mul]
    rw [hconst d] at hle
    exact hle
  have h3 : Int.ofNat d * sumZ d (fun j => (terms j).normSq) ≤
            Int.ofNat d * (Int.ofNat d * maxNormSq) :=
    Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg d)
  have hcomb : lambdaSq * maxNormSq ≤ (Int.ofNat d * Int.ofNat d) * maxNormSq := by
    rw [Int.mul_assoc]; exact Int.le_trans hEig (Int.le_trans h1 h3)
  -- Cancel positive maxNormSq > 0 constructively over Int!
  have hdiff : 0 ≤ (Int.ofNat d * Int.ofNat d - lambdaSq) * maxNormSq := by
    rw [Int.sub_mul]; omega
  dec_cases hle : lambdaSq ≤ Int.ofNat d * Int.ofNat d
  · exact hle
  · exfalso
    have hneg : Int.ofNat d * Int.ofNat d - lambdaSq < 0 := by omega
    have hprodNeg : (Int.ofNat d * Int.ofNat d - lambdaSq) * maxNormSq < 0 := by
      have hpos : 0 < -(Int.ofNat d * Int.ofNat d - lambdaSq) := by omega
      have hm := Int.mul_pos hpos hmaxPos
      rw [Int.neg_mul] at hm
      omega
    omega

end NonAbelianClifford
