/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

Choice-free integer polynomial ring Z[x] and mod-2 parity / Gauss primitive-content
divisibility engine (Lean 4 core Init only, zero Mathlib, zero Classical.choice).
-/

namespace EquiangularParity

/-! ## 1. Finite Integer Sums -/

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_zero (f : Nat → Int) : sumInt 0 f = 0 := rfl

theorem sumInt_succ (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = sumInt n f + f n := rfl

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumInt_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) :
    sumInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    omega

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt_succ, ih]
    omega

theorem sumInt_neg (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => -f i) = -sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt_succ, ih]
    omega

theorem sumInt_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt_succ, ih, Int.mul_add]

theorem sumInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt_succ, ih, Int.add_mul]

theorem sumInt_extend {n m : Nat} {f : Nat → Int} (hnm : n ≤ m)
    (hzero : ∀ i, n ≤ i → i < m → f i = 0) :
    sumInt m f = sumInt n f := by
  induction m with
  | zero =>
    have hn : n = 0 := Nat.le_zero.mp hnm
    subst hn; rfl
  | succ m ih =>
    cases Nat.eq_or_lt_of_le hnm with
    | inl heq => subst heq; rfl
    | inr hlt =>
      have hle : n ≤ m := Nat.le_of_lt_succ hlt
      rw [sumInt_succ, hzero m hle (Nat.lt_succ_self m), Int.add_zero]
      exact ih hle (fun i hi1 hi2 => hzero i hi1 (Nat.lt_succ_of_lt hi2))

theorem sumInt_dvd {d : Int} {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → d ∣ f i) : d ∣ sumInt n f := by
  induction n with
  | zero => exact Int.dvd_zero d
  | succ n ih =>
    rw [sumInt_succ]
    exact Int.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    symm
    exact sumInt_eq_zero (fun _ _ => rfl)
  | succ m ih =>
    simp only [sumInt_succ, ih]
    rw [← sumInt_add]

theorem sumInt_rev (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => f (n - 1 - i)) = sumInt n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumInt_succ]
    have hlast : n + 1 - 1 - n = 0 := by omega
    rw [hlast]
    have hshift :
        sumInt n (fun i => f (n + 1 - 1 - i)) = sumInt n (fun i => f ((n - 1 - i) + 1)) := by
      apply sumInt_congr
      intro i hi
      congr 1
      omega
    rw [hshift, ih (fun k => f (k + 1))]
    clear ih hshift hlast
    induction n with
    | zero => simp [sumInt]
    | succ k ihk =>
      simp only [sumInt_succ] at ihk ⊢
      omega

theorem sumInt_split_at {n k : Nat} (hk : k < n) (f : Nat → Int) :
    sumInt n f = sumInt k f + f k + sumInt (n - k - 1) (fun j => f (k + 1 + j)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq =>
      subst heq
      have hsub : k + 1 - k - 1 = 0 := by omega
      rw [hsub, sumInt_zero, Int.add_zero, sumInt_succ]
    | inr hlt =>
      have hsub : n + 1 - k - 1 = (n - k - 1) + 1 := by omega
      rw [hsub, sumInt_succ, sumInt_succ, ih hlt]
      have hidx : k + 1 + (n - k - 1) = n := by omega
      rw [hidx]
      omega

theorem sumInt_cauchy_assoc (k : Nat) (a b c : Nat → Int) :
    sumInt (k + 1) (fun i => sumInt (i + 1) (fun j => a j * b (i - j)) * c (k - i)) =
    sumInt (k + 1) (fun j => a j * sumInt (k - j + 1) (fun r => b r * c (k - j - r))) := by
  have h1 :
      sumInt (k + 1) (fun i => sumInt (i + 1) (fun j => a j * b (i - j)) * c (k - i)) =
      sumInt (k + 1) (fun i => sumInt (k + 1) (fun j =>
        if j ≤ i then a j * b (i - j) * c (k - i) else 0)) := by
    apply sumInt_congr
    intro i hi
    rw [← sumInt_mul_right]
    symm
    rw [sumInt_extend (n := i + 1) (by omega)]
    · apply sumInt_congr
      intro j hj
      have hjle : j ≤ i := by omega
      simp [hjle]
    · intro j hj1 _
      have hjnot : ¬ j ≤ i := by omega
      simp [hjnot]
  rw [h1, sumInt_swap]
  apply sumInt_congr
  intro j hj
  rw [← sumInt_mul_left]
  -- Reindex i ∈ [j, k] via r = i - j ∈ [0, k - j]
  have hreidx : ∀ m : Nat, j + m ≤ k + 1 →
      sumInt (j + m) (fun i => if j ≤ i then a j * b (i - j) * c (k - i) else 0) =
      sumInt m (fun r => a j * (b r * c (k - j - r))) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.add_zero, sumInt_zero]
      apply sumInt_eq_zero
      intro i hi
      have hnot : ¬ j ≤ i := by omega
      simp [hnot]
    | succ m ihm =>
      intro hjm
      have hjm' : j + m ≤ k + 1 := by omega
      have hadd : j + (m + 1) = (j + m) + 1 := by omega
      rw [hadd, sumInt_succ, sumInt_succ, ihm hjm']
      have hjle : j ≤ j + m := by omega
      simp only [hjle, ↓reduceIte]
      have hsub1 : j + m - j = m := by omega
      have hsub2 : k - (j + m) = k - j - m := by omega
      rw [hsub1, hsub2, Int.mul_assoc]
  have hlen : j + (k - j + 1) = k + 1 := by omega
  have hres := hreidx (k - j + 1) (by omega)
  rw [hlen] at hres
  exact hres

/-! ## 2. Canonical Trimmed Integer Polynomials `IntPoly` -/

def trimList : List Int → List Int
  | [] => []
  | a :: t =>
    match trimList t with
    | [] => if a = 0 then [] else [a]
    | t' => a :: t'

theorem trimList_getD (l : List Int) (i : Nat) :
    (trimList l).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons a t ih =>
    simp only [trimList]
    cases h : trimList t with
    | nil =>
      by_cases ha : a = 0
      · subst ha
        simp only [↓reduceIte]
        cases i with
        | zero => rfl
        | succ i' =>
          have h0 := ih i'
          rw [h] at h0
          simpa [List.getD] using h0
      · simp only [ha, ↓reduceIte]
        cases i with
        | zero => rfl
        | succ i' =>
          have h0 := ih i'
          rw [h] at h0
          simpa [List.getD] using h0
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i' =>
        have h0 := ih i'
        rw [h] at h0
        simpa [List.getD] using h0

theorem trimList_idem (l : List Int) : trimList (trimList l) = trimList l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [trimList]
    cases h : trimList t with
    | nil =>
      by_cases ha : a = 0
      · simp [ha, trimList]
      · simp [ha, trimList]
    | cons b bs =>
      rw [h] at ih
      show (match trimList (b :: bs) with
        | [] => if a = 0 then [] else [a]
        | t' => a :: t') = a :: b :: bs
      rw [ih]

theorem trimList_eq_nil_iff (l : List Int) :
    trimList l = [] ↔ ∀ i, l.getD i 0 = 0 := by
  constructor
  · intro h i
    rw [← trimList_getD l i, h]
    rfl
  · intro h
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha : a = 0 := by simpa [List.getD] using h 0
      have ht : trimList t = [] := ih (fun i => by simpa [List.getD] using h (i + 1))
      simp [trimList, ht, ha]

theorem trimList_eq_of_getD (l₁ l₂ : List Int)
    (h : ∀ i, l₁.getD i 0 = l₂.getD i 0) :
    trimList l₁ = trimList l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    symm
    change trimList l₂ = []
    rw [trimList_eq_nil_iff]
    intro i
    have hi := h i
    simpa [List.getD] using hi.symm
  | cons a₁ t₁ ih =>
    cases l₂ with
    | nil =>
      change trimList (a₁ :: t₁) = []
      rw [trimList_eq_nil_iff]
      intro i
      simpa [List.getD] using h i
    | cons a₂ t₂ =>
      have ha : a₁ = a₂ := by simpa [List.getD] using h 0
      have ht : trimList t₁ = trimList t₂ :=
        ih t₂ (fun i => by simpa [List.getD] using h (i + 1))
      subst ha
      simp only [trimList, ht]

theorem trimList_len_le (l : List Int) : (trimList l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [trimList]
    cases h : trimList t with
    | nil =>
      by_cases ha : a = 0
      · simp [ha]
      · simp [ha]
    | cons b bs =>
      rw [h] at ih
      simp only [List.length_cons] at ih ⊢
      omega

theorem getD_eq_zero_of_ge (l : List Int) {i : Nat} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases i with
    | zero => simp at hi
    | succ i' =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

structure IntPoly where
  coeffs : List Int
  htrim : trimList coeffs = coeffs
  deriving DecidableEq

namespace IntPoly

def coeff (p : IntPoly) (i : Nat) : Int := p.coeffs.getD i 0

theorem coeff_eq_zero_of_ge (p : IntPoly) {i : Nat} (hi : p.coeffs.length ≤ i) :
    p.coeff i = 0 :=
  getD_eq_zero_of_ge p.coeffs hi

@[ext]
theorem ext {p q : IntPoly} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p with | mk c₁ h₁ =>
  cases q with | mk c₂ h₂ =>
  have heq := trimList_eq_of_getD c₁ c₂ h
  rw [h₁, h₂] at heq
  subst heq
  rfl

def mkTrim (l : List Int) : IntPoly := ⟨trimList l, trimList_idem l⟩

theorem coeff_mkTrim (l : List Int) (i : Nat) : (mkTrim l).coeff i = l.getD i 0 :=
  trimList_getD l i

def listOfFn : Nat → (Nat → Int) → List Int
  | 0, _ => []
  | n + 1, f => f 0 :: listOfFn n (fun i => f (i + 1))

theorem listOfFn_length (n : Nat) (f : Nat → Int) : (listOfFn n f).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [listOfFn, ih]

theorem listOfFn_getD (n : Nat) (f : Nat → Int) (i : Nat) :
    (listOfFn n f).getD i 0 = if i < n then f i else 0 := by
  induction n generalizing f i with
  | zero => simp [listOfFn, List.getD]
  | succ n ih =>
    cases i with
    | zero => simp [listOfFn, List.getD]
    | succ i' =>
      simpa [listOfFn, List.getD] using ih (fun k => f (k + 1)) i'

def ofFn (n : Nat) (f : Nat → Int) : IntPoly := mkTrim (listOfFn n f)

theorem coeff_ofFn (n : Nat) (f : Nat → Int) (i : Nat) :
    (ofFn n f).coeff i = if i < n then f i else 0 := by
  rw [ofFn, coeff_mkTrim, listOfFn_getD]

theorem len_ofFn_le (n : Nat) (f : Nat → Int) : (ofFn n f).coeffs.length ≤ n := by
  have h := trimList_len_le (listOfFn n f)
  rw [listOfFn_length] at h
  exact h

/-! ### Ring Operations -/

def zero : IntPoly := ⟨[], rfl⟩
def one : IntPoly := ⟨[1], rfl⟩
def const (c : Int) : IntPoly := ofFn 1 (fun _ => c)
def X : IntPoly := ofFn 2 (fun i => if i = 1 then 1 else 0)

def add (p q : IntPoly) : IntPoly :=
  ofFn (max p.coeffs.length q.coeffs.length) (fun i => p.coeff i + q.coeff i)

def neg (p : IntPoly) : IntPoly :=
  ofFn p.coeffs.length (fun i => -p.coeff i)

def sub (p q : IntPoly) : IntPoly := add p (neg q)

def scale (c : Int) (p : IntPoly) : IntPoly :=
  ofFn p.coeffs.length (fun i => c * p.coeff i)

def mul (p q : IntPoly) : IntPoly :=
  ofFn (p.coeffs.length + q.coeffs.length)
    (fun k => sumInt (k + 1) (fun i => p.coeff i * q.coeff (k - i)))

def pow : IntPoly → Nat → IntPoly
  | _, 0 => one
  | p, n + 1 => mul (pow p n) p

instance : Zero IntPoly := ⟨zero⟩
instance : One IntPoly := ⟨one⟩
instance : Add IntPoly := ⟨add⟩
instance : Neg IntPoly := ⟨neg⟩
instance : Sub IntPoly := ⟨sub⟩
instance : Mul IntPoly := ⟨mul⟩
instance : Pow IntPoly Nat := ⟨pow⟩

theorem coeff_zero (i : Nat) : (0 : IntPoly).coeff i = 0 := rfl

theorem coeff_one (i : Nat) : (1 : IntPoly).coeff i = if i = 0 then 1 else 0 := by
  cases i <;> rfl

theorem coeff_const (c : Int) (i : Nat) :
    (const c).coeff i = if i = 0 then c else 0 := by
  rw [const, coeff_ofFn]
  cases i <;> simp

theorem const_zero : const 0 = 0 := by
  ext i; simp [coeff_const, coeff_zero]

theorem const_one : const 1 = 1 := by
  ext i; simp [coeff_const, coeff_one]

theorem coeff_X (i : Nat) : X.coeff i = if i = 1 then 1 else 0 := by
  rw [X, coeff_ofFn]
  by_cases h1 : i = 1
  · subst h1; simp
  · by_cases hlt : i < 2 <;> simp [h1, hlt]

theorem coeff_add (p q : IntPoly) (i : Nat) :
    (p + q).coeff i = p.coeff i + q.coeff i := by
  show (add p q).coeff i = p.coeff i + q.coeff i
  rw [add, coeff_ofFn]
  split
  · rfl
  · rename_i h
    have hp : p.coeffs.length ≤ i := by omega
    have hq : q.coeffs.length ≤ i := by omega
    rw [p.coeff_eq_zero_of_ge hp, q.coeff_eq_zero_of_ge hq]
    rfl

theorem coeff_neg (p : IntPoly) (i : Nat) : (-p).coeff i = -p.coeff i := by
  show (neg p).coeff i = -p.coeff i
  rw [neg, coeff_ofFn]
  split
  · rfl
  · rename_i h
    rw [p.coeff_eq_zero_of_ge (by omega)]
    rfl

theorem coeff_sub (p q : IntPoly) (i : Nat) :
    (p - q).coeff i = p.coeff i - q.coeff i := by
  show (add p (neg q)).coeff i = p.coeff i - q.coeff i
  rw [show add p (neg q) = p + (-q) from rfl, coeff_add, coeff_neg]
  omega

theorem coeff_scale (c : Int) (p : IntPoly) (i : Nat) :
    (scale c p).coeff i = c * p.coeff i := by
  rw [scale, coeff_ofFn]
  split
  · rfl
  · rename_i h
    rw [p.coeff_eq_zero_of_ge (by omega), Int.mul_zero]

theorem coeff_mul (p q : IntPoly) (k : Nat) :
    (p * q).coeff k = sumInt (k + 1) (fun i => p.coeff i * q.coeff (k - i)) := by
  show (mul p q).coeff k = _
  rw [mul, coeff_ofFn]
  split
  · rfl
  · rename_i h
    symm
    apply sumInt_eq_zero
    intro i hi
    by_cases hpi : p.coeffs.length ≤ i
    · rw [p.coeff_eq_zero_of_ge hpi, Int.zero_mul]
    · have hqi : q.coeffs.length ≤ k - i := by omega
      rw [q.coeff_eq_zero_of_ge hqi, Int.mul_zero]

/-! ### Ring Laws -/

theorem add_comm (p q : IntPoly) : p + q = q + p := by
  ext i; simp only [coeff_add]; omega

theorem add_assoc (p q r : IntPoly) : (p + q) + r = p + (q + r) := by
  ext i; simp only [coeff_add]; omega

theorem zero_add (p : IntPoly) : (0 : IntPoly) + p = p := by
  ext i; simp only [coeff_add, coeff_zero]; omega

theorem add_zero (p : IntPoly) : p + (0 : IntPoly) = p := by
  ext i; simp only [coeff_add, coeff_zero]; omega

theorem add_neg_cancel (p : IntPoly) : p + (-p) = 0 := by
  ext i; simp only [coeff_add, coeff_neg, coeff_zero]; omega

theorem sub_eq_add_neg (p q : IntPoly) : p - q = p + (-q) := rfl

theorem neg_add (p q : IntPoly) : -(p + q) = -p + -q := by
  ext i; simp only [coeff_neg, coeff_add]; omega

theorem neg_neg (p : IntPoly) : -(-p) = p := by
  ext i; simp only [coeff_neg]; omega

theorem mul_comm (p q : IntPoly) : p * q = q * p := by
  ext k
  rw [coeff_mul, coeff_mul, ← sumInt_rev (k + 1)]
  apply sumInt_congr
  intro i hi
  have h1 : k + 1 - 1 - i = k - i := by omega
  have h2 : k - (k - i) = i := by omega
  rw [h1, h2, Int.mul_comm]

theorem mul_assoc (p q r : IntPoly) : (p * q) * r = p * (q * r) := by
  ext k
  rw [coeff_mul, coeff_mul]
  have hL :
      sumInt (k + 1) (fun i => (p * q).coeff i * r.coeff (k - i)) =
      sumInt (k + 1) (fun i => sumInt (i + 1) (fun j => p.coeff j * q.coeff (i - j)) * r.coeff (k - i)) := by
    apply sumInt_congr
    intro i _; rw [coeff_mul]
  have hR :
      sumInt (k + 1) (fun j => p.coeff j * (q * r).coeff (k - j)) =
      sumInt (k + 1) (fun j => p.coeff j * sumInt (k - j + 1) (fun s => q.coeff s * r.coeff (k - j - s))) := by
    apply sumInt_congr
    intro j _; rw [coeff_mul]
  rw [hL, hR]
  exact sumInt_cauchy_assoc k p.coeff q.coeff r.coeff

theorem one_mul (p : IntPoly) : (1 : IntPoly) * p = p := by
  ext k
  rw [coeff_mul]
  have h : sumInt (k + 1) (fun i => (1 : IntPoly).coeff i * p.coeff (k - i)) =
      sumInt 1 (fun i => (1 : IntPoly).coeff i * p.coeff (k - i)) := by
    apply sumInt_extend (by omega)
    intro i hi1 _
    have hne : i ≠ 0 := by omega
    simp [coeff_one, hne]
  rw [h, sumInt_succ, sumInt_zero]
  simp [coeff_one]

theorem mul_one (p : IntPoly) : p * (1 : IntPoly) = p := by
  rw [mul_comm, one_mul]

theorem zero_mul (p : IntPoly) : (0 : IntPoly) * p = 0 := by
  ext k
  rw [coeff_mul, coeff_zero]
  exact sumInt_eq_zero (fun i _ => by simp [coeff_zero])

theorem mul_zero (p : IntPoly) : p * (0 : IntPoly) = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (p q r : IntPoly) : p * (q + r) = p * q + p * r := by
  ext k
  simp only [coeff_mul, coeff_add]
  rw [← sumInt_add]
  apply sumInt_congr
  intro i _
  exact Int.mul_add _ _ _

theorem right_distrib (p q r : IntPoly) : (p + q) * r = p * r + q * r := by
  rw [mul_comm, left_distrib, mul_comm r p, mul_comm r q]

theorem mul_neg (p q : IntPoly) : p * (-q) = -(p * q) := by
  ext k
  rw [coeff_mul, coeff_neg, coeff_mul, ← sumInt_neg]
  apply sumInt_congr
  intro i _
  rw [coeff_neg, Int.mul_neg]

theorem neg_mul (p q : IntPoly) : (-p) * q = -(p * q) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem scale_eq_const_mul (c : Int) (p : IntPoly) : scale c p = const c * p := by
  ext k
  rw [coeff_scale, coeff_mul]
  have h : sumInt (k + 1) (fun i => (const c).coeff i * p.coeff (k - i)) =
      sumInt 1 (fun i => (const c).coeff i * p.coeff (k - i)) := by
    apply sumInt_extend (by omega)
    intro i hi1 _
    have hne : i ≠ 0 := by omega
    simp [coeff_const, hne]
  rw [h, sumInt_succ, sumInt_zero]
  simp [coeff_const]

theorem scale_zero (p : IntPoly) : scale 0 p = 0 := by
  ext i; simp [coeff_scale, coeff_zero]

theorem scale_one (p : IntPoly) : scale 1 p = p := by
  ext i; simp [coeff_scale]

theorem scale_p_zero (c : Int) : scale c 0 = 0 := by
  ext i; simp [coeff_scale, coeff_zero]

theorem scale_add (c : Int) (p q : IntPoly) : scale c (p + q) = scale c p + scale c q := by
  ext i; simp only [coeff_scale, coeff_add, Int.mul_add]

theorem scale_add_coeff (a b : Int) (p : IntPoly) :
    scale (a + b) p = scale a p + scale b p := by
  ext i; simp only [coeff_scale, coeff_add, Int.add_mul]

theorem scale_scale (a b : Int) (p : IntPoly) : scale a (scale b p) = scale (a * b) p := by
  ext i; simp only [coeff_scale, Int.mul_assoc]

theorem scale_mul_left (c : Int) (p q : IntPoly) : scale c (p * q) = scale c p * q := by
  rw [scale_eq_const_mul, scale_eq_const_mul, mul_assoc]

theorem scale_mul_right (c : Int) (p q : IntPoly) : scale c (p * q) = p * scale c q := by
  rw [mul_comm, scale_mul_left, mul_comm]

theorem const_add (a b : Int) : const (a + b) = const a + const b := by
  ext i; rw [coeff_const, coeff_add, coeff_const, coeff_const]; split <;> simp

theorem const_mul (a b : Int) : const (a * b) = const a * const b := by
  rw [← scale_eq_const_mul]
  ext i; rw [coeff_const, coeff_scale, coeff_const]; split <;> simp

theorem const_neg (a : Int) : const (-a) = -(const a) := by
  ext i; rw [coeff_const, coeff_neg, coeff_const]; split <;> simp

theorem pow_zero (p : IntPoly) : p ^ 0 = 1 := rfl
theorem pow_succ (p : IntPoly) (n : Nat) : p ^ (n + 1) = p ^ n * p := rfl

theorem pow_one (p : IntPoly) : p ^ 1 = p := by
  rw [pow_succ, pow_zero, one_mul]

theorem pow_add (p : IntPoly) (m n : Nat) : p ^ (m + n) = p ^ m * p ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem mul_pow (p q : IntPoly) (n : Nat) : (p * q) ^ n = p ^ n * q ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [mul_assoc, ← mul_assoc (q ^ n) p q, mul_comm (q ^ n) p, mul_assoc, ← mul_assoc]

theorem scale_pow (c : Int) (p : IntPoly) (n : Nat) :
    (scale c p) ^ n = scale (c ^ n) (p ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Int.pow_zero, scale_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih, ← scale_mul_left, ← scale_mul_right, scale_scale]
    have hpow : c ^ (n + 1) = c ^ n * c := Int.pow_succ c n
    rw [← hpow]

theorem coeff_X_mul (p : IntPoly) (k : Nat) :
    (X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
  rw [coeff_mul]
  cases k with
  | zero =>
    simp [sumInt, coeff_X]
  | succ k' =>
    have h1 : sumInt (k' + 2) (fun i => X.coeff i * p.coeff (k' + 1 - i)) =
        sumInt 2 (fun i => X.coeff i * p.coeff (k' + 1 - i)) := by
      apply sumInt_extend (by omega)
      intro i hi1 _
      have hne : i ≠ 1 := by omega
      simp [coeff_X, hne]
    rw [h1, sumInt_succ, sumInt_succ, sumInt_zero]
    simp [coeff_X]

/-! ### Finite Polynomial Sums & Composition -/

def sumPoly : Nat → (Nat → IntPoly) → IntPoly
  | 0, _ => 0
  | n + 1, f => sumPoly n f + f n

theorem sumPoly_zero (f : Nat → IntPoly) : sumPoly 0 f = 0 := rfl
theorem sumPoly_succ (n : Nat) (f : Nat → IntPoly) :
    sumPoly (n + 1) f = sumPoly n f + f n := rfl

theorem coeff_sumPoly (n : Nat) (f : Nat → IntPoly) (k : Nat) :
    (sumPoly n f).coeff k = sumInt n (fun i => (f i).coeff k) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumPoly_succ, coeff_add, ih, sumInt_succ]

theorem sumPoly_congr {n : Nat} {f g : Nat → IntPoly} (h : ∀ i, i < n → f i = g i) :
    sumPoly n f = sumPoly n g := by
  ext k; rw [coeff_sumPoly, coeff_sumPoly]
  exact sumInt_congr (fun i hi => by rw [h i hi])

theorem sumPoly_eq_zero {n : Nat} {f : Nat → IntPoly} (h : ∀ i, i < n → f i = 0) :
    sumPoly n f = 0 := by
  ext k; rw [coeff_sumPoly, coeff_zero]
  exact sumInt_eq_zero (fun i hi => by rw [h i hi, coeff_zero])

theorem sumPoly_add (n : Nat) (f g : Nat → IntPoly) :
    sumPoly n (fun i => f i + g i) = sumPoly n f + sumPoly n g := by
  ext k; simp only [coeff_sumPoly, coeff_add, sumInt_add]

theorem sumPoly_neg (n : Nat) (f : Nat → IntPoly) :
    sumPoly n (fun i => -(f i)) = -(sumPoly n f) := by
  ext k; simp only [coeff_sumPoly, coeff_neg, sumInt_neg]

theorem sumPoly_scale (c : Int) (n : Nat) (f : Nat → IntPoly) :
    sumPoly n (fun i => scale c (f i)) = scale c (sumPoly n f) := by
  ext k; simp only [coeff_sumPoly, coeff_scale, sumInt_mul_left]

theorem sumPoly_mul_left (p : IntPoly) (n : Nat) (f : Nat → IntPoly) :
    sumPoly n (fun i => p * f i) = p * sumPoly n f := by
  induction n with
  | zero => simp [sumPoly, mul_zero]
  | succ n ih => rw [sumPoly_succ, sumPoly_succ, ih, left_distrib]

theorem sumPoly_mul_right (n : Nat) (f : Nat → IntPoly) (p : IntPoly) :
    sumPoly n (fun i => f i * p) = sumPoly n f * p := by
  induction n with
  | zero => simp [sumPoly, zero_mul]
  | succ n ih => rw [sumPoly_succ, sumPoly_succ, ih, right_distrib]

theorem sumPoly_extend {n m : Nat} {f : Nat → IntPoly} (hnm : n ≤ m)
    (hzero : ∀ i, n ≤ i → i < m → f i = 0) :
    sumPoly m f = sumPoly n f := by
  ext k; rw [coeff_sumPoly, coeff_sumPoly]
  exact sumInt_extend hnm (fun i h1 h2 => by rw [hzero i h1 h2, coeff_zero])

theorem sumPoly_swap (m n : Nat) (f : Nat → Nat → IntPoly) :
    sumPoly m (fun i => sumPoly n (fun j => f i j)) =
    sumPoly n (fun j => sumPoly m (fun i => f i j)) := by
  ext k
  have hL : (sumPoly m (fun i => sumPoly n (fun j => f i j))).coeff k =
      sumInt m (fun i => sumInt n (fun j => (f i j).coeff k)) := by
    rw [coeff_sumPoly]; exact sumInt_congr (fun i _ => coeff_sumPoly n (fun j => f i j) k)
  have hR : (sumPoly n (fun j => sumPoly m (fun i => f i j))).coeff k =
      sumInt n (fun j => sumInt m (fun i => (f i j).coeff k)) := by
    rw [coeff_sumPoly]; exact sumInt_congr (fun j _ => coeff_sumPoly m (fun i => f i j) k)
  rw [hL, hR, sumInt_swap]

def compose (p q : IntPoly) : IntPoly :=
  sumPoly p.coeffs.length (fun i => scale (p.coeff i) (q ^ i))

theorem compose_eq_sumPoly (p q : IntPoly) {N : Nat} (hN : ∀ i, N ≤ i → p.coeff i = 0) :
    compose p q = sumPoly N (fun i => scale (p.coeff i) (q ^ i)) := by
  unfold compose
  by_cases hle : p.coeffs.length ≤ N
  · symm
    exact sumPoly_extend hle (fun i hi _ => by rw [p.coeff_eq_zero_of_ge hi, scale_zero])
  · exact sumPoly_extend (by omega) (fun i hi _ => by rw [hN i hi, scale_zero])

theorem compose_zero (q : IntPoly) : compose 0 q = 0 := rfl

theorem compose_const (c : Int) (q : IntPoly) : compose (const c) q = const c := by
  rw [compose_eq_sumPoly (const c) q (N := 1) (fun i hi => by
    have hne : i ≠ 0 := by omega
    simp [coeff_const, hne])]
  rw [sumPoly_succ, sumPoly_zero, zero_add, pow_zero, coeff_const]
  simp only [↓reduceIte, scale_eq_const_mul, mul_one]

theorem compose_one (q : IntPoly) : compose 1 q = 1 := by
  rw [← const_one, compose_const]

theorem compose_X (q : IntPoly) : compose X q = q := by
  rw [compose_eq_sumPoly X q (N := 2) (fun i hi => by
    have hne : i ≠ 1 := by omega
    simp [coeff_X, hne])]
  rw [sumPoly_succ, sumPoly_succ, sumPoly_zero, zero_add]
  simp [coeff_X, scale_zero, scale_one, pow_one, zero_add]

theorem compose_add (p₁ p₂ q : IntPoly) :
    compose (p₁ + p₂) q = compose p₁ q + compose p₂ q := by
  let N := max p₁.coeffs.length p₂.coeffs.length
  have h1 : ∀ i, N ≤ i → p₁.coeff i = 0 := fun i hi => p₁.coeff_eq_zero_of_ge (by omega)
  have h2 : ∀ i, N ≤ i → p₂.coeff i = 0 := fun i hi => p₂.coeff_eq_zero_of_ge (by omega)
  have h12 : ∀ i, N ≤ i → (p₁ + p₂).coeff i = 0 := fun i hi => by
    rw [coeff_add, h1 i hi, h2 i hi]; rfl
  rw [compose_eq_sumPoly _ q h12, compose_eq_sumPoly _ q h1, compose_eq_sumPoly _ q h2, ← sumPoly_add]
  apply sumPoly_congr
  intro i _
  rw [coeff_add, scale_add_coeff]

theorem compose_neg (p q : IntPoly) : compose (-p) q = -(compose p q) := by
  have h := compose_add p (-p) q
  rw [add_neg_cancel, compose_zero] at h
  have h2 : compose (-p) q + compose p q = 0 := by rw [add_comm]; exact h.symm
  calc compose (-p) q
      = compose (-p) q + 0 := (add_zero _).symm
    _ = compose (-p) q + (compose p q + -(compose p q)) := by rw [add_neg_cancel]
    _ = (compose (-p) q + compose p q) + -(compose p q) := (add_assoc _ _ _).symm
    _ = 0 + -(compose p q) := by rw [h2]
    _ = -(compose p q) := zero_add _

theorem compose_sub (p₁ p₂ q : IntPoly) :
    compose (p₁ - p₂) q = compose p₁ q - compose p₂ q := by
  rw [sub_eq_add_neg, compose_add, compose_neg, ← sub_eq_add_neg]

theorem compose_scale (c : Int) (p q : IntPoly) :
    compose (scale c p) q = scale c (compose p q) := by
  let N := p.coeffs.length
  have h1 : ∀ i, N ≤ i → (scale c p).coeff i = 0 := fun i hi => by
    rw [coeff_scale, p.coeff_eq_zero_of_ge hi, Int.mul_zero]
  rw [compose_eq_sumPoly _ q h1, compose, ← sumPoly_scale]
  apply sumPoly_congr
  intro i _
  rw [coeff_scale, scale_scale]

theorem compose_mul (p₁ p₂ q : IntPoly) :
    compose (p₁ * p₂) q = compose p₁ q * compose p₂ q := by
  let M := p₁.coeffs.length
  let N := p₂.coeffs.length
  have h12 : ∀ k, M + N ≤ k → (p₁ * p₂).coeff k = 0 := fun k hk => by
    rw [coeff_mul]
    apply sumInt_eq_zero
    intro i hi
    by_cases hpi : M ≤ i
    · rw [p₁.coeff_eq_zero_of_ge hpi, Int.zero_mul]
    · rw [p₂.coeff_eq_zero_of_ge (by omega), Int.mul_zero]
  rw [compose_eq_sumPoly (p₁ * p₂) q h12]
  -- Expand RHS = (∑_{i<M} a_i q^i) * (∑_{j<N} b_j q^j) = ∑_{i<M} ∑_{j<N} (a_i b_j) q^{i+j}
  -- Compare coefficientwise via explicit double sum in IntPoly:
  have hRHS : compose p₁ q * compose p₂ q =
      sumPoly M (fun i => sumPoly N (fun j => scale (p₁.coeff i * p₂.coeff j) (q ^ (i + j)))) := by
    unfold compose
    rw [← sumPoly_mul_right]
    apply sumPoly_congr
    intro i _
    rw [← sumPoly_mul_left]
    apply sumPoly_congr
    intro j _
    rw [← scale_mul_left, ← scale_mul_right, scale_scale, ← pow_add]
  -- Now re-group LHS by antidiagonals i + j = k:
  have hLHS : sumPoly (M + N) (fun k => scale ((p₁ * p₂).coeff k) (q ^ k)) =
      sumPoly (M + N) (fun k => sumPoly (k + 1) (fun i =>
        scale (p₁.coeff i * p₂.coeff (k - i)) (q ^ k))) := by
    apply sumPoly_congr
    intro k _
    rw [coeff_mul]
    ext r
    rw [coeff_scale, coeff_sumPoly, ← sumInt_mul_right]
    apply sumInt_congr
    intro i _
    rw [coeff_scale]
  rw [hLHS, hRHS]
  -- Match the two double sums over i < M, j < N (using i + j < M + N)
  have hpad :
      sumPoly (M + N) (fun k => sumPoly (k + 1) (fun i =>
        scale (p₁.coeff i * p₂.coeff (k - i)) (q ^ k))) =
      sumPoly (M + N) (fun k => sumPoly M (fun i =>
        if i ≤ k then scale (p₁.coeff i * p₂.coeff (k - i)) (q ^ k) else 0)) := by
    apply sumPoly_congr
    intro k hk
    by_cases hkm : k + 1 ≤ M
    · symm
      rw [sumPoly_extend hkm]
      · apply sumPoly_congr
        intro i hi
        have hle : i ≤ k := by omega
        simp [hle]
      · intro i hi _
        have hnot : ¬ i ≤ k := by omega
        simp [hnot]
    · rw [sumPoly_extend (n := M) (by omega)]
      · apply sumPoly_congr
        intro i hi
        have hle : i ≤ k := by omega
        simp [hle]
      · intro i hi _
        rw [p₁.coeff_eq_zero_of_ge hi, Int.zero_mul, scale_zero]
  rw [hpad, sumPoly_swap]
  apply sumPoly_congr
  intro i hi
  -- Show ∑_{k < M + N} (if i ≤ k then scale (p₁ i * p₂ (k - i)) (q^k) else 0)
  --    = ∑_{j < N} scale (p₁ i * p₂ j) (q^(i + j))
  have hinner : ∀ n : Nat, i + n ≤ M + N →
      sumPoly (i + n) (fun k => if i ≤ k then scale (p₁.coeff i * p₂.coeff (k - i)) (q ^ k) else 0) =
      sumPoly n (fun j => scale (p₁.coeff i * p₂.coeff j) (q ^ (i + j))) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.add_zero, sumPoly_zero]
      apply sumPoly_eq_zero
      intro k hk
      have hnot : ¬ i ≤ k := by omega
      simp [hnot]
    | succ n ihn =>
      intro hin
      have hadd : i + (n + 1) = (i + n) + 1 := by omega
      rw [hadd, sumPoly_succ, sumPoly_succ, ihn (by omega)]
      have hle : i ≤ i + n := by omega
      have hsub : i + n - i = n := by omega
      simp [hle, hsub]
  have h1 : sumPoly (M + N) (fun k => if i ≤ k then scale (p₁.coeff i * p₂.coeff (k - i)) (q ^ k) else 0) =
      sumPoly (i + N) (fun k => if i ≤ k then scale (p₁.coeff i * p₂.coeff (k - i)) (q ^ k) else 0) := by
    apply sumPoly_extend (by omega)
    intro k hk _
    have hle : i ≤ k := by omega
    have hge : N ≤ k - i := by omega
    simp [hle, p₂.coeff_eq_zero_of_ge hge, scale_zero]
  rw [h1]
  exact hinner N (by omega)

theorem compose_pow (p q : IntPoly) (n : Nat) :
    compose (p ^ n) q = (compose p q) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, compose_one]
  | succ n ih => rw [pow_succ, pow_succ, compose_mul, ih]

def compTwoSubOne (p : IntPoly) : IntPoly := compose p (scale 2 X - 1)
def compShift (k : Int) (p : IntPoly) : IntPoly := compose p (X + const k)

/-! ## 3. Degree, Leading Coefficient, Divisibility, and Gauss Mod-2 Cancellation -/

def HasLeadCoeffAt (p : IntPoly) (d : Nat) (c : Int) : Prop :=
  p.coeff d = c ∧ ∀ i, d < i → p.coeff i = 0

def IsMonicAt (p : IntPoly) (d : Nat) : Prop := HasLeadCoeffAt p d 1

def PolyDivBy (m : Int) (p : IntPoly) : Prop := ∀ i, m ∣ p.coeff i

theorem polyDivBy_scale (m : Int) (q : IntPoly) : PolyDivBy m (scale m q) := by
  intro i
  rw [coeff_scale]
  exact Int.dvd_mul_right m (q.coeff i)

theorem polyDivBy_iff_exists_scale {m : Int} {p : IntPoly} :
    PolyDivBy m p ↔ ∃ q : IntPoly, p = scale m q := by
  constructor
  · intro h
    refine ⟨ofFn p.coeffs.length (fun i => p.coeff i / m), ?_⟩
    ext i
    rw [coeff_scale, coeff_ofFn]
    split
    · exact (Int.mul_ediv_cancel' (h i)).symm
    · rename_i hi
      rw [p.coeff_eq_zero_of_ge (by omega), Int.mul_zero]
  · rintro ⟨q, rfl⟩
    exact polyDivBy_scale m q

theorem polyDivBy_add {m : Int} {p q : IntPoly}
    (hp : PolyDivBy m p) (hq : PolyDivBy m q) : PolyDivBy m (p + q) := by
  intro i; rw [coeff_add]; exact Int.dvd_add (hp i) (hq i)

theorem polyDivBy_mul_left {m : Int} {p : IntPoly} (q : IntPoly)
    (hp : PolyDivBy m p) : PolyDivBy m (p * q) := by
  rcases polyDivBy_iff_exists_scale.mp hp with ⟨r, rfl⟩
  rw [← scale_mul_left]
  exact polyDivBy_scale m (r * q)

theorem polyDivBy_mul_right {m : Int} (p : IntPoly) {q : IntPoly}
    (hq : PolyDivBy m q) : PolyDivBy m (p * q) := by
  rw [mul_comm]; exact polyDivBy_mul_left p hq

theorem polyDivBy_scale_cancel {a b : Int} {p : IntPoly} (ha : a ≠ 0)
    (h : PolyDivBy (a * b) (scale a p)) : PolyDivBy b p := by
  intro i
  have hi := h i
  rw [coeff_scale] at hi
  rcases hi with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hmul : a * p.coeff i = a * (b * k) := by rw [← Int.mul_assoc]; exact hk
  exact Int.eq_of_mul_eq_mul_left ha hmul

theorem hasLeadCoeffAt_scale {p : IntPoly} {d : Nat} {c a : Int}
    (hp : HasLeadCoeffAt p d c) : HasLeadCoeffAt (scale a p) d (a * c) := by
  refine ⟨by rw [coeff_scale, hp.1], fun i hi => ?_⟩
  rw [coeff_scale, hp.2 i hi, Int.mul_zero]

theorem hasLeadCoeffAt_mul {p q : IntPoly} {dp dq : Nat} {cp cq : Int}
    (hp : HasLeadCoeffAt p dp cp) (hq : HasLeadCoeffAt q dq cq) :
    HasLeadCoeffAt (p * q) (dp + dq) (cp * cq) := by
  constructor
  · rw [coeff_mul]
    rw [sumInt_split_at (k := dp) (by omega)]
    have h1 : sumInt dp (fun i => p.coeff i * q.coeff (dp + dq - i)) = 0 := by
      apply sumInt_eq_zero
      intro i hi
      rw [hq.2 (dp + dq - i) (by omega), Int.mul_zero]
    have h2 : sumInt (dp + dq + 1 - dp - 1) (fun j => p.coeff (dp + 1 + j) * q.coeff (dp + dq - (dp + 1 + j))) = 0 := by
      apply sumInt_eq_zero
      intro j _
      rw [hp.2 (dp + 1 + j) (by omega), Int.zero_mul]
    have hsub : dp + dq - dp = dq := by omega
    rw [h1, h2, hsub, hp.1, hq.1]
    omega
  · intro k hk
    rw [coeff_mul]
    apply sumInt_eq_zero
    intro i hi
    by_cases hpi : dp < i
    · rw [hp.2 i hpi, Int.zero_mul]
    · rw [hq.2 (k - i) (by omega), Int.mul_zero]

theorem hasLeadCoeffAt_pow {p : IntPoly} {d : Nat} {c : Int}
    (hp : HasLeadCoeffAt p d c) (n : Nat) :
    HasLeadCoeffAt (p ^ n) (d * n) (c ^ n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, pow_zero, Int.pow_zero]
    exact ⟨by simp [coeff_one], fun i hi => by
      have hne : i ≠ 0 := by omega
      rw [coeff_one]
      simp [hne]⟩
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ, Int.pow_succ]
    exact hasLeadCoeffAt_mul ih hp

theorem isMonicAt_X_add_const (t : Int) : IsMonicAt (X + const t) 1 := by
  constructor
  · simp [coeff_add, coeff_X, coeff_const]
  · intro i hi
    have h1 : i ≠ 1 := by omega
    have h0 : i ≠ 0 := by omega
    simp [coeff_add, coeff_X, coeff_const, h1, h0]

theorem hasLeadCoeffAt_twoX_sub_one : HasLeadCoeffAt (scale 2 X - 1) 1 2 := by
  constructor
  · simp [coeff_sub, coeff_scale, coeff_X, coeff_one]
  · intro i hi
    have h1 : i ≠ 1 := by omega
    have h0 : i ≠ 0 := by omega
    simp [coeff_sub, coeff_scale, coeff_X, coeff_one, h1, h0]

theorem hasLeadCoeffAt_compLinear {p : IntPoly} {d : Nat} {c a b : Int}
    (hp : HasLeadCoeffAt p d c) :
    HasLeadCoeffAt (compose p (scale a X + const b)) d (c * a ^ d) := by
  have hlin : HasLeadCoeffAt (scale a X + const b) 1 a := by
    refine ⟨by simp [coeff_add, coeff_scale, coeff_X, coeff_const], fun i hi => ?_⟩
    have h1 : i ≠ 1 := by omega
    have h0 : i ≠ 0 := by omega
    simp [coeff_add, coeff_scale, coeff_X, coeff_const, h1, h0]
  have hcomp : compose p (scale a X + const b) =
      sumPoly (d + 1) (fun i => scale (p.coeff i) ((scale a X + const b) ^ i)) :=
    compose_eq_sumPoly p _ (fun i hi => hp.2 i (by omega))
  rw [hcomp]
  constructor
  · rw [sumPoly_succ, coeff_add, coeff_sumPoly]
    have hlow : sumInt d (fun i => (scale (p.coeff i) ((scale a X + const b) ^ i)).coeff d) = 0 := by
      apply sumInt_eq_zero
      intro i hi
      have hpi := hasLeadCoeffAt_pow hlin i
      rw [Nat.one_mul] at hpi
      rw [coeff_scale, hpi.2 d hi, Int.mul_zero]
    have htop := hasLeadCoeffAt_pow hlin d
    rw [Nat.one_mul] at htop
    rw [hlow, coeff_scale, hp.1, htop.1, Int.zero_add]
  · intro k hk
    rw [coeff_sumPoly]
    apply sumInt_eq_zero
    intro i hi
    have hpi := hasLeadCoeffAt_pow hlin i
    rw [Nat.one_mul] at hpi
    rw [coeff_scale, hpi.2 k (by omega), Int.mul_zero]

theorem hasLeadCoeffAt_compTwoSubOne {p : IntPoly} {d : Nat} {c : Int}
    (hp : HasLeadCoeffAt p d c) :
    HasLeadCoeffAt (compTwoSubOne p) d (c * 2 ^ d) := by
  have hlin : scale 2 X - 1 = scale 2 X + const (-1) := by
    ext i
    rw [coeff_sub, coeff_add, coeff_one, coeff_const]
    split <;> omega
  unfold compTwoSubOne
  rw [hlin]
  exact hasLeadCoeffAt_compLinear hp

theorem hasLeadCoeffAt_compShift {p : IntPoly} {d : Nat} {c : Int} (k : Int)
    (hp : HasLeadCoeffAt p d c) :
    HasLeadCoeffAt (compShift k p) d c := by
  have hlin : X + const k = scale 1 X + const k := by rw [scale_one]
  unfold compShift
  rw [hlin]
  have h := hasLeadCoeffAt_compLinear (a := 1) (b := k) hp
  rw [Int.one_pow, Int.mul_one] at h
  exact h

/-- Gauss primitive-content mod-2 cancellation for monic polynomials in Z[x]:
    if M is monic of degree m and 2 ∣ M * P in Z[x], then 2 ∣ P in Z[x]. -/
theorem gauss_monic_dvd_two {M P : IntPoly} {m : Nat}
    (hM : IsMonicAt M m) (hdvd : PolyDivBy 2 (M * P)) :
    PolyDivBy 2 P := by
  -- Strong downward induction from P.coeffs.length: every coeff at index ≥ j is even
  suffices hdown : ∀ n : Nat, ∀ j : Nat, P.coeffs.length ≤ j + n → (2 : Int) ∣ P.coeff j by
    intro j
    exact hdown P.coeffs.length j (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [P.coeff_eq_zero_of_ge (by omega)]
    exact Int.dvd_zero 2
  | succ n ih =>
    intro j hj
    -- Look at coeff (M * P) (m + j), which is divisible by 2
    have hmj : (2 : Int) ∣ (M * P).coeff (m + j) := hdvd (m + j)
    rw [coeff_mul] at hmj
    rw [sumInt_split_at (k := m) (by omega)] at hmj
    -- Terms with i < m have m + j - i > j, hence divisible by 2 by IH
    have hlow : (2 : Int) ∣ sumInt m (fun i => M.coeff i * P.coeff (m + j - i)) := by
      apply sumInt_dvd
      intro i hi
      have hP : (2 : Int) ∣ P.coeff (m + j - i) := ih (m + j - i) (by omega)
      exact Int.dvd_mul_of_dvd_right hP
    -- Terms with i > m have M.coeff i = 0
    have hhigh : sumInt (m + j + 1 - m - 1)
        (fun r => M.coeff (m + 1 + r) * P.coeff (m + j - (m + 1 + r))) = 0 := by
      apply sumInt_eq_zero
      intro r _
      rw [hM.2 (m + 1 + r) (by omega), Int.zero_mul]
    rw [hhigh, Int.add_zero] at hmj
    have hsub : m + j - m = j := by omega
    rw [hsub, hM.1, Int.one_mul] at hmj
    -- 2 ∣ low + P.coeff j and 2 ∣ low  ==>  2 ∣ P.coeff j
    have hdiff : (2 : Int) ∣ (sumInt m (fun i => M.coeff i * P.coeff (m + j - i)) + P.coeff j) -
        sumInt m (fun i => M.coeff i * P.coeff (m + j - i)) :=
      Int.dvd_sub hmj hlow
    have heq : (sumInt m (fun i => M.coeff i * P.coeff (m + j - i)) + P.coeff j) -
        sumInt m (fun i => M.coeff i * P.coeff (m + j - i)) = P.coeff j := by omega
    rw [heq] at hdiff
    exact hdiff

/-- Iterated Gauss mod-2 cancellation: if M is monic and 2^k ∣ M^r * P, then 2^k ∣ P. -/
theorem gauss_monic_pow_dvd_pow2 {M P : IntPoly} {m : Nat}
    (hM : IsMonicAt M m) (r k : Nat)
    (hdvd : PolyDivBy ((2 : Int) ^ k) (M ^ r * P)) :
    PolyDivBy ((2 : Int) ^ k) P := by
  have hMr : IsMonicAt (M ^ r) (m * r) := by
    have h := hasLeadCoeffAt_pow hM r
    rw [Int.one_pow] at h
    exact h
  induction k generalizing P with
  | zero =>
    intro i; rw [Int.pow_zero]; exact Int.one_dvd _
  | succ k ih =>
    -- 2^(k+1) = 2 * 2^k divides M^r * P, so 2 divides M^r * P
    have h2 : PolyDivBy 2 (M ^ r * P) := by
      intro i
      have hki := hdvd i
      have h2div : (2 : Int) ∣ (2 : Int) ^ (k + 1) := by
        rw [Int.pow_succ]; exact Int.dvd_mul_left _ _
      exact Int.dvd_trans h2div hki
    have hP2 : PolyDivBy 2 P := gauss_monic_dvd_two hMr h2
    rcases polyDivBy_iff_exists_scale.mp hP2 with ⟨P', rfl⟩
    have hmul : M ^ r * scale 2 P' = scale 2 (M ^ r * P') := (scale_mul_right 2 _ _).symm
    rw [hmul] at hdvd
    have hpow : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hpow] at hdvd
    have hP'k : PolyDivBy ((2 : Int) ^ k) (M ^ r * P') :=
      polyDivBy_scale_cancel (by omega) hdvd
    have hP' : PolyDivBy ((2 : Int) ^ k) P' := ih hP'k
    rcases polyDivBy_iff_exists_scale.mp hP' with ⟨Q, rfl⟩
    rw [scale_scale, ← hpow]
    exact polyDivBy_scale _ Q

/-! ## 4. Exact Half-Scaled Evaluation & Mod-2 Parity Theorems -/

/-- Exact integer representation of `2^m * p(1/2) = ∑_{i=0}^m c_i * 2^(m - i)`. -/
def evalHalfScaled (p : IntPoly) (m : Nat) : Int :=
  sumInt (m + 1) (fun i => p.coeff i * (2 : Int) ^ (m - i))

/-- Mod-2 Parity Lemma (Monic Case): for any monic integer polynomial `p` of degree `m`,
    `2^m * p(1/2)` is ALWAYS ODD, hence nonzero with square ≥ 1. -/
theorem monic_evalHalfScaled_odd {p : IntPoly} {m : Nat} (hp : IsMonicAt p m) :
    evalHalfScaled p m % 2 = 1 := by
  unfold evalHalfScaled
  rw [sumInt_succ, Nat.sub_self, Int.pow_zero, Int.mul_one, hp.1]
  have heven : (2 : Int) ∣ sumInt m (fun i => p.coeff i * (2 : Int) ^ (m - i)) := by
    apply sumInt_dvd
    intro i hi
    have hpos : m - i = (m - i - 1) + 1 := by omega
    rw [hpos, Int.pow_succ]
    refine ⟨p.coeff i * (2 : Int) ^ (m - i - 1), ?_⟩
    rw [Int.mul_comm 2, Int.mul_assoc]
  rcases heven with ⟨q, hq⟩
  rw [hq]
  omega

theorem monic_evalHalfScaled_ne_zero {p : IntPoly} {m : Nat} (hp : IsMonicAt p m) :
    evalHalfScaled p m ≠ 0 := by
  have h := monic_evalHalfScaled_odd hp
  omega

theorem monic_evalHalfScaled_sq_ge_one {p : IntPoly} {m : Nat} (hp : IsMonicAt p m) :
    1 ≤ evalHalfScaled p m * evalHalfScaled p m := by
  have hne := monic_evalHalfScaled_ne_zero hp
  have h1 : evalHalfScaled p m ≥ 1 ∨ evalHalfScaled p m ≤ -1 := by omega
  rcases h1 with hpos | hneg
  · exact Int.mul_le_mul hpos hpos (by omega) (by omega)
  · have hpos : -evalHalfScaled p m ≥ 1 := by omega
    have hsq : (-evalHalfScaled p m) * (-evalHalfScaled p m) =
        evalHalfScaled p m * evalHalfScaled p m := by rw [Int.neg_mul_neg]
    rw [← hsq]
    exact Int.mul_le_mul hpos hpos (by omega) (by omega)

/-- Content-2 Parity Lemma: if `F ∈ Z[w]` has degree `d`, leading coefficient `2`,
    and content `2` (`2 ∣ F`), then `2^d * F(1/2) ≡ 2 (mod 4)`, so `F(1/2) ≠ 0`
    and `(2^(d-1) * F(1/2))^2 ≥ 1`. -/
theorem content2_evalHalfScaled_mod4 {F : IntPoly} {d : Nat}
    (hF : HasLeadCoeffAt F d 2) (hdiv2 : PolyDivBy 2 F) :
    evalHalfScaled F d % 4 = 2 := by
  rcases polyDivBy_iff_exists_scale.mp hdiv2 with ⟨M, rfl⟩
  have hM : IsMonicAt M d := by
    constructor
    · have h1 := hF.1; rw [coeff_scale] at h1; omega
    · intro i hi; have h2 := hF.2 i hi; rw [coeff_scale] at h2; omega
  have hscale : evalHalfScaled (scale 2 M) d = 2 * evalHalfScaled M d := by
    unfold evalHalfScaled
    rw [← sumInt_mul_left]
    apply sumInt_congr
    intro i _
    rw [coeff_scale, Int.mul_assoc]
  rw [hscale]
  have hodd := monic_evalHalfScaled_odd hM
  omega

/-- General Leading-2 Divisibility: if `d ≥ 1` and `F` has leading coefficient `2` at degree `d`,
    then `evalHalfScaled F d` is ALWAYS EVEN (so `2^(d-1) * F(1/2) ∈ Z`). -/
theorem lead2_evalHalfScaled_even {F : IntPoly} {d : Nat}
    (hF : HasLeadCoeffAt F d 2) :
    (2 : Int) ∣ evalHalfScaled F d := by
  unfold evalHalfScaled
  rw [sumInt_succ, Nat.sub_self, Int.pow_zero, Int.mul_one, hF.1]
  apply Int.dvd_add
  · apply sumInt_dvd
    intro i hi
    have hpos : d - i = (d - i - 1) + 1 := by omega
    rw [hpos, Int.pow_succ]
    refine ⟨F.coeff i * (2 : Int) ^ (d - i - 1), ?_⟩
    rw [Int.mul_comm 2, Int.mul_assoc]
  · exact Int.dvd_refl 2

/-! ## 5. Constructive `(2w - 1)` Factor Extraction in `Z[w]` -/

/-- Bottom-up quotient coefficients for `F(w) / (2w - 1)`:
    `g_0 = -c_0`, `g_{j+1} = 2 * g_j - c_{j+1}`. -/
def quotTwoSubOneCoeff (F : IntPoly) : Nat → Int
  | 0 => -F.coeff 0
  | j + 1 => 2 * quotTwoSubOneCoeff F j - F.coeff (j + 1)

theorem quotTwoSubOneCoeff_eq_neg_sum (F : IntPoly) (j : Nat) :
    quotTwoSubOneCoeff F j = -sumInt (j + 1) (fun i => F.coeff i * (2 : Int) ^ (j - i)) := by
  induction j with
  | zero =>
    simp [quotTwoSubOneCoeff, sumInt]
  | succ j ih =>
    rw [quotTwoSubOneCoeff, ih]
    have hmul : 2 * sumInt (j + 1) (fun i => F.coeff i * (2 : Int) ^ (j - i)) =
        sumInt (j + 1) (fun i => F.coeff i * (2 : Int) ^ (j + 1 - i)) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr
      intro i hi
      have hpow : j + 1 - i = (j - i) + 1 := by omega
      rw [hpow, Int.pow_succ]
      rw [Int.mul_comm 2, Int.mul_assoc]
    have hneg : 2 * (-sumInt (j + 1) (fun i => F.coeff i * (2 : Int) ^ (j - i))) =
        -(2 * sumInt (j + 1) (fun i => F.coeff i * (2 : Int) ^ (j - i))) := Int.mul_neg _ _
    rw [hneg, hmul, sumInt_succ (j + 1), Nat.sub_self, Int.pow_zero, Int.mul_one]
    omega

/-- Constructive `(2w - 1)` Factorization Theorem (Content-1 Root-at-1/2 Case):
    If `F ∈ Z[w]` has degree `d ≥ 1`, leading coefficient `2`, and `evalHalfScaled F d = 0`,
    then `F = (2w - 1) * G` where `G ∈ Z[w]` is explicitly constructed and MONIC of degree `d - 1`! -/
theorem factor_twoX_sub_one_of_evalHalfScaled_zero {F : IntPoly} {d : Nat}
    (hd : 1 ≤ d) (hF : HasLeadCoeffAt F d 2) (hzero : evalHalfScaled F d = 0) :
    ∃ G : IntPoly, IsMonicAt G (d - 1) ∧ F = (scale 2 X - 1) * G := by
  let G : IntPoly := ofFn d (quotTwoSubOneCoeff F)
  have hGtop : quotTwoSubOneCoeff F (d - 1) = 1 := by
    rw [quotTwoSubOneCoeff_eq_neg_sum]
    have heval : evalHalfScaled F d =
        2 * sumInt d (fun i => F.coeff i * (2 : Int) ^ (d - 1 - i)) + F.coeff d := by
      unfold evalHalfScaled
      rw [sumInt_succ, Nat.sub_self, Int.pow_zero, Int.mul_one, ← sumInt_mul_left]
      congr 1
      apply sumInt_congr
      intro i hi
      have hpow : d - i = (d - 1 - i) + 1 := by omega
      rw [hpow, Int.pow_succ, Int.mul_comm 2, Int.mul_assoc]
    have hdm : d - 1 + 1 = d := by omega
    rw [hdm]
    rw [hF.1] at heval
    omega
  have hGmonic : IsMonicAt G (d - 1) := by
    constructor
    · rw [coeff_ofFn]
      have hlt : d - 1 < d := by omega
      simp [hlt, hGtop]
    · intro i hi
      rw [coeff_ofFn]
      have hnot : ¬ i < d := by omega
      simp [hnot]
  refine ⟨G, hGmonic, ?_⟩
  ext k
  have hmul : ((scale 2 X - 1) * G).coeff k =
      2 * (X * G).coeff k - G.coeff k := by
    rw [sub_eq_add_neg, right_distrib, neg_mul, one_mul, ← scale_mul_left,
        coeff_add, coeff_scale, coeff_neg]
    omega
  rw [hmul, coeff_X_mul]
  cases k with
  | zero =>
    simp only [↓reduceIte, Int.mul_zero, Int.zero_sub]
    rw [coeff_ofFn]
    have h0 : 0 < d := by omega
    simp [h0, quotTwoSubOneCoeff]
  | succ k' =>
    have hne : k' + 1 ≠ 0 := by omega
    have hsub : k' + 1 - 1 = k' := by omega
    simp only [hne, ↓reduceIte, hsub]
    by_cases hlt : k' + 1 < d
    · have hlt' : k' < d := by omega
      simp only [G, coeff_ofFn, hlt, hlt', ↓reduceIte, quotTwoSubOneCoeff]
      omega
    · by_cases heq : k' + 1 = d
      · have hk' : k' = d - 1 := by omega
        have hlt' : k' < d := by omega
        simp only [G, coeff_ofFn, hlt, hlt', ↓reduceIte]
        rw [heq, hk', hGtop, hF.1]
        omega
      · have hgt : d < k' + 1 := by omega
        have hnot' : ¬ k' < d := by omega
        simp only [G, coeff_ofFn, hlt, hnot', ↓reduceIte]
        rw [hF.2 (k' + 1) hgt]
        omega

/-! ## 6. Exact Constant-Term Integrality Theorem (`2(-z)^d ∈ Z ⇒ z ∈ Z`) -/

/-- Exact divisibility core: for `d ≥ 2`, `q ≥ 1`, and `M : Int`,
    if `q^d ∣ 2 * (-M)^d` in `Int`, then `q ∣ M` in `Int`.
    (Applied to `q = 2*d`, `M = 2*Z_1`, this proves `2*(-Z_1/d)^d ∈ Z ⇒ Z_1/d ∈ Z`.) -/
theorem constant_term_integrality_two {d q : Nat} {M : Int}
    (hd : 2 ≤ d) (hq : 1 ≤ q) (hdvd : ((q : Int) ^ d) ∣ (2 * (-M) ^ d)) :
    (q : Int) ∣ M := by
  -- Pass to Nat divisibility via natAbs
  have hnat : q ^ d ∣ 2 * M.natAbs ^ d := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have habs := congrArg Int.natAbs hk
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        Int.natAbs_neg, Int.natAbs_natCast] at habs
    exact habs
  let g := Nat.gcd M.natAbs q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right M.natAbs (by omega)
  have hgM : g ∣ M.natAbs := Nat.gcd_dvd_left M.natAbs q
  have hgq : g ∣ q := Nat.gcd_dvd_right M.natAbs q
  let p' := M.natAbs / g
  let q' := q / g
  have hp'_eq : M.natAbs = g * p' := (Nat.mul_div_cancel' hgM).symm
  have hq'_eq : q = g * q' := (Nat.mul_div_cancel' hgq).symm
  have hcop : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hg_pos
  -- Cancel g^d from (g * q')^d ∣ 2 * (g * p')^d
  have hq'd_dvd : q' ^ d ∣ 2 * p' ^ d := by
    rw [hq'_eq, hp'_eq, Nat.mul_pow, Nat.mul_pow] at hnat
    have hre : 2 * (g ^ d * p' ^ d) = g ^ d * (2 * p' ^ d) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (g ^ d), Nat.mul_assoc]
    rw [hre] at hnat
    have hgd_pos : 0 < g ^ d := Nat.pow_pos hg_pos
    exact (Nat.mul_dvd_mul_iff_left hgd_pos).mp hnat
  -- Since gcd(p', q') = 1, gcd(q'^d, p'^d) = 1, so q'^d ∣ 2
  have hcop_pow : Nat.Coprime (q' ^ d) (p' ^ d) :=
    (hcop.symm.pow_left d).pow_right d
  have hq'd_dvd_2 : q' ^ d ∣ 2 := by
    rw [Nat.mul_comm] at hq'd_dvd
    exact hcop_pow.dvd_of_dvd_mul_left hq'd_dvd
  -- If q' ≥ 2 then q'^d ≥ 2^2 = 4 > 2, contradiction!
  have hq'_pos : 1 ≤ q' := by
    cases hq0 : q' with
    | zero => rw [hq0, Nat.mul_zero] at hq'_eq; omega
    | succ _ => omega
  have hq'_le_1 : q' ≤ 1 := by
    by_cases hge2 : 2 ≤ q'
    · have hpow_ge : 4 ≤ q' ^ d := by
        have h1 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
        have h2 : 2 ^ d ≤ q' ^ d := Nat.pow_le_pow_left hge2 d
        omega
      have hle2 : q' ^ d ≤ 2 := Nat.le_of_dvd (by omega) hq'd_dvd_2
      omega
    · omega
  have hq'_one : q' = 1 := by omega
  have hq_eq_g : q = g := by rw [hq'_eq, hq'_one, Nat.mul_one]
  rw [hq_eq_g]
  rcases hgM with ⟨t, ht⟩
  by_cases hM : 0 ≤ M
  · refine ⟨(t : Int), ?_⟩
    have hMeq : (M.natAbs : Int) = M := Int.natAbs_of_nonneg hM
    rw [← hMeq, ht, Int.natCast_mul]
  · refine ⟨-(t : Int), ?_⟩
    have hMeq : (M.natAbs : Int) = -M := Int.ofNat_natAbs_of_nonpos (by omega)
    have hmul : (g : Int) * (t : Int) = -M := by rw [← Int.natCast_mul, ← ht, hMeq]
    rw [Int.mul_neg, hmul, Int.neg_neg]

end IntPoly
end EquiangularParity
