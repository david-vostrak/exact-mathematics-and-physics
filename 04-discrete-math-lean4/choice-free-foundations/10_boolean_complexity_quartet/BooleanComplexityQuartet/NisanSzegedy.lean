-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import BooleanComplexityQuartet.ComplexityMeasures

namespace BooleanComplexityQuartet

/-! ## Pure-Integer Laurent Polynomials `ℤ[z, z⁻¹]` and Sum-of-Squares Positivity -/

/-- Exact symmetric integer sum `∑_{k = -B}^{B} g(k)`. -/
def sumZ : Nat → (Int → Int) → Int
  | 0, g => g 0
  | B + 1, g => sumZ B g + g ((B + 1 : Nat) : Int) + g (-((B + 1 : Nat) : Int))

theorem sumZ_congr : (B : Nat) → {f g : Int → Int} → (∀ k, k.natAbs ≤ B → f k = g k) →
    sumZ B f = sumZ B g
  | 0, _, _, h => h 0 (Nat.le_refl 0)
  | B + 1, _, _, h => by
    simp only [sumZ]
    rw [sumZ_congr B (fun k hk => h k (Nat.le_succ_of_le hk)),
        h ((B + 1 : Nat) : Int) (by omega),
        h (-((B + 1 : Nat) : Int)) (by omega)]

theorem sumZ_zero : (B : Nat) → sumZ B (fun _ => (0 : Int)) = 0
  | 0 => rfl
  | B + 1 => by simp [sumZ, sumZ_zero B]

theorem sumZ_add : (B : Nat) → (f g : Int → Int) →
    sumZ B (fun k => f k + g k) = sumZ B f + sumZ B g
  | 0, _, _ => rfl
  | B + 1, f, g => by
    simp only [sumZ]
    rw [sumZ_add B f g]
    omega

theorem sumZ_sub : (B : Nat) → (f g : Int → Int) →
    sumZ B (fun k => f k - g k) = sumZ B f - sumZ B g
  | 0, _, _ => rfl
  | B + 1, f, g => by
    simp only [sumZ]
    rw [sumZ_sub B f g]
    omega

theorem sumZ_neg : (B : Nat) → (f : Int → Int) →
    sumZ B (fun k => -f k) = -sumZ B f
  | 0, _ => rfl
  | B + 1, f => by
    simp only [sumZ]
    rw [sumZ_neg B f]
    omega

theorem sumZ_mul_left : (B : Nat) → (c : Int) → (f : Int → Int) →
    sumZ B (fun k => c * f k) = c * sumZ B f
  | 0, _, _ => rfl
  | B + 1, c, f => by
    simp only [sumZ]
    rw [sumZ_mul_left B c f, Int.mul_add, Int.mul_add]

theorem sumZ_mul_right : (B : Nat) → (f : Int → Int) → (c : Int) →
    sumZ B (fun k => f k * c) = sumZ B f * c
  | 0, _, _ => rfl
  | B + 1, f, c => by
    simp only [sumZ]
    rw [sumZ_mul_right B f c, Int.add_mul, Int.add_mul]

theorem sumZ_nonneg : (B : Nat) → {f : Int → Int} → (∀ k, k.natAbs ≤ B → 0 ≤ f k) →
    0 ≤ sumZ B f
  | 0, _, h => h 0 (Nat.le_refl 0)
  | B + 1, _, h => by
    simp only [sumZ]
    have h0 := sumZ_nonneg B (fun k hk => h k (Nat.le_succ_of_le hk))
    have h1 := h ((B + 1 : Nat) : Int) (by omega)
    have h2 := h (-((B + 1 : Nat) : Int)) (by omega)
    omega

theorem sumZ_neg_arg : (B : Nat) → (f : Int → Int) →
    sumZ B (fun k => f (-k)) = sumZ B f
  | 0, _ => rfl
  | B + 1, f => by
    simp only [sumZ, Int.neg_neg]
    rw [sumZ_neg_arg B f]
    omega

theorem sumZ_swap : (A B : Nat) → (f : Int → Int → Int) →
    sumZ A (fun i => sumZ B (fun j => f i j)) =
    sumZ B (fun j => sumZ A (fun i => f i j))
  | 0, _, _ => rfl
  | A + 1, B, f => by
    simp only [sumZ]
    rw [sumZ_swap A B f, ← sumZ_add, ← sumZ_add]

theorem sumZ_extend : (B1 B2 : Nat) → (h : B1 ≤ B2) → (f : Int → Int) →
    (∀ k, k.natAbs > B1 → f k = 0) → sumZ B2 f = sumZ B1 f := by
  intro B1 B2 h f hzero
  induction B2 with
  | zero =>
    have heq : B1 = 0 := by omega
    subst heq; rfl
  | succ B2 ih =>
    by_cases heq : B1 = B2 + 1
    · subst heq; rfl
    · have hle : B1 ≤ B2 := by omega
      simp only [sumZ]
      have hz1 : f ((B2 + 1 : Nat) : Int) = 0 := hzero _ (by omega)
      have hz2 : f (-((B2 + 1 : Nat) : Int)) = 0 := hzero _ (by omega)
      rw [ih hle, hz1, hz2]
      omega

theorem sumZ_ite_eq : (B : Nat) → (a : Int) → (f : Int → Int) →
    sumZ B (fun k => if k = a then f k else 0) = if a.natAbs ≤ B then f a else 0
  | 0, a, f => by
    simp only [sumZ]
    by_cases h : a = 0
    · subst h; simp
    · have hgt : ¬(a.natAbs ≤ 0) := by omega
      have hne : (0 : Int) ≠ a := fun heq => h heq.symm
      simp [hne, hgt]
  | B + 1, a, f => by
    change sumZ B (fun k => if k = a then f k else 0) +
      (if ((B + 1 : Nat) : Int) = a then f ((B + 1 : Nat) : Int) else 0) +
      (if -((B + 1 : Nat) : Int) = a then f (-((B + 1 : Nat) : Int)) else 0) =
      if a.natAbs ≤ B + 1 then f a else 0
    rw [sumZ_ite_eq B a f]
    by_cases h1 : a = ((B + 1 : Nat) : Int)
    · subst h1
      have hle1 : ¬(((B + 1 : Nat) : Int)).natAbs ≤ B := by omega
      have hle2 : (((B + 1 : Nat) : Int)).natAbs ≤ B + 1 := by omega
      have hne : -((B + 1 : Nat) : Int) ≠ ((B + 1 : Nat) : Int) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hle1),
          ite_eq_left_iff.mpr (fun h => absurd rfl h),
          ite_eq_right_iff.mpr (fun h => absurd h hne),
          ite_eq_left_iff.mpr (fun h => absurd hle2 h)]
      omega
    · by_cases h2 : a = -((B + 1 : Nat) : Int)
      · subst h2
        have hle1 : ¬(-((B + 1 : Nat) : Int)).natAbs ≤ B := by omega
        have hle2 : (-((B + 1 : Nat) : Int)).natAbs ≤ B + 1 := by omega
        have hne : ((B + 1 : Nat) : Int) ≠ -((B + 1 : Nat) : Int) := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hle1),
            ite_eq_right_iff.mpr (fun h => absurd h hne),
            ite_eq_left_iff.mpr (fun h => absurd rfl h),
            ite_eq_left_iff.mpr (fun h => absurd hle2 h)]
        omega
      · have hne1 : ((B + 1 : Nat) : Int) ≠ a := fun heq => h1 heq.symm
        have hne2 : -((B + 1 : Nat) : Int) ≠ a := fun heq => h2 heq.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne1),
            ite_eq_right_iff.mpr (fun h => absurd h hne2)]
        by_cases hle : a.natAbs ≤ B
        · have hle' : a.natAbs ≤ B + 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h => absurd hle h),
              ite_eq_left_iff.mpr (fun h => absurd hle' h)]
          omega
        · have hle' : ¬(a.natAbs ≤ B + 1) := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hle),
              ite_eq_right_iff.mpr (fun h => absurd h hle')]
          omega

/-- Shift invariance of `sumZ` when `f` has bounded support `[-B, B]`. -/
theorem sumZ_shift_of_support (B : Nat) (s : Int) (f : Int → Int)
    (hzero : ∀ k, k.natAbs > B → f k = 0) :
    sumZ (B + s.natAbs) (fun k => f (k + s)) = sumZ B f := by
  have hrep : ∀ k, f (k + s) = sumZ B (fun m => if m = k + s then f m else 0) := by
    intro k
    rw [sumZ_ite_eq]
    by_cases hle : (k + s).natAbs ≤ B
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      exact hzero (k + s) (by omega)
  rw [sumZ_congr (B + s.natAbs) (fun k _ => hrep k), sumZ_swap]
  apply sumZ_congr B
  intro m hm
  have heq : sumZ (B + s.natAbs) (fun k => if m = k + s then f m else 0) =
      sumZ (B + s.natAbs) (fun k => if k = m - s then f m else 0) := by
    apply sumZ_congr
    intro k _
    by_cases hk : k = m - s
    · subst hk; simp
    · have hne : m ≠ k + s := by omega
      simp [hk, hne]
  rw [heq, sumZ_ite_eq]
  have hbound : (m - s).natAbs ≤ B + s.natAbs := by omega
  simp [hbound]

/-- Pure-integer Laurent polynomial in `ℤ[z, z⁻¹]` with explicit degree bound. -/
structure LPoly where
  bound : Nat
  coeff : Int → Int
  zero_out : ∀ k : Int, k.natAbs > bound → coeff k = 0

namespace LPoly

def Equiv (p q : LPoly) : Prop := ∀ k : Int, p.coeff k = q.coeff k

theorem equiv_refl (p : LPoly) : Equiv p p := fun _ => rfl
theorem equiv_symm {p q : LPoly} (h : Equiv p q) : Equiv q p := fun k => (h k).symm
theorem equiv_trans {p q r : LPoly} (h1 : Equiv p q) (h2 : Equiv q r) : Equiv p r :=
  fun k => Eq.trans (h1 k) (h2 k)

def zero : LPoly := ⟨0, fun _ => 0, fun _ _ => rfl⟩

def const (c : Int) : LPoly :=
  ⟨0, fun k => if k = 0 then c else 0, fun k hk => by
    have hne : k ≠ 0 := by omega
    simp [hne]⟩

def add (p q : LPoly) : LPoly :=
  ⟨max p.bound q.bound, fun k => p.coeff k + q.coeff k, fun k hk => by
    have hp : p.coeff k = 0 := p.zero_out k (by omega)
    have hq : q.coeff k = 0 := q.zero_out k (by omega)
    simp [hp, hq]⟩

def sub (p q : LPoly) : LPoly :=
  ⟨max p.bound q.bound, fun k => p.coeff k - q.coeff k, fun k hk => by
    have hp : p.coeff k = 0 := p.zero_out k (by omega)
    have hq : q.coeff k = 0 := q.zero_out k (by omega)
    simp [hp, hq]⟩

def neg (p : LPoly) : LPoly :=
  ⟨p.bound, fun k => -p.coeff k, fun k hk => by rw [p.zero_out k hk]; rfl⟩

def smul (c : Int) (p : LPoly) : LPoly :=
  ⟨p.bound, fun k => c * p.coeff k, fun k hk => by rw [p.zero_out k hk]; simp⟩

def conj (p : LPoly) : LPoly :=
  ⟨p.bound, fun k => p.coeff (-k), fun k hk => p.zero_out (-k) (by simpa using hk)⟩

def Dz (p : LPoly) : LPoly :=
  ⟨p.bound, fun k => k * p.coeff k, fun k hk => by rw [p.zero_out k hk]; simp⟩

def mul (p q : LPoly) : LPoly :=
  ⟨p.bound + q.bound, fun k => sumZ p.bound (fun j => p.coeff j * q.coeff (k - j)), fun k hk => by
    rw [← sumZ_zero p.bound]
    apply sumZ_congr p.bound
    intro j hj
    have hq : q.coeff (k - j) = 0 := q.zero_out (k - j) (by omega)
    simp [hq]⟩

def ct (p : LPoly) : Int := p.coeff 0
def evalOne (p : LPoly) : Int := sumZ p.bound p.coeff

@[simp] theorem add_coeff (p q : LPoly) (k : Int) : (add p q).coeff k = p.coeff k + q.coeff k := rfl
@[simp] theorem sub_coeff (p q : LPoly) (k : Int) : (sub p q).coeff k = p.coeff k - q.coeff k := rfl
@[simp] theorem neg_coeff (p : LPoly) (k : Int) : (neg p).coeff k = -p.coeff k := rfl
@[simp] theorem smul_coeff (c : Int) (p : LPoly) (k : Int) : (smul c p).coeff k = c * p.coeff k := rfl
@[simp] theorem conj_coeff (p : LPoly) (k : Int) : (conj p).coeff k = p.coeff (-k) := rfl
@[simp] theorem Dz_coeff (p : LPoly) (k : Int) : (Dz p).coeff k = k * p.coeff k := rfl
@[simp] theorem const_coeff (c : Int) (k : Int) : (const c).coeff k = if k = 0 then c else 0 := rfl
@[simp] theorem ct_add (p q : LPoly) : ct (add p q) = ct p + ct q := rfl
@[simp] theorem ct_sub (p q : LPoly) : ct (sub p q) = ct p - ct q := rfl
@[simp] theorem ct_smul (c : Int) (p : LPoly) : ct (smul c p) = c * ct p := rfl

theorem ct_eq_of_equiv {p q : LPoly} (h : Equiv p q) : ct p = ct q := h 0

theorem evalOne_eq_of_equiv {p q : LPoly} (h : Equiv p q) : evalOne p = evalOne q := by
  unfold evalOne
  have h1 : sumZ (max p.bound q.bound) p.coeff = sumZ p.bound p.coeff :=
    sumZ_extend p.bound (max p.bound q.bound) (Nat.le_max_left _ _) p.coeff p.zero_out
  have h2 : sumZ (max p.bound q.bound) q.coeff = sumZ q.bound q.coeff :=
    sumZ_extend q.bound (max p.bound q.bound) (Nat.le_max_right _ _) q.coeff q.zero_out
  rw [← h1, ← h2]
  exact sumZ_congr _ (fun k _ => h k)

theorem mul_coeff_extend (p q : LPoly) (B : Nat) (hB : p.bound ≤ B) (k : Int) :
    (mul p q).coeff k = sumZ B (fun j => p.coeff j * q.coeff (k - j)) := by
  unfold mul
  dsimp only
  symm
  apply sumZ_extend p.bound B hB
  intro j hj
  rw [p.zero_out j hj, Int.zero_mul]

theorem mul_congr {p1 p2 q1 q2 : LPoly} (hp : Equiv p1 p2) (hq : Equiv q1 q2) :
    Equiv (mul p1 q1) (mul p2 q2) := by
  intro k
  let B := max p1.bound p2.bound
  rw [mul_coeff_extend p1 q1 B (Nat.le_max_left _ _),
      mul_coeff_extend p2 q2 B (Nat.le_max_right _ _)]
  exact sumZ_congr B (fun j _ => by rw [hp j, hq (k - j)])

theorem mul_comm_equiv (p q : LPoly) : Equiv (mul p q) (mul q p) := by
  intro k
  let B := p.bound + q.bound + k.natAbs
  rw [mul_coeff_extend p q B (by omega)]
  have h1 : sumZ B (fun j => p.coeff j * q.coeff (k - j)) =
      sumZ (q.bound + k.natAbs) (fun j => q.coeff (k - j) * p.coeff j) := by
    have hcomm : sumZ B (fun j => p.coeff j * q.coeff (k - j)) =
        sumZ B (fun j => q.coeff (k - j) * p.coeff j) :=
      sumZ_congr B (fun j _ => Int.mul_comm _ _)
    rw [hcomm]
    apply sumZ_extend (q.bound + k.natAbs) B (by omega)
    intro j hj
    have hqz : q.coeff (k - j) = 0 := q.zero_out (k - j) (by omega)
    simp [hqz]
  rw [h1]
  have h2 : sumZ (q.bound + k.natAbs) (fun j => q.coeff (k - j) * p.coeff j) =
      sumZ (q.bound + k.natAbs) (fun j => q.coeff (j + k) * p.coeff (-j)) := by
    rw [← sumZ_neg_arg]
    apply sumZ_congr
    intro j _
    have harg : k - (-j) = j + k := by omega
    rw [harg]
  rw [h2]
  have hshift := sumZ_shift_of_support q.bound k (fun m => q.coeff m * p.coeff (k - m))
    (fun m hm => by rw [q.zero_out m hm, Int.zero_mul])
  have h3 : sumZ (q.bound + k.natAbs) (fun j => q.coeff (j + k) * p.coeff (-j)) =
      sumZ (q.bound + k.natAbs) (fun j => q.coeff (j + k) * p.coeff (k - (j + k))) := by
    apply sumZ_congr
    intro j _
    have harg : k - (j + k) = -j := by omega
    rw [harg]
  rw [h3, hshift]
  rfl

theorem mul_assoc_equiv (p q r : LPoly) : Equiv (mul (mul p q) r) (mul p (mul q r)) := by
  intro k
  unfold mul
  dsimp only
  have h1 : sumZ (p.bound + q.bound)
      (fun j => sumZ p.bound (fun i => p.coeff i * q.coeff (j - i)) * r.coeff (k - j)) =
      sumZ p.bound (fun i => p.coeff i * sumZ (p.bound + q.bound) (fun j => q.coeff (j - i) * r.coeff (k - j))) := by
    have hl : sumZ (p.bound + q.bound)
        (fun j => sumZ p.bound (fun i => p.coeff i * q.coeff (j - i)) * r.coeff (k - j)) =
        sumZ (p.bound + q.bound)
        (fun j => sumZ p.bound (fun i => p.coeff i * (q.coeff (j - i) * r.coeff (k - j)))) := by
      apply sumZ_congr
      intro j _
      rw [← sumZ_mul_right]
      exact sumZ_congr p.bound (fun i _ => Int.mul_assoc _ _ _)
    rw [hl, sumZ_swap]
    exact sumZ_congr p.bound (fun i _ => sumZ_mul_left _ _ _)
  rw [h1]
  apply sumZ_congr p.bound
  intro i hi
  congr 1
  have hshift := sumZ_shift_of_support q.bound (-i)
    (fun m => q.coeff m * r.coeff (k - i - m))
    (fun m hm => by rw [q.zero_out m hm, Int.zero_mul])
  have hB : q.bound + (-i).natAbs ≤ p.bound + q.bound := by omega
  have hext : sumZ (p.bound + q.bound) (fun j => q.coeff (j - i) * r.coeff (k - j)) =
      sumZ (q.bound + (-i).natAbs) (fun j => q.coeff (j - i) * r.coeff (k - j)) := by
    apply sumZ_extend _ _ hB
    intro j hj
    have hqz : q.coeff (j - i) = 0 := q.zero_out (j - i) (by omega)
    simp [hqz]
  rw [hext]
  have harg : sumZ (q.bound + (-i).natAbs) (fun j => q.coeff (j - i) * r.coeff (k - j)) =
      sumZ (q.bound + (-i).natAbs) (fun j => q.coeff (j + -i) * r.coeff (k - i - (j + -i))) := by
    apply sumZ_congr
    intro j _
    have a1 : j - i = j + -i := by omega
    have a2 : k - j = k - i - (j + -i) := by omega
    rw [a1, a2]
  rw [harg, hshift]

theorem mul_add_equiv (p q r : LPoly) : Equiv (mul p (add q r)) (add (mul p q) (mul p r)) := by
  intro k
  simp only [add_coeff]
  unfold mul; dsimp only
  rw [← sumZ_add]
  exact sumZ_congr p.bound (fun j _ => Int.mul_add _ _ _)

theorem add_mul_equiv (p q r : LPoly) : Equiv (mul (add p q) r) (add (mul p r) (mul q r)) := by
  intro k
  exact equiv_trans (mul_comm_equiv _ _)
    (equiv_trans (mul_add_equiv r p q) (fun j => by
      simp only [add_coeff]; rw [mul_comm_equiv r p j, mul_comm_equiv r q j])) k

theorem mul_sub_equiv (p q r : LPoly) : Equiv (mul p (sub q r)) (sub (mul p q) (mul p r)) := by
  intro k
  simp only [sub_coeff]
  unfold mul; dsimp only
  rw [← sumZ_sub]
  exact sumZ_congr p.bound (fun j _ => Int.mul_sub _ _ _)

theorem sub_mul_equiv (p q r : LPoly) : Equiv (mul (sub p q) r) (sub (mul p r) (mul q r)) := by
  intro k
  exact equiv_trans (mul_comm_equiv _ _)
    (equiv_trans (mul_sub_equiv r p q) (fun j => by
      simp only [sub_coeff]; rw [mul_comm_equiv r p j, mul_comm_equiv r q j])) k

theorem mul_smul_left_equiv (c : Int) (p q : LPoly) :
    Equiv (mul (smul c p) q) (smul c (mul p q)) := by
  intro k
  simp only [smul_coeff]
  unfold mul; dsimp only
  rw [← sumZ_mul_left]
  exact sumZ_congr p.bound (fun j _ => Int.mul_assoc _ _ _)

theorem mul_smul_right_equiv (c : Int) (p q : LPoly) :
    Equiv (mul p (smul c q)) (smul c (mul p q)) := by
  intro k
  simp only [smul_coeff]
  unfold mul; dsimp only
  rw [← sumZ_mul_left]
  exact sumZ_congr p.bound (fun j _ => by simp only [smul_coeff]; ac_rfl)

theorem mul_const_left_equiv (c : Int) (p : LPoly) : Equiv (mul (const c) p) (smul c p) := by
  intro k
  simp [mul, const, smul, sumZ]

theorem mul_const_right_equiv (p : LPoly) (c : Int) : Equiv (mul p (const c)) (smul c p) :=
  equiv_trans (mul_comm_equiv p (const c)) (mul_const_left_equiv c p)

theorem conj_mul_equiv (p q : LPoly) : Equiv (conj (mul p q)) (mul (conj p) (conj q)) := by
  intro k
  simp only [conj_coeff]
  unfold mul; dsimp only
  rw [← sumZ_neg_arg p.bound]
  apply sumZ_congr p.bound
  intro j _
  have harg : -k - -j = -(k - j) := by omega
  rw [harg]
  rfl

theorem conj_conj_equiv (p : LPoly) : Equiv (conj (conj p)) p := by
  intro k; simp [conj_coeff]

theorem ct_mul_conj_nonneg (p : LPoly) : 0 ≤ ct (mul p (conj p)) := by
  unfold ct mul conj
  dsimp only
  apply sumZ_nonneg p.bound
  intro j _
  have harg : (0 : Int) - j = -j := by omega
  rw [harg, Int.neg_neg]
  exact int_sq_nonneg _

theorem Dz_add_equiv (p q : LPoly) : Equiv (Dz (add p q)) (add (Dz p) (Dz q)) := by
  intro k; simp [Int.mul_add]

theorem Dz_sub_equiv (p q : LPoly) : Equiv (Dz (sub p q)) (sub (Dz p) (Dz q)) := by
  intro k; simp [Int.mul_sub]

theorem Dz_smul_equiv (c : Int) (p : LPoly) : Equiv (Dz (smul c p)) (smul c (Dz p)) := by
  intro k; simp only [Dz_coeff, smul_coeff]; ac_rfl

theorem Dz_conj_equiv (p : LPoly) : Equiv (Dz (conj p)) (neg (conj (Dz p))) := by
  intro k
  simp only [Dz_coeff, conj_coeff, neg_coeff]
  rw [Int.neg_mul, Int.neg_neg]

theorem Dz_mul_equiv (p q : LPoly) :
    Equiv (Dz (mul p q)) (add (mul (Dz p) q) (mul p (Dz q))) := by
  intro k
  simp only [Dz_coeff, add_coeff]
  change k * sumZ p.bound (fun j => p.coeff j * q.coeff (k - j)) =
      sumZ p.bound (fun j => (Dz p).coeff j * q.coeff (k - j)) +
      sumZ p.bound (fun j => p.coeff j * (Dz q).coeff (k - j))
  rw [← sumZ_mul_left, ← sumZ_add]
  apply sumZ_congr p.bound
  intro j _
  simp only [Dz_coeff]
  have hsplit : k = j + (k - j) := by omega
  calc k * (p.coeff j * q.coeff (k - j))
      = (j + (k - j)) * (p.coeff j * q.coeff (k - j)) := by rw [← hsplit]
    _ = j * (p.coeff j * q.coeff (k - j)) + (k - j) * (p.coeff j * q.coeff (k - j)) := Int.add_mul _ _ _
    _ = j * p.coeff j * q.coeff (k - j) + p.coeff j * ((k - j) * q.coeff (k - j)) := by
        congr 1
        · exact (Int.mul_assoc _ _ _).symm
        · ac_rfl

/-- Exact second derivative of a Hermitian square `A · Ã`:
    `Dz²(A Ã) = (Dz² A) Ã - 2 (Dz A)(Dz A)̃ + A (Dz² A)̃`. -/
theorem Dz_sq_mul_conj_equiv (A : LPoly) :
    Equiv (Dz (Dz (mul A (conj A))))
      (add (sub (mul (Dz (Dz A)) (conj A)) (smul 2 (mul (Dz A) (conj (Dz A)))))
           (mul A (conj (Dz (Dz A))))) := by
  have hmul_neg : ∀ (X Y : LPoly) (k : Int),
      (mul X (neg Y)).coeff k = -(mul X Y).coeff k := by
    intro X Y k
    unfold mul; dsimp only
    rw [← sumZ_neg]
    exact sumZ_congr X.bound (fun j _ => by simp [Int.mul_neg])
  have h1 : Equiv (Dz (mul A (conj A)))
      (sub (mul (Dz A) (conj A)) (mul A (conj (Dz A)))) := by
    intro k
    rw [Dz_mul_equiv A (conj A) k]
    simp only [add_coeff, sub_coeff]
    rw [mul_congr (equiv_refl A) (Dz_conj_equiv A) k, hmul_neg]
    omega
  intro k
  have hDz1 : (Dz (Dz (mul A (conj A)))).coeff k =
      (Dz (sub (mul (Dz A) (conj A)) (mul A (conj (Dz A))))).coeff k := by
    change k * (Dz (mul A (conj A))).coeff k =
      k * (sub (mul (Dz A) (conj A)) (mul A (conj (Dz A)))).coeff k
    rw [h1 k]
  rw [hDz1, Dz_sub_equiv _ _ k]
  simp only [sub_coeff, add_coeff, smul_coeff]
  rw [Dz_mul_equiv (Dz A) (conj A) k, Dz_mul_equiv A (conj (Dz A)) k]
  simp only [add_coeff]
  rw [mul_congr (equiv_refl (Dz A)) (Dz_conj_equiv A) k, hmul_neg,
      mul_congr (equiv_refl A) (Dz_conj_equiv (Dz A)) k, hmul_neg]
  omega

/-- Exact SOS majorant polynomial for `c · Dz²(A Ã)`:
    `majorant(c, A) = c² A Ã + 2 c (Dz A)(Dz A)̃ + (Dz² A)(Dz² A)̃`. -/
def majorant (c : Int) (A : LPoly) : LPoly :=
  add (add (smul (c * c) (mul A (conj A)))
           (smul (2 * c) (mul (Dz A) (conj (Dz A)))))
      (mul (Dz (Dz A)) (conj (Dz (Dz A))))

/-- First exact SOS identity:
    `majorant(c, A) + c · Dz²(A Ã) = (c A + Dz² A)(c A + Dz² A)̃`. -/
theorem majorant_add_sos (c : Int) (A : LPoly) :
    Equiv (add (majorant c A) (smul c (Dz (Dz (mul A (conj A))))))
      (mul (add (smul c A) (Dz (Dz A))) (conj (add (smul c A) (Dz (Dz A))))) := by
  intro k
  have hconj : Equiv (conj (add (smul c A) (Dz (Dz A))))
      (add (smul c (conj A)) (conj (Dz (Dz A)))) := fun _ => rfl
  have hR : (mul (add (smul c A) (Dz (Dz A))) (conj (add (smul c A) (Dz (Dz A))))).coeff k =
      c * c * (mul A (conj A)).coeff k + c * (mul A (conj (Dz (Dz A)))).coeff k +
      (c * (mul (Dz (Dz A)) (conj A)).coeff k + (mul (Dz (Dz A)) (conj (Dz (Dz A)))).coeff k) := by
    rw [mul_congr (equiv_refl _) hconj k, add_mul_equiv _ _ _ k]
    simp only [add_coeff]
    rw [mul_add_equiv _ _ _ k, mul_add_equiv _ _ _ k]
    simp only [add_coeff]
    rw [mul_smul_left_equiv _ _ _ k, mul_smul_left_equiv _ _ _ k,
        mul_smul_right_equiv _ _ _ k]
    simp only [smul_coeff]
    rw [mul_smul_right_equiv _ _ _ k]
    simp only [smul_coeff]
    rw [Int.mul_assoc]
  rw [hR]
  unfold majorant
  simp only [add_coeff, smul_coeff]
  rw [Dz_sq_mul_conj_equiv A k]
  simp only [add_coeff, sub_coeff, smul_coeff]
  rw [Int.mul_add, Int.mul_sub]
  have h2c : c * (2 * (mul (Dz A) (conj (Dz A))).coeff k) =
      2 * c * (mul (Dz A) (conj (Dz A))).coeff k := by ac_rfl
  rw [h2c]
  omega

/-- Second exact SOS identity:
    `majorant(c, A) - c · Dz²(A Ã) = (c A - Dz² A)(c A - Dz² A)̃ + 4 c (Dz A)(Dz A)̃`. -/
theorem majorant_sub_sos (c : Int) (A : LPoly) :
    Equiv (sub (majorant c A) (smul c (Dz (Dz (mul A (conj A))))))
      (add (mul (sub (smul c A) (Dz (Dz A))) (conj (sub (smul c A) (Dz (Dz A)))))
           (smul (4 * c) (mul (Dz A) (conj (Dz A))))) := by
  intro k
  have hconj : Equiv (conj (sub (smul c A) (Dz (Dz A))))
      (sub (smul c (conj A)) (conj (Dz (Dz A)))) := fun _ => rfl
  have hR : (mul (sub (smul c A) (Dz (Dz A))) (conj (sub (smul c A) (Dz (Dz A))))).coeff k =
      (c * c * (mul A (conj A)).coeff k - c * (mul A (conj (Dz (Dz A)))).coeff k) -
      (c * (mul (Dz (Dz A)) (conj A)).coeff k - (mul (Dz (Dz A)) (conj (Dz (Dz A)))).coeff k) := by
    rw [mul_congr (equiv_refl _) hconj k, sub_mul_equiv _ _ _ k]
    simp only [sub_coeff]
    rw [mul_sub_equiv _ _ _ k, mul_sub_equiv _ _ _ k]
    simp only [sub_coeff]
    rw [mul_smul_left_equiv _ _ _ k, mul_smul_left_equiv _ _ _ k,
        mul_smul_right_equiv _ _ _ k]
    simp only [smul_coeff]
    rw [mul_smul_right_equiv _ _ _ k]
    simp only [smul_coeff]
    rw [Int.mul_assoc]
  unfold majorant
  simp only [add_coeff, sub_coeff, smul_coeff]
  rw [hR, Dz_sq_mul_conj_equiv A k]
  simp only [add_coeff, sub_coeff, smul_coeff]
  rw [Int.mul_add, Int.mul_sub]
  have h2c : c * (2 * (mul (Dz A) (conj (Dz A))).coeff k) =
      2 * c * (mul (Dz A) (conj (Dz A))).coeff k := by ac_rfl
  have h4c : 4 * c * (mul (Dz A) (conj (Dz A))).coeff k =
      2 * c * (mul (Dz A) (conj (Dz A))).coeff k +
      2 * c * (mul (Dz A) (conj (Dz A))).coeff k := by
    have h4 : (4 : Int) * c = 2 * c + 2 * c := by omega
    rw [h4, Int.add_mul]
  rw [h2c, h4c]
  omega

/-- Key SOS Positivity Lemma: for any `B` and `C`, `0 ≤ ct((B B̃)(C C̃))`. -/
theorem ct_mul_hermitian_nonneg (B C : LPoly) :
    0 ≤ ct (mul (mul B (conj B)) (mul C (conj C))) := by
  have heq : Equiv (mul (mul B (conj B)) (mul C (conj C)))
      (mul (mul B C) (conj (mul B C))) := by
    apply equiv_trans (mul_assoc_equiv B (conj B) (mul C (conj C)))
    have h1 : Equiv (mul (conj B) (mul C (conj C))) (mul C (mul (conj B) (conj C))) := by
      apply equiv_trans (equiv_symm (mul_assoc_equiv (conj B) C (conj C)))
      apply equiv_trans (mul_congr (mul_comm_equiv (conj B) C) (equiv_refl (conj C)))
      exact mul_assoc_equiv C (conj B) (conj C)
    apply equiv_trans (mul_congr (equiv_refl B) h1)
    apply equiv_trans (equiv_symm (mul_assoc_equiv B C (mul (conj B) (conj C))))
    exact mul_congr (equiv_refl (mul B C)) (equiv_symm (conj_mul_equiv B C))
  rw [ct_eq_of_equiv heq]
  exact ct_mul_conj_nonneg (mul B C)

theorem evalOne_add (p q : LPoly) : evalOne (add p q) = evalOne p + evalOne q := by
  unfold evalOne add
  dsimp only
  rw [sumZ_add]
  rw [sumZ_extend p.bound (max p.bound q.bound) (Nat.le_max_left _ _) p.coeff p.zero_out,
      sumZ_extend q.bound (max p.bound q.bound) (Nat.le_max_right _ _) q.coeff q.zero_out]

theorem evalOne_sub (p q : LPoly) : evalOne (sub p q) = evalOne p - evalOne q := by
  unfold evalOne sub
  dsimp only
  rw [sumZ_sub]
  rw [sumZ_extend p.bound (max p.bound q.bound) (Nat.le_max_left _ _) p.coeff p.zero_out,
      sumZ_extend q.bound (max p.bound q.bound) (Nat.le_max_right _ _) q.coeff q.zero_out]

theorem evalOne_smul (c : Int) (p : LPoly) : evalOne (smul c p) = c * evalOne p := by
  unfold evalOne smul; dsimp only; exact sumZ_mul_left _ _ _

theorem evalOne_const (c : Int) : evalOne (const c) = c := rfl

theorem evalOne_mul (p q : LPoly) : evalOne (mul p q) = evalOne p * evalOne q := by
  unfold evalOne mul
  dsimp only
  rw [sumZ_swap]
  have hinner : ∀ j, j.natAbs ≤ p.bound →
      sumZ (p.bound + q.bound) (fun k => p.coeff j * q.coeff (k - j)) =
      p.coeff j * sumZ q.bound q.coeff := by
    intro j hj
    rw [sumZ_mul_left]
    congr 1
    have hext : sumZ (p.bound + q.bound) (fun k => q.coeff (k - j)) =
        sumZ (q.bound + (-j).natAbs) (fun k => q.coeff (k - j)) := by
      apply sumZ_extend _ _ (by omega)
      intro k hk
      exact q.zero_out (k - j) (by omega)
    rw [hext]
    have harg : sumZ (q.bound + (-j).natAbs) (fun k => q.coeff (k - j)) =
        sumZ (q.bound + (-j).natAbs) (fun k => q.coeff (k + -j)) :=
      sumZ_congr _ (fun k _ => by congr 1)
    rw [harg]
    exact sumZ_shift_of_support q.bound (-j) q.coeff q.zero_out
  rw [sumZ_congr p.bound hinner, sumZ_mul_right]

/-! ## Shifted Dirichlet / Fejér / de la Vallée Poussin Kernel over `ℤ[z, z⁻¹]` -/

/-- Shifted Dirichlet polynomial `D_m(z) = ∑_{j = 0}^{m - 1} z^{j - ⌊m/2⌋}`. -/
def dirichletShift (m : Nat) : LPoly :=
  ⟨m,
   fun k => if -((m / 2 : Nat) : Int) ≤ k ∧ k < (m : Int) - ((m / 2 : Nat) : Int) then 1 else 0,
   fun k hk => by
     have hnot : ¬(-((m / 2 : Nat) : Int) ≤ k ∧ k < (m : Int) - ((m / 2 : Nat) : Int)) :=
       fun ⟨ha, hb⟩ => by omega
     exact ite_eq_right_iff.mpr (fun hp => absurd hp hnot)⟩

/-- Fejér kernel `F_m(z) = D_m(z) · D_m(z)̃`. -/
def fejer (m : Nat) : LPoly := mul (dirichletShift m) (conj (dirichletShift m))

/-- Exact coefficient of `F_m(z)`: `(F_m)_k = max(0, m - |k|)`. -/
theorem fejer_coeff (m : Nat) (k : Int) :
    (fejer m).coeff k = if k.natAbs < m then ((m - k.natAbs : Nat) : Int) else 0 := by
  unfold fejer mul conj dirichletShift
  dsimp only
  let s : Int := ((m / 2 : Nat) : Int)
  let loK : Int := if 0 ≤ k then k - s else -s
  let hiK : Int := if 0 ≤ k then (m : Int) - s else k + ((m : Int) - s)
  have hpt : ∀ j, j.natAbs ≤ m →
      (if -s ≤ j ∧ j < (m : Int) - s then (1 : Int) else 0) *
      (if -s ≤ -(k - j) ∧ -(k - j) < (m : Int) - s then (1 : Int) else 0) =
      if (loK ≤ j ∧ j < hiK) then 1 else 0 := by
    intro j _
    by_cases hk0 : 0 ≤ k
    · have hlo : loK = k - s := ite_eq_left_iff.mpr (fun hn => absurd hk0 hn)
      have hhi : hiK = (m : Int) - s := ite_eq_left_iff.mpr (fun hn => absurd hk0 hn)
      rw [hlo, hhi]
      by_cases h1 : -s ≤ j ∧ j < (m : Int) - s
      · by_cases h2 : -s ≤ -(k - j) ∧ -(k - j) < (m : Int) - s
        · have h3 : k - s ≤ j ∧ j < (m : Int) - s := ⟨by omega, by omega⟩
          rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
              ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
              ite_eq_left_iff.mpr (fun hn => absurd h3 hn)]; rfl
        · have h3 : ¬(k - s ≤ j ∧ j < (m : Int) - s) := fun ⟨ha, hb⟩ => h2 ⟨by omega, by omega⟩
          rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
              ite_eq_right_iff.mpr (fun hp => absurd hp h2),
              ite_eq_right_iff.mpr (fun hp => absurd hp h3)]; rfl
      · have h3 : ¬(k - s ≤ j ∧ j < (m : Int) - s) := fun ⟨ha, hb⟩ => h1 ⟨by omega, by omega⟩
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
            ite_eq_right_iff.mpr (fun hp => absurd hp h3)]; simp
    · have hlo : loK = -s := ite_eq_right_iff.mpr (fun hp => absurd hp hk0)
      have hhi : hiK = k + ((m : Int) - s) := ite_eq_right_iff.mpr (fun hp => absurd hp hk0)
      rw [hlo, hhi]
      by_cases h1 : -s ≤ j ∧ j < (m : Int) - s
      · by_cases h2 : -s ≤ -(k - j) ∧ -(k - j) < (m : Int) - s
        · have h3 : -s ≤ j ∧ j < k + ((m : Int) - s) := ⟨by omega, by omega⟩
          rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
              ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
              ite_eq_left_iff.mpr (fun hn => absurd h3 hn)]; rfl
        · have h3 : ¬(-s ≤ j ∧ j < k + ((m : Int) - s)) := fun ⟨ha, hb⟩ => h2 ⟨by omega, by omega⟩
          rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
              ite_eq_right_iff.mpr (fun hp => absurd hp h2),
              ite_eq_right_iff.mpr (fun hp => absurd hp h3)]; rfl
      · have h3 : ¬(-s ≤ j ∧ j < k + ((m : Int) - s)) := fun ⟨ha, hb⟩ => h1 ⟨by omega, by omega⟩
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
            ite_eq_right_iff.mpr (fun hp => absurd hp h3)]; simp
  rw [sumZ_congr m hpt]
  have hinterval : ∀ (B : Nat) (lo hi : Int), -(B : Int) ≤ lo → hi ≤ (B : Int) + 1 →
      sumZ B (fun j => if lo ≤ j ∧ j < hi then (1 : Int) else 0) = if lo ≤ hi then hi - lo else 0 := by
    intro B
    induction B with
    | zero =>
      intro lo hi hlo hhi
      simp only [sumZ]
      by_cases h : lo ≤ 0 ∧ 0 < hi
      · have hle : lo ≤ hi := by omega
        rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
            ite_eq_left_iff.mpr (fun hn => absurd hle hn)]; omega
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
        by_cases hle : lo ≤ hi
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hle hn)]
          have h0 : lo = hi := by
            by_cases h1 : lo ≤ 0
            · by_cases h2 : 0 < hi
              · exact absurd ⟨h1, h2⟩ h
              · omega
            · omega
          omega
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hle)]
    | succ B ih =>
      intro lo hi hlo hhi
      simp only [sumZ]
      let lo' : Int := if lo ≤ -(B : Int) then -(B : Int) else lo
      let hi' : Int := if hi ≤ (B : Int) + 1 then hi else (B : Int) + 1
      have hlo'_ge : -(B : Int) ≤ lo' := by
        dsimp only [lo']; by_cases h : lo ≤ -(B : Int)
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; omega
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]; omega
      have hhi'_le : hi' ≤ (B : Int) + 1 := by
        dsimp only [hi']; by_cases h : hi ≤ (B : Int) + 1
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; omega
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]; omega
      have hsub : sumZ B (fun j => if lo ≤ j ∧ j < hi then (1 : Int) else 0) =
          sumZ B (fun j => if lo' ≤ j ∧ j < hi' then (1 : Int) else 0) := by
        apply sumZ_congr B
        intro j hj
        have hlo_iff : lo ≤ j ↔ lo' ≤ j := by
          dsimp only [lo']; by_cases h : lo ≤ -(B : Int)
          · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
            exact ⟨fun _ => by omega, fun _ => by omega⟩
          · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
        have hhi_iff : j < hi ↔ j < hi' := by
          clear hlo_iff
          dsimp only [hi']; by_cases h : hi ≤ (B : Int) + 1
          · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
          · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
            exact ⟨fun _ => by omega, fun _ => by omega⟩
        by_cases h : lo ≤ j ∧ j < hi
        · have h' : lo' ≤ j ∧ j < hi' := ⟨hlo_iff.mp h.1, hhi_iff.mp h.2⟩
          rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
              ite_eq_left_iff.mpr (fun hn => absurd h' hn)]
        · have h' : ¬(lo' ≤ j ∧ j < hi') := fun ⟨ha, hb⟩ => h ⟨hlo_iff.mpr ha, hhi_iff.mpr hb⟩
          rw [ite_eq_right_iff.mpr (fun hp => absurd hp h),
              ite_eq_right_iff.mpr (fun hp => absurd hp h')]
      rw [hsub, ih lo' hi' hlo'_ge hhi'_le]
      dsimp only [lo', hi']
      by_cases hl : lo ≤ -(B : Int) <;> by_cases hr : hi ≤ (B : Int) + 1
      · simp only [hl, hr, ↓reduceIte]
        have h1 : ¬(lo ≤ ((B + 1 : Nat) : Int) ∧ ((B + 1 : Nat) : Int) < hi) := fun ⟨_, hb⟩ => by omega
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1)]; clear h1
        by_cases h2 : lo ≤ -((B + 1 : Nat) : Int) ∧ -((B + 1 : Nat) : Int) < hi
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
          have h2a := h2.1; have h2b := h2.2; clear h2
          by_cases h3 : -(B : Int) ≤ hi
          · have h4 : lo ≤ hi := by omega
            simp only [h3, h4, ↓reduceIte]; omega
          · have h4 : lo ≤ hi := by omega
            simp only [h3, h4, ↓reduceIte]; omega
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2)]
          have h2disj : ¬(lo ≤ -((B + 1 : Nat) : Int)) ∨ ¬(-((B + 1 : Nat) : Int) < hi) := by
            by_cases ha : lo ≤ -((B + 1 : Nat) : Int)
            · exact Or.inr (fun hb => h2 ⟨ha, hb⟩)
            · exact Or.inl ha
          clear h2
          by_cases h3 : -(B : Int) ≤ hi
          · have h4 : lo ≤ hi := by omega
            simp only [h3, h4, ↓reduceIte]
            rcases h2disj with ha | hb <;> omega
          · by_cases h4 : lo ≤ hi
            · simp only [h3, h4, ↓reduceIte]
              rcases h2disj with ha | hb <;> omega
            · simp only [h3, h4, ↓reduceIte]; omega
      · simp only [hl, hr, ↓reduceIte]
        have h1 : lo ≤ ((B + 1 : Nat) : Int) ∧ ((B + 1 : Nat) : Int) < hi := ⟨by omega, by omega⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn)]; clear h1
        have h3 : -(B : Int) ≤ (B : Int) + 1 := by omega
        have h4 : lo ≤ hi := by omega
        simp only [h3, h4, ↓reduceIte]
        by_cases h2 : lo ≤ -((B + 1 : Nat) : Int) ∧ -((B + 1 : Nat) : Int) < hi
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
          have h2a := h2.1; have h2b := h2.2; clear h2
          omega
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2)]
          have h2disj : ¬(lo ≤ -((B + 1 : Nat) : Int)) ∨ ¬(-((B + 1 : Nat) : Int) < hi) := by
            by_cases ha : lo ≤ -((B + 1 : Nat) : Int)
            · exact Or.inr (fun hb => h2 ⟨ha, hb⟩)
            · exact Or.inl ha
          clear h2
          rcases h2disj with ha | hb <;> omega
      · simp only [hl, hr, ↓reduceIte]
        have h1 : ¬(lo ≤ ((B + 1 : Nat) : Int) ∧ ((B + 1 : Nat) : Int) < hi) := fun ⟨_, hb⟩ => by omega
        have h2 : ¬(lo ≤ -((B + 1 : Nat) : Int) ∧ -((B + 1 : Nat) : Int) < hi) := fun ⟨ha, _⟩ => by omega
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
            ite_eq_right_iff.mpr (fun hp => absurd hp h2)]
        clear h1 h2
        omega
      · simp only [hl, hr, ↓reduceIte]
        have h2 : ¬(lo ≤ -((B + 1 : Nat) : Int) ∧ -((B + 1 : Nat) : Int) < hi) := fun ⟨ha, _⟩ => by omega
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2)]; clear h2
        by_cases h1 : lo ≤ ((B + 1 : Nat) : Int) ∧ ((B + 1 : Nat) : Int) < hi
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn)]
          have h1a := h1.1; have h1b := h1.2; clear h1
          have h4 : lo ≤ hi := by omega
          by_cases h3 : lo ≤ (B : Int) + 1
          · simp only [h3, h4, ↓reduceIte]; omega
          · simp only [h3, h4, ↓reduceIte]; omega
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1)]
          have h1disj : ¬(lo ≤ ((B + 1 : Nat) : Int)) ∨ ¬(((B + 1 : Nat) : Int) < hi) := by
            by_cases ha : lo ≤ ((B + 1 : Nat) : Int)
            · exact Or.inr (fun hb => h1 ⟨ha, hb⟩)
            · exact Or.inl ha
          clear h1
          have h3 : ¬(lo ≤ (B : Int) + 1) := by
            rcases h1disj with ha | hb <;> omega
          by_cases h4 : lo ≤ hi
          · simp only [h3, h4, ↓reduceIte]
            rcases h1disj with ha | hb <;> omega
          · simp only [h3, h4, ↓reduceIte]; omega
  by_cases hlt : k.natAbs < m
  · have hlo : -(m : Int) ≤ loK := by
      dsimp only [loK]; by_cases hk0 : 0 ≤ k
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hk0 hn)]; omega
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hk0)]; omega
    have hhi : hiK ≤ (m : Int) + 1 := by
      dsimp only [hiK]; by_cases hk0 : 0 ≤ k
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hk0 hn)]; omega
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hk0)]; omega
    rw [hinterval m _ _ hlo hhi]
    simp only [hlt, ↓reduceIte]
    dsimp only [loK, hiK]
    by_cases hk0 : 0 ≤ k
    · simp only [hk0, ↓reduceIte]
      have hle : k - s ≤ (m : Int) - s := by omega
      simp only [hle, ↓reduceIte]; omega
    · simp only [hk0, ↓reduceIte]
      have hle : -s ≤ k + ((m : Int) - s) := by omega
      simp only [hle, ↓reduceIte]; omega
  · have hz : ∀ j, j.natAbs ≤ m → (if loK ≤ j ∧ j < hiK then (1 : Int) else 0) = 0 := by
      intro j _
      have hnot : ¬(loK ≤ j ∧ j < hiK) := by
        intro ⟨ha, hb⟩
        dsimp only [loK, hiK] at ha hb
        by_cases hk0 : 0 ≤ k
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hk0 hn)] at ha hb; omega
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hk0)] at ha hb; omega
      exact ite_eq_right_iff.mpr (fun hp => absurd hp hnot)
    rw [sumZ_congr m hz, sumZ_zero]
    exact (ite_eq_right_iff.mpr (fun hp => absurd hp hlt)).symm

/-- Shifted power sum `∑_{j = -⌊m/2⌋}^{m - ⌊m/2⌋ - 1} j^p`. -/
def sumPowShift (m p : Nat) : Int :=
  sumZ m (fun k =>
    if -((m / 2 : Nat) : Int) ≤ k ∧ k < (m : Int) - ((m / 2 : Nat) : Int) then k ^ p else 0)

theorem ct_majorant_dirichletShift (c : Int) (m : Nat) :
    ct (majorant c (dirichletShift m)) =
      c * c * (m : Int) + 2 * c * sumPowShift m 2 + sumPowShift m 4 := by
  unfold majorant
  simp only [ct_add, ct_smul]
  have h0 : ct (mul (dirichletShift m) (conj (dirichletShift m))) = (m : Int) := by
    have h := fejer_coeff m 0
    change (fejer m).coeff 0 = (m : Int)
    rw [h]
    cases m with
    | zero => rfl
    | succ m' => simp
  have h2 : ct (mul (Dz (dirichletShift m)) (conj (Dz (dirichletShift m)))) = sumPowShift m 2 := by
    unfold ct mul conj Dz dirichletShift sumPowShift
    dsimp only
    apply sumZ_congr m
    intro j _
    have harg : -(0 - j) = j := by omega
    rw [harg]
    by_cases h : -((m / 2 : Nat) : Int) ≤ j ∧ j < (m : Int) - ((m / 2 : Nat) : Int)
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      simp [Int.pow_succ]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      simp
  have h4 : ct (mul (Dz (Dz (dirichletShift m))) (conj (Dz (Dz (dirichletShift m))))) = sumPowShift m 4 := by
    unfold ct mul conj Dz dirichletShift sumPowShift
    dsimp only
    apply sumZ_congr m
    intro j _
    have harg : -(0 - j) = j := by omega
    rw [harg]
    by_cases h : -((m / 2 : Nat) : Int) ≤ j ∧ j < (m : Int) - ((m / 2 : Nat) : Int)
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      simp only [Int.mul_one, Int.pow_succ, Int.pow_zero, Int.one_mul]
      ac_rfl
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      simp
  rw [h0, h2, h4]

/-- Exact power sums `∑_{k = 1}^{N} k^2` and `∑_{k = 1}^{N} k^4` over `Int`. -/
def sumSqInt : Nat → Int
  | 0 => 0
  | n + 1 => sumSqInt n + ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)

def sumFourthInt : Nat → Int
  | 0 => 0
  | n + 1 => sumFourthInt n +
      ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)

theorem int_sq_step (x : Int) :
    (x - 1) * x * (2 * x - 1) + 6 * (x * x) = x * (x + 1) * (2 * x + 1) := by
  have hL : (x - 1) * x * (2 * x - 1) = 2 * (x * x * x) - 3 * (x * x) + x := by
    have a1 : (x - 1) * x = x * x - x := by rw [Int.sub_mul, Int.one_mul]
    rw [a1, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : x * x * (2 * x) = 2 * (x * x * x) := by ac_rfl
    have e2 : x * (2 * x) = 2 * (x * x) := by ac_rfl
    rw [e1, e2, Int.mul_one, Int.mul_one]; omega
  have hR : x * (x + 1) * (2 * x + 1) = 2 * (x * x * x) + 3 * (x * x) + x := by
    have a1 : x * (x + 1) = x * x + x := by rw [Int.mul_add, Int.mul_one]
    rw [a1, Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : x * x * (2 * x) = 2 * (x * x * x) := by ac_rfl
    have e2 : x * (2 * x) = 2 * (x * x) := by ac_rfl
    rw [e1, e2, Int.mul_one, Int.mul_one]; omega
  rw [hL, hR]; omega

theorem six_mul_sumSqInt : (n : Nat) →
    6 * sumSqInt n = (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1)
  | 0 => rfl
  | n + 1 => by
    change 6 * (sumSqInt n + ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) =
      ((n + 1 : Nat) : Int) * (((n + 1 : Nat) : Int) + 1) * (2 * ((n + 1 : Nat) : Int) + 1)
    rw [Int.mul_add, six_mul_sumSqInt n]
    let x : Int := ((n + 1 : Nat) : Int)
    have h1 : (n : Int) = x - 1 := by omega
    have h2 : (n : Int) + 1 = x := by omega
    have h3 : 2 * (n : Int) + 1 = 2 * x - 1 := by omega
    change (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) + 6 * (x * x) = x * (x + 1) * (2 * x + 1)
    rw [h2, h3, h1]
    exact int_sq_step x

theorem int_fourth_step (x : Int) :
    (x - 1) * x * (2 * x - 1) * (3 * (x * x) - 3 * x - 1) + 30 * (x * x * x * x) =
    x * (x + 1) * (2 * x + 1) * (3 * (x * x) + 3 * x - 1) := by
  have pL : (x - 1) * x * (2 * x - 1) = 2 * (x * x * x) - 3 * (x * x) + x := by
    have a1 : (x - 1) * x = x * x - x := by rw [Int.sub_mul, Int.one_mul]
    rw [a1, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : x * x * (2 * x) = 2 * (x * x * x) := by ac_rfl
    have e2 : x * (2 * x) = 2 * (x * x) := by ac_rfl
    rw [e1, e2, Int.mul_one, Int.mul_one]; omega
  have pR : x * (x + 1) * (2 * x + 1) = 2 * (x * x * x) + 3 * (x * x) + x := by
    have a1 : x * (x + 1) = x * x + x := by rw [Int.mul_add, Int.mul_one]
    rw [a1, Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : x * x * (2 * x) = 2 * (x * x * x) := by ac_rfl
    have e2 : x * (2 * x) = 2 * (x * x) := by ac_rfl
    rw [e1, e2, Int.mul_one, Int.mul_one]; omega
  have h23 : (2 : Int) * 3 = 6 := rfl
  have h33 : (3 : Int) * 3 = 9 := rfl
  have hL : (2 * (x * x * x) - 3 * (x * x) + x) * (3 * (x * x) - 3 * x - 1) =
      6 * (x * x * x * x * x) - 15 * (x * x * x * x) + 10 * (x * x * x) - x := by
    rw [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub,
        Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one, Int.mul_one]
    have m5 : 2 * (x * x * x) * (3 * (x * x)) = 6 * (x * x * x * x * x) := by
      calc _ = (2 * 3) * (x * x * x * x * x) := by ac_rfl
        _ = _ := by rw [h23]
    have m4a : 2 * (x * x * x) * (3 * x) = 6 * (x * x * x * x) := by
      calc _ = (2 * 3) * (x * x * x * x) := by ac_rfl
        _ = _ := by rw [h23]
    have m4b : 3 * (x * x) * (3 * (x * x)) = 9 * (x * x * x * x) := by
      calc _ = (3 * 3) * (x * x * x * x) := by ac_rfl
        _ = _ := by rw [h33]
    have m3a : 3 * (x * x) * (3 * x) = 9 * (x * x * x) := by
      calc _ = (3 * 3) * (x * x * x) := by ac_rfl
        _ = _ := by rw [h33]
    have m3b : x * (3 * (x * x)) = 3 * (x * x * x) := by ac_rfl
    have m2a : x * (3 * x) = 3 * (x * x) := by ac_rfl
    rw [m5, m4a, m4b, m3a, m3b, m2a]; omega
  have hR : (2 * (x * x * x) + 3 * (x * x) + x) * (3 * (x * x) + 3 * x - 1) =
      6 * (x * x * x * x * x) + 15 * (x * x * x * x) + 10 * (x * x * x) - x := by
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one, Int.mul_one]
    have m5 : 2 * (x * x * x) * (3 * (x * x)) = 6 * (x * x * x * x * x) := by
      calc _ = (2 * 3) * (x * x * x * x * x) := by ac_rfl
        _ = _ := by rw [h23]
    have m4a : 2 * (x * x * x) * (3 * x) = 6 * (x * x * x * x) := by
      calc _ = (2 * 3) * (x * x * x * x) := by ac_rfl
        _ = _ := by rw [h23]
    have m4b : 3 * (x * x) * (3 * (x * x)) = 9 * (x * x * x * x) := by
      calc _ = (3 * 3) * (x * x * x * x) := by ac_rfl
        _ = _ := by rw [h33]
    have m3a : 3 * (x * x) * (3 * x) = 9 * (x * x * x) := by
      calc _ = (3 * 3) * (x * x * x) := by ac_rfl
        _ = _ := by rw [h33]
    have m3b : x * (3 * (x * x)) = 3 * (x * x * x) := by ac_rfl
    have m2a : x * (3 * x) = 3 * (x * x) := by ac_rfl
    rw [m5, m4a, m4b, m3a, m3b, m2a]; omega
  rw [pL, pR, hL, hR]; omega

theorem thirty_mul_sumFourthInt : (n : Nat) →
    30 * sumFourthInt n =
      (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) * (3 * ((n : Int) * (n : Int)) + 3 * (n : Int) - 1)
  | 0 => rfl
  | n + 1 => by
    change 30 * (sumFourthInt n + ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) =
      ((n + 1 : Nat) : Int) * (((n + 1 : Nat) : Int) + 1) * (2 * ((n + 1 : Nat) : Int) + 1) *
        (3 * (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) + 3 * ((n + 1 : Nat) : Int) - 1)
    rw [Int.mul_add, thirty_mul_sumFourthInt n]
    let x : Int := ((n + 1 : Nat) : Int)
    have h1 : (n : Int) = x - 1 := by omega
    have h2 : (n : Int) + 1 = x := by omega
    have h3 : 2 * (n : Int) + 1 = 2 * x - 1 := by omega
    have h4 : 3 * ((n : Int) * (n : Int)) + 3 * (n : Int) - 1 = 3 * (x * x) - 3 * x - 1 := by
      have hxsq : (x - 1) * (x - 1) = x * x - 2 * x + 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]; omega
      rw [h1, hxsq, Int.mul_add, Int.mul_sub, Int.mul_sub]
      have h32 : 3 * (2 * x) = 6 * x := by omega
      rw [h32]; omega
    change (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) * (3 * ((n : Int) * (n : Int)) + 3 * (n : Int) - 1) +
        30 * (x * x * x * x) =
      x * (x + 1) * (2 * x + 1) * (3 * (x * x) + 3 * x - 1)
    rw [h4, h2, h3, h1]
    exact int_fourth_step x

theorem sumZ_sq_eq (N : Nat) : sumZ N (fun k => k ^ 2) = 2 * sumSqInt N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumZ, sumSqInt]
    rw [ih]
    let x : Int := ((N + 1 : Nat) : Int)
    change 2 * sumSqInt N + x ^ 2 + (-x) ^ 2 = 2 * (sumSqInt N + x * x)
    have hp : x ^ 2 = x * x := by simp [Int.pow_succ]
    have hm : (-x) ^ 2 = x * x := by simp [Int.pow_succ, Int.neg_mul_neg]
    rw [hp, hm]; omega

theorem sumZ_fourth_eq (N : Nat) : sumZ N (fun k => k ^ 4) = 2 * sumFourthInt N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumZ, sumFourthInt]
    rw [ih]
    let x : Int := ((N + 1 : Nat) : Int)
    change 2 * sumFourthInt N + x ^ 4 + (-x) ^ 4 = 2 * (sumFourthInt N + x * x * x * x)
    have hp : x ^ 4 = x * x * x * x := by simp [Int.pow_succ]
    have hm : (-x) ^ 4 = x * x * x * x := by
      simp [Int.pow_succ, Int.mul_neg, Int.neg_mul]
    rw [hp, hm]; omega

theorem sumPowShift_le_sumZ (m p : Nat) (heven : p = 2 ∨ p = 4) :
    sumPowShift m p ≤ sumZ (m / 2) (fun k => k ^ p) := by
  unfold sumPowShift
  have hext : sumZ m (fun k =>
      if -((m / 2 : Nat) : Int) ≤ k ∧ k < (m : Int) - ((m / 2 : Nat) : Int) then k ^ p else 0) =
      sumZ (m / 2) (fun k =>
      if -((m / 2 : Nat) : Int) ≤ k ∧ k < (m : Int) - ((m / 2 : Nat) : Int) then k ^ p else 0) := by
    apply sumZ_extend (m / 2) m (Nat.div_le_self m 2)
    intro k hk
    have hnot : ¬(-((m / 2 : Nat) : Int) ≤ k ∧ k < (m : Int) - ((m / 2 : Nat) : Int)) :=
      fun ⟨ha, hb⟩ => by omega
    exact ite_eq_right_iff.mpr (fun hp => absurd hp hnot)
  rw [hext]
  have hdiff : 0 ≤ sumZ (m / 2) (fun k =>
      k ^ p - (if -((m / 2 : Nat) : Int) ≤ k ∧ k < (m : Int) - ((m / 2 : Nat) : Int) then k ^ p else 0)) := by
    apply sumZ_nonneg
    intro k _
    by_cases h : -((m / 2 : Nat) : Int) ≤ k ∧ k < (m : Int) - ((m / 2 : Nat) : Int)
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; omega
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      rcases heven with rfl | rfl
      · have hsq : k ^ 2 = k * k := by simp [Int.pow_succ]
        rw [hsq]; have := int_sq_nonneg k; omega
      · have hq : k ^ 4 = (k * k) * (k * k) := by simp [Int.pow_succ]; ac_rfl
        rw [hq]; have := int_sq_nonneg (k * k); omega
  rw [sumZ_sub] at hdiff
  omega

/-- Exact Shifted-Dirichlet Quartic Bound for `m = 2d` and `m = d` (`d ≥ 1`):
    `ct(majorant(d², D_{2d})) + ct(majorant(d², D_d)) ≤ 6 d⁵`. -/
theorem ct_vallee_poussin_majorant_le (d : Nat) (hd : 1 ≤ d) :
    ct (majorant ((d : Int) * (d : Int)) (dirichletShift (2 * d))) +
    ct (majorant ((d : Int) * (d : Int)) (dirichletShift d)) ≤
    6 * ((d : Int) * (d : Int) * (d : Int) * (d : Int) * (d : Int)) := by
  rw [ct_majorant_dirichletShift, ct_majorant_dirichletShift]
  let D : Int := (d : Int)
  have h2d_div : 2 * d / 2 = d := by omega
  have h2d_2 : sumPowShift (2 * d) 2 = 2 * sumSqInt d - D * D := by
    unfold sumPowShift
    rw [h2d_div]
    have hext := sumZ_extend d (2 * d) (by omega)
      (fun k => if -D ≤ k ∧ k < ((2 * d : Nat) : Int) - D then k ^ 2 else 0)
      (fun k hk => by
        have hnot : ¬(-D ≤ k ∧ k < ((2 * d : Nat) : Int) - D) := fun ⟨ha, hb⟩ => by omega
        exact ite_eq_right_iff.mpr (fun hp => absurd hp hnot))
    rw [hext]
    have hdiff : sumZ d (fun k => k ^ 2) -
        sumZ d (fun k => if -D ≤ k ∧ k < ((2 * d : Nat) : Int) - D then k ^ 2 else 0) =
        sumZ d (fun k => if k = D then k ^ 2 else 0) := by
      rw [← sumZ_sub]
      apply sumZ_congr d
      intro k hk
      by_cases hkd : k = D
      · subst hkd
        have hnot : ¬(-D ≤ D ∧ D < ((2 * d : Nat) : Int) - D) := fun ⟨_, hb⟩ => by omega
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hnot),
            ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        omega
      · have hin : -D ≤ k ∧ k < ((2 * d : Nat) : Int) - D := ⟨by omega, by omega⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd hin hn),
            ite_eq_right_iff.mpr (fun hp => absurd hp hkd)]
        omega
    rw [sumZ_ite_eq, sumZ_sq_eq] at hdiff
    have hdle : D.natAbs ≤ d := by omega
    rw [ite_eq_left_iff.mpr (fun hn => absurd hdle hn)] at hdiff
    have hsq : D ^ 2 = D * D := by simp [Int.pow_succ]
    rw [hsq] at hdiff
    omega
  have h2d_4 : sumPowShift (2 * d) 4 = 2 * sumFourthInt d - D * D * D * D := by
    unfold sumPowShift
    rw [h2d_div]
    have hext := sumZ_extend d (2 * d) (by omega)
      (fun k => if -D ≤ k ∧ k < ((2 * d : Nat) : Int) - D then k ^ 4 else 0)
      (fun k hk => by
        have hnot : ¬(-D ≤ k ∧ k < ((2 * d : Nat) : Int) - D) := fun ⟨ha, hb⟩ => by omega
        exact ite_eq_right_iff.mpr (fun hp => absurd hp hnot))
    rw [hext]
    have hdiff : sumZ d (fun k => k ^ 4) -
        sumZ d (fun k => if -D ≤ k ∧ k < ((2 * d : Nat) : Int) - D then k ^ 4 else 0) =
        sumZ d (fun k => if k = D then k ^ 4 else 0) := by
      rw [← sumZ_sub]
      apply sumZ_congr d
      intro k hk
      by_cases hkd : k = D
      · subst hkd
        have hnot : ¬(-D ≤ D ∧ D < ((2 * d : Nat) : Int) - D) := fun ⟨_, hb⟩ => by omega
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hnot),
            ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        omega
      · have hin : -D ≤ k ∧ k < ((2 * d : Nat) : Int) - D := ⟨by omega, by omega⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd hin hn),
            ite_eq_right_iff.mpr (fun hp => absurd hp hkd)]
        omega
    rw [sumZ_ite_eq, sumZ_fourth_eq] at hdiff
    have hdle : D.natAbs ≤ d := by omega
    rw [ite_eq_left_iff.mpr (fun hn => absurd hdle hn)] at hdiff
    have hq : D ^ 4 = D * D * D * D := by simp [Int.pow_succ]
    rw [hq] at hdiff
    omega
  have hd_2 : sumPowShift d 2 ≤ 2 * sumSqInt (d / 2) := by
    rw [← sumZ_sq_eq]; exact sumPowShift_le_sumZ d 2 (Or.inl rfl)
  have hd_4 : sumPowShift d 4 ≤ 2 * sumFourthInt (d / 2) := by
    rw [← sumZ_fourth_eq]; exact sumPowShift_le_sumZ d 4 (Or.inr rfl)
  by_cases hd1 : d = 1
  · subst hd1
    have s1 : sumSqInt 1 = 1 := rfl
    have f1 : sumFourthInt 1 = 1 := rfl
    have s0 : sumSqInt (1 / 2) = 0 := rfl
    have f0 : sumFourthInt (1 / 2) = 0 := rfl
    rw [h2d_2, h2d_4, s1, f1]
    rw [s0] at hd_2; rw [f0] at hd_4
    change (1 * 1) * (1 * 1) * ((2 * 1 : Nat) : Int) + 2 * (1 * 1) * (2 * 1 - 1 * 1) +
        (2 * 1 - 1 * 1 * 1 * 1) + ((1 * 1) * (1 * 1) * 1 + 2 * (1 * 1) * sumPowShift 1 2 + sumPowShift 1 4) ≤
      6 * (1 * 1 * 1 * 1 * 1)
    omega
  · have hd2 : 2 ≤ d := by omega
    have hD2 : 2 ≤ D := by omega
    let h := d / 2
    let H : Int := (h : Int)
    have h2h : 2 * H ≤ D := by omega
    have hsq_d_exact : 6 * sumSqInt d = 2 * (D * D * D) + 3 * (D * D) + D := by
      rw [six_mul_sumSqInt d]
      change D * (D + 1) * (2 * D + 1) = _
      have a1 : D * (D + 1) = D * D + D := by rw [Int.mul_add, Int.mul_one]
      rw [a1, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]
      have e1 : D * D * (2 * D) = 2 * (D * D * D) := by ac_rfl
      have e2 : D * (2 * D) = 2 * (D * D) := by ac_rfl
      rw [e1, e2]; omega
    have hfr_d_exact : 30 * sumFourthInt d =
        6 * (D * D * D * D * D) + 15 * (D * D * D * D) + 10 * (D * D * D) - D := by
      rw [thirty_mul_sumFourthInt d]
      change D * (D + 1) * (2 * D + 1) * (3 * (D * D) + 3 * D - 1) = _
      have hp1 : D * (D + 1) * (2 * D + 1) = 2 * (D * D * D) + 3 * (D * D) + D := by
        have a1 : D * (D + 1) = D * D + D := by rw [Int.mul_add, Int.mul_one]
        rw [a1, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]
        have e1 : D * D * (2 * D) = 2 * (D * D * D) := by ac_rfl
        have e2 : D * (2 * D) = 2 * (D * D) := by ac_rfl
        rw [e1, e2]; omega
      have h23 : (2 : Int) * 3 = 6 := rfl
      have h33 : (3 : Int) * 3 = 9 := rfl
      rw [hp1, Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub,
          Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one, Int.mul_one]
      have m5 : 2 * (D * D * D) * (3 * (D * D)) = 6 * (D * D * D * D * D) := by
        calc _ = (2 * 3) * (D * D * D * D * D) := by ac_rfl
          _ = _ := by rw [h23]
      have m4a : 2 * (D * D * D) * (3 * D) = 6 * (D * D * D * D) := by
        calc _ = (2 * 3) * (D * D * D * D) := by ac_rfl
          _ = _ := by rw [h23]
      have m4b : 3 * (D * D) * (3 * (D * D)) = 9 * (D * D * D * D) := by
        calc _ = (3 * 3) * (D * D * D * D) := by ac_rfl
          _ = _ := by rw [h33]
      have m3a : 3 * (D * D) * (3 * D) = 9 * (D * D * D) := by
        calc _ = (3 * 3) * (D * D * D) := by ac_rfl
          _ = _ := by rw [h33]
      have m3b : D * (3 * (D * D)) = 3 * (D * D * D) := by ac_rfl
      have m2a : D * (3 * D) = 3 * (D * D) := by ac_rfl
      rw [m5, m4a, m4b, m3a, m3b, m2a]; omega
    have hsq_h_I : 6 * sumSqInt h ≤ D * D * D := by
      rw [six_mul_sumSqInt h]
      change H * (H + 1) * (2 * H + 1) ≤ D * D * D
      have a1 : 2 * H ≤ D := h2h
      have a2 : H + 1 ≤ D := by omega
      have a3 : 2 * H + 1 ≤ 2 * D := by omega
      have h12 : (2 * H) * (H + 1) ≤ D * D :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right a1 (by omega))
          (Int.mul_le_mul_of_nonneg_left a2 (by omega))
      have h123 : (2 * H) * (H + 1) * (2 * H + 1) ≤ D * D * (2 * D) :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right h12 (by omega))
          (Int.mul_le_mul_of_nonneg_left a3 (Int.mul_nonneg (by omega) (by omega)))
      have hL : (2 * H) * (H + 1) * (2 * H + 1) = 2 * (H * (H + 1) * (2 * H + 1)) := by ac_rfl
      have hR : D * D * (2 * D) = 2 * (D * D * D) := by ac_rfl
      rw [hL, hR] at h123
      omega
    have hfr_h_I : 30 * sumFourthInt h ≤ 2 * (D * D * D * D * D) := by
      rw [thirty_mul_sumFourthInt h]
      change H * (H + 1) * (2 * H + 1) * (3 * (H * H) + 3 * H - 1) ≤ 2 * (D * D * D * D * D)
      have b1 : H * (H + 1) * (2 * H + 1) ≤ D * D * D := by
        rw [← six_mul_sumSqInt h]; exact hsq_h_I
      have hH_nn : 0 ≤ H * (H + 1) * (2 * H + 1) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have hHH : 4 * (H * H) ≤ D * D := by
        have hm := Int.le_trans (Int.mul_le_mul_of_nonneg_right h2h (by omega : 0 ≤ 2 * H))
          (Int.mul_le_mul_of_nonneg_left h2h (by omega))
        have hL : (2 * H) * (2 * H) = 4 * (H * H) := by
          have : (2 : Int) * 2 = 4 := rfl
          calc _ = (2 * 2) * (H * H) := by ac_rfl
            _ = _ := by rw [this]
        rw [hL] at hm; exact hm
      have hDD : 2 * D ≤ D * D := Int.mul_le_mul_of_nonneg_right hD2 (by omega)
      have b2 : 3 * (H * H) + 3 * H - 1 ≤ 2 * (D * D) := by omega
      have hmul : H * (H + 1) * (2 * H + 1) * (3 * (H * H) + 3 * H - 1) ≤
          (D * D * D) * (2 * (D * D)) := by
        by_cases hneg : 3 * (H * H) + 3 * H - 1 ≤ 0
        · have hL : H * (H + 1) * (2 * H + 1) * (3 * (H * H) + 3 * H - 1) ≤ 0 := by
            have := Int.mul_le_mul_of_nonneg_left hneg hH_nn; simpa using this
          have hR : 0 ≤ (D * D * D) * (2 * (D * D)) :=
            Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
              (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
          omega
        · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left b2 hH_nn)
            (Int.mul_le_mul_of_nonneg_right b1 (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))))
      have hR : (D * D * D) * (2 * (D * D)) = 2 * (D * D * D * D * D) := by ac_rfl
      rw [hR] at hmul; exact hmul
    have hD2_ge4 : 4 ≤ D * D := by
      have h1 := Int.mul_le_mul_of_nonneg_left hD2 (by omega : (0 : Int) ≤ 2)
      have h2 := Int.mul_le_mul_of_nonneg_right hD2 (by omega : (0 : Int) ≤ D)
      omega
    have hD3_nn : 0 ≤ D * D * D := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have hgap : 20 * (D * D * D) ≤ 7 * (D * D * D * D * D) := by
      have hm := Int.mul_le_mul_of_nonneg_right (by omega : 20 ≤ 7 * (D * D)) hD3_nn
      have hR : 7 * (D * D) * (D * D * D) = 7 * (D * D * D * D * D) := by ac_rfl
      rw [hR] at hm; exact hm
    have hD_sq_nn : 0 ≤ D * D := int_sq_nonneg D
    have hterm_hd2 : 15 * (2 * (D * D) * sumPowShift d 2) ≤ 10 * (D * D * D * D * D) := by
      have h1 : 15 * (2 * (D * D) * sumPowShift d 2) ≤ 15 * (2 * (D * D) * (2 * sumSqInt h)) :=
        Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hd_2 (by omega)) (by omega)
      have h2 : 15 * (2 * (D * D) * (2 * sumSqInt h)) = 10 * (D * D) * (6 * sumSqInt h) := by
        have e : (15 : Int) * 2 * 2 = 10 * 6 := rfl
        calc _ = (15 * 2 * 2) * (D * D) * sumSqInt h := by ac_rfl
          _ = (10 * 6) * (D * D) * sumSqInt h := by rw [e]
          _ = 10 * (D * D) * (6 * sumSqInt h) := by ac_rfl
      have h3 : 10 * (D * D) * (6 * sumSqInt h) ≤ 10 * (D * D) * (D * D * D) :=
        Int.mul_le_mul_of_nonneg_left hsq_h_I (by omega)
      have h4 : 10 * (D * D) * (D * D * D) = 10 * (D * D * D * D * D) := by ac_rfl
      omega
    have hterm_hd4 : 15 * sumPowShift d 4 ≤ 2 * (D * D * D * D * D) := by
      have h1 : 15 * sumPowShift d 4 ≤ 15 * (2 * sumFourthInt h) :=
        Int.mul_le_mul_of_nonneg_left hd_4 (by omega)
      have h2 : 15 * (2 * sumFourthInt h) = 30 * sumFourthInt h := by omega
      omega
    have hterm_2d2 : 15 * (2 * (D * D) * sumPowShift (2 * d) 2) =
        20 * (D * D * D * D * D) + 10 * (D * D * D) := by
      rw [h2d_2]
      have e1 : 15 * (2 * (D * D) * (2 * sumSqInt d - D * D)) =
          10 * (D * D) * (6 * sumSqInt d) - 30 * (D * D * D * D) := by
        rw [Int.mul_sub, Int.mul_sub]
        have p1 : 15 * (2 * (D * D) * (2 * sumSqInt d)) = 10 * (D * D) * (6 * sumSqInt d) := by
          have e : (15 : Int) * 2 * 2 = 10 * 6 := rfl
          calc _ = (15 * 2 * 2) * (D * D) * sumSqInt d := by ac_rfl
            _ = (10 * 6) * (D * D) * sumSqInt d := by rw [e]
            _ = _ := by ac_rfl
        have p2 : 15 * (2 * (D * D) * (D * D)) = 30 * (D * D * D * D) := by
          have e : (15 : Int) * 2 = 30 := rfl
          calc _ = (15 * 2) * (D * D * D * D) := by ac_rfl
            _ = _ := by rw [e]
        rw [p1, p2]
      rw [e1, hsq_d_exact, Int.mul_add, Int.mul_add]
      have q1 : 10 * (D * D) * (2 * (D * D * D)) = 20 * (D * D * D * D * D) := by
        have : (10 : Int) * 2 = 20 := rfl
        calc _ = (10 * 2) * (D * D * D * D * D) := by ac_rfl
          _ = _ := by rw [this]
      have q2 : 10 * (D * D) * (3 * (D * D)) = 30 * (D * D * D * D) := by
        have : (10 : Int) * 3 = 30 := rfl
        calc _ = (10 * 3) * (D * D * D * D) := by ac_rfl
          _ = _ := by rw [this]
      have q3 : 10 * (D * D) * D = 10 * (D * D * D) := by ac_rfl
      rw [q1, q2, q3]; omega
    have hterm_2d4 : 15 * sumPowShift (2 * d) 4 =
        6 * (D * D * D * D * D) + 10 * (D * D * D) - D := by
      rw [h2d_4, Int.mul_sub]
      have p1 : 15 * (2 * sumFourthInt d) = 30 * sumFourthInt d := by omega
      rw [p1, hfr_d_exact]; omega
    have h2d_cast : ((2 * d : Nat) : Int) = 2 * D := by omega
    have hmain : 15 * ((D * D) * (D * D) * (2 * D)) + 15 * ((D * D) * (D * D) * D) =
        45 * (D * D * D * D * D) := by
      have p1 : 15 * ((D * D) * (D * D) * (2 * D)) = 30 * (D * D * D * D * D) := by
        have : (15 : Int) * 2 = 30 := rfl
        calc _ = (15 * 2) * (D * D * D * D * D) := by ac_rfl
          _ = _ := by rw [this]
      have p2 : 15 * ((D * D) * (D * D) * D) = 15 * (D * D * D * D * D) := by ac_rfl
      rw [p1, p2]; omega
    rw [h2d_cast]
    change (D * D) * (D * D) * (2 * D) + 2 * (D * D) * sumPowShift (2 * d) 2 + sumPowShift (2 * d) 4 +
      ((D * D) * (D * D) * D + 2 * (D * D) * sumPowShift d 2 + sumPowShift d 4) ≤
      6 * (D * D * D * D * D)
    omega

end LPoly

/-! ## Subcube Block Restriction and Laurent Embedding `Ẽ(z)` -/

/-- Embed `BoolVec b` into `BoolVec n` by flipping block `j` iff `y j = true`. -/
def embedBlock {n b : Nat} (c : Fin n → Fin (b + 1)) (x : BoolVec n) (y : BoolVec b) : BoolVec n :=
  fun i =>
    if h : (c i).val = 0 then x i
    else xor (x i) (y ⟨(c i).val - 1, by have := (c i).isLt; omega⟩)

theorem embedBlock_zeroVec {n b : Nat} (c : Fin n → Fin (b + 1)) (x : BoolVec n) :
    embedBlock c x zeroVec = x := by
  funext i
  simp only [embedBlock, zeroVec]
  split
  · rfl
  · simp

theorem embedBlock_singletonVec {n b : Nat} (c : Fin n → Fin (b + 1)) (x : BoolVec n) (j : Fin b) :
    embedBlock c x (singletonVec j) = flipBlock (colorBlock c j) x := by
  funext i
  simp only [embedBlock, flipBlock, xorVec, colorBlock, singletonVec]
  by_cases h0 : (c i).val = 0
  · simp only [h0, ↓reduceDIte, Nat.zero_ne_add_one, decide_false, Bool.xor_false]
  · simp only [h0, ↓reduceDIte]
    by_cases heq : (c i).val = j.val + 1
    · have hfin : (⟨(c i).val - 1, by have := (c i).isLt; omega⟩ : Fin b) = j := by
        apply Fin.ext; dsimp only; omega
      rw [hfin]; simp [heq]
    · have hfin : (⟨(c i).val - 1, by have := (c i).isLt; omega⟩ : Fin b) ≠ j := by
        intro h; apply heq
        have hv : (⟨(c i).val - 1, by have := (c i).isLt; omega⟩ : Fin b).val = j.val := congrArg Fin.val h
        dsimp only at hv
        omega
      simp only [heq, decide_false, Bool.xor_false, hfin]

/-- Pullback of a character mask `S : BoolVec n` along block coloring `c : Fin n → Fin (b + 1)`. -/
def pullbackMask : {n b : Nat} → (Fin n → Fin (b + 1)) → BoolVec n → BoolVec b
  | 0, _, _, _ => zeroVec
  | _ + 1, _, c, S =>
      let rest := pullbackMask (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (tailBits S)
      if h : (c ⟨0, Nat.zero_lt_succ _⟩).val = 0 then rest
      else if headBit S then
        xorVec rest (singletonVec ⟨(c ⟨0, Nat.zero_lt_succ _⟩).val - 1,
          by have := (c ⟨0, Nat.zero_lt_succ _⟩).isLt; omega⟩)
      else rest

theorem weight_pullbackMask_le : {n b : Nat} → (c : Fin n → Fin (b + 1)) → (S : BoolVec n) →
    weight (pullbackMask c S) ≤ weight S
  | 0, _, _, _ => by simp [pullbackMask]
  | _ + 1, _, c, S => by
    simp only [pullbackMask, weight]
    have ih := weight_pullbackMask_le (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (tailBits S)
    by_cases h0 : (c ⟨0, Nat.zero_lt_succ _⟩).val = 0
    · simp only [h0, ↓reduceDIte]
      cases headBit S <;> simp <;> omega
    · simp only [h0, ↓reduceDIte]
      cases hhd : headBit S
      · simp; omega
      · simp only [↓reduceIte]
        rw [weight_xor_singleton]
        cases pullbackMask (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (tailBits S)
            ⟨(c ⟨0, Nat.zero_lt_succ _⟩).val - 1, by have := (c ⟨0, Nat.zero_lt_succ _⟩).isLt; omega⟩ <;>
          simp <;> omega

theorem chi_embedBlock : {n b : Nat} → (c : Fin n → Fin (b + 1)) →
    (S x : BoolVec n) → (y : BoolVec b) →
    chi S (embedBlock c x y) = chi S x * chi (pullbackMask c S) y
  | 0, _, _, _, _, _ => by simp [chi, pullbackMask]
  | n + 1, b, c, S, x, y => by
    have ih := chi_embedBlock
      (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (tailBits S) (tailBits x) y
    have htl : tailBits (embedBlock c x y) =
        embedBlock (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (tailBits x) y := by
      funext j; rfl
    change (if headBit S && headBit (embedBlock c x y) then (-1 : Int) else 1) *
        chi (tailBits S) (tailBits (embedBlock c x y)) =
      ((if headBit S && headBit x then (-1 : Int) else 1) * chi (tailBits S) (tailBits x)) *
        chi (pullbackMask c S) y
    rw [htl, ih]
    simp only [pullbackMask]
    by_cases h0 : (c ⟨0, Nat.zero_lt_succ n⟩).val = 0
    · simp only [h0, ↓reduceDIte]
      have hhd : headBit (embedBlock c x y) = headBit x := by
        change (if h : (c ⟨0, Nat.zero_lt_succ n⟩).val = 0 then x ⟨0, Nat.zero_lt_succ n⟩
                else xor (x ⟨0, Nat.zero_lt_succ n⟩) (y ⟨(c ⟨0, Nat.zero_lt_succ n⟩).val - 1, _⟩)) =
               x ⟨0, Nat.zero_lt_succ n⟩
        simp only [h0, ↓reduceDIte]
      rw [hhd]; ac_rfl
    · simp only [h0, ↓reduceDIte]
      let j : Fin b := ⟨(c ⟨0, Nat.zero_lt_succ n⟩).val - 1,
        by have := (c ⟨0, Nat.zero_lt_succ n⟩).isLt; omega⟩
      have hhd : headBit (embedBlock c x y) = xor (headBit x) (y j) := by
        change (if h : (c ⟨0, Nat.zero_lt_succ n⟩).val = 0 then x ⟨0, Nat.zero_lt_succ n⟩
                else xor (x ⟨0, Nat.zero_lt_succ n⟩) (y ⟨(c ⟨0, Nat.zero_lt_succ n⟩).val - 1, _⟩)) =
               xor (x ⟨0, Nat.zero_lt_succ n⟩) (y j)
        simp only [h0, ↓reduceDIte]; rfl
      rw [hhd]
      cases hS : headBit S
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      · simp only [Bool.true_and, ↓reduceIte]
        rw [← chi_mul_left, chi_singleton]
        cases headBit x <;> cases y j
        · simp [Int.one_mul, Int.mul_one]
        · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Int.one_mul]; ac_rfl
        · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.mul_one]; ac_rfl
        · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
          have h11 : (-1 : Int) * (-1) = 1 := rfl
          calc chi (tailBits S) (tailBits x) * chi (pullbackMask (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (tailBits S)) y
              = 1 * (chi (tailBits S) (tailBits x) * chi (pullbackMask (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (tailBits S)) y) := (Int.one_mul _).symm
            _ = ((-1) * (-1)) * (chi (tailBits S) (tailBits x) * chi (pullbackMask (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (tailBits S)) y) := by rw [h11]
            _ = (-1) * chi (tailBits S) (tailBits x) * (chi (pullbackMask (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (tailBits S)) y * (-1)) := by ac_rfl

/-- Degree Non-Increase under Disjoint Block Restriction (ALL `n, b, d : Nat`). -/
theorem hasDegLe_embedBlock {n b d : Nat} {f : BoolVec n → Int}
    (hdeg : HasDegLe f d) (c : Fin n → Fin (b + 1)) (x : BoolVec n) :
    HasDegLe (fun y => f (embedBlock c x y)) d := by
  intro T hgt
  have hmul : (2 ^ n : Nat) * walsh (fun y => f (embedBlock c x y)) T = 0 := by
    rw [← walsh_mul_left]
    have hinv : ∀ y, (2 ^ n : Nat) * f (embedBlock c x y) =
        sumCube (fun S => walsh f S * chi S x * chi (pullbackMask c S) y) := by
      intro y
      rw [← walsh_inversion f (embedBlock c x y)]
      apply sumCube_congr
      intro S
      rw [chi_embedBlock, Int.mul_assoc]
    rw [walsh_congr hinv T]
    unfold walsh
    have hswap : sumCube (fun y => sumCube (fun S => walsh f S * chi S x * chi (pullbackMask c S) y) * chi T y) =
        sumCube (fun S => walsh f S * chi S x * walsh (fun y => chi (pullbackMask c S) y) T) := by
      have h1 : sumCube (fun y => sumCube (fun S => walsh f S * chi S x * chi (pullbackMask c S) y) * chi T y) =
          sumCube (fun y => sumCube (fun S => walsh f S * chi S x * (chi (pullbackMask c S) y * chi T y))) := by
        apply sumCube_congr
        intro y
        rw [← sumCube_mul_right]
        exact sumCube_congr (fun S => Int.mul_assoc _ _ _)
      rw [h1, sumCube_swap]
      exact sumCube_congr (fun S => sumCube_mul_left _ _)
    change sumCube (fun y => sumCube (fun S => walsh f S * chi S x * chi (pullbackMask c S) y) * chi T y) = 0
    rw [hswap]
    calc _ = sumCube (fun (_ : BoolVec n) => (0 : Int)) := by
          apply sumCube_congr
          intro S
          by_cases hS : weight S > d
          · rw [hdeg S hS]; simp
          · have hw : weight (pullbackMask c S) ≤ d := Nat.le_trans (weight_pullbackMask_le c S) (by omega)
            have hne : T ≠ pullbackMask c S := by intro heq; rw [heq] at hgt; omega
            rw [walsh_chi, ite_eq_right_iff.mpr (fun h => absurd h hne)]; simp
      _ = 0 := sumCube_zero
  have hpos : (0 : Int) < (2 ^ n : Nat) := by
    have : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
    omega
  rcases Int.mul_eq_zero.mp hmul with h2 | hw
  · omega
  · exact hw

/-- Basic Laurent factors: `1 - z`, `1 + z`, and `z + z⁻¹`. -/
def lpOneMinusZ : LPoly :=
  ⟨1, fun k => if k = 0 then 1 else if k = 1 then -1 else 0,
   fun k hk => by
     have h0 : k ≠ 0 := by omega
     have h1 : k ≠ 1 := by omega
     simp [h0, h1]⟩

def lpOnePlusZ : LPoly :=
  ⟨1, fun k => if k = 0 then 1 else if k = 1 then 1 else 0,
   fun k hk => by
     have h0 : k ≠ 0 := by omega
     have h1 : k ≠ 1 := by omega
     simp [h0, h1]⟩

def lpZPlusZInv : LPoly :=
  ⟨1, fun k => if k = 1 then 1 else if k = -1 then 1 else 0,
   fun k hk => by
     have h1 : k ≠ 1 := by omega
     have h2 : k ≠ -1 := by omega
     simp [h1, h2]⟩

def lpPow : LPoly → Nat → LPoly
  | _, 0 => LPoly.const 1
  | p, k + 1 => LPoly.mul p (lpPow p k)

theorem lpPow_bound (p : LPoly) : (k : Nat) → (lpPow p k).bound = k * p.bound
  | 0 => by simp [lpPow, LPoly.const]
  | k + 1 => by
    simp only [lpPow, LPoly.mul, lpPow_bound p k, Nat.succ_mul]
    omega

/-- Bernoulli Laurent amplitude `B_y(z) = (1 - z)^{|y|} (1 + z)^{b - |y|}`. -/
def bernoulliAmp : {b : Nat} → BoolVec b → LPoly
  | 0, _ => LPoly.const 1
  | _ + 1, y =>
      LPoly.mul (if headBit y then lpOneMinusZ else lpOnePlusZ) (bernoulliAmp (tailBits y))

/-- Sum of `LPoly` over `{0, 1}^b`. -/
def sumCubeLPoly : {b : Nat} → (BoolVec b → LPoly) → LPoly
  | 0, F => F (fun i => Fin.elim0 i)
  | _ + 1, F => LPoly.add (sumCubeLPoly (fun y => F (consBit false y)))
                          (sumCubeLPoly (fun y => F (consBit true y)))

theorem sumCubeLPoly_coeff : {b : Nat} → (F : BoolVec b → LPoly) → (k : Int) →
    (sumCubeLPoly F).coeff k = sumCube (fun y => (F y).coeff k)
  | 0, _, _ => rfl
  | _ + 1, F, k => by
    simp only [sumCubeLPoly, LPoly.add_coeff, sumCube]
    rw [sumCubeLPoly_coeff (fun y => F (consBit false y)) k,
        sumCubeLPoly_coeff (fun y => F (consBit true y)) k]

def tildeE {b : Nat} (g : BoolVec b → Int) : LPoly :=
  sumCubeLPoly (fun y => LPoly.smul (g y) (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y))))

theorem lp_sum_squares_eq_four :
    LPoly.Equiv
      (LPoly.add (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ))
                 (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ)))
      (LPoly.const 4) := by
  intro k
  by_cases h0 : k = 0
  · subst h0; decide
  · by_cases h1 : k = 1
    · subst h1; decide
    · by_cases hm1 : k = -1
      · subst hm1; decide
      · have hp : (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ)).coeff k = 0 := by
          by_cases h2 : k = 2
          · subst h2; decide
          · by_cases hm2 : k = -2
            · subst hm2; decide
            · exact (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ)).zero_out k (by simp [LPoly.mul, LPoly.conj, lpOnePlusZ]; omega)
        have hm : (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ)).coeff k = 0 := by
          by_cases h2 : k = 2
          · subst h2; decide
          · by_cases hm2 : k = -2
            · subst hm2; decide
            · exact (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ)).zero_out k (by simp [LPoly.mul, LPoly.conj, lpOneMinusZ]; omega)
        simp [hp, hm, h0]

theorem lp_diff_squares_eq_two_z :
    LPoly.Equiv
      (LPoly.sub (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ))
                 (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ)))
      (LPoly.smul 2 lpZPlusZInv) := by
  intro k
  by_cases h0 : k = 0
  · subst h0; decide
  · by_cases h1 : k = 1
    · subst h1; decide
    · by_cases hm1 : k = -1
      · subst hm1; decide
      · have hp : (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ)).coeff k = 0 := by
          by_cases h2 : k = 2
          · subst h2; decide
          · by_cases hm2 : k = -2
            · subst hm2; decide
            · exact (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ)).zero_out k (by simp [LPoly.mul, LPoly.conj, lpOnePlusZ]; omega)
        have hm : (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ)).coeff k = 0 := by
          by_cases h2 : k = 2
          · subst h2; decide
          · by_cases hm2 : k = -2
            · subst hm2; decide
            · exact (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ)).zero_out k (by simp [LPoly.mul, LPoly.conj, lpOneMinusZ]; omega)
        simp [hp, hm, lpZPlusZInv, h1, hm1]

/-- Exact Walsh factorization of `tildeE (chi S)`:
    `tildeE (chi S) ≈ smul (4^(b - |S|) * 2^|S|) ((z + z⁻¹)^|S|)`. -/
theorem tildeE_chi_equiv : {b : Nat} → (S : BoolVec b) →
    LPoly.Equiv (tildeE (fun y => chi S y))
      (LPoly.smul ((4 ^ (b - weight S) : Nat) * (2 ^ (weight S) : Nat))
        (lpPow lpZPlusZInv (weight S)))
  | 0, S => by
    intro k
    have hz : weight S = 0 := by simp [weight]
    rw [hz]
    simp only [tildeE, sumCubeLPoly, bernoulliAmp, lpPow, LPoly.smul_coeff, LPoly.const_coeff, chi]
    have hm : (LPoly.mul (LPoly.const 1) (LPoly.conj (LPoly.const 1))).coeff k = if k = 0 then 1 else 0 := by
      simp [LPoly.mul, LPoly.conj, LPoly.const, sumZ]
    rw [hm]
    by_cases hk : k = 0 <;> simp [hk]
  | b + 1, S => by
    have ih := tildeE_chi_equiv (b := b) (tailBits S)
    have hsplit : LPoly.Equiv (tildeE (fun y => chi S y))
        (LPoly.mul
          (if headBit S then
            LPoly.sub (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ))
                      (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ))
           else
            LPoly.add (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ))
                      (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ)))
          (tildeE (fun y => chi (tailBits S) y))) := by
      intro k
      unfold tildeE
      rw [sumCubeLPoly_coeff]
      simp only [sumCube]
      have hpull : ∀ (A : LPoly) (F : BoolVec b → LPoly),
          sumCube (fun y => (LPoly.mul A (F y)).coeff k) =
          (LPoly.mul A (sumCubeLPoly F)).coeff k := by
        intro A F
        unfold LPoly.mul; dsimp only
        have hswap : ∀ (B : Nat) (G : Int → BoolVec b → Int),
            sumCube (fun y => sumZ B (fun j => G j y)) = sumZ B (fun j => sumCube (fun y => G j y)) := by
          intro B
          induction B with
          | zero => intro G; rfl
          | succ B ihB =>
            intro G; simp only [sumZ]; rw [sumCube_add, sumCube_add, ihB]
        rw [hswap]
        apply sumZ_congr A.bound
        intro j _
        rw [sumCube_mul_left, sumCubeLPoly_coeff]
      have hrearr_gen : ∀ (P Q : LPoly),
          LPoly.Equiv
            (LPoly.mul (LPoly.mul P Q) (LPoly.conj (LPoly.mul P Q)))
            (LPoly.mul (LPoly.mul P (LPoly.conj P)) (LPoly.mul Q (LPoly.conj Q))) := by
        intro P Q
        apply LPoly.equiv_trans (LPoly.mul_congr (LPoly.equiv_refl _) (LPoly.conj_mul_equiv P Q))
        apply LPoly.equiv_trans (LPoly.mul_assoc_equiv P Q _)
        have hmid : LPoly.Equiv
            (LPoly.mul Q (LPoly.mul (LPoly.conj P) (LPoly.conj Q)))
            (LPoly.mul (LPoly.conj P) (LPoly.mul Q (LPoly.conj Q))) := by
          apply LPoly.equiv_trans (LPoly.equiv_symm (LPoly.mul_assoc_equiv Q (LPoly.conj P) (LPoly.conj Q)))
          apply LPoly.equiv_trans (LPoly.mul_congr (LPoly.mul_comm_equiv Q (LPoly.conj P)) (LPoly.equiv_refl _))
          exact LPoly.mul_assoc_equiv (LPoly.conj P) Q (LPoly.conj Q)
        apply LPoly.equiv_trans (LPoly.mul_congr (LPoly.equiv_refl P) hmid)
        exact LPoly.equiv_symm (LPoly.mul_assoc_equiv P (LPoly.conj P) _)
      have hfalse : sumCube (fun y =>
          (LPoly.smul (chi S (consBit false y))
            (LPoly.mul (bernoulliAmp (consBit false y)) (LPoly.conj (bernoulliAmp (consBit false y))))).coeff k) =
          (LPoly.mul (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ))
            (tildeE (fun y => chi (tailBits S) y))).coeff k := by
        have hstep : ∀ y,
            (LPoly.smul (chi S (consBit false y))
              (LPoly.mul (bernoulliAmp (consBit false y)) (LPoly.conj (bernoulliAmp (consBit false y))))).coeff k =
            (LPoly.mul (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ))
              (LPoly.smul (chi (tailBits S) y)
                (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y))))).coeff k := by
          intro y
          have hchi : chi S (consBit false y) = chi (tailBits S) y := by
            rw [← consBit_head_tail S, chi_consBit]; simp
          have hamp : bernoulliAmp (consBit false y) = LPoly.mul lpOnePlusZ (bernoulliAmp y) := by
            simp [bernoulliAmp]
          rw [hchi, hamp, LPoly.mul_smul_right_equiv]
          simp only [LPoly.smul_coeff]
          rw [hrearr_gen lpOnePlusZ (bernoulliAmp y) k]
        rw [sumCube_congr hstep]
        exact hpull _ _
      have htrue : sumCube (fun y =>
          (LPoly.smul (chi S (consBit true y))
            (LPoly.mul (bernoulliAmp (consBit true y)) (LPoly.conj (bernoulliAmp (consBit true y))))).coeff k) =
          (if headBit S then -1 else 1) *
          (LPoly.mul (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ))
            (tildeE (fun y => chi (tailBits S) y))).coeff k := by
        have hstep : ∀ y,
            (LPoly.smul (chi S (consBit true y))
              (LPoly.mul (bernoulliAmp (consBit true y)) (LPoly.conj (bernoulliAmp (consBit true y))))).coeff k =
            (if headBit S then -1 else 1) *
            (LPoly.mul (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ))
              (LPoly.smul (chi (tailBits S) y)
                (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y))))).coeff k := by
          intro y
          have hchi : chi S (consBit true y) = (if headBit S then -1 else 1) * chi (tailBits S) y := by
            rw [← consBit_head_tail S, chi_consBit]; cases headBit S <;> simp
          have hamp : bernoulliAmp (consBit true y) = LPoly.mul lpOneMinusZ (bernoulliAmp y) := by
            simp [bernoulliAmp]
          rw [hchi, hamp, LPoly.mul_smul_right_equiv]
          simp only [LPoly.smul_coeff]
          rw [hrearr_gen lpOneMinusZ (bernoulliAmp y) k, Int.mul_assoc]
        rw [sumCube_congr hstep, sumCube_mul_left]
        congr 1
        exact hpull _ _
      rw [hfalse, htrue]
      cases headBit S
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul]
        rw [LPoly.add_mul_equiv _ _ _ k]; rfl
      · simp only [↓reduceIte, Int.neg_one_mul]
        rw [LPoly.sub_mul_equiv _ _ _ k]
        change (LPoly.mul (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ)) (tildeE (fun y => chi (tailBits S) y))).coeff k +
            -(LPoly.mul (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ)) (tildeE (fun y => chi (tailBits S) y))).coeff k =
          (LPoly.mul (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ)) (tildeE (fun y => chi (tailBits S) y))).coeff k -
            (LPoly.mul (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ)) (tildeE (fun y => chi (tailBits S) y))).coeff k
        omega
    apply LPoly.equiv_trans hsplit
    cases hhd : headBit S
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply LPoly.equiv_trans (LPoly.mul_congr lp_sum_squares_eq_four ih)
      apply LPoly.equiv_trans (LPoly.mul_const_left_equiv 4 _)
      intro k
      simp only [LPoly.smul_coeff]
      have hw : weight S = weight (tailBits S) := by simp [weight, hhd]
      have hle : weight (tailBits S) ≤ b := weight_le_n (tailBits S)
      have hsub : b + 1 - weight (tailBits S) = (b - weight (tailBits S)) + 1 := by omega
      rw [hw, hsub]
      have hpow : ((4 ^ ((b - weight (tailBits S)) + 1) : Nat) : Int) =
          4 * ((4 ^ (b - weight (tailBits S)) : Nat) : Int) := by
        rw [Nat.pow_succ]; push_cast; exact Int.mul_comm _ _
      rw [hpow]
      ac_rfl
    · simp only [↓reduceIte]
      apply LPoly.equiv_trans (LPoly.mul_congr lp_diff_squares_eq_two_z ih)
      apply LPoly.equiv_trans (LPoly.mul_smul_left_equiv 2 _ _)
      intro k
      simp only [LPoly.smul_coeff]
      rw [LPoly.mul_smul_right_equiv _ _ _ k]
      simp only [LPoly.smul_coeff]
      have hw : weight S = weight (tailBits S) + 1 := by simp [weight, hhd]; omega
      have hsub : b + 1 - (weight (tailBits S) + 1) = b - weight (tailBits S) := by omega
      rw [hw, hsub]
      have hpow : ((2 ^ (weight (tailBits S) + 1) : Nat) : Int) =
          2 * ((2 ^ (weight (tailBits S)) : Nat) : Int) := by
        rw [Nat.pow_succ]; push_cast; exact Int.mul_comm _ _
      rw [hpow]
      simp only [lpPow]
      ac_rfl

/-- Degree Bound on `tildeE g`: if `HasDegLe g d`, then `(tildeE g).coeff k = 0` for `|k| > d`. -/
theorem tildeE_coeff_zero_of_deg {b d : Nat} {g : BoolVec b → Int}
    (hdeg : HasDegLe g d) (k : Int) (hk : k.natAbs > d) :
    (tildeE g).coeff k = 0 := by
  have h2b : (2 ^ b : Nat) * (tildeE g).coeff k = 0 := by
    unfold tildeE
    rw [sumCubeLPoly_coeff, ← sumCube_mul_left]
    have hinv : ∀ y, (2 ^ b : Nat) * (LPoly.smul (g y) (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y)))).coeff k =
        sumCube (fun S => walsh g S *
          (LPoly.smul (chi S y) (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y)))).coeff k) := by
      intro y
      simp only [LPoly.smul_coeff]
      rw [← Int.mul_assoc, ← walsh_inversion g y, ← sumCube_mul_right]
      apply sumCube_congr
      intro S
      ac_rfl
    rw [sumCube_congr hinv, sumCube_swap]
    calc _ = sumCube (fun (_ : BoolVec b) => (0 : Int)) := by
          apply sumCube_congr
          intro S
          rw [sumCube_mul_left]
          have hsum : sumCube (fun y => (LPoly.smul (chi S y) (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y)))).coeff k) =
              (tildeE (fun y => chi S y)).coeff k := (sumCubeLPoly_coeff _ k).symm
          rw [hsum, tildeE_chi_equiv S k]
          simp only [LPoly.smul_coeff]
          by_cases hw : weight S > d
          · rw [hdeg S hw]; simp
          · have hbound : (lpPow lpZPlusZInv (weight S)).bound = weight S := by
              rw [lpPow_bound]; simp [lpZPlusZInv]
            have hz : (lpPow lpZPlusZInv (weight S)).coeff k = 0 :=
              (lpPow lpZPlusZInv (weight S)).zero_out k (by omega)
            rw [hz]; simp
      _ = 0 := sumCube_zero
  have hpos : (0 : Int) < (2 ^ b : Nat) := by
    have : 0 < 2 ^ b := Nat.pow_pos (by omega : 0 < 2)
    omega
  rcases Int.mul_eq_zero.mp h2b with h2 | hc
  · omega
  · exact hc

/-- Exact evaluation of `evalOne` on `B_y B_ỹ`. -/
theorem evalOne_bernoulli_sq : {b : Nat} → (y : BoolVec b) →
    LPoly.evalOne (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y))) =
      if y = zeroVec then (4 ^ b : Nat) else 0
  | 0, y => by
    have hz : y = zeroVec := boolVec_zero_eq y zeroVec
    rw [hz]
    simp only [↓reduceIte, Nat.pow_zero]
    decide
  | b + 1, y => by
    have h1m : LPoly.evalOne lpOneMinusZ = 0 := by decide
    have h1p : LPoly.evalOne lpOnePlusZ = 2 := by decide
    have hconj : ∀ p : LPoly, LPoly.evalOne (LPoly.conj p) = LPoly.evalOne p := by
      intro p; unfold LPoly.evalOne LPoly.conj; exact sumZ_neg_arg p.bound p.coeff
    rw [LPoly.evalOne_mul, hconj]
    simp only [bernoulliAmp]
    rw [LPoly.evalOne_mul]
    have ih := evalOne_bernoulli_sq (tailBits y)
    rw [LPoly.evalOne_mul, hconj] at ih
    cases hhd : headBit y
    · simp only [Bool.false_eq_true, ↓reduceIte, h1p]
      have hsq : (2 * LPoly.evalOne (bernoulliAmp (tailBits y))) *
          (2 * LPoly.evalOne (bernoulliAmp (tailBits y))) =
          4 * (LPoly.evalOne (bernoulliAmp (tailBits y)) * LPoly.evalOne (bernoulliAmp (tailBits y))) := by
        have : (2 : Int) * 2 = 4 := rfl
        calc _ = (2 * 2) * (LPoly.evalOne (bernoulliAmp (tailBits y)) * LPoly.evalOne (bernoulliAmp (tailBits y))) := by ac_rfl
          _ = _ := by rw [this]
      rw [hsq, ih]
      by_cases htl : tailBits y = zeroVec
      · have hy : y = zeroVec := by rw [← consBit_head_tail y, hhd, htl, consBit_false_zeroVec]
        rw [ite_eq_left_iff.mpr (fun hn => absurd htl hn),
            ite_eq_left_iff.mpr (fun hn => absurd hy hn)]
        have hpow : ((4 ^ (b + 1) : Nat) : Int) = 4 * ((4 ^ b : Nat) : Int) := by
          rw [Nat.pow_succ]; push_cast; exact Int.mul_comm _ _
        rw [hpow]
      · have hy : y ≠ zeroVec := by intro hz; apply htl; rw [hz]; rfl
        simp [htl, hy]
    · simp only [↓reduceIte, h1m, Int.zero_mul]
      have hy : y ≠ zeroVec := by
        intro hz; have := congrArg headBit hz; simp [hhd] at this
      simp [hy]

theorem evalOne_Dz_bernoulli_sq {b : Nat} (y : BoolVec b) :
    LPoly.evalOne (LPoly.Dz (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y)))) = 0 := by
  let p := bernoulliAmp y
  let q := LPoly.Dz (LPoly.mul p (LPoly.conj p))
  have hconj_sym : LPoly.Equiv (LPoly.conj (LPoly.mul p (LPoly.conj p))) (LPoly.mul p (LPoly.conj p)) := by
    apply LPoly.equiv_trans (LPoly.conj_mul_equiv p (LPoly.conj p))
    apply LPoly.equiv_trans (LPoly.mul_congr (LPoly.equiv_refl _) (LPoly.conj_conj_equiv p))
    exact LPoly.mul_comm_equiv _ _
  have hneg : LPoly.Equiv (LPoly.conj q) (LPoly.neg q) := by
    intro k
    simp only [q, LPoly.conj_coeff, LPoly.neg_coeff, LPoly.Dz_coeff]
    have hs := hconj_sym k
    simp only [LPoly.conj_coeff] at hs
    rw [hs, Int.neg_mul]
  have hev : LPoly.evalOne (LPoly.conj q) = LPoly.evalOne q :=
    sumZ_neg_arg q.bound q.coeff
  have hev2 : LPoly.evalOne (LPoly.conj q) = -LPoly.evalOne q := by
    rw [LPoly.evalOne_eq_of_equiv hneg]
    exact sumZ_neg q.bound q.coeff
  change LPoly.evalOne q = 0
  omega

theorem evalOne_Dz_sq_bernoulli_sq : {b : Nat} → (y : BoolVec b) →
    LPoly.evalOne (LPoly.Dz (LPoly.Dz (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y))))) =
      if weight y = 1 then (-2 : Int) * ((4 ^ (b - 1) : Nat) : Int) else
      if weight y = 0 then ((2 * b : Nat) : Int) * ((4 ^ (b - 1) : Nat) : Int) else 0
  | 0, y => by
    have hz : y = zeroVec := boolVec_zero_eq y zeroVec
    rw [hz]
    simp only [weight_zeroVec, Nat.zero_ne_one, ↓reduceIte, Nat.mul_zero]
    decide
  | b + 1, y => by
    let A := if headBit y then lpOneMinusZ else lpOnePlusZ
    let B := bernoulliAmp (tailBits y)
    let P := LPoly.mul A (LPoly.conj A)
    let Q := LPoly.mul B (LPoly.conj B)
    have hrearr : LPoly.Equiv
        (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y)))
        (LPoly.mul P Q) := by
      simp only [bernoulliAmp, P, Q, A, B]
      apply LPoly.equiv_trans (LPoly.mul_congr (LPoly.equiv_refl _) (LPoly.conj_mul_equiv _ _))
      apply LPoly.equiv_trans (LPoly.mul_assoc_equiv _ _ _)
      have hmid : LPoly.Equiv
          (LPoly.mul (bernoulliAmp (tailBits y)) (LPoly.mul (LPoly.conj A) (LPoly.conj (bernoulliAmp (tailBits y)))))
          (LPoly.mul (LPoly.conj A) (LPoly.mul (bernoulliAmp (tailBits y)) (LPoly.conj (bernoulliAmp (tailBits y))))) := by
        apply LPoly.equiv_trans (LPoly.equiv_symm (LPoly.mul_assoc_equiv (bernoulliAmp (tailBits y)) (LPoly.conj A) _))
        apply LPoly.equiv_trans (LPoly.mul_congr (LPoly.mul_comm_equiv (bernoulliAmp (tailBits y)) (LPoly.conj A)) (LPoly.equiv_refl _))
        exact LPoly.mul_assoc_equiv (LPoly.conj A) (bernoulliAmp (tailBits y)) _
      apply LPoly.equiv_trans (LPoly.mul_congr (LPoly.equiv_refl A) hmid)
      exact LPoly.equiv_symm (LPoly.mul_assoc_equiv A (LPoly.conj A) _)
    have hDz2 : LPoly.Equiv (LPoly.Dz (LPoly.Dz (LPoly.mul P Q)))
        (LPoly.add (LPoly.add (LPoly.mul (LPoly.Dz (LPoly.Dz P)) Q)
                              (LPoly.smul 2 (LPoly.mul (LPoly.Dz P) (LPoly.Dz Q))))
                   (LPoly.mul P (LPoly.Dz (LPoly.Dz Q)))) := by
      intro k
      have h1 : (LPoly.Dz (LPoly.Dz (LPoly.mul P Q))).coeff k =
          (LPoly.Dz (LPoly.add (LPoly.mul (LPoly.Dz P) Q) (LPoly.mul P (LPoly.Dz Q)))).coeff k := by
        change k * (LPoly.Dz (LPoly.mul P Q)).coeff k =
          k * (LPoly.add (LPoly.mul (LPoly.Dz P) Q) (LPoly.mul P (LPoly.Dz Q))).coeff k
        rw [LPoly.Dz_mul_equiv P Q k]
      rw [h1, LPoly.Dz_add_equiv _ _ k]
      simp only [LPoly.add_coeff, LPoly.smul_coeff]
      rw [LPoly.Dz_mul_equiv (LPoly.Dz P) Q k, LPoly.Dz_mul_equiv P (LPoly.Dz Q) k]
      simp only [LPoly.add_coeff]
      omega
    have hev : LPoly.evalOne (LPoly.Dz (LPoly.Dz (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y))))) =
        LPoly.evalOne (LPoly.Dz (LPoly.Dz P)) * LPoly.evalOne Q +
        2 * (LPoly.evalOne (LPoly.Dz P) * LPoly.evalOne (LPoly.Dz Q)) +
        LPoly.evalOne P * LPoly.evalOne (LPoly.Dz (LPoly.Dz Q)) := by
      have hcongr : LPoly.Equiv
          (LPoly.Dz (LPoly.Dz (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y)))))
          (LPoly.Dz (LPoly.Dz (LPoly.mul P Q))) := fun k => by
        simp only [LPoly.Dz_coeff]; rw [hrearr k]
      rw [LPoly.evalOne_eq_of_equiv (LPoly.equiv_trans hcongr hDz2),
          LPoly.evalOne_add, LPoly.evalOne_add, LPoly.evalOne_smul,
          LPoly.evalOne_mul (LPoly.Dz (LPoly.Dz P)) Q,
          LPoly.evalOne_mul (LPoly.Dz P) (LPoly.Dz Q),
          LPoly.evalOne_mul P (LPoly.Dz (LPoly.Dz Q))]
    rw [hev, evalOne_Dz_bernoulli_sq (tailBits y), Int.mul_zero, Int.mul_zero, Int.add_zero]
    have hQ0 := evalOne_bernoulli_sq (tailBits y)
    have hQ2 := evalOne_Dz_sq_bernoulli_sq (tailBits y)
    have hm_ev : LPoly.evalOne (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ)) = 0 := by decide
    have hm_d2 : LPoly.evalOne (LPoly.Dz (LPoly.Dz (LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ)))) = -2 := by decide
    have hp_ev : LPoly.evalOne (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ)) = 4 := by decide
    have hp_d2 : LPoly.evalOne (LPoly.Dz (LPoly.Dz (LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ)))) = 2 := by decide
    cases hhd : headBit y
    · have hP : P = LPoly.mul lpOnePlusZ (LPoly.conj lpOnePlusZ) := by simp [P, A, hhd]
      rw [hP, hp_ev, hp_d2]
      change 2 * LPoly.evalOne (LPoly.mul (bernoulliAmp (tailBits y)) (LPoly.conj (bernoulliAmp (tailBits y)))) +
        4 * LPoly.evalOne (LPoly.Dz (LPoly.Dz (LPoly.mul (bernoulliAmp (tailBits y)) (LPoly.conj (bernoulliAmp (tailBits y)))))) = _
      rw [hQ0, hQ2]
      have hw : weight y = weight (tailBits y) := by simp [weight, hhd]
      rw [hw]
      match b, tailBits y, hQ0, hQ2 with
      | 0, ty, _, _ =>
        have htl : ty = zeroVec := boolVec_zero_eq _ _
        simp [htl]
      | b' + 1, ty, _, _ =>
        by_cases hw1 : weight ty = 1
        · have hne : ty ≠ zeroVec := by intro hz; rw [hz, weight_zeroVec] at hw1; omega
          simp only [hne, hw1, ↓reduceIte]
          have hsub : b' + 1 - 1 = b' := by omega
          have hsub2 : b' + 1 + 1 - 1 = b' + 1 := by omega
          rw [hsub, hsub2, Nat.pow_succ]
          push_cast; simp only [Int.zero_add]; ac_rfl
        · by_cases hw0 : weight ty = 0
          · have htz : ty = zeroVec := (weight_eq_zero_iff _).mp hw0
            rw [htz]
            simp only [weight_zeroVec, Nat.zero_ne_one, ↓reduceIte]
            have hsub : b' + 1 - 1 = b' := by omega
            have hsub2 : b' + 1 + 1 - 1 = b' + 1 := by omega
            rw [hsub, hsub2, Nat.pow_succ]
            push_cast
            have h4 : 4 * (2 * ((b' : Int) + 1) * ((4 ^ b' : Nat) : Int)) =
                2 * ((b' : Int) + 1) * (((4 ^ b' : Nat) : Int) * 4) := by ac_rfl
            have h2 : 2 * (((4 ^ b' : Nat) : Int) * 4) + 2 * ((b' : Int) + 1) * (((4 ^ b' : Nat) : Int) * 4) =
                2 * ((b' : Int) + 1 + 1) * (((4 ^ b' : Nat) : Int) * 4) := by
              rw [← Int.add_mul]; congr 1; omega
            have hcast1 : ((4 : Int) ^ b') = ((4 ^ b' : Nat) : Int) := by push_cast; rfl
            rw [hcast1, h4, h2]
          · have hne : ty ≠ zeroVec := by intro hz; rw [hz, weight_zeroVec] at hw0; exact hw0 rfl
            simp [hne, hw1, hw0]
    · have hP : P = LPoly.mul lpOneMinusZ (LPoly.conj lpOneMinusZ) := by simp [P, A, hhd]
      rw [hP, hm_ev, hm_d2, Int.zero_mul, Int.add_zero]
      change (-2 : Int) * LPoly.evalOne (LPoly.mul (bernoulliAmp (tailBits y)) (LPoly.conj (bernoulliAmp (tailBits y)))) = _
      rw [hQ0]
      have hw : weight y = 1 + weight (tailBits y) := by simp [weight, hhd]
      rw [hw]
      by_cases htz : tailBits y = zeroVec
      · rw [htz]; simp
      · have hpos : 0 < weight (tailBits y) := weight_pos_of_ne_zero htz
        have hne1 : 1 + weight (tailBits y) ≠ 1 := by omega
        have hne0 : 1 + weight (tailBits y) ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp htz),
            ite_eq_right_iff.mpr (fun hp => absurd hp hne1),
            ite_eq_right_iff.mpr (fun hp => absurd hp hne0)]
        simp

/-- Exact Evaluation of `Dz²(Ẽ_g)(1)` when `g(0) = 0` and `g(e_j) = 1` for all `j : Fin b`:
    `2 * evalOne (Dz² (tildeE g)) = -(b : Int) * 4^b`. -/
theorem two_mul_evalOne_Dz_sq_tildeE {b : Nat} {g : BoolVec b → Int}
    (hg0 : g zeroVec = 0) (hg1 : ∀ j : Fin b, g (singletonVec j) = 1) :
    2 * LPoly.evalOne (LPoly.Dz (LPoly.Dz (tildeE g))) = -(b : Int) * (4 ^ b : Nat) := by
  have hev_sum : ∀ {m : Nat} (F : BoolVec m → LPoly),
      LPoly.evalOne (LPoly.Dz (LPoly.Dz (sumCubeLPoly F))) =
      sumCube (fun y => LPoly.evalOne (LPoly.Dz (LPoly.Dz (F y)))) := by
    intro m
    induction m with
    | zero => intro F; rfl
    | succ m ih =>
      intro F
      simp only [sumCubeLPoly, sumCube]
      have hDz2_add : LPoly.Equiv
          (LPoly.Dz (LPoly.Dz (LPoly.add (sumCubeLPoly (fun y => F (consBit false y)))
                                         (sumCubeLPoly (fun y => F (consBit true y))))))
          (LPoly.add (LPoly.Dz (LPoly.Dz (sumCubeLPoly (fun y => F (consBit false y)))))
                     (LPoly.Dz (LPoly.Dz (sumCubeLPoly (fun y => F (consBit true y)))))) := by
        intro k; simp [Int.mul_add]
      rw [LPoly.evalOne_eq_of_equiv hDz2_add, LPoly.evalOne_add, ih, ih]
  unfold tildeE
  rw [hev_sum]
  cases b with
  | zero =>
    simp only [sumCube]
    have h0 : g (fun i => Fin.elim0 i) = 0 := by
      rw [boolVec_zero_eq (fun i => Fin.elim0 i) zeroVec]; exact hg0
    have hsm : LPoly.Equiv
        (LPoly.Dz (LPoly.Dz (LPoly.smul (g (fun i => Fin.elim0 i))
          (LPoly.mul (bernoulliAmp (fun i => Fin.elim0 i)) (LPoly.conj (bernoulliAmp (fun i => Fin.elim0 i)))))))
        (LPoly.smul (g (fun i => Fin.elim0 i))
          (LPoly.Dz (LPoly.Dz (LPoly.mul (bernoulliAmp (fun i => Fin.elim0 i)) (LPoly.conj (bernoulliAmp (fun i => Fin.elim0 i))))))) :=
      fun k => by simp only [LPoly.Dz_coeff, LPoly.smul_coeff]; ac_rfl
    rw [LPoly.evalOne_eq_of_equiv hsm, LPoly.evalOne_smul, h0]; simp
  | succ b' =>
    have hpt : ∀ y : BoolVec (b' + 1),
        LPoly.evalOne (LPoly.Dz (LPoly.Dz (LPoly.smul (g y) (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y)))))) =
        if weight y = 1 then (-2 : Int) * ((4 ^ b' : Nat) : Int) else 0 := by
      intro y
      have hsm : LPoly.Equiv
          (LPoly.Dz (LPoly.Dz (LPoly.smul (g y) (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y))))))
          (LPoly.smul (g y) (LPoly.Dz (LPoly.Dz (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y)))))) :=
        fun k => by simp only [LPoly.Dz_coeff, LPoly.smul_coeff]; ac_rfl
      rw [LPoly.evalOne_eq_of_equiv hsm, LPoly.evalOne_smul, evalOne_Dz_sq_bernoulli_sq y]
      have hsub : b' + 1 - 1 = b' := by omega
      rw [hsub]
      by_cases hw1 : weight y = 1
      · have hex : ∃ j : Fin (b' + 1), y = singletonVec j := by
          have hgen : ∀ {m : Nat} (v : BoolVec m), weight v = 1 → ∃ j : Fin m, v = singletonVec j := by
            intro m
            induction m with
            | zero => intro v h; simp [weight] at h
            | succ m ihm =>
              intro v h
              simp only [weight] at h
              cases hhd : headBit v
              · simp only [hhd, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
                rcases ihm (tailBits v) h with ⟨j, hj⟩
                refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_⟩
                rw [singletonVec_succ, ← consBit_head_tail v, hhd, hj]
              · simp only [hhd, ↓reduceIte] at h
                have htl0 : weight (tailBits v) = 0 := by omega
                have htlz : tailBits v = zeroVec := (weight_eq_zero_iff _).mp htl0
                refine ⟨⟨0, Nat.zero_lt_succ m⟩, ?_⟩
                rw [singletonVec_zero, ← consBit_head_tail v, hhd, htlz]
          exact hgen y hw1
        rcases hex with ⟨j, rfl⟩
        rw [hg1 j]
        simp [hw1]
      · by_cases hw0 : weight y = 0
        · have hyz : y = zeroVec := (weight_eq_zero_iff _).mp hw0
          rw [hyz, hg0]
          simp
        · simp [hw1, hw0]
    rw [sumCube_congr hpt]
    have hcount1 : ∀ (m : Nat), sumCube (fun y : BoolVec m => if weight y = 1 then (1 : Int) else 0) = (m : Int) := by
      intro m
      induction m with
      | zero => simp [sumCube, weight]
      | succ m ihm =>
        simp only [sumCube]
        have h0 : sumCube (fun y : BoolVec m => if weight (consBit false y) = 1 then (1 : Int) else 0) = (m : Int) := by
          have hc : ∀ y : BoolVec m, (if weight (consBit false y) = 1 then (1 : Int) else 0) =
              if weight y = 1 then 1 else 0 := by intro y; simp
          rw [sumCube_congr hc, ihm]
        have h1 : sumCube (fun y : BoolVec m => if weight (consBit true y) = 1 then (1 : Int) else 0) = 1 := by
          have hc : ∀ y : BoolVec m, (if weight (consBit true y) = 1 then (1 : Int) else 0) =
              if y = zeroVec then 1 else 0 := by
            intro y
            simp only [weight_consBit, ↓reduceIte]
            by_cases hz : y = zeroVec
            · subst hz; simp
            · have hpos := weight_pos_of_ne_zero hz
              have hne : 1 + weight y ≠ 1 := by omega
              rw [ite_eq_right_iff.mpr (fun hp => absurd hp hne),
                  ite_eq_right_iff.mpr (fun hp => absurd hp hz)]
          rw [sumCube_congr hc, sumCube_ite_eq zeroVec (fun _ => (1 : Int))]
        rw [h0, h1]; omega
    have hpull : sumCube (fun y : BoolVec (b' + 1) => if weight y = 1 then (-2 : Int) * ((4 ^ b' : Nat) : Int) else 0) =
        ((-2 : Int) * ((4 ^ b' : Nat) : Int)) * sumCube (fun y : BoolVec (b' + 1) => if weight y = 1 then (1 : Int) else 0) := by
      rw [← sumCube_mul_left]
      apply sumCube_congr
      intro y
      by_cases hw : weight y = 1 <;> simp [hw]
    rw [hpull, hcount1 (b' + 1), Nat.pow_succ]
    push_cast
    have h22 : (2 : Int) * (-2) = -4 := rfl
    have hn4 : (-4 : Int) * ((b' : Int) + 1) = -(((b' : Int) + 1) * 4) := by
      rw [show (-4 : Int) = -(4 : Int) from rfl, Int.neg_mul, Int.mul_comm]
    calc (2 : Int) * (-2 * ((4 ^ b' : Nat) : Int) * ((b' : Int) + 1))
        = (2 * (-2)) * ((b' : Int) + 1) * ((4 ^ b' : Nat) : Int) := by ac_rfl
      _ = (-4) * ((b' : Int) + 1) * ((4 ^ b' : Nat) : Int) := by rw [h22]
      _ = -(((b' : Int) + 1) * 4) * ((4 ^ b' : Nat) : Int) := by rw [hn4]
      _ = -(((b' : Int) + 1) * (((4 ^ b' : Nat) : Int) * 4)) := by
          rw [Int.neg_mul]; congr 1; ac_rfl
      _ = -((b' : Int) + 1) * (((4 ^ b' : Nat) : Int) * 4) := by rw [Int.neg_mul]

/-! ## Core Nisan-Szegedy Theorem on the Restricted Subcube (`b ≤ 6 d²`) -/

/-- Subcube Nisan-Szegedy Theorem: If `g : {0, 1}^b → {0, 1}` has Fourier degree `≤ d`,
    `g(0) = 0`, and `g(e_j) = 1` for all `j : Fin b`, then `b ≤ 6 * d^2`. -/
theorem nisan_szegedy_subcube {b d : Nat} {g : BoolVec b → Int}
    (hg01 : ∀ y, g y = 0 ∨ g y = 1)
    (hg0 : g zeroVec = 0)
    (hg1 : ∀ j : Fin b, g (singletonVec j) = 1)
    (hdeg : HasDegLe g d) :
    b ≤ 6 * d * d := by
  cases d with
  | zero =>
    cases b with
    | zero => exact Nat.zero_le 0
    | succ b' =>
      exfalso
      have hfd0 : fourierDeg g = 0 := by
        have := fourierDeg_le_of_hasDegLe hdeg; omega
      have hconst := (fourierDeg_eq_zero_iff_const g).mp hfd0
      have h01 := hconst zeroVec (singletonVec ⟨0, Nat.zero_lt_succ b'⟩)
      rw [hg0, hg1 ⟨0, Nat.zero_lt_succ b'⟩] at h01
      omega
  | succ d' =>
    let d := d' + 1
    have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le d')
    let c : Int := (d : Int) * (d : Int)
    let V : LPoly := LPoly.sub (LPoly.fejer (2 * d)) (LPoly.fejer d)
    let M : LPoly := LPoly.add (LPoly.majorant c (LPoly.dirichletShift (2 * d)))
                               (LPoly.majorant c (LPoly.dirichletShift d))
    let E : LPoly := tildeE g
    let Ebar : LPoly := tildeE (fun y => 1 - g y)
    let Q : LPoly := LPoly.sub (LPoly.smul 2 E) (LPoly.const (4 ^ b : Nat))
    -- 1. `E + Ebar = const (4^b)`
    have hE_add_Ebar : LPoly.Equiv (LPoly.add E Ebar) (LPoly.const (4 ^ b : Nat)) := by
      have hsum_one : LPoly.Equiv (LPoly.add E Ebar) (tildeE (fun y : BoolVec b => chi zeroVec y)) := by
        intro k
        simp only [LPoly.add_coeff, E, Ebar, tildeE]
        rw [sumCubeLPoly_coeff, sumCubeLPoly_coeff, sumCubeLPoly_coeff, ← sumCube_add]
        apply sumCube_congr
        intro y
        simp only [LPoly.smul_coeff, chi_zero_left]
        rw [← Int.add_mul]
        have : g y + (1 - g y) = 1 := by omega
        rw [this]
      apply LPoly.equiv_trans hsum_one
      apply LPoly.equiv_trans (tildeE_chi_equiv (b := b) zeroVec)
      intro k
      simp only [lpPow, weight_zeroVec, Nat.sub_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one,
        LPoly.smul_coeff, LPoly.const_coeff]
      by_cases hk : k = 0 <;> simp [hk]
    -- 2. Positivity helper: `0 ≤ ct (mul (tildeE h) (mul A (conj A)))` for `h ≥ 0`
    have hct_tildeE_sq_nonneg : ∀ (h : BoolVec b → Int), (∀ y, 0 ≤ h y) → ∀ (A : LPoly),
        0 ≤ LPoly.ct (LPoly.mul (tildeE h) (LPoly.mul A (LPoly.conj A))) := by
      intro h hh A
      have hsum : LPoly.ct (LPoly.mul (tildeE h) (LPoly.mul A (LPoly.conj A))) =
          sumCube (fun y => h y * LPoly.ct (LPoly.mul (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y)))
                                                       (LPoly.mul A (LPoly.conj A)))) := by
        have hcomm : LPoly.ct (LPoly.mul (tildeE h) (LPoly.mul A (LPoly.conj A))) =
            LPoly.ct (LPoly.mul (LPoly.mul A (LPoly.conj A)) (tildeE h)) :=
          LPoly.ct_eq_of_equiv (LPoly.mul_comm_equiv _ _)
        rw [hcomm]
        let AA := LPoly.mul A (LPoly.conj A)
        change sumZ AA.bound (fun j => AA.coeff j *
            (sumCubeLPoly (fun y => LPoly.smul (h y) (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y))))).coeff (0 - j)) =
          sumCube (fun y => h y * LPoly.ct (LPoly.mul (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y))) AA))
        have hswap : ∀ (B : Nat) (G : Int → BoolVec b → Int),
            sumZ B (fun j => sumCube (fun y => G j y)) = sumCube (fun y => sumZ B (fun j => G j y)) := by
          intro B
          induction B with
          | zero => intro G; rfl
          | succ B ihB =>
            intro G; simp only [sumZ]; rw [ihB, ← sumCube_add, ← sumCube_add]
        have h1 : sumZ AA.bound
            (fun j => AA.coeff j *
              (sumCubeLPoly (fun y => LPoly.smul (h y) (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y))))).coeff (0 - j)) =
            sumZ AA.bound
            (fun j => sumCube (fun y => h y * (AA.coeff j *
              (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y))).coeff (0 - j)))) := by
          apply sumZ_congr
          intro j _
          rw [sumCubeLPoly_coeff, ← sumCube_mul_left]
          apply sumCube_congr
          intro y
          simp only [LPoly.smul_coeff]; ac_rfl
        rw [h1, hswap]
        apply sumCube_congr
        intro y
        rw [sumZ_mul_left]
        congr 1
        exact LPoly.ct_eq_of_equiv (LPoly.mul_comm_equiv AA
          (LPoly.mul (bernoulliAmp y) (LPoly.conj (bernoulliAmp y))))
      rw [hsum]
      apply sumCube_nonneg
      intro y
      exact Int.mul_nonneg (hh y) (LPoly.ct_mul_hermitian_nonneg (bernoulliAmp y) A)
    -- 3. `E(M + c Dz²V)` and `Ebar(M - c Dz²V)` both have nonnegative constant term
    have hM_plus_nonneg : 0 ≤ LPoly.ct (LPoly.mul E (LPoly.add M (LPoly.smul c (LPoly.Dz (LPoly.Dz V))))) := by
      have hdecomp : LPoly.Equiv (LPoly.add M (LPoly.smul c (LPoly.Dz (LPoly.Dz V))))
          (LPoly.add
            (LPoly.add (LPoly.majorant c (LPoly.dirichletShift (2 * d)))
                       (LPoly.smul c (LPoly.Dz (LPoly.Dz (LPoly.fejer (2 * d))))))
            (LPoly.sub (LPoly.majorant c (LPoly.dirichletShift d))
                       (LPoly.smul c (LPoly.Dz (LPoly.Dz (LPoly.fejer d)))))) := by
        intro k
        simp only [M, V, LPoly.add_coeff, LPoly.sub_coeff, LPoly.smul_coeff, LPoly.Dz_coeff, Int.mul_sub]
        omega
      have hE_nn : ∀ y, 0 ≤ g y := fun y => by rcases hg01 y with h | h <;> omega
      rw [LPoly.ct_eq_of_equiv (LPoly.mul_congr (LPoly.equiv_refl E) hdecomp),
          LPoly.ct_eq_of_equiv (LPoly.mul_add_equiv E _ _), LPoly.ct_add]
      have h1 : 0 ≤ LPoly.ct (LPoly.mul E
          (LPoly.add (LPoly.majorant c (LPoly.dirichletShift (2 * d)))
                     (LPoly.smul c (LPoly.Dz (LPoly.Dz (LPoly.fejer (2 * d))))))) := by
        have heq := LPoly.ct_eq_of_equiv (LPoly.mul_congr (LPoly.equiv_refl E) (LPoly.majorant_add_sos c (LPoly.dirichletShift (2 * d))))
        rw [show LPoly.fejer (2 * d) = LPoly.mul (LPoly.dirichletShift (2 * d)) (LPoly.conj (LPoly.dirichletShift (2 * d))) from rfl, heq]
        exact hct_tildeE_sq_nonneg g hE_nn _
      have h2 : 0 ≤ LPoly.ct (LPoly.mul E
          (LPoly.sub (LPoly.majorant c (LPoly.dirichletShift d))
                     (LPoly.smul c (LPoly.Dz (LPoly.Dz (LPoly.fejer d)))))) := by
        have heq := LPoly.ct_eq_of_equiv (LPoly.mul_congr (LPoly.equiv_refl E) (LPoly.majorant_sub_sos c (LPoly.dirichletShift d)))
        rw [show LPoly.fejer d = LPoly.mul (LPoly.dirichletShift d) (LPoly.conj (LPoly.dirichletShift d)) from rfl, heq,
            LPoly.ct_eq_of_equiv (LPoly.mul_add_equiv E _ _), LPoly.ct_add]
        have ha := hct_tildeE_sq_nonneg g hE_nn (LPoly.sub (LPoly.smul c (LPoly.dirichletShift d))
          (LPoly.Dz (LPoly.Dz (LPoly.dirichletShift d))))
        have hb : 0 ≤ LPoly.ct (LPoly.mul E (LPoly.smul (4 * c)
            (LPoly.mul (LPoly.Dz (LPoly.dirichletShift d)) (LPoly.conj (LPoly.Dz (LPoly.dirichletShift d)))))) := by
          rw [LPoly.ct_eq_of_equiv (LPoly.mul_smul_right_equiv _ _ _), LPoly.ct_smul]
          exact Int.mul_nonneg (by have := int_sq_nonneg (d : Int); omega)
            (hct_tildeE_sq_nonneg g hE_nn (LPoly.Dz (LPoly.dirichletShift d)))
        exact Int.add_nonneg ha hb
      exact Int.add_nonneg h1 h2
    have hM_minus_nonneg : 0 ≤ LPoly.ct (LPoly.mul Ebar (LPoly.sub M (LPoly.smul c (LPoly.Dz (LPoly.Dz V))))) := by
      have hdecomp : LPoly.Equiv (LPoly.sub M (LPoly.smul c (LPoly.Dz (LPoly.Dz V))))
          (LPoly.add
            (LPoly.sub (LPoly.majorant c (LPoly.dirichletShift (2 * d)))
                       (LPoly.smul c (LPoly.Dz (LPoly.Dz (LPoly.fejer (2 * d))))))
            (LPoly.add (LPoly.majorant c (LPoly.dirichletShift d))
                       (LPoly.smul c (LPoly.Dz (LPoly.Dz (LPoly.fejer d)))))) := by
        intro k
        simp only [M, V, LPoly.add_coeff, LPoly.sub_coeff, LPoly.smul_coeff, LPoly.Dz_coeff, Int.mul_sub]
        omega
      have hEb_nn : ∀ y, 0 ≤ 1 - g y := fun y => by rcases hg01 y with h | h <;> omega
      rw [LPoly.ct_eq_of_equiv (LPoly.mul_congr (LPoly.equiv_refl Ebar) hdecomp),
          LPoly.ct_eq_of_equiv (LPoly.mul_add_equiv Ebar _ _), LPoly.ct_add]
      have h1 : 0 ≤ LPoly.ct (LPoly.mul Ebar
          (LPoly.sub (LPoly.majorant c (LPoly.dirichletShift (2 * d)))
                     (LPoly.smul c (LPoly.Dz (LPoly.Dz (LPoly.fejer (2 * d))))))) := by
        have heq := LPoly.ct_eq_of_equiv (LPoly.mul_congr (LPoly.equiv_refl Ebar) (LPoly.majorant_sub_sos c (LPoly.dirichletShift (2 * d))))
        rw [show LPoly.fejer (2 * d) = LPoly.mul (LPoly.dirichletShift (2 * d)) (LPoly.conj (LPoly.dirichletShift (2 * d))) from rfl, heq,
            LPoly.ct_eq_of_equiv (LPoly.mul_add_equiv Ebar _ _), LPoly.ct_add]
        have ha := hct_tildeE_sq_nonneg (fun y => 1 - g y) hEb_nn
          (LPoly.sub (LPoly.smul c (LPoly.dirichletShift (2 * d)))
            (LPoly.Dz (LPoly.Dz (LPoly.dirichletShift (2 * d)))))
        have hb : 0 ≤ LPoly.ct (LPoly.mul Ebar (LPoly.smul (4 * c)
            (LPoly.mul (LPoly.Dz (LPoly.dirichletShift (2 * d))) (LPoly.conj (LPoly.Dz (LPoly.dirichletShift (2 * d))))))) := by
          rw [LPoly.ct_eq_of_equiv (LPoly.mul_smul_right_equiv _ _ _), LPoly.ct_smul]
          exact Int.mul_nonneg (by have := int_sq_nonneg (d : Int); omega)
            (hct_tildeE_sq_nonneg (fun y => 1 - g y) hEb_nn (LPoly.Dz (LPoly.dirichletShift (2 * d))))
        exact Int.add_nonneg ha hb
      have h2 : 0 ≤ LPoly.ct (LPoly.mul Ebar
          (LPoly.add (LPoly.majorant c (LPoly.dirichletShift d))
                     (LPoly.smul c (LPoly.Dz (LPoly.Dz (LPoly.fejer d)))))) := by
        have heq := LPoly.ct_eq_of_equiv (LPoly.mul_congr (LPoly.equiv_refl Ebar) (LPoly.majorant_add_sos c (LPoly.dirichletShift d)))
        rw [show LPoly.fejer d = LPoly.mul (LPoly.dirichletShift d) (LPoly.conj (LPoly.dirichletShift d)) from rfl, heq]
        exact hct_tildeE_sq_nonneg (fun y => 1 - g y) hEb_nn _
      exact Int.add_nonneg h1 h2
    -- 4. Combine the two nonnegative terms: `E(M + c Dz²V) + Ebar(M - c Dz²V) = 4^b M + c Q Dz²V`
    have hcomb : LPoly.Equiv
        (LPoly.add (LPoly.mul E (LPoly.add M (LPoly.smul c (LPoly.Dz (LPoly.Dz V)))))
                   (LPoly.mul Ebar (LPoly.sub M (LPoly.smul c (LPoly.Dz (LPoly.Dz V))))))
        (LPoly.add (LPoly.smul (4 ^ b : Nat) M)
                   (LPoly.smul c (LPoly.mul Q (LPoly.Dz (LPoly.Dz V))))) := by
      have hQ_eq : LPoly.Equiv (LPoly.sub E Ebar) Q := by
        intro k
        have hadd := hE_add_Ebar k
        simp only [LPoly.add_coeff, LPoly.sub_coeff, LPoly.smul_coeff, Q] at hadd ⊢
        omega
      intro k
      simp only [LPoly.add_coeff]
      rw [LPoly.mul_add_equiv E M _ k, LPoly.mul_sub_equiv Ebar M _ k]
      simp only [LPoly.add_coeff, LPoly.sub_coeff]
      have hM_part : (LPoly.mul E M).coeff k + (LPoly.mul Ebar M).coeff k =
          (LPoly.smul (4 ^ b : Nat) M).coeff k := by
        have h1 := (LPoly.add_mul_equiv E Ebar M k).symm
        have h2 := LPoly.mul_congr hE_add_Ebar (LPoly.equiv_refl M) k
        have h3 := LPoly.mul_const_left_equiv (4 ^ b : Nat) M k
        simp only [LPoly.add_coeff] at h1
        rw [h1, h2, h3]
      have hV_part : (LPoly.mul E (LPoly.smul c (LPoly.Dz (LPoly.Dz V)))).coeff k -
          (LPoly.mul Ebar (LPoly.smul c (LPoly.Dz (LPoly.Dz V)))).coeff k =
          (LPoly.smul c (LPoly.mul Q (LPoly.Dz (LPoly.Dz V)))).coeff k := by
        have h1 := (LPoly.sub_mul_equiv E Ebar (LPoly.smul c (LPoly.Dz (LPoly.Dz V))) k).symm
        have h2 := LPoly.mul_congr hQ_eq (LPoly.equiv_refl (LPoly.smul c (LPoly.Dz (LPoly.Dz V)))) k
        have h3 := LPoly.mul_smul_right_equiv c Q (LPoly.Dz (LPoly.Dz V)) k
        simp only [LPoly.sub_coeff] at h1
        rw [h1, h2, h3]
      omega
    have hnonneg : 0 ≤ (4 ^ b : Nat) * LPoly.ct M + c * LPoly.ct (LPoly.mul Q (LPoly.Dz (LPoly.Dz V))) := by
      have hsum_nn : 0 ≤ LPoly.ct (LPoly.add (LPoly.mul E (LPoly.add M (LPoly.smul c (LPoly.Dz (LPoly.Dz V)))))
                                             (LPoly.mul Ebar (LPoly.sub M (LPoly.smul c (LPoly.Dz (LPoly.Dz V)))))) :=
        Int.add_nonneg hM_plus_nonneg hM_minus_nonneg
      rw [LPoly.ct_eq_of_equiv hcomb, LPoly.ct_add, LPoly.ct_smul, LPoly.ct_smul] at hsum_nn
      exact hsum_nn
    -- 5. Compute `ct (mul Q (Dz² V)) = -(b : Int) * (d : Int) * (4 ^ b : Nat)`
    have hct_Q_V : LPoly.ct (LPoly.mul Q (LPoly.Dz (LPoly.Dz V))) =
        -(b : Int) * (d : Int) * (4 ^ b : Nat) := by
      have hQ_out : ∀ j : Int, j.natAbs > d → Q.coeff j = 0 := by
        intro j hj
        simp only [Q, LPoly.sub_coeff, LPoly.smul_coeff, LPoly.const_coeff]
        rw [tildeE_coeff_zero_of_deg hdeg j hj]
        have hne : j ≠ 0 := by omega
        simp [hne]
      have hQ_ext : LPoly.ct (LPoly.mul Q (LPoly.Dz (LPoly.Dz V))) =
          sumZ d (fun j => Q.coeff j * (LPoly.Dz (LPoly.Dz V)).coeff (0 - j)) := by
        unfold LPoly.ct LPoly.mul
        dsimp only
        have h1 : sumZ (max Q.bound d) (fun j => Q.coeff j * (LPoly.Dz (LPoly.Dz V)).coeff (0 - j)) =
            sumZ Q.bound (fun j => Q.coeff j * (LPoly.Dz (LPoly.Dz V)).coeff (0 - j)) := by
          apply sumZ_extend Q.bound (max Q.bound d) (Nat.le_max_left _ _)
          intro j hj; rw [Q.zero_out j hj, Int.zero_mul]
        have h2 : sumZ (max Q.bound d) (fun j => Q.coeff j * (LPoly.Dz (LPoly.Dz V)).coeff (0 - j)) =
            sumZ d (fun j => Q.coeff j * (LPoly.Dz (LPoly.Dz V)).coeff (0 - j)) := by
          apply sumZ_extend d (max Q.bound d) (Nat.le_max_right _ _)
          intro j hj; rw [hQ_out j hj, Int.zero_mul]
        rw [← h1, h2]
      rw [hQ_ext]
      have hV_in : ∀ j : Int, j.natAbs ≤ d →
          (LPoly.Dz (LPoly.Dz V)).coeff (0 - j) = (d : Int) * (j * j) := by
        intro j hj
        simp only [LPoly.Dz_coeff, V, LPoly.sub_coeff]
        rw [LPoly.fejer_coeff (2 * d), LPoly.fejer_coeff d]
        have hneg : (0 - j).natAbs = j.natAbs := by omega
        rw [hneg]
        have hlt2 : j.natAbs < 2 * d := by omega
        simp only [hlt2, ↓reduceIte]
        by_cases hlt1 : j.natAbs < d
        · simp only [hlt1, ↓reduceIte]
          have hdiff : ((2 * d - j.natAbs : Nat) : Int) - ((d - j.natAbs : Nat) : Int) = (d : Int) := by omega
          rw [hdiff]
          have : 0 - j = -j := by omega
          rw [this, ← Int.mul_assoc, Int.neg_mul_neg, Int.mul_comm]
        · simp only [hlt1, ↓reduceIte]
          have hdiff : ((2 * d - j.natAbs : Nat) : Int) - 0 = (d : Int) := by omega
          rw [hdiff]
          have : 0 - j = -j := by omega
          rw [this, ← Int.mul_assoc, Int.neg_mul_neg, Int.mul_comm]
      have hterm : sumZ d (fun j => Q.coeff j * (LPoly.Dz (LPoly.Dz V)).coeff (0 - j)) =
          (d : Int) * (2 * LPoly.evalOne (LPoly.Dz (LPoly.Dz E))) := by
        rw [sumZ_congr d (fun j hj => by rw [hV_in j hj])]
        have hpull : sumZ d (fun j => Q.coeff j * ((d : Int) * (j * j))) =
            (d : Int) * sumZ d (fun j => (LPoly.Dz (LPoly.Dz Q)).coeff j) := by
          rw [← sumZ_mul_left]
          apply sumZ_congr d
          intro j _
          simp only [LPoly.Dz_coeff]; ac_rfl
        rw [hpull]
        congr 1
        have hQ_d2 : sumZ d (fun j => (LPoly.Dz (LPoly.Dz Q)).coeff j) =
            LPoly.evalOne (LPoly.Dz (LPoly.Dz Q)) := by
          unfold LPoly.evalOne
          have h1 : sumZ (max Q.bound d) (fun j => (LPoly.Dz (LPoly.Dz Q)).coeff j) =
              sumZ (LPoly.Dz (LPoly.Dz Q)).bound (fun j => (LPoly.Dz (LPoly.Dz Q)).coeff j) := by
            apply sumZ_extend _ _ (Nat.le_max_left _ _)
            exact (LPoly.Dz (LPoly.Dz Q)).zero_out
          have h2 : sumZ (max Q.bound d) (fun j => (LPoly.Dz (LPoly.Dz Q)).coeff j) =
              sumZ d (fun j => (LPoly.Dz (LPoly.Dz Q)).coeff j) := by
            apply sumZ_extend _ _ (Nat.le_max_right _ _)
            intro j hj; simp [LPoly.Dz_coeff, hQ_out j hj]
          rw [← h1, h2]
        rw [hQ_d2]
        have hQ_eq_2E : LPoly.Equiv (LPoly.Dz (LPoly.Dz Q)) (LPoly.smul 2 (LPoly.Dz (LPoly.Dz E))) := by
          intro j
          simp only [Q, LPoly.Dz_coeff, LPoly.sub_coeff, LPoly.smul_coeff, LPoly.const_coeff]
          by_cases hj0 : j = 0
          · subst hj0; simp
          · simp [hj0]; ac_rfl
        rw [LPoly.evalOne_eq_of_equiv hQ_eq_2E, LPoly.evalOne_smul]
      rw [hterm, two_mul_evalOne_Dz_sq_tildeE hg0 hg1]
      ac_rfl
    -- 6. Final cancellation of `4^b * d^3 > 0`
    rw [hct_Q_V] at hnonneg
    have hM_le := LPoly.ct_vallee_poussin_majorant_le d hd1
    have hctM : LPoly.ct M =
        LPoly.ct (LPoly.majorant c (LPoly.dirichletShift (2 * d))) +
        LPoly.ct (LPoly.majorant c (LPoly.dirichletShift d)) := rfl
    have h4b_pos : (0 : Int) < (4 ^ b : Nat) := by
      have : 0 < 4 ^ b := Nat.pow_pos (by omega : 0 < 4)
      omega
    have hmul_M : (4 ^ b : Nat) * LPoly.ct M ≤
        (4 ^ b : Nat) * (6 * ((d : Int) * (d : Int) * (d : Int) * (d : Int) * (d : Int))) :=
      Int.mul_le_mul_of_nonneg_left (by rw [hctM]; exact hM_le) (by omega)
    have hineq : (4 ^ b : Nat) * ((d : Int) * (d : Int) * (d : Int) * (b : Int)) ≤
        (4 ^ b : Nat) * ((d : Int) * (d : Int) * (d : Int) * (6 * (d : Int) * (d : Int))) := by
      have hL : c * (-(b : Int) * (d : Int) * (4 ^ b : Nat)) =
          -((4 ^ b : Nat) * ((d : Int) * (d : Int) * (d : Int) * (b : Int))) := by
        simp only [c]
        rw [Int.neg_mul, Int.neg_mul, Int.mul_neg]
        congr 1; ac_rfl
      have hR : (4 ^ b : Nat) * (6 * ((d : Int) * (d : Int) * (d : Int) * (d : Int) * (d : Int))) =
          (4 ^ b : Nat) * ((d : Int) * (d : Int) * (d : Int) * (6 * (d : Int) * (d : Int))) := by
        ac_rfl
      rw [hL] at hnonneg
      rw [hR] at hmul_M
      omega
    have hd3_pos : (0 : Int) < (d : Int) * (d : Int) * (d : Int) :=
      Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
    have hpos_all : (0 : Int) < (4 ^ b : Nat) * ((d : Int) * (d : Int) * (d : Int)) :=
      Int.mul_pos h4b_pos hd3_pos
    have hineq2 : ((4 ^ b : Nat) * ((d : Int) * (d : Int) * (d : Int))) * (b : Int) ≤
        ((4 ^ b : Nat) * ((d : Int) * (d : Int) * (d : Int))) * (6 * (d : Int) * (d : Int)) := by
      have a1 : (4 ^ b : Nat) * ((d : Int) * (d : Int) * (d : Int) * (b : Int)) =
          ((4 ^ b : Nat) * ((d : Int) * (d : Int) * (d : Int))) * (b : Int) := by ac_rfl
      have a2 : (4 ^ b : Nat) * ((d : Int) * (d : Int) * (d : Int) * (6 * (d : Int) * (d : Int))) =
          ((4 ^ b : Nat) * ((d : Int) * (d : Int) * (d : Int))) * (6 * (d : Int) * (d : Int)) := by ac_rfl
      rw [← a1, ← a2]; exact hineq
    have hfinal : (b : Int) ≤ 6 * (d : Int) * (d : Int) := by
      by_cases hle : (b : Int) ≤ 6 * (d : Int) * (d : Int)
      · exact hle
      · exfalso
        have hgt : 0 < (b : Int) - 6 * (d : Int) * (d : Int) := by omega
        have hp := Int.mul_pos hpos_all hgt
        rw [Int.mul_sub] at hp
        omega
    have hnat : ((b : Nat) : Int) ≤ ((6 * d * d : Nat) : Int) := by
      push_cast; exact hfinal
    exact Int.ofNat_le.mp hnat

/-- Universal Nisan-Szegedy Quadratic Block-Sensitivity-Degree Theorem (ALL `n : Nat`):
    For every Boolean `f : {0, 1}^n → {±1}`, `bs(f) ≤ 6 · deg(f)²`. -/
theorem nisan_szegedy_bs_le_six_deg_sq {n : Nat} {f : BoolVec n → Int} (hf : IsBooleanPM f) :
    blockSens f ≤ 6 * (fourierDeg f) * (fourierDeg f) := by
  apply maxCube_le
  intro x
  rcases exists_family_eq_bsAt f x with ⟨Bs, hBs, hlen⟩
  let b := Bs.length
  let c := coloringOfBlocks Bs
  have hsens := (coloringOfBlocks_mem_and_sens Bs hBs).2
  let g : BoolVec b → Int := fun y => if f (embedBlock c x y) = f x then 0 else 1
  have hg01 : ∀ y, g y = 0 ∨ g y = 1 := by
    intro y
    dsimp only [g]
    by_cases h : f (embedBlock c x y) = f x
    · simp [h]
    · simp [h]
  have hg0 : g zeroVec = 0 := by
    dsimp only [g]; rw [embedBlock_zeroVec]; simp
  have hg1 : ∀ j : Fin b, g (singletonVec j) = 1 := by
    intro j
    dsimp only [g]
    rw [embedBlock_singletonVec]
    have hne : f (flipBlock (colorBlock c j) x) ≠ f x := hsens j
    simp [hne]
  have hdeg_g : HasDegLe g (fourierDeg f) := by
    have hdeg_emb : HasDegLe (fun y => f (embedBlock c x y)) (fourierDeg f) :=
      hasDegLe_embedBlock (hasDegLe_fourierDeg f) c x
    intro T hgt
    have h2g : ∀ y, 2 * g y = 1 - f x * f (embedBlock c x y) := by
      intro y
      dsimp only [g]
      rcases hf x with hx | hx <;> rcases hf (embedBlock c x y) with hy | hy <;>
        simp [hx, hy]
    have hw := walsh_congr h2g T
    rw [walsh_mul_left, walsh_sub, walsh_const, walsh_mul_left] at hw
    have hne : T ≠ zeroVec := by intro hz; rw [hz, weight_zeroVec] at hgt; omega
    simp only [hne, ↓reduceIte] at hw
    rw [hdeg_emb T hgt] at hw
    omega
  have hle := nisan_szegedy_subcube hg01 hg0 hg1 hdeg_g
  omega

/-- Universal Nisan-Szegedy Quadratic Sensitivity-Degree Corollary (ALL `n : Nat`):
    For every Boolean `f : {0, 1}^n → {±1}`, `s(f) ≤ 6 · deg(f)²`. -/
theorem nisan_szegedy_sens_le_six_deg_sq {n : Nat} {f : BoolVec n → Int} (hf : IsBooleanPM f) :
    maxSens f ≤ 6 * (fourierDeg f) * (fourierDeg f) :=
  Nat.le_trans (maxSens_le_blockSens f) (nisan_szegedy_bs_le_six_deg_sq hf)

end BooleanComplexityQuartet
