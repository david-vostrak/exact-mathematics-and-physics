import Init
-- SPDX-License-Identifier: Apache-2.0
-- Standalone Init-only Lean 4.34.1 formalization (Volume I) of:
--   (1) Volume I Coarse-Cell Reverse-Only Contamination Soundness Lemma,
--   (2) Supporting-Line Soundness L_k(r^z) <= z with exact equality at z = k and z = k + 1,
--   (3) Extreme-Pairing Exchange Inequalities for the thermodynamic dispersion bridge.
--
-- Verification profile:
--   - Pure Lean 4.34.1 `Init` only (no Mathlib, no Classical.choice, no sorry, no native_decide).
--   - Prior-art attribution: Standard continuous Second Law & absolute irreversibility
--     (R <= 1) are classical (Kullback-Leibler 1951; Jarzynski 1997; Crooks 1999;
--     Murashita-Funo-Ueda 2014, Phys. Rev. E 90, 042110). This file formalizes the
--     strictly finite, choice-free, integer-work rational coarse-cell contamination
--     and exchange bounds.

namespace Vol1CoarseContamination

/-! ## 1. Exact Signed Rationals Without Quotients or Mathlib -/

/-- Exact signed rational number `num / den` with `0 < den`. -/
structure QInt where
  num : Int
  den : Nat
  hden : 0 < den

namespace QInt

def ofInt (z : Int) : QInt := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : QInt := ofInt (Int.ofNat n)
def zero : QInt := ofNat 0
def one : QInt := ofNat 1

def eq (a b : QInt) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

def le (a b : QInt) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

def add (a b : QInt) : QInt :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den,
   a.den * b.den,
   Nat.mul_pos a.hden b.hden⟩

def neg (a : QInt) : QInt :=
  ⟨-a.num, a.den, a.hden⟩

def sub (a b : QInt) : QInt :=
  add a (neg b)

def mul (a b : QInt) : QInt :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

/-- Choice-free decidable maximum of two exact rationals. -/
def max (a b : QInt) : QInt :=
  if a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den then b else a

theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n :=
  Int.ofNat_lt.mpr h

theorem int_ofNat_nonneg (n : Nat) : (0 : Int) ≤ Int.ofNat n :=
  Int.ofNat_le.mpr (Nat.zero_le n)

theorem int_ofNat_mul (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl

theorem int_ofNat_zero : Int.ofNat 0 = 0 := rfl
theorem int_ofNat_one : Int.ofNat 1 = 1 := rfl

theorem le_refl (a : QInt) : le a a := Int.le_refl _

theorem eq_refl (a : QInt) : eq a a := rfl

theorem le_of_eq {a b : QInt} (h : eq a b) : le a b := by
  unfold le eq at *
  omega

theorem int_le_of_mul_le_mul_right {x y z : Int} (h : x * z ≤ y * z) (hz : 0 < z) : x ≤ y := by
  cases Int.le_total x y with
  | inl hxy => exact hxy
  | inr hyx_le =>
    cases Int.lt_or_eq_of_le hyx_le with
    | inl hyx =>
      have hdiff : 0 < (x - y) * z := Int.mul_pos (Int.sub_pos.mpr hyx) hz
      rw [Int.sub_mul] at hdiff
      omega
    | inr heq => exact Int.le_of_eq heq.symm

theorem le_trans {a b c : QInt} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at h1 h2 ⊢
  have hb : (0 : Int) < Int.ofNat b.den := int_ofNat_pos b.hden
  have ha : (0 : Int) ≤ Int.ofNat a.den := int_ofNat_nonneg a.den
  have hc : (0 : Int) ≤ Int.ofNat c.den := int_ofNat_nonneg c.den
  have m1 : a.num * Int.ofNat b.den * Int.ofNat c.den ≤ b.num * Int.ofNat a.den * Int.ofNat c.den :=
    Int.mul_le_mul_of_nonneg_right h1 hc
  have m2 : b.num * Int.ofNat c.den * Int.ofNat a.den ≤ c.num * Int.ofNat b.den * Int.ofNat a.den :=
    Int.mul_le_mul_of_nonneg_right h2 ha
  have e1 : b.num * Int.ofNat a.den * Int.ofNat c.den = b.num * Int.ofNat c.den * Int.ofNat a.den := by
    ac_rfl
  have e2 : a.num * Int.ofNat b.den * Int.ofNat c.den = (a.num * Int.ofNat c.den) * Int.ofNat b.den := by
    ac_rfl
  have e3 : c.num * Int.ofNat b.den * Int.ofNat a.den = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    ac_rfl
  have hmul : (a.num * Int.ofNat c.den) * Int.ofNat b.den ≤ (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    rw [← e2, ← e3]
    exact Int.le_trans m1 (e1 ▸ m2)
  exact int_le_of_mul_le_mul_right hmul hb

theorem add_le_add {a1 a2 b1 b2 : QInt} (ha : le a1 a2) (hb : le b1 b2) :
    le (add a1 b1) (add a2 b2) := by
  unfold le at ha hb ⊢
  unfold add
  simp only [int_ofNat_mul]
  have h1 : (a1.num * Int.ofNat a2.den) * (Int.ofNat b1.den * Int.ofNat b2.den)
          ≤ (a2.num * Int.ofNat a1.den) * (Int.ofNat b1.den * Int.ofNat b2.den) :=
    Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg (int_ofNat_nonneg _) (int_ofNat_nonneg _))
  have h2 : (b1.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat a2.den)
          ≤ (b2.num * Int.ofNat b1.den) * (Int.ofNat a1.den * Int.ofNat a2.den) :=
    Int.mul_le_mul_of_nonneg_right hb (Int.mul_nonneg (int_ofNat_nonneg _) (int_ofNat_nonneg _))
  have hsum := Int.add_le_add h1 h2
  have lhs_eq :
      (a1.num * Int.ofNat b1.den + b1.num * Int.ofNat a1.den) * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (a1.num * Int.ofNat a2.den) * (Int.ofNat b1.den * Int.ofNat b2.den)
        + (b1.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by
    rw [Int.add_mul]
    congr 1 <;> ac_rfl
  have rhs_eq :
      (a2.num * Int.ofNat b2.den + b2.num * Int.ofNat a2.den) * (Int.ofNat a1.den * Int.ofNat b1.den)
        = (a2.num * Int.ofNat a1.den) * (Int.ofNat b1.den * Int.ofNat b2.den)
        + (b2.num * Int.ofNat b1.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by
    rw [Int.add_mul]
    congr 1 <;> ac_rfl
  rw [lhs_eq, rhs_eq]
  exact hsum

theorem neg_le_neg {a b : QInt} (h : le a b) : le (neg b) (neg a) := by
  unfold le at h ⊢
  unfold neg
  simp only [Int.neg_mul]
  exact Int.neg_le_neg h

theorem sub_le_sub_left (p : QInt) {a b : QInt} (h : le a b) : le (sub p b) (sub p a) :=
  add_le_add (le_refl p) (neg_le_neg h)

theorem mul_le_mul_of_nonneg_left {c a b : QInt} (hc : 0 ≤ c.num) (hab : le a b) :
    le (mul c a) (mul c b) := by
  unfold le at hab ⊢
  unfold mul
  simp only [int_ofNat_mul]
  have hcd : (0 : Int) ≤ c.num * Int.ofNat c.den :=
    Int.mul_nonneg hc (int_ofNat_nonneg c.den)
  have hm := Int.mul_le_mul_of_nonneg_left hab hcd
  have lhs_eq :
      c.num * a.num * (Int.ofNat c.den * Int.ofNat b.den)
        = c.num * Int.ofNat c.den * (a.num * Int.ofNat b.den) := by ac_rfl
  have rhs_eq :
      c.num * b.num * (Int.ofNat c.den * Int.ofNat a.den)
        = c.num * Int.ofNat c.den * (b.num * Int.ofNat a.den) := by ac_rfl
  rw [lhs_eq, rhs_eq]
  exact hm

theorem le_max_left (a b : QInt) : le a (max a b) := by
  unfold max
  split
  · rename_i h; exact h
  · exact le_refl a

theorem le_max_right (a b : QInt) : le b (max a b) := by
  unfold max
  split
  · exact le_refl b
  · rename_i h
    unfold le
    omega

theorem max_le {a b c : QInt} (ha : le a c) (hb : le b c) : le (max a b) c := by
  unfold max
  split
  · exact hb
  · exact ha

theorem max_le_max {a1 a2 b1 b2 : QInt} (ha : le a1 a2) (hb : le b1 b2) :
    le (max a1 b1) (max a2 b2) :=
  max_le (le_trans ha (le_max_left a2 b2)) (le_trans hb (le_max_right a2 b2))

theorem le_add_of_nonneg_right (a d : QInt) (hd : 0 ≤ d.num) : le a (add a d) := by
  unfold le add
  simp only [int_ofNat_mul]
  have hdn : 0 ≤ d.num * Int.ofNat a.den * Int.ofNat a.den :=
    Int.mul_nonneg (Int.mul_nonneg hd (int_ofNat_nonneg a.den)) (int_ofNat_nonneg a.den)
  have h1 : a.num * (Int.ofNat a.den * Int.ofNat d.den)
          = a.num * Int.ofNat d.den * Int.ofNat a.den := by ac_rfl
  rw [Int.add_mul, h1]
  omega

/-- Exact integer powers of `r = u / v` for `0 < u, 0 < v`. -/
def zpow (u v : Nat) (hu : 0 < u) (hv : 0 < v) : Int → QInt
  | Int.ofNat n => ⟨Int.ofNat (u ^ n), v ^ n, Nat.pow_pos hv⟩
  | Int.negSucc n => ⟨Int.ofNat (v ^ (n + 1)), u ^ (n + 1), Nat.pow_pos hu⟩

theorem zpow_num_nonneg (u v : Nat) (hu : 0 < u) (hv : 0 < v) (k : Int) :
    0 ≤ (zpow u v hu hv k).num := by
  cases k with
  | ofNat n => exact int_ofNat_nonneg _
  | negSucc n => exact int_ofNat_nonneg _

end QInt

/-! ## 2. Supporting Lines & Coarse-Cell Contamination Soundness (Vol. I) -/

/-- Exact factor `1 / (1 - r) = v / (v - u)` for `r = u / v` with `0 < u < v`. -/
def invOneMinusR (u v : Nat) (huv : u < v) : QInt :=
  ⟨Int.ofNat v, v - u, Nat.sub_pos_of_lt huv⟩

theorem invOneMinusR_num_nonneg (u v : Nat) (huv : u < v) :
    0 ≤ (invOneMinusR u v huv).num :=
  QInt.int_ofNat_nonneg v

/-- Exact supporting line `p * L_k(q / p) = p * k + (p - r^{-k} * q) / (1 - r)`. -/
def cellLine (u v : Nat) (hu : 0 < u) (huv : u < v) (k : Int) (p q : QInt) : QInt :=
  let hv : 0 < v := Nat.lt_trans hu huv
  let rkInv := QInt.zpow u v hu hv (-k)
  QInt.add (QInt.mul p (QInt.ofInt k))
           (QInt.mul (invOneMinusR u v huv) (QInt.sub p (QInt.mul rkInv q)))

/-- Monotonicity (antitonicity) of every supporting line in the reverse mass `q`:
    adding nonnegative reverse-only mass can only decrease the line value. -/
theorem cellLine_antitone_in_q (u v : Nat) (hu : 0 < u) (huv : u < v)
    (k : Int) (p q1 q2 : QInt) (hq : QInt.le q1 q2) :
    QInt.le (cellLine u v hu huv k p q2) (cellLine u v hu huv k p q1) := by
  unfold cellLine
  have hv : 0 < v := Nat.lt_trans hu huv
  have hmul : QInt.le (QInt.mul (QInt.zpow u v hu hv (-k)) q1)
                      (QInt.mul (QInt.zpow u v hu hv (-k)) q2) :=
    QInt.mul_le_mul_of_nonneg_left (QInt.zpow_num_nonneg u v hu hv (-k)) hq
  have hsub : QInt.le (QInt.sub p (QInt.mul (QInt.zpow u v hu hv (-k)) q2))
                      (QInt.sub p (QInt.mul (QInt.zpow u v hu hv (-k)) q1)) :=
    QInt.sub_le_sub_left p hmul
  have hscale := QInt.mul_le_mul_of_nonneg_left (invOneMinusR_num_nonneg u v huv) hsub
  exact QInt.add_le_add (QInt.le_refl _) hscale

/-- Choice-free finite maximum envelope over a non-empty list of integer thresholds `k0 :: ks`. -/
def cellEnvAux (u v : Nat) (hu : 0 < u) (huv : u < v) (p q : QInt) (acc : QInt) :
    List Int → QInt
  | [] => acc
  | k :: ks => cellEnvAux u v hu huv p q (QInt.max acc (cellLine u v hu huv k p q)) ks

def cellEnv (u v : Nat) (hu : 0 < u) (huv : u < v) (k0 : Int) (ks : List Int) (p q : QInt) : QInt :=
  cellEnvAux u v hu huv p q (cellLine u v hu huv k0 p q) ks

theorem cellEnvAux_antitone (u v : Nat) (hu : 0 < u) (huv : u < v)
    (p q1 q2 : QInt) (hq : QInt.le q1 q2) (ks : List Int) :
    ∀ acc1 acc2, QInt.le acc2 acc1 →
      QInt.le (cellEnvAux u v hu huv p q2 acc2 ks) (cellEnvAux u v hu huv p q1 acc1 ks) := by
  induction ks with
  | nil =>
    intro acc1 acc2 hacc
    exact hacc
  | cons k ks ih =>
    intro acc1 acc2 hacc
    simp only [cellEnvAux]
    apply ih
    exact QInt.max_le_max hacc (cellLine_antitone_in_q u v hu huv k p q1 q2 hq)

/-- Every single-cell coarse envelope is antitone in reverse mass `q`. -/
theorem cellEnv_antitone_in_q (u v : Nat) (hu : 0 < u) (huv : u < v)
    (k0 : Int) (ks : List Int) (p q1 q2 : QInt) (hq : QInt.le q1 q2) :
    QInt.le (cellEnv u v hu huv k0 ks p q2) (cellEnv u v hu huv k0 ks p q1) :=
  cellEnvAux_antitone u v hu huv p q1 q2 hq ks _ _
    (cellLine_antitone_in_q u v hu huv k0 p q1 q2 hq)

/-- A coarse-grained cell with forward mass `p`, matched reverse mass `qMatched`,
    and nonnegative reverse-only contamination `qUnmatched`. -/
structure CoarseCell where
  p : QInt
  qMatched : QInt
  qUnmatched : QInt
  hUnmatched : 0 ≤ qUnmatched.num

/-- Sum of coarse-cell envelope lower bounds across a finite partition (matched only). -/
def matchedTotalEnv (u v : Nat) (hu : 0 < u) (huv : u < v) (k0 : Int) (ks : List Int) :
    List CoarseCell → QInt
  | [] => QInt.zero
  | c :: cs =>
    QInt.add (cellEnv u v hu huv k0 ks c.p c.qMatched)
             (matchedTotalEnv u v hu huv k0 ks cs)

/-- Sum of coarse-cell envelope lower bounds when reverse-only mass contaminates observed totals. -/
def contaminatedTotalEnv (u v : Nat) (hu : 0 < u) (huv : u < v) (k0 : Int) (ks : List Int) :
    List CoarseCell → QInt
  | [] => QInt.zero
  | c :: cs =>
    QInt.add (cellEnv u v hu huv k0 ks c.p (QInt.add c.qMatched c.qUnmatched))
             (contaminatedTotalEnv u v hu huv k0 ks cs)

/-- MAIN THEOREM 1 (Vol. I Reverse-Only Mass Contamination Soundness):
    Mixing arbitrary nonnegative reverse-only mass `qUnmatched >= 0` into any cells of
    an observed coarse histogram NEVER overestimates the true matched coarse-cell
    work lower bound (it can only conservatively weaken it). -/
theorem coarse_contamination_soundness (u v : Nat) (hu : 0 < u) (huv : u < v)
    (k0 : Int) (ks : List Int) (cells : List CoarseCell) :
    QInt.le (contaminatedTotalEnv u v hu huv k0 ks cells)
            (matchedTotalEnv u v hu huv k0 ks cells) := by
  induction cells with
  | nil => exact QInt.le_refl QInt.zero
  | cons c cs ih =>
    simp only [contaminatedTotalEnv, matchedTotalEnv]
    have hq : QInt.le c.qMatched (QInt.add c.qMatched c.qUnmatched) :=
      QInt.le_add_of_nonneg_right c.qMatched c.qUnmatched c.hUnmatched
    have hcell := cellEnv_antitone_in_q u v hu huv k0 ks c.p c.qMatched (QInt.add c.qMatched c.qUnmatched) hq
    exact QInt.add_le_add hcell ih

/-! ## 3. Exact Integer-Work Supporting-Line Soundness -/

/-- Cleared-denominator geometric-sum bound (positive exponent `n`):
    For `0 < u < v` and any `n : Nat`, `v^n - u^n ≤ n * (v - u) * v^n`?
    Even sharper (exact): `v^n - u^n ≤ n * (v - u) * v^(n - 1)`, hence
    `v * (v^n - u^n) ≤ n * (v - u) * v^n`! -/
theorem geom_bound_pos (u v : Nat) (huv : u < v) :
    ∀ n : Nat, v * (v ^ n - u ^ n) ≤ n * (v - u) * v ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : u ≤ v := Nat.le_of_lt huv
    have hpow : u ^ n ≤ v ^ n := Nat.pow_le_pow_left hle n
    -- v^(n+1) - u^(n+1) = v * (v^n - u^n) + (v - u) * u^n
    have hstep : v ^ (n + 1) - u ^ (n + 1) = v * (v ^ n - u ^ n) + (v - u) * u ^ n := by
      have hu1 : u ^ (n + 1) = u * u ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      have hv1 : v ^ (n + 1) = v * v ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsub1 : v * v ^ n = v * (v ^ n - u ^ n) + v * u ^ n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hpow]
      have hsub2 : v * u ^ n = (v - u) * u ^ n + u * u ^ n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle]
      rw [hv1, hu1, hsub1, hsub2]
      omega
    have h1 : v * (v * (v ^ n - u ^ n)) ≤ v * (n * (v - u) * v ^ n) :=
      Nat.mul_le_mul_left v ih
    have h2 : v * ((v - u) * u ^ n) ≤ v * ((v - u) * v ^ n) :=
      Nat.mul_le_mul_left v (Nat.mul_le_mul_left (v - u) hpow)
    have hsum := Nat.add_le_add h1 h2
    rw [hstep, Nat.mul_add]
    have hrhs : v * (n * (v - u) * v ^ n) + v * ((v - u) * v ^ n)
              = (n + 1) * (v - u) * v ^ (n + 1) := by
      have p1 : v * (n * (v - u) * v ^ n) = n * (v - u) * (v ^ n * v) := by ac_rfl
      have p2 : v * ((v - u) * v ^ n) = (v - u) * (v ^ n * v) := by ac_rfl
      rw [p1, p2, Nat.pow_succ]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    rw [← hrhs]
    exact hsum

/-- Cleared-denominator geometric-sum bound (negative exponent `-m`):
    For `0 < u < v` and any `m : Nat`, `m * (v - u) * u^m ≤ v * (v^m - u^m)`! -/
theorem geom_bound_neg (u v : Nat) (huv : u < v) :
    ∀ m : Nat, m * (v - u) * u ^ m ≤ v * (v ^ m - u ^ m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hle : u ≤ v := Nat.le_of_lt huv
    have hpow : u ^ m ≤ v ^ m := Nat.pow_le_pow_left hle m
    have hstep : v ^ (m + 1) - u ^ (m + 1) = v * (v ^ m - u ^ m) + (v - u) * u ^ m := by
      have hu1 : u ^ (m + 1) = u * u ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hv1 : v ^ (m + 1) = v * v ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsub1 : v * v ^ m = v * (v ^ m - u ^ m) + v * u ^ m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hpow]
      have hsub2 : v * u ^ m = (v - u) * u ^ m + u * u ^ m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle]
      rw [hv1, hu1, hsub1, hsub2]
      omega
    -- u * (m*(v-u)*u^m) <= v * (m*(v-u)*u^m) <= v * (v*(v^m - u^m))
    have h1 : m * (v - u) * u ^ (m + 1) ≤ v * (v * (v ^ m - u ^ m)) := by
      have hu_le : m * (v - u) * (u ^ m * u) ≤ (m * (v - u) * u ^ m) * v := by
        rw [← Nat.mul_assoc (m * (v - u)) (u ^ m) u]
        exact Nat.mul_le_mul_left _ hle
      have hv_le : (m * (v - u) * u ^ m) * v ≤ (v * (v ^ m - u ^ m)) * v :=
        Nat.mul_le_mul_right v ih
      have e1 : (v * (v ^ m - u ^ m)) * v = v * (v * (v ^ m - u ^ m)) := by ac_rfl
      rw [Nat.pow_succ]
      exact Nat.le_trans hu_le (e1 ▸ hv_le)
    -- (v - u) * u^(m+1) <= v * ((v - u) * u^m) since u <= v
    have h2 : (v - u) * u ^ (m + 1) ≤ v * ((v - u) * u ^ m) := by
      rw [Nat.pow_succ]
      have e1 : (v - u) * (u ^ m * u) = ((v - u) * u ^ m) * u := by ac_rfl
      have e2 : v * ((v - u) * u ^ m) = ((v - u) * u ^ m) * v := by ac_rfl
      rw [e1, e2]
      exact Nat.mul_le_mul_left _ hle
    have hlhs : (m + 1) * (v - u) * u ^ (m + 1)
              = m * (v - u) * u ^ (m + 1) + (v - u) * u ^ (m + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    rw [hlhs, hstep, Nat.mul_add]
    exact Nat.add_le_add h1 h2

/-- MAIN THEOREM 2 (Supporting-Line Soundness `L_k(r^z) <= z` in cleared-denominator form,
    For `r = u/v` (`0 < u < v`) and ANY shift `d = z - k : Int`,
    `(1 - r^d) / (1 - r) <= d`, equivalently `L_k(r^z) <= z`. -/
theorem supporting_line_shift_le_int (u v : Nat) (hu : 0 < u) (huv : u < v) (d : Int) :
    let hv : 0 < v := Nat.lt_trans hu huv
    QInt.le (QInt.mul (invOneMinusR u v huv) (QInt.sub QInt.one (QInt.zpow u v hu hv d)))
            (QInt.ofInt d) := by
  intro hv
  cases d with
  | ofNat n =>
    unfold QInt.le QInt.mul QInt.sub QInt.add QInt.neg QInt.one QInt.ofNat QInt.ofInt
           invOneMinusR
    dsimp only [QInt.zpow]
    simp only [Nat.one_mul, QInt.int_ofNat_mul, QInt.int_ofNat_one, Int.mul_one, Int.one_mul]
    have hle : u ^ n ≤ v ^ n := Nat.pow_le_pow_left (Nat.le_of_lt huv) n
    have hg := geom_bound_pos u v huv n
    have hdiff : Int.ofNat (v ^ n) + -Int.ofNat (u ^ n) = Int.ofNat (v ^ n - u ^ n) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hdiff]
    have hcast : Int.ofNat (v * (v ^ n - u ^ n)) ≤ Int.ofNat (n * (v - u) * v ^ n) :=
      Int.ofNat_le.mpr hg
    simp only [QInt.int_ofNat_mul] at hcast
    have hrhs : Int.ofNat n * (Int.ofNat (v - u) * Int.ofNat (v ^ n))
              = Int.ofNat n * Int.ofNat (v - u) * Int.ofNat (v ^ n) := by ac_rfl
    rw [hrhs]
    exact hcast
  | negSucc m =>
    unfold QInt.le QInt.mul QInt.sub QInt.add QInt.neg QInt.one QInt.ofNat QInt.ofInt
           invOneMinusR
    dsimp only [QInt.zpow]
    simp only [Nat.one_mul, QInt.int_ofNat_mul, QInt.int_ofNat_one, Int.mul_one, Int.one_mul]
    have hle : u ^ (m + 1) ≤ v ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_of_lt huv) (m + 1)
    have hg := geom_bound_neg u v huv (m + 1)
    have hdiff : Int.ofNat (u ^ (m + 1)) + -Int.ofNat (v ^ (m + 1))
               = -Int.ofNat (v ^ (m + 1) - u ^ (m + 1)) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hneg : Int.negSucc m = -Int.ofNat (m + 1) := rfl
    rw [hdiff, hneg, Int.mul_neg, Int.neg_mul]
    apply Int.neg_le_neg
    have hcast : Int.ofNat ((m + 1) * (v - u) * u ^ (m + 1))
               ≤ Int.ofNat (v * (v ^ (m + 1) - u ^ (m + 1))) :=
      Int.ofNat_le.mpr hg
    simp only [QInt.int_ofNat_mul] at hcast
    have hlhs : Int.ofNat (m + 1) * (Int.ofNat (v - u) * Int.ofNat (u ^ (m + 1)))
              = Int.ofNat (m + 1) * Int.ofNat (v - u) * Int.ofNat (u ^ (m + 1)) := by ac_rfl
    rw [hlhs]
    exact hcast

/-- Exact equality at `d = 0` (`z = k`) and `d = 1` (`z = k + 1`):
    supporting line touches the lattice points at both endpoints of `[k, k+1]`. -/
theorem supporting_line_exact_zero (u v : Nat) (hu : 0 < u) (huv : u < v) :
    let hv : 0 < v := Nat.lt_trans hu huv
    QInt.eq (QInt.mul (invOneMinusR u v huv) (QInt.sub QInt.one (QInt.zpow u v hu hv 0)))
            (QInt.ofInt 0) := by
  intro hv
  unfold QInt.eq QInt.mul QInt.sub QInt.add QInt.neg QInt.one QInt.ofNat QInt.ofInt
         invOneMinusR
  rw [← QInt.int_ofNat_zero]
  dsimp only [QInt.zpow]
  simp

theorem supporting_line_exact_one (u v : Nat) (hu : 0 < u) (huv : u < v) :
    let hv : 0 < v := Nat.lt_trans hu huv
    QInt.eq (QInt.mul (invOneMinusR u v huv) (QInt.sub QInt.one (QInt.zpow u v hu hv 1)))
            (QInt.ofInt 1) := by
  intro hv
  unfold QInt.eq QInt.mul QInt.sub QInt.add QInt.neg QInt.one QInt.ofNat QInt.ofInt
         invOneMinusR
  rw [← QInt.int_ofNat_one]
  dsimp only [QInt.zpow]
  simp only [Nat.pow_one, Nat.one_mul, QInt.int_ofNat_mul, QInt.int_ofNat_one, Int.mul_one, Int.one_mul]
  have hle : u ≤ v := Nat.le_of_lt huv
  have hdiff : Int.ofNat v + -Int.ofNat u = Int.ofNat (v - u) := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [hdiff]
  ac_rfl

/-! ## 4. Extreme-Pairing Exchange Inequalities -/

theorem expand_shift_pair (s x y : Nat) :
    (s + x) * (s + y) = s * (s + (y + x)) + x * y := by
  calc
    (s + x) * (s + y)
        = s * s + s * y + (x * s + x * y) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    _ = s * s + (s * y + s * x) + x * y := by
            rw [Nat.mul_comm x s]; ac_rfl
    _ = s * (s + (y + x)) + x * y := by
            rw [Nat.mul_add, Nat.mul_add]

/-- For ordered natural numbers `a ≤ b ≤ c ≤ d`, pairing extremes `(a, d)` with `(b, c)`
    maximizes the product of pair sums over `(a, c)` with `(b, d)`. -/
theorem extreme_pairing_exchange_cross (a b c d : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (a + c) * (b + d) ≤ (a + d) * (b + c) := by
  have hd : d = c + (d - c) := (Nat.add_sub_of_le hcd).symm
  have hb : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  have h1 : a + d = (a + c) + (d - c) := by omega
  have h2 : b + c = (a + c) + (b - a) := by omega
  have h3 : b + d = (a + c) + ((b - a) + (d - c)) := by omega
  rw [h1, h2, h3, expand_shift_pair]
  exact Nat.le_add_right _ _

/-- For ordered natural numbers `a ≤ b ≤ c ≤ d`, pairing extremes `(a, d)` with `(b, c)`
    also dominates adjacent pairing `(a, b)` with `(c, d)`. -/
theorem extreme_pairing_exchange_adj (a b c d : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (a + b) * (c + d) ≤ (a + d) * (b + c) := by
  have hbd : b ≤ d := Nat.le_trans hbc hcd
  have hac : a ≤ c := Nat.le_trans hab hbc
  have h1 : a + d = (a + b) + (d - b) := by omega
  have h2 : b + c = (a + b) + (c - a) := by omega
  have h3 : c + d = (a + b) + ((c - a) + (d - b)) := by omega
  rw [h1, h2, h3, expand_shift_pair]
  exact Nat.le_add_right _ _

/-- Single-step cleared-denominator pair squeeze for `x, y : Nat`:
    `4 * (x * y) ≤ (x + y) * (x + y)` when `x ≤ y`. -/
theorem pair_am_gm_nat (x y : Nat) (hxy : x ≤ y) :
    4 * (x * y) ≤ (x + y) * (x + y) := by
  let z := y - x
  have hy : y = x + z := by omega
  rw [hy]
  have hsq : (x + (x + z)) * (x + (x + z)) = 4 * (x * (x + z)) + z * z := by
    have h1 : x + (x + z) = (x + x) + z := (Nat.add_assoc x x z).symm
    rw [h1, expand_shift_pair]
    have h2 : (x + x) * ((x + x) + (z + z)) = 4 * (x * (x + z)) := by
      have p1 : x + x = 2 * x := by omega
      have p2 : 2 * x + (z + z) = 2 * (x + z) := by omega
      rw [p1, p2]
      calc
        (2 * x) * (2 * (x + z)) = (2 * 2) * (x * (x + z)) := by ac_rfl
        _ = 4 * (x * (x + z)) := rfl
    rw [h2]
  rw [hsq]
  exact Nat.le_add_right _ _

#print axioms QInt.int_ofNat_pos
#print axioms QInt.int_ofNat_nonneg
#print axioms QInt.int_ofNat_mul
#print axioms QInt.int_ofNat_zero
#print axioms QInt.int_ofNat_one
#print axioms QInt.le_refl
#print axioms QInt.eq_refl
#print axioms QInt.le_of_eq
#print axioms QInt.int_le_of_mul_le_mul_right
#print axioms QInt.le_trans
#print axioms QInt.add_le_add
#print axioms QInt.neg_le_neg
#print axioms QInt.sub_le_sub_left
#print axioms QInt.mul_le_mul_of_nonneg_left
#print axioms QInt.le_max_left
#print axioms QInt.le_max_right
#print axioms QInt.max_le
#print axioms QInt.max_le_max
#print axioms QInt.le_add_of_nonneg_right
#print axioms QInt.zpow_num_nonneg
#print axioms invOneMinusR_num_nonneg
#print axioms cellLine_antitone_in_q
#print axioms cellEnvAux_antitone
#print axioms cellEnv_antitone_in_q
#print axioms coarse_contamination_soundness
#print axioms geom_bound_pos
#print axioms geom_bound_neg
#print axioms supporting_line_shift_le_int
#print axioms supporting_line_exact_zero
#print axioms supporting_line_exact_one
#print axioms expand_shift_pair
#print axioms extreme_pairing_exchange_cross
#print axioms extreme_pairing_exchange_adj
#print axioms pair_am_gm_nat

end Vol1CoarseContamination
