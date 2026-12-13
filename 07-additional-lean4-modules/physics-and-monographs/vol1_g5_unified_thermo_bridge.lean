import Init
-- SPDX-License-Identifier: Apache-2.0
-- Unified Standalone Init-only Lean 4.34.1 Thermodynamics Bridge
-- (combining `G5_Thermo_Bridge_InitOnly.lean` and `vol1_coarse_contamination.lean`).
--
-- Verification profile: Pure Lean 4.34.1 `Init` only (no Mathlib, no Classical.choice,
-- no Real, no sorry, no axiom, no native_decide).
--
-- Prior-art attribution:
--   * Classical relative entropy / Second Law / stochastic thermodynamics:
--       Kullback & Leibler (1951), Ann. Math. Stat. 22, 79-86;
--       Schnakenberg (1976), Rev. Mod. Phys. 48, 571-585;
--       Spohn (1978), J. Math. Phys. 19, 1227-1230;
--       Jarzynski (1997), Phys. Rev. Lett. 78, 2690-2693;
--       Crooks (1999), Phys. Rev. E 60, 2721-2726;
--       Kawai, Parrondo & Van den Broeck (2007), Phys. Rev. Lett. 98, 080602;
--       Esposito (2012), Phys. Rev. E 85, 041125.
--   * Absolute irreversibility / unmatched reverse-trajectory mass R <= 1:
--       Y. Murashita, K. Funo & M. Ueda (2014), Phys. Rev. E 90, 042110.
--   Our contribution is strictly: choice-free / real-free / 0-Mathlib Init-only Lean 4
--   formalization, constructive optimal dispersion certificates, and exact finite rational
--   integer-work coarse-cell contamination & supporting-line bounds.

namespace Vol1G5UnifiedThermoBridge


/-! ## Section 0: Self-Contained Core Primitives -/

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
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listProd_append (xs ys : List Nat) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]

theorem listSum_replicate (k m : Nat) : listSum (List.replicate k m) = k * m := by
  induction k with
  | zero => simp [List.replicate, listSum]
  | succ k ih => simp [List.replicate, listSum, ih, Nat.succ_mul, Nat.add_comm]

theorem listProd_replicate (k m : Nat) : listProd (List.replicate k m) = m ^ k := by
  induction k with
  | zero => simp [List.replicate, listProd]
  | succ k ih => simp [List.replicate, listProd, ih, Nat.pow_succ, Nat.mul_comm]

theorem listSum_perm {xs ys : List Nat} (h : xs.Perm ys) : listSum xs = listSum ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [listSum, ih]
  | swap x y l => simp only [listSum, Nat.add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem listProd_perm {xs ys : List Nat} (h : xs.Perm ys) : listProd xs = listProd ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [listProd, ih]
  | swap x y l => simp only [listProd, Nat.mul_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem listProd_pos {xs : List Nat} (h : ∀ x ∈ xs, 0 < x) : 0 < listProd xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    exact Nat.mul_pos (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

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

def zpow (u v : Nat) (hu : 0 < u) (hv : 0 < v) : Int → QNN
  | Int.ofNat n => ⟨u ^ n, v ^ n, Nat.pow_pos hv⟩
  | Int.negSucc n => ⟨v ^ (n + 1), u ^ (n + 1), Nat.pow_pos hu⟩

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

theorem mul_congr {a1 a2 b1 b2 : QNN} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (mul a1 b1) (mul a2 b2) := by
  simp only [eq, mul] at ha hb ⊢
  calc
    a1.num * b1.num * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.num * b2.den) := by ac_rfl
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (a1.den * b1.den) := by ac_rfl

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

theorem pow_le_pow {a b : QNN} (h : le a b) (n : Nat) : le (pow a n) (pow b n) := by
  unfold le
  rw [(pow_num_den a n).1, (pow_num_den b n).2, (pow_num_den b n).1, (pow_num_den a n).2]
  have t := Nat.pow_le_pow_left (show a.num * b.den ≤ b.num * a.den from h) n
  rw [Nat.mul_pow, Nat.mul_pow] at t
  exact t

theorem zpow_num_pos (u v : Nat) (hu : 0 < u) (hv : 0 < v) (z : Int) :
    0 < (zpow u v hu hv z).num := by
  cases z with
  | ofNat n => exact Nat.pow_pos hu
  | negSucc n => exact Nat.pow_pos hv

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

theorem int_le_of_zpow_le {u v : Nat} (hu : 0 < u) (hv : 0 < v) (huv : u < v)
    {a b : Int} (h : le (zpow u v hu hv a) (zpow u v hu hv b)) : b ≤ a := by
  rcases Int.lt_trichotomy a b with hlt | heq | hgt
  · have hpos_diff : ∃ d : Nat, b = a + Int.ofNat (d + 1) := by
      refine ⟨Int.toNat (b - a - 1), ?_⟩
      simp only [Int.ofNat_eq_natCast]
      omega
    rcases hpos_diff with ⟨d, hEq⟩
    rw [hEq] at h
    have hadd := zpow_add u v hu hv a (Int.ofNat (d + 1))
    have hle1 : le (zpow u v hu hv a) (mul (zpow u v hu hv a) (zpow u v hu hv (Int.ofNat (d + 1)))) :=
      le_trans h (le_of_eq hadd)
    have hnum_pos : 0 < (zpow u v hu hv a).num := zpow_num_pos u v hu hv a
    have hden_pos : 0 < (zpow u v hu hv a).den := (zpow u v hu hv a).hden
    have hlt_pow : u ^ (d + 1) < v ^ (d + 1) := Nat.pow_lt_pow_left huv (Nat.succ_ne_zero d)
    have hstrict_mul :
        (zpow u v hu hv a).num * u ^ (d + 1) * (zpow u v hu hv a).den
          < (zpow u v hu hv a).num * ((zpow u v hu hv a).den * v ^ (d + 1)) := by
      have hp := Nat.mul_pos hnum_pos hden_pos
      have h1 := Nat.mul_lt_mul_of_pos_left hlt_pow hp
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    have hle2 :
        (zpow u v hu hv a).num * ((zpow u v hu hv a).den * v ^ (d + 1))
          ≤ (zpow u v hu hv a).num * u ^ (d + 1) * (zpow u v hu hv a).den := hle1
    omega
  · omega
  · omega

end QNN

/-! ## Section 1: Exact Integer AM-GM and Scaled Weighted Tables -/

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
    rw [hC2, hA2, hcomm]; omega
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
    rw [hC2, hA2, hcomm]; omega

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
          = (m + 1) * C * A ^ (m + 1) + C * A ^ (m + 1) := by rw [Nat.succ_mul, Nat.add_mul]
      _ ≤ (C ^ (m + 1) * A + m * A ^ (m + 2)) + C * A ^ (m + 1) := Nat.add_le_add_right h1 _
      _ = (C ^ (m + 1) * A + C * A ^ (m + 1)) + m * A ^ (m + 2) := by omega
      _ ≤ (C ^ (m + 2) + A ^ (m + 2)) + m * A ^ (m + 2) := Nat.add_le_add_right h2 _
      _ = C ^ (m + 2) + (m + 1) * A ^ (m + 2) := by rw [Nat.succ_mul, Nat.add_comm (m * _)]; omega

theorem am_gm_step_nat (n S y : Nat) (hn : 0 < n) :
    (n + 1) ^ (n + 1) * y * S ^ n ≤ n ^ n * (S + y) ^ (n + 1) := by
  have hy := young_nat ((n + 1) * S) (n * (S + y)) n
  have hLHS :
      (n + 1) * (n * (S + y)) * ((n + 1) * S) ^ n
        = n * ((n + 1) ^ (n + 1) * y * S ^ n) + n * ((n + 1) * S) ^ (n + 1) := by
    calc
      (n + 1) * (n * (S + y)) * ((n + 1) * S) ^ n
          = n * ((n + 1) * (S + y) * ((n + 1) ^ n * S ^ n)) := by rw [Nat.mul_pow]; ac_rfl
      _ = n * ((n + 1) * S * ((n + 1) ^ n * S ^ n)
               + (n + 1) * y * ((n + 1) ^ n * S ^ n)) := by rw [Nat.mul_add, Nat.add_mul]
      _ = n * ((n + 1) * y * ((n + 1) ^ n * S ^ n))
          + n * ((n + 1) * S * ((n + 1) ^ n * S ^ n)) := by rw [Nat.mul_add, Nat.add_comm]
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

theorem repeatExpand_prod : ∀ ps : List (Nat × Nat),
    listProd (repeatExpand ps) = weightedProd ps
  | [] => rfl
  | (w, v) :: rest => by
    simp [repeatExpand, weightedProd, listProd_append, listProd_replicate,
          repeatExpand_prod rest]

theorem repeatExpand_mem_pos : ∀ (ps : List (Nat × Nat)),
    (∀ p ∈ ps, 0 < p.2) → ∀ x ∈ repeatExpand ps, 0 < x
  | [], _, _, h => by cases h
  | (w, v) :: rest, hpos, x, hx => by
    simp only [repeatExpand, List.mem_append] at hx
    cases hx with
    | inl hrep =>
      have heq := List.eq_of_mem_replicate hrep
      rw [heq]
      exact hpos (w, v) (List.Mem.head _)
    | inr htail =>
      exact repeatExpand_mem_pos rest (fun p hp => hpos p (List.Mem.tail _ hp)) x htail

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

theorem den_dvd_qnnDenProd : ∀ (ps : List (Nat × QNN)) (p : Nat × QNN),
    p ∈ ps → p.2.den ∣ qnnDenProd ps
  | [], _, h => by cases h
  | (w, q) :: rest, p, h => by
    simp only [qnnDenProd]
    cases h with
    | head => exact Nat.dvd_mul_right q.den (qnnDenProd rest)
    | tail _ h' => exact Nat.dvd_trans (den_dvd_qnnDenProd rest p h') (Nat.dvd_mul_left _ _)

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

theorem div_pos_of_dvd {a b : Nat} (hb : 0 < b) (hdvd : a ∣ b) : 0 < b / a := by
  apply Nat.pos_of_ne_zero
  intro h0
  have hmul : (b / a) * a = b := Nat.div_mul_cancel hdvd
  rw [h0, Nat.zero_mul] at hmul
  omega

theorem scaleByDen_mem_pos (M : Nat) (hM : 0 < M) :
    ∀ (ps : List (Nat × QNN)),
      (∀ p ∈ ps, 0 < p.2.num) →
      (∀ p ∈ ps, p.2.den ∣ M) →
      ∀ r ∈ scaleByDen M ps, 0 < r.2
  | [], _, _, _, hr => by cases hr
  | (w, q) :: rest, hnum, hdvd, r, hr => by
    simp only [scaleByDen, List.mem_cons] at hr
    cases hr with
    | inl heq =>
      rw [heq]
      exact Nat.mul_pos (hnum (w, q) (List.Mem.head _))
        (div_pos_of_dvd hM (hdvd (w, q) (List.Mem.head _)))
    | inr htail =>
      exact scaleByDen_mem_pos M hM rest
        (fun p hp => hnum p (List.Mem.tail _ hp))
        (fun p hp => hdvd p (List.Mem.tail _ hp))
        r htail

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
      simp only [QNN.eq, QNN.add, Nat.add_mul]; ac_rfl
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

/-! ## Section 2: PartialProtocol Interface -/

abbrev PathRow (I : Type) := I × Nat × Int

def expTable (u v : Nat) (hu : 0 < u) (hv : 0 < v) (ps : List (Nat × Int)) :
    List (Nat × QNN) :=
  ps.map (fun p => (p.1, QNN.zpow u v hu hv p.2))

structure PartialProtocol (I : Type) where
  u : Nat
  v : Nat
  hu : 0 < u
  hv : 0 < v
  cold : u < v
  D : Nat
  C : Nat
  hD : 0 < D
  hC : 0 < C
  rows : List (PathRow I)
  rev : List I
  leftover : List I
  mass : I → Nat
  distinct : rev.Nodup
  matchList : (rows.map Prod.fst ++ leftover).Perm rev
  positive : ∀ p, p ∈ rows → 0 < p.2.1
  normF : qnnWeightTotal (expTable u v hu hv (rows.map Prod.snd)) = D
  normR : listSum (rev.map mass) = C
  micro : ∀ p, p ∈ rows →
    QNN.eq (QNN.mul (QNN.ofNat p.2.1) (QNN.zpow u v hu hv p.2.2))
      ⟨D * mass p.1, C, hC⟩

variable {I : Type}

def kept (P : PartialProtocol I) : Nat := listSum ((P.rows.map Prod.fst).map P.mass)
def ratio (P : PartialProtocol I) : QNN := ⟨kept P, P.C, P.hC⟩
def excess (P : PartialProtocol I) : Int := intWeightedSum (P.rows.map Prod.snd)

def protoExpTable (P : PartialProtocol I) : List (Nat × QNN) :=
  expTable P.u P.v P.hu P.hv (P.rows.map Prod.snd)

theorem sum_paired (P : PartialProtocol I) (xs : List (PathRow I))
    (inside : ∀ p, p ∈ xs → p ∈ P.rows) :
    QNN.eq (qnnWeightedSum (expTable P.u P.v P.hu P.hv (xs.map Prod.snd)))
      ⟨P.D * listSum ((xs.map Prod.fst).map P.mass), P.C, P.hC⟩ := by
  induction xs with
  | nil => simp [expTable, qnnWeightedSum, listSum, QNN.eq, QNN.zero, QNN.ofNat]
  | cons x xs ih =>
    have head := P.micro x (inside x List.mem_cons_self)
    have tail := ih (fun p h => inside p (List.mem_cons_of_mem _ h))
    simp only [expTable, List.map, qnnWeightedSum, listSum]
    refine QNN.eq_trans (QNN.add_congr head tail) ?_
    simp only [QNN.eq, QNN.add, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]

theorem normalized_sum (P : PartialProtocol I) :
    QNN.eq (qnnWeightedSum (protoExpTable P))
      (QNN.mul (QNN.ofNat P.D) (ratio P)) := by
  apply QNN.eq_trans (sum_paired P P.rows (fun _ h => h))
  simp only [QNN.eq, QNN.mul, QNN.ofNat, ratio, kept, Nat.one_mul]

theorem protoExpTable_num_pos (P : PartialProtocol I) :
    ∀ q ∈ protoExpTable P, 0 < q.2.num := by
  intro q hq
  simp only [protoExpTable, expTable, List.mem_map] at hq
  rcases hq with ⟨r, _, rfl⟩
  exact QNN.zpow_num_pos P.u P.v P.hu P.hv r.2

/-! ## Section 3: Pair-List Algebra, Flattening, and First-Class PairingCert -/

def pairNumer : List (Nat × Nat) → Nat
  | [] => 1
  | (x, y) :: ps => (4 * (x * y)) * pairNumer ps

def pairDenom : List (Nat × Nat) → Nat
  | [] => 1
  | (x, y) :: ps => (x + y) ^ 2 * pairDenom ps

def pairSums (ps : List (Nat × Nat)) : List Nat := ps.map (fun p => p.1 + p.2)

def flattenPairs : List (Nat × Nat) → List Nat
  | [] => []
  | (x, y) :: ps => x :: y :: flattenPairs ps

theorem flattenPairs_length (ps : List (Nat × Nat)) :
    (flattenPairs ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    simp [flattenPairs, ih]
    omega

theorem listSum_pairSums_eq_flatten (ps : List (Nat × Nat)) :
    listSum (pairSums ps) = listSum (flattenPairs ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    change x + y + listSum (pairSums ps) = x + (y + listSum (flattenPairs ps))
    rw [ih, Nat.add_assoc]

theorem pairNumer_eq_pow4_flatten (ps : List (Nat × Nat)) :
    pairNumer ps = 4 ^ ps.length * listProd (flattenPairs ps) := by
  induction ps with
  | nil => simp [pairNumer, flattenPairs, listProd]
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    simp only [pairNumer, flattenPairs, listProd, List.length_cons, Nat.pow_succ, ih]
    ac_rfl

theorem pairDenom_pos_of_flatten_pos (ps : List (Nat × Nat))
    (hpos : ∀ z ∈ flattenPairs ps, 0 < z) : 0 < pairDenom ps := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    have hx : 0 < x := hpos x (List.Mem.head _)
    have hxy : 0 < x + y := by omega
    have htail : 0 < pairDenom ps :=
      ih (fun z hz => hpos z (List.Mem.tail _ (List.Mem.tail _ hz)))
    exact Nat.mul_pos (Nat.pow_pos hxy) htail

theorem square_gap (x y : Nat) (ord : x ≤ y) :
    4 * (x * y) + (y - x) ^ 2 = (x + y) ^ 2 := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le ord
  rw [Nat.add_sub_cancel_left]
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_comm z x]
  omega

theorem pair_squeeze (ps : List (Nat × Nat)) : pairNumer ps ≤ pairDenom ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    rw [pairNumer, pairDenom]
    apply Nat.mul_le_mul _ ih
    cases Nat.le_total x y with
    | inl h => have eq := square_gap x y h; omega
    | inr h =>
      rw [Nat.mul_comm x y, Nat.add_comm x y]
      have eq := square_gap y x h
      omega

theorem pair_strict_mem (ps : List (Nat × Nat)) (hden : 0 < pairDenom ps)
    (hne : ∃ p ∈ ps, p.1 ≠ p.2) : pairNumer ps < pairDenom ps := by
  induction ps with
  | nil =>
    rcases hne with ⟨p, hp, _⟩
    cases hp
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    have htail_pos : 0 < pairDenom ps := by
      rw [pairDenom] at hden
      exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hden; omega)
    have hxy_pos : 0 < (x + y) ^ 2 := by
      rw [pairDenom] at hden
      exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hden; omega)
    rcases hne with ⟨q, hq, hqne⟩
    simp only [List.mem_cons] at hq
    cases hq with
    | inl heq =>
      subst heq
      have hlt : 4 * (x * y) < (x + y) ^ 2 := by
        cases Nat.lt_or_gt_of_ne hqne with
        | inl h =>
          have eq := square_gap x y (Nat.le_of_lt h)
          have pos : 0 < (y - x) ^ 2 := Nat.pow_pos (Nat.sub_pos_of_lt h)
          omega
        | inr h =>
          rw [Nat.mul_comm x y, Nat.add_comm x y]
          have eq := square_gap y x (Nat.le_of_lt h)
          have pos : 0 < (x - y) ^ 2 := Nat.pow_pos (Nat.sub_pos_of_lt h)
          omega
      rw [pairNumer, pairDenom]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (pair_squeeze ps))
        (Nat.mul_lt_mul_of_pos_right hlt htail_pos)
    | inr hmem =>
      have htail_lt : pairNumer ps < pairDenom ps := ih htail_pos ⟨q, hmem, hqne⟩
      have hxy_le : 4 * (x * y) ≤ (x + y) ^ 2 := by
        cases Nat.le_total x y with
        | inl h => have eq := square_gap x y h; omega
        | inr h =>
          rw [Nat.mul_comm x y, Nat.add_comm x y]
          have eq := square_gap y x h; omega
      rw [pairNumer, pairDenom]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hxy_le)
        (Nat.mul_lt_mul_of_pos_left htail_lt hxy_pos)

theorem pair_denom_prod (ps : List (Nat × Nat)) :
    pairDenom ps = (listProd (pairSums ps)) ^ 2 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    rw [pairDenom, ih]
    simp only [pairSums, List.map, listProd, Nat.mul_pow]

theorem pair_bound (ps : List (Nat × Nat)) :
    (ps.length ^ ps.length) ^ 2 * pairDenom ps ≤
      (listSum (pairSums ps) ^ ps.length) ^ 2 := by
  have am := am_gm_nat (pairSums ps)
  rw [show (pairSums ps).length = ps.length from List.length_map _] at am
  rw [pair_denom_prod, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left am 2

/-! ## Section 4: Bridging `PartialProtocol P` to `PairingCert P` (Exact Scale Identities & Eq. (1)) -/

/-- Scaled integer heights `L * r^{z_i}` repeated by forward weight `a_i`. -/
def scaledHeights (L : Nat) (P : PartialProtocol I) : List Nat :=
  repeatExpand (scaleByDen L (protoExpTable P))

/-- Two copies of every weighted observation height (length `2 * P.D`). -/
def doubledHeights (L : Nat) (P : PartialProtocol I) : List Nat :=
  scaledHeights L P ++ scaledHeights L P

theorem scaledHeights_length (L : Nat) (P : PartialProtocol I) :
    (scaledHeights L P).length = P.D := by
  unfold scaledHeights
  rw [repeatExpand_length, scaleByDen_weightTotal]
  exact P.normF

theorem doubledHeights_length (L : Nat) (P : PartialProtocol I) :
    (doubledHeights L P).length = 2 * P.D := by
  unfold doubledHeights
  rw [List.length_append, scaledHeights_length]
  omega

theorem scaledHeights_mem_pos (L : Nat) (hL : 0 < L) (P : PartialProtocol I)
    (hdvd : ∀ q ∈ protoExpTable P, q.2.den ∣ L) :
    ∀ x ∈ scaledHeights L P, 0 < x := by
  apply repeatExpand_mem_pos
  exact scaleByDen_mem_pos L hL (protoExpTable P) (protoExpTable_num_pos P) hdvd

theorem doubledHeights_mem_pos (L : Nat) (hL : 0 < L) (P : PartialProtocol I)
    (hdvd : ∀ q ∈ protoExpTable P, q.2.den ∣ L) :
    ∀ x ∈ doubledHeights L P, 0 < x := by
  intro x hx
  simp only [doubledHeights, List.mem_append] at hx
  cases hx with
  | inl h => exact scaledHeights_mem_pos L hL P hdvd x h
  | inr h => exact scaledHeights_mem_pos L hL P hdvd x h

/-- First-class pairing certificate tying a pair list `ps` to two copies of `P`'s scaled heights. -/
structure PairingCert (P : PartialProtocol I) where
  L : Nat
  hL : 0 < L
  hdvd : ∀ q ∈ protoExpTable P, q.2.den ∣ L
  ps : List (Nat × Nat)
  hperm : (flattenPairs ps).Perm (doubledHeights L P)

theorem PairingCert.length_eq {P : PartialProtocol I} (cert : PairingCert P) :
    cert.ps.length = P.D := by
  have h1 := cert.hperm.length_eq
  rw [flattenPairs_length, doubledHeights_length] at h1
  omega

theorem PairingCert.pairDenom_pos {P : PartialProtocol I} (cert : PairingCert P) :
    0 < pairDenom cert.ps := by
  apply pairDenom_pos_of_flatten_pos
  intro z hz
  have hmem : z ∈ doubledHeights cert.L P := (cert.hperm.mem_iff).mp hz
  exact doubledHeights_mem_pos cert.L cert.hL P cert.hdvd z hmem

/-- Scale Identity 1 (Exact Integer Sum Law):
    `(∑_j (x_j + y_j)) * C = 2 * L * D * kept(P)`. -/
theorem PairingCert.pairSums_total_eq {P : PartialProtocol I} (cert : PairingCert P) :
    listSum (pairSums cert.ps) * P.C = 2 * cert.L * P.D * kept P := by
  have hsum_eq : listSum (pairSums cert.ps) = 2 * weightedSum (scaleByDen cert.L (protoExpTable P)) := by
    rw [listSum_pairSums_eq_flatten, listSum_perm cert.hperm]
    unfold doubledHeights scaledHeights
    rw [listSum_append, repeatExpand_sum]
    omega
  have hq : QNN.eq
      ⟨weightedSum (scaleByDen cert.L (protoExpTable P)), cert.L, cert.hL⟩
      (QNN.mul (QNN.ofNat P.D) (ratio P)) :=
    QNN.eq_trans (QNN.eq_symm (scaleByDen_sum_eq cert.L cert.hL (protoExpTable P) cert.hdvd))
      (normalized_sum P)
  simp only [QNN.eq, QNN.mul, QNN.ofNat, ratio, Nat.one_mul] at hq
  rw [hsum_eq]
  calc
    2 * weightedSum (scaleByDen cert.L (protoExpTable P)) * P.C
        = 2 * (weightedSum (scaleByDen cert.L (protoExpTable P)) * P.C) := by ac_rfl
    _ = 2 * (P.D * kept P * cert.L) := by rw [hq]
    _ = 2 * cert.L * P.D * kept P := by ac_rfl

/-- Scale Identity 2 (Exact Rational Product Law):
    `pairNumer ps / (2 * L)^{2 * D} = r^{2 * excess P}` in `QNN`. -/
theorem PairingCert.pairNumer_eq_zpow {P : PartialProtocol I} (cert : PairingCert P) :
    QNN.eq
      ⟨pairNumer cert.ps, (2 * cert.L) ^ (2 * P.D),
        Nat.pow_pos (Nat.mul_pos (by decide : 0 < 2) cert.hL)⟩
      (QNN.zpow P.u P.v P.hu P.hv (2 * excess P)) := by
  have hpn : pairNumer cert.ps = 4 ^ P.D * (weightedProd (scaleByDen cert.L (protoExpTable P))) ^ 2 := by
    rw [pairNumer_eq_pow4_flatten, cert.length_eq, listProd_perm cert.hperm]
    unfold doubledHeights scaledHeights
    rw [listProd_append, repeatExpand_prod, Nat.pow_two]
  have h1 : QNN.eq
      ⟨weightedProd (scaleByDen cert.L (protoExpTable P)), cert.L ^ P.D, Nat.pow_pos cert.hL⟩
      (QNN.zpow P.u P.v P.hu P.hv (excess P)) := by
    have hs := scaleByDen_prod_eq cert.L cert.hL (protoExpTable P) cert.hdvd
    have hwt : qnnWeightTotal (protoExpTable P) = P.D := P.normF
    have h1' : QNN.eq
        ⟨weightedProd (scaleByDen cert.L (protoExpTable P)), cert.L ^ P.D, Nat.pow_pos cert.hL⟩
        (qnnWeightedProd (protoExpTable P)) := by
      unfold QNN.eq at hs ⊢
      dsimp only at hs ⊢
      rw [hwt] at hs
      exact hs.symm
    have hz := qnnWeightedProd_zpow P.u P.v P.hu P.hv (P.rows.map Prod.snd)
    exact QNN.eq_trans h1' hz
  have hsq : QNN.eq
      (QNN.pow ⟨weightedProd (scaleByDen cert.L (protoExpTable P)), cert.L ^ P.D, Nat.pow_pos cert.hL⟩ 2)
      (QNN.pow (QNN.zpow P.u P.v P.hu P.hv (excess P)) 2) :=
    QNN.pow_congr h1 2
  have hz2 : QNN.eq
      (QNN.pow (QNN.zpow P.u P.v P.hu P.hv (excess P)) 2)
      (QNN.zpow P.u P.v P.hu P.hv (2 * excess P)) :=
    QNN.zpow_mul_nat P.u P.v P.hu P.hv (excess P) 2
  have hscale : QNN.eq
      ⟨pairNumer cert.ps, (2 * cert.L) ^ (2 * P.D),
        Nat.pow_pos (Nat.mul_pos (by decide : 0 < 2) cert.hL)⟩
      (QNN.pow ⟨weightedProd (scaleByDen cert.L (protoExpTable P)), cert.L ^ P.D, Nat.pow_pos cert.hL⟩ 2) := by
    have hnd := QNN.pow_num_den
      ⟨weightedProd (scaleByDen cert.L (protoExpTable P)), cert.L ^ P.D, Nat.pow_pos cert.hL⟩ 2
    unfold QNN.eq
    rw [hnd.1, hnd.2, hpn]
    have hden2 : (2 * cert.L) ^ (2 * P.D) = 4 ^ P.D * (cert.L ^ P.D) ^ 2 := by
      rw [Nat.mul_pow, Nat.pow_mul 2 2 P.D, Nat.mul_comm 2 P.D, Nat.pow_mul cert.L P.D 2]
    dsimp only
    rw [hden2]
    ac_rfl
  exact QNN.eq_trans hscale (QNN.eq_trans hsq hz2)

/-- The dispersion-refined rational upper bound `U = R^{2D} * (N_p / D_p)`. -/
def dispersionU (P : PartialProtocol I) (cert : PairingCert P) : QNN :=
  QNN.mul (QNN.pow (ratio P) (2 * P.D))
    ⟨pairNumer cert.ps, pairDenom cert.ps, cert.pairDenom_pos⟩

/-- Lower half of the dispersion sandwich, proved directly from `PartialProtocol P` and `cert`:
    `r^{2 * excess P} ≤ dispersionU P cert`. -/
theorem dispersion_lower_bound (P : PartialProtocol I) (cert : PairingCert P) :
    QNN.le (QNN.zpow P.u P.v P.hu P.hv (2 * excess P)) (dispersionU P cert) := by
  have hpb := pair_bound cert.ps
  rw [cert.length_eq] at hpb
  have hsum := cert.pairSums_total_eq
  -- Clear denominators via C^{2*D}:
  have hpb_scaled :
      (P.D ^ P.D) ^ 2 * pairDenom cert.ps * (P.C ^ P.D) ^ 2
        ≤ (2 * cert.L * P.D * kept P) ^ (2 * P.D) := by
    have h1 := Nat.mul_le_mul_right ((P.C ^ P.D) ^ 2) hpb
    have h2 : (listSum (pairSums cert.ps) ^ P.D) ^ 2 * (P.C ^ P.D) ^ 2
              = (listSum (pairSums cert.ps) * P.C) ^ (2 * P.D) := by
      rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm P.D 2]
    rw [h2, hsum] at h1
    exact h1
  have hrhs_split :
      (2 * cert.L * P.D * kept P) ^ (2 * P.D)
        = (P.D ^ P.D) ^ 2 * ((2 * cert.L) ^ (2 * P.D) * (kept P) ^ (2 * P.D)) := by
    have hD2 : P.D ^ (2 * P.D) = (P.D ^ P.D) ^ 2 := by
      rw [Nat.mul_comm 2 P.D, Nat.pow_mul]
    calc
      (2 * cert.L * P.D * kept P) ^ (2 * P.D)
          = (P.D * ((2 * cert.L) * kept P)) ^ (2 * P.D) := by congr 1; ac_rfl
      _ = P.D ^ (2 * P.D) * ((2 * cert.L) * kept P) ^ (2 * P.D) := Nat.mul_pow _ _ _
      _ = (P.D ^ P.D) ^ 2 * ((2 * cert.L) ^ (2 * P.D) * (kept P) ^ (2 * P.D)) := by
            rw [hD2, Nat.mul_pow]
  rw [hrhs_split] at hpb_scaled
  have hDpos : 0 < (P.D ^ P.D) ^ 2 := Nat.pow_pos (Nat.pow_pos P.hD)
  have hcore : pairDenom cert.ps * (P.C ^ (2 * P.D))
      ≤ (2 * cert.L) ^ (2 * P.D) * (kept P) ^ (2 * P.D) := by
    have hC2 : (P.C ^ P.D) ^ 2 = P.C ^ (2 * P.D) := by
      rw [← Nat.pow_mul, Nat.mul_comm P.D 2]
    rw [← hC2]
    have hmul_ord : (P.D ^ P.D) ^ 2 * (pairDenom cert.ps * (P.C ^ P.D) ^ 2)
        ≤ (P.D ^ P.D) ^ 2 * ((2 * cert.L) ^ (2 * P.D) * (kept P) ^ (2 * P.D)) := by
      simpa [Nat.mul_assoc] using hpb_scaled
    exact Nat.le_of_mul_le_mul_left hmul_ord hDpos
  -- Now compare ⟨pairNumer, (2*L)^{2D}⟩ ≤ dispersionU P cert:
  have hq_mid : QNN.le
      ⟨pairNumer cert.ps, (2 * cert.L) ^ (2 * P.D),
        Nat.pow_pos (Nat.mul_pos (by decide : 0 < 2) cert.hL)⟩
      (dispersionU P cert) := by
    unfold QNN.le dispersionU QNN.mul
    have hnd := QNN.pow_num_den (ratio P) (2 * P.D)
    dsimp only
    rw [hnd.1, hnd.2]
    dsimp only [ratio]
    calc
      pairNumer cert.ps * (P.C ^ (2 * P.D) * pairDenom cert.ps)
          = pairNumer cert.ps * (pairDenom cert.ps * P.C ^ (2 * P.D)) := by ac_rfl
      _ ≤ pairNumer cert.ps * ((2 * cert.L) ^ (2 * P.D) * kept P ^ (2 * P.D)) :=
            Nat.mul_le_mul_left _ hcore
      _ = kept P ^ (2 * P.D) * pairNumer cert.ps * (2 * cert.L) ^ (2 * P.D) := by ac_rfl
  exact QNN.le_trans (QNN.le_of_eq (QNN.eq_symm cert.pairNumer_eq_zpow)) hq_mid

/-- Upper half of the dispersion sandwich:
    `dispersionU P cert ≤ (ratio P)^{2 * P.D}`. -/
theorem dispersion_upper_bound (P : PartialProtocol I) (cert : PairingCert P) :
    QNN.le (dispersionU P cert) (QNN.pow (ratio P) (2 * P.D)) := by
  unfold QNN.le dispersionU QNN.mul
  have hnd := QNN.pow_num_den (ratio P) (2 * P.D)
  simp only [hnd.1, hnd.2]
  have hsq := pair_squeeze cert.ps
  calc
    (ratio P).num ^ (2 * P.D) * pairNumer cert.ps * (ratio P).den ^ (2 * P.D)
        = ((ratio P).num ^ (2 * P.D) * (ratio P).den ^ (2 * P.D)) * pairNumer cert.ps := by ac_rfl
    _ ≤ ((ratio P).num ^ (2 * P.D) * (ratio P).den ^ (2 * P.D)) * pairDenom cert.ps :=
          Nat.mul_le_mul_left _ hsq
    _ = (ratio P).num ^ (2 * P.D) * ((ratio P).den ^ (2 * P.D) * pairDenom cert.ps) := by ac_rfl

/-- Strict dispersion improvement whenever `kept P > 0` and at least one pair has unequal heights. -/
theorem dispersion_strict_improvement (P : PartialProtocol I) (cert : PairingCert P)
    (hkept : 0 < kept P) (hne : ∃ p ∈ cert.ps, p.1 ≠ p.2) :
    QNN.lt (dispersionU P cert) (QNN.pow (ratio P) (2 * P.D)) := by
  unfold QNN.lt dispersionU QNN.mul
  have hnd := QNN.pow_num_den (ratio P) (2 * P.D)
  dsimp only
  rw [hnd.1, hnd.2]
  dsimp only [ratio]
  have hst := pair_strict_mem cert.ps cert.pairDenom_pos hne
  have hpos : 0 < kept P ^ (2 * P.D) * P.C ^ (2 * P.D) :=
    Nat.mul_pos (Nat.pow_pos hkept) (Nat.pow_pos P.hC)
  calc
    kept P ^ (2 * P.D) * pairNumer cert.ps * P.C ^ (2 * P.D)
        = (kept P ^ (2 * P.D) * P.C ^ (2 * P.D)) * pairNumer cert.ps := by ac_rfl
    _ < (kept P ^ (2 * P.D) * P.C ^ (2 * P.D)) * pairDenom cert.ps :=
          Nat.mul_lt_mul_of_pos_left hst hpos
    _ = kept P ^ (2 * P.D) * (P.C ^ (2 * P.D) * pairDenom cert.ps) := by ac_rfl

/-- End-to-End Dispersion Work Margin Theorem:
    Takes ONLY `P : PartialProtocol I`, `cert : PairingCert P`, and the grid cap `U^b ≤ r^{2 D k}`
    (ZERO external `bound` premise!). -/
theorem dispersion_margin_from_cert (P : PartialProtocol I) (cert : PairingCert P) (b k : Nat)
    (cap : QNN.le (QNN.pow (dispersionU P cert) b)
      (QNN.zpow P.u P.v P.hu P.hv (2 * Int.ofNat P.D * Int.ofNat k))) :
    Int.ofNat P.D * Int.ofNat k ≤ Int.ofNat b * excess P := by
  have bound := dispersion_lower_bound P cert
  have ord := QNN.le_trans (QNN.pow_le_pow bound b) cap
  have exp := QNN.le_trans
    (QNN.le_of_eq (QNN.eq_symm (QNN.zpow_mul_nat P.u P.v P.hu P.hv (2 * excess P) b))) ord
  have hit := QNN.int_le_of_zpow_le P.hu P.hv P.cold exp
  rw [Int.mul_left_comm (Int.ofNat b) 2 (excess P), Int.mul_assoc 2] at hit
  omega

/-! ## Section 5: Extreme-Pair Exchange Optimality -/

/-- Exact Nat identity #1:
    `(a + c)(b + d) + (b - a)(d - c) = (a + d)(b + c)` for `a ≤ b` and `c ≤ d`. -/
theorem exchange_mid_gap (a b c d : Nat) (hab : a ≤ b) (hcd : c ≤ d) :
    (a + c) * (b + d) + (b - a) * (d - c) = (a + d) * (b + c) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hcd
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

/-- Exact Nat identity #2:
    `(a + b)(c + d) + (c - a)(d - b) = (a + d)(b + c)` for `a ≤ c` and `b ≤ d`. -/
theorem exchange_sep_gap (a b c d : Nat) (hac : a ≤ c) (hbd : b ≤ d) :
    (a + b) * (c + d) + (c - a) * (d - b) = (a + d) * (b + c) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hac
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hbd
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

theorem exchange_sep_sq_le (a b c d : Nat) (hac : a ≤ c) (hbd : b ≤ d) :
    (a + b) ^ 2 * (c + d) ^ 2 ≤ (a + d) ^ 2 * (b + c) ^ 2 := by
  have h1 : (a + b) * (c + d) ≤ (a + d) * (b + c) := by
    have eq := exchange_sep_gap a b c d hac hbd
    omega
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h1 2

/-- Extracting a pair containing `a` aligned as `(a, b) :: rest`, preserving `pairDenom`,
    `pairNumer`, and `flattenPairs` up to permutation (zero `DecidableEq`, zero `List.erase`). -/
theorem extract_aligned_pair (a : Nat) :
    ∀ ps : List (Nat × Nat), a ∈ flattenPairs ps →
      ∃ b rest,
        (flattenPairs ((a, b) :: rest)).Perm (flattenPairs ps) ∧
        pairDenom ((a, b) :: rest) = pairDenom ps ∧
        pairNumer ((a, b) :: rest) = pairNumer ps
  | [], h => by cases h
  | (x, y) :: tl, h => by
    simp only [flattenPairs, List.mem_cons] at h
    cases h with
    | inl hax =>
      subst hax
      exact ⟨y, tl, List.Perm.refl _, rfl, rfl⟩
    | inr hrest =>
      cases hrest with
      | inl hay =>
        subst hay
        refine ⟨x, tl, ?_, ?_, ?_⟩
        · exact List.Perm.swap x a (flattenPairs tl)
        · simp only [pairDenom, Nat.add_comm]
        · simp only [pairNumer, Nat.mul_comm a x]
      | inr htl =>
        rcases extract_aligned_pair a tl htl with ⟨b, rest', hperm, hden, hnum⟩
        refine ⟨b, (x, y) :: rest', ?_, ?_, ?_⟩
        · have hstep : (a :: b :: x :: y :: flattenPairs rest').Perm
                       (x :: y :: a :: b :: flattenPairs rest') := by
            have h1 : ([a, b] ++ [x, y]).Perm ([x, y] ++ [a, b]) := List.perm_append_comm
            simpa [List.cons_append] using h1.append_right (flattenPairs rest')
          have h2 : (x :: y :: flattenPairs ((a, b) :: rest')).Perm (x :: y :: flattenPairs tl) :=
            List.Perm.cons x (List.Perm.cons y hperm)
          exact hstep.trans h2
        · simp only [pairDenom] at hden ⊢
          rw [Nat.mul_left_comm ((a + b) ^ 2) ((x + y) ^ 2), hden]
        · simp only [pairNumer] at hnum ⊢
          rw [Nat.mul_left_comm (4 * (a * b)) (4 * (x * y)), hnum]

/-- Inductive specification of an extreme (min-with-max) pairing of a finite multiset `xs`. -/
inductive IsExtremePairing : List Nat → List (Nat × Nat) → Prop where
  | nil : IsExtremePairing [] []
  | cons (a d : Nat) (xs mid : List Nat) (ps_mid : List (Nat × Nat))
      (hmin : ∀ z ∈ xs, a ≤ z)
      (hmax : ∀ z ∈ xs, z ≤ d)
      (hsplit : xs.Perm (a :: d :: mid))
      (hmid : IsExtremePairing mid ps_mid) :
      IsExtremePairing xs ((a, d) :: ps_mid)

theorem IsExtremePairing.flatten_perm {xs : List Nat} {ps : List (Nat × Nat)}
    (h : IsExtremePairing xs ps) : (flattenPairs ps).Perm xs := by
  induction h with
  | nil => exact List.Perm.refl []
  | cons a d xs mid ps_mid _ _ hsplit _ ih =>
    exact (List.Perm.cons a (List.Perm.cons d ih)).trans hsplit.symm

/-- Global Optimality of Extreme Pairing:
    For EVERY finite list `xs`, EVERY extreme pairing `ps_opt`, and EVERY valid pairing `ps`
    with `(flattenPairs ps).Perm xs`, we have:
      `pairDenom ps ≤ pairDenom ps_opt`  AND  `pairNumer ps = pairNumer ps_opt`. -/
theorem extreme_pairing_optimal {xs : List Nat} {ps_opt : List (Nat × Nat)}
    (hopt : IsExtremePairing xs ps_opt) :
    ∀ ps : List (Nat × Nat), (flattenPairs ps).Perm xs →
      pairDenom ps ≤ pairDenom ps_opt ∧ pairNumer ps = pairNumer ps_opt := by
  induction hopt with
  | nil =>
    intro ps hperm
    cases ps with
    | nil => exact ⟨Nat.le_refl _, rfl⟩
    | cons p tl =>
      have hlen := hperm.length_eq
      simp [flattenPairs] at hlen
  | cons a d xs mid ps_mid hmin hmax hsplit hmid ih =>
    intro ps hperm
    have ha_xs : a ∈ xs := (hsplit.mem_iff).mpr (List.Mem.head _)
    have ha_ps : a ∈ flattenPairs ps := (hperm.mem_iff).mpr ha_xs
    rcases extract_aligned_pair a ps ha_ps with ⟨b, rest, hp1, hden1, hnum1⟩
    have hperm_ab : (a :: b :: flattenPairs rest).Perm (a :: d :: mid) :=
      hp1.trans (hperm.trans hsplit)
    have hperm_b : (b :: flattenPairs rest).Perm (d :: mid) :=
      List.Perm.cons_inv hperm_ab
    have hd_mem : d ∈ b :: flattenPairs rest := (hperm_b.mem_iff).mpr (List.Mem.head _)
    simp only [List.mem_cons] at hd_mem
    cases hd_mem with
    | inl hdb =>
      -- Case 1: `a` was already paired with `d` (`b = d`)
      subst hdb
      have hperm_rest : (flattenPairs rest).Perm mid := List.Perm.cons_inv hperm_b
      have hrec := ih rest hperm_rest
      constructor
      · rw [← hden1, pairDenom, pairDenom]
        exact Nat.mul_le_mul_left ((a + d) ^ 2) hrec.1
      · rw [← hnum1, pairNumer, pairNumer, hrec.2]
    | inr hd_rest =>
      -- Case 2: `d` appears in a different pair `(c, d)` of `rest`; perform extreme exchange!
      rcases extract_aligned_pair d rest hd_rest with ⟨c, rest', hp2, hden2, hnum2⟩
      have hb_xs : b ∈ xs := (hperm.mem_iff).mp ((hp1.mem_iff).mp (List.Mem.tail _ (List.Mem.head _)))
      have hc_rest : c ∈ flattenPairs rest :=
        (hp2.mem_iff).mp (List.Mem.tail _ (List.Mem.head _))
      have hc_xs : c ∈ xs :=
        (hperm.mem_iff).mp ((hp1.mem_iff).mp (List.Mem.tail _ (List.Mem.tail _ hc_rest)))
      have hac : a ≤ c := hmin c hc_xs
      have hbd : b ≤ d := hmax b hb_xs
      -- Verify `(flattenPairs ((b, c) :: rest')).Perm mid`:
      have hperm_dc : (d :: b :: c :: flattenPairs rest').Perm (d :: mid) := by
        have hswap1 : (d :: b :: c :: flattenPairs rest').Perm
                      (b :: d :: c :: flattenPairs rest') :=
          List.Perm.swap b d (c :: flattenPairs rest')
        have hstep2 : (b :: flattenPairs ((d, c) :: rest')).Perm (b :: flattenPairs rest) :=
          List.Perm.cons b hp2
        exact hswap1.trans (hstep2.trans hperm_b)
      have hperm_bc : (flattenPairs ((b, c) :: rest')).Perm mid :=
        List.Perm.cons_inv hperm_dc
      have hrec := ih ((b, c) :: rest') hperm_bc
      -- Bound pairDenom via `exchange_sep_sq_le` + IH:
      have hexch : (a + b) ^ 2 * (c + d) ^ 2 ≤ (a + d) ^ 2 * (b + c) ^ 2 :=
        exchange_sep_sq_le a b c d hac hbd
      have hden_ps : pairDenom ps = (a + b) ^ 2 * (c + d) ^ 2 * pairDenom rest' := by
        rw [← hden1, pairDenom, ← hden2, pairDenom, Nat.add_comm d c, ← Nat.mul_assoc]
      have hden_swap : pairDenom ((b, c) :: rest') = (b + c) ^ 2 * pairDenom rest' := rfl
      have hden_le : pairDenom ps ≤ pairDenom ((a, d) :: ps_mid) := by
        calc
          pairDenom ps = ((a + b) ^ 2 * (c + d) ^ 2) * pairDenom rest' := hden_ps
          _ ≤ ((a + d) ^ 2 * (b + c) ^ 2) * pairDenom rest' :=
                Nat.mul_le_mul_right _ hexch
          _ = (a + d) ^ 2 * pairDenom ((b, c) :: rest') := by rw [hden_swap, Nat.mul_assoc]
          _ ≤ (a + d) ^ 2 * pairDenom ps_mid := Nat.mul_le_mul_left _ hrec.1
          _ = pairDenom ((a, d) :: ps_mid) := rfl
      have hnum_eq : pairNumer ps = pairNumer ((a, d) :: ps_mid) := by
        rw [← hnum1, pairNumer, ← hnum2, pairNumer, pairNumer, ← hrec.2, pairNumer]
        ac_rfl
      exact ⟨hden_le, hnum_eq⟩

/-! ## Section 6: Constructive Instantiation of an Optimal PairingCert for Every PartialProtocol -/

/-- Simple constructive insertion sort on `List Nat` (0 axioms). -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

theorem insertNat_perm (x : Nat) : ∀ xs : List Nat, (insertNat x xs).Perm (x :: xs)
  | [] => List.Perm.refl [x]
  | y :: ys => by
    unfold insertNat
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (insertNat_perm x ys)).trans (List.Perm.swap x y ys)

theorem sortNat_perm : ∀ xs : List Nat, (sortNat xs).Perm xs
  | [] => List.Perm.refl []
  | x :: xs => (insertNat_perm x (sortNat xs)).trans (List.Perm.cons x (sortNat_perm xs))

inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | cons (x : Nat) (xs : List Nat) (hle : ∀ y ∈ xs, x ≤ y) (hxs : Sorted xs) : Sorted (x :: xs)

theorem insertNat_sorted (x : Nat) : ∀ {xs : List Nat}, Sorted xs → Sorted (insertNat x xs)
  | [], _ => Sorted.cons x [] (fun _ h => by cases h) Sorted.nil
  | y :: ys, Sorted.cons _ _ hy hys => by
    unfold insertNat
    split
    · rename_i hxy
      refine Sorted.cons x (y :: ys) ?_ (Sorted.cons y ys hy hys)
      intro z hz
      simp only [List.mem_cons] at hz
      cases hz with
      | inl heq => subst heq; exact hxy
      | inr hmem => exact Nat.le_trans hxy (hy z hmem)
    · rename_i hnot
      have hyx : y ≤ x := by omega
      refine Sorted.cons y (insertNat x ys) ?_ (insertNat_sorted x hys)
      intro z hz
      have hz' : z ∈ x :: ys := ((insertNat_perm x ys).mem_iff).mp hz
      simp only [List.mem_cons] at hz'
      cases hz' with
      | inl heq => subst heq; exact hyx
      | inr hmem => exact hy z hmem

theorem sortNat_sorted : ∀ xs : List Nat, Sorted (sortNat xs)
  | [] => Sorted.nil
  | x :: xs => insertNat_sorted x (sortNat_sorted xs)

/-- Split off the last element of a non-empty list `(mid, last)`. -/
def peelLast (x : Nat) : List Nat → List Nat × Nat
  | [] => ([], x)
  | y :: ys =>
    let (m, d) := peelLast y ys
    (x :: m, d)

theorem peelLast_perm (x : Nat) : ∀ ys : List Nat,
    let (m, d) := peelLast x ys
    (x :: ys).Perm (d :: m)
  | [] => List.Perm.refl [x]
  | y :: ys => by
    simp only [peelLast]
    have ih := peelLast_perm y ys
    -- `peelLast y ys = (m, d)` with `(y :: ys).Perm (d :: m)`
    generalize h : peelLast y ys = p at ih ⊢
    rcases p with ⟨m, d⟩
    exact (List.Perm.cons x ih).trans (List.Perm.swap d x m)

theorem peelLast_length (x : Nat) (ys : List Nat) :
    (peelLast x ys).1.length = ys.length := by
  have hp := peelLast_perm x ys
  generalize peelLast x ys = p at hp ⊢
  rcases p with ⟨m, d⟩
  dsimp only at hp ⊢
  have h := hp.length_eq
  simp at h ⊢
  omega

theorem peelLast_sorted_max : ∀ (x : Nat) (ys : List Nat),
    Sorted (x :: ys) →
    let (m, d) := peelLast x ys
    Sorted m ∧ ∀ z ∈ x :: ys, z ≤ d
  | x, [], _ => ⟨Sorted.nil, fun z hz => by simp at hz; omega⟩
  | x, y :: ys, Sorted.cons _ _ hx hy => by
    simp only [peelLast]
    have ih := peelLast_sorted_max y ys hy
    generalize h : peelLast y ys = p at ih ⊢
    rcases p with ⟨m, d⟩
    rcases ih with ⟨hm_sorted, hd_max⟩
    have hp := peelLast_perm y ys
    rw [h] at hp
    dsimp only at hp
    have hd_mem : d ∈ y :: ys := (hp.mem_iff).mpr (List.Mem.head _)
    have hxd : x ≤ d := hx d hd_mem
    refine ⟨Sorted.cons x m ?_ hm_sorted, ?_⟩
    · intro z hz
      have hz' : z ∈ y :: ys := (hp.mem_iff).mpr (List.Mem.tail _ hz)
      exact hx z hz'
    · intro z hz
      rw [List.mem_cons] at hz
      cases hz with
      | inl heq => subst heq; exact hxd
      | inr hmem => exact hd_max z hmem

/-- Constructive extreme pairing on a sorted list of length `2 * k` (recursion on `k`). -/
def buildExtremeSorted : Nat → List Nat → List (Nat × Nat)
  | 0, _ => []
  | k + 1, a :: b :: rest =>
    let (mid, d) := peelLast b rest
    (a, d) :: buildExtremeSorted k mid
  | _ + 1, _ => []

theorem buildExtremeSorted_spec : ∀ (k : Nat) (xs : List Nat),
    xs.length = 2 * k → Sorted xs → IsExtremePairing xs (buildExtremeSorted k xs)
  | 0, [], _, _ => IsExtremePairing.nil
  | 0, _ :: _, hlen, _ => by simp at hlen
  | k + 1, [], hlen, _ => by simp at hlen
  | k + 1, [_], hlen, _ => by exfalso; simp at hlen; omega
  | k + 1, a :: b :: rest, hlen, Sorted.cons _ _ ha hbr => by
    simp only [buildExtremeSorted]
    have hpeel := peelLast_sorted_max b rest hbr
    have hperm_br := peelLast_perm b rest
    have hlen_mid := peelLast_length b rest
    generalize hp : peelLast b rest = p at hpeel hperm_br hlen_mid ⊢
    rcases p with ⟨mid, d⟩
    dsimp only at hpeel hperm_br hlen_mid ⊢
    rcases hpeel with ⟨hmid_sorted, hd_max⟩
    have hlen_m : mid.length = 2 * k := by simp at hlen hlen_mid; omega
    have hmin : ∀ z ∈ a :: b :: rest, a ≤ z := by
      intro z hz
      rw [List.mem_cons] at hz
      cases hz with
      | inl heq => subst heq; exact Nat.le_refl _
      | inr hmem => exact ha z hmem
    have hmax : ∀ z ∈ a :: b :: rest, z ≤ d := by
      intro z hz
      rw [List.mem_cons] at hz
      cases hz with
      | inl heq =>
        subst heq
        have hd_mem : d ∈ b :: rest := (hperm_br.mem_iff).mpr (List.Mem.head _)
        exact ha d hd_mem
      | inr hmem => exact hd_max z hmem
    have hsplit : (a :: b :: rest).Perm (a :: d :: mid) :=
      List.Perm.cons a hperm_br
    exact IsExtremePairing.cons a d (a :: b :: rest) mid (buildExtremeSorted k mid)
      hmin hmax hsplit (buildExtremeSorted_spec k mid hlen_m hmid_sorted)

/-- Constructive canonical optimal `PairingCert` for ANY `PartialProtocol P` using
    `L = qnnDenProd (protoExpTable P)` and extreme (min-with-max) pairing. -/
def canonicalOptimalCert (P : PartialProtocol I) : PairingCert P :=
  let L := qnnDenProd (protoExpTable P)
  let xs := doubledHeights L P
  let sorted := sortNat xs
  let ps := buildExtremeSorted P.D sorted
  have hlen : sorted.length = 2 * P.D := by
    rw [(sortNat_perm xs).length_eq]
    exact doubledHeights_length L P
  have hext : IsExtremePairing sorted ps :=
    buildExtremeSorted_spec P.D sorted hlen (sortNat_sorted xs)
  { L := L
    hL := qnnDenProd_pos (protoExpTable P)
    hdvd := den_dvd_qnnDenProd (protoExpTable P)
    ps := ps
    hperm := hext.flatten_perm.trans (sortNat_perm xs) }

/-- Master Optimality Theorem for `PartialProtocol P`:
    Among ALL valid pairings of `doubledHeights L P`, `canonicalOptimalCert P` achieves the
    maximum denominator `pairDenom` (and hence the tightest dispersion upper bound `U`)! -/
theorem canonicalOptimalCert_maximizes_denom (P : PartialProtocol I)
    (ps : List (Nat × Nat))
    (hperm : (flattenPairs ps).Perm (doubledHeights (qnnDenProd (protoExpTable P)) P)) :
    pairDenom ps ≤ pairDenom (canonicalOptimalCert P).ps := by
  let L := qnnDenProd (protoExpTable P)
  let xs := doubledHeights L P
  let sorted := sortNat xs
  have hlen : sorted.length = 2 * P.D := by
    rw [(sortNat_perm xs).length_eq]
    exact doubledHeights_length L P
  have hext : IsExtremePairing sorted (buildExtremeSorted P.D sorted) :=
    buildExtremeSorted_spec P.D sorted hlen (sortNat_sorted xs)
  exact (extreme_pairing_optimal hext ps (hperm.trans (sortNat_perm xs).symm)).1


/-! ## Section 6B: Signed Rationals & Vol. I Coarse-Cell Contamination Layer -/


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
  dsimp only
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
  dsimp only
  simp only [Int.neg_mul]
  exact Int.neg_le_neg h

theorem sub_le_sub_left (p : QInt) {a b : QInt} (h : le a b) : le (sub p b) (sub p a) :=
  add_le_add (le_refl p) (neg_le_neg h)

theorem mul_le_mul_of_nonneg_left {c a b : QInt} (hc : 0 ≤ c.num) (hab : le a b) :
    le (mul c a) (mul c b) := by
  unfold le at hab ⊢
  unfold mul
  dsimp only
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
    0 ≤ (invOneMinusR u v huv).num := by
  unfold invOneMinusR
  exact QInt.int_ofNat_nonneg v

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
      simp only [Int.ofNat_eq_natCast]
      omega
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
      simp only [Int.ofNat_eq_natCast]
      omega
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
    simp only [Int.ofNat_eq_natCast]
    omega
  rw [hdiff]
  ac_rfl


/-! ## Section 7: Unified QNN -> QInt Embedding & Vol. I Thermodynamics Bridge -/

/-- Exact order-preserving embedding of non-negative rationals QNN into signed rationals QInt. -/
def QNN.toQInt (q : QNN) : QInt :=
  ⟨Int.ofNat q.num, q.den, q.hden⟩

theorem QNN.toQInt_num_nonneg (q : QNN) : 0 ≤ (QNN.toQInt q).num := by
  unfold QNN.toQInt
  exact QInt.int_ofNat_nonneg q.num

theorem QNN.toQInt_le_iff {a b : QNN} :
    QNN.le a b ↔ QInt.le (QNN.toQInt a) (QNN.toQInt b) := by
  unfold QNN.le QInt.le QNN.toQInt
  simp only [← QInt.int_ofNat_mul]
  exact Int.ofNat_le.symm

/-- A coarse-grained cell measured directly in QNN masses from a finite protocol. -/
structure QNNCoarseCell where
  p : QNN
  qMatched : QNN
  qUnmatched : QNN

def QNNCoarseCell.toCoarseCell (c : QNNCoarseCell) : CoarseCell :=
  ⟨QNN.toQInt c.p, QNN.toQInt c.qMatched, QNN.toQInt c.qUnmatched, QNN.toQInt_num_nonneg c.qUnmatched⟩

/-- UNIFIED MASTER CERTIFICATE (Dispersion + Vol. I Coarse-Cell Contamination):
    For ANY finite PartialProtocol P, ANY grid cap on its canonical optimal dispersion
    certificate canonicalOptimalCert P, and ANY finite list of QNN coarse-grained cells
    with reverse-only contamination qUnmatched >= 0, BOTH:
      (1) Optimal dispersion work margin D * k <= b * excess P holds with zero external bound
          premise and maximizes pairDenom over all pairings of doubledHeights; AND
      (2) Adding reverse-only mass qUnmatched into observed coarse cells never overestimates
          the matched coarse-cell integer-work lower bound. -/
theorem unified_vol1_g5_master_certificate (P : PartialProtocol I) (b k : Nat)
    (cap : QNN.le (QNN.pow (dispersionU P (canonicalOptimalCert P)) b)
      (QNN.zpow P.u P.v P.hu P.hv (2 * Int.ofNat P.D * Int.ofNat k)))
    (k0 : Int) (ks : List Int) (cells : List QNNCoarseCell) :
    (Int.ofNat P.D * Int.ofNat k ≤ Int.ofNat b * excess P) ∧
    (∀ ps : List (Nat × Nat),
      (flattenPairs ps).Perm (doubledHeights (qnnDenProd (protoExpTable P)) P) →
      pairDenom ps ≤ pairDenom (canonicalOptimalCert P).ps) ∧
    QInt.le
      (contaminatedTotalEnv P.u P.v P.hu P.cold k0 ks (cells.map QNNCoarseCell.toCoarseCell))
      (matchedTotalEnv P.u P.v P.hu P.cold k0 ks (cells.map QNNCoarseCell.toCoarseCell)) :=
  ⟨dispersion_margin_from_cert P (canonicalOptimalCert P) b k cap,
   canonicalOptimalCert_maximizes_denom P,
   coarse_contamination_soundness P.u P.v P.hu P.cold k0 ks (cells.map QNNCoarseCell.toCoarseCell)⟩

#print axioms listSum_append
#print axioms listProd_append
#print axioms listSum_replicate
#print axioms listProd_replicate
#print axioms listSum_perm
#print axioms listProd_perm
#print axioms listProd_pos
#print axioms QNN.eq_refl
#print axioms QNN.eq_symm
#print axioms QNN.eq_trans
#print axioms QNN.add_congr
#print axioms QNN.mul_congr
#print axioms QNN.le_of_eq
#print axioms QNN.le_trans
#print axioms QNN.pow_num_den
#print axioms QNN.pow_congr
#print axioms QNN.pow_le_pow
#print axioms QNN.zpow_num_pos
#print axioms QNN.zpow_zero
#print axioms QNN.zpow_add
#print axioms QNN.zpow_mul_nat
#print axioms QNN.int_le_of_zpow_le
#print axioms pow_cross_le
#print axioms young_nat
#print axioms am_gm_step_nat
#print axioms am_gm_nat
#print axioms repeatExpand_length
#print axioms repeatExpand_sum
#print axioms repeatExpand_prod
#print axioms repeatExpand_mem_pos
#print axioms qnnDenProd_pos
#print axioms den_dvd_qnnDenProd
#print axioms scaleByDen_weightTotal
#print axioms qnn_of_scaled_mul
#print axioms div_pos_of_dvd
#print axioms scaleByDen_mem_pos
#print axioms scaleByDen_sum_eq
#print axioms scaleByDen_prod_eq
#print axioms qnnWeightedProd_zpow
#print axioms sum_paired
#print axioms normalized_sum
#print axioms protoExpTable_num_pos
#print axioms flattenPairs_length
#print axioms listSum_pairSums_eq_flatten
#print axioms pairNumer_eq_pow4_flatten
#print axioms pairDenom_pos_of_flatten_pos
#print axioms square_gap
#print axioms pair_squeeze
#print axioms pair_strict_mem
#print axioms pair_denom_prod
#print axioms pair_bound
#print axioms scaledHeights_length
#print axioms doubledHeights_length
#print axioms scaledHeights_mem_pos
#print axioms doubledHeights_mem_pos
#print axioms PairingCert.length_eq
#print axioms PairingCert.pairDenom_pos
#print axioms PairingCert.pairSums_total_eq
#print axioms PairingCert.pairNumer_eq_zpow
#print axioms dispersion_lower_bound
#print axioms dispersion_upper_bound
#print axioms dispersion_strict_improvement
#print axioms dispersion_margin_from_cert
#print axioms exchange_mid_gap
#print axioms exchange_sep_gap
#print axioms exchange_sep_sq_le
#print axioms extract_aligned_pair
#print axioms IsExtremePairing.flatten_perm
#print axioms extreme_pairing_optimal
#print axioms insertNat_perm
#print axioms sortNat_perm
#print axioms insertNat_sorted
#print axioms sortNat_sorted
#print axioms peelLast_perm
#print axioms peelLast_length
#print axioms peelLast_sorted_max
#print axioms buildExtremeSorted_spec
#print axioms canonicalOptimalCert_maximizes_denom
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
#print axioms QNN.toQInt_num_nonneg
#print axioms QNN.toQInt_le_iff
#print axioms unified_vol1_g5_master_certificate

end Vol1G5UnifiedThermoBridge
