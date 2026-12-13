-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.Thermo.BoltzmannSanovFluctuation

namespace DiscreteMath.Statistical.MultiplicativeSanov

open DiscreteMath.Thermo.BoltzmannSanovFluctuation

def scaleL (m : Nat) (ns : List Nat) : List Nat := ns.map (fun n => m * n)

theorem scaleL_length (m : Nat) (ns : List Nat) : (scaleL m ns).length = ns.length := by
  simp [scaleL]

theorem scaleL_sum (m : Nat) : ∀ ns : List Nat, listSum (scaleL m ns) = m * listSum ns
  | [] => by simp [scaleL, listSum]
  | n :: ns => by
    have ih := scaleL_sum m ns
    simp only [scaleL, List.map, listSum] at *
    rw [ih, Nat.mul_add]

theorem prodPow_scale_exp (m : Nat) : ∀ qs ns : List Nat,
    prodPow qs (scaleL m ns) = (prodPow qs ns) ^ m
  | [], _ => by simp [prodPow]
  | _ :: _, [] => by simp [scaleL, prodPow]
  | q :: qs, n :: ns => by
    have ih := prodPow_scale_exp m qs ns
    simp only [scaleL, List.map, prodPow] at *
    rw [ih, Nat.mul_pow, Nat.mul_comm m n, Nat.pow_mul]

theorem prodPow_scale_self (m : Nat) : ∀ ns : List Nat,
    prodPow (scaleL m ns) (scaleL m ns) = m ^ (m * listSum ns) * (prodPow ns ns) ^ m
  | [] => by simp [scaleL, prodPow, listSum]
  | n :: ns => by
    have ih := prodPow_scale_self m ns
    simp only [scaleL, List.map, prodPow, listSum] at *
    rw [ih, Nat.mul_pow m n, Nat.mul_pow (n ^ n) (prodPow ns ns) m, Nat.mul_add, Nat.pow_add,
      Nat.mul_comm m n, Nat.pow_mul n n m]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem prodPow_self_pos : ∀ ns : List Nat, 0 < prodPow ns ns
  | [] => by simp [prodPow]
  | n :: ns => by
    simp only [prodPow]
    refine Nat.mul_pos ?_ (prodPow_self_pos ns)
    cases n with
    | zero => decide
    | succ k => exact Nat.pow_pos (Nat.succ_pos k)

theorem rate_power_identity (m : Nat) (ns : List Nat) :
    (m * listSum ns) ^ (m * listSum ns) * (prodPow ns ns) ^ m
      = ((listSum ns) ^ (listSum ns)) ^ m * prodPow (scaleL m ns) (scaleL m ns) := by
  rw [prodPow_scale_self, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (listSum ns) m]
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem multiplicative_sanov_upper (m : Nat) (ns : List Nat) :
    multinomial (scaleL m ns) * (prodPow ns ns) ^ m ≤ ((listSum ns) ^ (listSum ns)) ^ m := by
  have hup := exact_stirling_free_entropy_upper (scaleL m ns)
  rw [scaleL_sum] at hup
  have hQ := prodPow_self_pos (scaleL m ns)
  have h2 := Nat.mul_le_mul_right ((prodPow ns ns) ^ m) hup
  rw [rate_power_identity] at h2
  apply Nat.le_of_mul_le_mul_right _ hQ
  calc multinomial (scaleL m ns) * prodPow ns ns ^ m * prodPow (scaleL m ns) (scaleL m ns)
      = multinomial (scaleL m ns) * prodPow (scaleL m ns) (scaleL m ns) * prodPow ns ns ^ m := by
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ (listSum ns ^ listSum ns) ^ m * prodPow (scaleL m ns) (scaleL m ns) := h2

theorem multiplicative_sanov_lower (m : Nat) (ns : List Nat) :
    ((listSum ns) ^ (listSum ns)) ^ m
      ≤ (m * listSum ns + 1) ^ ns.length * (multinomial (scaleL m ns) * (prodPow ns ns) ^ m) := by
  have hlow := exact_stirling_free_entropy_lower (scaleL m ns)
  have hcard := compositions_length_le_pow (scaleL m ns).length (listSum (scaleL m ns))
  rw [scaleL_sum, scaleL_length] at hlow hcard
  have h1 := Nat.le_trans hlow (Nat.mul_le_mul_right _ hcard)
  have hQ := prodPow_self_pos (scaleL m ns)
  have h2 := Nat.mul_le_mul_right ((prodPow ns ns) ^ m) h1
  rw [rate_power_identity] at h2
  apply Nat.le_of_mul_le_mul_right _ hQ
  calc (listSum ns ^ listSum ns) ^ m * prodPow (scaleL m ns) (scaleL m ns)
      ≤ (m * listSum ns + 1) ^ ns.length
          * (multinomial (scaleL m ns) * prodPow (scaleL m ns) (scaleL m ns)) * prodPow ns ns ^ m := h2
    _ = (m * listSum ns + 1) ^ ns.length * (multinomial (scaleL m ns) * prodPow ns ns ^ m)
          * prodPow (scaleL m ns) (scaleL m ns) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem multiplicative_sanov_relative (m : Nat) (ns qs : List Nat) :
    (multinomial (scaleL m ns) * prodPow qs (scaleL m ns)) * (prodPow ns ns) ^ m
        ≤ ((listSum ns) ^ (listSum ns) * prodPow qs ns) ^ m
    ∧ ((listSum ns) ^ (listSum ns) * prodPow qs ns) ^ m
        ≤ (m * listSum ns + 1) ^ ns.length
          * ((multinomial (scaleL m ns) * prodPow qs (scaleL m ns)) * (prodPow ns ns) ^ m) := by
  rw [prodPow_scale_exp, Nat.mul_pow]
  constructor
  · have h := Nat.mul_le_mul_right ((prodPow qs ns) ^ m) (multiplicative_sanov_upper m ns)
    calc multinomial (scaleL m ns) * prodPow qs ns ^ m * prodPow ns ns ^ m
        = multinomial (scaleL m ns) * prodPow ns ns ^ m * prodPow qs ns ^ m := by
          simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ _ := h
  · have h := Nat.mul_le_mul_right ((prodPow qs ns) ^ m) (multiplicative_sanov_lower m ns)
    calc (listSum ns ^ listSum ns) ^ m * prodPow qs ns ^ m
        ≤ _ := h
      _ = _ := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem bern_upper (n : Nat) : ∀ k : Nat, k < n → (n + 1) ^ k * (n - k) ≤ n ^ (k + 1)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := bern_upper n k (Nat.lt_of_succ_lt hk)
    obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + (d + 1) := ⟨n - k - 2, by omega⟩
    have e1 : k + 1 + (d + 1) - (k + 1) = d + 1 := by omega
    have e2 : k + 1 + (d + 1) - k = d + 2 := by omega
    rw [e1]
    rw [e2] at ih
    have hstep : (k + 1 + (d + 1) + 1) * (d + 1) ≤ (k + 1 + (d + 1)) * (d + 2) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm]
      omega
    have hc := Nat.mul_le_mul ih hstep
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (d + 1))
    calc (k + 1 + (d + 1) + 1) ^ (k + 1) * (d + 1) * (d + 2)
        = (k + 1 + (d + 1) + 1) ^ k * (d + 2) * ((k + 1 + (d + 1) + 1) * (d + 1)) := by
          rw [Nat.pow_succ]; simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ (k + 1 + (d + 1)) ^ (k + 1) * ((k + 1 + (d + 1)) * (d + 2)) := hc
      _ = (k + 1 + (d + 1)) ^ (k + 1 + 1) * (d + 2) := by
          rw [Nat.pow_succ (k + 1 + (d + 1)) (k + 1)]; simp only [Nat.mul_assoc]

theorem ratio_le_two (n k : Nat) (hn : 2 * k ≤ n) (h1 : 1 ≤ n) : (n + 1) ^ k ≤ 2 * n ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    have hb := bern_upper n (k + 1) (by omega)
    have hn2 : n ≤ 2 * (n - (k + 1)) := by omega
    have h3 : (n + 1) ^ (k + 1) * n ≤ (2 * n ^ (k + 1)) * n := by
      calc (n + 1) ^ (k + 1) * n ≤ (n + 1) ^ (k + 1) * (2 * (n - (k + 1))) := Nat.mul_le_mul_left _ hn2
        _ = 2 * ((n + 1) ^ (k + 1) * (n - (k + 1))) := by
            simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        _ ≤ 2 * n ^ (k + 1 + 1) := Nat.mul_le_mul_left _ hb
        _ = (2 * n ^ (k + 1)) * n := by rw [Nat.pow_succ]; simp only [Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right h3 h1

theorem tail_bound (k : Nat) : ∀ t : Nat, (2 * k + 1 + t) ^ k ≤ (2 * k + 1) ^ k * 2 ^ t
  | 0 => by simp
  | t + 1 => by
    have ih := tail_bound k t
    have hr := ratio_le_two (2 * k + 1 + t) k (by omega) (by omega)
    have e : 2 * k + 1 + (t + 1) = 2 * k + 1 + t + 1 := by omega
    rw [e]
    calc (2 * k + 1 + t + 1) ^ k ≤ 2 * (2 * k + 1 + t) ^ k := hr
      _ ≤ 2 * ((2 * k + 1) ^ k * 2 ^ t) := Nat.mul_le_mul_left _ ih
      _ = (2 * k + 1) ^ k * 2 ^ (t + 1) := by
          rw [Nat.pow_succ]; simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem poly_le_const_exp (k q : Nat) : (q + 1) ^ k ≤ (2 * k + 1) ^ k * 2 ^ q := by
  by_cases h : q + 1 ≤ 2 * k + 1
  · calc (q + 1) ^ k ≤ (2 * k + 1) ^ k := Nat.pow_le_pow_left h k
      _ = (2 * k + 1) ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ (2 * k + 1) ^ k * 2 ^ q := Nat.mul_le_mul_left _ (Nat.one_le_two_pow)
  · obtain ⟨t, ht⟩ : ∃ t, q + 1 = 2 * k + 1 + t := ⟨q - 2 * k, by omega⟩
    rw [ht]
    calc (2 * k + 1 + t) ^ k ≤ (2 * k + 1) ^ k * 2 ^ t := tail_bound k t
      _ ≤ (2 * k + 1) ^ k * 2 ^ q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem succ_le_two_pow (m : Nat) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem sublinear_poly (k j q s : Nat) (hs : s < j) :
    (j * q + s + 1) ^ k ≤ (j ^ k * (2 * k + 1) ^ k) * 2 ^ q := by
  have hle : j * q + s + 1 ≤ j * (q + 1) := by rw [Nat.mul_succ]; omega
  calc (j * q + s + 1) ^ k ≤ (j * (q + 1)) ^ k := Nat.pow_le_pow_left hle k
    _ = j ^ k * (q + 1) ^ k := Nat.mul_pow _ _ _
    _ ≤ j ^ k * ((2 * k + 1) ^ k * 2 ^ q) := Nat.mul_le_mul_left _ (poly_le_const_exp k q)
    _ = (j ^ k * (2 * k + 1) ^ k) * 2 ^ q := (Nat.mul_assoc _ _ _).symm

theorem multiplicative_sanov_modulus (ns : List Nat) (hN : 1 ≤ listSum ns)
    (j q s : Nat) (hs : s < j)
    (hq : (listSum ns) ^ ns.length * (j ^ ns.length * (2 * ns.length + 1) ^ ns.length) ≤ q) :
    ((listSum ns) ^ (listSum ns)) ^ (j * q + s)
      ≤ 2 ^ (2 * q) * (multinomial (scaleL (j * q + s) ns) * (prodPow ns ns) ^ (j * q + s)) := by
  have hlow := multiplicative_sanov_lower (j * q + s) ns
  have hm1 : (j * q + s) * listSum ns + 1 ≤ listSum ns * (j * q + s + 1) := by
    rw [Nat.mul_comm (listSum ns), Nat.add_one_mul]; omega
  have hpoly : ((j * q + s) * listSum ns + 1) ^ ns.length ≤ 2 ^ (2 * q) := by
    calc ((j * q + s) * listSum ns + 1) ^ ns.length
        ≤ (listSum ns * (j * q + s + 1)) ^ ns.length := Nat.pow_le_pow_left hm1 _
      _ = (listSum ns) ^ ns.length * (j * q + s + 1) ^ ns.length := Nat.mul_pow _ _ _
      _ ≤ (listSum ns) ^ ns.length * ((j ^ ns.length * (2 * ns.length + 1) ^ ns.length) * 2 ^ q) :=
          Nat.mul_le_mul_left _ (sublinear_poly ns.length j q s hs)
      _ = ((listSum ns) ^ ns.length * (j ^ ns.length * (2 * ns.length + 1) ^ ns.length)) * 2 ^ q :=
          (Nat.mul_assoc _ _ _).symm
      _ ≤ q * 2 ^ q := Nat.mul_le_mul_right _ hq
      _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_succ q) (succ_le_two_pow q))
      _ = 2 ^ (2 * q) := by rw [← Nat.pow_add]; congr 1; omega
  exact Nat.le_trans hlow (Nat.mul_le_mul_right _ hpoly)

theorem bern_lower (a : Nat) : ∀ n : Nat, a ^ n * (a + n) ≤ a * (a + 1) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bern_lower a n
    have hin : a * (a + (n + 1)) ≤ (a + n) * (a + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm]
      omega
    calc a ^ (n + 1) * (a + (n + 1)) = a ^ n * (a * (a + (n + 1))) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ a ^ n * ((a + n) * (a + 1)) := Nat.mul_le_mul_left _ hin
      _ = (a ^ n * (a + n)) * (a + 1) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (a * (a + 1) ^ n) * (a + 1) := Nat.mul_le_mul_right _ ih
      _ = a * (a + 1) ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

theorem two_pow_le_succ_pow (a : Nat) (ha : 1 ≤ a) : 2 * a ^ a ≤ (a + 1) ^ a := by
  have h := bern_lower a a
  have h2 : (2 * a ^ a) * a ≤ (a + 1) ^ a * a := by
    calc (2 * a ^ a) * a = a ^ a * (a + a) := by
          rw [← Nat.two_mul]; simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ a * (a + 1) ^ a := h
      _ = (a + 1) ^ a * a := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right h2 ha

theorem exp_growth (a : Nat) (ha : 1 ≤ a) : ∀ t : Nat, 2 ^ t * a ^ (a * t) ≤ (a + 1) ^ (a * t)
  | 0 => by simp
  | t + 1 => by
    have ih := exp_growth a ha t
    have hb := two_pow_le_succ_pow a ha
    calc 2 ^ (t + 1) * a ^ (a * (t + 1)) = (2 ^ t * a ^ (a * t)) * (2 * a ^ a) := by
          rw [Nat.mul_succ, Nat.pow_add a (a * t) a, Nat.pow_succ 2 t]
          simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ (a + 1) ^ (a * t) * (a + 1) ^ a := Nat.mul_le_mul ih hb
      _ = (a + 1) ^ (a * (t + 1)) := by rw [Nat.mul_succ, Nat.pow_add]

theorem no_poly_domination (a b C J : Nat) (hab : a < b)
    (h : ∀ m : Nat, b ^ m ≤ C * (m + 1) ^ J * a ^ m) : False := by
  cases a with
  | zero =>
    have h1 := h 1
    simp at h1
    omega
  | succ c =>
    have ha : 1 ≤ c + 1 := Nat.succ_pos c
    have hm := h ((c + 1) * (2 * (C * ((2 * (c + 1)) ^ J * (2 * J + 1) ^ J))))
    have hgrow := exp_growth (c + 1) ha (2 * (C * ((2 * (c + 1)) ^ J * (2 * J + 1) ^ J)))
    generalize hK : (2 * (c + 1)) ^ J * (2 * J + 1) ^ J = K at hm hgrow
    generalize hq : C * K = q at hm hgrow
    have hb : (c + 1 + 1) ^ ((c + 1) * (2 * q)) ≤ b ^ ((c + 1) * (2 * q)) :=
      Nat.pow_le_pow_left hab _
    have hpoly : ((c + 1) * (2 * q) + 1) ^ J ≤ K * 2 ^ q := by
      have := sublinear_poly J (2 * (c + 1)) q 0 (by omega)
      rw [hK] at this
      have e : (c + 1) * (2 * q) = 2 * (c + 1) * q + 0 := by
        simp only [Nat.add_zero, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      rw [e]; exact this
    have hqq : q < 2 ^ q := Nat.lt_of_lt_of_le (Nat.lt_succ_self q) (succ_le_two_pow q)
    have hapos : 0 < (c + 1) ^ ((c + 1) * (2 * q)) := Nat.pow_pos ha
    have hc1 : 2 ^ (2 * q) * (c + 1) ^ ((c + 1) * (2 * q))
        ≤ C * (K * 2 ^ q) * (c + 1) ^ ((c + 1) * (2 * q)) := by
      calc 2 ^ (2 * q) * (c + 1) ^ ((c + 1) * (2 * q))
          ≤ b ^ ((c + 1) * (2 * q)) := Nat.le_trans hgrow hb
        _ ≤ C * ((c + 1) * (2 * q) + 1) ^ J * (c + 1) ^ ((c + 1) * (2 * q)) := hm
        _ ≤ C * (K * 2 ^ q) * (c + 1) ^ ((c + 1) * (2 * q)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly)
    have hc2 : 2 ^ (2 * q) ≤ C * (K * 2 ^ q) := Nat.le_of_mul_le_mul_right hc1 hapos
    have hc3 : C * (K * 2 ^ q) < 2 ^ q * 2 ^ q := by
      rw [← Nat.mul_assoc, hq]
      exact Nat.mul_lt_mul_of_pos_right hqq (Nat.pow_pos (by decide))
    have hc4 : 2 ^ q * 2 ^ q = 2 ^ (2 * q) := by rw [← Nat.pow_add]; congr 1; omega
    omega

def IsMultRate (ns : List Nat) (f1 f2 C J : Nat) : Prop :=
  ∀ m : Nat,
    multinomial (scaleL m ns) * f2 ^ m ≤ C * (m + 1) ^ J * f1 ^ m ∧
    f1 ^ m ≤ C * (m + 1) ^ J * (multinomial (scaleL m ns) * f2 ^ m)

theorem mult_rate_exists (ns : List Nat) :
    IsMultRate ns ((listSum ns) ^ (listSum ns)) (prodPow ns ns)
      ((listSum ns + 1) ^ ns.length) ns.length := by
  intro m
  have hpos : 1 ≤ (listSum ns + 1) ^ ns.length * (m + 1) ^ ns.length :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  constructor
  · calc multinomial (scaleL m ns) * prodPow ns ns ^ m ≤ ((listSum ns) ^ (listSum ns)) ^ m :=
          multiplicative_sanov_upper m ns
      _ = 1 * ((listSum ns) ^ (listSum ns)) ^ m := (Nat.one_mul _).symm
      _ ≤ (listSum ns + 1) ^ ns.length * (m + 1) ^ ns.length * ((listSum ns) ^ (listSum ns)) ^ m :=
          Nat.mul_le_mul_right _ hpos
  · have hlow := multiplicative_sanov_lower m ns
    have hle : m * listSum ns + 1 ≤ (listSum ns + 1) * (m + 1) := by
      rw [Nat.add_one_mul, Nat.mul_add_one, Nat.mul_comm m]; omega
    calc ((listSum ns) ^ (listSum ns)) ^ m
        ≤ (m * listSum ns + 1) ^ ns.length * (multinomial (scaleL m ns) * prodPow ns ns ^ m) := hlow
      _ ≤ ((listSum ns + 1) * (m + 1)) ^ ns.length * (multinomial (scaleL m ns) * prodPow ns ns ^ m) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle _)
      _ = (listSum ns + 1) ^ ns.length * (m + 1) ^ ns.length
            * (multinomial (scaleL m ns) * prodPow ns ns ^ m) := by rw [Nat.mul_pow]

theorem mult_rate_unique (ns : List Nat) (f1 f2 C J : Nat) (hr : IsMultRate ns f1 f2 C J) :
    f1 * prodPow ns ns = (listSum ns) ^ (listSum ns) * f2 := by
  have hex := mult_rate_exists ns
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro hlt
    apply no_poly_domination ((listSum ns) ^ (listSum ns) * f2) (f1 * prodPow ns ns)
      (C * (listSum ns + 1) ^ ns.length) (J + ns.length) hlt
    intro m
    have h1 := (hr m).2
    have h2 := (hex m).1
    calc (f1 * prodPow ns ns) ^ m = f1 ^ m * prodPow ns ns ^ m := Nat.mul_pow _ _ _
      _ ≤ (C * (m + 1) ^ J * (multinomial (scaleL m ns) * f2 ^ m)) * prodPow ns ns ^ m :=
          Nat.mul_le_mul_right _ h1
      _ = C * (m + 1) ^ J * f2 ^ m * (multinomial (scaleL m ns) * prodPow ns ns ^ m) := by
          simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ C * (m + 1) ^ J * f2 ^ m * ((listSum ns + 1) ^ ns.length * (m + 1) ^ ns.length
            * ((listSum ns) ^ (listSum ns)) ^ m) := Nat.mul_le_mul_left _ h2
      _ = C * (listSum ns + 1) ^ ns.length * (m + 1) ^ (J + ns.length)
            * ((listSum ns) ^ (listSum ns) * f2) ^ m := by
          rw [Nat.pow_add, Nat.mul_pow]
          simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  · apply Nat.le_of_not_lt
    intro hlt
    apply no_poly_domination (f1 * prodPow ns ns) ((listSum ns) ^ (listSum ns) * f2)
      (C * (listSum ns + 1) ^ ns.length) (J + ns.length) hlt
    intro m
    have h1 := (hr m).1
    have h2 := (hex m).2
    calc ((listSum ns) ^ (listSum ns) * f2) ^ m
        = ((listSum ns) ^ (listSum ns)) ^ m * f2 ^ m := Nat.mul_pow _ _ _
      _ ≤ ((listSum ns + 1) ^ ns.length * (m + 1) ^ ns.length
            * (multinomial (scaleL m ns) * prodPow ns ns ^ m)) * f2 ^ m := Nat.mul_le_mul_right _ h2
      _ = (listSum ns + 1) ^ ns.length * (m + 1) ^ ns.length * prodPow ns ns ^ m
            * (multinomial (scaleL m ns) * f2 ^ m) := by
          simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ (listSum ns + 1) ^ ns.length * (m + 1) ^ ns.length * prodPow ns ns ^ m
            * (C * (m + 1) ^ J * f1 ^ m) := Nat.mul_le_mul_left _ h1
      _ = C * (listSum ns + 1) ^ ns.length * (m + 1) ^ (J + ns.length)
            * (f1 * prodPow ns ns) ^ m := by
          rw [Nat.pow_add, Nat.mul_pow]
          simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem binary_instance :
    multinomial (scaleL 3 [1, 2]) * (prodPow [1, 2] [1, 2]) ^ 3 ≤ ((listSum [1, 2]) ^ (listSum [1, 2])) ^ 3
    ∧ ((listSum [1, 2]) ^ (listSum [1, 2])) ^ 3
      ≤ (3 * listSum [1, 2] + 1) ^ 2 * (multinomial (scaleL 3 [1, 2]) * (prodPow [1, 2] [1, 2]) ^ 3) := by
  decide

end DiscreteMath.Statistical.MultiplicativeSanov
