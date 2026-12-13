-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  BitmaskBridge.lean
  100% Axiom-Free (`0` Classical.choice, `0` propext, `0` Quot.sound, `0` sorryAx, `0` Lean.ofReduceBool)
  reflective kernel checkers bridging fast pure-kernel `rfl` Boolean evaluation to the universal
  mathematical theorems in `CoreTheorems.lean`.
-/

import HoffmanDelsarte.CoreTheorems

namespace HoffmanDelsarte

/-! ### Part 1: Bounded Universal `Bool` Reflectors (0 Axioms) -/

def allN : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allN n p && p n

theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem allN_spec {n : Nat} {p : Nat → Bool} (h : allN n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    have hprev := bool_and_left h
    have hlast := bool_and_right h
    intro i hi
    cases n_lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact ih hprev i hlt
    | inr heq => exact heq ▸ hlast

theorem allN2_spec {m n : Nat} {p : Nat → Nat → Bool}
    (h : allN m (fun i => allN n (fun j => p i j)) = true) :
    ∀ i, i < m → ∀ j, j < n → p i j = true :=
  fun i hi => allN_spec (allN_spec h i hi)

theorem allN_lt_spec {n : Nat} {p : Nat → Nat → Bool}
    (h : allN n (fun i => allN i (fun j => p i j)) = true) :
    ∀ i, i < n → ∀ j, j < i → p i j = true :=
  fun i hi => allN_spec (allN_spec h i hi)

theorem nat_lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  unfold Nat.blt at h
  exact Nat.le_of_ble_eq_true h

/-! ### Part 2: Bitmask Adjacency & Exact Popcount / Dot-Product Bridge (0 Axioms) -/

/-- Structural right shift by `k` bits: `shr1 (k+1) m = shr1 k (m / 2)` definitionally! -/
def shr1 : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m => shr1 k (m / 2)

def bitAtN (m k : Nat) : Nat := shr1 k m % 2
def bitAt (m k : Nat) : Int := Int.ofNat (bitAtN m k)
def bitAtB (m k : Nat) : Bool := Nat.beq (bitAtN m k) 1

def adjOfMask (mask : Nat → Nat) (i j : Nat) : Int := bitAt (mask i) j

theorem bitAtN_zero_or_one (m k : Nat) : bitAtN m k = 0 ∨ bitAtN m k = 1 := by
  unfold bitAtN
  have hlt : shr1 k m % 2 < 2 := Nat.mod_lt (shr1 k m) (Nat.succ_pos 1)
  cases hm : shr1 k m % 2 with
  | zero => exact Or.inl rfl
  | succ r =>
    cases r with
    | zero => exact Or.inr rfl
    | succ r' =>
      rw [hm] at hlt
      exact False.elim (Nat.not_succ_le_zero r' (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hlt)))

theorem bitAt_binary (m k : Nat) : bitAt m k = 0 ∨ bitAt m k = 1 :=
  match bitAtN_zero_or_one m k with
  | Or.inl h0 => Or.inl (congrArg Int.ofNat h0)
  | Or.inr h1 => Or.inr (congrArg Int.ofNat h1)

theorem bitAt_nonneg (m k : Nat) : 0 ≤ bitAt m k :=
  z_ofNat_nonneg (bitAtN m k)

theorem bitAt_eq_of_bitAtB_eq {m1 k1 m2 k2 : Nat}
    (h : (bitAtB m1 k1 == bitAtB m2 k2) = true) : bitAt m1 k1 = bitAt m2 k2 := by
  cases bitAtN_zero_or_one m1 k1 with
  | inl h1 =>
    cases bitAtN_zero_or_one m2 k2 with
    | inl h2 => exact congrArg Int.ofNat (h1.trans h2.symm)
    | inr h2 =>
      unfold bitAtB at h
      rw [h1, h2] at h
      exact Bool.noConfusion h
  | inr h1 =>
    cases bitAtN_zero_or_one m2 k2 with
    | inl h2 =>
      unfold bitAtB at h
      rw [h1, h2] at h
      exact Bool.noConfusion h
    | inr h2 => exact congrArg Int.ofNat (h1.trans h2.symm)

theorem bitAt_eq_zero_of_false {m k : Nat} (h : bitAtB m k = false) : bitAt m k = 0 := by
  cases bitAtN_zero_or_one m k with
  | inl h0 => exact congrArg Int.ofNat h0
  | inr h1 =>
    unfold bitAtB at h
    rw [h1] at h
    exact Bool.noConfusion h

theorem bitAt_eq_one_of_true {m k : Nat} (h : bitAtB m k = true) : bitAt m k = 1 := by
  cases bitAtN_zero_or_one m k with
  | inl h0 =>
    unfold bitAtB at h
    rw [h0] at h
    exact Bool.noConfusion h
  | inr h1 => exact congrArg Int.ofNat h1

theorem sumN_shift (n : Nat) (f : Nat → Int) :
    sumN (n + 1) f = f 0 + sumN n (fun t => f (t + 1)) := by
  induction n with
  | zero => exact (z_zero_add (f 0)).trans (z_add_zero (f 0)).symm
  | succ k ih =>
    change sumN (k + 1) f + f (k + 1) = f 0 + (sumN k (fun t => f (t + 1)) + f (k + 1))
    rw [ih, z_add_assoc]

def pop1 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => (m % 2) + pop1 n (m / 2)

def dot1 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (a % 2) * (b % 2) + dot1 n (a / 2) (b / 2)

/-- Radix-4 unrolled popcount (4x lower recursion depth, identical value to `pop1`). -/
def popBits : Nat → Nat → Nat
  | 0, _ => 0
  | 1, m => m % 2
  | 2, m => m % 2 + (m / 2) % 2
  | 3, m => m % 2 + (m / 2) % 2 + (m / 2 / 2) % 2
  | n + 4, m =>
    let m1 := m / 2
    let m2 := m1 / 2
    let m3 := m2 / 2
    let m4 := m3 / 2
    (m % 2 + m1 % 2 + m2 % 2 + m3 % 2) + popBits n m4

/-- Radix-4 unrolled bit-dot product (4x lower recursion depth, identical value to `dot1`). -/
def dotBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | 1, a, b => (a % 2) * (b % 2)
  | 2, a, b => (a % 2) * (b % 2) + ((a / 2) % 2) * ((b / 2) % 2)
  | 3, a, b =>
    (a % 2) * (b % 2) + ((a / 2) % 2) * ((b / 2) % 2) + ((a / 2 / 2) % 2) * ((b / 2 / 2) % 2)
  | n + 4, a, b =>
    let a1 := a / 2; let b1 := b / 2
    let a2 := a1 / 2; let b2 := b1 / 2
    let a3 := a2 / 2; let b3 := b2 / 2
    let a4 := a3 / 2; let b4 := b3 / 2
    ((a % 2) * (b % 2) + (a1 % 2) * (b1 % 2) + (a2 % 2) * (b2 % 2) + (a3 % 2) * (b3 % 2)) +
      dotBits n a4 b4

theorem pop1_eq_sumN (n m : Nat) : Int.ofNat (pop1 n m) = sumN n (fun t => bitAt m t) := by
  induction n generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [sumN_shift]
    change Int.ofNat ((m % 2) + pop1 k (m / 2)) =
           Int.ofNat (m % 2) + sumN k (fun t => bitAt (m / 2) t)
    rw [z_ofNat_add, ih (m / 2)]

theorem dot1_eq_sumN (n a b : Nat) :
    Int.ofNat (dot1 n a b) = sumN n (fun t => bitAt a t * bitAt b t) := by
  induction n generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [sumN_shift]
    change Int.ofNat ((a % 2) * (b % 2) + dot1 k (a / 2) (b / 2)) =
           Int.ofNat (a % 2) * Int.ofNat (b % 2) + sumN k (fun t => bitAt (a / 2) t * bitAt (b / 2) t)
    rw [z_ofNat_add, z_ofNat_mul, ih (a / 2) (b / 2)]

/-- Strong induction helper (0 axioms) to prove `popBits = pop1` and `dotBits = dot1`. -/
theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ k, k < n → P k) → P n) (n : Nat) : P n := by
  have aux : ∀ m, ∀ k, k < m → P k := by
    intro m
    induction m with
    | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
    | succ m' ih =>
      intro k hk
      cases n_lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
      | inl hlt => exact ih k hlt
      | inr heq => exact heq ▸ h m' ih
  exact aux (n + 1) n (Nat.lt_succ_self n)

theorem popBits_eq_pop1 (n : Nat) : ∀ m, popBits n m = pop1 n m := by
  apply nat_strong_ind (P := fun n => ∀ m, popBits n m = pop1 n m)
  intro n ih m
  cases n with
  | zero => rfl
  | succ n1 =>
    cases n1 with
    | zero => rfl
    | succ n2 =>
      cases n2 with
      | zero => rfl
      | succ n3 =>
        cases n3 with
        | zero =>
          change m % 2 + (m / 2) % 2 + (m / 2 / 2) % 2 = m % 2 + ((m / 2) % 2 + ((m / 2 / 2) % 2 + 0))
          rw [Nat.add_assoc]; rfl
        | succ n4 =>
          change (m % 2 + (m / 2) % 2 + (m / 2 / 2) % 2 + (m / 2 / 2 / 2) % 2) + popBits n4 (m / 2 / 2 / 2 / 2) =
                 m % 2 + ((m / 2) % 2 + ((m / 2 / 2) % 2 + ((m / 2 / 2 / 2) % 2 + pop1 n4 (m / 2 / 2 / 2 / 2))))
          have hlt : n4 < n4 + 4 :=
            Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self n4)))
          rw [ih n4 hlt (m / 2 / 2 / 2 / 2), Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

theorem dotBits_eq_dot1 (n : Nat) : ∀ a b, dotBits n a b = dot1 n a b := by
  apply nat_strong_ind (P := fun n => ∀ a b, dotBits n a b = dot1 n a b)
  intro n ih a b
  cases n with
  | zero => rfl
  | succ n1 =>
    cases n1 with
    | zero => rfl
    | succ n2 =>
      cases n2 with
      | zero => rfl
      | succ n3 =>
        cases n3 with
        | zero =>
          change (a % 2) * (b % 2) + ((a / 2) % 2) * ((b / 2) % 2) + ((a / 2 / 2) % 2) * ((b / 2 / 2) % 2) =
                 (a % 2) * (b % 2) + (((a / 2) % 2) * ((b / 2) % 2) + (((a / 2 / 2) % 2) * ((b / 2 / 2) % 2) + 0))
          rw [Nat.add_assoc]; rfl
        | succ n4 =>
          change ((a % 2) * (b % 2) + ((a / 2) % 2) * ((b / 2) % 2) +
                  ((a / 2 / 2) % 2) * ((b / 2 / 2) % 2) + ((a / 2 / 2 / 2) % 2) * ((b / 2 / 2 / 2) % 2)) +
                  dotBits n4 (a / 2 / 2 / 2 / 2) (b / 2 / 2 / 2 / 2) =
                 (a % 2) * (b % 2) + (((a / 2) % 2) * ((b / 2) % 2) +
                  (((a / 2 / 2) % 2) * ((b / 2 / 2) % 2) +
                   (((a / 2 / 2 / 2) % 2) * ((b / 2 / 2 / 2) % 2) + dot1 n4 (a / 2 / 2 / 2 / 2) (b / 2 / 2 / 2 / 2))))
          have hlt : n4 < n4 + 4 :=
            Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self n4)))
          rw [ih n4 hlt (a / 2 / 2 / 2 / 2) (b / 2 / 2 / 2 / 2), Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

theorem popBits_eq_sumN (n m : Nat) : Int.ofNat (popBits n m) = sumN n (fun t => bitAt m t) :=
  (congrArg Int.ofNat (popBits_eq_pop1 n m)).trans (pop1_eq_sumN n m)

theorem dotBits_eq_sumN (n a b : Nat) :
    Int.ofNat (dotBits n a b) = sumN n (fun t => bitAt a t * bitAt b t) :=
  (congrArg Int.ofNat (dotBits_eq_dot1 n a b)).trans (dot1_eq_sumN n a b)

/-! ### Part 3: Fast SRG Reflective Checker (Only `n*(n-1)/2` Pairs!) -/

def checkSRGMask (n k lam mu : Nat) (mask : Nat → Nat) : Bool :=
  allN n (fun i =>
    !(bitAtB (mask i) i) &&
    Nat.beq (popBits n (mask i)) k &&
    allN i (fun j =>
      (bitAtB (mask i) j == bitAtB (mask j) i) &&
      Nat.beq (dotBits n (mask i) (mask j)) (if bitAtB (mask i) j then lam else mu)))

theorem isSRG_of_checkSRGMask {n k lam mu : Nat} {mask : Nat → Nat}
    (h : checkSRGMask n k lam mu mask = true) : IsSRG n k lam mu (adjOfMask mask) := by
  have hall : ∀ i, i < n →
      (!(bitAtB (mask i) i) && Nat.beq (popBits n (mask i)) k &&
        allN i (fun j => (bitAtB (mask i) j == bitAtB (mask j) i) &&
          Nat.beq (dotBits n (mask i) (mask j)) (if bitAtB (mask i) j then lam else mu))) = true :=
    allN_spec h
  have hloopless : ∀ i, i < n → adjOfMask mask i i = 0 := by
    intro i hi
    have h1 := bool_and_left (bool_and_left (hall i hi))
    cases hb : bitAtB (mask i) i with
    | false => exact bitAt_eq_zero_of_false hb
    | true => rw [hb] at h1; exact Bool.noConfusion h1
  have hreg : ∀ i, i < n → sumN n (fun j => adjOfMask mask i j) = Int.ofNat k := by
    intro i hi
    have h1 := bool_and_right (bool_and_left (hall i hi))
    have heq := Nat.eq_of_beq_eq_true h1
    exact (popBits_eq_sumN n (mask i)).symm.trans (congrArg Int.ofNat heq)
  have hsym_lt : ∀ i, i < n → ∀ j, j < i → adjOfMask mask i j = adjOfMask mask j i := by
    intro i hi j hj
    have hpair := allN_spec (bool_and_right (hall i hi)) j hj
    exact bitAt_eq_of_bitAtB_eq (bool_and_left hpair)
  have hsym : IsSymm n (adjOfMask mask) := by
    intro i hi j hj
    cases n_lt_or_ge i j with
    | inl hij => exact (hsym_lt j hj i hij).symm
    | inr hji =>
      cases n_lt_or_eq_of_le hji with
      | inl hlt => exact hsym_lt i hi j hlt
      | inr heq => rw [heq]
  have hdot_lt : ∀ i, i < n → ∀ j, j < i →
      matMul n (adjOfMask mask) (adjOfMask mask) i j =
      if bitAtB (mask i) j then Int.ofNat lam else Int.ofNat mu := by
    intro i hi j hj
    have hpair := allN_spec (bool_and_right (hall i hi)) j hj
    have heq := Nat.eq_of_beq_eq_true (bool_and_right hpair)
    have hmat : matMul n (adjOfMask mask) (adjOfMask mask) i j = Int.ofNat (dotBits n (mask i) (mask j)) := by
      unfold matMul
      rw [dotBits_eq_sumN]
      apply sumN_congr; intro t ht
      change adjOfMask mask i t * adjOfMask mask t j = bitAt (mask i) t * bitAt (mask j) t
      rw [hsym t ht j (Nat.lt_trans hj hi)]
      rfl
    rw [hmat, heq]
    cases bitAtB (mask i) j <;> rfl
  refine ⟨hsym, hreg, ?_⟩
  intro i hi j hj
  -- Three cases: j < i, i = j, i < j
  cases n_lt_or_ge i j with
  | inl hij =>
    have hne : i ≠ j := fun h' => n_lt_irrefl i (h' ▸ hij)
    have hsym_mat : matMul n (adjOfMask mask) (adjOfMask mask) i j =
                    matMul n (adjOfMask mask) (adjOfMask mask) j i := by
      unfold matMul
      apply sumN_congr; intro t ht
      rw [hsym i hi t ht, hsym t ht j hj, z_mul_comm]
    rw [hsym_mat, hdot_lt j hj i hij, delta_ne hne, z_mul_zero, z_zero_add, hsym i hi j hj]
    cases hb : bitAtB (mask j) i with
    | true =>
      have ha1 : adjOfMask mask j i = 1 := bitAt_eq_one_of_true hb
      rw [ha1, z_mul_one, z_sub_eq, z_add_assoc, z_neg_add, z_add_zero]
      rfl
    | false =>
      have ha0 : adjOfMask mask j i = 0 := bitAt_eq_zero_of_false hb
      rw [ha0, z_mul_zero, z_zero_add]
      rfl
  | inr hji =>
    cases n_lt_or_eq_of_le hji with
    | inl hlt =>
      have hne : i ≠ j := fun h' => n_lt_irrefl i (h' ▸ hlt)
      rw [hdot_lt i hi j hlt, delta_ne hne, z_mul_zero, z_zero_add]
      cases hb : bitAtB (mask i) j with
      | true =>
        have ha1 : adjOfMask mask i j = 1 := bitAt_eq_one_of_true hb
        rw [ha1, z_mul_one, z_sub_eq, z_add_assoc, z_neg_add, z_add_zero]
        rfl
      | false =>
        have ha0 : adjOfMask mask i j = 0 := bitAt_eq_zero_of_false hb
        rw [ha0, z_mul_zero, z_zero_add]
        rfl
    | inr heq =>
      rw [heq, delta_self, hloopless i hi, z_mul_one, z_mul_zero, z_add_zero,
          z_sub_eq, z_add_assoc, z_neg_add, z_add_zero]
      unfold matMul
      have hsq : sumN n (fun t => adjOfMask mask i t * adjOfMask mask t i) =
                 sumN n (fun t => adjOfMask mask i t) := by
        apply sumN_congr; intro t ht
        rw [hsym t ht i hi]
        cases bitAt_binary (mask i) t with
        | inl h0 => change bitAt (mask i) t * bitAt (mask i) t = bitAt (mask i) t; rw [h0]; rfl
        | inr h1 => change bitAt (mask i) t * bitAt (mask i) t = bitAt (mask i) t; rw [h1]; rfl
      rw [hsq, hreg i hi]

/-! ### Part 4: Independent Set Witness Checker (0 Axioms) -/

def checkIndepWitness (n targetSize : Nat) (mask : Nat → Nat) (witMask : Nat) : Bool :=
  Nat.beq (popBits n witMask) targetSize &&
  allN n (fun i => allN n (fun j => !(bitAtB witMask i && bitAtB witMask j && bitAtB (mask i) j)))

theorem indepWitness_of_check {n targetSize : Nat} {mask : Nat → Nat} {witMask : Nat}
    (h : checkIndepWitness n targetSize mask witMask = true) :
    IsIndepIndicator n (adjOfMask mask) (fun i => bitAt witMask i) ∧
    cardNat n (fun i => bitAt witMask i) = targetSize := by
  have hcardB := bool_and_left h
  have hindB := bool_and_right h
  have hbin : IsBinaryVec n (fun i => bitAt witMask i) := fun i _ => bitAt_binary witMask i
  have hind : IsIndepIndicator n (adjOfMask mask) (fun i => bitAt witMask i) := by
    refine ⟨hbin, ?_⟩
    intro i hi j hj hne
    have hchk := allN2_spec hindB i hi j hj
    have ha : bitAtB (mask i) j = true := by
      cases hb : bitAtB (mask i) j with
      | true => rfl
      | false => exact False.elim (hne (bitAt_eq_zero_of_false hb))
    rw [ha] at hchk
    cases hwi : bitAtB witMask i with
    | false =>
      change bitAt witMask i * bitAt witMask j = 0
      rw [bitAt_eq_zero_of_false hwi, z_zero_mul]
    | true =>
      cases hwj : bitAtB witMask j with
      | false =>
        change bitAt witMask i * bitAt witMask j = 0
        rw [bitAt_eq_zero_of_false hwj, z_mul_zero]
      | true => rw [hwi, hwj] at hchk; exact Bool.noConfusion hchk
  refine ⟨hind, ?_⟩
  have heq_nat : popBits n witMask = targetSize := Nat.eq_of_beq_eq_true hcardB
  have hsum : Int.ofNat (cardNat n (fun i => bitAt witMask i)) = Int.ofNat targetSize := by
    rw [cardNat_eq_sumN hbin, ← popBits_eq_sumN n witMask, heq_nat]
  exact Int.ofNat.inj hsum

/-! ### Part 5: Checkers for Gram+DD, Lovasz SDP, Poly-SOS3, Bipartite, and Automorphisms -/

def checkSymmInt (n : Nat) (M : Nat → Nat → Int) : Bool :=
  allN n (fun i => allN i (fun j => zLeB (M i j) (M j i) && zLeB (M j i) (M i j)))

theorem isSymm_of_checkSymmInt {n : Nat} {M : Nat → Nat → Int}
    (h : checkSymmInt n M = true) : IsSymm n M := by
  intro i hi j hj
  cases n_lt_or_ge i j with
  | inl hij => exact (z_eq_of_zEqB (allN_lt_spec h j hj i hij)).symm
  | inr hji =>
    cases n_lt_or_eq_of_le hji with
    | inl hlt => exact z_eq_of_zEqB (allN_lt_spec h i hi j hlt)
    | inr heq => rw [heq]

def checkDiagDom (n : Nat) (R : Nat → Nat → Int) : Bool :=
  checkSymmInt n R &&
  allN n (fun i => zLeB (sumN n (fun j => zAbs (offDiag R i j))) (R i i))

theorem isDiagDom_of_checkDiagDom {n : Nat} {R : Nat → Nat → Int}
    (h : checkDiagDom n R = true) : IsDiagDom n R :=
  ⟨isSymm_of_checkSymmInt (bool_and_left h),
   fun i hi => z_le_of_zLeB (allN_spec (bool_and_right h) i hi)⟩

def checkGramDD (n r D a b c : Nat) (mask : Nat → Nat) (U R : Nat → Nat → Int) : Bool :=
  checkDiagDom n R &&
  allN n (fun i => allN n (fun j =>
    let lhs := Int.ofNat (D * D) * (Int.ofNat a * adjOfMask mask i j + Int.ofNat b * delta i j - Int.ofNat c)
    let rhs := sumN r (fun t => U t i * U t j) + R i j
    zLeB lhs rhs && zLeB rhs lhs))

theorem hoffman_of_checkGramDD {n r D a b c : Nat} {mask : Nat → Nat} {U R : Nat → Nat → Int}
    (hD : 0 < D) (h : checkGramDD n r D a b c mask U R = true)
    {x : Nat → Int} (hind : IsIndepIndicator n (adjOfMask mask) x) :
    c * cardNat n x ≤ b :=
  hoffman_gram_dd_universal hD (isDiagDom_of_checkDiagDom (bool_and_left h))
    (fun i hi j hj => z_eq_of_zEqB (allN2_spec (bool_and_right h) i hi j hj)) hind

def checkLovaszGramDD (n r D p q : Nat) (mask : Nat → Nat) (Y U R : Nat → Nat → Int) : Bool :=
  allN n (fun i => allN n (fun j =>
    bitAtB (mask i) j || (zLeB (Y i j) 0 && zLeB 0 (Y i j)))) &&
  checkDiagDom n R &&
  allN n (fun i => allN n (fun j =>
    let lhs := Int.ofNat (D * D) * (Int.ofNat p * delta i j - Int.ofNat q + Y i j)
    let rhs := sumN r (fun t => U t i * U t j) + R i j
    zLeB lhs rhs && zLeB rhs lhs))

theorem lovasz_of_checkLovaszGramDD {n r D p q : Nat} {mask : Nat → Nat} {Y U R : Nat → Nat → Int}
    (hD : 0 < D) (h : checkLovaszGramDD n r D p q mask Y U R = true)
    {x : Nat → Int} (hind : IsIndepIndicator n (adjOfMask mask) x) :
    q * cardNat n x ≤ p := by
  have hsuppB := bool_and_left (bool_and_left h)
  have hddB := bool_and_right (bool_and_left h)
  have heqB := bool_and_right h
  have hsupp : ∀ i, i < n → ∀ j, j < n → adjOfMask mask i j = 0 → Y i j = 0 := by
    intro i hi j hj hA0
    have hchk := allN2_spec hsuppB i hi j hj
    cases hb : bitAtB (mask i) j with
    | true =>
      have h1 := bitAt_eq_one_of_true hb
      have h10 : (1 : Int) = 0 := h1.symm.trans hA0
      exact False.elim (Nat.noConfusion (Int.ofNat.inj h10))
    | false =>
      rw [hb] at hchk
      exact z_eq_of_zEqB hchk
  exact lovasz_theta_gram_dd hD hsupp (isDiagDom_of_checkDiagDom hddB)
    (fun i hi j hj => z_eq_of_zEqB (allN2_spec heqB i hi j hj)) hind

def checkPolySOS3 (n D a b c w1 w2 w3 : Nat) (mask : Nat → Nat) (B1 B2 B3 : Nat → Nat → Int) : Bool :=
  checkSymmInt n B1 && checkSymmInt n B2 && checkSymmInt n B3 &&
  allN n (fun i => allN (i + 1) (fun j =>
    let lhs := Int.ofNat D * (Int.ofNat a * adjOfMask mask i j + Int.ofNat b * delta i j - Int.ofNat c)
    let rhs := Int.ofNat w1 * matMul n B1 B1 i j +
               Int.ofNat w2 * matMul n B2 B2 i j +
               Int.ofNat w3 * matMul n B3 B3 i j
    zLeB lhs rhs && zLeB rhs lhs)) &&
  allN n (fun i => allN i (fun j => bitAtB (mask i) j == bitAtB (mask j) i))

theorem hoffman_of_checkPolySOS3 {n D a b c w1 w2 w3 : Nat} {mask : Nat → Nat}
    {B1 B2 B3 : Nat → Nat → Int}
    (hD : 0 < D) (h : checkPolySOS3 n D a b c w1 w2 w3 mask B1 B2 B3 = true)
    {x : Nat → Int} (hind : IsIndepIndicator n (adjOfMask mask) x) :
    c * cardNat n x ≤ b := by
  have h1234 := bool_and_left h
  have hsymA_b := bool_and_right h
  have h123 := bool_and_left h1234
  have heqB := bool_and_right h1234
  have h12 := bool_and_left h123
  have hs3 := isSymm_of_checkSymmInt (bool_and_right h123)
  have hs1 := isSymm_of_checkSymmInt (bool_and_left h12)
  have hs2 := isSymm_of_checkSymmInt (bool_and_right h12)
  have hsymA : IsSymm n (adjOfMask mask) := by
    intro i hi j hj
    cases n_lt_or_ge i j with
    | inl hij => exact (bitAt_eq_of_bitAtB_eq (allN_lt_spec hsymA_b j hj i hij)).symm
    | inr hji =>
      cases n_lt_or_eq_of_le hji with
      | inl hlt => exact bitAt_eq_of_bitAtB_eq (allN_lt_spec hsymA_b i hi j hlt)
      | inr heq => rw [heq]
  have hsymSq : ∀ (B : Nat → Nat → Int), IsSymm n B → IsSymm n (matMul n B B) := by
    intro B hsB i hi j hj
    unfold matMul
    apply sumN_congr; intro t ht
    rw [hsB i hi t ht, hsB t ht j hj, z_mul_comm]
  exact hoffman_poly_sos3_universal hD hs1 hs2 hs3 (fun i hi j hj => by
    cases n_lt_or_ge i j with
    | inl hij =>
      have hle : i < j + 1 := Nat.lt_succ_of_lt hij
      have hji := z_eq_of_zEqB (allN_spec (allN_spec heqB j hj) i hle)
      rw [hsymA i hi j hj, delta_symm i j,
          hsymSq B1 hs1 i hi j hj, hsymSq B2 hs2 i hi j hj, hsymSq B3 hs3 i hi j hj]
      exact hji
    | inr hji =>
      have hle : j < i + 1 := Nat.succ_le_succ hji
      exact z_eq_of_zEqB (allN_spec (allN_spec heqB i hi) j hle)) hind

def checkGraphAut (n : Nat) (mask : Nat → Nat) (g gInv : Nat → Nat) : Bool :=
  allN n (fun i =>
    Nat.blt (g i) n && Nat.blt (gInv i) n &&
    Nat.beq (gInv (g i)) i && Nat.beq (g (gInv i)) i) &&
  allN n (fun i => allN n (fun j => bitAtB (mask (g i)) (g j) == bitAtB (mask i) j))

theorem isGraphAut_of_check {n : Nat} {mask : Nat → Nat} {g gInv : Nat → Nat}
    (h : checkGraphAut n mask g gInv = true) : IsGraphAut n (adjOfMask mask) g gInv := by
  have hbij := bool_and_left h
  have hpres := bool_and_right h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact nat_lt_of_blt (bool_and_left (bool_and_left (bool_and_left (allN_spec hbij i hi))))
  · intro i hi; exact nat_lt_of_blt (bool_and_right (bool_and_left (bool_and_left (allN_spec hbij i hi))))
  · intro i hi; exact Nat.eq_of_beq_eq_true (bool_and_right (bool_and_left (allN_spec hbij i hi)))
  · intro i hi; exact Nat.eq_of_beq_eq_true (bool_and_right (allN_spec hbij i hi))
  · intro i hi j hj; exact bitAt_eq_of_bitAtB_eq (allN2_spec hpres i hi j hj)

def checkWalkToZero (n maxDepth : Nat) (g1 g2 step : Nat → Nat) : Bool :=
  allN n (fun v => Nat.beq (walkN g1 g2 step maxDepth v) 0)

theorem walkToZero_of_check {n maxDepth : Nat} {g1 g2 step : Nat → Nat}
    (h : checkWalkToZero n maxDepth g1 g2 step = true) :
    ∀ v, v < n → walkN g1 g2 step maxDepth v = 0 :=
  fun v hv => Nat.eq_of_beq_eq_true (allN_spec h v hv)

def checkBipartiteReg (m k : Nat) (mask : Nat → Nat) : Bool :=
  allN m (fun i =>
    Nat.beq (popBits m (shr1 m (mask i))) k) &&
  allN m (fun j =>
    let colSum := sumN m (fun i => adjOfMask mask i (m + j))
    zLeB colSum (Int.ofNat k) && zLeB (Int.ofNat k) colSum)

theorem shr1_add (a b m : Nat) : shr1 (a + b) m = shr1 b (shr1 a m) := by
  induction a generalizing m with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    have h1 : (k + 1) + b = (k + b) + 1 :=
      (Nat.add_assoc k 1 b).trans ((congrArg (k + ·) (Nat.add_comm 1 b)).trans (Nat.add_assoc k b 1).symm)
    rw [h1]
    change shr1 (k + b) (m / 2) = shr1 b (shr1 k (m / 2))
    exact ih (m / 2)

theorem bipartite_of_check {m k : Nat} {mask : Nat → Nat}
    (hk : 0 < k) (h : checkBipartiteReg m k mask = true)
    {x : Nat → Int} (hind : IsIndepIndicator (m + m) (adjOfMask mask) x) :
    cardNat (m + m) x ≤ m := by
  have hL_b := bool_and_left h
  have hR_b := bool_and_right h
  apply bipartite_regular_universal hk
  · intro i _ j _; exact bitAt_nonneg (mask i) j
  · intro i hi
    have heq := Nat.eq_of_beq_eq_true (allN_spec hL_b i hi)
    have hsum := popBits_eq_sumN m (shr1 m (mask i))
    rw [heq] at hsum
    rw [hsum]
    apply sumN_congr; intro j _
    change bitAt (mask i) (m + j) = bitAt (shr1 m (mask i)) j
    unfold bitAt bitAtN
    rw [shr1_add m j (mask i)]
  · intro j hj
    exact z_eq_of_zEqB (allN_spec hR_b j hj)
  · exact hind

end HoffmanDelsarte
