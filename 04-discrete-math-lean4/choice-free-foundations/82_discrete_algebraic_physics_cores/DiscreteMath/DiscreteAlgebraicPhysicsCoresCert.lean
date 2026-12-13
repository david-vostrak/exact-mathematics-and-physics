-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.RingNormalizer
import DiscreteMath.UmbralDifferences

namespace DiscreteMath.DiscreteAlgebraicPhysicsCoresCert

open DiscreteMath.RingNormalizer
open DiscreteMath.UmbralDifferences (sumTo sumTo_add sumTo_congr)

theorem flipEqTen {α : Sort _} {a b : α} (h : a = b) : b = a := h ▸ rfl

theorem sumTo_zero_const : ∀ n : Nat, sumTo n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [sumTo, sumTo_zero_const n, Int.add_zero]

theorem sumTo_neg_fun (n : Nat) (f : Nat → Int) :
    sumTo n (fun k => - f k) = - sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo, ih]
    int_ring

theorem sumTo_sub_fun (n : Nat) (f g : Nat → Int) :
    sumTo n (fun k => f k - g k) = sumTo n f - sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo, ih]
    int_ring

theorem sumTo_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumTo n (fun k => c * f k) = c * sumTo n f := by
  induction n with
  | zero =>
    simp only [sumTo, Int.mul_zero]
  | succ n ih =>
    simp only [sumTo, ih]
    int_ring

theorem sumTo_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumTo n (fun k => f k * c) = sumTo n f * c := by
  induction n with
  | zero =>
    simp only [sumTo, Int.zero_mul]
  | succ n ih =>
    simp only [sumTo, ih]
    int_ring

theorem sumTo_comm (F : Nat → Nat → Int) : ∀ n m : Nat,
    sumTo n (fun i => sumTo m (fun j => F i j)) =
      sumTo m (fun j => sumTo n (fun i => F i j))
  | 0, m => by
    simp only [sumTo]
    exact flipEqTen (sumTo_zero_const m)
  | n + 1, m => by
    simp only [sumTo]
    rw [sumTo_comm F n m, ← sumTo_add m (fun j => sumTo n (fun i => F i j)) (fun j => F n j)]

theorem sumTo_nonneg (n : Nat) (f : Nat → Int) (h : ∀ k : Nat, k < n → 0 ≤ f k) :
    0 ≤ sumTo n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumTo]
    have h1 : 0 ≤ sumTo n f := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 : 0 ≤ f n := h n (Nat.lt_succ_self n)
    omega

theorem sumTo_eq_zero_of_pointwise (n : Nat) (f : Nat → Int) (h : ∀ k : Nat, k < n → f k = 0) :
    sumTo n f = 0 := by
  rw [sumTo_congr n f (fun _ => 0) h]
  exact sumTo_zero_const n

theorem sumTo_telescope_nat (f : Nat → Int) : ∀ k : Nat,
    sumTo k (fun j => f j - f (j + 1)) = f 0 - f k
  | 0 => by
    simp only [sumTo, Int.sub_self]
  | k + 1 => by
    simp only [sumTo, sumTo_telescope_nat f k]
    int_ring

def diffX2D (f : Int → Int → Int) (x y : Int) : Int :=
  f (x + 1) y - f x y

def diffY2D (f : Int → Int → Int) (x y : Int) : Int :=
  f x (y + 1) - f x y

def streamVelU (psi : Int → Int → Int) (x y : Int) : Int :=
  diffY2D psi x y

def streamVelV (psi : Int → Int → Int) (x y : Int) : Int :=
  - diffX2D psi x y

def div2D (u v : Int → Int → Int) (x y : Int) : Int :=
  diffX2D u x y + diffY2D v x y

def curl2D (u v : Int → Int → Int) (x y : Int) : Int :=
  diffX2D v x y - diffY2D u x y

def laplacian2D (psi : Int → Int → Int) (x y : Int) : Int :=
  diffX2D (diffX2D psi) x y + diffY2D (diffY2D psi) x y

def skewJacobian2D (psi zeta : Int → Int → Int) (x y : Int) : Int :=
  diffX2D psi x y * diffY2D zeta x y - diffY2D psi x y * diffX2D zeta x y

structure VecField3D where
  vx : Int → Int → Int → Int
  vy : Int → Int → Int → Int
  vz : Int → Int → Int → Int

def grad3D (phi : Int → Int → Int → Int) : VecField3D where
  vx x y z := phi (x + 1) y z - phi x y z
  vy x y z := phi x (y + 1) z - phi x y z
  vz x y z := phi x y (z + 1) - phi x y z

def curl3D (A : VecField3D) : VecField3D where
  vx x y z := (A.vz x (y + 1) z - A.vz x y z) - (A.vy x y (z + 1) - A.vy x y z)
  vy x y z := (A.vx x y (z + 1) - A.vx x y z) - (A.vz (x + 1) y z - A.vz x y z)
  vz x y z := (A.vy (x + 1) y z - A.vy x y z) - (A.vx x (y + 1) z - A.vx x y z)

def div3D (B : VecField3D) (x y z : Int) : Int :=
  (B.vx (x + 1) y z - B.vx x y z) +
  (B.vy x (y + 1) z - B.vy x y z) +
  (B.vz x y (z + 1) - B.vz x y z)

theorem diffX2D_diffY2D_comm (f : Int → Int → Int) (x y : Int) :
    diffX2D (diffY2D f) x y = diffY2D (diffX2D f) x y := by
  unfold diffX2D diffY2D
  int_ring


def zeroMatN : Nat → Nat → Int := fun _ _ => 0

def matAddN (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j => A i j + B i j

def matSubN (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j => A i j - B i j

def matSmulN (c : Int) (A : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j => c * A i j

def matMulN (n : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j => sumTo n (fun m => A i m * B m j)

def lieBracketN (n : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  matSubN (matMulN n A B) (matMulN n B A)

def iterAdjointN (n : Nat) (T : Nat → Nat → Int) : Nat → (Nat → Nat → Int) → (Nat → Nat → Int)
  | 0, H => H
  | m + 1, H => lieBracketN n (iterAdjointN n T m H) T

theorem matMulN_assoc (n : Nat) (A B C : Nat → Nat → Int) :
    matMulN n (matMulN n A B) C = matMulN n A (matMulN n B C) := by
  funext i l
  unfold matMulN
  have hL : sumTo n (fun k => sumTo n (fun j => A i j * B j k) * C k l) =
      sumTo n (fun k => sumTo n (fun j => A i j * B j k * C k l)) :=
    sumTo_congr n _ _ (fun k _ => flipEqTen (sumTo_mul_right n (fun j => A i j * B j k) (C k l)))
  have hR : sumTo n (fun j => A i j * sumTo n (fun k => B j k * C k l)) =
      sumTo n (fun j => sumTo n (fun k => A i j * B j k * C k l)) :=
    sumTo_congr n _ _ (fun j _ => by
      rw [← sumTo_mul_left n (A i j) (fun k => B j k * C k l)]
      exact sumTo_congr n _ _ (fun k _ => by int_ring))
  rw [hL, hR, sumTo_comm (fun k j => A i j * B j k * C k l) n n]

theorem matMulN_add_left (n : Nat) (A B C : Nat → Nat → Int) (i j : Nat) :
    matMulN n (matAddN A B) C i j = matMulN n A C i j + matMulN n B C i j := by
  unfold matMulN matAddN
  rw [← sumTo_add]
  exact sumTo_congr n _ _ (fun m _ => by int_ring)

theorem matMulN_add_right (n : Nat) (A B C : Nat → Nat → Int) (i j : Nat) :
    matMulN n A (matAddN B C) i j = matMulN n A B i j + matMulN n A C i j := by
  unfold matMulN matAddN
  rw [← sumTo_add]
  exact sumTo_congr n _ _ (fun m _ => by int_ring)

theorem matMulN_sub_left (n : Nat) (A B C : Nat → Nat → Int) (i j : Nat) :
    matMulN n (matSubN A B) C i j = matMulN n A C i j - matMulN n B C i j := by
  unfold matMulN matSubN
  rw [← sumTo_sub_fun]
  exact sumTo_congr n _ _ (fun m _ => by int_ring)

theorem matMulN_sub_right (n : Nat) (A B C : Nat → Nat → Int) (i j : Nat) :
    matMulN n A (matSubN B C) i j = matMulN n A B i j - matMulN n A C i j := by
  unfold matMulN matSubN
  rw [← sumTo_sub_fun]
  exact sumTo_congr n _ _ (fun m _ => by int_ring)

theorem matMulN_smul_left (n : Nat) (c : Int) (A B : Nat → Nat → Int) (i j : Nat) :
    matMulN n (matSmulN c A) B i j = c * matMulN n A B i j := by
  unfold matMulN matSmulN
  rw [← sumTo_mul_left]
  exact sumTo_congr n _ _ (fun m _ => by int_ring)

theorem matMulN_smul_right (n : Nat) (c : Int) (A B : Nat → Nat → Int) (i j : Nat) :
    matMulN n A (matSmulN c B) i j = c * matMulN n A B i j := by
  unfold matMulN matSmulN
  rw [← sumTo_mul_left]
  exact sumTo_congr n _ _ (fun m _ => by int_ring)

theorem lie_bracket_jacobi_identity_for_integer_matrix_commutator_all_n (n : Nat) (A B C : Nat → Nat → Int) :
    matAddN (matAddN (lieBracketN n A (lieBracketN n B C))
                     (lieBracketN n B (lieBracketN n C A)))
            (lieBracketN n C (lieBracketN n A B)) = zeroMatN ∧
    lieBracketN n A A = zeroMatN ∧
    lieBracketN n A B = matSmulN (-1) (lieBracketN n B A) ∧
    lieBracketN n (matAddN A B) C = matAddN (lieBracketN n A C) (lieBracketN n B C) ∧
    lieBracketN n A (matAddN B C) = matAddN (lieBracketN n A B) (lieBracketN n A C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i j
    unfold matAddN lieBracketN zeroMatN
    simp only [matSubN, matMulN_sub_left, matMulN_sub_right, ← matMulN_assoc]
    int_ring
  · funext i j
    unfold lieBracketN matSubN zeroMatN
    int_ring
  · funext i j
    unfold lieBracketN matSubN matSmulN
    int_ring
  · funext i j
    change matMulN n (matAddN A B) C i j - matMulN n C (matAddN A B) i j =
      (matMulN n A C i j - matMulN n C A i j) + (matMulN n B C i j - matMulN n C B i j)
    rw [matMulN_add_left, matMulN_add_right]
    int_ring
  · funext i j
    change matMulN n A (matAddN B C) i j - matMulN n (matAddN B C) A i j =
      (matMulN n A B i j - matMulN n B A i j) + (matMulN n A C i j - matMulN n C A i j)
    rw [matMulN_add_right, matMulN_add_left]
    int_ring

def HasExcitationShiftN (n k : Nat) (A : Nat → Nat → Int) : Prop :=
  ∀ i j : Nat, i < n → j < n → j < i + k → A i j = 0

def IsStrictlyUpperN (n : Nat) (T : Nat → Nat → Int) : Prop :=
  ∀ i j : Nat, i < n → j < n → j ≤ i → T i j = 0

theorem hasExcitationShiftN_zero (n : Nat) (H : Nat → Nat → Int)
    (hLower : ∀ i j : Nat, i < n → j < n → j < i → H i j = 0) :
    HasExcitationShiftN n 0 H := by
  intro i j hi hj hlt
  exact hLower i j hi hj (by omega)

theorem hasExcitationShiftN_one_of_strictlyUpperN {n : Nat} {T : Nat → Nat → Int}
    (hT : IsStrictlyUpperN n T) :
    HasExcitationShiftN n 1 T := by
  intro i j hi hj hlt
  exact hT i j hi hj (by omega)

theorem hasExcitationShiftN_summand {n k1 k2 : Nat} {A B : Nat → Nat → Int}
    (hA : HasExcitationShiftN n k1 A) (hB : HasExcitationShiftN n k2 B)
    (i m j : Nat) (hi : i < n) (hm : m < n) (hj : j < n) (hlt : j < i + (k1 + k2)) :
    A i m * B m j = 0 := by
  cases Nat.decLt m (i + k1) with
  | isTrue hmlt =>
    rw [hA i m hi hm hmlt, Int.zero_mul]
  | isFalse hmge =>
    have hmj : j < m + k2 := by omega
    rw [hB m j hm hj hmj, Int.mul_zero]

theorem hasExcitationShiftN_matMulN {n k1 k2 : Nat} {A B : Nat → Nat → Int}
    (hA : HasExcitationShiftN n k1 A) (hB : HasExcitationShiftN n k2 B) :
    HasExcitationShiftN n (k1 + k2) (matMulN n A B) := by
  intro i j hi hj hlt
  unfold matMulN
  exact sumTo_eq_zero_of_pointwise n (fun m => A i m * B m j)
    (fun m hm => hasExcitationShiftN_summand hA hB i m j hi hm hj hlt)

theorem hasExcitationShiftN_lieBracketN {n k1 k2 : Nat} {A B : Nat → Nat → Int}
    (hA : HasExcitationShiftN n k1 A) (hB : HasExcitationShiftN n k2 B) :
    HasExcitationShiftN n (k1 + k2) (lieBracketN n A B) := by
  intro i j hi hj hlt
  unfold lieBracketN matSubN
  have hAB := hasExcitationShiftN_matMulN hA hB i j hi hj hlt
  have hBA := hasExcitationShiftN_matMulN hB hA i j hi hj (by omega)
  rw [hAB, hBA]
  rfl

theorem hasExcitationShiftN_iterAdjointN {n k0 : Nat} {T H : Nat → Nat → Int}
    (hT : IsStrictlyUpperN n T) (hH : HasExcitationShiftN n k0 H) :
    ∀ m : Nat, HasExcitationShiftN n (k0 + m) (iterAdjointN n T m H)
  | 0 => by
    rw [Nat.add_zero]
    exact hH
  | m + 1 => by
    unfold iterAdjointN
    have ih := hasExcitationShiftN_iterAdjointN hT hH m
    have hStep := hasExcitationShiftN_lieBracketN ih (hasExcitationShiftN_one_of_strictlyUpperN hT)
    rwa [Nat.add_assoc] at hStep

theorem bch_nilpotent_adjoint_series_terminates_given_strictly_upper_generator_and_upper_operator_all_n
    (n m i j : Nat) (T H : Nat → Nat → Int)
    (hT : IsStrictlyUpperN n T) (hH : HasExcitationShiftN n 0 H)
    (hm : n ≤ m) (hi : i < n) (hj : j < n) :
    iterAdjointN n T m H i j = 0 := by
  have hShift := hasExcitationShiftN_iterAdjointN hT hH m
  exact hShift i j hi hj (by omega)

abbrev Mat5Int : Type := Fin 5 → Fin 5 → Int

def zeroMat5 : Mat5Int := fun _ _ => 0

def matSub5 (A B : Mat5Int) : Mat5Int :=
  fun i j => A i j - B i j

def matMul5 (A B : Mat5Int) : Mat5Int :=
  fun i k =>
    A i ⟨0, by decide⟩ * B ⟨0, by decide⟩ k +
    A i ⟨1, by decide⟩ * B ⟨1, by decide⟩ k +
    A i ⟨2, by decide⟩ * B ⟨2, by decide⟩ k +
    A i ⟨3, by decide⟩ * B ⟨3, by decide⟩ k +
    A i ⟨4, by decide⟩ * B ⟨4, by decide⟩ k

def lieComm5 (A B : Mat5Int) : Mat5Int :=
  matSub5 (matMul5 A B) (matMul5 B A)

def iterAdjoint5 : Nat → Mat5Int → Mat5Int → Mat5Int
  | 0, _, H => H
  | m + 1, T, H => lieComm5 (iterAdjoint5 m T H) T

def hasExcitationShift5 (k : Nat) (A : Mat5Int) : Prop :=
  ∀ i j : Fin 5, j.val < i.val + k → A i j = 0

def isStrictlyUpper5 (A : Mat5Int) : Prop :=
  ∀ i j : Fin 5, j.val ≤ i.val → A i j = 0

theorem hasExcitationShift5_one_of_isStrictlyUpper5 {A : Mat5Int} (h : isStrictlyUpper5 A) :
    hasExcitationShift5 1 A := by
  intro i j hlt
  exact h i j (by omega)

theorem hasExcitationShift5_summand {k1 k2 : Nat} {A B : Mat5Int}
    (hA : hasExcitationShift5 k1 A) (hB : hasExcitationShift5 k2 B)
    (i m j : Fin 5) (hlt : j.val < i.val + (k1 + k2)) :
    A i m * B m j = 0 := by
  cases Nat.decLt m.val (i.val + k1) with
  | isTrue hm =>
    rw [hA i m hm, Int.zero_mul]
  | isFalse hm =>
    have hmj : j.val < m.val + k2 := by omega
    rw [hB m j hmj, Int.mul_zero]

theorem hasExcitationShift5_matMul5 {k1 k2 : Nat} {A B : Mat5Int}
    (hA : hasExcitationShift5 k1 A) (hB : hasExcitationShift5 k2 B) :
    hasExcitationShift5 (k1 + k2) (matMul5 A B) := by
  intro i j hlt
  unfold matMul5
  rw [hasExcitationShift5_summand hA hB i ⟨0, by decide⟩ j hlt,
      hasExcitationShift5_summand hA hB i ⟨1, by decide⟩ j hlt,
      hasExcitationShift5_summand hA hB i ⟨2, by decide⟩ j hlt,
      hasExcitationShift5_summand hA hB i ⟨3, by decide⟩ j hlt,
      hasExcitationShift5_summand hA hB i ⟨4, by decide⟩ j hlt]
  rfl

theorem hasExcitationShift5_lieComm5 {k1 k2 : Nat} {A B : Mat5Int}
    (hA : hasExcitationShift5 k1 A) (hB : hasExcitationShift5 k2 B) :
    hasExcitationShift5 (k1 + k2) (lieComm5 A B) := by
  intro i j hlt
  unfold lieComm5 matSub5
  have hAB := hasExcitationShift5_matMul5 hA hB i j hlt
  have hBA := hasExcitationShift5_matMul5 hB hA i j (by omega)
  rw [hAB, hBA]
  rfl

theorem coupled_cluster_bch_adjoint_series_terminates_on_5x5_given_strictly_upper_cluster_operator
    (T H : Mat5Int) (hT : isStrictlyUpper5 T)
    (hH0 : hasExcitationShift5 0 H) :
    iterAdjoint5 5 T H = zeroMat5 ∧
    (hasExcitationShift5 1 H → iterAdjoint5 4 T H = zeroMat5) := by
  have hT1 := hasExcitationShift5_one_of_isStrictlyUpper5 hT
  have h1 := hasExcitationShift5_lieComm5 hH0 hT1
  have h2 := hasExcitationShift5_lieComm5 h1 hT1
  have h3 := hasExcitationShift5_lieComm5 h2 hT1
  have h4 := hasExcitationShift5_lieComm5 h3 hT1
  have h5 := hasExcitationShift5_lieComm5 h4 hT1
  refine ⟨?_, ?_⟩
  · funext i j
    exact h5 i j (by omega)
  · intro hH1
    have g1 := hasExcitationShift5_lieComm5 hH1 hT1
    have g2 := hasExcitationShift5_lieComm5 g1 hT1
    have g3 := hasExcitationShift5_lieComm5 g2 hT1
    have g4 := hasExcitationShift5_lieComm5 g3 hT1
    funext i j
    exact g4 i j (by omega)

structure PhaseVec where
  q : Nat → Int
  p : Nat → Int

def phaseAdd (u v : PhaseVec) : PhaseVec where
  q i := u.q i + v.q i
  p i := u.p i + v.p i

def phaseSub (u v : PhaseVec) : PhaseVec where
  q i := u.q i - v.q i
  p i := u.p i - v.p i

def phaseNeg (u : PhaseVec) : PhaseVec where
  q i := - u.q i
  p i := - u.p i

def phaseZero : PhaseVec where
  q _ := 0
  p _ := 0

def symplecticOmega (d : Nat) (u v : PhaseVec) : Int :=
  sumTo d (fun i => u.q i * v.p i - u.p i * v.q i)

structure MoyalFirstOrderJet1 where
  c0 : Int
  cq : Int
  cp : Int
  chbar : Int
  deriving DecidableEq, Repr

def moyalStarFirstOrder1 (hbar : Int) (f g : MoyalFirstOrderJet1) : MoyalFirstOrderJet1 where
  c0 := f.c0 * g.c0
  cq := f.c0 * g.cq + f.cq * g.c0
  cp := f.c0 * g.cp + f.cp * g.c0
  chbar := f.c0 * g.chbar + f.chbar * g.c0 + hbar * (f.cq * g.cp - f.cp * g.cq)

def poissonBracketJet1 (f g : MoyalFirstOrderJet1) : Int :=
  f.cq * g.cp - f.cp * g.cq

theorem moyal_symplectic_cocycle_and_star_associativity_on_first_order_heisenberg_jets
    (d : Nat) (u v w : PhaseVec) (hbar : Int) (f g h : MoyalFirstOrderJet1) :
    symplecticOmega d u v + symplecticOmega d (phaseAdd u v) w =
      symplecticOmega d u (phaseAdd v w) + symplecticOmega d v w ∧
    symplecticOmega d u u = 0 ∧
    symplecticOmega d u v = - symplecticOmega d v u ∧
    symplecticOmega d (phaseAdd u v) w = symplecticOmega d u w + symplecticOmega d v w ∧
    symplecticOmega d u (phaseAdd v w) = symplecticOmega d u v + symplecticOmega d u w ∧
    moyalStarFirstOrder1 hbar (moyalStarFirstOrder1 hbar f g) h = moyalStarFirstOrder1 hbar f (moyalStarFirstOrder1 hbar g h) ∧
    (moyalStarFirstOrder1 hbar f g).chbar - (moyalStarFirstOrder1 hbar g f).chbar = 2 * hbar * poissonBracketJet1 f g := by
  have hCocycle : symplecticOmega d u v + symplecticOmega d (phaseAdd u v) w =
      symplecticOmega d u (phaseAdd v w) + symplecticOmega d v w := by
    unfold symplecticOmega phaseAdd
    rw [← sumTo_add, ← sumTo_add]
    exact sumTo_congr d _ _ (fun i _ => by int_ring)
  have hSelf : symplecticOmega d u u = 0 := by
    unfold symplecticOmega
    exact sumTo_eq_zero_of_pointwise d _ (fun i _ => by int_ring)
  have hSkew : symplecticOmega d u v = - symplecticOmega d v u := by
    unfold symplecticOmega
    rw [← sumTo_neg_fun]
    exact sumTo_congr d _ _ (fun i _ => by int_ring)
  have hAddL : symplecticOmega d (phaseAdd u v) w = symplecticOmega d u w + symplecticOmega d v w := by
    unfold symplecticOmega phaseAdd
    rw [← sumTo_add]
    exact sumTo_congr d _ _ (fun i _ => by int_ring)
  have hAddR : symplecticOmega d u (phaseAdd v w) = symplecticOmega d u v + symplecticOmega d u w := by
    unfold symplecticOmega phaseAdd
    rw [← sumTo_add]
    exact sumTo_congr d _ _ (fun i _ => by int_ring)
  have hStarAssoc : moyalStarFirstOrder1 hbar (moyalStarFirstOrder1 hbar f g) h = moyalStarFirstOrder1 hbar f (moyalStarFirstOrder1 hbar g h) := by
    rcases f with ⟨f0, fq, fp, fhb⟩
    rcases g with ⟨g0, gq, gp, ghb⟩
    rcases h with ⟨h0, hq, hp, hhb⟩
    unfold moyalStarFirstOrder1
    rw [MoyalFirstOrderJet1.mk.injEq]
    refine ⟨by int_ring, by int_ring, by int_ring, by int_ring⟩
  have hStarComm : (moyalStarFirstOrder1 hbar f g).chbar - (moyalStarFirstOrder1 hbar g f).chbar = 2 * hbar * poissonBracketJet1 f g := by
    rcases f with ⟨f0, fq, fp, fhb⟩
    rcases g with ⟨g0, gq, gp, ghb⟩
    unfold moyalStarFirstOrder1 poissonBracketJet1
    int_ring
  exact ⟨hCocycle, hSelf, hSkew, hAddL, hAddR, hStarAssoc, hStarComm⟩

def weylCreate (psi : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => psi n

def weylAnnihilate (psi : Nat → Int) : Nat → Int :=
  fun n => ((n + 1 : Nat) : Int) * psi (n + 1)

def weylNumberOp (psi : Nat → Int) : Nat → Int :=
  fun n => (n : Int) * psi n

def iterCreate : Nat → (Nat → Int) → (Nat → Int)
  | 0, psi => psi
  | k + 1, psi => weylCreate (iterCreate k psi)

theorem weylCreate_add (f g : Nat → Int) (n : Nat) :
    weylCreate (fun m => f m + g m) n = weylCreate f n + weylCreate g n := by
  cases n with
  | zero => rfl
  | succ m => rfl

theorem weylCreate_sub (f g : Nat → Int) (n : Nat) :
    weylCreate (fun m => f m - g m) n = weylCreate f n - weylCreate g n := by
  cases n with
  | zero => rfl
  | succ m => rfl

theorem weylCreate_smul (c : Int) (f : Nat → Int) (n : Nat) :
    weylCreate (fun m => c * f m) n = c * weylCreate f n := by
  cases n with
  | zero =>
    simp only [weylCreate, Int.mul_zero]
  | succ m => rfl

theorem weylCreate_weylAnnihilate_eq_numberOp (psi : Nat → Int) (n : Nat) :
    weylCreate (weylAnnihilate psi) n = weylNumberOp psi n := by
  cases n with
  | zero =>
    simp only [weylCreate, weylNumberOp, Int.natCast_zero, Int.zero_mul]
  | succ m =>
    simp only [weylCreate, weylAnnihilate, weylNumberOp]

theorem weyl_canonical_commutation_base (psi : Nat → Int) (n : Nat) :
    weylAnnihilate (weylCreate psi) n - weylCreate (weylAnnihilate psi) n = psi n := by
  rw [weylCreate_weylAnnihilate_eq_numberOp]
  unfold weylAnnihilate weylCreate weylNumberOp
  have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [hcast]
  int_ring

theorem weyl_commutator_power_succ (k : Nat) (psi : Nat → Int) :
    ∀ n : Nat,
      weylAnnihilate (iterCreate (k + 1) psi) n - iterCreate (k + 1) (weylAnnihilate psi) n =
        ((k + 1 : Nat) : Int) * iterCreate k psi n := by
  induction k with
  | zero =>
    intro n
    simp only [iterCreate]
    rw [weyl_canonical_commutation_base]
    have h1 : ((0 + 1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.one_mul]
  | succ k ih =>
    intro n
    have hStep : weylAnnihilate (iterCreate (k + 2) psi) n - iterCreate (k + 2) (weylAnnihilate psi) n =
        (weylAnnihilate (weylCreate (iterCreate (k + 1) psi)) n -
          weylCreate (weylAnnihilate (iterCreate (k + 1) psi)) n) +
        weylCreate (fun m =>
          weylAnnihilate (iterCreate (k + 1) psi) m - iterCreate (k + 1) (weylAnnihilate psi) m) n := by
      unfold iterCreate
      rw [weylCreate_sub]
      int_ring
    rw [hStep, weyl_canonical_commutation_base (iterCreate (k + 1) psi) n]
    have hFun : (fun m => weylAnnihilate (iterCreate (k + 1) psi) m - iterCreate (k + 1) (weylAnnihilate psi) m) =
        (fun m => ((k + 1 : Nat) : Int) * iterCreate k psi m) :=
      funext ih
    rw [hFun, weylCreate_smul]
    show iterCreate (k + 1) psi n + ((k + 1 : Nat) : Int) * iterCreate (k + 1) psi n =
      ((k + 1 + 1 : Nat) : Int) * iterCreate (k + 1) psi n
    have hcast : ((k + 1 + 1 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
    rw [hcast]
    int_ring

theorem wick_heisenberg_annihilator_creation_power_commutator_is_k_times_lower_power_all_k (k : Nat) (psi : Nat → Int) (n : Nat) :
    weylAnnihilate (iterCreate k psi) n - iterCreate k (weylAnnihilate psi) n =
      (k : Int) * iterCreate (k - 1) psi n ∧
    weylAnnihilate (iterCreate (k + 1) psi) n =
      iterCreate (k + 1) (weylAnnihilate psi) n + ((k + 1 : Nat) : Int) * iterCreate k psi n ∧
    weylAnnihilate (weylCreate psi) n - weylCreate (weylAnnihilate psi) n = psi n := by
  refine ⟨?_, ?_, weyl_canonical_commutation_base psi n⟩
  · cases k with
    | zero =>
      simp only [iterCreate, Int.natCast_zero, Int.zero_mul, Int.sub_self]
    | succ m =>
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]
      exact weyl_commutator_power_succ m psi n
  · have h := weyl_commutator_power_succ k psi n
    omega

structure RotaBaxterAlgebra (X : Type) where
  wt : Int
  P : (X → Int) → (X → Int)
  map_add : ∀ (f g : X → Int) (x : X), P (fun u => f u + g u) x = P f x + P g x
  map_sub : ∀ (f g : X → Int) (x : X), P (fun u => f u - g u) x = P f x - P g x
  map_smul : ∀ (c : Int) (f : X → Int) (x : X), P (fun u => c * f u) x = c * P f x
  rota_baxter : ∀ (f g : X → Int) (x : X),
    P f x * P g x = P (fun u => P f u * g u + f u * P g u + wt * (f u * g u)) x

def bphzRbCounterterm {X : Type} (RB : RotaBaxterAlgebra X) (f : X → Int) (x : X) : Int :=
  - RB.P f x

def bphzRbComplementProj {X : Type} (RB : RotaBaxterAlgebra X) (f : X → Int) (x : X) : Int :=
  RB.wt * f x + RB.P f x

def bphzRbProductCounterterm {X : Type} (RB : RotaBaxterAlgebra X) (f g : X → Int) (x : X) : Int :=
  - RB.P (fun u => RB.wt * (f u * g u) - bphzRbCounterterm RB f u * g u - f u * bphzRbCounterterm RB g u) x

def prefixSumRotaBaxter : RotaBaxterAlgebra Nat where
  wt := 1
  P f n := sumTo n f
  map_add f g n := sumTo_add n f g
  map_sub f g n := sumTo_sub_fun n f g
  map_smul c f n := sumTo_mul_left n c f
  rota_baxter f g n := by
    induction n with
    | zero =>
      simp only [sumTo, Int.mul_zero]
    | succ n ih =>
      simp only [sumTo] at ih ⊢
      rw [← ih]
      int_ring

theorem bphz_rota_baxter_complement_projection_is_rota_baxter_and_two_term_counterterm_expansion
    {X : Type} (RB : RotaBaxterAlgebra X) (f g : X → Int) (x : X)
    (a b : Nat → Int) (n : Nat) :
    RB.wt * f x - bphzRbCounterterm RB f x = bphzRbComplementProj RB f x ∧
    bphzRbComplementProj RB f x * bphzRbComplementProj RB g x =
      bphzRbComplementProj RB (fun u =>
        bphzRbComplementProj RB f u * g u + f u * bphzRbComplementProj RB g u - RB.wt * (f u * g u)) x ∧
    bphzRbComplementProj RB f x * bphzRbComplementProj RB g x =
      RB.wt * RB.wt * (f x * g x) + RB.wt * (RB.P f x * g x + f x * RB.P g x) -
        bphzRbProductCounterterm RB f g x ∧
    prefixSumRotaBaxter.P a n * prefixSumRotaBaxter.P b n =
      prefixSumRotaBaxter.P (fun k =>
        prefixSumRotaBaxter.P a k * b k + a k * prefixSumRotaBaxter.P b k + a k * b k) n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bphzRbCounterterm bphzRbComplementProj
    int_ring
  · unfold bphzRbComplementProj
    have hInner : (fun u =>
        (RB.wt * f u + RB.P f u) * g u + f u * (RB.wt * g u + RB.P g u) - RB.wt * (f u * g u)) =
        (fun u => RB.P f u * g u + f u * RB.P g u + RB.wt * (f u * g u)) := by
      funext u
      int_ring
    rw [hInner, ← RB.rota_baxter f g x]
    int_ring
  · unfold bphzRbComplementProj bphzRbProductCounterterm bphzRbCounterterm
    have hInner2 : (fun u => RB.wt * (f u * g u) - -RB.P f u * g u - f u * -RB.P g u) =
        (fun u => RB.P f u * g u + f u * RB.P g u + RB.wt * (f u * g u)) := by
      funext u
      int_ring
    rw [hInner2, ← RB.rota_baxter f g x]
    int_ring
  · have h := prefixSumRotaBaxter.rota_baxter a b n
    have h1 : (fun u => prefixSumRotaBaxter.P a u * b u + a u * prefixSumRotaBaxter.P b u +
        prefixSumRotaBaxter.wt * (a u * b u)) =
        (fun k => prefixSumRotaBaxter.P a k * b k + a k * prefixSumRotaBaxter.P b k + a k * b k) := by
      funext k
      show prefixSumRotaBaxter.P a k * b k + a k * prefixSumRotaBaxter.P b k + 1 * (a k * b k) = _
      int_ring
    rw [h1] at h
    exact h

structure SpacetimePt4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq, Repr

def shiftSpacetime4 (mu : Fin 4) (x : SpacetimePt4) : SpacetimePt4 :=
  match mu.val with
  | 0 => ⟨x.x0 + 1, x.x1, x.x2, x.x3⟩
  | 1 => ⟨x.x0, x.x1 + 1, x.x2, x.x3⟩
  | 2 => ⟨x.x0, x.x1, x.x2 + 1, x.x3⟩
  | _ => ⟨x.x0, x.x1, x.x2, x.x3 + 1⟩

def diffSpacetime4 (mu : Fin 4) (phi : SpacetimePt4 → Int) (x : SpacetimePt4) : Int :=
  phi (shiftSpacetime4 mu x) - phi x

def gaugeTransform4 (A : Fin 4 → SpacetimePt4 → Int) (chi : SpacetimePt4 → Int)
    (mu : Fin 4) (x : SpacetimePt4) : Int :=
  A mu x + diffSpacetime4 mu chi x

def maxwellLatticeFieldStrength4 (A : Fin 4 → SpacetimePt4 → Int) (mu nu : Fin 4) (x : SpacetimePt4) : Int :=
  diffSpacetime4 mu (A nu) x - diffSpacetime4 nu (A mu) x

theorem shiftSpacetime4_comm (mu nu : Fin 4) (x : SpacetimePt4) :
    shiftSpacetime4 mu (shiftSpacetime4 nu x) = shiftSpacetime4 nu (shiftSpacetime4 mu x) := by
  rcases mu with ⟨m, hm⟩
  rcases nu with ⟨n, hn⟩
  rcases x with ⟨x0, x1, x2, x3⟩
  match m, n with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | _ + 4, _ => omega
  | _, _ + 4 => omega

theorem diffSpacetime4_comm (mu nu : Fin 4) (phi : SpacetimePt4 → Int) (x : SpacetimePt4) :
    diffSpacetime4 mu (diffSpacetime4 nu phi) x = diffSpacetime4 nu (diffSpacetime4 mu phi) x := by
  unfold diffSpacetime4
  rw [shiftSpacetime4_comm mu nu x]
  int_ring

theorem diffSpacetime4_add (mu : Fin 4) (f g : SpacetimePt4 → Int) (x : SpacetimePt4) :
    diffSpacetime4 mu (fun y => f y + g y) x = diffSpacetime4 mu f x + diffSpacetime4 mu g x := by
  unfold diffSpacetime4
  int_ring

theorem diffSpacetime4_sub (mu : Fin 4) (f g : SpacetimePt4 → Int) (x : SpacetimePt4) :
    diffSpacetime4 mu (fun y => f y - g y) x = diffSpacetime4 mu f x - diffSpacetime4 mu g x := by
  unfold diffSpacetime4
  int_ring

theorem diffSpacetime4_neg (mu : Fin 4) (f : SpacetimePt4 → Int) (x : SpacetimePt4) :
    diffSpacetime4 mu (fun y => - f y) x = - diffSpacetime4 mu f x := by
  unfold diffSpacetime4
  int_ring

theorem maxwell_lattice_field_strength_gauge_invariance_all_A_chi
    (A : Fin 4 → SpacetimePt4 → Int) (chi : SpacetimePt4 → Int)
    (mu nu : Fin 4) (x : SpacetimePt4) :
    maxwellLatticeFieldStrength4 (gaugeTransform4 A chi) mu nu x = maxwellLatticeFieldStrength4 A mu nu x ∧
    maxwellLatticeFieldStrength4 A mu nu x = - maxwellLatticeFieldStrength4 A nu mu x ∧
    maxwellLatticeFieldStrength4 A mu mu x = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold maxwellLatticeFieldStrength4 gaugeTransform4
    rw [diffSpacetime4_add, diffSpacetime4_add, diffSpacetime4_comm mu nu chi x]
    int_ring
  · unfold maxwellLatticeFieldStrength4
    int_ring
  · unfold maxwellLatticeFieldStrength4
    int_ring

theorem maxwell_lattice_field_strength_homogeneous_bianchi_identity_all_A
    (A : Fin 4 → SpacetimePt4 → Int) (lam mu nu : Fin 4) (x : SpacetimePt4) :
    diffSpacetime4 lam (maxwellLatticeFieldStrength4 A mu nu) x +
    diffSpacetime4 mu (maxwellLatticeFieldStrength4 A nu lam) x +
    diffSpacetime4 nu (maxwellLatticeFieldStrength4 A lam mu) x = 0 := by
  unfold maxwellLatticeFieldStrength4
  rw [diffSpacetime4_sub, diffSpacetime4_sub, diffSpacetime4_sub]
  rw [diffSpacetime4_comm lam mu (A nu) x,
      diffSpacetime4_comm lam nu (A mu) x,
      diffSpacetime4_comm mu nu (A lam) x]
  int_ring

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def gZero : GaussInt := ⟨0, 0⟩
def gOne : GaussInt := ⟨1, 0⟩
def gImag : GaussInt := ⟨0, 1⟩

def gAdd (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def gSub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def gNeg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def gMul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

abbrev Mat4Int : Type := Fin 4 → Fin 4 → Int
abbrev Mat4Gauss : Type := Fin 4 → Fin 4 → GaussInt

def idMat4Int : Mat4Int :=
  fun i j => if i.val == j.val then 1 else 0

def zeroMat4Int : Mat4Int := fun _ _ => 0

def matAdd4Int (A B : Mat4Int) : Mat4Int := fun i j => A i j + B i j
def matSmul4Int (c : Int) (A : Mat4Int) : Mat4Int := fun i j => c * A i j

def matMul4Int (A B : Mat4Int) : Mat4Int :=
  fun i k =>
    A i ⟨0, by decide⟩ * B ⟨0, by decide⟩ k +
    A i ⟨1, by decide⟩ * B ⟨1, by decide⟩ k +
    A i ⟨2, by decide⟩ * B ⟨2, by decide⟩ k +
    A i ⟨3, by decide⟩ * B ⟨3, by decide⟩ k

def minkowskiMetric4 (mu nu : Fin 4) : Int :=
  match mu.val, nu.val with
  | 0, 0 => 1
  | 1, 1 => -1
  | 2, 2 => -1
  | 3, 3 => -1
  | _, _ => 0

def majoranaGamma4 (mu : Fin 4) : Mat4Int :=
  match mu.val with
  | 0 => fun i j =>
      match i.val, j.val with
      | 0, 3 => 1 | 1, 2 => 1 | 2, 1 => -1 | 3, 0 => -1 | _, _ => 0
  | 1 => fun i j =>
      match i.val, j.val with
      | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => 1 | 3, 3 => -1 | _, _ => 0
  | 2 => fun i j =>
      match i.val, j.val with
      | 0, 3 => 1 | 1, 2 => 1 | 2, 1 => 1 | 3, 0 => 1 | _, _ => 0
  | _ => fun i j =>
      match i.val, j.val with
      | 0, 1 => 1 | 1, 0 => 1 | 2, 3 => -1 | 3, 2 => -1 | _, _ => 0

def idMat4Gauss : Mat4Gauss :=
  fun i j => if i.val == j.val then gOne else gZero

def matAdd4Gauss (A B : Mat4Gauss) : Mat4Gauss := fun i j => gAdd (A i j) (B i j)
def matSmul4Gauss (c : Int) (A : Mat4Gauss) : Mat4Gauss :=
  fun i j => ⟨c * (A i j).re, c * (A i j).im⟩

def matMul4Gauss (A B : Mat4Gauss) : Mat4Gauss :=
  fun i k =>
    gAdd (gAdd (gMul (A i ⟨0, by decide⟩) (B ⟨0, by decide⟩ k))
               (gMul (A i ⟨1, by decide⟩) (B ⟨1, by decide⟩ k)))
         (gAdd (gMul (A i ⟨2, by decide⟩) (B ⟨2, by decide⟩ k))
               (gMul (A i ⟨3, by decide⟩) (B ⟨3, by decide⟩ k)))

def diracGamma4Gauss (mu : Fin 4) : Mat4Gauss :=
  match mu.val with
  | 0 => fun i j => ⟨majoranaGamma4 ⟨1, by decide⟩ i j, 0⟩
  | 1 => fun i j => ⟨majoranaGamma4 ⟨0, by decide⟩ i j, 0⟩
  | 2 => fun i j => ⟨0, majoranaGamma4 ⟨2, by decide⟩ i j⟩
  | _ => fun i j => ⟨0, majoranaGamma4 ⟨3, by decide⟩ i j⟩

structure Spinor4Int where
  s0 : SpacetimePt4 → Int
  s1 : SpacetimePt4 → Int
  s2 : SpacetimePt4 → Int
  s3 : SpacetimePt4 → Int

def applyMajoranaDirac4 (psi : Spinor4Int) : Spinor4Int where
  s0 x := diffSpacetime4 ⟨1, by decide⟩ psi.s0 x +
          diffSpacetime4 ⟨3, by decide⟩ psi.s1 x +
          (diffSpacetime4 ⟨0, by decide⟩ psi.s3 x + diffSpacetime4 ⟨2, by decide⟩ psi.s3 x)
  s1 x := diffSpacetime4 ⟨3, by decide⟩ psi.s0 x -
          diffSpacetime4 ⟨1, by decide⟩ psi.s1 x +
          (diffSpacetime4 ⟨0, by decide⟩ psi.s2 x + diffSpacetime4 ⟨2, by decide⟩ psi.s2 x)
  s2 x := - diffSpacetime4 ⟨0, by decide⟩ psi.s1 x +
          diffSpacetime4 ⟨2, by decide⟩ psi.s1 x +
          diffSpacetime4 ⟨1, by decide⟩ psi.s2 x -
          diffSpacetime4 ⟨3, by decide⟩ psi.s3 x
  s3 x := - diffSpacetime4 ⟨0, by decide⟩ psi.s0 x +
          diffSpacetime4 ⟨2, by decide⟩ psi.s0 x -
          diffSpacetime4 ⟨3, by decide⟩ psi.s2 x -
          diffSpacetime4 ⟨1, by decide⟩ psi.s3 x

def dAlembertianScalar4 (f : SpacetimePt4 → Int) (x : SpacetimePt4) : Int :=
  diffSpacetime4 ⟨0, by decide⟩ (diffSpacetime4 ⟨0, by decide⟩ f) x -
  diffSpacetime4 ⟨1, by decide⟩ (diffSpacetime4 ⟨1, by decide⟩ f) x -
  diffSpacetime4 ⟨2, by decide⟩ (diffSpacetime4 ⟨2, by decide⟩ f) x -
  diffSpacetime4 ⟨3, by decide⟩ (diffSpacetime4 ⟨3, by decide⟩ f) x

theorem clifford_majorana_and_dirac_anticommutator_relations :
    (∀ mu nu i j : Fin 4,
      matAdd4Int (matMul4Int (majoranaGamma4 mu) (majoranaGamma4 nu))
                 (matMul4Int (majoranaGamma4 nu) (majoranaGamma4 mu)) i j =
        matSmul4Int (-2 * minkowskiMetric4 mu nu) idMat4Int i j) ∧
    (∀ mu nu i j : Fin 4,
      matAdd4Gauss (matMul4Gauss (diracGamma4Gauss mu) (diracGamma4Gauss nu))
                   (matMul4Gauss (diracGamma4Gauss nu) (diracGamma4Gauss mu)) i j =
        matSmul4Gauss (2 * minkowskiMetric4 mu nu) idMat4Gauss i j) := by
  decide

theorem dirac_clifford_square_is_dalembertian_free_field_majorana_lattice
    (psi : Spinor4Int) (x : SpacetimePt4) :
    (∀ mu nu i j : Fin 4,
      matAdd4Gauss (matMul4Gauss (diracGamma4Gauss mu) (diracGamma4Gauss nu))
                   (matMul4Gauss (diracGamma4Gauss nu) (diracGamma4Gauss mu)) i j =
        matSmul4Gauss (2 * minkowskiMetric4 mu nu) idMat4Gauss i j) ∧
    - (applyMajoranaDirac4 (applyMajoranaDirac4 psi)).s0 x = dAlembertianScalar4 psi.s0 x ∧
    - (applyMajoranaDirac4 (applyMajoranaDirac4 psi)).s1 x = dAlembertianScalar4 psi.s1 x ∧
    - (applyMajoranaDirac4 (applyMajoranaDirac4 psi)).s2 x = dAlembertianScalar4 psi.s2 x ∧
    - (applyMajoranaDirac4 (applyMajoranaDirac4 psi)).s3 x = dAlembertianScalar4 psi.s3 x := by
  refine ⟨clifford_majorana_and_dirac_anticommutator_relations.2, ?_, ?_, ?_, ?_⟩
  · unfold applyMajoranaDirac4 dAlembertianScalar4
    simp only [diffSpacetime4_add, diffSpacetime4_sub, diffSpacetime4_neg]
    rw [diffSpacetime4_comm ⟨1, by decide⟩ ⟨3, by decide⟩ psi.s1 x,
        diffSpacetime4_comm ⟨1, by decide⟩ ⟨0, by decide⟩ psi.s3 x,
        diffSpacetime4_comm ⟨1, by decide⟩ ⟨2, by decide⟩ psi.s3 x,
        diffSpacetime4_comm ⟨3, by decide⟩ ⟨0, by decide⟩ psi.s2 x,
        diffSpacetime4_comm ⟨3, by decide⟩ ⟨2, by decide⟩ psi.s2 x,
        diffSpacetime4_comm ⟨2, by decide⟩ ⟨0, by decide⟩ psi.s0 x,
        diffSpacetime4_comm ⟨2, by decide⟩ ⟨3, by decide⟩ psi.s2 x,
        diffSpacetime4_comm ⟨2, by decide⟩ ⟨1, by decide⟩ psi.s3 x]
    int_ring
  · unfold applyMajoranaDirac4 dAlembertianScalar4
    simp only [diffSpacetime4_add, diffSpacetime4_sub, diffSpacetime4_neg]
    rw [diffSpacetime4_comm ⟨3, by decide⟩ ⟨1, by decide⟩ psi.s0 x,
        diffSpacetime4_comm ⟨3, by decide⟩ ⟨0, by decide⟩ psi.s3 x,
        diffSpacetime4_comm ⟨3, by decide⟩ ⟨2, by decide⟩ psi.s3 x,
        diffSpacetime4_comm ⟨1, by decide⟩ ⟨0, by decide⟩ psi.s2 x,
        diffSpacetime4_comm ⟨1, by decide⟩ ⟨2, by decide⟩ psi.s2 x,
        diffSpacetime4_comm ⟨2, by decide⟩ ⟨0, by decide⟩ psi.s1 x,
        diffSpacetime4_comm ⟨2, by decide⟩ ⟨1, by decide⟩ psi.s2 x,
        diffSpacetime4_comm ⟨2, by decide⟩ ⟨3, by decide⟩ psi.s3 x]
    int_ring
  · unfold applyMajoranaDirac4 dAlembertianScalar4
    simp only [diffSpacetime4_add, diffSpacetime4_sub, diffSpacetime4_neg]
    rw [diffSpacetime4_comm ⟨2, by decide⟩ ⟨3, by decide⟩ psi.s0 x,
        diffSpacetime4_comm ⟨2, by decide⟩ ⟨1, by decide⟩ psi.s1 x,
        diffSpacetime4_comm ⟨2, by decide⟩ ⟨0, by decide⟩ psi.s2 x,
        diffSpacetime4_comm ⟨1, by decide⟩ ⟨0, by decide⟩ psi.s1 x,
        diffSpacetime4_comm ⟨1, by decide⟩ ⟨2, by decide⟩ psi.s1 x,
        diffSpacetime4_comm ⟨1, by decide⟩ ⟨3, by decide⟩ psi.s3 x,
        diffSpacetime4_comm ⟨3, by decide⟩ ⟨0, by decide⟩ psi.s0 x,
        diffSpacetime4_comm ⟨3, by decide⟩ ⟨2, by decide⟩ psi.s0 x,
        diffSpacetime4_comm ⟨3, by decide⟩ ⟨1, by decide⟩ psi.s3 x]
    int_ring
  · unfold applyMajoranaDirac4 dAlembertianScalar4
    simp only [diffSpacetime4_add, diffSpacetime4_sub, diffSpacetime4_neg]
    rw [diffSpacetime4_comm ⟨2, by decide⟩ ⟨1, by decide⟩ psi.s0 x,
        diffSpacetime4_comm ⟨2, by decide⟩ ⟨3, by decide⟩ psi.s1 x,
        diffSpacetime4_comm ⟨2, by decide⟩ ⟨0, by decide⟩ psi.s3 x,
        diffSpacetime4_comm ⟨3, by decide⟩ ⟨0, by decide⟩ psi.s1 x,
        diffSpacetime4_comm ⟨3, by decide⟩ ⟨2, by decide⟩ psi.s1 x,
        diffSpacetime4_comm ⟨3, by decide⟩ ⟨1, by decide⟩ psi.s2 x,
        diffSpacetime4_comm ⟨1, by decide⟩ ⟨0, by decide⟩ psi.s0 x,
        diffSpacetime4_comm ⟨1, by decide⟩ ⟨2, by decide⟩ psi.s0 x,
        diffSpacetime4_comm ⟨1, by decide⟩ ⟨3, by decide⟩ psi.s2 x]
    int_ring

def traceN (n : Nat) (A : Nat → Nat → Int) : Int :=
  sumTo n (fun i => A i i)

def mulPowLeftN (n : Nat) (L : Nat → Nat → Int) : Nat → (Nat → Nat → Int) → (Nat → Nat → Int)
  | 0, X => X
  | j + 1, X => matMulN n L (mulPowLeftN n L j X)

def mulPowRightN (n : Nat) (L : Nat → Nat → Int) : (Nat → Nat → Int) → Nat → (Nat → Nat → Int)
  | X, 0 => X
  | X, m + 1 => matMulN n (mulPowRightN n L X m) L

def commSandwichTermN (n : Nat) (B L : Nat → Nat → Int) (k j : Nat) : Nat → Nat → Int :=
  mulPowLeftN n L j (mulPowRightN n L (lieBracketN n B L) (k - 1 - j))

def commSandwichSumN (n : Nat) (B L : Nat → Nat → Int) (k : Nat) : Nat → Nat → Int :=
  fun r c => sumTo k (fun j => commSandwichTermN n B L k j r c)

def commTransitionStateN (n : Nat) (B L : Nat → Nat → Int) (k j : Nat) : Nat → Nat → Int :=
  mulPowLeftN n L j (mulPowRightN n L B (k - j))

theorem traceN_add (n : Nat) (A B : Nat → Nat → Int) :
    traceN n (matAddN A B) = traceN n A + traceN n B :=
  sumTo_add n (fun i => A i i) (fun i => B i i)

theorem traceN_sub (n : Nat) (A B : Nat → Nat → Int) :
    traceN n (matSubN A B) = traceN n A - traceN n B :=
  sumTo_sub_fun n (fun i => A i i) (fun i => B i i)

theorem trace_matMul_comm_all_n (n : Nat) (A B : Nat → Nat → Int) :
    traceN n (matMulN n A B) = traceN n (matMulN n B A) := by
  unfold traceN matMulN
  rw [sumTo_comm (fun i m => A i m * B m i) n n]
  exact sumTo_congr n _ _ (fun m _ => sumTo_congr n _ _ (fun i _ => Int.mul_comm (A i m) (B m i)))

theorem trace_lieBracket_zero_all_n (n : Nat) (A B : Nat → Nat → Int) :
    traceN n (lieBracketN n A B) = 0 := by
  unfold lieBracketN
  rw [traceN_sub, trace_matMul_comm_all_n n A B, Int.sub_self]

theorem mulPowLeftN_sub (n : Nat) (L : Nat → Nat → Int) :
    ∀ (j : Nat) (X Y : Nat → Nat → Int) (r c : Nat),
      mulPowLeftN n L j (matSubN X Y) r c = mulPowLeftN n L j X r c - mulPowLeftN n L j Y r c
  | 0, X, Y, r, c => rfl
  | j + 1, X, Y, r, c => by
    unfold mulPowLeftN
    have hFun : mulPowLeftN n L j (matSubN X Y) =
        matSubN (mulPowLeftN n L j X) (mulPowLeftN n L j Y) :=
      funext (fun u => funext (fun v => mulPowLeftN_sub n L j X Y u v))
    rw [hFun, matMulN_sub_right]

theorem mulPowRightN_sub (n : Nat) (L : Nat → Nat → Int) (X Y : Nat → Nat → Int) :
    ∀ (m r c : Nat),
      mulPowRightN n L (matSubN X Y) m r c = mulPowRightN n L X m r c - mulPowRightN n L Y m r c
  | 0, r, c => rfl
  | m + 1, r, c => by
    unfold mulPowRightN
    have hFun : mulPowRightN n L (matSubN X Y) m =
        matSubN (mulPowRightN n L X m) (mulPowRightN n L Y m) :=
      funext (fun u => funext (fun v => mulPowRightN_sub n L X Y m u v))
    rw [hFun, matMulN_sub_left]

theorem mulPowRightN_matMulN_left (n : Nat) (L X : Nat → Nat → Int) :
    ∀ m : Nat, mulPowRightN n L (matMulN n L X) m = matMulN n L (mulPowRightN n L X m)
  | 0 => rfl
  | m + 1 => by
    unfold mulPowRightN
    rw [mulPowRightN_matMulN_left n L X m, matMulN_assoc]

theorem mulPowLeftN_matMulN_self (n : Nat) (L X : Nat → Nat → Int) :
    ∀ j : Nat, mulPowLeftN n L j (matMulN n L X) = matMulN n L (mulPowLeftN n L j X)
  | 0 => rfl
  | j + 1 => by
    unfold mulPowLeftN
    rw [mulPowLeftN_matMulN_self n L X j]

theorem commSandwichTerm_eq_transition_diff (n : Nat) (B L : Nat → Nat → Int)
    (k j : Nat) (hj : j < k) (r c : Nat) :
    commSandwichTermN n B L k j r c =
      commTransitionStateN n B L k j r c - commTransitionStateN n B L k (j + 1) r c := by
  unfold commSandwichTermN commTransitionStateN lieBracketN
  have hSubR : mulPowRightN n L (matSubN (matMulN n B L) (matMulN n L B)) (k - 1 - j) =
      matSubN (mulPowRightN n L (matMulN n B L) (k - 1 - j))
              (mulPowRightN n L (matMulN n L B) (k - 1 - j)) :=
    funext (fun u => funext (fun v => mulPowRightN_sub n L (matMulN n B L) (matMulN n L B) (k - 1 - j) u v))
  rw [hSubR, mulPowLeftN_sub]
  have h1 : mulPowRightN n L (matMulN n B L) (k - 1 - j) = mulPowRightN n L B (k - j) := by
    have hk : k - j = (k - 1 - j) + 1 := by omega
    rw [hk]
    clear hk
    induction (k - 1 - j) with
    | zero => rfl
    | succ m ih =>
      show matMulN n (mulPowRightN n L (matMulN n B L) m) L =
        matMulN n (mulPowRightN n L B (m + 1)) L
      rw [ih]
  have h2 : mulPowLeftN n L j (mulPowRightN n L (matMulN n L B) (k - 1 - j)) =
      mulPowLeftN n L (j + 1) (mulPowRightN n L B (k - (j + 1))) := by
    have hk : k - (j + 1) = k - 1 - j := by omega
    rw [hk, mulPowRightN_matMulN_left, mulPowLeftN_matMulN_self]
    rfl
  rw [h1, h2]

theorem kdv_lax_pair_commutator_power_telescoping_derivation_identity_all_n
    (n k : Nat) (B L : Nat → Nat → Int) :
    commSandwichSumN n B L k =
      matSubN (mulPowRightN n L B k) (mulPowLeftN n L k B) := by
  funext r c
  unfold commSandwichSumN matSubN
  have hCongr : sumTo k (fun j => commSandwichTermN n B L k j r c) =
      sumTo k (fun j => commTransitionStateN n B L k j r c - commTransitionStateN n B L k (j + 1) r c) :=
    sumTo_congr k _ _ (fun j hj => commSandwichTerm_eq_transition_diff n B L k j hj r c)
  rw [hCongr, sumTo_telescope_nat (fun j => commTransitionStateN n B L k j r c) k]
  unfold commTransitionStateN
  have hk0 : k - 0 = k := Nat.sub_zero k
  have hkk : k - k = 0 := Nat.sub_self k
  rw [hk0, hkk]
  rfl

theorem mulPowRightN_eq_matMulN_pow (n : Nat) (B L : Nat → Nat → Int) :
    ∀ k : Nat, mulPowRightN n L B (k + 1) = matMulN n B (mulPowLeftN n L k L)
  | 0 => rfl
  | k + 1 => by
    show matMulN n (mulPowRightN n L B (k + 1)) L = matMulN n B (matMulN n L (mulPowLeftN n L k L))
    rw [mulPowRightN_eq_matMulN_pow n B L k, matMulN_assoc]
    have hL : ∀ m : Nat, matMulN n (mulPowLeftN n L m L) L = matMulN n L (mulPowLeftN n L m L) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        show matMulN n (matMulN n L (mulPowLeftN n L m L)) L =
          matMulN n L (matMulN n L (mulPowLeftN n L m L))
        rw [matMulN_assoc, ih]
    rw [hL k]

theorem mulPowLeftN_eq_pow_matMulN (n : Nat) (B L : Nat → Nat → Int) :
    ∀ k : Nat, mulPowLeftN n L (k + 1) B = matMulN n (mulPowLeftN n L k L) B
  | 0 => rfl
  | k + 1 => by
    show matMulN n L (mulPowLeftN n L (k + 1) B) = matMulN n (matMulN n L (mulPowLeftN n L k L)) B
    rw [mulPowLeftN_eq_pow_matMulN n B L k, matMulN_assoc]

theorem kdv_lax_conserved_trace_core_trace_of_commutator_with_power_vanishes_all_n_k
    (n k : Nat) (B L : Nat → Nat → Int) :
    traceN n (commSandwichSumN n B L k) = 0 ∧
    traceN n (lieBracketN n B (mulPowLeftN n L k L)) = 0 ∧
    commSandwichSumN n B L (k + 1) = lieBracketN n B (mulPowLeftN n L k L) := by
  have hId : commSandwichSumN n B L (k + 1) = lieBracketN n B (mulPowLeftN n L k L) := by
    rw [kdv_lax_pair_commutator_power_telescoping_derivation_identity_all_n n (k + 1) B L,
        mulPowRightN_eq_matMulN_pow n B L k,
        mulPowLeftN_eq_pow_matMulN n B L k]
    rfl
  refine ⟨?_, trace_lieBracket_zero_all_n n B (mulPowLeftN n L k L), hId⟩
  cases k with
  | zero =>
    rw [kdv_lax_pair_commutator_power_telescoping_derivation_identity_all_n n 0 B L, traceN_sub]
    simp only [mulPowRightN, mulPowLeftN, Int.sub_self]
  | succ m =>
    rw [kdv_lax_pair_commutator_power_telescoping_derivation_identity_all_n n (m + 1) B L,
        mulPowRightN_eq_matMulN_pow n B L m,
        mulPowLeftN_eq_pow_matMulN n B L m]
    exact trace_lieBracket_zero_all_n n B (mulPowLeftN n L m L)

def IsMonotoneInt (Phi : Int → Int) : Prop :=
  ∀ a b : Int, a ≤ b → Phi a ≤ Phi b

def IsBalancedKernel (n : Nat) (W : Nat → Nat → Int) : Prop :=
  ∀ i j : Nat, i < n → j < n → W i j = W j i

def IsNonnegKernel (n : Nat) (W : Nat → Nat → Int) : Prop :=
  ∀ i j : Nat, i < n → j < n → 0 ≤ W i j

def masterEntropyProduction (n : Nat) (W : Nat → Nat → Int) (f : Nat → Int) (Phi : Int → Int) : Int :=
  sumTo n (fun i => sumTo n (fun j => W i j * (f j - f i) * Phi (f i)))

def masterDissipationSum (n : Nat) (W : Nat → Nat → Int) (f : Nat → Int) (Phi : Int → Int) : Int :=
  sumTo n (fun i => sumTo n (fun j => W i j * (f i - f j) * (Phi (f i) - Phi (f j))))

theorem boltzmann_monotone_entropy_density_difference_product_nonneg_all_int
    (Phi : Int → Int) (hMono : IsMonotoneInt Phi) (p q : Int) :
    0 ≤ (p - q) * (Phi p - Phi q) := by
  cases Int.decLe q p with
  | isTrue hqp =>
    have hPhi : Phi q ≤ Phi p := hMono q p hqp
    exact Int.mul_nonneg (by omega) (by omega)
  | isFalse hnqp =>
    have hpq : p ≤ q := by omega
    have hPhi : Phi p ≤ Phi q := hMono p q hpq
    have hFlip : (p - q) * (Phi p - Phi q) = (q - p) * (Phi q - Phi p) := by int_ring
    rw [hFlip]
    exact Int.mul_nonneg (by omega) (by omega)

theorem boltzmann_h_theorem_dissipation_for_linear_master_equation_with_balanced_kernel
    (n : Nat) (W : Nat → Nat → Int) (f : Nat → Int) (Phi : Int → Int)
    (hBal : IsBalancedKernel n W) (hNonneg : IsNonnegKernel n W) (hMono : IsMonotoneInt Phi) :
    2 * masterEntropyProduction n W f Phi = - masterDissipationSum n W f Phi ∧
    0 ≤ masterDissipationSum n W f Phi ∧
    masterEntropyProduction n W f Phi ≤ 0 ∧
    ((∀ i j : Nat, i < n → j < n → f i = f j) →
      masterDissipationSum n W f Phi = 0 ∧ masterEntropyProduction n W f Phi = 0) := by
  have hSwap : masterEntropyProduction n W f Phi =
      sumTo n (fun i => sumTo n (fun j => W i j * (f i - f j) * Phi (f j))) := by
    unfold masterEntropyProduction
    rw [sumTo_comm (fun i j => W i j * (f j - f i) * Phi (f i)) n n]
    refine sumTo_congr n _ _ (fun i hi => sumTo_congr n _ _ (fun j hj => ?_))
    rw [hBal j i hj hi]
  have hDouble : 2 * masterEntropyProduction n W f Phi = - masterDissipationSum n W f Phi := by
    have hTwo : 2 * masterEntropyProduction n W f Phi =
        masterEntropyProduction n W f Phi + masterEntropyProduction n W f Phi := by int_ring
    rw [hTwo]
    conv => lhs; rhs; rw [hSwap]
    unfold masterEntropyProduction masterDissipationSum
    rw [← sumTo_add, ← sumTo_neg_fun]
    refine sumTo_congr n _ _ (fun i _ => ?_)
    rw [← sumTo_add, ← sumTo_neg_fun]
    refine sumTo_congr n _ _ (fun j _ => by int_ring)
  have hDissNonneg : 0 ≤ masterDissipationSum n W f Phi := by
    unfold masterDissipationSum
    refine sumTo_nonneg n _ (fun i hi => sumTo_nonneg n _ (fun j hj => ?_))
    have hW : 0 ≤ W i j := hNonneg i j hi hj
    have hC : 0 ≤ (f i - f j) * (Phi (f i) - Phi (f j)) :=
      boltzmann_monotone_entropy_density_difference_product_nonneg_all_int Phi hMono (f i) (f j)
    have hAssoc : W i j * (f i - f j) * (Phi (f i) - Phi (f j)) =
        W i j * ((f i - f j) * (Phi (f i) - Phi (f j))) := by int_ring
    rw [hAssoc]
    exact Int.mul_nonneg hW hC
  refine ⟨hDouble, hDissNonneg, by omega, ?_⟩
  intro hEq
  have hD0 : masterDissipationSum n W f Phi = 0 := by
    unfold masterDissipationSum
    refine sumTo_eq_zero_of_pointwise n _ (fun i hi => sumTo_eq_zero_of_pointwise n _ (fun j hj => ?_))
    rw [hEq i j hi hj]
    int_ring
  refine ⟨hD0, by omega⟩

def rectMul (m : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i k => sumTo m (fun j => A i j * B j k)

def susyPartnerHamPlus (a _b : Nat) (D Dstar : Nat → Nat → Int) : Nat → Nat → Int :=
  rectMul a Dstar D

def susyPartnerHamMinus (_a b : Nat) (D Dstar : Nat → Nat → Int) : Nat → Nat → Int :=
  rectMul b D Dstar

def actPowLeft (n : Nat) (H : Nat → Nat → Int) : Nat → (Nat → Nat → Int) → (Nat → Nat → Int)
  | 0, X => X
  | k + 1, X => rectMul n H (actPowLeft n H k X)

def actPowRight (n : Nat) (H : Nat → Nat → Int) : (Nat → Nat → Int) → Nat → (Nat → Nat → Int)
  | X, 0 => X
  | X, k + 1 => rectMul n (actPowRight n H X k) H

def matPowPos (n : Nat) (H : Nat → Nat → Int) : Nat → (Nat → Nat → Int)
  | 0 => H
  | k + 1 => rectMul n H (matPowPos n H k)

theorem rectMul_assoc (m p : Nat) (A B C : Nat → Nat → Int) :
    rectMul p (rectMul m A B) C = rectMul m A (rectMul p B C) := by
  funext i l
  unfold rectMul
  have hL : sumTo p (fun k => sumTo m (fun j => A i j * B j k) * C k l) =
      sumTo p (fun k => sumTo m (fun j => A i j * B j k * C k l)) :=
    sumTo_congr p _ _ (fun k _ => flipEqTen (sumTo_mul_right m (fun j => A i j * B j k) (C k l)))
  have hR : sumTo m (fun j => A i j * sumTo p (fun k => B j k * C k l)) =
      sumTo m (fun j => sumTo p (fun k => A i j * B j k * C k l)) :=
    sumTo_congr m _ _ (fun j _ => by
      rw [← sumTo_mul_left p (A i j) (fun k => B j k * C k l)]
      exact sumTo_congr p _ _ (fun k _ => by int_ring))
  rw [hL, hR, sumTo_comm (fun k j => A i j * B j k * C k l) p m]

theorem trace_rectMul_comm (a b : Nat) (X Y : Nat → Nat → Int) :
    traceN b (rectMul a X Y) = traceN a (rectMul b Y X) := by
  unfold traceN rectMul
  rw [sumTo_comm (fun j i => X j i * Y i j) b a]
  exact sumTo_congr a _ _ (fun i _ => sumTo_congr b _ _ (fun j _ => Int.mul_comm (X j i) (Y i j)))

theorem rectMul_actPowRight_assoc (m n : Nat) (H X Y : Nat → Nat → Int) :
    ∀ k : Nat, rectMul m X (actPowRight n H Y k) = actPowRight n H (rectMul m X Y) k
  | 0 => rfl
  | k + 1 => by
    unfold actPowRight
    rw [← rectMul_assoc m n X (actPowRight n H Y k) H, rectMul_actPowRight_assoc m n H X Y k]

theorem witten_susy_intertwining_of_partner_hamiltonian_powers_for_rectangular_d_all_k
    (a b : Nat) (D Dstar : Nat → Nat → Int) :
    ∀ k : Nat,
      actPowLeft a (susyPartnerHamMinus a b D Dstar) k D = actPowRight b (susyPartnerHamPlus a b D Dstar) D k ∧
      actPowLeft b (susyPartnerHamPlus a b D Dstar) k Dstar = actPowRight a (susyPartnerHamMinus a b D Dstar) Dstar k
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := witten_susy_intertwining_of_partner_hamiltonian_powers_for_rectangular_d_all_k a b D Dstar k
    refine ⟨?_, ?_⟩
    · unfold actPowLeft
      rw [ih1, rectMul_actPowRight_assoc a b (susyPartnerHamPlus a b D Dstar) (susyPartnerHamMinus a b D Dstar) D k]
      have hBase : rectMul a (susyPartnerHamMinus a b D Dstar) D = rectMul b D (susyPartnerHamPlus a b D Dstar) :=
        rectMul_assoc b a D Dstar D
      rw [hBase]
      clear ih1 ih2 hBase
      induction k with
      | zero => rfl
      | succ m ihm =>
        show rectMul b (actPowRight b (susyPartnerHamPlus a b D Dstar) (rectMul b D (susyPartnerHamPlus a b D Dstar)) m)
            (susyPartnerHamPlus a b D Dstar) =
          rectMul b (actPowRight b (susyPartnerHamPlus a b D Dstar) D (m + 1))
            (susyPartnerHamPlus a b D Dstar)
        rw [ihm]
    · unfold actPowLeft
      rw [ih2, rectMul_actPowRight_assoc b a (susyPartnerHamMinus a b D Dstar) (susyPartnerHamPlus a b D Dstar) Dstar k]
      have hBase : rectMul b (susyPartnerHamPlus a b D Dstar) Dstar = rectMul a Dstar (susyPartnerHamMinus a b D Dstar) :=
        rectMul_assoc a b Dstar D Dstar
      rw [hBase]
      clear ih1 ih2 hBase
      induction k with
      | zero => rfl
      | succ m ihm =>
        show rectMul a (actPowRight a (susyPartnerHamMinus a b D Dstar) (rectMul a Dstar (susyPartnerHamMinus a b D Dstar)) m)
            (susyPartnerHamMinus a b D Dstar) =
          rectMul a (actPowRight a (susyPartnerHamMinus a b D Dstar) Dstar (m + 1))
            (susyPartnerHamMinus a b D Dstar)
        rw [ihm]

theorem witten_partner_power_factorization (a b : Nat) (D Dstar : Nat → Nat → Int) :
    ∀ k : Nat,
      matPowPos b (susyPartnerHamPlus a b D Dstar) k =
        rectMul a Dstar (actPowLeft a (susyPartnerHamMinus a b D Dstar) k D) ∧
      matPowPos a (susyPartnerHamMinus a b D Dstar) k =
        rectMul b (actPowLeft a (susyPartnerHamMinus a b D Dstar) k D) Dstar
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨ihP, ihM⟩ := witten_partner_power_factorization a b D Dstar k
    refine ⟨?_, ?_⟩
    · show rectMul b (susyPartnerHamPlus a b D Dstar) (matPowPos b (susyPartnerHamPlus a b D Dstar) k) =
        rectMul a Dstar (rectMul a (susyPartnerHamMinus a b D Dstar) (actPowLeft a (susyPartnerHamMinus a b D Dstar) k D))
      rw [ihP]
      unfold susyPartnerHamPlus susyPartnerHamMinus
      rw [rectMul_assoc a b Dstar D (rectMul a Dstar (actPowLeft a (rectMul b D Dstar) k D)),
          ← rectMul_assoc b a D Dstar (actPowLeft a (rectMul b D Dstar) k D)]
    · show rectMul a (susyPartnerHamMinus a b D Dstar) (matPowPos a (susyPartnerHamMinus a b D Dstar) k) =
        rectMul b (rectMul a (susyPartnerHamMinus a b D Dstar) (actPowLeft a (susyPartnerHamMinus a b D Dstar) k D)) Dstar
      rw [ihM, rectMul_assoc a b (susyPartnerHamMinus a b D Dstar) (actPowLeft a (susyPartnerHamMinus a b D Dstar) k D) Dstar]

theorem witten_susy_partner_hamiltonians_equal_positive_power_traces_all_k
    (a b k : Nat) (D Dstar : Nat → Nat → Int) :
    traceN b (matPowPos b (susyPartnerHamPlus a b D Dstar) k) =
      traceN a (matPowPos a (susyPartnerHamMinus a b D Dstar) k) ∧
    traceN b (matPowPos b (susyPartnerHamPlus a b D Dstar) k) -
      traceN a (matPowPos a (susyPartnerHamMinus a b D Dstar) k) = 0 := by
  obtain ⟨hP, hM⟩ := witten_partner_power_factorization a b D Dstar k
  have hEq : traceN b (matPowPos b (susyPartnerHamPlus a b D Dstar) k) =
      traceN a (matPowPos a (susyPartnerHamMinus a b D Dstar) k) := by
    rw [hP, hM]
    exact trace_rectMul_comm a b Dstar (actPowLeft a (susyPartnerHamMinus a b D Dstar) k D)
  exact ⟨hEq, by omega⟩


end DiscreteMath.DiscreteAlgebraicPhysicsCoresCert
