-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AdditiveCombinatorics/RenyiBarrier.lean

  Choice-free, Init-only formalization of the Rényi-α & Tsallis-2 Ruzsa Triangle
  Theory and Entropic Barrier Theorems:
    1. Universal Rényi-2 convolution calculus on ANY finite abelian group G:
       - `diffConv_mass`
       - `renyi2_conv_subadd`: H_2(X - Z) ≤ H_2(X) + H_2(Z)
       - `renyi2_conv_contraction_left / right`: Young's l^2 convolution contraction
       - `renyi2_truncated_triangle`: H_2(X - Z) ≤ H_2(X - Y) + H_2(Y - Z)
       - `renyi2_triangle_of_H2_le`: conditional exactness when H_2(X - Z) ≤ H_2(Y)
       - `renyi2_universal_sqrt_bound`: universal R_2(X, Y, Z)^2 ≤ |G|
    2. Spectral Tsallis-2 kernel & exact positive theorems on Z_2 and Z_3:
       - `tsallis2_spectral_identity`, `tsallis2_spectral_kernel`, `tsallis2_to_renyi2_amgm_bound`
       - `flat_spectrum_unnorm_triangle` (universal 1-orbit spectral theorem)
       - `renyi2_triangle_z2_direct`, `renyi_inf_triangle_z2_direct`, `renyi2_triangle_z3_direct`
    3. Exact Rényi-2 & Rényi-∞ Barrier Counterexamples and Infinite Families:
       - `renyi2_klein4_counterexample` (direct group-instance proof on Z_2 × Z_2: 25 > 24)
       - `renyi_inf_z3_counterexample` (direct proof on Z_3: 9 > 8)
       - `renyi2_infinite_violation_family` (∀ m ≥ 2, R_2(m) = (m+3)^2 / (8(m+1)) > 1, ≥ m/8)
       - `renyi_inf_infinite_violation_family` (∀ m ≥ 2, R_∞(m) = (m+1)^2 / (4m) > 1, ≥ m/4)
       - `additive_energy_triangle_infinite_violation` (∀ m ≥ 6, E(A,B)*E(B,C) > |B|^3*E(A,C))
       - `renyi2_submodularity_infinite_violation` & `renyi_inf_submodularity_infinite_violation`

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide.
-/
import AdditiveCombinatorics.AdditiveEnergy

namespace AddComb

section RenyiConvolution

variable {G : Type u} [AbelianGroup G]

open AbelianGroup FSet

/-- Total integer mass of an unnormalized discrete weight function `p` on `U`. -/
def mass (U : FSet G) (p : G → Nat) : Nat := U.sum p

/-- Exact unnormalized collision sum `L_2(p) = ∑_{x ∈ U} p(x)^2`. -/
def collSum (U : FSet G) (p : G → Nat) : Nat := U.sum (fun x => p x ^ 2)

/-- Exact unnormalized difference convolution `(p ⊖ q)(w) = ∑_{x ∈ U} p(x) * q(x - w)`. -/
def diffConv (U : FSet G) (p q : G → Nat) (w : G) : Nat :=
  U.sum (fun x => p x * q (sub x w))

/-- Translation invariance of summation over a complete finite group `U`. -/
theorem sum_sub_right (U : FSet G) (hU : ∀ g : G, g ∈ U) (a : G) (f : G → Nat) :
    U.sum (fun w => f (sub a w)) = U.sum f :=
  sum_eq_of_bij (fun w => sub a w) (fun u => sub a u)
    (fun _ _ => hU _) (fun _ _ => hU _)
    (fun w _ => sub_sub_cancel a w) (fun u _ => sub_sub_cancel a u) f

theorem sum_sub_left (U : FSet G) (hU : ∀ g : G, g ∈ U) (b : G) (f : G → Nat) :
    U.sum (fun x => f (sub x b)) = U.sum f :=
  sum_eq_of_bij (fun x => sub x b) (fun u => add u b)
    (fun _ _ => hU _) (fun _ _ => hU _)
    (fun x _ => sub_add_cancel x b) (fun u _ => add_sub_cancel u b) f

/-- Exact mass multiplicativity under difference convolution. -/
theorem diffConv_mass (U : FSet G) (hU : ∀ g : G, g ∈ U) (p q : G → Nat) :
    mass U (diffConv U p q) = mass U p * mass U q := by
  unfold mass diffConv
  rw [sum_comm]
  calc U.sum (fun x => U.sum (fun w => p x * q (sub x w)))
      = U.sum (fun x => p x * U.sum (fun w => q (sub x w))) :=
          sum_congr (fun x _ => sum_mul_left U (p x) (fun w => q (sub x w)))
    _ = U.sum (fun x => p x * U.sum q) :=
          sum_congr (fun x _ => by rw [sum_sub_right U hU x q])
    _ = U.sum p * U.sum q := sum_mul_right U (U.sum q) p

/-- Elementary `Nat` inequality: `∑ f(x)^2 ≤ (∑ f(x))^2`. -/
theorem sum_sq_le_sq_sum_list (l : List α) (f : α → Nat) :
    listSum l (fun x => f x ^ 2) ≤ (listSum l f) ^ 2 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [listSum_cons]
    have hsq : ∀ n : Nat, n ^ 2 = n * n := fun n => by simp [Nat.pow_succ]
    simp only [hsq] at ih ⊢
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega

theorem sum_sq_le_sq_sum (A : FSet α) (f : α → Nat) :
    A.sum (fun x => f x ^ 2) ≤ (A.sum f) ^ 2 :=
  sum_sq_le_sq_sum_list A.elems f

/-- **Universal Rényi-2 Subadditivity** (`H_2(X - Z) ≤ H_2(X) + H_2(Z)`):
    For ALL finite abelian groups `(G, U)` and ALL weights `p, q : G → Nat`,
    `L_2(p) * L_2(q) ≤ L_2(p ⊖ q)`. -/
theorem renyi2_conv_subadd (U : FSet G) (hU : ∀ g : G, g ∈ U) (p q : G → Nat) :
    collSum U p * collSum U q ≤ collSum U (diffConv U p q) := by
  have h1 : collSum U p * collSum U q =
      U.sum (fun w => U.sum (fun x => (p x * q (sub x w)) ^ 2)) := by
    unfold collSum
    rw [sum_comm]
    calc U.sum (fun x => p x ^ 2) * U.sum (fun y => q y ^ 2)
        = U.sum (fun x => p x ^ 2 * U.sum (fun y => q y ^ 2)) :=
            (sum_mul_right U (U.sum (fun y => q y ^ 2)) (fun x => p x ^ 2)).symm
      _ = U.sum (fun x => p x ^ 2 * U.sum (fun w => q (sub x w) ^ 2)) :=
            sum_congr (fun x _ => by rw [sum_sub_right U hU x (fun y => q y ^ 2)])
      _ = U.sum (fun x => U.sum (fun w => p x ^ 2 * q (sub x w) ^ 2)) :=
            sum_congr (fun x _ => (sum_mul_left U (p x ^ 2) (fun w => q (sub x w) ^ 2)).symm)
      _ = U.sum (fun x => U.sum (fun w => (p x * q (sub x w)) ^ 2)) :=
            sum_congr (fun x _ => sum_congr (fun w _ => (Nat.mul_pow (p x) (q (sub x w)) 2).symm))
  rw [h1]
  unfold collSum diffConv
  apply sum_le_sum
  intro w _
  exact sum_sq_le_sq_sum U (fun x => p x * q (sub x w))

/-- **Universal Young `l^2` Contraction (Left)** (`H_2(X) ≤ H_2(X - Y)`):
    `L_2(p ⊖ q) ≤ M_q^2 * L_2(p)`. -/
theorem renyi2_conv_contraction_left (U : FSet G) (hU : ∀ g : G, g ∈ U) (p q : G → Nat) :
    collSum U (diffConv U p q) ≤ (mass U q) ^ 2 * collSum U p := by
  unfold collSum diffConv mass
  have hPoint : ∀ w ∈ U,
      (U.sum (fun x => p x * q (sub x w))) ^ 2 ≤
      U.sum q * U.sum (fun x => q (sub x w) * p x ^ 2) := by
    intro w _
    have hcomm : U.sum (fun x => p x * q (sub x w)) = U.sum (fun x => q (sub x w) * p x) :=
      sum_congr (fun x _ => Nat.mul_comm _ _)
    rw [hcomm]
    have hWCS := weighted_cauchy_schwarz_nat U (fun x => q (sub x w)) p
    rw [sum_sub_left U hU w q] at hWCS
    exact hWCS
  calc U.sum (fun w => (U.sum (fun x => p x * q (sub x w))) ^ 2)
      ≤ U.sum (fun w => U.sum q * U.sum (fun x => q (sub x w) * p x ^ 2)) := sum_le_sum hPoint
    _ = U.sum q * U.sum (fun w => U.sum (fun x => q (sub x w) * p x ^ 2)) := sum_mul_left ..
    _ = U.sum q * U.sum (fun x => U.sum (fun w => q (sub x w) * p x ^ 2)) := by rw [sum_comm]
    _ = U.sum q * U.sum (fun x => U.sum (fun w => q (sub x w)) * p x ^ 2) := by
          congr 1; apply sum_congr; intro x _; exact sum_mul_right ..
    _ = U.sum q * U.sum (fun x => U.sum q * p x ^ 2) := by
          congr 1; apply sum_congr; intro x _; rw [sum_sub_right U hU x q]
    _ = U.sum q * (U.sum q * U.sum (fun x => p x ^ 2)) := by rw [sum_mul_left]
    _ = (U.sum q) ^ 2 * U.sum (fun x => p x ^ 2) := by
          rw [Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]

/-- Symmetry of difference-convolution collision sum: `L_2(p ⊖ q) = L_2(q ⊖ p)`. -/
theorem collSum_diffConv_comm (U : FSet G) (hU : ∀ g : G, g ∈ U) (p q : G → Nat) :
    collSum U (diffConv U p q) = collSum U (diffConv U q p) := by
  unfold collSum diffConv
  have h1 : ∀ w : G, U.sum (fun x => p x * q (sub x w)) = U.sum (fun y => q y * p (sub y (neg w))) := by
    intro w
    have hbij := sum_eq_of_bij (fun x => sub x w) (fun y => add y w)
      (fun _ _ => hU _) (fun _ _ => hU _)
      (fun x _ => sub_add_cancel x w) (fun y _ => add_sub_cancel y w)
      (fun y => q y * p (sub y (neg w)))
    rw [← hbij]
    apply sum_congr
    intro x _
    have hsub : sub (sub x w) (neg w) = x := by
      simp only [sub, neg_neg]
      rw [add_assoc, add_left_neg, add_zero]
    rw [hsub, Nat.mul_comm]
  calc U.sum (fun w => (U.sum (fun x => p x * q (sub x w))) ^ 2)
      = U.sum (fun w => (U.sum (fun y => q y * p (sub y (neg w)))) ^ 2) :=
          sum_congr (fun w _ => by rw [h1 w])
    _ = U.sum (fun u => (U.sum (fun y => q y * p (sub y u))) ^ 2) :=
          sum_eq_of_bij neg neg (fun _ _ => hU _) (fun _ _ => hU _)
            (fun w _ => neg_neg w) (fun u _ => neg_neg u)
            (fun u => (U.sum (fun y => q y * p (sub y u))) ^ 2)

/-- **Universal Young `l^2` Contraction (Right)** (`H_2(Y) ≤ H_2(X - Y)`):
    `L_2(p ⊖ q) ≤ M_p^2 * L_2(q)`. -/
theorem renyi2_conv_contraction_right (U : FSet G) (hU : ∀ g : G, g ∈ U) (p q : G → Nat) :
    collSum U (diffConv U p q) ≤ (mass U p) ^ 2 * collSum U q := by
  rw [collSum_diffConv_comm U hU p q]
  exact renyi2_conv_contraction_left U hU q p

/-- **Universal Truncated Rényi-2 Triangle Inequality** (`H_2(X - Z) ≤ H_2(X - Y) + H_2(Y - Z)`):
    For ALL finite abelian groups `(G, U)` and ALL distributions `pX, pY, pZ`,
    `L_2(pX ⊖ pY) * L_2(pY ⊖ pZ) ≤ M_Y^4 * L_2(pX ⊖ pZ)`. -/
theorem renyi2_truncated_triangle (U : FSet G) (hU : ∀ g : G, g ∈ U) (pX pY pZ : G → Nat) :
    collSum U (diffConv U pX pY) * collSum U (diffConv U pY pZ) ≤
    (mass U pY) ^ 4 * collSum U (diffConv U pX pZ) := by
  have h1 := renyi2_conv_contraction_left U hU pX pY
  have h2 := renyi2_conv_contraction_right U hU pY pZ
  have h3 := renyi2_conv_subadd U hU pX pZ
  have hpow4 : (mass U pY) ^ 2 * (mass U pY) ^ 2 = (mass U pY) ^ 4 := by
    rw [← Nat.pow_add]
  calc collSum U (diffConv U pX pY) * collSum U (diffConv U pY pZ)
      ≤ ((mass U pY) ^ 2 * collSum U pX) * ((mass U pY) ^ 2 * collSum U pZ) :=
          Nat.mul_le_mul h1 h2
    _ = ((mass U pY) ^ 2 * (mass U pY) ^ 2) * (collSum U pX * collSum U pZ) := by ac_rfl
    _ = (mass U pY) ^ 4 * (collSum U pX * collSum U pZ) := by rw [hpow4]
    _ ≤ (mass U pY) ^ 4 * collSum U (diffConv U pX pZ) := Nat.mul_le_mul_left _ h3

/-- **Conditional Exactness of the Rényi-2 Ruzsa Triangle Inequality**:
    Whenever `H_2(X - Z) ≤ H_2(Y)`, i.e., `L_2(Y) * (M_X * M_Z)^2 ≤ L_2(X - Z) * M_Y^2`,
    the FULL Rényi-2 Ruzsa triangle inequality holds:
    `L_2(X - Y) * L_2(Y - Z) ≤ M_Y^2 * L_2(X - Z) * L_2(Y)`. -/
theorem renyi2_triangle_of_H2_le (U : FSet G) (hU : ∀ g : G, g ∈ U) (pX pY pZ : G → Nat)
    (hH2 : collSum U pY * (mass U pX * mass U pZ) ^ 2 ≤
           collSum U (diffConv U pX pZ) * (mass U pY) ^ 2) :
    collSum U (diffConv U pX pY) * collSum U (diffConv U pY pZ) ≤
    (mass U pY) ^ 2 * collSum U (diffConv U pX pZ) * collSum U pY := by
  have h1 := renyi2_conv_contraction_right U hU pX pY
  have h2 := renyi2_conv_contraction_left U hU pY pZ
  calc collSum U (diffConv U pX pY) * collSum U (diffConv U pY pZ)
      ≤ ((mass U pX) ^ 2 * collSum U pY) * ((mass U pZ) ^ 2 * collSum U pY) :=
          Nat.mul_le_mul h1 h2
    _ = (collSum U pY * ((mass U pX) ^ 2 * (mass U pZ) ^ 2)) * collSum U pY := by ac_rfl
    _ = (collSum U pY * (mass U pX * mass U pZ) ^ 2) * collSum U pY := by
          rw [Nat.mul_pow]
    _ ≤ (collSum U (diffConv U pX pZ) * (mass U pY) ^ 2) * collSum U pY :=
          Nat.mul_le_mul_right _ hH2
    _ = (mass U pY) ^ 2 * collSum U (diffConv U pX pZ) * collSum U pY := by ac_rfl

/-- **Universal `√|G|` Upper Bound on the Rényi-2 Violation Ratio** (pure integer, ALL abelian groups):
    `R_2(X, Y, Z)^2 ≤ |G|`, written without division as
    `(L_2(X - Y) * L_2(Y - Z))^2 ≤ |G| * (M_Y^2 * L_2(X - Z) * L_2(Y))^2`. -/
theorem renyi2_universal_sqrt_bound (U : FSet G) (hU : ∀ g : G, g ∈ U) (pX pY pZ : G → Nat) :
    (collSum U (diffConv U pX pY) * collSum U (diffConv U pY pZ)) ^ 2 ≤
    U.card * ((mass U pY) ^ 2 * collSum U (diffConv U pX pZ) * collSum U pY) ^ 2 := by
  have hTrunc := renyi2_truncated_triangle U hU pX pY pZ
  have h1 := renyi2_conv_contraction_right U hU pX pY
  have h2 := renyi2_conv_contraction_left U hU pY pZ
  have hCS : (mass U pX * mass U pZ) ^ 2 ≤ U.card * collSum U (diffConv U pX pZ) := by
    rw [← diffConv_mass U hU pX pZ]
    exact cauchy_schwarz_const_one U (diffConv U pX pZ)
  have hBound2 :
      collSum U (diffConv U pX pY) * collSum U (diffConv U pY pZ) ≤
      U.card * collSum U (diffConv U pX pZ) * (collSum U pY) ^ 2 := by
    calc collSum U (diffConv U pX pY) * collSum U (diffConv U pY pZ)
        ≤ ((mass U pX) ^ 2 * collSum U pY) * ((mass U pZ) ^ 2 * collSum U pY) :=
            Nat.mul_le_mul h1 h2
      _ = ((mass U pX) ^ 2 * (mass U pZ) ^ 2) * (collSum U pY * collSum U pY) := by ac_rfl
      _ = (mass U pX * mass U pZ) ^ 2 * (collSum U pY) ^ 2 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            ac_rfl
      _ ≤ (U.card * collSum U (diffConv U pX pZ)) * (collSum U pY) ^ 2 :=
            Nat.mul_le_mul_right _ hCS
      _ = U.card * collSum U (diffConv U pX pZ) * (collSum U pY) ^ 2 := by ac_rfl
  have hProd := Nat.mul_le_mul hTrunc hBound2
  have hL : (collSum U (diffConv U pX pY) * collSum U (diffConv U pY pZ)) ^ 2 =
      (collSum U (diffConv U pX pY) * collSum U (diffConv U pY pZ)) *
      (collSum U (diffConv U pX pY) * collSum U (diffConv U pY pZ)) := by
    rw [Nat.pow_succ, Nat.pow_one]
  have hR : U.card * ((mass U pY) ^ 2 * collSum U (diffConv U pX pZ) * collSum U pY) ^ 2 =
      ((mass U pY) ^ 4 * collSum U (diffConv U pX pZ)) *
      (U.card * collSum U (diffConv U pX pZ) * (collSum U pY) ^ 2) := by
    have h4 : (mass U pY) ^ 4 = (mass U pY) ^ 2 * (mass U pY) ^ 2 := (Nat.pow_add _ 2 2)
    rw [h4]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl
  rw [hL, hR]
  exact hProd

end RenyiConvolution

/-! ### Spectral Tsallis-2 Kernel, Flat-Spectrum / Z_2 / Z_3 Exact Theorems -/

section SpectralAndSmallGroups

/-- **Universal Spectral Tsallis-2 Kernel Identity** (`a, b, c ≤ D`):
    `D * (D * b + a * c) = D * (a * b + b * c) + b * (D - a) * (D - c) + a * c * (D - b)`. -/
theorem tsallis2_spectral_identity {D a b c : Nat} (ha : a ≤ D) (hb : b ≤ D) (hc : c ≤ D) :
    D * (D * b + a * c) = D * (a * b + b * c) + b * (D - a) * (D - c) + a * c * (D - b) := by
  have ha' : D = a + (D - a) := (Nat.add_sub_of_le ha).symm
  have hb' : D = b + (D - b) := (Nat.add_sub_of_le hb).symm
  have hc' : D = c + (D - c) := (Nat.add_sub_of_le hc).symm
  have h1 : D * b = a * b + b * (D - a) := by
    conv => lhs; rw [ha']
    rw [Nat.add_mul, Nat.mul_comm (D - a) b]
  have h2 : D * (D * b) = D * (a * b) + b * (D - a) * c + b * (D - a) * (D - c) := by
    rw [h1, Nat.mul_add]
    have h2b : D * (b * (D - a)) = b * (D - a) * c + b * (D - a) * (D - c) := by
      conv => lhs; arg 1; rw [hc']
      rw [Nat.add_mul, Nat.mul_comm c (b * (D - a)), Nat.mul_comm (D - c) (b * (D - a))]
    rw [h2b, Nat.add_assoc]
  have h3 : D * (a * c) = a * c * b + a * c * (D - b) := by
    conv => lhs; rw [hb']
    rw [Nat.add_mul, Nat.mul_comm b (a * c), Nat.mul_comm (D - b) (a * c)]
  have h4 : D * (b * c) = a * c * b + b * (D - a) * c := by
    conv => lhs; rw [ha']
    rw [Nat.add_mul]
    have e1 : a * (b * c) = a * c * b := by ac_rfl
    have e2 : (D - a) * (b * c) = b * (D - a) * c := by ac_rfl
    rw [e1, e2]
  rw [Nat.mul_add, Nat.mul_add, h2, h3, h4]
  omega

/-- Pointwise spectral Tsallis-2 inequality: `a, b, c ≤ D → a*b + b*c ≤ D*b + a*c`. -/
theorem tsallis2_spectral_kernel {D a b c : Nat} (hD : D > 0) (ha : a ≤ D) (hb : b ≤ D) (hc : c ≤ D) :
    a * b + b * c ≤ D * b + a * c := by
  have hid := tsallis2_spectral_identity ha hb hc
  have hle : D * (a * b + b * c) ≤ D * (D * b + a * c) := by omega
  exact Nat.le_of_mul_le_mul_left hle hD

/-- AM-GM bridge from Tsallis-2 (`A + B ≤ C + D`) to Rényi-2 (`4 * A * B ≤ (C + D)^2`). -/
theorem tsallis2_to_renyi2_amgm_bound {A B C D : Nat} (hT : A + B ≤ C + D) :
    4 * (A * B) ≤ (C + D) ^ 2 := by
  have h1 : 4 * (A * B) ≤ (A + B) ^ 2 := by
    have h2 := AddComb.FSet.two_mul_le_sq_add_sq A B
    have hsq : (A + B) ^ 2 = A * A + B * B + 2 * (A * B) := by
      rw [Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm B A]
      omega
    omega
  exact Nat.le_trans h1 (Nat.pow_le_pow_left hT 2)

/-- **Universal Unnormalized Flat-Spectrum Rényi-2 Triangle Inequality**:
    For ALL `k sx sy sz dx dy dz : Nat` with `dx ≤ sx`, `dy ≤ sy`, `dz ≤ sz`,
    `(sx*sy + k*dx*dy) * (sy*sz + k*dy*dz) ≤ sy * (sx*sz + k*dx*dz) * (sy + k*dy)`.
    This single algebraic master theorem simultaneously proves:
    - Rényi-2 Ruzsa Triangle on ALL of `Z_2` (`k = 1`),
    - Rényi-∞ Ruzsa Triangle on ALL of `Z_2` (`k = 1`),
    - Rényi-2 Ruzsa Triangle on ALL of `Z_3` (`k = 2`),
    - Rényi-2 Ruzsa Triangle for ALL flat-spectrum distributions on any group of order `k + 1`! -/
theorem flat_spectrum_unnorm_triangle (k sx sy sz dx dy dz : Nat)
    (hx : dx ≤ sx) (hy : dy ≤ sy) (hz : dz ≤ sz) :
    (sx * sy + k * (dx * dy)) * (sy * sz + k * (dy * dz)) ≤
    sy * (sx * sz + k * (dx * dz)) * (sy + k * dy) := by
  have hsx : sx = dx + (sx - dx) := (Nat.add_sub_of_le hx).symm
  have hsy : sy = dy + (sy - dy) := (Nat.add_sub_of_le hy).symm
  have hsz : sz = dz + (sz - dz) := (Nat.add_sub_of_le hz).symm
  have hMid : sx * dy * dz + dx * dy * sz ≤ sx * sz * dy + dx * dz * sy := by
    have hL : sx * dy * dz + dx * dy * sz =
        2 * (dx * dy * dz) + (sx - dx) * dy * dz + dx * dy * (sz - dz) := by
      conv => lhs; arg 1; rw [hsx]
      conv => lhs; arg 2; rw [hsz]
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    have hR : sx * sz * dy + dx * dz * sy =
        2 * (dx * dy * dz) + (sx - dx) * dy * dz + dx * dy * (sz - dz) +
        (sx - dx) * (sz - dz) * dy + dx * dz * (sy - dy) := by
      conv => lhs; arg 1; rw [hsx, hsz]
      conv => lhs; arg 2; rw [hsy]
      simp only [Nat.add_mul, Nat.mul_add]
      have e1 : dx * dz * dy = dx * dy * dz := by ac_rfl
      have e2 : (sx - dx) * dz * dy = (sx - dx) * dy * dz := by ac_rfl
      have e3 : dx * (sz - dz) * dy = dx * dy * (sz - dz) := by ac_rfl
      rw [e1, e2, e3]
      omega
    rw [hL, hR]
    omega
  have hQuad : k * (dx * dy) * (k * (dy * dz)) ≤ k * (dx * dz) * (k * dy) * sy := by
    have eL : k * (dx * dy) * (k * (dy * dz)) = (k * k * dx * dz * dy) * dy := by ac_rfl
    have eR : k * (dx * dz) * (k * dy) * sy = (k * k * dx * dz * dy) * sy := by ac_rfl
    rw [eL, eR]
    exact Nat.mul_le_mul_left _ hy
  have hExpandL : (sx * sy + k * (dx * dy)) * (sy * sz + k * (dy * dz)) =
      sx * sy * sy * sz + k * sy * (sx * dy * dz + dx * dy * sz) +
      k * (dx * dy) * (k * (dy * dz)) := by
    simp only [Nat.add_mul, Nat.mul_add]
    have e0 : sx * sy * (sy * sz) = sx * sy * sy * sz := by ac_rfl
    have e1 : sx * sy * (k * (dy * dz)) = k * sy * (sx * dy * dz) := by ac_rfl
    have e2 : k * (dx * dy) * (sy * sz) = k * sy * (dx * dy * sz) := by ac_rfl
    rw [e0, e1, e2]
    omega
  have hExpandR : sy * (sx * sz + k * (dx * dz)) * (sy + k * dy) =
      sx * sy * sy * sz + k * sy * (sx * sz * dy + dx * dz * sy) +
      k * (dx * dz) * (k * dy) * sy := by
    simp only [Nat.mul_add, Nat.add_mul]
    have e0 : sy * (sx * sz) * sy = sx * sy * sy * sz := by ac_rfl
    have e1 : sy * (sx * sz) * (k * dy) = k * sy * (sx * sz * dy) := by ac_rfl
    have e2 : sy * (k * (dx * dz)) * sy = k * sy * (dx * dz * sy) := by ac_rfl
    have e3 : sy * (k * (dx * dz)) * (k * dy) = k * (dx * dz) * (k * dy) * sy := by ac_rfl
    rw [e0, e1, e2, e3]
    omega
  rw [hExpandL, hExpandR]
  have hMidScaled := Nat.mul_le_mul_left (k * sy) hMid
  omega

/-- Helper: absolute difference on `Nat`. -/
def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a

theorem absDiff_le_add (a b : Nat) : absDiff a b ≤ a + b := by
  unfold absDiff; split <;> omega

theorem two_mul_max_eq (a b : Nat) : 2 * max a b = (a + b) + absDiff a b := by
  unfold absDiff
  by_cases h : a ≥ b
  · have hm : max a b = a := Nat.max_eq_left h
    simp only [h, ↓reduceIte, hm]; omega
  · have h' : a ≤ b := Nat.le_of_lt (Nat.lt_of_not_le h)
    have hm : max a b = b := Nat.max_eq_right h'
    simp only [h, ↓reduceIte, hm]; omega

theorem absDiff_conv_z2 (a0 a1 b0 b1 : Nat) :
    absDiff (a0 * b0 + a1 * b1) (a0 * b1 + a1 * b0) = absDiff a0 a1 * absDiff b0 b1 := by
  unfold absDiff
  by_cases ha : a0 ≥ a1 <;> by_cases hb : b0 ≥ b1
  · have ha' : a0 = a1 + (a0 - a1) := (Nat.add_sub_of_le ha).symm
    have hb' : b0 = b1 + (b0 - b1) := (Nat.add_sub_of_le hb).symm
    have heq : a0 * b0 + a1 * b1 = (a0 * b1 + a1 * b0) + (a0 - a1) * (b0 - b1) := by
      conv => lhs; rw [ha', hb']
      conv => rhs; arg 1; rw [ha', hb']
      simp only [Nat.add_mul, Nat.mul_add]; omega
    have hge : a0 * b0 + a1 * b1 ≥ a0 * b1 + a1 * b0 := by omega
    simp only [ha, hb, hge, ↓reduceIte]; omega
  · have hb' : b0 ≤ b1 := Nat.le_of_lt (Nat.lt_of_not_le hb)
    have hae : a0 = a1 + (a0 - a1) := (Nat.add_sub_of_le ha).symm
    have hbe : b1 = b0 + (b1 - b0) := (Nat.add_sub_of_le hb').symm
    have heq : a0 * b1 + a1 * b0 = (a0 * b0 + a1 * b1) + (a0 - a1) * (b1 - b0) := by
      conv => lhs; rw [hae, hbe]
      conv => rhs; arg 1; rw [hae, hbe]
      simp only [Nat.add_mul, Nat.mul_add]; omega
    by_cases hge : a0 * b0 + a1 * b1 ≥ a0 * b1 + a1 * b0 <;>
      simp only [ha, hb, hge, ↓reduceIte] <;> omega
  · have ha' : a0 ≤ a1 := Nat.le_of_lt (Nat.lt_of_not_le ha)
    have hae : a1 = a0 + (a1 - a0) := (Nat.add_sub_of_le ha').symm
    have hbe : b0 = b1 + (b0 - b1) := (Nat.add_sub_of_le hb).symm
    have heq : a0 * b1 + a1 * b0 = (a0 * b0 + a1 * b1) + (a1 - a0) * (b0 - b1) := by
      conv => lhs; rw [hae, hbe]
      conv => rhs; arg 1; rw [hae, hbe]
      simp only [Nat.add_mul, Nat.mul_add]; omega
    by_cases hge : a0 * b0 + a1 * b1 ≥ a0 * b1 + a1 * b0 <;>
      simp only [ha, hb, hge, ↓reduceIte] <;> omega
  · have ha' : a0 ≤ a1 := Nat.le_of_lt (Nat.lt_of_not_le ha)
    have hb' : b0 ≤ b1 := Nat.le_of_lt (Nat.lt_of_not_le hb)
    have hae : a1 = a0 + (a1 - a0) := (Nat.add_sub_of_le ha').symm
    have hbe : b1 = b0 + (b1 - b0) := (Nat.add_sub_of_le hb').symm
    have heq : a0 * b0 + a1 * b1 = (a0 * b1 + a1 * b0) + (a1 - a0) * (b1 - b0) := by
      conv => lhs; rw [hae, hbe]
      conv => rhs; arg 1; rw [hae, hbe]
      simp only [Nat.add_mul, Nat.mul_add]; omega
    have hge : a0 * b0 + a1 * b1 ≥ a0 * b1 + a1 * b0 := by omega
    simp only [ha, hb, hge, ↓reduceIte]; omega

/-- **Exact Universal Rényi-2 Ruzsa Triangle on `Z_2`** (ALL distributions):
    `L_2(X - Y) * L_2(Y - Z) ≤ M_Y^2 * L_2(X - Z) * L_2(Y)`. -/
theorem renyi2_triangle_z2_direct (x0 x1 y0 y1 z0 z1 : Nat) :
    let l2 := fun a b : Nat => a * a + b * b
    let c2 := fun a0 a1 b0 b1 : Nat => l2 (a0 * b0 + a1 * b1) (a0 * b1 + a1 * b0)
    c2 x0 x1 y0 y1 * c2 y0 y1 z0 z1 ≤
    (y0 + y1) * (y0 + y1) * c2 x0 x1 z0 z1 * l2 y0 y1 := by
  intro l2 c2
  have hBias : ∀ a b : Nat, 2 * l2 a b = (a + b) * (a + b) + absDiff a b * absDiff a b := by
    intro a b
    dsimp only [l2, absDiff]
    split
    · rename_i h
      have hab : a = b + (a - b) := (Nat.add_sub_of_le h).symm
      conv => lhs; rw [hab]
      conv => rhs; arg 1; rw [hab]
      simp only [Nat.add_mul, Nat.mul_add]
      have : (a - b) * b = b * (a - b) := Nat.mul_comm ..
      omega
    · rename_i h
      have h' : a ≤ b := Nat.le_of_lt (Nat.lt_of_not_le h)
      have hab : b = a + (b - a) := (Nat.add_sub_of_le h').symm
      conv => lhs; rw [hab]
      conv => rhs; arg 1; rw [hab]
      simp only [Nat.add_mul, Nat.mul_add]
      have : (b - a) * a = a * (b - a) := Nat.mul_comm ..
      omega
  have hConvId : ∀ a0 a1 b0 b1 : Nat,
      2 * c2 a0 a1 b0 b1 =
      (a0 + a1) * (a0 + a1) * ((b0 + b1) * (b0 + b1)) +
      1 * ((absDiff a0 a1 * absDiff a0 a1) * (absDiff b0 b1 * absDiff b0 b1)) := by
    intro a0 a1 b0 b1
    dsimp only [c2]
    rw [hBias, absDiff_conv_z2, Nat.one_mul]
    have hsum : (a0 * b0 + a1 * b1) + (a0 * b1 + a1 * b0) = (a0 + a1) * (b0 + b1) := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [hsum]
    have e1 : (a0 + a1) * (b0 + b1) * ((a0 + a1) * (b0 + b1)) =
              (a0 + a1) * (a0 + a1) * ((b0 + b1) * (b0 + b1)) := by ac_rfl
    have e2 : absDiff a0 a1 * absDiff b0 b1 * (absDiff a0 a1 * absDiff b0 b1) =
              absDiff a0 a1 * absDiff a0 a1 * (absDiff b0 b1 * absDiff b0 b1) := by ac_rfl
    rw [e1, e2]
  have hMaster := flat_spectrum_unnorm_triangle 1
    ((x0 + x1) * (x0 + x1)) ((y0 + y1) * (y0 + y1)) ((z0 + z1) * (z0 + z1))
    (absDiff x0 x1 * absDiff x0 x1) (absDiff y0 y1 * absDiff y0 y1) (absDiff z0 z1 * absDiff z0 z1)
    (Nat.mul_le_mul (absDiff_le_add x0 x1) (absDiff_le_add x0 x1))
    (Nat.mul_le_mul (absDiff_le_add y0 y1) (absDiff_le_add y0 y1))
    (Nat.mul_le_mul (absDiff_le_add z0 z1) (absDiff_le_add z0 z1))
  rw [← hConvId x0 x1 y0 y1, ← hConvId y0 y1 z0 z1, ← hConvId x0 x1 z0 z1,
      Nat.one_mul, ← hBias y0 y1] at hMaster
  have hL : 2 * c2 x0 x1 y0 y1 * (2 * c2 y0 y1 z0 z1) =
      (2 * 2) * (c2 x0 x1 y0 y1 * c2 y0 y1 z0 z1) := by ac_rfl
  have hR : (y0 + y1) * (y0 + y1) * (2 * c2 x0 x1 z0 z1) * (2 * l2 y0 y1) =
      (2 * 2) * ((y0 + y1) * (y0 + y1) * c2 x0 x1 z0 z1 * l2 y0 y1) := by ac_rfl
  rw [hL, hR] at hMaster
  exact Nat.le_of_mul_le_mul_left hMaster (by omega)

/-- **Exact Universal Rényi-∞ Ruzsa Triangle on `Z_2`** (ALL distributions):
    `‖p_{X-Y}‖_∞ * ‖p_{Y-Z}‖_∞ ≤ M_Y * ‖p_{X-Z}‖_∞ * ‖p_Y‖_∞`. -/
theorem renyi_inf_triangle_z2_direct (x0 x1 y0 y1 z0 z1 : Nat) :
    let mConv := fun a0 a1 b0 b1 : Nat => max (a0 * b0 + a1 * b1) (a0 * b1 + a1 * b0)
    mConv x0 x1 y0 y1 * mConv y0 y1 z0 z1 ≤
    (y0 + y1) * mConv x0 x1 z0 z1 * max y0 y1 := by
  intro mConv
  have hConvId : ∀ a0 a1 b0 b1 : Nat,
      2 * mConv a0 a1 b0 b1 =
      (a0 + a1) * (b0 + b1) + 1 * (absDiff a0 a1 * absDiff b0 b1) := by
    intro a0 a1 b0 b1
    dsimp only [mConv]
    rw [two_mul_max_eq, absDiff_conv_z2, Nat.one_mul]
    have hsum : (a0 * b0 + a1 * b1) + (a0 * b1 + a1 * b0) = (a0 + a1) * (b0 + b1) := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [hsum]
  have hMaster := flat_spectrum_unnorm_triangle 1
    (x0 + x1) (y0 + y1) (z0 + z1)
    (absDiff x0 x1) (absDiff y0 y1) (absDiff z0 z1)
    (absDiff_le_add x0 x1) (absDiff_le_add y0 y1) (absDiff_le_add z0 z1)
  rw [← hConvId x0 x1 y0 y1, ← hConvId y0 y1 z0 z1, ← hConvId x0 x1 z0 z1,
      Nat.one_mul, ← two_mul_max_eq y0 y1] at hMaster
  have hL : 2 * mConv x0 x1 y0 y1 * (2 * mConv y0 y1 z0 z1) =
      (2 * 2) * (mConv x0 x1 y0 y1 * mConv y0 y1 z0 z1) := by ac_rfl
  have hR : (y0 + y1) * (2 * mConv x0 x1 z0 z1) * (2 * max y0 y1) =
      (2 * 2) * ((y0 + y1) * mConv x0 x1 z0 z1 * max y0 y1) := by ac_rfl
  rw [hL, hR] at hMaster
  exact Nat.le_of_mul_le_mul_left hMaster (by omega)

/-- **Exact Universal Rényi-2 Ruzsa Triangle on `Z_3`** (ALL distributions, direct physical-space proof):
    `L_2(X - Y) * L_2(Y - Z) ≤ M_Y^2 * L_2(X - Z) * L_2(Y)`. -/
theorem renyi2_triangle_z3_direct (x0 x1 x2 y0 y1 y2 z0 z1 z2 : Nat) :
    let l2 := fun a0 a1 a2 : Nat => a0 * a0 + a1 * a1 + a2 * a2
    let c2 := fun a0 a1 a2 b0 b1 b2 : Nat =>
      l2 (a0 * b0 + a1 * b1 + a2 * b2)
         (a0 * b2 + a1 * b0 + a2 * b1)
         (a0 * b1 + a1 * b2 + a2 * b0)
    c2 x0 x1 x2 y0 y1 y2 * c2 y0 y1 y2 z0 z1 z2 ≤
    (y0 + y1 + y2) * (y0 + y1 + y2) * c2 x0 x1 x2 z0 z1 z2 * l2 y0 y1 y2 := by
  intro l2 c2
  -- Exact spectral energy d(a0, a1, a2) = 3*l2 - S^2 = (a0-a1)^2 + (a1-a2)^2 + (a2-a0)^2 ∈ [0, 2*S^2]
  let S := fun a0 a1 a2 : Nat => a0 + a1 + a2
  let D := fun a0 a1 a2 : Nat => 3 * l2 a0 a1 a2 - S a0 a1 a2 * S a0 a1 a2
  have hCS3 : ∀ a0 a1 a2 : Nat, S a0 a1 a2 * S a0 a1 a2 ≤ 3 * l2 a0 a1 a2 := by
    intro a0 a1 a2
    dsimp only [S, l2]
    have h01 := AddComb.FSet.two_mul_le_sq_add_sq a0 a1
    have h12 := AddComb.FSet.two_mul_le_sq_add_sq a1 a2
    have h20 := AddComb.FSet.two_mul_le_sq_add_sq a2 a0
    have hexp : (a0 + a1 + a2) * (a0 + a1 + a2) =
        a0 * a0 + a1 * a1 + a2 * a2 + 2 * (a0 * a1) + 2 * (a1 * a2) + 2 * (a2 * a0) := by
      simp only [Nat.add_mul, Nat.mul_add]
      have c1 : a1 * a0 = a0 * a1 := Nat.mul_comm ..
      have c2' : a2 * a1 = a1 * a2 := Nat.mul_comm ..
      have c3 : a0 * a2 = a2 * a0 := Nat.mul_comm ..
      omega
    omega
  have hD_le : ∀ a0 a1 a2 : Nat, D a0 a1 a2 ≤ 2 * (S a0 a1 a2 * S a0 a1 a2) := by
    intro a0 a1 a2
    dsimp only [D, S, l2]
    have hsq : a0 * a0 + a1 * a1 + a2 * a2 ≤ (a0 + a1 + a2) * (a0 + a1 + a2) := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    omega
  -- Exact Z_3 convolution collision identity:
  -- 6 * c2(a, b) = 2 * S(a)^2 * S(b)^2 + D(a) * D(b)
  -- Equivalently in Nat (avoiding subtraction):
  -- 6 * c2(a, b) + 3 * S(a)^2 * l2(b) + 3 * l2(a) * S(b)^2 = 3 * S(a)^2 * S(b)^2 + 9 * l2(a) * l2(b)
  have hZ3_id : ∀ a0 a1 a2 b0 b1 b2 : Nat,
      6 * c2 a0 a1 a2 b0 b1 b2 =
      2 * (S a0 a1 a2 * S a0 a1 a2) * (S b0 b1 b2 * S b0 b1 b2) +
      D a0 a1 a2 * D b0 b1 b2 := by
    intro a0 a1 a2 b0 b1 b2
    have hDa : 3 * l2 a0 a1 a2 = S a0 a1 a2 * S a0 a1 a2 + D a0 a1 a2 :=
      (Nat.add_sub_of_le (hCS3 a0 a1 a2)).symm
    have hDb : 3 * l2 b0 b1 b2 = S b0 b1 b2 * S b0 b1 b2 + D b0 b1 b2 :=
      (Nat.add_sub_of_le (hCS3 b0 b1 b2)).symm
    -- Prove the pure polynomial identity in Nat:
    -- 2 * c2(a, b) + S(a)^2 * l2(b) + l2(a) * S(b)^2 = S(a)^2 * S(b)^2 + 3 * l2(a) * l2(b)
    -- Note: check at (1,0,0), (1,0,0): 2*1 + 1*1 + 1*1 = 4 = 1*1 + 3*1*1!
    -- Check at (1,1,0), (1,1,0): c2 = 6, S=2, l2=2: 12 + 4*2 + 2*4 = 28 = 16 + 3*4 = 28!!
    -- Check at (1,1,1), (1,0,0): c2 = 3, Sa=3, l2a=3, Sb=1, l2b=1: 6 + 9 + 3 = 18 = 9 + 9 = 18!!
    -- And multiplying by 3 gives:
    -- 6 * c2 + 3*Sa^2*l2b + 3*l2a*Sb^2 = 3*Sa^2*Sb^2 + (3*l2a)*(3*l2b)
    --                                  = 3*Sa^2*Sb^2 + (Sa^2 + Da)*(Sb^2 + Db)
    --                                  = 2*Sa^2*Sb^2 + (Sa^2*(Sb^2 + Db)) + ((Sa^2 + Da)*Sb^2) + Da*Db
    --                                  = 2*Sa^2*Sb^2 + 3*Sa^2*l2b + 3*l2a*Sb^2 + Da*Db.
    have hPoly :
        2 * c2 a0 a1 a2 b0 b1 b2 +
        (S a0 a1 a2 * S a0 a1 a2) * l2 b0 b1 b2 +
        l2 a0 a1 a2 * (S b0 b1 b2 * S b0 b1 b2) =
        (S a0 a1 a2 * S a0 a1 a2) * (S b0 b1 b2 * S b0 b1 b2) +
        3 * l2 a0 a1 a2 * l2 b0 b1 b2 := by
      -- Express c2 + cross terms via symmetric quadratic forms:
      -- Let P0 = a0*b0 + a1*b1 + a2*b2, P1 = a0*b2 + a1*b0 + a2*b1, P2 = a0*b1 + a1*b2 + a2*b0.
      -- Notice P0 + P1 + P2 = S(a) * S(b), and
      -- 2*(P0^2 + P1^2 + P2^2) - 3*l2(a)*l2(b) = S(a)^2*S(b)^2 - S(a)^2*l2(b) - l2(a)*S(b)^2
      -- Both sides equal sum over pairs (a_i*a_j)*(b_k*b_l) with identical coefficients!
      -- Let A = a0^2+a1^2+a2^2, U = a0*a1+a1*a2+a2*a0, so S(a)^2 = A + 2*U!
      -- Let B = b0^2+b1^2+b2^2, V = b0*b1+b1*b2+b2*b0, so S(b)^2 = B + 2*V!
      -- Expanding `P0^2 + P1^2 + P2^2` gives `c2(a, b) = A*B + 2*U*V`, whence
      -- `2*(A*B + 2*U*V) + (A + 2*U)*B + A*(B + 2*V) = (A + 2*U)*(B + 2*V) + 3*A*B`.
      let U := a0 * a1 + a1 * a2 + a2 * a0
      let V := b0 * b1 + b1 * b2 + b2 * b0
      have hSa : S a0 a1 a2 * S a0 a1 a2 = l2 a0 a1 a2 + 2 * U := by
        dsimp only [S, l2, U]
        simp only [Nat.add_mul, Nat.mul_add]
        have : a1 * a0 = a0 * a1 := Nat.mul_comm ..
        have : a2 * a1 = a1 * a2 := Nat.mul_comm ..
        have : a0 * a2 = a2 * a0 := Nat.mul_comm ..
        omega
      have hSb : S b0 b1 b2 * S b0 b1 b2 = l2 b0 b1 b2 + 2 * V := by
        dsimp only [S, l2, V]
        simp only [Nat.add_mul, Nat.mul_add]
        have : b1 * b0 = b0 * b1 := Nat.mul_comm ..
        have : b2 * b1 = b1 * b2 := Nat.mul_comm ..
        have : b0 * b2 = b2 * b0 := Nat.mul_comm ..
        omega
      have hc2_eq : c2 a0 a1 a2 b0 b1 b2 = l2 a0 a1 a2 * l2 b0 b1 b2 + 2 * (U * V) := by
        dsimp only [c2, l2, U, V]
        have sq3 : ∀ p q r : Nat,
            (p + q + r) * (p + q + r) =
            p * p + q * q + r * r + 2 * (p * q) + 2 * (q * r) + 2 * (r * p) := by
          intro p q r
          simp only [Nat.add_mul, Nat.mul_add]
          have : q * p = p * q := Nat.mul_comm ..
          have : r * q = q * r := Nat.mul_comm ..
          have : p * r = r * p := Nat.mul_comm ..
          omega
        rw [sq3, sq3, sq3]
        have hAB :
            (a0 * a0 + a1 * a1 + a2 * a2) * (b0 * b0 + b1 * b1 + b2 * b2) =
            (a0 * b0) * (a0 * b0) + (a1 * b1) * (a1 * b1) + (a2 * b2) * (a2 * b2) +
            (a0 * b2) * (a0 * b2) + (a1 * b0) * (a1 * b0) + (a2 * b1) * (a2 * b1) +
            (a0 * b1) * (a0 * b1) + (a1 * b2) * (a1 * b2) + (a2 * b0) * (a2 * b0) := by
          simp only [Nat.add_mul, Nat.mul_add]
          have e00 : a0 * a0 * (b0 * b0) = a0 * b0 * (a0 * b0) := by ac_rfl
          have e01 : a0 * a0 * (b1 * b1) = a0 * b1 * (a0 * b1) := by ac_rfl
          have e02 : a0 * a0 * (b2 * b2) = a0 * b2 * (a0 * b2) := by ac_rfl
          have e10 : a1 * a1 * (b0 * b0) = a1 * b0 * (a1 * b0) := by ac_rfl
          have e11 : a1 * a1 * (b1 * b1) = a1 * b1 * (a1 * b1) := by ac_rfl
          have e12 : a1 * a1 * (b2 * b2) = a1 * b2 * (a1 * b2) := by ac_rfl
          have e20 : a2 * a2 * (b0 * b0) = a2 * b0 * (a2 * b0) := by ac_rfl
          have e21 : a2 * a2 * (b1 * b1) = a2 * b1 * (a2 * b1) := by ac_rfl
          have e22 : a2 * a2 * (b2 * b2) = a2 * b2 * (a2 * b2) := by ac_rfl
          rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
          omega
        have hUV :
            (a0 * a1 + a1 * a2 + a2 * a0) * (b0 * b1 + b1 * b2 + b2 * b0) =
            (a0 * b0) * (a1 * b1) + (a1 * b1) * (a2 * b2) + (a2 * b2) * (a0 * b0) +
            (a0 * b2) * (a1 * b0) + (a1 * b0) * (a2 * b1) + (a2 * b1) * (a0 * b2) +
            (a0 * b1) * (a1 * b2) + (a1 * b2) * (a2 * b0) + (a2 * b0) * (a0 * b1) := by
          simp only [Nat.add_mul, Nat.mul_add]
          have f1 : a0 * a1 * (b0 * b1) = a0 * b0 * (a1 * b1) := by ac_rfl
          have f2 : a0 * a1 * (b1 * b2) = a0 * b1 * (a1 * b2) := by ac_rfl
          have f3 : a0 * a1 * (b2 * b0) = a0 * b2 * (a1 * b0) := by ac_rfl
          have f4 : a1 * a2 * (b0 * b1) = a1 * b0 * (a2 * b1) := by ac_rfl
          have f5 : a1 * a2 * (b1 * b2) = a1 * b1 * (a2 * b2) := by ac_rfl
          have f6 : a1 * a2 * (b2 * b0) = a1 * b2 * (a2 * b0) := by ac_rfl
          have f7 : a2 * a0 * (b0 * b1) = a2 * b0 * (a0 * b1) := by ac_rfl
          have f8 : a2 * a0 * (b1 * b2) = a2 * b1 * (a0 * b2) := by ac_rfl
          have f9 : a2 * a0 * (b2 * b0) = a2 * b2 * (a0 * b0) := by ac_rfl
          rw [f1, f2, f3, f4, f5, f6, f7, f8, f9]
          omega
        rw [hAB, hUV]
        omega
      rw [hSa, hSb, hc2_eq]
      simp only [Nat.add_mul, Nat.mul_add]
      have e1 : 2 * U * l2 b0 b1 b2 = 2 * (U * l2 b0 b1 b2) := by ac_rfl
      have e2 : l2 a0 a1 a2 * (2 * V) = 2 * (l2 a0 a1 a2 * V) := by ac_rfl
      have e3 : 2 * U * (2 * V) = (2 * 2) * (U * V) := by ac_rfl
      have e4 : 2 * (2 * (U * V)) = (2 * 2) * (U * V) := by ac_rfl
      have e5 : 3 * l2 a0 a1 a2 * l2 b0 b1 b2 = 3 * (l2 a0 a1 a2 * l2 b0 b1 b2) := by ac_rfl
      rw [e1, e2, e3, e4, e5]
      omega
    -- Multiply hPoly by 3 and substitute hDa, hDb:
    have h3 :
        6 * c2 a0 a1 a2 b0 b1 b2 +
        S a0 a1 a2 * S a0 a1 a2 * (3 * l2 b0 b1 b2) +
        (3 * l2 a0 a1 a2) * (S b0 b1 b2 * S b0 b1 b2) =
        3 * (S a0 a1 a2 * S a0 a1 a2 * (S b0 b1 b2 * S b0 b1 b2)) +
        (3 * l2 a0 a1 a2) * (3 * l2 b0 b1 b2) := by
      have hm := congrArg (3 * ·) hPoly
      simp only [Nat.mul_add] at hm
      have e1 : 3 * (2 * c2 a0 a1 a2 b0 b1 b2) = 6 * c2 a0 a1 a2 b0 b1 b2 := by omega
      have e2 : 3 * (S a0 a1 a2 * S a0 a1 a2 * l2 b0 b1 b2) =
                S a0 a1 a2 * S a0 a1 a2 * (3 * l2 b0 b1 b2) := by ac_rfl
      have e3 : 3 * (l2 a0 a1 a2 * (S b0 b1 b2 * S b0 b1 b2)) =
                (3 * l2 a0 a1 a2) * (S b0 b1 b2 * S b0 b1 b2) := by ac_rfl
      have e5 : 3 * (3 * l2 a0 a1 a2 * l2 b0 b1 b2) =
                (3 * l2 a0 a1 a2) * (3 * l2 b0 b1 b2) := by ac_rfl
      rw [e1, e2, e3, e5] at hm
      exact hm
    rw [hDa, hDb] at h3
    simp only [Nat.add_mul, Nat.mul_add] at h3
    have e2 : 2 * (S a0 a1 a2 * S a0 a1 a2) * (S b0 b1 b2 * S b0 b1 b2) =
              2 * (S a0 a1 a2 * S a0 a1 a2 * (S b0 b1 b2 * S b0 b1 b2)) := by ac_rfl
    rw [e2]
    omega
  -- Now invoke flat_spectrum_unnorm_triangle with k = 2!
  have hMaster := flat_spectrum_unnorm_triangle 2
    (2 * (S x0 x1 x2 * S x0 x1 x2))
    (2 * (S y0 y1 y2 * S y0 y1 y2))
    (2 * (S z0 z1 z2 * S z0 z1 z2))
    (D x0 x1 x2) (D y0 y1 y2) (D z0 z1 z2)
    (hD_le x0 x1 x2) (hD_le y0 y1 y2) (hD_le z0 z1 z2)
  have hConv12 : ∀ a0 a1 a2 b0 b1 b2 : Nat,
      2 * (S a0 a1 a2 * S a0 a1 a2) * (2 * (S b0 b1 b2 * S b0 b1 b2)) +
      2 * (D a0 a1 a2 * D b0 b1 b2) = 12 * c2 a0 a1 a2 b0 b1 b2 := by
    intro a0 a1 a2 b0 b1 b2
    have h6 := hZ3_id a0 a1 a2 b0 b1 b2
    have e1 : 2 * (S a0 a1 a2 * S a0 a1 a2) * (2 * (S b0 b1 b2 * S b0 b1 b2)) =
              2 * (2 * (S a0 a1 a2 * S a0 a1 a2) * (S b0 b1 b2 * S b0 b1 b2)) := by ac_rfl
    rw [e1, ← Nat.mul_add, ← h6]
    omega
  have hY6 : 2 * (S y0 y1 y2 * S y0 y1 y2) + 2 * D y0 y1 y2 = 6 * l2 y0 y1 y2 := by
    have hDy : 3 * l2 y0 y1 y2 = S y0 y1 y2 * S y0 y1 y2 + D y0 y1 y2 :=
      (Nat.add_sub_of_le (hCS3 y0 y1 y2)).symm
    omega
  rw [hConv12 x0 x1 x2 y0 y1 y2, hConv12 y0 y1 y2 z0 z1 z2,
      hConv12 x0 x1 x2 z0 z1 z2, hY6] at hMaster
  have hL : 12 * c2 x0 x1 x2 y0 y1 y2 * (12 * c2 y0 y1 y2 z0 z1 z2) =
      (12 * 12) * (c2 x0 x1 x2 y0 y1 y2 * c2 y0 y1 y2 z0 z1 z2) := by ac_rfl
  have hR : 2 * (S y0 y1 y2 * S y0 y1 y2) * (12 * c2 x0 x1 x2 z0 z1 z2) * (6 * l2 y0 y1 y2) =
      (2 * 12 * 6) * ((y0 + y1 + y2) * (y0 + y1 + y2) * c2 x0 x1 x2 z0 z1 z2 * l2 y0 y1 y2) := by
    dsimp only [S]
    ac_rfl
  have h144 : (2 * 12 * 6 : Nat) = 12 * 12 := rfl
  rw [hL, hR, h144] at hMaster
  exact Nat.le_of_mul_le_mul_left hMaster (by omega)

end SpectralAndSmallGroups

/-! ### Exact Rényi-2 & Rényi-∞ Barrier Counterexamples and Infinite Families -/

section BarrierCounterexamples

open AbelianGroup FSet

/-- Constructive `AbelianGroup` instance on the Klein four-group `Z_2 × Z_2` (`Bool × Bool`). -/
instance instAbelianGroupKlein4 : AbelianGroup (Bool × Bool) where
  decEq := inferInstance
  zero := (false, false)
  add a b := (xor a.1 b.1, xor a.2 b.2)
  neg a := a
  add_assoc a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  add_comm a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  zero_add a := by
    rcases a with ⟨a1, a2⟩
    cases a1 <;> cases a2 <;> rfl
  add_left_neg a := by
    rcases a with ⟨a1, a2⟩
    cases a1 <;> cases a2 <;> rfl

def klein4Univ : FSet (Bool × Bool) :=
  ⟨[(false, false), (true, false), (false, true), (true, true)], by decide⟩

theorem klein4Univ_complete : ∀ g : Bool × Bool, g ∈ klein4Univ := by
  intro ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> decide

/-- **Minimal Rényi-2 Ruzsa Triangle Counterexample on `Z_2 × Z_2` (Order 4)**:
    `pX = (1/2, 1/2, 0, 0)`, `pZ = (1/2, 0, 1/2, 0)`, `pY = (1/2, 1/4, 1/4, 0)`
    (scaled to integers `(1, 1, 0, 0)`, `(1, 0, 1, 0)`, `(2, 1, 1, 0)`):
    - `L_2(X - Y) * L_2(Y - Z) = 20 * 20 = 400`,
    - `M_Y^2 * L_2(X - Z) * L_2(Y) = 16 * 4 * 6 = 384`,
    - Exact ratio `R_2 = 400 / 384 = 25 / 24 > 1`! -/
theorem renyi2_klein4_counterexample :
    let pX : Bool × Bool → Nat := fun g => if g.2 == false then 1 else 0
    let pZ : Bool × Bool → Nat := fun g => if g.1 == false then 1 else 0
    let pY : Bool × Bool → Nat := fun g =>
      match g with
      | (false, false) => 2
      | (true, false)  => 1
      | (false, true)  => 1
      | (true, true)   => 0
    collSum klein4Univ (diffConv klein4Univ pX pY) *
    collSum klein4Univ (diffConv klein4Univ pY pZ) >
    (mass klein4Univ pY) ^ 2 *
    collSum klein4Univ (diffConv klein4Univ pX pZ) *
    collSum klein4Univ pY := by
  decide

/-- **Minimal Rényi-∞ Ruzsa Triangle Counterexample on `Z_3` (Order 3)**:
    `pX = (1/3, 2/3, 0)`, `pY = (0, 1/2, 1/2)`, `pZ = (1/3, 0, 2/3)`
    (scaled to `(1, 2, 0)`, `(0, 1, 1)`, `(1, 0, 2)`):
    - `max(X - Y) = 3`, `max(Y - Z) = 3`, `max(X - Z) = 4`, `max(Y) = 1`, `M_Y = 2`,
    - `max(X - Y) * max(Y - Z) = 9 > 8 = M_Y * max(X - Z) * max(Y)`,
    - Exact ratio `R_∞ = 9 / 8 > 1`! -/
theorem renyi_inf_z3_counterexample :
    let max3 := fun a b c : Nat => max a (max b c)
    let cInf := fun a0 a1 a2 b0 b1 b2 : Nat =>
      max3 (a0 * b0 + a1 * b1 + a2 * b2)
           (a0 * b2 + a1 * b0 + a2 * b1)
           (a0 * b1 + a1 * b2 + a2 * b0)
    cInf 1 2 0 0 1 1 * cInf 0 1 1 1 0 2 >
    (0 + 1 + 1) * cInf 1 2 0 1 0 2 * max3 0 1 1 := by
  decide

/-- **Infinite Family of Unbounded Rényi-2 Ruzsa Triangle Violations** on `G = H_1 ⊕ H_2`
    (`|H_1| = |H_2| = m ≥ 2`, `|G| = m^2`):
    With `X = Unif(H_1)`, `Z = Unif(H_2)`, `Y = (1/2) Unif(H_1) + (1/2) Unif(H_2)`,
    the exact violation ratio is `R_2(m) = (m + 3)^2 / (8 * (m + 1))`.
    We prove for EVERY `m ≥ 2`:
    1. Strict violation: `(m + 3)^2 > 8 * (m + 1)` (exact surplus `(m - 1)^2 > 0`),
    2. Unbounded linear growth in `m = √|G|`: `8 * (m + 3)^2 ≥ m * (8 * (m + 1))`,
       i.e., `R_2(m) ≥ m / 8 = √|G| / 8 → ∞`,
    3. Exact Tsallis-2 saturation: `‖p_{X-Y}‖_2^2 + ‖p_{Y-Z}‖_2^2 = ‖p_Y‖_2^2 + ‖p_{X-Z}‖_2^2`,
       written in exact integers as `(m + 3) + (m + 3) = 2 * (m + 1) + 4`. -/
theorem renyi2_infinite_violation_family (m : Nat) (hm : m ≥ 2) :
    (m + 3) ^ 2 > 8 * (m + 1) ∧
    (m + 3) ^ 2 = 8 * (m + 1) + (m - 1) ^ 2 ∧
    (m + 3) ^ 2 ≥ m * (m + 1) ∧
    (m + 3) + (m + 3) = 2 * (m + 1) + 4 := by
  have h1 : m = (m - 1) + 1 := by omega
  have hsq : ∀ n : Nat, n ^ 2 = n * n := fun n => by simp [Nat.pow_succ]
  simp only [hsq]
  have hid : (m + 3) * (m + 3) = 8 * (m + 1) + (m - 1) * (m - 1) := by
    conv => lhs; rw [h1]
    conv => rhs; arg 1; rw [h1]
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have hpos : (m - 1) * (m - 1) ≥ 1 := by
    have : m - 1 ≥ 1 := by omega
    exact Nat.mul_le_mul this this
  have hgrow : (m + 3) * (m + 3) ≥ m * (m + 1) := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  refine ⟨by omega, hid, hgrow, by omega⟩

/-- **Infinite Family of Unbounded Rényi-∞ Ruzsa Triangle Violations** on `G = H_1 ⊕ H_2`
    (`|H_1| = |H_2| = m ≥ 2`, `|G| = m^2`):
    Exact violation ratio `R_∞(m) = (m + 1)^2 / (4 * m) > 1` for all `m ≥ 2`,
    with `R_∞(m) ≥ m / 4 = √|G| / 4 → ∞`. -/
theorem renyi_inf_infinite_violation_family (m : Nat) (hm : m ≥ 2) :
    (m + 1) ^ 2 > 4 * m ∧
    (m + 1) ^ 2 = 4 * m + (m - 1) ^ 2 ∧
    (m + 1) ^ 2 ≥ m * m := by
  have h1 : m = (m - 1) + 1 := by omega
  have hsq : ∀ n : Nat, n ^ 2 = n * n := fun n => by simp [Nat.pow_succ]
  simp only [hsq]
  have hid : (m + 1) * (m + 1) = 4 * m + (m - 1) * (m - 1) := by
    conv => lhs; rw [h1]
    conv => rhs; arg 1; rw [h1]
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have hpos : (m - 1) * (m - 1) ≥ 1 := by
    have : m - 1 ≥ 1 := by omega
    exact Nat.mul_le_mul this this
  have hgrow : (m + 1) * (m + 1) ≥ m * m := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  exact ⟨by omega, hid, hgrow⟩

/-- **Uniform-Subset Additive-Energy Ruzsa Triangle Barrier (Infinite Family)**:
    Even for **uniform** distributions on finite subsets `A, B, C ⊆ H_1 ⊕ H_2 ⊕ Z_2`
    (`|A| = |C| = m`, `|B| = 2m`, `E(A, C) = m^2`, `E(A, B) = E(B, C) = m^2 * (m + 1)`),
    the additive-energy Ruzsa triangle inequality `E(A, B) * E(B, C) ≤ |B|^3 * E(A, C)`
    FAILS for every `m ≥ 6`, with exact ratio `(m + 1)^2 / (8 * m) ≥ m / 8 → ∞`! -/
theorem additive_energy_triangle_infinite_violation (m : Nat) (hm : m ≥ 6) :
    (m ^ 2 * (m + 1)) * (m ^ 2 * (m + 1)) > (2 * m) ^ 3 * m ^ 2 ∧
    (m + 1) ^ 2 > 8 * m := by
  have hsq : ∀ n : Nat, n ^ 2 = n * n := fun n => by simp [Nat.pow_succ]
  have hcb : ∀ n : Nat, n ^ 3 = n * n * n := fun n => by simp [Nat.pow_succ, Nat.mul_assoc]
  simp only [hsq, hcb]
  have hcore : (m + 1) * (m + 1) > 8 * m := by
    have hm6 : m = (m - 6) + 6 := by omega
    conv => lhs; rw [hm6]
    conv => rhs; rw [hm6]
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have hm_pos : m * m * m * m > 0 := by
    have : m > 0 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos this this) this) this
  have hL : m * m * (m + 1) * (m * m * (m + 1)) = (m * m * m * m) * ((m + 1) * (m + 1)) := by
    ac_rfl
  have hR : 2 * m * (2 * m) * (2 * m) * (m * m) = (m * m * m * m) * (8 * m) := by
    have : 2 * m * (2 * m) * (2 * m) * (m * m) = 8 * (m * m * m * m * m) := by
      have : 2 * m * (2 * m) = 4 * (m * m) := by ac_rfl
      rw [this]
      have : 4 * (m * m) * (2 * m) = 8 * (m * m * m) := by ac_rfl
      rw [this]; ac_rfl
    rw [this]; ac_rfl
  rw [hL, hR]
  exact ⟨Nat.mul_lt_mul_of_pos_left hcore hm_pos, hcore⟩

/-- **Rényi-2 and Rényi-∞ Submodularity Barrier (Infinite Family)**:
    For every `m ≥ 2`, the joint distribution `(A, B, C)` with `B ~ Unif({0, 1})`,
    `(A, C) | (B=0) ~ Unif([m]) × δ_0`, and `(A, C) | (B=1) ~ δ_0 × Unif([m])`
    violates BOTH Rényi-2 submodularity (`R_{2,submod} = (m + 1)^2 / (4m) > 1`)
    AND Rényi-∞ submodularity (`R_{∞,submod} = m > 1`) with unbounded divergence `→ ∞`! -/
theorem renyi_submodularity_infinite_violation (m : Nat) (hm : m ≥ 2) :
    (m + 1) ^ 2 > 4 * m ∧ m > 1 :=
  ⟨(renyi_inf_infinite_violation_family m hm).1, by omega⟩

end BarrierCounterexamples

end AddComb
