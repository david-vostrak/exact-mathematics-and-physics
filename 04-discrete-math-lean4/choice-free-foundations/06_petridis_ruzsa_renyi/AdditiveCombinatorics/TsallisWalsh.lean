-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AdditiveCombinatorics/TsallisWalsh.lean

  Choice-free, Init-only formalization of the Exact Integer Walsh-Hadamard
  Transform on F_2^n (ALL dimensions n : Nat) and the **Universal Tsallis-2
  Ruzsa Triangle Inequality** on F_2^n:

      ‖p_{X-Y}‖_2^2 + ‖p_{Y-Z}‖_2^2 ≤ ‖p_Y‖_2^2 + ‖p_{X-Z}‖_2^2
      ⟺  T_2(X - Z) + T_2(Y) ≤ T_2(X - Y) + T_2(Y - Z),

  where T_2(U) = 1 - ‖p_U‖_2^2 is the Tsallis-2 / quadratic collision entropy,
  together with the exact AM-GM Rényi-2 quasi-triangle bound on F_2^n!

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide.
-/
import AdditiveCombinatorics.RenyiBarrier

namespace AddComb

/-- Inductive representation of the elementary abelian 2-group `F_2^n`. -/
def F2Vec : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × F2Vec n

namespace F2Vec

/-- Sum over all `2^n` elements of `F_2^n` (`Int`-valued). -/
def sumInt : (n : Nat) → (F2Vec n → Int) → Int
  | 0, f => f ()
  | n + 1, f => sumInt n (fun x => f (false, x)) + sumInt n (fun x => f (true, x))

/-- Sum over all `2^n` elements of `F_2^n` (`Nat`-valued). -/
def sumNat : (n : Nat) → (F2Vec n → Nat) → Nat
  | 0, f => f ()
  | n + 1, f => sumNat n (fun x => f (false, x)) + sumNat n (fun x => f (true, x))

/-- Unnormalized integer Walsh-Hadamard transform on `F_2^n`. -/
def wht : (n : Nat) → (F2Vec n → Int) → F2Vec n → Int
  | 0, f, () => f ()
  | n + 1, f, (false, u) => wht n (fun x => f (false, x) + f (true, x)) u
  | n + 1, f, (true, u)  => wht n (fun x => f (false, x) - f (true, x)) u

/-- Exact XOR convolution on `F_2^n` (`(f * g)(w) = ∑_x f(x) g(x ⊕ w)`). -/
def convInt : (n : Nat) → (F2Vec n → Int) → (F2Vec n → Int) → F2Vec n → Int
  | 0, f, g, () => f () * g ()
  | n + 1, f, g, (false, w) =>
      convInt n (fun x => f (false, x)) (fun x => g (false, x)) w +
      convInt n (fun x => f (true, x))  (fun x => g (true, x))  w
  | n + 1, f, g, (true, w) =>
      convInt n (fun x => f (false, x)) (fun x => g (true, x))  w +
      convInt n (fun x => f (true, x))  (fun x => g (false, x)) w

/-- Exact XOR convolution for `Nat`-valued weight functions on `F_2^n`. -/
def convNat : (n : Nat) → (F2Vec n → Nat) → (F2Vec n → Nat) → F2Vec n → Nat
  | 0, f, g, () => f () * g ()
  | n + 1, f, g, (false, w) =>
      convNat n (fun x => f (false, x)) (fun x => g (false, x)) w +
      convNat n (fun x => f (true, x))  (fun x => g (true, x))  w
  | n + 1, f, g, (true, w) =>
      convNat n (fun x => f (false, x)) (fun x => g (true, x))  w +
      convNat n (fun x => f (true, x))  (fun x => g (false, x)) w

theorem sumInt_add : ∀ (n : Nat) (f g : F2Vec n → Int),
    sumInt n (fun x => f x + g x) = sumInt n f + sumInt n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumInt, sumInt_add n]
    omega

theorem sumInt_sub : ∀ (n : Nat) (f g : F2Vec n → Int),
    sumInt n (fun x => f x - g x) = sumInt n f - sumInt n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumInt, sumInt_sub n]
    omega

theorem sumInt_mul_left : ∀ (n : Nat) (c : Int) (f : F2Vec n → Int),
    sumInt n (fun x => c * f x) = c * sumInt n f
  | 0, _, _ => rfl
  | n + 1, c, f => by
    simp only [sumInt, sumInt_mul_left n, Int.mul_add]

theorem sumInt_nonneg : ∀ (n : Nat) (f : F2Vec n → Int),
    (∀ x, 0 ≤ f x) → 0 ≤ sumInt n f
  | 0, f, h => h ()
  | n + 1, f, h => by
    simp only [sumInt]
    have h0 := sumInt_nonneg n (fun x => f (false, x)) (fun x => h (false, x))
    have h1 := sumInt_nonneg n (fun x => f (true, x)) (fun x => h (true, x))
    omega

theorem sumInt_le_sumInt : ∀ (n : Nat) (f g : F2Vec n → Int),
    (∀ x, f x ≤ g x) → sumInt n f ≤ sumInt n g
  | 0, f, g, h => h ()
  | n + 1, f, g, h => by
    simp only [sumInt]
    have h0 := sumInt_le_sumInt n (fun x => f (false, x)) (fun x => g (false, x)) (fun x => h (false, x))
    have h1 := sumInt_le_sumInt n (fun x => f (true, x)) (fun x => g (true, x)) (fun x => h (true, x))
    omega

theorem sumInt_ofNat : ∀ (n : Nat) (f : F2Vec n → Nat),
    sumInt n (fun x => (f x : Int)) = (sumNat n f : Int)
  | 0, _ => rfl
  | n + 1, f => by
    simp only [sumInt, sumNat, sumInt_ofNat n]
    omega

theorem convInt_ofNat : ∀ (n : Nat) (f g : F2Vec n → Nat) (w : F2Vec n),
    convInt n (fun x => (f x : Int)) (fun x => (g x : Int)) w = (convNat n f g w : Int)
  | 0, _, _, () => by simp [convInt, convNat]
  | n + 1, f, g, (false, w) => by
    simp only [convInt, convNat, convInt_ofNat n]
    omega
  | n + 1, f, g, (true, w) => by
    simp only [convInt, convNat, convInt_ofNat n]
    omega

theorem wht_add : ∀ (n : Nat) (f g : F2Vec n → Int) (u : F2Vec n),
    wht n (fun x => f x + g x) u = wht n f u + wht n g u
  | 0, _, _, () => rfl
  | n + 1, f, g, (false, u) => by
    simp only [wht]
    have h : (fun x => f (false, x) + g (false, x) + (f (true, x) + g (true, x))) =
             (fun x => (f (false, x) + f (true, x)) + (g (false, x) + g (true, x))) := by
      funext x; omega
    rw [h, wht_add n]
  | n + 1, f, g, (true, u) => by
    simp only [wht]
    have h : (fun x => f (false, x) + g (false, x) - (f (true, x) + g (true, x))) =
             (fun x => (f (false, x) - f (true, x)) + (g (false, x) - g (true, x))) := by
      funext x; omega
    rw [h, wht_add n]

theorem wht_sub : ∀ (n : Nat) (f g : F2Vec n → Int) (u : F2Vec n),
    wht n (fun x => f x - g x) u = wht n f u - wht n g u
  | 0, _, _, () => rfl
  | n + 1, f, g, (false, u) => by
    simp only [wht]
    have h : (fun x => f (false, x) - g (false, x) + (f (true, x) - g (true, x))) =
             (fun x => (f (false, x) + f (true, x)) - (g (false, x) + g (true, x))) := by
      funext x; omega
    rw [h, wht_sub n]
  | n + 1, f, g, (true, u) => by
    simp only [wht]
    have h : (fun x => f (false, x) - g (false, x) - (f (true, x) - g (true, x))) =
             (fun x => (f (false, x) - f (true, x)) - (g (false, x) - g (true, x))) := by
      funext x; omega
    rw [h, wht_sub n]

theorem convInt_add_left : ∀ (n : Nat) (f1 f2 g : F2Vec n → Int) (w : F2Vec n),
    convInt n (fun x => f1 x + f2 x) g w = convInt n f1 g w + convInt n f2 g w
  | 0, _, _, _, () => Int.add_mul ..
  | n + 1, f1, f2, g, (false, w) => by
    simp only [convInt, convInt_add_left n]; omega
  | n + 1, f1, f2, g, (true, w) => by
    simp only [convInt, convInt_add_left n]; omega

theorem convInt_add_right : ∀ (n : Nat) (f g1 g2 : F2Vec n → Int) (w : F2Vec n),
    convInt n f (fun x => g1 x + g2 x) w = convInt n f g1 w + convInt n f g2 w
  | 0, _, _, _, () => Int.mul_add ..
  | n + 1, f, g1, g2, (false, w) => by
    simp only [convInt, convInt_add_right n]; omega
  | n + 1, f, g1, g2, (true, w) => by
    simp only [convInt, convInt_add_right n]; omega

theorem convInt_sub_left : ∀ (n : Nat) (f1 f2 g : F2Vec n → Int) (w : F2Vec n),
    convInt n (fun x => f1 x - f2 x) g w = convInt n f1 g w - convInt n f2 g w
  | 0, _, _, _, () => Int.sub_mul ..
  | n + 1, f1, f2, g, (false, w) => by
    simp only [convInt, convInt_sub_left n]; omega
  | n + 1, f1, f2, g, (true, w) => by
    simp only [convInt, convInt_sub_left n]; omega

theorem convInt_sub_right : ∀ (n : Nat) (f g1 g2 : F2Vec n → Int) (w : F2Vec n),
    convInt n f (fun x => g1 x - g2 x) w = convInt n f g1 w - convInt n f g2 w
  | 0, _, _, _, () => Int.mul_sub ..
  | n + 1, f, g1, g2, (false, w) => by
    simp only [convInt, convInt_sub_right n]; omega
  | n + 1, f, g1, g2, (true, w) => by
    simp only [convInt, convInt_sub_right n]; omega

/-- **Exact Integer Walsh-Hadamard Parseval Identity** on `F_2^n`:
    `∑_u (wht f u)^2 = 2^n * ∑_x f(x)^2`. -/
theorem wht_parseval : ∀ (n : Nat) (f : F2Vec n → Int),
    sumInt n (fun u => wht n f u * wht n f u) = ((2 ^ n : Nat) : Int) * sumInt n (fun x => f x * f x)
  | 0, f => by simp [sumInt, wht]
  | n + 1, f => by
    simp only [sumInt, wht]
    rw [wht_parseval n, wht_parseval n, ← Int.mul_add, ← sumInt_add]
    have hPar : ∀ a b : Int, (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
      intro a b
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
          Int.mul_comm b a]
      omega
    have hEq : (fun x =>
        (f (false, x) + f (true, x)) * (f (false, x) + f (true, x)) +
        (f (false, x) - f (true, x)) * (f (false, x) - f (true, x))) =
        (fun x => 2 * (f (false, x) * f (false, x) + f (true, x) * f (true, x))) := by
      funext x; exact hPar _ _
    rw [hEq, sumInt_mul_left, sumInt_add]
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = ((2 ^ n : Nat) : Int) * 2 := by
      rw [Nat.pow_succ]; push_cast; rfl
    rw [hpow, Int.mul_assoc]

/-- **Exact Integer Walsh-Hadamard Convolution Theorem** on `F_2^n`:
    `wht (f * g) u = wht f u * wht g u`. -/
theorem wht_conv : ∀ (n : Nat) (f g : F2Vec n → Int) (u : F2Vec n),
    wht n (convInt n f g) u = wht n f u * wht n g u
  | 0, _, _, () => rfl
  | n + 1, f, g, (false, u) => by
    simp only [wht, convInt]
    have hEq : (fun w =>
        (convInt n (fun x => f (false, x)) (fun x => g (false, x)) w +
         convInt n (fun x => f (true, x))  (fun x => g (true, x))  w) +
        (convInt n (fun x => f (false, x)) (fun x => g (true, x))  w +
         convInt n (fun x => f (true, x))  (fun x => g (false, x)) w)) =
        convInt n (fun x => f (false, x) + f (true, x)) (fun x => g (false, x) + g (true, x)) := by
      funext w
      rw [convInt_add_left, convInt_add_right, convInt_add_right]
      omega
    rw [hEq, wht_conv n]
  | n + 1, f, g, (true, u) => by
    simp only [wht, convInt]
    have hEq : (fun w =>
        (convInt n (fun x => f (false, x)) (fun x => g (false, x)) w +
         convInt n (fun x => f (true, x))  (fun x => g (true, x))  w) -
        (convInt n (fun x => f (false, x)) (fun x => g (true, x))  w +
         convInt n (fun x => f (true, x))  (fun x => g (false, x)) w)) =
        convInt n (fun x => f (false, x) - f (true, x)) (fun x => g (false, x) - g (true, x)) := by
      funext w
      rw [convInt_sub_left, convInt_sub_right, convInt_sub_right]
      omega
    rw [hEq, wht_conv n]

/-- Constructive nonnegativity of `Int` products (zero `Classical.choice`!). -/
theorem int_mul_nonneg_c {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat k => exact Int.natCast_nonneg (m * k)
    | negSucc k =>
      have : (Int.negSucc k) - 0 = Int.negSucc k := Int.sub_zero _
      have hne := Int.le_def.mp hb
      rw [this] at hne
      cases hne
  | negSucc m =>
    have : (Int.negSucc m) - 0 = Int.negSucc m := Int.sub_zero _
    have hne := Int.le_def.mp ha
    rw [this] at hne
    cases hne

/-- Constructive `Int` square nonnegativity (zero `Classical.choice`!). -/
theorem int_sq_nonneg_c (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat m => exact Int.natCast_nonneg (m * m)
  | negSucc m =>
    change 0 ≤ Int.negSucc m * Int.negSucc m
    exact Int.natCast_nonneg ((m + 1) * (m + 1))

theorem int_mul_self_eq_natAbs (z : Int) : z * z = ((z.natAbs * z.natAbs : Nat) : Int) := by
  cases z with
  | ofNat m => rfl
  | negSucc m => rfl

/-- Constructive `natAbs` spectral bound `|wht p u| ≤ ∑_x p(x)` (zero `Classical.choice`!). -/
theorem wht_natAbs_le_sum : ∀ (n : Nat) (p : F2Vec n → Nat) (u : F2Vec n),
    (wht n (fun x => (p x : Int)) u).natAbs ≤ sumNat n p
  | 0, p, () => Nat.le_refl (p ())
  | n + 1, p, (false, u) => by
    simp only [wht, sumNat]
    rw [wht_add n (fun x => (p (false, x) : Int)) (fun x => (p (true, x) : Int)) u]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (wht_natAbs_le_sum n (fun x => p (false, x)) u)
                      (wht_natAbs_le_sum n (fun x => p (true, x)) u))
  | n + 1, p, (true, u) => by
    simp only [wht, sumNat]
    rw [wht_sub n (fun x => (p (false, x) : Int)) (fun x => (p (true, x) : Int)) u]
    exact Nat.le_trans (Int.natAbs_sub_le _ _)
      (Nat.add_le_add (wht_natAbs_le_sum n (fun x => p (false, x)) u)
                      (wht_natAbs_le_sum n (fun x => p (true, x)) u))

theorem wht_sq_le_mass_sq (n : Nat) (p : F2Vec n → Nat) (u : F2Vec n) :
    (wht n (fun x => (p x : Int)) u) * (wht n (fun x => (p x : Int)) u) ≤
    (sumNat n p : Int) * (sumNat n p : Int) := by
  rw [int_mul_self_eq_natAbs]
  have h := wht_natAbs_le_sum n p u
  have hnat : (wht n (fun x => (p x : Int)) u).natAbs * (wht n (fun x => (p x : Int)) u).natAbs ≤
              sumNat n p * sumNat n p := Nat.mul_le_mul h h
  exact Int.ofNat_le.mpr hnat

/-- Exact unnormalized collision sum on `F_2^n`. -/
def l2Nat (n : Nat) (p : F2Vec n → Nat) : Nat :=
  sumNat n (fun x => p x * p x)

/-- **UNIVERSAL TSALLIS-2 RUZSA TRIANGLE INEQUALITY ON `F_2^n` (ALL `n : Nat`)**:
    For EVERY dimension `n : Nat` and EVERY triple of distributions `pX, pY, pZ : F_2^n → Nat`:
      `M_Z^2 * L_2(X - Y) + M_X^2 * L_2(Y - Z) ≤ M_X^2 * M_Z^2 * L_2(Y) + M_Y^2 * L_2(X - Z)`,
    i.e., `‖p_{X-Y}‖_2^2 + ‖p_{Y-Z}‖_2^2 ≤ ‖p_Y‖_2^2 + ‖p_{X-Z}‖_2^2`,
    equivalently `T_2(X - Z) + T_2(Y) ≤ T_2(X - Y) + T_2(Y - Z)`!
    100% choice-free, Init-only, zero floats, zero reals, zero Mathlib! -/
theorem tsallis2_ruzsa_triangle_F2n (n : Nat) (pX pY pZ : F2Vec n → Nat) :
    (sumNat n pZ) ^ 2 * l2Nat n (convNat n pX pY) +
    (sumNat n pX) ^ 2 * l2Nat n (convNat n pY pZ) ≤
    (sumNat n pX) ^ 2 * (sumNat n pZ) ^ 2 * l2Nat n pY +
    (sumNat n pY) ^ 2 * l2Nat n (convNat n pX pZ) := by
  let mx : Int := (sumNat n pX : Int)
  let my : Int := (sumNat n pY : Int)
  let mz : Int := (sumNat n pZ : Int)
  let fX : F2Vec n → Int := fun x => (pX x : Int)
  let fY : F2Vec n → Int := fun x => (pY x : Int)
  let fZ : F2Vec n → Int := fun x => (pZ x : Int)
  let a : F2Vec n → Int := fun u => wht n fX u * wht n fX u
  let b : F2Vec n → Int := fun u => wht n fY u * wht n fY u
  let c : F2Vec n → Int := fun u => wht n fZ u * wht n fZ u
  -- Pointwise spectral Tsallis-2 inequality for every frequency u ∈ F_2^n:
  -- mz^2 * a(u)*b(u) + mx^2 * b(u)*c(u) ≤ mx^2 * mz^2 * b(u) + my^2 * a(u)*c(u)
  have hPoint : ∀ u : F2Vec n,
      (mz * mz) * (a u * b u) + (mx * mx) * (b u * c u) ≤
      (mx * mx) * (mz * mz) * b u + (my * my) * (a u * c u) := by
    intro u
    have ha0 : 0 ≤ a u := int_sq_nonneg_c _
    have hb0 : 0 ≤ b u := int_sq_nonneg_c _
    have hc0 : 0 ≤ c u := int_sq_nonneg_c _
    have ha_le : a u ≤ mx * mx := wht_sq_le_mass_sq n pX u
    have hb_le : b u ≤ my * my := wht_sq_le_mass_sq n pY u
    have hc_le : c u ≤ mz * mz := wht_sq_le_mass_sq n pZ u
    have hTerm1 : 0 ≤ b u * ((mx * mx - a u) * (mz * mz - c u)) :=
      int_mul_nonneg_c hb0 (int_mul_nonneg_c (Int.sub_nonneg.mpr ha_le) (Int.sub_nonneg.mpr hc_le))
    have hTerm2 : 0 ≤ (my * my - b u) * (a u * c u) :=
      int_mul_nonneg_c (Int.sub_nonneg.mpr hb_le) (int_mul_nonneg_c ha0 hc0)
    have hDiff :
        ((mx * mx) * (mz * mz) * b u + (my * my) * (a u * c u)) -
        ((mz * mz) * (a u * b u) + (mx * mx) * (b u * c u)) =
        b u * ((mx * mx - a u) * (mz * mz - c u)) + (my * my - b u) * (a u * c u) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have e1 : b u * (mx * mx * (mz * mz)) = mx * mx * (mz * mz) * b u := by ac_rfl
      have e2 : b u * (mx * mx * c u) = mx * mx * (b u * c u) := by ac_rfl
      have e3 : b u * (a u * (mz * mz)) = mz * mz * (a u * b u) := by ac_rfl
      rw [e1, e2, e3]
      omega
    omega
  -- Sum over all u ∈ F_2^n and apply Walsh-Hadamard Parseval + Convolution!
  have hSum := sumInt_le_sumInt n _ _ hPoint
  rw [sumInt_add, sumInt_add, sumInt_mul_left, sumInt_mul_left,
      sumInt_mul_left, sumInt_mul_left] at hSum
  have hL2_ofNat : ∀ p : F2Vec n → Nat,
      sumInt n (fun x => (p x : Int) * (p x : Int)) = (l2Nat n p : Int) := by
    intro p
    unfold l2Nat
    rw [← sumInt_ofNat]
    have hEq : (fun x => (p x : Int) * (p x : Int)) = (fun x => ((p x * p x : Nat) : Int)) := by
      funext x; simp
    rw [hEq]
  have hConvParseval : ∀ p q : F2Vec n → Nat,
      sumInt n (fun u => (wht n (fun x => (p x : Int)) u * wht n (fun x => (p x : Int)) u) *
                         (wht n (fun x => (q x : Int)) u * wht n (fun x => (q x : Int)) u)) =
      ((2 ^ n : Nat) : Int) * (l2Nat n (convNat n p q) : Int) := by
    intro p q
    have hEq : (fun u => (wht n (fun x => (p x : Int)) u * wht n (fun x => (p x : Int)) u) *
                         (wht n (fun x => (q x : Int)) u * wht n (fun x => (q x : Int)) u)) =
               (fun u => wht n (convInt n (fun x => (p x : Int)) (fun x => (q x : Int))) u *
                         wht n (convInt n (fun x => (p x : Int)) (fun x => (q x : Int))) u) := by
      funext u
      rw [wht_conv n]
      ac_rfl
    rw [hEq, wht_parseval n]
    congr 1
    have hC : (fun x => convInt n (fun y => (p y : Int)) (fun y => (q y : Int)) x *
                        convInt n (fun y => (p y : Int)) (fun y => (q y : Int)) x) =
              (fun x => (convNat n p q x : Int) * (convNat n p q x : Int)) := by
      funext x; rw [convInt_ofNat]
    rw [hC, hL2_ofNat]
  have hParsevalY : sumInt n b = ((2 ^ n : Nat) : Int) * (l2Nat n pY : Int) := by
    dsimp only [b, fY]
    rw [wht_parseval n, hL2_ofNat]
  have hPXY : sumInt n (fun u => a u * b u) = ((2 ^ n : Nat) : Int) * (l2Nat n (convNat n pX pY) : Int) :=
    hConvParseval pX pY
  have hPYZ : sumInt n (fun u => b u * c u) = ((2 ^ n : Nat) : Int) * (l2Nat n (convNat n pY pZ) : Int) :=
    hConvParseval pY pZ
  have hPXZ : sumInt n (fun u => a u * c u) = ((2 ^ n : Nat) : Int) * (l2Nat n (convNat n pX pZ) : Int) :=
    hConvParseval pX pZ
  rw [hPXY, hPYZ, hParsevalY, hPXZ] at hSum
  have hScale :
      ((2 ^ n : Nat) : Int) *
        (mz * mz * (l2Nat n (convNat n pX pY) : Int) +
         mx * mx * (l2Nat n (convNat n pY pZ) : Int)) ≤
      ((2 ^ n : Nat) : Int) *
        (mx * mx * (mz * mz) * (l2Nat n pY : Int) +
         my * my * (l2Nat n (convNat n pX pZ) : Int)) := by
    rw [Int.mul_add, Int.mul_add]
    have e1 : ((2 ^ n : Nat) : Int) * (mz * mz * (l2Nat n (convNat n pX pY) : Int)) =
              mz * mz * (((2 ^ n : Nat) : Int) * (l2Nat n (convNat n pX pY) : Int)) := by ac_rfl
    have e2 : ((2 ^ n : Nat) : Int) * (mx * mx * (l2Nat n (convNat n pY pZ) : Int)) =
              mx * mx * (((2 ^ n : Nat) : Int) * (l2Nat n (convNat n pY pZ) : Int)) := by ac_rfl
    have e3 : ((2 ^ n : Nat) : Int) * (mx * mx * (mz * mz) * (l2Nat n pY : Int)) =
              mx * mx * (mz * mz) * (((2 ^ n : Nat) : Int) * (l2Nat n pY : Int)) := by ac_rfl
    have e4 : ((2 ^ n : Nat) : Int) * (my * my * (l2Nat n (convNat n pX pZ) : Int)) =
              my * my * (((2 ^ n : Nat) : Int) * (l2Nat n (convNat n pX pZ) : Int)) := by ac_rfl
    rw [e1, e2, e3, e4]
    exact hSum
  have h2pos : (0 : Int) < ((2 ^ n : Nat) : Int) := by
    have : 0 < 2 ^ n := Nat.pow_pos (by omega)
    omega
  have hCancel :
      mz * mz * (l2Nat n (convNat n pX pY) : Int) +
      mx * mx * (l2Nat n (convNat n pY pZ) : Int) ≤
      mx * mx * (mz * mz) * (l2Nat n pY : Int) +
      my * my * (l2Nat n (convNat n pX pZ) : Int) :=
    Int.le_of_mul_le_mul_left hScale h2pos
  have hNatCast :
      ((sumNat n pZ ^ 2 * l2Nat n (convNat n pX pY) +
        sumNat n pX ^ 2 * l2Nat n (convNat n pY pZ) : Nat) : Int) ≤
      ((sumNat n pX ^ 2 * sumNat n pZ ^ 2 * l2Nat n pY +
        sumNat n pY ^ 2 * l2Nat n (convNat n pX pZ) : Nat) : Int) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    push_cast
    exact hCancel
  exact Int.ofNat_le.mp hNatCast

/-- **AM-GM Sharp Rényi-2 Quasi-Triangle on `F_2^n` (ALL `n : Nat`)**:
    Directly from `tsallis2_ruzsa_triangle_F2n` + `tsallis2_to_renyi2_amgm_bound`:
      `4 * M_X^2 * M_Z^2 * L_2(X - Y) * L_2(Y - Z) ≤ (M_X^2 * M_Z^2 * L_2(Y) + M_Y^2 * L_2(X - Z))^2`,
    equivalently `R_2(X, Y, Z) ≤ (‖p_Y‖_2^2 + ‖p_{X-Z}‖_2^2)^2 / (4 * ‖p_Y‖_2^2 * ‖p_{X-Z}‖_2^2)`! -/
theorem renyi2_quasi_triangle_F2n (n : Nat) (pX pY pZ : F2Vec n → Nat) :
    4 * ((sumNat n pZ) ^ 2 * l2Nat n (convNat n pX pY) *
         ((sumNat n pX) ^ 2 * l2Nat n (convNat n pY pZ))) ≤
    ((sumNat n pX) ^ 2 * (sumNat n pZ) ^ 2 * l2Nat n pY +
     (sumNat n pY) ^ 2 * l2Nat n (convNat n pX pZ)) ^ 2 :=
  tsallis2_to_renyi2_amgm_bound (tsallis2_ruzsa_triangle_F2n n pX pY pZ)

end F2Vec

end AddComb
