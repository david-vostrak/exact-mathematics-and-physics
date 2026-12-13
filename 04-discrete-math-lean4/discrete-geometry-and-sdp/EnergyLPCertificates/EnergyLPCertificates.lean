-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  Exact s = 1 LP Auxiliary-Polynomial Certificates for Four Sharp Spherical Codes
  (squared-distance Riesz s = 1 potential f_1(t) = (2 - 2t)^{-1} = |x - y|^{-2}):
    - Schlafli 2_21 (d = 6, N = 27, 4-design, E_1 = 378)
    - Gosset 3_21   (d = 7, N = 56, 5-design, E_1 = 1,715)
    - E8 Root Shell (d = 8, N = 240, 7-design, E_1 = 33,100)
    - Leech Shell   (d = 24, N = 196,560, 11-design, E_1 = 20,236,412,196)

  Scope: Formalises the polynomial (auxiliary-function) half of the s = 1 LP energy
  certificate: kernel-checked verification that each three-term-recurrence Gegenbauer
  polynomial gegenQPoly d k is a positive integer multiple of Q_d6/7/8/24[k]
  (i.e. scale_k * Q_k = gegenQPoly d k), positive Gegenbauer combinations H = sum c_k Q_k,
  exact factorisations M - (2 - 2t) H(t) = W(t), lower-envelope inequalities
  (2 - 2t) H(t) <= M for 1 + t >= 0 over every PreOrderedRing satisfying 0 <= 1 and
  totality at 0, and exact integer energy identities.
  Spherical configurations, the energy functional E_f(C) >= E*, and universal optimality
  across all completely monotone potentials are not formalised in this file; the
  configuration-level LP inference would combine these certificates with
  `gegenbauer_psd_oring` from `UnifiedKissing` (not formalised in Lean).

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide.
  All finite polynomial & Gegenbauer kernel identities discharged by `decide +kernel`.
-/

namespace EnergyLPCertificates

-- ============================================================================
-- 1. Choice-Free Univariate Integer Polynomial Arithmetic (UPoly)
-- ============================================================================

abbrev UPoly := List Int

def uTrim : UPoly → UPoly
  | [] => []
  | a :: rest =>
    match uTrim rest with
    | [] => if a == 0 then [] else [a]
    | r => a :: r

def uAdd : UPoly → UPoly → UPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: uAdd p q

def uSub : UPoly → UPoly → UPoly
  | p, [] => p
  | [], b :: q => (-b) :: uSub [] q
  | a :: p, b :: q => (a - b) :: uSub p q

def uScale (c : Int) (p : UPoly) : UPoly :=
  p.map (fun a => c * a)

def uMul : UPoly → UPoly → UPoly
  | [], _ => []
  | a :: p, q => uAdd (uScale a q) (0 :: uMul p q)

def uSq (p : UPoly) : UPoly := uMul p p

def uEvalInt (p : UPoly) (t : Int) : Int :=
  match p with
  | [] => 0
  | a :: rest => a + t * uEvalInt rest t

def uLinComb (cs : List Int) (ps : List UPoly) : UPoly :=
  match cs, ps with
  | [], _ => []
  | _, [] => []
  | c :: cs', p :: ps' => uAdd (uScale c p) (uLinComb cs' ps')

-- ============================================================================
-- 2. Commutative Pre-Ordered Ring Structure (Zero Mathlib)
-- ============================================================================

/-- Commutative ring equipped with a translation- and nonnegative-multiplication-compatible
    preorder. Antisymmetry, totality, and `0 <= 1` are supplied as explicit hypotheses
    where needed (strictly weaker than `UnifiedKissing.ORing`). -/
structure PreOrderedRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

namespace PreOrderedRing

variable {R : Type} (O : PreOrderedRing R)

def sub (a b : R) : R := O.add a (O.neg b)

def ofNat : Nat → R
  | 0 => O.zero
  | n + 1 => O.add (ofNat n) O.one

def ofInt : Int → R
  | Int.ofNat n => O.ofNat n
  | Int.negSucc n => O.neg (O.ofNat (n + 1))

def evalPoly : UPoly → R → R
  | [], _ => O.zero
  | a :: rest, t => O.add (O.ofInt a) (O.mul t (evalPoly rest t))

theorem add_zero (a : R) : O.add a O.zero = a := by
  rw [O.add_comm, O.zero_add]

theorem right_distrib (a b c : R) : O.mul (O.add a b) c = O.add (O.mul a c) (O.mul b c) := by
  rw [O.mul_comm, O.left_distrib, O.mul_comm c a, O.mul_comm c b]

theorem mul_zero (a : R) : O.mul a O.zero = O.zero := by
  have h1 : O.add (O.mul a O.zero) (O.mul a O.zero) = O.mul a O.zero := by
    rw [← O.left_distrib, O.zero_add]
  have h2 := congrArg (fun x => O.add x (O.neg (O.mul a O.zero))) h1
  simp only [O.add_assoc, O.add_neg, O.add_zero] at h2
  exact h2

theorem zero_mul (a : R) : O.mul O.zero a = O.zero := by
  rw [O.mul_comm, O.mul_zero]

theorem neg_mul (a b : R) : O.mul (O.neg a) b = O.neg (O.mul a b) := by
  have h : O.add (O.mul a b) (O.mul (O.neg a) b) = O.zero := by
    rw [← O.right_distrib, O.add_neg, O.zero_mul]
  have h2 := congrArg (fun x => O.add (O.neg (O.mul a b)) x) h
  rw [← O.add_assoc, O.add_comm (O.neg (O.mul a b)) (O.mul a b), O.add_neg, O.zero_add,
      O.add_zero] at h2
  exact h2

theorem mul_neg (a b : R) : O.mul a (O.neg b) = O.neg (O.mul a b) := by
  rw [O.mul_comm, O.neg_mul, O.mul_comm]

theorem neg_add (a b : R) : O.neg (O.add a b) = O.add (O.neg a) (O.neg b) := by
  have h : O.add (O.add a b) (O.add (O.neg a) (O.neg b)) = O.zero := by
    rw [O.add_assoc, ← O.add_assoc b, O.add_comm b (O.neg a), O.add_assoc (O.neg a),
        O.add_neg, O.add_zero, O.add_neg]
  have h2 := congrArg (fun x => O.add (O.neg (O.add a b)) x) h
  rw [← O.add_assoc, O.add_comm (O.neg (O.add a b)), O.add_neg, O.zero_add, O.add_zero] at h2
  exact h2.symm

theorem neg_neg (a : R) : O.neg (O.neg a) = a := by
  have h := O.add_neg (O.neg a)
  have h2 := congrArg (fun x => O.add a x) h
  rw [← O.add_assoc, O.add_neg, O.zero_add, O.add_zero] at h2
  exact h2

theorem neg_zero : O.neg O.zero = O.zero := by
  have h := O.add_neg O.zero
  rw [O.zero_add] at h
  exact h

theorem ofNat_add (m n : Nat) : O.ofNat (m + n) = O.add (O.ofNat m) (O.ofNat n) := by
  induction n with
  | zero => simp [ofNat, O.add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [ofNat]
    rw [ih, O.add_assoc]

theorem ofNat_mul (m n : Nat) : O.ofNat (m * n) = O.mul (O.ofNat m) (O.ofNat n) := by
  induction n with
  | zero => simp [ofNat, O.mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, O.ofNat_add, ih]
    simp only [ofNat]
    rw [O.left_distrib, O.mul_comm (O.ofNat m) O.one, O.one_mul]

theorem ofInt_neg (z : Int) : O.ofInt (-z) = O.neg (O.ofInt z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp [ofInt, ofNat, O.neg_zero]
    | succ k => rfl
  | negSucc k =>
    change O.ofInt (Int.ofNat (k + 1)) = O.neg (O.neg (O.ofNat (k + 1)))
    simp only [ofInt]
    exact (O.neg_neg _).symm

theorem ofInt_add (x y : Int) : O.ofInt (x + y) = O.add (O.ofInt x) (O.ofInt y) := by
  have ofNat_sub_aux : ∀ m n : Nat,
      O.ofInt (Int.subNatNat m n) = O.add (O.ofNat m) (O.neg (O.ofNat n)) := by
    intro m n
    induction n generalizing m with
    | zero =>
      simp only [Int.subNatNat, Nat.zero_sub, Nat.sub_zero, ofInt, ofNat]
      rw [O.neg_zero, O.add_zero]
    | succ k ih =>
      cases m with
      | zero =>
        change O.ofInt (Int.negSucc k) = O.add O.zero (O.neg (O.ofNat (k + 1)))
        rw [O.zero_add]; rfl
      | succ j =>
        have hsub : Int.subNatNat (j + 1) (k + 1) = Int.subNatNat j k := by
          simp only [Int.subNatNat]
          have : (k + 1) - (j + 1) = k - j := Nat.succ_sub_succ k j
          rw [this]
          cases hkj : k - j with
          | zero =>
            have : (j + 1) - (k + 1) = j - k := Nat.succ_sub_succ j k
            rw [this]
          | succ d => rfl
        rw [hsub, ih j]
        simp only [ofNat]
        rw [O.neg_add, O.add_assoc (O.ofNat j), ← O.add_assoc O.one (O.neg (O.ofNat k)),
            O.add_comm O.one (O.neg (O.ofNat k)), O.add_assoc (O.neg (O.ofNat k)),
            O.add_neg, O.add_zero]
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      change O.ofNat (m + n) = O.add (O.ofNat m) (O.ofNat n)
      exact O.ofNat_add m n
    | negSucc n =>
      exact ofNat_sub_aux m (n + 1)
  | negSucc m =>
    cases y with
    | ofNat n =>
      rw [Int.add_comm]
      exact (ofNat_sub_aux n (m + 1)).trans (O.add_comm _ _)
    | negSucc n =>
      change O.neg (O.ofNat (m + n + 1 + 1)) = O.add (O.neg (O.ofNat (m + 1))) (O.neg (O.ofNat (n + 1)))
      have hmn : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hmn, O.ofNat_add, O.neg_add]

theorem ofInt_mul (x y : Int) : O.ofInt (x * y) = O.mul (O.ofInt x) (O.ofInt y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      change O.ofNat (m * n) = O.mul (O.ofNat m) (O.ofNat n)
      exact O.ofNat_mul m n
    | negSucc n =>
      change O.ofInt (Int.negOfNat (m * (n + 1))) = O.mul (O.ofNat m) (O.neg (O.ofNat (n + 1)))
      rw [Int.negOfNat_eq, O.ofInt_neg]
      simp only [ofInt]
      rw [O.ofNat_mul, O.mul_neg]
  | negSucc m =>
    cases y with
    | ofNat n =>
      change O.ofInt (Int.negOfNat ((m + 1) * n)) = O.mul (O.neg (O.ofNat (m + 1))) (O.ofNat n)
      rw [Int.negOfNat_eq, O.ofInt_neg]
      simp only [ofInt]
      rw [O.ofNat_mul, O.neg_mul]
    | negSucc n =>
      change O.ofNat ((m + 1) * (n + 1)) = O.mul (O.neg (O.ofNat (m + 1))) (O.neg (O.ofNat (n + 1)))
      rw [O.ofNat_mul, O.neg_mul, O.mul_neg, O.neg_neg]

theorem evalPoly_uAdd (p q : UPoly) (t : R) :
    O.evalPoly (uAdd p q) t = O.add (O.evalPoly p t) (O.evalPoly q t) := by
  induction p generalizing q with
  | nil => simp [uAdd, evalPoly, O.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [uAdd, evalPoly, O.add_zero]
    | cons b q =>
      simp only [uAdd, evalPoly]
      rw [O.ofInt_add, ih q, O.left_distrib]
      rw [O.add_assoc, ← O.add_assoc (O.ofInt b), O.add_comm (O.ofInt b) (O.mul t (O.evalPoly p t)),
          O.add_assoc (O.mul t (O.evalPoly p t)), ← O.add_assoc]

theorem evalPoly_uScale (c : Int) (p : UPoly) (t : R) :
    O.evalPoly (uScale c p) t = O.mul (O.ofInt c) (O.evalPoly p t) := by
  induction p with
  | nil => simp [uScale, evalPoly, O.mul_zero]
  | cons a p ih =>
    simp only [uScale, List.map, evalPoly]
    change O.add (O.ofInt (c * a)) (O.mul t (O.evalPoly (uScale c p) t)) = _
    rw [O.ofInt_mul, ih, O.left_distrib]
    congr 1
    rw [← O.mul_assoc, O.mul_comm t (O.ofInt c), O.mul_assoc]

theorem evalPoly_uMul (p q : UPoly) (t : R) :
    O.evalPoly (uMul p q) t = O.mul (O.evalPoly p t) (O.evalPoly q t) := by
  induction p with
  | nil => simp [uMul, evalPoly, O.zero_mul]
  | cons a p ih =>
    simp only [uMul, evalPoly]
    rw [O.evalPoly_uAdd, O.evalPoly_uScale]
    simp only [evalPoly, ofInt, ofNat, O.zero_add]
    rw [ih, O.right_distrib, O.mul_assoc]

theorem evalPoly_uTrim (p : UPoly) (t : R) :
    O.evalPoly (uTrim p) t = O.evalPoly p t := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    simp only [uTrim]
    cases h : uTrim rest with
    | nil =>
      rw [h] at ih
      simp only [evalPoly] at ih
      by_cases ha : a == 0
      · simp only [ha, ↓reduceIte, evalPoly]
        have ha0 : a = 0 := eq_of_beq ha
        subst ha0
        simp only [ofInt, ofNat]
        rw [← ih, O.mul_zero, O.zero_add]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, evalPoly]
        rw [← ih]
    | cons r rs =>
      change O.add (O.ofInt a) (O.mul t (O.evalPoly (r :: rs) t)) = _
      rw [← h, ih]
      rfl

theorem evalPoly_eq_of_uTrim_eq {p q : UPoly} (h : uTrim p = uTrim q) (t : R) :
    O.evalPoly p t = O.evalPoly q t := by
  rw [← O.evalPoly_uTrim p t, h, O.evalPoly_uTrim q t]

theorem evalPoly_uSub (p q : UPoly) (t : R) :
    O.evalPoly (uSub p q) t = O.sub (O.evalPoly p t) (O.evalPoly q t) := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [uSub, evalPoly, sub, O.neg_zero, O.zero_add]
    | cons b q ihq =>
      simp only [uSub, evalPoly, sub] at *
      rw [O.zero_add] at ihq ⊢
      rw [O.ofInt_neg, ihq, O.neg_add, O.mul_neg]
  | cons a p ih =>
    cases q with
    | nil => simp [uSub, evalPoly, sub, O.neg_zero, O.add_zero]
    | cons b q =>
      simp only [uSub, evalPoly, sub] at *
      have hab : a - b = a + (-b) := by omega
      rw [hab, O.ofInt_add, O.ofInt_neg, ih q, O.left_distrib, O.mul_neg, O.neg_add]
      rw [O.add_assoc, ← O.add_assoc (O.neg (O.ofInt b)),
          O.add_comm (O.neg (O.ofInt b)) (O.mul t (O.evalPoly p t)),
          O.add_assoc (O.mul t (O.evalPoly p t)), ← O.add_assoc]

theorem evalPoly_uLinComb (cs : List Int) (ps : List UPoly) (t : R) :
    O.evalPoly (uLinComb cs ps) t =
      (cs.zip ps).foldl (fun acc cp => O.add acc (O.mul (O.ofInt cp.1) (O.evalPoly cp.2 t))) O.zero := by
  have aux : ∀ (acc : R) (cs : List Int) (ps : List UPoly),
      O.add acc (O.evalPoly (uLinComb cs ps) t) =
      (cs.zip ps).foldl (fun a cp => O.add a (O.mul (O.ofInt cp.1) (O.evalPoly cp.2 t))) acc := by
    intro acc cs
    induction cs generalizing acc with
    | nil => intro ps; simp [uLinComb, evalPoly, O.add_zero]
    | cons c cs ih =>
      intro ps
      cases ps with
      | nil => simp [uLinComb, evalPoly, O.add_zero]
      | cons p ps =>
        simp only [uLinComb, List.zip]
        rw [O.evalPoly_uAdd, O.evalPoly_uScale, ← O.add_assoc]
        exact ih (O.add acc (O.mul (O.ofInt c) (O.evalPoly p t))) ps
  rw [← O.zero_add (O.evalPoly (uLinComb cs ps) t)]
  exact aux O.zero cs ps

theorem sq_nonneg (a : R) (h_total : O.le O.zero a ∨ O.le a O.zero) :
    O.le O.zero (O.mul a a) := by
  cases h_total with
  | inl h => exact O.mul_nonneg a a h h
  | inr h =>
    have hna : O.le O.zero (O.neg a) := by
      have h1 := O.add_le_add_left a O.zero (O.neg a) h
      rw [O.add_comm (O.neg a) a, O.add_neg, O.add_zero] at h1
      exact h1
    have hsq := O.mul_nonneg (O.neg a) (O.neg a) hna hna
    rw [O.neg_mul, O.mul_neg, O.neg_neg] at hsq
    exact hsq

theorem le_of_sub_nonneg {a b : R} (h : O.le O.zero (O.sub b a)) : O.le a b := by
  have h1 := O.add_le_add_left O.zero (O.sub b a) a h
  rw [O.add_zero] at h1
  simp only [sub] at h1
  rw [O.add_comm b (O.neg a), ← O.add_assoc, O.add_neg, O.zero_add] at h1
  exact h1

end PreOrderedRing

-- ============================================================================
-- 3. In-File Denominator-Free Gegenbauer Recurrence & s = 1 LP Auxiliary Certificates
-- ============================================================================

/-- Radial contraction eigenvalue `R(d, k)` matching `UnifiedKissing.radCoeff`. -/
def radCoeff (d : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | m + 2 => (m + 2) * (d + m - 1)

/-- Denominator-free integer-scaled Gegenbauer polynomial `Q_k^{(d)}(t)` matching
    `UnifiedKissing.gegenQPoly` (same three-term recurrence, positive multiple of `P_k^{(d)}`). -/
def gegenQPoly (d : Nat) : Nat → UPoly
  | 0 => [1]
  | 1 => [0, 1]
  | m + 2 =>
      uSub
        (uScale (((m + 2) * (d + 2 * m) : Nat) : Int) (0 :: gegenQPoly d (m + 1)))
        (uScale (((m + 2) * (m + 1) * radCoeff d (m + 1) : Nat) : Int) (gegenQPoly d m))

/-- Checks that each entry `Q_k` of `qs` satisfies `scale_k * Q_k = gegenQPoly d k`
    with `scale_k > 0` for `k = 0, ..., qs.length - 1`. -/
def checkGegenScales (d : Nat) (scales : List Int) (qs : List UPoly) : Bool :=
  scales.length == qs.length &&
  (List.range qs.length).all fun k =>
    match scales[k]?, qs[k]? with
    | some s, some q => decide (0 < s) && (uTrim (uScale s q) == uTrim (gegenQPoly d k))
    | _, _ => false

-- (A) Schlafli 2_21 (d = 6, N = 27, 4-design, E_1 = 378, M = 81)
def Q_d6 : List UPoly :=
  [[1], [0, 1], [-1, 0, 6], [0, -3, 0, 8]]
def scales_d6 : List Int := [1, 1, 2, 36]
def H_Schlafli : UPoly := [40, 42, 48, 32]
def c_Schlafli : List Int := [48, 54, 8, 4]
def W_Schlafli : UPoly := uMul (uSq [1, 2]) (uSq [-1, 4]) -- (2t+1)^2 (4t-1)^2

theorem q_d6_is_gegenbauer :
    checkGegenScales 6 scales_d6 Q_d6 = true := by decide +kernel

theorem schlafli_gegenbauer_eq :
    uTrim H_Schlafli = uTrim (uLinComb c_Schlafli Q_d6) := by decide +kernel

theorem schlafli_riesz1_factor :
    uTrim (uSub [81] (uMul [2, -2] H_Schlafli)) = uTrim W_Schlafli := by decide +kernel

theorem schlafli_energy_identity :
    (27 : Int) * 27 * 48 - 27 * uEvalInt H_Schlafli 1 = 378 * 81 := by decide +kernel

-- (B) Gosset 3_21 (d = 7, N = 56, 5-design, E_1 = 1,715, M = 19,712)
def Q_d7 : List UPoly :=
  [[1], [0, 1], [-1, 0, 7], [0, -1, 0, 3], [1, 0, -18, 0, 33]]
def scales_d7 : List Int := [1, 1, 2, 126, 504]
def H_Gosset : UPoly := [9779, 9702, 11088, 12474, 6237]
def c_Gosset : List Int := [11660, 13860, 2070, 4158, 189]
def W_Gosset : UPoly := uScale 154 (uMul [1, 1] (uMul (uSq [1, 3]) (uSq [-1, 3])))

theorem q_d7_is_gegenbauer :
    checkGegenScales 7 scales_d7 Q_d7 = true := by decide +kernel

theorem gosset_gegenbauer_eq :
    uTrim H_Gosset = uTrim (uLinComb c_Gosset Q_d7) := by decide +kernel

theorem gosset_riesz1_factor :
    uTrim (uSub [19712] (uMul [2, -2] H_Gosset)) = uTrim W_Gosset := by decide +kernel

theorem gosset_energy_identity :
    (56 : Int) * 56 * 11660 - 56 * uEvalInt H_Gosset 1 = 1715 * 19712 := by decide +kernel

-- (C) E8 Root System (d = 8, N = 240, 7-design, E_1 = 33,100, M = 10,080)
def Q_d8 : List UPoly :=
  [[1], [0, 1], [-1, 0, 8], [0, -3, 0, 10], [1, 0, -20, 0, 40],
   [0, 5, 0, -40, 0, 56], [-5, 0, 180, 0, -840, 0, 896]]
def scales_d8 : List Int := [1, 1, 2, 48, 576, 28800, 172800]
def H_E8 : UPoly := [5040, 5040, 4760, 4480, 6720, 8960, 4480]
def c_E8 : List Int := [5957, 7504, 1165, 1088, 273, 160, 5]
def W_E8 : UPoly := uScale 560 (uMul [1, 1] (uMul (uSq [1, 2]) (uMul (uSq [0, 1]) (uSq [-1, 2]))))

theorem q_d8_is_gegenbauer :
    checkGegenScales 8 scales_d8 Q_d8 = true := by decide +kernel

theorem e8_gegenbauer_eq :
    uTrim H_E8 = uTrim (uLinComb c_E8 Q_d8) := by decide +kernel

theorem e8_riesz1_factor :
    uTrim (uSub [10080] (uMul [2, -2] H_E8)) = uTrim W_E8 := by decide +kernel

theorem e8_energy_identity :
    (240 : Int) * 240 * 5957 - 240 * uEvalInt H_E8 1 = 33100 * 10080 := by decide +kernel

-- (D) Leech Lattice Minimal Shell Lambda_24 (d = 24, N = 196,560, 11-design, E_1 = 20,236,412,196)
def Q_d24 : List UPoly :=
  [[1], [0, 1], [-1, 0, 24], [0, -3, 0, 26], [3, 0, -156, 0, 728],
   [0, 3, 0, -56, 0, 168], [-1, 0, 84, 0, -840, 0, 1792],
   [0, -7, 0, 210, 0, -1344, 0, 2176], [7, 0, -840, 0, 13440, 0, -60928, 0, 78336],
   [0, 105, 0, -4480, 0, 45696, 0, -156672, 0, 165376],
   [-21, 0, 3360, 0, -76160, 0, 548352, 0, -1488384, 0, 1323008]]
def scales_d24 : List Int :=
  [1, 1, 2, 144, 576, 374400, 6739200, 1320883200, 10567065600, 1711864627200, 85593231360000]
def H_Leech : UPoly :=
  [17141997600, 17141997600, 17137765008, 17133532416, 17302836096,
   17472139776, 15237331200, 13002522624, 23837958144, 34673393664, 17336696832]
def c_Leech : List Int :=
  [17958091338, 19588342752, 921829194, 989162496, 41814117,
   215542080, 23304671, 21071232, 553280, 209664, 13104]
def W_Leech : UPoly :=
  uScale 8465184 (uMul [1, 1] (uMul (uSq [1, 2]) (uMul (uSq [1, 4])
    (uMul (uSq [0, 1]) (uMul (uSq [-1, 4]) (uSq [-1, 2]))))))

theorem q_d24_is_gegenbauer :
    checkGegenScales 24 scales_d24 Q_d24 = true := by decide +kernel

theorem leech_gegenbauer_eq :
    uTrim H_Leech = uTrim (uLinComb c_Leech Q_d24) := by decide +kernel

theorem leech_riesz1_factor :
    uTrim (uSub [34283995200] (uMul [2, -2] H_Leech)) = uTrim W_Leech := by decide +kernel

theorem leech_energy_identity :
    (196560 : Int) * 196560 * 17958091338 - 196560 * uEvalInt H_Leech 1 =
      20236412196 * 34283995200 := by decide +kernel

-- ============================================================================
-- 4. Pre-Ordered-Ring Lower-Envelope Inequalities: (2 - 2t) * H(t) <= M
--    for every t with 0 <= 1 + t under totality at 0 and 0 <= 1
-- ============================================================================

theorem ofNat_nonneg {R : Type} (O : PreOrderedRing R) (h01 : O.le O.zero O.one) (n : Nat) :
    O.le O.zero (O.ofNat n) := by
  induction n with
  | zero => exact O.le_refl O.zero
  | succ k ih =>
    simp only [PreOrderedRing.ofNat]
    have h1 := O.add_le_add_left O.zero O.one (O.ofNat k) h01
    rw [O.add_zero] at h1
    exact O.le_trans _ _ _ ih h1

theorem evalPoly_const {R : Type} (O : PreOrderedRing R) (c : Int) (t : R) :
    O.evalPoly [c] t = O.ofInt c := by
  simp only [PreOrderedRing.evalPoly, O.mul_zero, O.add_zero]

theorem evalPoly_one_add {R : Type} (O : PreOrderedRing R) (t : R) :
    O.evalPoly [1, 1] t = O.add O.one t := by
  simp only [PreOrderedRing.evalPoly, PreOrderedRing.ofInt, PreOrderedRing.ofNat, O.zero_add, O.mul_zero, O.add_zero]
  rw [O.mul_comm t O.one, O.one_mul]

theorem e8_lower_envelope_oring {R : Type} (O : PreOrderedRing R)
    (h01 : O.le O.zero O.one)
    (h_tot : ∀ a : R, O.le O.zero a ∨ O.le a O.zero)
    (t : R) (ht : O.le O.zero (O.add O.one t)) :
    O.le (O.mul (O.evalPoly [2, -2] t) (O.evalPoly H_E8 t)) (O.ofInt 10080) := by
  apply O.le_of_sub_nonneg
  rw [← evalPoly_const O 10080 t, ← O.evalPoly_uMul [2, -2] H_E8 t,
      ← O.evalPoly_uSub [10080] (uMul [2, -2] H_E8) t]
  rw [O.evalPoly_eq_of_uTrim_eq e8_riesz1_factor t]
  simp only [W_E8, uSq]
  rw [O.evalPoly_uScale, O.evalPoly_uMul, O.evalPoly_uMul, O.evalPoly_uMul, O.evalPoly_uMul,
      O.evalPoly_uMul, O.evalPoly_uMul]
  have h560 : O.le O.zero (O.ofInt 560) := ofNat_nonneg O h01 560
  have h1t : O.le O.zero (O.evalPoly [1, 1] t) := by rw [evalPoly_one_add]; exact ht
  exact O.mul_nonneg _ _ h560 (O.mul_nonneg _ _ h1t
    (O.mul_nonneg _ _ (O.sq_nonneg _ (h_tot _))
      (O.mul_nonneg _ _ (O.sq_nonneg _ (h_tot _)) (O.sq_nonneg _ (h_tot _)))))

theorem leech_lower_envelope_oring {R : Type} (O : PreOrderedRing R)
    (h01 : O.le O.zero O.one)
    (h_tot : ∀ a : R, O.le O.zero a ∨ O.le a O.zero)
    (t : R) (ht : O.le O.zero (O.add O.one t)) :
    O.le (O.mul (O.evalPoly [2, -2] t) (O.evalPoly H_Leech t)) (O.ofInt 34283995200) := by
  apply O.le_of_sub_nonneg
  rw [← evalPoly_const O 34283995200 t, ← O.evalPoly_uMul [2, -2] H_Leech t,
      ← O.evalPoly_uSub [34283995200] (uMul [2, -2] H_Leech) t]
  rw [O.evalPoly_eq_of_uTrim_eq leech_riesz1_factor t]
  simp only [W_Leech, uSq]
  rw [O.evalPoly_uScale, O.evalPoly_uMul, O.evalPoly_uMul, O.evalPoly_uMul, O.evalPoly_uMul,
      O.evalPoly_uMul, O.evalPoly_uMul, O.evalPoly_uMul, O.evalPoly_uMul, O.evalPoly_uMul,
      O.evalPoly_uMul]
  have hC : O.le O.zero (O.ofInt 8465184) := ofNat_nonneg O h01 8465184
  have h1t : O.le O.zero (O.evalPoly [1, 1] t) := by rw [evalPoly_one_add]; exact ht
  exact O.mul_nonneg _ _ hC (O.mul_nonneg _ _ h1t
    (O.mul_nonneg _ _ (O.sq_nonneg _ (h_tot _))
      (O.mul_nonneg _ _ (O.sq_nonneg _ (h_tot _))
        (O.mul_nonneg _ _ (O.sq_nonneg _ (h_tot _))
          (O.mul_nonneg _ _ (O.sq_nonneg _ (h_tot _)) (O.sq_nonneg _ (h_tot _)))))))

theorem schlafli_lower_envelope_oring {R : Type} (O : PreOrderedRing R)
    (h_tot : ∀ a : R, O.le O.zero a ∨ O.le a O.zero) (t : R) :
    O.le (O.mul (O.evalPoly [2, -2] t) (O.evalPoly H_Schlafli t)) (O.ofInt 81) := by
  apply O.le_of_sub_nonneg
  rw [← evalPoly_const O 81 t, ← O.evalPoly_uMul [2, -2] H_Schlafli t,
      ← O.evalPoly_uSub [81] (uMul [2, -2] H_Schlafli) t]
  rw [O.evalPoly_eq_of_uTrim_eq schlafli_riesz1_factor t]
  simp only [W_Schlafli, uSq]
  rw [O.evalPoly_uMul, O.evalPoly_uMul, O.evalPoly_uMul]
  exact O.mul_nonneg _ _ (O.sq_nonneg _ (h_tot _)) (O.sq_nonneg _ (h_tot _))

theorem gosset_lower_envelope_oring {R : Type} (O : PreOrderedRing R)
    (h01 : O.le O.zero O.one)
    (h_tot : ∀ a : R, O.le O.zero a ∨ O.le a O.zero)
    (t : R) (ht : O.le O.zero (O.add O.one t)) :
    O.le (O.mul (O.evalPoly [2, -2] t) (O.evalPoly H_Gosset t)) (O.ofInt 19712) := by
  apply O.le_of_sub_nonneg
  rw [← evalPoly_const O 19712 t, ← O.evalPoly_uMul [2, -2] H_Gosset t,
      ← O.evalPoly_uSub [19712] (uMul [2, -2] H_Gosset) t]
  rw [O.evalPoly_eq_of_uTrim_eq gosset_riesz1_factor t]
  simp only [W_Gosset, uSq]
  rw [O.evalPoly_uScale, O.evalPoly_uMul, O.evalPoly_uMul, O.evalPoly_uMul, O.evalPoly_uMul]
  have hC : O.le O.zero (O.ofInt 154) := ofNat_nonneg O h01 154
  have h1t : O.le O.zero (O.evalPoly [1, 1] t) := by rw [evalPoly_one_add]; exact ht
  exact O.mul_nonneg _ _ hC (O.mul_nonneg _ _ h1t
    (O.mul_nonneg _ _ (O.sq_nonneg _ (h_tot _)) (O.sq_nonneg _ (h_tot _))))

end EnergyLPCertificates
