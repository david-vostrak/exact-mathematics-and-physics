-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import PolyExt.UniPoly

/-!
# Multivariate Polynomials (Recursive `Poly (MvPoly R n)` Engine, Init-Only)

Constructive recursive multivariate polynomials `MvPoly R 0 := R`,
`MvPoly R (n + 1) := Poly (MvPoly R n)` with:
- Exact multi-index coefficients `coeffMv`, monomials `monomialMv`, evaluation `evalMv`.
- Total degree predicates `TotalDegLe`, monomial basis expansion `eq_sum_monomials`.
- Finite grid/cube enumerations `gridFin` and `cubeFin` (duplicate-free, complete).
-/

namespace PolyExt

@[reducible] def mvPolyBundle (R : Type u) [CommRing R] [DecidableEq R] :
    Nat → Σ' (T : Type u), CommRing T × DecidableEq T
  | 0 => ⟨R, inferInstance, inferInstance⟩
  | n + 1 =>
    let b := mvPolyBundle R n
    letI : CommRing b.1 := b.2.1
    letI : DecidableEq b.1 := b.2.2
    ⟨Poly b.1, Poly.instCommRing, inferInstance⟩

abbrev MvPoly (R : Type u) [CommRing R] [DecidableEq R] (n : Nat) : Type u :=
  (mvPolyBundle R n).1

@[instance_reducible] instance instCommRingMvPoly (R : Type u) [CommRing R] [DecidableEq R] (n : Nat) :
    CommRing (MvPoly R n) :=
  (mvPolyBundle R n).2.1

@[instance_reducible] instance instDecidableEqMvPoly (R : Type u) [CommRing R] [DecidableEq R] (n : Nat) :
    DecidableEq (MvPoly R n) :=
  (mvPolyBundle R n).2.2

namespace MvPoly

section Core

variable {R : Type u} [CommRing R] [DecidableEq R]

def constMv : {n : Nat} → R → MvPoly R n
  | 0, r => r
  | _ + 1, r => Poly.C (constMv r)

def varMv : {n : Nat} → Fin n → MvPoly R n
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.cases Poly.X (fun j => Poly.C (varMv j)) i

def coeffMv : {n : Nat} → MvPoly R n → (Fin n → Nat) → R
  | 0, p, _ => p
  | _ + 1, p, α => coeffMv (Poly.coeff p (α 0)) (finTail α)

def monomialMv : {n : Nat} → (Fin n → Nat) → R → MvPoly R n
  | 0, _, r => r
  | _ + 1, α, r => Poly.monomial (α 0) (monomialMv (finTail α) r)

def evalMv : {n : Nat} → (Fin n → R) → MvPoly R n → R
  | 0, _, c => c
  | _ + 1, x, p => Poly.eval (x 0) (Poly.map (evalMv (finTail x)) p)

theorem ext {n : Nat} {p q : MvPoly R n} (h : ∀ α, coeffMv p α = coeffMv q α) : p = q := by
  induction n with
  | zero => exact h Fin.elim0
  | succ n ih =>
    apply Poly.ext
    intro k
    apply ih
    intro β
    exact h (finCons k β)

@[simp] theorem coeffMv_zero {n : Nat} (α : Fin n → Nat) : coeffMv (0 : MvPoly R n) α = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show coeffMv (Poly.coeff (0 : Poly (MvPoly R n)) (α 0)) (finTail α) = 0
    rw [Poly.coeff_zero, ih]

theorem coeffMv_add {n : Nat} (p q : MvPoly R n) (α : Fin n → Nat) :
    coeffMv (p + q) α = coeffMv p α + coeffMv q α := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show coeffMv (Poly.coeff (p + q) (α 0)) (finTail α) = _
    rw [Poly.coeff_add, ih]
    rfl

theorem coeffMv_neg {n : Nat} (p : MvPoly R n) (α : Fin n → Nat) :
    coeffMv (-p) α = -(coeffMv p α) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show coeffMv (Poly.coeff (-p) (α 0)) (finTail α) = _
    rw [Poly.coeff_neg, ih]
    rfl

theorem coeffMv_listSum {n : Nat} {l : List β} (f : β → MvPoly R n) (α : Fin n → Nat) :
    coeffMv (listSum (l.map f)) α = listSum (l.map (fun x => coeffMv (f x) α)) := by
  induction l with
  | nil => exact coeffMv_zero α
  | cons x xs ih => simp [listSum, coeffMv_add, ih]

theorem coeffMv_sumFin {n m : Nat} (f : Fin m → MvPoly R n) (α : Fin n → Nat) :
    coeffMv (sumFin f) α = sumFin (fun i => coeffMv (f i) α) := by
  induction m with
  | zero => exact coeffMv_zero α
  | succ m ih => simp [sumFin_succ, coeffMv_add, ih]

theorem coeffMv_constMv {n : Nat} (r : R) (α : Fin n → Nat) :
    coeffMv (constMv (n := n) r) α = if sumFinNat α = 0 then r else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show coeffMv (Poly.coeff (Poly.C (constMv r)) (α 0)) (finTail α) = _
    rw [Poly.coeff_C]
    simp only [sumFinNat_succ]
    if h0 : α 0 = 0 then
      simp only [h0, ↓reduceIte, Nat.zero_add]
      exact ih (finTail α)
    else
      simp [h0]

theorem constMv_zero {n : Nat} : constMv (n := n) (0 : R) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Poly.C (constMv (n := n) (0 : R)) = 0
    rw [ih, Poly.C_zero]

theorem constMv_one {n : Nat} : constMv (n := n) (1 : R) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Poly.C (constMv (n := n) (1 : R)) = 1
    rw [ih, Poly.C_one]

theorem constMv_add {n : Nat} (a b : R) :
    constMv (n := n) (a + b) = constMv a + constMv b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Poly.C (constMv (n := n) (a + b)) = Poly.C (constMv a) + Poly.C (constMv b)
    rw [ih, Poly.C_add]

theorem constMv_mul {n : Nat} (a b : R) :
    constMv (n := n) (a * b) = constMv a * constMv b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Poly.C (constMv (n := n) (a * b)) = Poly.C (constMv a) * Poly.C (constMv b)
    rw [ih, Poly.C_mul]

theorem coeffMv_monomialMv {n : Nat} (α β : Fin n → Nat) (r : R) :
    coeffMv (monomialMv α r) β = if α = β then r else 0 := by
  induction n with
  | zero =>
    have heq : α = β := funext (fun i => Fin.elim0 i)
    simp [monomialMv, coeffMv, heq]
  | succ n ih =>
    show coeffMv (Poly.coeff (Poly.monomial (α 0) (monomialMv (finTail α) r)) (β 0)) (finTail β) = _
    rw [Poly.coeff_monomial]
    if h0 : β 0 = α 0 then
      simp only [h0, ↓reduceIte]
      rw [ih (finTail α) (finTail β)]
      if ht : finTail α = finTail β then
        have hfull : α = β := fin_fun_ext_cons h0.symm ht
        simp [hfull]
      else
        have hne : α ≠ β := fun h => ht (congrArg finTail h)
        simp [ht, hne]
    else
      have hne : α ≠ β := fun h => h0 (congrArg (fun f => f 0) h).symm
      simp [h0, hne]

theorem monomialMv_zero_exp {n : Nat} (r : R) :
    monomialMv (fun _ : Fin n => 0) r = constMv r := by
  apply ext; intro β
  rw [coeffMv_monomialMv, coeffMv_constMv]
  if h0 : sumFinNat β = 0 then
    have hβ : (fun _ : Fin n => 0) = β := by
      funext i; exact ((sumFinNat_eq_zero_iff β).mp h0 i).symm
    simp [h0, hβ]
  else
    have hne : (fun _ : Fin n => 0) ≠ β := by
      intro h; apply h0; rw [← h, sumFinNat_eq_zero_iff]; intro _; rfl
    simp [h0, hne]

theorem monomialMv_mul {n : Nat} (α β : Fin n → Nat) (r s : R) :
    monomialMv α r * monomialMv β s = monomialMv (fun i => α i + β i) (r * s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Poly.monomial (α 0) (monomialMv (finTail α) r) *
         Poly.monomial (β 0) (monomialMv (finTail β) s) =
         Poly.monomial (α 0 + β 0) (monomialMv (finTail (fun i => α i + β i)) (r * s))
    rw [Poly.monomial_eq_C_mul_X_pow, Poly.monomial_eq_C_mul_X_pow, Poly.monomial_eq_C_mul_X_pow]
    have htail : monomialMv (finTail α) r * monomialMv (finTail β) s =
                 monomialMv (finTail (fun i => α i + β i)) (r * s) :=
      ih (finTail α) (finTail β)
    rw [← htail, Poly.C_mul, CommRing.npow_add]
    calc (Poly.C (monomialMv (finTail α) r) * Poly.X ^ α 0) *
         (Poly.C (monomialMv (finTail β) s) * Poly.X ^ β 0)
        = Poly.C (monomialMv (finTail α) r) *
          (Poly.X ^ α 0 * Poly.C (monomialMv (finTail β) s)) * Poly.X ^ β 0 := by
            rw [CommRing.mul_assoc, CommRing.mul_assoc, ← CommRing.mul_assoc (Poly.X ^ α 0), ← CommRing.mul_assoc]
      _ = Poly.C (monomialMv (finTail α) r) *
          (Poly.C (monomialMv (finTail β) s) * Poly.X ^ α 0) * Poly.X ^ β 0 := by
            rw [CommRing.mul_comm (Poly.X ^ α 0)]
      _ = (Poly.C (monomialMv (finTail α) r) * Poly.C (monomialMv (finTail β) s)) *
          (Poly.X ^ α 0 * Poly.X ^ β 0) := by
            rw [CommRing.mul_assoc, CommRing.mul_assoc, ← CommRing.mul_assoc (Poly.C (monomialMv (finTail α) r))]

theorem varMv_eq_monomialMv {n : Nat} (u : Fin n) :
    varMv (R := R) u = monomialMv (fun v => if v = u then 1 else 0) 1 := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    cases u using Fin.cases with
    | zero =>
      show (Poly.X : Poly (MvPoly R n)) =
           Poly.monomial 1 (monomialMv (finTail (fun v : Fin (n + 1) => if v = 0 then 1 else 0)) 1)
      have htail : finTail (fun v : Fin (n + 1) => if v = 0 then 1 else 0) = (fun _ : Fin n => 0) := by
        funext j; simp [Fin.succ_ne_zero]
      rw [htail, monomialMv_zero_exp, constMv_one, Poly.monomial_eq_C_mul_X_pow,
          Poly.C_one, CommRing.one_mul, CommRing.npow_one]
    | succ q =>
      show Poly.C (varMv q) =
           Poly.monomial (if (0 : Fin (n + 1)) = q.succ then 1 else 0)
             (monomialMv (finTail (fun v : Fin (n + 1) => if v = q.succ then 1 else 0)) 1)
      have h0 : (0 : Fin (n + 1)) ≠ q.succ := (Fin.succ_ne_zero q).symm
      simp only [h0, ↓reduceIte, Poly.monomial_zero]
      congr 1
      have htail : finTail (fun v : Fin (n + 1) => if v = q.succ then 1 else 0) =
                   (fun j : Fin n => if j = q then 1 else 0) := by
        funext j
        if hj : j = q then subst hj; simp
        else
          have hne : j.succ ≠ q.succ := fun h => hj (Fin.succ_inj.mp h)
          simp [hj, hne]
      rw [htail, ih q]

theorem neg_monomialMv {n : Nat} (α : Fin n → Nat) (r : R) :
    -(monomialMv α r) = monomialMv α (-r) := by
  apply ext; intro β
  rw [coeffMv_neg, coeffMv_monomialMv, coeffMv_monomialMv]
  split
  · rfl
  · exact CommRing.neg_zero

theorem evalMv_zero {n : Nat} (x : Fin n → R) : evalMv x (0 : MvPoly R n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Poly.eval (x 0) (Poly.map (evalMv (finTail x)) (0 : Poly (MvPoly R n))) = 0
    rw [Poly.map_zero (ih (finTail x)), Poly.eval_zero]

theorem evalMv_add {n : Nat} (x : Fin n → R) (p q : MvPoly R n) :
    evalMv x (p + q) = evalMv x p + evalMv x q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Poly.eval (x 0) (Poly.map (evalMv (finTail x)) (p + q)) = _
    rw [Poly.map_add (evalMv_zero (finTail x)) (ih (finTail x)), Poly.eval_add]
    rfl

theorem evalMv_neg {n : Nat} (x : Fin n → R) (p : MvPoly R n) :
    evalMv x (-p) = -(evalMv x p) := by
  apply CommRing.neg_unique
  rw [← evalMv_add, CommRing.add_neg_cancel, evalMv_zero]

theorem evalMv_sub {n : Nat} (x : Fin n → R) (p q : MvPoly R n) :
    evalMv x (p - q) = evalMv x p - evalMv x q := by
  rw [CommRing.sub_eq_add_neg, evalMv_add, evalMv_neg]; rfl

theorem evalMv_mul {n : Nat} (x : Fin n → R) (p q : MvPoly R n) :
    evalMv x (p * q) = evalMv x p * evalMv x q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Poly.eval (x 0) (Poly.map (evalMv (finTail x)) (p * q)) = _
    rw [Poly.map_mul (evalMv_zero (finTail x)) (evalMv_add (finTail x)) (ih (finTail x)),
        Poly.eval_mul]
    rfl

theorem evalMv_one {n : Nat} (x : Fin n → R) : evalMv x (1 : MvPoly R n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Poly.eval (x 0) (Poly.map (evalMv (finTail x)) (1 : Poly (MvPoly R n))) = 1
    rw [Poly.map_one (evalMv_zero (finTail x)) (ih (finTail x)), Poly.eval_one]

theorem evalMv_constMv {n : Nat} (x : Fin n → R) (r : R) :
    evalMv x (constMv r) = r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Poly.eval (x 0) (Poly.map (evalMv (finTail x)) (Poly.C (constMv r))) = r
    rw [Poly.map_C (evalMv_zero (finTail x)), Poly.eval_C, ih]

theorem evalMv_varMv {n : Nat} (x : Fin n → R) (i : Fin n) :
    evalMv x (varMv i) = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      show Poly.eval (x 0) (Poly.map (evalMv (finTail x)) Poly.X) = x 0
      rw [Poly.map_X (evalMv_zero (finTail x)) (evalMv_one (finTail x)), Poly.eval_X]
    | succ j =>
      show Poly.eval (x 0) (Poly.map (evalMv (finTail x)) (Poly.C (varMv j))) = x j.succ
      rw [Poly.map_C (evalMv_zero (finTail x)), Poly.eval_C, ih (finTail x) j]

theorem evalMv_pow {n : Nat} (x : Fin n → R) (p : MvPoly R n) (k : Nat) :
    evalMv x (p ^ k) = (evalMv x p) ^ k := by
  induction k with
  | zero => exact evalMv_one x
  | succ k ih => rw [CommRing.npow_succ, CommRing.npow_succ, evalMv_mul, ih]

theorem evalMv_listSum {n : Nat} (x : Fin n → R) {l : List β} (f : β → MvPoly R n) :
    evalMv x (listSum (l.map f)) = listSum (l.map (fun a => evalMv x (f a))) := by
  induction l with
  | nil => exact evalMv_zero x
  | cons a as ih => simp [listSum, evalMv_add, ih]

theorem evalMv_listProd {n : Nat} (x : Fin n → R) {l : List β} (f : β → MvPoly R n) :
    evalMv x (listProd (l.map f)) = listProd (l.map (fun a => evalMv x (f a))) := by
  induction l with
  | nil => exact evalMv_one x
  | cons a as ih => simp [listProd, evalMv_mul, ih]

theorem evalMv_sumFin {n m : Nat} (x : Fin n → R) (f : Fin m → MvPoly R n) :
    evalMv x (sumFin f) = sumFin (fun i => evalMv x (f i)) := by
  induction m with
  | zero => exact evalMv_zero x
  | succ m ih => simp [sumFin_succ, evalMv_add, ih]

theorem evalMv_prodFin {n m : Nat} (x : Fin n → R) (f : Fin m → MvPoly R n) :
    evalMv x (prodFin f) = prodFin (fun i => evalMv x (f i)) := by
  induction m with
  | zero => exact evalMv_one x
  | succ m ih => simp [prodFin_succ, evalMv_mul, ih]

theorem evalMv_monomialMv {n : Nat} (x : Fin n → R) (α : Fin n → Nat) (r : R) :
    evalMv x (monomialMv α r) = r * prodFin (fun i => (x i) ^ (α i)) := by
  induction n with
  | zero => simp [monomialMv, evalMv, prodFin_zero, CommRing.mul_one]
  | succ n ih =>
    show Poly.eval (x 0) (Poly.map (evalMv (finTail x)) (Poly.monomial (α 0) (monomialMv (finTail α) r))) = _
    rw [Poly.map_monomial (evalMv_zero (finTail x)), Poly.eval_monomial, ih, prodFin_succ]
    calc (r * prodFin (fun i => finTail x i ^ finTail α i)) * (x 0) ^ (α 0)
        = r * (prodFin (fun i => finTail x i ^ finTail α i) * (x 0) ^ (α 0)) := CommRing.mul_assoc _ _ _
      _ = r * ((x 0) ^ (α 0) * prodFin (fun i => finTail x i ^ finTail α i)) := by
            rw [CommRing.mul_comm (x 0 ^ α 0)]

/-! ## 2. Total Degree and Monomial Basis Expansion -/

def TotalDegLe {n : Nat} (d : Nat) (p : MvPoly R n) : Prop :=
  ∀ α : Fin n → Nat, coeffMv p α ≠ 0 → sumFinNat α ≤ d

theorem totalDegLe_zero {n : Nat} (d : Nat) : TotalDegLe d (0 : MvPoly R n) := by
  intro α h; exact absurd (coeffMv_zero α) h

theorem totalDegLe_mono {n : Nat} {d1 d2 : Nat} (hle : d1 ≤ d2) {p : MvPoly R n}
    (hp : TotalDegLe d1 p) : TotalDegLe d2 p :=
  fun α h => Nat.le_trans (hp α h) hle

theorem totalDegLe_add {n : Nat} {d : Nat} {p q : MvPoly R n}
    (hp : TotalDegLe d p) (hq : TotalDegLe d q) : TotalDegLe d (p + q) := by
  intro α h
  rw [coeffMv_add] at h
  if h1 : coeffMv p α = 0 then
    rw [h1, CommRing.zero_add] at h
    exact hq α h
  else
    exact hp α h1

theorem totalDegLe_neg {n : Nat} {d : Nat} {p : MvPoly R n} (hp : TotalDegLe d p) :
    TotalDegLe d (-p) := by
  intro α h
  rw [coeffMv_neg] at h
  apply hp α
  intro hz; rw [hz, CommRing.neg_zero] at h; exact h rfl

theorem totalDegLe_sub {n : Nat} {d : Nat} {p q : MvPoly R n}
    (hp : TotalDegLe d p) (hq : TotalDegLe d q) : TotalDegLe d (p - q) :=
  totalDegLe_add hp (totalDegLe_neg hq)

theorem totalDegLe_listSum {n : Nat} {d : Nat} {l : List β} {f : β → MvPoly R n}
    (h : ∀ x ∈ l, TotalDegLe d (f x)) : TotalDegLe d (listSum (l.map f)) := by
  induction l with
  | nil => exact totalDegLe_zero d
  | cons x xs ih =>
    exact totalDegLe_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem totalDegLe_sumFin {n m : Nat} {d : Nat} {f : Fin m → MvPoly R n}
    (h : ∀ i, TotalDegLe d (f i)) : TotalDegLe d (sumFin f) := by
  induction m with
  | zero => exact totalDegLe_zero d
  | succ m ih => exact totalDegLe_add (h 0) (ih (fun j => h j.succ))

theorem totalDegLe_constMv {n : Nat} (d : Nat) (r : R) : TotalDegLe d (constMv (n := n) r) := by
  intro α h
  rw [coeffMv_constMv] at h
  if h0 : sumFinNat α = 0 then omega
  else simp [h0] at h

theorem totalDegLe_one {n : Nat} (d : Nat) : TotalDegLe d (1 : MvPoly R n) := by
  rw [← constMv_one]; exact totalDegLe_constMv d 1

theorem totalDegLe_varMv {n : Nat} (i : Fin n) : TotalDegLe 1 (varMv (R := R) i) := by
  rw [varMv_eq_monomialMv]
  intro β hne
  rw [coeffMv_monomialMv] at hne
  if heq : (fun v => if v = i then 1 else 0) = β then
    rw [← heq, sumFinNat_ite_eq]; exact Nat.le_refl 1
  else simp [heq] at hne

theorem totalDegLe_succ_coeff {n : Nat} {d : Nat} {p : MvPoly R (n + 1)}
    (hp : TotalDegLe d p) (k : Nat) :
    (Poly.coeff p k ≠ 0 → k ≤ d) ∧ TotalDegLe (d - k) (Poly.coeff p k) := by
  constructor
  · intro hne
    if hle : k ≤ d then exact hle
    else
      exfalso
      apply hne
      apply ext
      intro β
      rw [coeffMv_zero]
      if hc : coeffMv (Poly.coeff p k) β = 0 then exact hc
      else
        have hdeg := hp (finCons k β) hc
        simp only [sumFinNat_succ, finCons_zero, finTail_finCons] at hdeg
        omega
  · intro β hne
    have hdeg := hp (finCons k β) hne
    simp only [sumFinNat_succ, finCons_zero, finTail_finCons] at hdeg
    omega

theorem totalDegLe_of_succ_coeff {n : Nat} {d : Nat} {p : MvPoly R (n + 1)}
    (h : ∀ k, (Poly.coeff p k ≠ 0 → k ≤ d) ∧ TotalDegLe (d - k) (Poly.coeff p k)) :
    TotalDegLe d p := by
  intro α hne
  have hc_ne : Poly.coeff p (α 0) ≠ 0 := by
    intro hz
    apply hne
    show coeffMv (Poly.coeff p (α 0)) (finTail α) = 0
    rw [hz, coeffMv_zero]
  have h1 := (h (α 0)).1 hc_ne
  have h2 := (h (α 0)).2 (finTail α) hne
  simp only [sumFinNat_succ]
  omega

theorem totalDegLe_mul {n : Nat} {d1 d2 : Nat} {p q : MvPoly R n}
    (hp : TotalDegLe d1 p) (hq : TotalDegLe d2 q) : TotalDegLe (d1 + d2) (p * q) := by
  induction n generalizing d1 d2 with
  | zero => intro α _; simp [sumFinNat_zero]
  | succ n ih =>
    apply totalDegLe_of_succ_coeff
    intro k
    have hterm : ∀ i ∈ List.range (k + 1),
        (Poly.coeff p i * Poly.coeff q (k - i) ≠ 0 → k ≤ d1 + d2) ∧
        TotalDegLe (d1 + d2 - k) (Poly.coeff p i * Poly.coeff q (k - i)) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
      have ⟨hp1, hp2⟩ := totalDegLe_succ_coeff hp i
      have ⟨hq1, hq2⟩ := totalDegLe_succ_coeff hq (k - i)
      if hpi : Poly.coeff p i = 0 then
        rw [hpi, CommRing.zero_mul]
        exact ⟨fun h => absurd rfl h, totalDegLe_zero _⟩
      else if hqi : Poly.coeff q (k - i) = 0 then
        rw [hqi, CommRing.mul_zero]
        exact ⟨fun h => absurd rfl h, totalDegLe_zero _⟩
      else
        have hi_le : i ≤ d1 := hp1 hpi
        have hki_le : k - i ≤ d2 := hq1 hqi
        have hmul := ih hp2 hq2
        have hsum_eq : (d1 - i) + (d2 - (k - i)) = d1 + d2 - k := by omega
        rw [hsum_eq] at hmul
        exact ⟨fun _ => by omega, hmul⟩
    constructor
    · intro hne
      if hk : k ≤ d1 + d2 then exact hk
      else
        exfalso
        apply hne
        rw [Poly.coeff_mul]
        apply listSum_zero_of_all
        intro i hi
        if hterm0 : Poly.coeff p i * Poly.coeff q (k - i) = 0 then exact hterm0
        else exact absurd ((hterm i hi).1 hterm0) hk
    · rw [Poly.coeff_mul]
      exact totalDegLe_listSum (fun i hi => (hterm i hi).2)

theorem totalDegLe_pow {n : Nat} {d : Nat} {p : MvPoly R n} (hp : TotalDegLe d p) (k : Nat) :
    TotalDegLe (k * d) (p ^ k) := by
  induction k with
  | zero =>
    rw [CommRing.npow_zero, Nat.zero_mul]
    exact totalDegLe_one 0
  | succ k ih =>
    rw [CommRing.npow_succ]
    have hmul := totalDegLe_mul ih hp
    have heq : k * d + d = (k + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
    rw [heq] at hmul
    exact hmul

theorem totalDegLe_prodFin {n m : Nat} (deg : Fin m → Nat) (f : Fin m → MvPoly R n)
    (h : ∀ j, TotalDegLe (deg j) (f j)) :
    TotalDegLe (sumFinNat deg) (prodFin f) := by
  induction m with
  | zero =>
    rw [sumFinNat_zero, prodFin_zero]
    exact totalDegLe_one 0
  | succ m ih =>
    rw [sumFinNat_succ, prodFin_succ]
    exact totalDegLe_mul (h 0) (ih (finTail deg) (finTail f) (fun j => h j.succ))

theorem totalDegLe_listProd {n : Nat} {l : List β} (deg : β → Nat) (f : β → MvPoly R n)
    (h : ∀ x ∈ l, TotalDegLe (deg x) (f x)) :
    TotalDegLe ((l.map deg).sum) (listProd (l.map f)) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, listProd_nil]
    exact totalDegLe_one 0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, listProd_cons]
    exact totalDegLe_mul (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

def multiIndices : (n d : Nat) → List (Fin n → Nat)
  | 0, _ => [Fin.elim0]
  | n + 1, d =>
    (List.range (d + 1)).flatMap (fun k => (multiIndices n (d - k)).map (finCons k))

theorem mem_multiIndices {n d : Nat} (α : Fin n → Nat) :
    α ∈ multiIndices n d ↔ sumFinNat α ≤ d := by
  induction n generalizing d with
  | zero =>
    have heq : α = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [multiIndices, heq]
  | succ n ih =>
    simp only [multiIndices, List.mem_flatMap, List.mem_range, List.mem_map, sumFinNat_succ]
    constructor
    · rintro ⟨k, hk, β, hβ, rfl⟩
      have hle := (ih β).mp hβ
      simp only [finCons_zero, finTail_finCons]
      omega
    · intro hle
      refine ⟨α 0, by omega, finTail α, ?_, finCons_eta α⟩
      exact (ih (finTail α)).mpr (by omega)

theorem list_nodup_flatMap {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨ha_notin, has⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.Mem.head _), ?_, ?_⟩
    · exact ih has (fun b hb => hf b (List.Mem.tail _ hb))
        (fun b hb c hc hne => hdisj b (List.Mem.tail _ hb) c (List.Mem.tail _ hc) hne)
    · intro x hx y hy hxy
      subst hxy
      obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
      have hab : a ≠ b := fun h => ha_notin (h ▸ hb)
      exact hdisj a (List.Mem.head _) b (List.Mem.tail _ hb) hab x hx hxb

theorem multiIndices_nodup (n d : Nat) : (multiIndices n d).Nodup := by
  induction n generalizing d with
  | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | succ n ih =>
    apply list_nodup_flatMap (nodup_range_cf _)
    · intro k _
      apply (ih (d - k)).map (finCons k)
      intro a b hne heq
      exact hne (congrArg finTail heq)
    · intro k1 _ k2 _ hne α h1 h2
      obtain ⟨β1, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨β2, _, heq⟩ := List.mem_map.mp h2
      have hk : k2 = k1 := congrArg (fun f => f 0) heq
      exact hne hk.symm

theorem eq_sum_monomials {n d : Nat} (p : MvPoly R n) (hp : TotalDegLe d p) :
    p = listSum ((multiIndices n d).map (fun α => monomialMv α (coeffMv p α))) := by
  apply ext; intro β
  rw [coeffMv_listSum]
  if hle : sumFinNat β ≤ d then
    have hmem : β ∈ multiIndices n d := (mem_multiIndices β).mpr hle
    rw [listSum_map_single (multiIndices_nodup n d) hmem]
    · simp [coeffMv_monomialMv]
    · intro α _ hne; simp [coeffMv_monomialMv, hne]
  else
    have hz : coeffMv p β = 0 := by
      if hc : coeffMv p β = 0 then exact hc
      else exact absurd (hp β hc) hle
    rw [hz]
    symm
    apply listSum_zero_of_all
    intro α hα
    have hαle : sumFinNat α ≤ d := (mem_multiIndices α).mp hα
    have hne : α ≠ β := fun h => hle (h ▸ hαle)
    simp [coeffMv_monomialMv, hne]

end Core

/-! ## 3. Finite Grid & Cube Enumeration -/

def gridFin {α : Type u} : {n : Nat} → (Fin n → List α) → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | _ + 1, S => (S 0).flatMap (fun a => (gridFin (finTail S)).map (finCons a))

theorem mem_gridFin {α : Type u} {n : Nat} {S : Fin n → List α} (x : Fin n → α) :
    x ∈ gridFin S ↔ ∀ i : Fin n, x i ∈ S i := by
  induction n with
  | zero =>
    have heq : x = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp only [gridFin, List.mem_singleton, heq, true_iff]
    intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [gridFin, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, y, hy, rfl⟩ i
      cases i using Fin.cases with
      | zero => exact ha
      | succ j => exact (ih y).mp hy j
    · intro hall
      refine ⟨x 0, hall 0, finTail x, ?_, finCons_eta x⟩
      exact (ih (finTail x)).mpr (fun j => hall j.succ)

theorem gridFin_nodup {α : Type u} {n : Nat} {S : Fin n → List α}
    (hnd : ∀ i : Fin n, (S i).Nodup) : (gridFin S).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | succ n ih =>
    apply list_nodup_flatMap (hnd 0)
    · intro a _
      apply (ih (fun j => hnd j.succ)).map (finCons a)
      intro x y hne heq
      exact hne (congrArg finTail heq)
    · intro a _ b _ hne x hx1 hx2
      obtain ⟨y1, _, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨y2, _, heq⟩ := List.mem_map.mp hx2
      have hab : b = a := congrArg (fun f => f 0) heq
      exact hne hab.symm

def cubeFin {α : Type u} (n : Nat) (S : List α) : List (Fin n → α) :=
  gridFin (fun _ => S)

theorem mem_cubeFin {α : Type u} {n : Nat} {S : List α} (x : Fin n → α) :
    x ∈ cubeFin n S ↔ ∀ i : Fin n, x i ∈ S :=
  mem_gridFin x

theorem cubeFin_nodup {α : Type u} (n : Nat) {S : List α} (hnd : S.Nodup) :
    (cubeFin n S).Nodup :=
  gridFin_nodup (fun _ => hnd)

/-- Product-of-sums factorization over `cubeFin n S` (core engine of Chevalley–Warning). -/
theorem listSum_cubeFin_prodFin {R : Type u} [CommRing R] {α : Type v}
    (n : Nat) (S : List α) (f : Fin n → α → R) :
    listSum ((cubeFin n S).map (fun x => prodFin (fun i => f i (x i)))) =
    prodFin (fun i => listSum (S.map (fun a => f i a))) := by
  induction n with
  | zero =>
    simp [cubeFin, gridFin, listSum, prodFin_zero, CommRing.add_zero]
  | succ n ih =>
    show listSum ((S.flatMap (fun a => (cubeFin n S).map (finCons a))).map
      (fun x => prodFin (fun i => f i (x i)))) = _
    rw [listSum_flatMap, prodFin_succ]
    have hinner : ∀ a ∈ S,
        listSum (((cubeFin n S).map (finCons a)).map (fun x => prodFin (fun i => f i (x i)))) =
        f 0 a * prodFin (fun j : Fin n => listSum (S.map (fun b => f j.succ b))) := by
      intro a _
      rw [List.map_map]
      have hcongr : (cubeFin n S).map ((fun x => prodFin (fun i => f i (x i))) ∘ finCons a) =
                    (cubeFin n S).map (fun y => f 0 a * prodFin (fun j : Fin n => f j.succ (y j))) := by
        apply List.map_congr_left
        intro y _
        simp only [Function.comp_apply, prodFin_succ, finCons_zero]
        rfl
      rw [hcongr, listSum_map_mul_left, ih (fun j => f j.succ)]
    rw [listSum_map_congr hinner, listSum_map_mul_right]

end MvPoly

end PolyExt
