-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import PolyMethod.UniPoly

/-!
# Multivariate Polynomials (Recursive `Poly (MvPoly R n)` Engine)

Inductive multivariate polynomials `MvPoly R 0 := R`, `MvPoly R (n+1) := Poly (MvPoly R n)`
with:
- Automatic `CommRing (MvPoly R n)` and `DecidableEq (MvPoly R n)` at all dimensions `n`.
- Exact multi-index coefficients, total degree predicates, homogeneous parts, and monomial basis
  enumeration `multiIndices n d` of cardinality `choose (n + d) n`.
- Characteristic-free multivariate Hasse derivatives `hasseMv α p` and composition/degree/homogeneity laws.
- Line restriction `restrictLine x v p : Poly R`, top-degree homogeneous evaluation, and
  Hasse-derivative Taylor expansion along lines (transferring multivariate multiplicity to univariate multiplicity).
-/

namespace PolyMethod

/-! ## 1. Recursive Definition of `MvPoly R n` -/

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

theorem coeffMv_sub {n : Nat} (p q : MvPoly R n) (α : Fin n → Nat) :
    coeffMv (p - q) α = coeffMv p α - coeffMv q α := by
  rw [CommRing.sub_eq_add_neg, coeffMv_add, coeffMv_neg]; rfl

theorem coeffMv_nsmul {n : Nat} (m : Nat) (p : MvPoly R n) (α : Fin n → Nat) :
    coeffMv (nsmul m p) α = nsmul m (coeffMv p α) := by
  induction m with
  | zero => simp [CommRing.nsmul_zero]
  | succ m ih => simp [CommRing.nsmul_succ, coeffMv_add, ih]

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

theorem monomialMv_zero {n : Nat} (α : Fin n → Nat) : monomialMv α (0 : R) = 0 := by
  apply ext; intro β; rw [coeffMv_monomialMv, coeffMv_zero]; split <;> rfl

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

theorem evalMv_nsmul {n : Nat} (x : Fin n → R) (m : Nat) (p : MvPoly R n) :
    evalMv x (nsmul m p) = nsmul m (evalMv x p) := by
  induction m with
  | zero => exact evalMv_zero x
  | succ m ih => simp [CommRing.nsmul_succ, evalMv_add, ih]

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

theorem evalMv_monomialMv {n : Nat} (x : Fin n → R) (α : Fin n → Nat) (r : R) :
    evalMv x (monomialMv α r) = r * prodFin (fun i => (x i) ^ (α i)) := by
  induction n with
  | zero =>
    simp [monomialMv, evalMv, prodFin_zero, CommRing.mul_one]
  | succ n ih =>
    show Poly.eval (x 0) (Poly.map (evalMv (finTail x)) (Poly.monomial (α 0) (monomialMv (finTail α) r))) = _
    rw [Poly.map_monomial (evalMv_zero (finTail x)), Poly.eval_monomial, ih, prodFin_succ]
    calc (r * prodFin (fun i => finTail x i ^ finTail α i)) * (x 0) ^ (α 0)
        = r * (prodFin (fun i => finTail x i ^ finTail α i) * (x 0) ^ (α 0)) := CommRing.mul_assoc _ _ _
      _ = r * ((x 0) ^ (α 0) * prodFin (fun i => finTail x i ^ finTail α i)) := by
            rw [CommRing.mul_comm (x 0 ^ α 0)]

/-! ## 2. Total Degree, Multi-Index Enumeration, and Homogeneous Parts -/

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

theorem totalDegLe_nsmul {n : Nat} {d : Nat} (m : Nat) {p : MvPoly R n} (hp : TotalDegLe d p) :
    TotalDegLe d (nsmul m p) := by
  induction m with
  | zero => exact totalDegLe_zero d
  | succ m ih => exact totalDegLe_add ih hp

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
  | succ m ih =>
    exact totalDegLe_add (h 0) (ih (fun j => h j.succ))

theorem totalDegLe_constMv {n : Nat} (d : Nat) (r : R) : TotalDegLe d (constMv (n := n) r) := by
  intro α h
  rw [coeffMv_constMv] at h
  if h0 : sumFinNat α = 0 then
    omega
  else
    simp [h0] at h

theorem totalDegLe_monomialMv {n : Nat} {d : Nat} (α : Fin n → Nat) (r : R)
    (h : sumFinNat α ≤ d) : TotalDegLe d (monomialMv α r) := by
  intro β hne
  rw [coeffMv_monomialMv] at hne
  if heq : α = β then
    rw [← heq]; exact h
  else
    simp [heq] at hne

theorem totalDegLe_varMv {n : Nat} (i : Fin n) : TotalDegLe 1 (varMv (R := R) i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      intro α hne
      show sumFinNat α ≤ 1
      have h1 : coeffMv (Poly.coeff (Poly.X : Poly (MvPoly R n)) (α 0)) (finTail α) ≠ 0 := hne
      rw [Poly.coeff_X] at h1
      if h0 : α 0 = 1 then
        simp only [h0, ↓reduceIte] at h1
        have h1' : coeffMv (constMv (n := n) (1 : R)) (finTail α) ≠ 0 := by
          rw [constMv_one]; exact h1
        rw [coeffMv_constMv] at h1'
        if ht : sumFinNat (finTail α) = 0 then
          simp only [sumFinNat_succ]; omega
        else
          simp [ht] at h1'
      else
        simp [h0] at h1
    | succ j =>
      intro α hne
      have h1 : coeffMv (Poly.coeff (Poly.C (varMv (R := R) j)) (α 0)) (finTail α) ≠ 0 := hne
      rw [Poly.coeff_C] at h1
      if h0 : α 0 = 0 then
        simp only [h0, ↓reduceIte] at h1
        have := ih j (finTail α) h1
        simp only [sumFinNat_succ]; omega
      else
        simp [h0] at h1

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
  | zero =>
    intro α _
    simp [sumFinNat_zero]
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
    rw [CommRing.npow_zero, Nat.zero_mul, ← constMv_one]
    exact totalDegLe_constMv 0 1
  | succ k ih =>
    rw [CommRing.npow_succ]
    have hmul := totalDegLe_mul ih hp
    have heq : k * d + d = (k + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
    rw [heq] at hmul
    exact hmul

theorem totalDegLe_listProd {n : Nat} {l : List β} (deg : β → Nat) (f : β → MvPoly R n)
    (h : ∀ x ∈ l, TotalDegLe (deg x) (f x)) :
    TotalDegLe ((l.map deg).sum) (listProd (l.map f)) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, listProd_nil]
    rw [← constMv_one]
    exact totalDegLe_constMv 0 1
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, listProd_cons]
    exact totalDegLe_mul (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem length_le_of_totalDegLe {n : Nat} {d : Nat} {p : MvPoly R (n + 1)}
    (hp : TotalDegLe d p) : p.coeffs.length ≤ d + 1 := by
  apply Poly.length_le_of_coeff_zero
  intro k hk
  if hne : Poly.coeff p k = 0 then exact hne
  else
    have hle := (totalDegLe_succ_coeff hp k).1 hne
    omega

/-- Enumeration of all multi-indices `α : Fin n → Nat` with `sumFinNat α ≤ d`. -/
def multiIndices : (n d : Nat) → List (Fin n → Nat)
  | 0, _ => [Fin.elim0]
  | n + 1, d =>
    (List.range (d + 1)).flatMap (fun k => (multiIndices n (d - k)).map (finCons k))

theorem multiIndices_length (n d : Nat) : (multiIndices n d).length = choose (n + d) n := by
  induction n generalizing d with
  | zero => simp [multiIndices]
  | succ n ih =>
    simp only [multiIndices, List.length_flatMap]
    have hcongr : (List.range (d + 1)).map (fun k => ((multiIndices n (d - k)).map (finCons k)).length) =
                  (List.range (d + 1)).map (fun k => choose (n + (d - k)) n) := by
      apply List.map_congr_left
      intro k _
      rw [List.length_map, ih (d - k)]
    rw [hcongr, nat_list_sum_range_choose n d]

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
    apply list_nodup_flatMap (range_nodup _)
    · intro k _
      apply (ih (d - k)).map (finCons k)
      intro a b hne heq
      exact hne (congrArg finTail heq)
    · intro k1 _ k2 _ hne α h1 h2
      obtain ⟨β1, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨β2, _, heq⟩ := List.mem_map.mp h2
      have hk : k2 = k1 := congrArg (fun f => f 0) heq
      exact hne hk.symm

/-- Every multivariate polynomial of total degree `≤ d` expands canonically in the monomial basis. -/
theorem eq_sum_monomials {n d : Nat} (p : MvPoly R n) (hp : TotalDegLe d p) :
    p = listSum ((multiIndices n d).map (fun α => monomialMv α (coeffMv p α))) := by
  apply ext; intro β
  rw [coeffMv_listSum]
  if hle : sumFinNat β ≤ d then
    have hmem : β ∈ multiIndices n d := (mem_multiIndices β).mpr hle
    rw [listSum_map_single (multiIndices_nodup n d) hmem]
    · simp [coeffMv_monomialMv]
    · intro α _ hne
      simp [coeffMv_monomialMv, hne]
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

/-- Exact total degree of a polynomial bounded by `d` (0 for the zero polynomial). -/
def exactDegBound {n : Nat} (d : Nat) (p : MvPoly R n) : Nat :=
  (multiIndices n d).foldl (fun acc α => if coeffMv p α ≠ 0 then max acc (sumFinNat α) else acc) 0

theorem exactDegBound_spec {n d : Nat} (p : MvPoly R n) (hp : TotalDegLe d p) (hne : p ≠ 0) :
    let dp := exactDegBound d p
    dp ≤ d ∧ TotalDegLe dp p ∧ ∃ α, sumFinNat α = dp ∧ coeffMv p α ≠ 0 := by
  have hfold : ∀ (l : List (Fin n → Nat)) (init : Nat),
      (∀ α ∈ l, coeffMv p α ≠ 0 → sumFinNat α ≤ d) →
      init ≤ d →
      (init = 0 ∨ ∃ α, sumFinNat α = init ∧ coeffMv p α ≠ 0) →
      let res := l.foldl (fun acc α => if coeffMv p α ≠ 0 then max acc (sumFinNat α) else acc) init
      res ≤ d ∧
      (∀ α ∈ l, coeffMv p α ≠ 0 → sumFinNat α ≤ res) ∧
      init ≤ res ∧
      (res = 0 ∧ (∀ α ∈ l, coeffMv p α = 0 ∨ sumFinNat α = 0) ∨
        ∃ α, sumFinNat α = res ∧ coeffMv p α ≠ 0) := by
    intro l
    induction l with
    | nil =>
      intro init _ hinit hinv
      refine ⟨hinit, (fun _ h _ => by cases h), Nat.le_refl _, ?_⟩
      rcases hinv with rfl | hex
      · left; exact ⟨rfl, fun _ h => by cases h⟩
      · right; exact hex
    | cons a as ih =>
      intro init hall hinit hinv
      simp only [List.foldl_cons]
      let init' := if coeffMv p a ≠ 0 then max init (sumFinNat a) else init
      have hinit'_le : init' ≤ d := by
        dsimp only [init']
        split
        · rename_i ha
          exact Nat.max_le.mpr ⟨hinit, hall a (List.Mem.head _) ha⟩
        · exact hinit
      have hinit'_ge : init ≤ init' := by
        dsimp only [init']
        split
        · exact Nat.le_max_left _ _
        · exact Nat.le_refl _
      have hinv' : init' = 0 ∨ ∃ α, sumFinNat α = init' ∧ coeffMv p α ≠ 0 := by
        dsimp only [init']
        split
        · rename_i ha
          if hcmp : init ≤ sumFinNat a then
            right; exact ⟨a, (Nat.max_eq_right hcmp).symm, ha⟩
          else
            have hge : sumFinNat a ≤ init := Nat.le_of_not_le hcmp
            rcases hinv with rfl | ⟨β, hβ1, hβ2⟩
            · right; exact ⟨a, by rw [Nat.max_eq_right (Nat.zero_le _)], ha⟩
            · right; exact ⟨β, by rw [Nat.max_eq_left hge]; exact hβ1, hβ2⟩
        · exact hinv
      have ⟨h1, h2, h3, h4⟩ := ih init' (fun b hb => hall b (List.Mem.tail _ hb)) hinit'_le hinv'
      refine ⟨h1, ?_, Nat.le_trans hinit'_ge h3, ?_⟩
      · intro b hb hbn
        cases hb with
        | head =>
          have hle_i : sumFinNat a ≤ init' := by
            dsimp only [init']
            split
            · exact Nat.le_max_right _ _
            · exact absurd hbn (by assumption)
          exact Nat.le_trans hle_i h3
        | tail _ hmem => exact h2 b hmem hbn
      · rcases h4 with ⟨hr0, hall0⟩ | hex
        · left
          refine ⟨hr0, ?_⟩
          intro b hb
          cases hb with
          | head =>
            if hba : coeffMv p a = 0 then exact Or.inl hba
            else
              have hle_i : sumFinNat a ≤ init' := by
                dsimp only [init']
                split
                · exact Nat.le_max_right _ _
                · exact absurd hba (by assumption)
              have hle0 : sumFinNat a ≤ 0 := by rw [← hr0]; exact Nat.le_trans hle_i h3
              exact Or.inr (Nat.eq_zero_of_le_zero hle0)
          | tail _ hmem => exact hall0 b hmem
        · right; exact hex
  have ⟨h1, h2, _, h4⟩ := hfold (multiIndices n d) 0 (fun α _ hc => hp α hc) (Nat.zero_le d) (Or.inl rfl)
  refine ⟨h1, ?_, ?_⟩
  · intro α hc
    exact h2 α ((mem_multiIndices α).mpr (hp α hc)) hc
  · rcases h4 with ⟨hr0, hall0⟩ | hex
    · have hex0 : ∃ α ∈ multiIndices n d, coeffMv p α ≠ 0 := by
        apply exists_of_not_forall_mem
        intro hallz
        apply hne
        apply ext; intro β
        rw [coeffMv_zero]
        if hc : coeffMv p β = 0 then exact hc
        else exact absurd (hallz β ((mem_multiIndices β).mpr (hp β hc))) hc
      obtain ⟨α, hαm, hαne⟩ := hex0
      rcases hall0 α hαm with hz | hs0
      · exact absurd hz hαne
      · exact ⟨α, by unfold exactDegBound; rw [hr0, hs0], hαne⟩
    · exact hex

/-- Homogeneous component of degree `d`. -/
def homogPart : (d : Nat) → {n : Nat} → MvPoly R n → MvPoly R n
  | d, 0, p => if d = 0 then p else 0
  | d, _ + 1, p =>
    listSum ((List.range (d + 1)).map (fun k => Poly.monomial k (homogPart (d - k) (Poly.coeff p k))))

theorem coeffMv_homogPart {n : Nat} (d : Nat) (p : MvPoly R n) (α : Fin n → Nat) :
    coeffMv (homogPart d p) α = if sumFinNat α = d then coeffMv p α else 0 := by
  induction n generalizing d with
  | zero =>
    simp only [homogPart, coeffMv, sumFinNat_zero]
    if h0 : d = 0 then
      simp [h0]
    else
      have hne : 0 ≠ d := Ne.symm h0
      simp [h0, hne]
  | succ n ih =>
    show coeffMv (Poly.coeff (listSum ((List.range (d + 1)).map
      (fun k => Poly.monomial k (homogPart (d - k) (Poly.coeff p k))))) (α 0)) (finTail α) = _
    rw [Poly.coeff_listSum, coeffMv_listSum]
    if hle : α 0 ≤ d then
      have hmem : α 0 ∈ List.range (d + 1) := List.mem_range.mpr (by omega)
      rw [listSum_map_single (range_nodup _) hmem]
      · simp only [Poly.coeff_monomial, ↓reduceIte]
        rw [ih (d - α 0) (Poly.coeff p (α 0)) (finTail α)]
        if heq : sumFinNat (finTail α) = d - α 0 then
          have hfull : sumFinNat α = d := by rw [sumFinNat_succ]; omega
          simp only [heq, hfull, ↓reduceIte]
          rfl
        else
          have hne : sumFinNat α ≠ d := by rw [sumFinNat_succ]; omega
          simp only [heq, hne, ↓reduceIte]
      · intro k _ hne
        simp [Poly.coeff_monomial, Ne.symm hne]
    else
      have hne : sumFinNat α ≠ d := by rw [sumFinNat_succ]; omega
      simp only [hne, ↓reduceIte]
      apply listSum_zero_of_all
      intro k hk
      have hlt : k < d + 1 := List.mem_range.mp hk
      have hnek : α 0 ≠ k := by omega
      simp [Poly.coeff_monomial, hnek]

theorem totalDegLe_homogPart {n : Nat} (d : Nat) (p : MvPoly R n) :
    TotalDegLe d (homogPart d p) := by
  intro α h
  rw [coeffMv_homogPart] at h
  if heq : sumFinNat α = d then omega
  else simp [heq] at h

theorem evalMv_homogPart_zero {n : Nat} {d : Nat} (hd : 1 ≤ d) (p : MvPoly R n) :
    evalMv (fun _ => 0) (homogPart d p) = 0 := by
  rw [eq_sum_monomials (homogPart d p) (totalDegLe_homogPart d p), evalMv_listSum]
  apply listSum_zero_of_all
  intro α _
  rw [evalMv_monomialMv, coeffMv_homogPart]
  if heq : sumFinNat α = d then
    simp only [heq, ↓reduceIte]
    have hex : ∃ i : Fin n, α i ≠ 0 := by
      have hnot : ¬ ∀ i, α i = 0 := by
        intro hall
        have := (sumFinNat_eq_zero_iff α).mpr hall
        omega
      have hnotL : ¬ ∀ i ∈ finList n, α i = 0 := fun h => hnot (fun i => h i (mem_finList i))
      obtain ⟨i, _, hi⟩ := exists_of_not_forall_mem hnotL
      exact ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    have hpz : prodFin (fun j : Fin n => (0 : R) ^ (α j)) = 0 :=
      prodFin_eq_zero_of_exists i (CommRing.zero_npow hi)
    rw [hpz, CommRing.mul_zero]
  else
    simp [heq, CommRing.zero_mul]

/-! ## 3. Characteristic-Free Multivariate Hasse Derivatives -/

def hasseMv : {n : Nat} → (Fin n → Nat) → MvPoly R n → MvPoly R n
  | 0, _, p => p
  | _ + 1, α, p => Poly.map (hasseMv (finTail α)) (Poly.hasseDeriv (α 0) p)

theorem hasseMv_zero_poly {n : Nat} (α : Fin n → Nat) : hasseMv α (0 : MvPoly R n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Poly.map (hasseMv (finTail α)) (Poly.hasseDeriv (α 0) (0 : Poly (MvPoly R n))) = 0
    rw [Poly.hasseDeriv_zero_poly, Poly.map_zero (ih (finTail α))]

theorem hasseMv_add {n : Nat} (α : Fin n → Nat) (p q : MvPoly R n) :
    hasseMv α (p + q) = hasseMv α p + hasseMv α q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Poly.map (hasseMv (finTail α)) (Poly.hasseDeriv (α 0) (p + q)) = _
    rw [Poly.hasseDeriv_add, Poly.map_add (hasseMv_zero_poly (finTail α)) (ih (finTail α))]
    rfl

theorem hasseMv_listSum {n : Nat} (α : Fin n → Nat) {l : List β} (f : β → MvPoly R n) :
    hasseMv α (listSum (l.map f)) = listSum (l.map (fun x => hasseMv α (f x))) := by
  induction l with
  | nil => exact hasseMv_zero_poly α
  | cons x xs ih => simp [listSum, hasseMv_add, ih]

/-- **Closed-form Hasse Derivative Coefficient Law** (characteristic-free!). -/
theorem coeffMv_hasseMv {n : Nat} (α : Fin n → Nat) (p : MvPoly R n) (β : Fin n → Nat) :
    coeffMv (hasseMv α p) β =
    nsmul (prodFinNat (fun i => choose (β i + α i) (α i))) (coeffMv p (fun i => β i + α i)) := by
  induction n with
  | zero =>
    simp only [hasseMv, coeffMv, prodFinNat_zero, CommRing.nsmul_one]
  | succ n ih =>
    show coeffMv (Poly.coeff (Poly.map (hasseMv (finTail α)) (Poly.hasseDeriv (α 0) p)) (β 0)) (finTail β) = _
    rw [Poly.coeff_map (hasseMv_zero_poly (finTail α)), Poly.coeff_hasseDeriv]
    rw [ih (finTail α) (nsmul (choose (β 0 + α 0) (α 0)) (Poly.coeff p (β 0 + α 0))) (finTail β)]
    rw [coeffMv_nsmul, ← CommRing.nsmul_mul, Nat.mul_comm]
    simp only [prodFinNat_succ]
    rfl

theorem hasseMv_zero_idx {n : Nat} (p : MvPoly R n) : hasseMv (fun _ => 0) p = p := by
  apply ext; intro β
  rw [coeffMv_hasseMv]
  have hp1 : prodFinNat (fun i : Fin n => choose (β i + 0) 0) = 1 := by
    clear p
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [prodFinNat_succ, choose_zero_right, Nat.one_mul]
      exact ih (finTail β)
  rw [hp1, CommRing.nsmul_one]
  rfl

/-- **Hasse Derivative Composition Law (Characteristic-Free):**
`D^(α) (D^(β) P) = (∏_i choose (α_i + β_i) α_i) • D^(α + β) P`. -/
theorem hasseMv_comp {n : Nat} (α β : Fin n → Nat) (p : MvPoly R n) :
    hasseMv α (hasseMv β p) =
    nsmul (prodFinNat (fun i => choose (α i + β i) (α i))) (hasseMv (fun i => α i + β i) p) := by
  apply ext; intro γ
  rw [coeffMv_hasseMv, coeffMv_hasseMv, coeffMv_nsmul, coeffMv_hasseMv]
  rw [← CommRing.nsmul_mul, ← CommRing.nsmul_mul]
  have hprod : prodFinNat (fun i => choose (γ i + α i) (α i)) *
               prodFinNat (fun i => choose (γ i + α i + β i) (β i)) =
               prodFinNat (fun i => choose (α i + β i) (α i)) *
               prodFinNat (fun i => choose (γ i + (α i + β i)) (α i + β i)) := by
    rw [← prodFinNat_mul, ← prodFinNat_mul]
    congr 1; funext i
    have hadd : γ i + (α i + β i) = γ i + α i + β i := by omega
    rw [hadd, choose_mul_choose (γ i) (α i) (β i)]
  have hidx : (fun i => γ i + α i + β i) = (fun i => γ i + (α i + β i)) := by
    funext i; omega
  rw [hidx, hprod]

theorem totalDegLe_hasseMv {n d : Nat} (α : Fin n → Nat) {p : MvPoly R n}
    (hp : TotalDegLe d p) : TotalDegLe (d - sumFinNat α) (hasseMv α p) := by
  intro β hne
  rw [coeffMv_hasseMv] at hne
  have hc_ne : coeffMv p (fun i => β i + α i) ≠ 0 := by
    intro hz; rw [hz, CommRing.nsmul_zero_right] at hne; exact hne rfl
  have hdeg := hp (fun i => β i + α i) hc_ne
  rw [sumFinNat_add] at hdeg
  omega

theorem homogPart_hasseMv {n d : Nat} (α : Fin n → Nat) (hα : sumFinNat α ≤ d) (p : MvPoly R n) :
    homogPart (d - sumFinNat α) (hasseMv α p) = hasseMv α (homogPart d p) := by
  apply ext; intro β
  rw [coeffMv_homogPart, coeffMv_hasseMv, coeffMv_hasseMv, coeffMv_homogPart, sumFinNat_add]
  if h : sumFinNat β = d - sumFinNat α then
    simp only [h, ↓reduceIte]
    split
    · rfl
    · omega
  else
    simp only [h, ↓reduceIte]
    split
    · omega
    · rw [CommRing.nsmul_zero_right]

theorem hasseMv_top_eq_const {n d : Nat} {p : MvPoly R n} (hp : TotalDegLe d p)
    {α : Fin n → Nat} (hα : sumFinNat α = d) :
    hasseMv α p = constMv (coeffMv p α) := by
  apply ext; intro β
  rw [coeffMv_hasseMv, coeffMv_constMv]
  if h0 : sumFinNat β = 0 then
    have hβ0 : ∀ i, β i = 0 := (sumFinNat_eq_zero_iff β).mp h0
    have hprod1 : prodFinNat (fun i => choose (β i + α i) (α i)) = 1 := by
      have hfun : (fun i => choose (β i + α i) (α i)) = (fun _ => 1) := by
        funext i; rw [hβ0 i, Nat.zero_add, choose_self]
      rw [hfun]
      clear h0 hβ0 hfun hα hp p α β
      induction n with
      | zero => rfl
      | succ n ih => simp [prodFinNat_succ, ih]
    have hadd : (fun i => β i + α i) = α := by
      funext i; rw [hβ0 i, Nat.zero_add]
    simp only [h0, ↓reduceIte, hprod1, hadd, CommRing.nsmul_one]
  else
    simp only [h0, ↓reduceIte]
    have hgt : d < sumFinNat (fun i => β i + α i) := by
      rw [sumFinNat_add]; omega
    have hz : coeffMv p (fun i => β i + α i) = 0 := by
      if hc : coeffMv p (fun i => β i + α i) = 0 then exact hc
      else have := hp _ hc; omega
    rw [hz, CommRing.nsmul_zero_right]

/-- Multivariate multiplicity vanishing predicate: all Hasse derivatives of order `< m` vanish at `a`. -/
def VanishesMultMv {n : Nat} (p : MvPoly R n) (a : Fin n → R) (m : Nat) : Prop :=
  ∀ α : Fin n → Nat, sumFinNat α < m → evalMv a (hasseMv α p) = 0

theorem vanishesMultMv_hasseMv {n : Nat} {p : MvPoly R n} {a : Fin n → R} {m : Nat}
    (hp : VanishesMultMv p a m) (β : Fin n → Nat) :
    VanishesMultMv (hasseMv β p) a (m - sumFinNat β) := by
  intro α hα
  rw [hasseMv_comp, evalMv_nsmul]
  have hlt : sumFinNat (fun i => α i + β i) < m := by
    rw [sumFinNat_add]; omega
  rw [hp (fun i => α i + β i) hlt, CommRing.nsmul_zero_right]

theorem vanishesMultMv_zero {n : Nat} (p : MvPoly R n) (a : Fin n → R) :
    VanishesMultMv p a 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-! ## 4. Line Restriction and Multiplicity Transfer -/

/-- Horner evaluation of a polynomial-over-polynomials `P : Poly (Poly R)` at `q : Poly R`. -/
abbrev evalPolyPoly (q : Poly R) (P : Poly (Poly R)) : Poly R :=
  Poly.eval q P

theorem evalPolyPoly_zero (q : Poly R) : evalPolyPoly q 0 = 0 := Poly.eval_zero q
theorem evalPolyPoly_one (q : Poly R) : evalPolyPoly q 1 = 1 := Poly.eval_one q
theorem evalPolyPoly_C (q c : Poly R) : evalPolyPoly q (Poly.C c) = c := Poly.eval_C q c
theorem evalPolyPoly_X (q : Poly R) : evalPolyPoly q Poly.X = q := Poly.eval_X q
theorem evalPolyPoly_add (q : Poly R) (P Q : Poly (Poly R)) :
    evalPolyPoly q (P + Q) = evalPolyPoly q P + evalPolyPoly q Q := Poly.eval_add q P Q
theorem evalPolyPoly_mul (q : Poly R) (P Q : Poly (Poly R)) :
    evalPolyPoly q (P * Q) = evalPolyPoly q P * evalPolyPoly q Q := Poly.eval_mul q P Q

theorem eval_evalPolyPoly (t : R) (q : Poly R) (P : Poly (Poly R)) :
    Poly.eval t (evalPolyPoly q P) = Poly.eval (Poly.eval t q) (Poly.map (Poly.eval t) P) :=
  (Poly.eval_map (Poly.eval_zero t) (Poly.eval_add t) (Poly.eval_mul t) q P).symm

theorem compShift_evalPolyPoly (a : R) (q : Poly R) (P : Poly (Poly R)) :
    Poly.compShift (evalPolyPoly q P) a =
    evalPolyPoly (Poly.compShift q a) (Poly.map (fun r => Poly.compShift r a) P) :=
  (Poly.eval_map (f := fun r => Poly.compShift r a) (Poly.compShift_zero a)
    (fun p1 p2 => Poly.compShift_add p1 p2 a)
    (fun p1 p2 => Poly.compShift_mul p1 p2 a) q P).symm

/-- Restrict `p : MvPoly R n` to the affine line `t ↦ x + t • v`, producing a univariate polynomial in `t`. -/
def restrictLine : {n : Nat} → (x v : Fin n → R) → MvPoly R n → Poly R
  | 0, _, _, c => Poly.C c
  | _ + 1, x, v, p =>
    evalPolyPoly (Poly.C (x 0) + Poly.C (v 0) * Poly.X)
      (Poly.map (restrictLine (finTail x) (finTail v)) p)

theorem restrictLine_zero {n : Nat} (x v : Fin n → R) :
    restrictLine x v (0 : MvPoly R n) = 0 := by
  induction n with
  | zero => exact Poly.C_zero
  | succ n ih =>
    show evalPolyPoly _ (Poly.map (restrictLine (finTail x) (finTail v)) 0) = 0
    rw [Poly.map_zero (ih (finTail x) (finTail v)), evalPolyPoly_zero]

theorem restrictLine_add {n : Nat} (x v : Fin n → R) (p q : MvPoly R n) :
    restrictLine x v (p + q) = restrictLine x v p + restrictLine x v q := by
  induction n with
  | zero => exact Poly.C_add p q
  | succ n ih =>
    show evalPolyPoly _ (Poly.map (restrictLine (finTail x) (finTail v)) (p + q)) = _
    rw [Poly.map_add (restrictLine_zero (finTail x) (finTail v)) (ih (finTail x) (finTail v)),
        evalPolyPoly_add]
    rfl

theorem restrictLine_mul {n : Nat} (x v : Fin n → R) (p q : MvPoly R n) :
    restrictLine x v (p * q) = restrictLine x v p * restrictLine x v q := by
  induction n with
  | zero => exact Poly.C_mul p q
  | succ n ih =>
    show evalPolyPoly _ (Poly.map (restrictLine (finTail x) (finTail v)) (p * q)) = _
    rw [Poly.map_mul (restrictLine_zero (finTail x) (finTail v))
          (restrictLine_add (finTail x) (finTail v)) (ih (finTail x) (finTail v)),
        evalPolyPoly_mul]
    rfl

theorem restrictLine_listSum {n : Nat} (x v : Fin n → R) {l : List β} (f : β → MvPoly R n) :
    restrictLine x v (listSum (l.map f)) = listSum (l.map (fun a => restrictLine x v (f a))) := by
  induction l with
  | nil => exact restrictLine_zero x v
  | cons a as ih => simp [listSum, restrictLine_add, ih]

theorem restrictLine_monomialMv {n : Nat} (x v : Fin n → R) (α : Fin n → Nat) (r : R) :
    restrictLine x v (monomialMv α r) =
    Poly.C r * prodFin (fun i => (Poly.C (x i) + Poly.C (v i) * Poly.X) ^ (α i)) := by
  induction n with
  | zero =>
    simp [monomialMv, restrictLine, prodFin_zero, CommRing.mul_one]
  | succ n ih =>
    show evalPolyPoly (Poly.C (x 0) + Poly.C (v 0) * Poly.X)
      (Poly.map (restrictLine (finTail x) (finTail v)) (Poly.monomial (α 0) (monomialMv (finTail α) r))) = _
    rw [Poly.map_monomial (restrictLine_zero (finTail x) (finTail v))]
    change Poly.eval (Poly.C (x 0) + Poly.C (v 0) * Poly.X)
      (Poly.monomial (α 0) (restrictLine (finTail x) (finTail v) (monomialMv (finTail α) r))) = _
    rw [Poly.eval_monomial, ih, prodFin_succ]
    calc (Poly.C r * prodFin (fun i => (Poly.C (finTail x i) + Poly.C (finTail v i) * Poly.X) ^ finTail α i)) *
          (Poly.C (x 0) + Poly.C (v 0) * Poly.X) ^ (α 0)
        = Poly.C r * (prodFin (fun i => (Poly.C (finTail x i) + Poly.C (finTail v i) * Poly.X) ^ finTail α i) *
          (Poly.C (x 0) + Poly.C (v 0) * Poly.X) ^ (α 0)) := CommRing.mul_assoc _ _ _
      _ = Poly.C r * ((Poly.C (x 0) + Poly.C (v 0) * Poly.X) ^ (α 0) *
          prodFin (fun i => (Poly.C (finTail x i) + Poly.C (finTail v i) * Poly.X) ^ finTail α i)) := by
            rw [CommRing.mul_comm ((Poly.C (x 0) + Poly.C (v 0) * Poly.X) ^ (α 0))]

theorem eval_restrictLine {n : Nat} (x v : Fin n → R) (p : MvPoly R n) (t : R) :
    Poly.eval t (restrictLine x v p) = evalMv (fun i => x i + t * v i) p := by
  induction n with
  | zero =>
    simp [restrictLine, evalMv]
  | succ n ih =>
    show Poly.eval t (evalPolyPoly (Poly.C (x 0) + Poly.C (v 0) * Poly.X)
      (Poly.map (restrictLine (finTail x) (finTail v)) p)) = _
    rw [eval_evalPolyPoly]
    have hlin : Poly.eval t (Poly.C (x 0) + Poly.C (v 0) * Poly.X) = x 0 + t * v 0 := by
      rw [Poly.eval_add, Poly.eval_C, Poly.eval_mul, Poly.eval_C, Poly.eval_X, CommRing.mul_comm]
    rw [hlin]
    show Poly.eval (x 0 + t * v 0) _ =
         Poly.eval (x 0 + t * v 0) (Poly.map (evalMv (fun i => x i.succ + t * v i.succ)) p)
    congr 1
    apply Poly.ext; intro k
    rw [Poly.coeff_map (Poly.eval_zero t), Poly.coeff_map (restrictLine_zero (finTail x) (finTail v)),
        Poly.coeff_map (evalMv_zero _)]
    exact ih (finTail x) (finTail v) (Poly.coeff p k)

theorem compShift_restrictLine {n : Nat} (x v : Fin n → R) (p : MvPoly R n) (t0 : R) :
    Poly.compShift (restrictLine x v p) t0 = restrictLine (fun i => x i + t0 * v i) v p := by
  induction n with
  | zero =>
    simp [restrictLine, Poly.compShift_C]
  | succ n ih =>
    show Poly.compShift (evalPolyPoly (Poly.C (x 0) + Poly.C (v 0) * Poly.X)
      (Poly.map (restrictLine (finTail x) (finTail v)) p)) t0 = _
    rw [compShift_evalPolyPoly]
    have hlin : Poly.compShift (Poly.C (x 0) + Poly.C (v 0) * Poly.X) t0 =
                Poly.C (x 0 + t0 * v 0) + Poly.C (v 0) * Poly.X := by
      rw [Poly.compShift_add, Poly.compShift_C, Poly.compShift_mul, Poly.compShift_C, Poly.compShift_X]
      rw [CommRing.left_distrib, ← Poly.C_mul, CommRing.mul_comm (v 0) t0]
      rw [CommRing.add_comm (Poly.C (v 0) * Poly.X), ← CommRing.add_assoc, ← Poly.C_add]
    rw [hlin]
    show evalPolyPoly (Poly.C (x 0 + t0 * v 0) + Poly.C (v 0) * Poly.X) _ =
         evalPolyPoly (Poly.C (x 0 + t0 * v 0) + Poly.C (v 0) * Poly.X)
           (Poly.map (restrictLine (fun i => x i.succ + t0 * v i.succ) (finTail v)) p)
    congr 1
    apply Poly.ext; intro k
    rw [Poly.coeff_map (Poly.compShift_zero t0), Poly.coeff_map (restrictLine_zero (finTail x) (finTail v)),
        Poly.coeff_map (restrictLine_zero _ _)]
    exact ih (finTail x) (finTail v) (Poly.coeff p k)

/-- Binomial expansion of `(C a + C b * X)^m` at degree `k`. -/
theorem coeff_lin_pow (a b : R) (m k : Nat) :
    ((Poly.C a + Poly.C b * Poly.X) ^ m).coeff k =
    if k ≤ m then nsmul (choose m k) (a ^ (m - k) * b ^ k) else 0 := by
  induction m generalizing k with
  | zero =>
    rw [CommRing.npow_zero, Poly.coeff_one]
    cases k with
    | zero => simp [choose_zero_right, CommRing.npow_zero, CommRing.mul_one, CommRing.nsmul_one]
    | succ k => simp
  | succ m ih =>
    rw [CommRing.npow_succ, CommRing.left_distrib]
    rw [Poly.coeff_add]
    have h1 : (((Poly.C a + Poly.C b * Poly.X) ^ m) * Poly.C a).coeff k =
              a * ((Poly.C a + Poly.C b * Poly.X) ^ m).coeff k := by
      rw [CommRing.mul_comm, Poly.C_mul_eq_smul, Poly.coeff_smul]
    have h2 : (((Poly.C a + Poly.C b * Poly.X) ^ m) * (Poly.C b * Poly.X)).coeff k =
              if k = 0 then 0 else b * ((Poly.C a + Poly.C b * Poly.X) ^ m).coeff (k - 1) := by
      have heq : ((Poly.C a + Poly.C b * Poly.X) ^ m) * (Poly.C b * Poly.X) =
                 Poly.smul b (((Poly.C a + Poly.C b * Poly.X) ^ m) * Poly.X) := by
        rw [← Poly.C_mul_eq_smul]
        calc ((Poly.C a + Poly.C b * Poly.X) ^ m) * (Poly.C b * Poly.X)
            = (((Poly.C a + Poly.C b * Poly.X) ^ m) * Poly.C b) * Poly.X := (CommRing.mul_assoc _ _ _).symm
          _ = (Poly.C b * ((Poly.C a + Poly.C b * Poly.X) ^ m)) * Poly.X := by
                rw [CommRing.mul_comm ((Poly.C a + Poly.C b * Poly.X) ^ m) (Poly.C b)]
          _ = Poly.C b * (((Poly.C a + Poly.C b * Poly.X) ^ m) * Poly.X) := CommRing.mul_assoc _ _ _
      rw [heq, Poly.coeff_smul, Poly.coeff_mul_X]
      split
      · rw [CommRing.mul_zero]
      · rfl
    rw [h1, h2, ih k]
    cases k with
    | zero =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, choose_zero_right, CommRing.npow_zero,
                 CommRing.mul_one, CommRing.nsmul_one, CommRing.add_zero, CommRing.npow_succ,
                 CommRing.mul_comm]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih k]
      if hkm : k + 1 ≤ m then
        have hkm' : k ≤ m := by omega
        have hkm1 : k + 1 ≤ m + 1 := by omega
        simp only [hkm, hkm', hkm1, ↓reduceIte, choose_succ_succ, CommRing.nsmul_add]
        have hsub1 : m + 1 - (k + 1) = m - k := by omega
        have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
        rw [hsub1]
        have t1 : a * nsmul (choose m (k + 1)) (a ^ (m - (k + 1)) * b ^ (k + 1)) =
                  nsmul (choose m (k + 1)) (a ^ (m - k) * b ^ (k + 1)) := by
          rw [CommRing.nsmul_mul_right, hsub2, CommRing.npow_succ]
          congr 1
          calc a * (a ^ (m - (k + 1)) * b ^ (k + 1))
              = (a * a ^ (m - (k + 1))) * b ^ (k + 1) := (CommRing.mul_assoc _ _ _).symm
            _ = (a ^ (m - (k + 1)) * a) * b ^ (k + 1) := by rw [CommRing.mul_comm a]
        have t2 : b * nsmul (choose m k) (a ^ (m - k) * b ^ k) =
                  nsmul (choose m k) (a ^ (m - k) * b ^ (k + 1)) := by
          rw [CommRing.nsmul_mul_right, CommRing.npow_succ]
          congr 1
          calc b * (a ^ (m - k) * b ^ k)
              = (a ^ (m - k) * b ^ k) * b := CommRing.mul_comm _ _
            _ = a ^ (m - k) * (b ^ k * b) := CommRing.mul_assoc _ _ _
        rw [t1, t2, CommRing.add_comm]
      else if hkeq : k = m then
        subst hkeq
        simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, choose_self, CommRing.npow_zero,
                   CommRing.one_mul, CommRing.nsmul_one]
        have hnot : ¬ (k + 1 ≤ k) := by omega
        simp only [hnot, ↓reduceIte, CommRing.mul_zero, CommRing.zero_add, CommRing.npow_succ,
                   CommRing.mul_comm]
      else
        have hnot1 : ¬ (k + 1 ≤ m) := by omega
        have hnot2 : ¬ (k ≤ m) := by omega
        have hnot3 : ¬ (k + 1 ≤ m + 1) := by omega
        simp [hnot1, hnot2, hnot3, CommRing.mul_zero, CommRing.add_zero]

/-- **Multivariate Taylor Expansion Along a Line (Characteristic-Free):**
The `X^k`-coefficient of `p(a + X • v)` is `∑_{|α| = k} (D^(α) p)(a) * v^α`. -/
theorem coeff_restrictLine_eq_hasse_sum {n : Nat} (a v : Fin n → R) (p : MvPoly R n) (k : Nat) :
    (restrictLine a v p).coeff k =
    listSum ((multiIndices n k).map (fun α =>
      if sumFinNat α = k then evalMv a (hasseMv α p) * prodFin (fun i => (v i) ^ (α i)) else 0)) := by
  induction n generalizing k with
  | zero =>
    simp only [restrictLine, multiIndices, List.map_singleton, listSum_cons,
               listSum_nil, CommRing.add_zero, sumFinNat_zero, hasseMv, evalMv, prodFin_zero,
               CommRing.mul_one]
    rw [Poly.coeff_C]
    if hk : k = 0 then
      simp [hk]
    else
      have hne : 0 ≠ k := Ne.symm hk
      simp only [hk, hne, ↓reduceIte]
  | succ n ih =>
    -- Expand `p` as a sum of `Poly.monomial m (p.coeff m)`, then prove on each `monomial m q`!
    have hmon : ∀ (m : Nat) (q : MvPoly R n) (k : Nat),
        (restrictLine a v (Poly.monomial m q)).coeff k =
        listSum ((multiIndices (n + 1) k).map (fun α =>
          if sumFinNat α = k then
            evalMv a (hasseMv α (Poly.monomial m q)) * prodFin (fun i => (v i) ^ (α i))
          else 0)) := by
      intro m q k
      have hLHS : restrictLine a v (Poly.monomial m q) =
                  (Poly.C (a 0) + Poly.C (v 0) * Poly.X) ^ m * restrictLine (finTail a) (finTail v) q := by
        show evalPolyPoly (Poly.C (a 0) + Poly.C (v 0) * Poly.X)
          (Poly.map (restrictLine (finTail a) (finTail v)) (Poly.monomial m q)) = _
        rw [Poly.map_monomial (restrictLine_zero (finTail a) (finTail v))]
        rw [evalPolyPoly, Poly.eval_monomial, CommRing.mul_comm]
      rw [hLHS, Poly.coeff_mul]
      simp only [multiIndices]
      rw [listSum_flatMap]
      apply listSum_map_congr
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
      rw [coeff_lin_pow, ih (finTail a) (finTail v) q (k - j)]
      rw [List.map_map, ← listSum_map_mul_left]
      apply listSum_map_congr
      intro β hβ
      have hβle : sumFinNat β ≤ k - j := (mem_multiIndices β).mp hβ
      simp only [Function.comp_apply, sumFinNat_succ, finCons_zero, finTail_finCons, prodFin_succ]
      if hsum : sumFinNat β = k - j then
        have hfull : j + sumFinNat β = k := by omega
        simp only [hsum, ↓reduceIte]
        have hfull' : j + (k - j) = k := by omega
        simp only [hfull', ↓reduceIte]
        -- Compare LHS and RHS for `hasseMv (finCons j β) (Poly.monomial m q)`!
        have hhasse_ev : evalMv a (hasseMv (finCons j β) (Poly.monomial m q)) =
            if j ≤ m then
              nsmul (choose m j) ((a 0) ^ (m - j) * evalMv (finTail a) (hasseMv β q))
            else 0 := by
          show Poly.eval (a 0) (Poly.map (evalMv (finTail a))
            (Poly.map (hasseMv β) (Poly.hasseDeriv j (Poly.monomial m q)))) = _
          if hjm : j ≤ m then
            simp only [hjm, ↓reduceIte]
            have hd : Poly.hasseDeriv j (Poly.monomial m q) =
                      Poly.monomial (m - j) (nsmul (choose m j) q) := by
              apply Poly.ext; intro i
              rw [Poly.coeff_hasseDeriv, Poly.coeff_monomial, Poly.coeff_monomial]
              if hi : i = m - j then
                have him : i + j = m := by omega
                rw [him]; simp [hi]
              else
                have him : i + j ≠ m := by omega
                simp [hi, him, CommRing.nsmul_zero_right]
            rw [hd, Poly.map_monomial (hasseMv_zero_poly β),
                Poly.map_monomial (evalMv_zero (finTail a)), Poly.eval_monomial]
            have hns : evalMv (finTail a) (hasseMv β (nsmul (choose m j) q)) =
                       nsmul (choose m j) (evalMv (finTail a) (hasseMv β q)) := by
              have h1 : hasseMv β (nsmul (choose m j) q) = nsmul (choose m j) (hasseMv β q) := by
                induction (choose m j) with
                | zero => exact hasseMv_zero_poly β
                | succ r ihr => simp [CommRing.nsmul_succ, hasseMv_add, ihr]
              rw [h1, evalMv_nsmul]
            rw [hns, CommRing.nsmul_mul_left, CommRing.mul_comm]
          else
            simp only [hjm, ↓reduceIte]
            have hd : Poly.hasseDeriv j (Poly.monomial m q) = 0 := by
              apply Poly.ext; intro i
              rw [Poly.coeff_hasseDeriv, Poly.coeff_monomial, Poly.coeff_zero]
              have hne : i + j ≠ m := by omega
              simp [hne, CommRing.nsmul_zero_right]
            rw [hd, Poly.map_zero (hasseMv_zero_poly β), Poly.map_zero (evalMv_zero (finTail a)),
                Poly.eval_zero]
        rw [hhasse_ev]
        if hjm : j ≤ m then
          simp only [hjm, ↓reduceIte]
          rw [CommRing.nsmul_mul_left, CommRing.nsmul_mul_left]
          congr 1
          calc (a 0 ^ (m - j) * v 0 ^ j) * (evalMv (finTail a) (hasseMv β q) * prodFin (fun i => finTail v i ^ β i))
              = a 0 ^ (m - j) * (v 0 ^ j * (evalMv (finTail a) (hasseMv β q) * prodFin (fun i => finTail v i ^ β i))) :=
                  CommRing.mul_assoc _ _ _
            _ = a 0 ^ (m - j) * (evalMv (finTail a) (hasseMv β q) * (v 0 ^ j * prodFin (fun i => finTail v i ^ β i))) := by
                  rw [← CommRing.mul_assoc (v 0 ^ j), CommRing.mul_comm (v 0 ^ j), CommRing.mul_assoc]
            _ = (a 0 ^ (m - j) * evalMv (finTail a) (hasseMv β q)) * (v 0 ^ j * prodFin (fun i => finTail v i ^ β i)) :=
                  (CommRing.mul_assoc _ _ _).symm
        else
          simp [hjm, CommRing.zero_mul]
      else
        have hne : j + sumFinNat β ≠ k := by omega
        simp [hsum, hne, CommRing.mul_zero]
    -- Now expand `p = ∑_{m < p.coeffs.length} Poly.monomial m (p.coeff m)`!
    have hexp := Poly.poly_eq_sum_monomials p p.coeffs.length (Nat.le_refl _)
    conv => lhs; rw [hexp]
    conv => rhs; rw [hexp]
    rw [restrictLine_listSum, Poly.coeff_listSum]
    have hRHS_swap :
        listSum ((multiIndices (n + 1) k).map (fun α =>
          if sumFinNat α = k then
            evalMv a (hasseMv α (listSum ((List.range p.coeffs.length).map (fun m => Poly.monomial m (Poly.coeff p m))))) *
              prodFin (fun i => (v i) ^ (α i))
          else 0)) =
        listSum ((List.range p.coeffs.length).map (fun m =>
          listSum ((multiIndices (n + 1) k).map (fun α =>
            if sumFinNat α = k then
              evalMv a (hasseMv α (Poly.monomial m (Poly.coeff p m))) * prodFin (fun i => (v i) ^ (α i))
            else 0)))) := by
      rw [listSum_map_swap]
      apply listSum_map_congr
      intro α _
      if hsum : sumFinNat α = k then
        simp only [hsum, ↓reduceIte]
        rw [hasseMv_listSum, evalMv_listSum, ← listSum_map_mul_right]
      else
        simp only [hsum, ↓reduceIte]
        symm
        exact listSum_zero_of_all (fun _ _ => rfl)
    rw [hRHS_swap]
    apply listSum_map_congr
    intro m _
    exact hmon m (Poly.coeff p m) k

/-- **Top-Degree Line Restriction Theorem:**
If `TotalDegLe d p`, then `(restrictLine x v p).coeff k = 0` for `k > d`, and
`(restrictLine x v p).coeff d = evalMv v (homogPart d p)`. -/
theorem coeff_restrictLine_eq_zero_of_gt {n d k : Nat} (x v : Fin n → R)
    {p : MvPoly R n} (hp : TotalDegLe d p) (hk : d < k) :
    (restrictLine x v p).coeff k = 0 := by
  rw [coeff_restrictLine_eq_hasse_sum]
  apply listSum_zero_of_all
  intro α _
  if hsum : sumFinNat α = k then
    simp only [hsum, ↓reduceIte]
    have hz : hasseMv α p = 0 := by
      apply ext; intro β
      rw [coeffMv_hasseMv, coeffMv_zero]
      have hgt : d < sumFinNat (fun i => β i + α i) := by
        rw [sumFinNat_add]; omega
      have hcz : coeffMv p (fun i => β i + α i) = 0 := by
        if hc : coeffMv p (fun i => β i + α i) = 0 then exact hc
        else exact absurd (hp _ hc) (by omega)
      rw [hcz, CommRing.nsmul_zero_right]
    rw [hz, evalMv_zero, CommRing.zero_mul]
  else
    simp [hsum]

theorem length_restrictLine_le {n d : Nat} (x v : Fin n → R)
    {p : MvPoly R n} (hp : TotalDegLe d p) :
    (restrictLine x v p).coeffs.length ≤ d + 1 := by
  apply Poly.length_le_of_coeff_zero
  intro k hk
  exact coeff_restrictLine_eq_zero_of_gt x v hp (by omega)

theorem coeff_restrictLine_top {n d : Nat} (x v : Fin n → R)
    {p : MvPoly R n} (hp : TotalDegLe d p) :
    (restrictLine x v p).coeff d = evalMv v (homogPart d p) := by
  rw [coeff_restrictLine_eq_hasse_sum]
  rw [eq_sum_monomials (homogPart d p) (totalDegLe_homogPart d p), evalMv_listSum]
  apply listSum_map_congr
  intro α _
  rw [evalMv_monomialMv, coeffMv_homogPart]
  if hsum : sumFinNat α = d then
    simp only [hsum, ↓reduceIte]
    rw [hasseMv_top_eq_const hp hsum, evalMv_constMv]
  else
    simp [hsum, CommRing.zero_mul]

/-- **Multiplicity Transfer Along Lines:**
If `p` vanishes to multiplicity `≥ m` at `x + t0 • v`, then `restrictLine x v p` vanishes
to univariate multiplicity `≥ m` at `t0`. -/
theorem vanishesMult1_restrictLine {K : Type u} [Field K] [DecidableEq K]
    {n m : Nat} {x v : Fin n → K} {p : MvPoly K n} {t0 : K}
    (hv : VanishesMultMv p (fun i => x i + t0 * v i) m) :
    Poly.VanishesMult1 (restrictLine x v p) t0 m := by
  intro k hk
  rw [← Poly.coeff_compShift, compShift_restrictLine, coeff_restrictLine_eq_hasse_sum]
  apply listSum_zero_of_all
  intro α _
  if hsum : sumFinNat α = k then
    simp only [hsum, ↓reduceIte]
    rw [hv α (by omega), CommRing.zero_mul]
  else
    simp [hsum]

end Core

/-! ## 5. Finite Grid Enumeration -/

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

theorem cubeFin_length {α : Type u} (n : Nat) (S : List α) :
    (cubeFin n S).length = S.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((S.flatMap (fun a => (cubeFin n S).map (finCons a)))).length = S.length ^ (n + 1)
    rw [List.length_flatMap]
    have hcongr : S.map (fun a => ((cubeFin n S).map (finCons a)).length) =
                  S.map (fun _ => S.length ^ n) := by
      apply List.map_congr_left
      intro _ _
      rw [List.length_map, ih]
    rw [hcongr]
    have hsum : ∀ (l : List α) (c : Nat), (l.map (fun _ => c)).sum = c * l.length := by
      intro l c
      induction l with
      | nil => simp
      | cons _ xs ihs => simp [List.map_cons, List.sum_cons, ihs, Nat.mul_succ]; omega
    rw [hsum, Nat.pow_succ]

end MvPoly

end PolyMethod
