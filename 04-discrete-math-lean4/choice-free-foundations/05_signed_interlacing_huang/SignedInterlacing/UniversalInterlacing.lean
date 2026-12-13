-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  SignedInterlacing/UniversalInterlacing.lean

  UNIFIED CONSTRUCTIVE SPECTRAL INTERLACING THEORY (ZERO REALS, ZERO CHOICE):
    1. Master Theorem 1 (`universal_signed_interlacing`):
       l_infinity kernel-vector signed interlacing for arbitrary graphs,
       arbitrary bounded operators, and arbitrary K-dimensional eigenspaces.
    2. Master Theorem 2 (`universal_rayleigh_interlacing`):
       l_2 Rayleigh kernel-vector interlacing for arbitrary undirected graphs
       and arbitrary K-dimensional positive-Rayleigh subspaces (mixed eigenvalues!).
    3. Unification with Cvetkovic's Inertia Bound (`cvetkovic_inertia_bound` &
       `cvetkovic_rayleigh_inertia_bound`).
    4. Master Theorem 3 (`hoffman_delsarte_induced_degree` &
       `hoffman_delsarte_independence`): exact constructive Hoffman-Delsarte
       induced average/max-degree and coclique bounds.
    5. Universal Strongly Regular Graph (SRG) & Generalized Quadrangle (GQ)
       unification (`srg_spectral_gap_cert` & `srg_positive_subspace_rayleigh`),
       capturing both ovoid bounds AND Payne-Thas non-existence of ovoids!
-/
import SignedInterlacing.LinearAlgebra

namespace SignedInterlacing

open OrdDom

section Universal
variable {R : Type} [OrdDom R]

/-- MASTER THEOREM 1 (Universal Signed Eigenspace Interlacing, l_infinity):
    For any graph `adj` on `Fin N`, any operator `A` supported on `adj` with `|A u w| <= W`,
    any `K`-column injective eigenspace basis `E` with `A E = lam E` (`lam >= 0`),
    and any subset `S` with `|S| > N - K`:
    there exists a vertex `u in S` with `lam <= W * deg_S(u)`. -/
theorem universal_signed_interlacing
    {N K : Nat} (adj : Fin N → Fin N → Bool) (S : Fin N → Bool)
    (A : Fin N → Fin N → R) (W lam : R) (E : Fin N → Fin K → R)
    (hlam : le zero lam)
    (hsuppA : ∀ u w, adj u w = false → A u w = zero)
    (hboundA : ∀ u w, le (abs (A u w)) W)
    (hEig : ∀ u j, sumFin N (fun w => mul (A u w) (E w j)) = mul lam (E u j))
    (hInj : ∀ x : Fin K → R, (∀ u, matVec E x u = zero) → (∀ j, x j = zero))
    (hCard : N < cardBool N S + K) :
    ∃ u : Fin N, S u = true ∧ le lam (mul W (ofNat (degIn N adj S u))) := by
  let complS : Fin N → Bool := fun u => !(S u)
  have hcomp : cardBool N S + cardBool N complS = N := cardBool_add_compl N S
  have hm_lt_K : cardBool N complS < K := by omega
  let M : Fin (cardBool N complS) → Fin K → R := fun i j => E (enumTrue N complS i) j
  rcases exists_nonzero_ker_of_lt (cardBool N complS) K hm_lt_K M with ⟨x, ⟨j0, hj0⟩, hker⟩
  let v : Fin N → R := matVec E x
  have hnz : ∃ u0 : Fin N, v u0 ≠ zero := by
    cases hfind : findNonzeroFin N v with
    | some u0 => exact ⟨u0, findNonzeroFin_some hfind⟩
    | none =>
      have hall : ∀ u, matVec E x u = zero := findNonzeroFin_none hfind
      exact absurd (hInj x hall j0) hj0
  have hsuppV : ∀ u, S u = false → v u = zero := by
    intro u hu
    have hc : complS u = true := by simp [complS, hu]
    rcases enumTrue_surj N complS u hc with ⟨i, hi⟩
    have := hker i
    dsimp only [M] at this
    rw [hi] at this
    exact this
  have hAv : ∀ u : Fin N, matVec A v u = mul lam (v u) := by
    intro u
    unfold matVec v
    calc
      sumFin N (fun w => mul (A u w) (sumFin K (fun j => mul (E w j) (x j))))
        = sumFin N (fun w => sumFin K (fun j => mul (A u w) (mul (E w j) (x j)))) := by
          apply sumFin_congr; intro w; rw [← sumFin_mul_left]
      _ = sumFin K (fun j => sumFin N (fun w => mul (A u w) (mul (E w j) (x j)))) :=
          sumFin_comm N K _
      _ = sumFin K (fun j => mul (sumFin N (fun w => mul (A u w) (E w j))) (x j)) := by
          apply sumFin_congr; intro j
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro w; rw [mul_assoc]
      _ = sumFin K (fun j => mul (mul lam (E u j)) (x j)) := by
          apply sumFin_congr; intro j; rw [hEig u j]
      _ = mul lam (sumFin K (fun j => mul (E u j) (x j))) := by
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro j; rw [mul_assoc]
  exact eig_le_maxDeg_of_supported adj S A W lam v hlam hsuppA hboundA hsuppV hnz hAv

/-- MASTER THEOREM 2 (Universal Rayleigh Interlacing, l_2):
    For any undirected graph `adj` on `Fin N`, any operator `A` supported on `adj`
    with `|A u w| <= W` (`0 <= W`), and any `K`-column injective subspace `E`
    satisfying `(E x)^T A (E x) >= lam * ||E x||_2^2` for all `x`:
    for every subset `S` with `|S| > N - K`,
    there exists a vertex `u in S` with `lam <= W * deg_S(u)`. -/
theorem universal_rayleigh_interlacing
    {N K : Nat} (adj : Fin N → Fin N → Bool) (S : Fin N → Bool)
    (A : Fin N → Fin N → R) (W lam : R) (E : Fin N → Fin K → R)
    (hadjSym : ∀ u w, adj u w = adj w u)
    (hW : le zero W)
    (hsuppA : ∀ u w, adj u w = false → A u w = zero)
    (hboundA : ∀ u w, le (abs (A u w)) W)
    (hRayleigh : ∀ x : Fin K → R,
      le (mul lam (sumSq N (matVec E x))) (quadForm N A (matVec E x)))
    (hInj : ∀ x : Fin K → R, (∀ u, matVec E x u = zero) → (∀ j, x j = zero))
    (hCard : N < cardBool N S + K) :
    ∃ u : Fin N, S u = true ∧ le lam (mul W (ofNat (degIn N adj S u))) := by
  let complS : Fin N → Bool := fun u => !(S u)
  have hcomp : cardBool N S + cardBool N complS = N := cardBool_add_compl N S
  have hm_lt_K : cardBool N complS < K := by omega
  let M : Fin (cardBool N complS) → Fin K → R := fun i j => E (enumTrue N complS i) j
  rcases exists_nonzero_ker_of_lt (cardBool N complS) K hm_lt_K M with ⟨x, ⟨j0, hj0⟩, hker⟩
  let v : Fin N → R := matVec E x
  have hnz : ∃ u0 : Fin N, v u0 ≠ zero := by
    cases hfind : findNonzeroFin N v with
    | some u0 => exact ⟨u0, findNonzeroFin_some hfind⟩
    | none =>
      have hall : ∀ u, matVec E x u = zero := findNonzeroFin_none hfind
      exact absurd (hInj x hall j0) hj0
  have hsuppV : ∀ u, S u = false → v u = zero := by
    intro u hu
    have hc : complS u = true := by simp [complS, hu]
    rcases enumTrue_surj N complS u hc with ⟨i, hi⟩
    have := hker i
    dsimp only [M] at this
    rw [hi] at this
    exact this
  have hSpos : 0 < cardBool N S := by
    rcases hnz with ⟨u0, hu0⟩
    have hSu0 : S u0 = true := by
      cases hS : S u0
      · exact absurd (hsuppV u0 hS) hu0
      · rfl
    rcases enumTrue_surj N S u0 hSu0 with ⟨idx, _⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le idx.val) idx.isLt
  let degFun : Fin (cardBool N S) → Int := fun idx => (degIn N adj S (enumTrue N S idx) : Int)
  let bestIdx : Fin (cardBool N S) := argMaxFin (cardBool N S) hSpos degFun
  let uMax : Fin N := enumTrue N S bestIdx
  let D : Nat := degIn N adj S uMax
  have hSuMax : S uMax = true := enumTrue_prop N S bestIdx
  have hdeg : ∀ u, S u = true → degIn N adj S u ≤ D := by
    intro u hu
    rcases enumTrue_surj N S u hu with ⟨idx, hidx⟩
    have hle := le_argMaxFin (cardBool N S) hSpos degFun idx
    change (degIn N adj S (enumTrue N S idx) : Int) ≤ (degIn N adj S uMax : Int) at hle
    rw [hidx] at hle
    omega
  refine ⟨uMax, hSuMax, ?_⟩
  have h1 : le (mul lam (sumSq N v)) (quadForm N A v) := hRayleigh x
  have h2 : le (quadForm N A v) (mul (mul W (ofNat D)) (sumSq N v)) :=
    quadForm_le_maxDeg_mul_sumSq adj S A W v D hadjSym hW hsuppA hboundA hsuppV hdeg
  have h3 := le_trans _ _ _ h1 h2
  exact le_of_mul_le_mul_right h3 (sumSq_pos_of_nonzero hnz)

/-! ### Unification Corollary 1: Cvetkovic's Inertia Bound (1971) -/

theorem degIn_eq_zero_of_indep {N : Nat} (adj : Fin N → Fin N → Bool) (S : Fin N → Bool)
    (hIndep : ∀ u w, S u = true → S w = true → adj u w = false)
    (u : Fin N) (hu : S u = true) : degIn N adj S u = 0 := by
  unfold degIn
  have hcongr : cardBool N (fun w => S w && adj u w) = cardBool N (fun _ => false) := by
    apply cardBool_congr; intro w
    cases hSw : S w
    · simp
    · simp [hIndep u w hu hSw]
  rw [hcongr]
  clear hcongr hIndep hu S adj u
  induction N with
  | zero => rfl
  | succ k ih => simp [cardBool, ih]

theorem cvetkovic_inertia_bound
    {N K : Nat} (adj : Fin N → Fin N → Bool) (S : Fin N → Bool)
    (A : Fin N → Fin N → R) (W lam : R) (E : Fin N → Fin K → R)
    (hlam : lt zero lam)
    (hsuppA : ∀ u w, adj u w = false → A u w = zero)
    (hboundA : ∀ u w, le (abs (A u w)) W)
    (hEig : ∀ u j, sumFin N (fun w => mul (A u w) (E w j)) = mul lam (E u j))
    (hInj : ∀ x : Fin K → R, (∀ u, matVec E x u = zero) → (∀ j, x j = zero))
    (hIndep : ∀ u w, S u = true → S w = true → adj u w = false) :
    cardBool N S + K ≤ N := by
  by_cases h : cardBool N S + K ≤ N
  · exact h
  · have hlt : N < cardBool N S + K := by omega
    rcases universal_signed_interlacing adj S A W lam E hlam.1 hsuppA hboundA hEig hInj hlt with
      ⟨u, hu, hle⟩
    rw [degIn_eq_zero_of_indep adj S hIndep u hu, ofNat_zero, mul_zero] at hle
    exact absurd (le_antisymm zero lam hlam.1 hle) hlam.2

theorem cvetkovic_rayleigh_inertia_bound
    {N K : Nat} (adj : Fin N → Fin N → Bool) (S : Fin N → Bool)
    (A : Fin N → Fin N → R) (W lam : R) (E : Fin N → Fin K → R)
    (hadjSym : ∀ u w, adj u w = adj w u)
    (hW : le zero W)
    (hsuppA : ∀ u w, adj u w = false → A u w = zero)
    (hboundA : ∀ u w, le (abs (A u w)) W)
    (hRayleigh : ∀ x : Fin K → R,
      le (mul lam (sumSq N (matVec E x))) (quadForm N A (matVec E x)))
    (hInj : ∀ x : Fin K → R, (∀ u, matVec E x u = zero) → (∀ j, x j = zero))
    (hlam : lt zero lam)
    (hIndep : ∀ u w, S u = true → S w = true → adj u w = false) :
    cardBool N S + K ≤ N := by
  by_cases h : cardBool N S + K ≤ N
  · exact h
  · have hlt : N < cardBool N S + K := by omega
    rcases universal_rayleigh_interlacing adj S A W lam E hadjSym hW hsuppA hboundA
      hRayleigh hInj hlt with ⟨u, hu, hle⟩
    rw [degIn_eq_zero_of_indep adj S hIndep u hu, ofNat_zero, mul_zero] at hle
    exact absurd (le_antisymm zero lam hlam.1 hle) hlam.2

end Universal

/-! ### Convenient `Int`-syntax lemmas for `sumFin (R := Int)` -/

section SumFinInt

theorem sumFinInt_add (n : Nat) (f g : Fin n → Int) :
    sumFin (R := Int) n (fun i => f i + g i) =
    sumFin (R := Int) n f + sumFin (R := Int) n g :=
  sumFin_add (R := Int) n f g

theorem sumFinInt_neg (n : Nat) (f : Fin n → Int) :
    sumFin (R := Int) n (fun i => -(f i)) = -(sumFin (R := Int) n f) :=
  sumFin_neg (R := Int) n f

theorem sumFinInt_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin (R := Int) n (fun i => c * f i) = c * sumFin (R := Int) n f :=
  sumFin_mul_left (R := Int) n c f

theorem sumFinInt_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFin (R := Int) n (fun i => f i * c) = sumFin (R := Int) n f * c :=
  sumFin_mul_right (R := Int) n f c

theorem sumFinInt_const (n : Nat) (c : Int) :
    sumFin (R := Int) n (fun _ => c) = (n : Int) * c := by
  have hofNat : ∀ k : Nat, @OrdDom.ofNat Int instOrdDomInt k = (k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change @OrdDom.ofNat Int instOrdDomInt k + 1 = ((k + 1 : Nat) : Int)
      rw [ih]; omega
  have h := sumFin_const (R := Int) n c
  rw [hofNat n] at h
  exact h

theorem cardBool_sumInt (n : Nat) (p : Fin n → Bool) :
    sumFin (R := Int) n (fun i => if p i then (1 : Int) else 0) = (cardBool n p : Int) := by
  have hofNat : ∀ k : Nat, @OrdDom.ofNat Int instOrdDomInt k = (k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change @OrdDom.ofNat Int instOrdDomInt k + 1 = ((k + 1 : Nat) : Int)
      rw [ih]; omega
  have h := cardBool_sum_eq (R := Int) n p
  rw [hofNat] at h
  exact h.symm

theorem sumFinInt_single_fn (n : Nat) (u : Fin n) (f : Fin n → Int) :
    sumFin (R := Int) n (fun w => if u = w then f w else 0) = f u := by
  have h : sumFin (R := Int) n (fun w => if u = w then f w else 0) =
      sumFin (R := Int) n (fun w => if u = w then f u else (zero : Int)) := by
    apply sumFin_congr; intro w
    by_cases h : u = w
    · subst h; simp
    · simp [h]; rfl
  rw [h, sumFin_single_left (R := Int) n u (f u)]

theorem matVecInt_eq {m n : Nat} (A : Fin m → Fin n → Int) (x : Fin n → Int) (i : Fin m) :
    matVec (R := Int) A x i = sumFin (R := Int) n (fun j => A i j * x j) := rfl

theorem sumSqInt_eq (n : Nat) (x : Fin n → Int) :
    sumSq (R := Int) n x = sumFin (R := Int) n (fun i => x i * x i) := rfl

theorem quadFormInt_eq (n : Nat) (A : Fin n → Fin n → Int) (x : Fin n → Int) :
    quadForm (R := Int) n A x = sumFin (R := Int) n (fun i => x i * matVec (R := Int) A x i) := rfl

end SumFinInt

/-! ### MASTER THEOREM 3: Exact Constructive Hoffman-Delsarte Theory (over `Int`) -/

section HoffmanDelsarte

/-- Adjacency matrix (0-1 over `Int`) of a boolean graph. -/
def adjMatInt {N : Nat} (adj : Fin N → Fin N → Bool) (u w : Fin N) : Int :=
  if adj u w then 1 else 0

/-- MASTER THEOREM 3 (Hoffman-Delsarte Induced-Degree & Independence Theorem):
    For any `d`-regular undirected graph `adj` on `N` vertices whose adjacency matrix `A`
    satisfies `x^T A x >= -mu * ||x||_2^2` on `1^perp`:
    every subset `S` of size `s = |S|` satisfies:
      `s * ((d + mu) * s - mu * N) <= N * (sum_{u in S} deg_S(u))`
    purely over `Int` (ZERO floats, ZERO reals, ZERO choice). -/
theorem hoffman_delsarte_induced_degree
    {N d mu : Nat} (adj : Fin N → Fin N → Bool) (S : Fin N → Bool)
    (hReg : ∀ u : Fin N, cardBool N (fun w => adj u w) = d)
    (hSym : ∀ u w : Fin N, adj u w = adj w u)
    (hGap : ∀ x : Fin N → Int, sumFin (R := Int) N x = 0 →
      -((mu : Int) * sumSq (R := Int) N x) ≤ quadForm (R := Int) N (adjMatInt adj) x) :
    let s : Int := (cardBool N S : Int)
    let twoE : Int := sumFin (R := Int) N (fun u => if S u then (degIn N adj S u : Int) else 0)
    s * (((d : Int) + (mu : Int)) * s - (mu : Int) * (N : Int)) ≤ (N : Int) * twoE := by
  intro s twoE
  by_cases hN0 : N = 0
  · subst hN0
    change ((0 : Nat) : Int) * _ ≤ (0 : Int) * _
    simp
  have hNpos : 0 < (N : Int) := by omega
  let x : Fin N → Int := fun u => (N : Int) * (if S u then 1 else 0) - s
  -- 1. sum x = 0
  have hsumX : sumFin (R := Int) N x = 0 := by
    have hsplit : sumFin (R := Int) N x =
        sumFin (R := Int) N (fun u => (N : Int) * (if S u then (1 : Int) else 0)) +
        sumFin (R := Int) N (fun _ => -s) := by
      rw [← sumFinInt_add]
      apply sumFin_congr; intro u; dsimp only [x]; omega
    rw [hsplit, sumFinInt_mul_left, cardBool_sumInt, sumFinInt_const, Int.mul_neg]
    dsimp only [s]; omega
  -- 2. ||x||^2 = N * s * (N - s)
  have hsqX : sumSq (R := Int) N x = (N : Int) * (s * ((N : Int) - s)) := by
    rw [sumSqInt_eq]
    have hsplit : sumFin (R := Int) N (fun u => x u * x u) =
        sumFin (R := Int) N (fun u => ((N : Int) * (N : Int) - 2 * (N : Int) * s) * (if S u then (1 : Int) else 0)) +
        sumFin (R := Int) N (fun _ => s * s) := by
      rw [← sumFinInt_add]
      apply sumFin_congr; intro u; dsimp only [x]
      cases S u
      · simp [Int.neg_mul_neg]
      · simp
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm s (N : Int), Int.mul_assoc 2 (N : Int) s]
        omega
    rw [hsplit, sumFinInt_mul_left, cardBool_sumInt, sumFinInt_const]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : (N : Int) * (N : Int) * s = (N : Int) * (s * (N : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (N : Int) s]
    have t2 : 2 * (N : Int) * s * s = 2 * ((N : Int) * (s * s)) := by
      rw [Int.mul_assoc 2 (N : Int) s, Int.mul_assoc 2 ((N : Int) * s) s, Int.mul_assoc (N : Int) s s]
    rw [t1, t2]; omega
  -- 3. x^T A x = N^2 * twoE - d * N * s^2
  have hrowA : ∀ u : Fin N, sumFin (R := Int) N (fun w => adjMatInt adj u w) = (d : Int) := by
    intro u
    have := cardBool_sumInt N (fun w => adj u w)
    rw [hReg u] at this
    exact this
  have hquadX : quadForm (R := Int) N (adjMatInt adj) x =
      (N : Int) * ((N : Int) * twoE - (d : Int) * (s * s)) := by
    have hAx : ∀ u : Fin N, matVec (R := Int) (adjMatInt adj) x u =
        (N : Int) * sumFin (R := Int) N (fun w => adjMatInt adj u w * (if S w then (1 : Int) else 0)) -
        (d : Int) * s := by
      intro u
      rw [matVecInt_eq]
      have hsplit : sumFin (R := Int) N (fun w => adjMatInt adj u w * x w) =
          sumFin (R := Int) N (fun w => (N : Int) * (adjMatInt adj u w * (if S w then (1 : Int) else 0))) +
          sumFin (R := Int) N (fun w => -(adjMatInt adj u w * s)) := by
        rw [← sumFinInt_add]
        apply sumFin_congr; intro w; dsimp only [x]
        rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (adjMatInt adj u w) (N : Int), Int.mul_assoc]
        omega
      rw [hsplit, sumFinInt_mul_left, sumFinInt_neg, sumFinInt_mul_right, hrowA u]
      omega
    have hA1S : sumFin (R := Int) N (fun u =>
        sumFin (R := Int) N (fun w => adjMatInt adj u w * (if S w then (1 : Int) else 0))) =
        (d : Int) * s := by
      rw [sumFin_comm (R := Int)]
      have hcongr : sumFin (R := Int) N (fun w =>
          sumFin (R := Int) N (fun u => adjMatInt adj u w * (if S w then (1 : Int) else 0))) =
          sumFin (R := Int) N (fun w => (d : Int) * (if S w then (1 : Int) else 0)) := by
        apply sumFin_congr; intro w
        rw [sumFinInt_mul_right]
        have hcol : sumFin (R := Int) N (fun u => adjMatInt adj u w) = (d : Int) := by
          rw [← hrowA w]
          apply sumFin_congr; intro u
          unfold adjMatInt; rw [hSym u w]
        rw [hcol]
      rw [hcongr, sumFinInt_mul_left, cardBool_sumInt]
    have h1SA1S : sumFin (R := Int) N (fun u => (if S u then (1 : Int) else 0) *
        sumFin (R := Int) N (fun w => adjMatInt adj u w * (if S w then (1 : Int) else 0))) = twoE := by
      apply sumFin_congr; intro u
      cases hSu : S u
      · simp
      · simp only [↓reduceIte, Int.one_mul]
        unfold degIn
        rw [← cardBool_sumInt]
        apply sumFin_congr; intro w
        unfold adjMatInt
        cases S w <;> cases adj u w <;> simp
    rw [quadFormInt_eq]
    have hcongr : sumFin (R := Int) N (fun u => x u * matVec (R := Int) (adjMatInt adj) x u) =
        sumFin (R := Int) N (fun u =>
          ((N : Int) * (N : Int)) * ((if S u then (1 : Int) else 0) *
            sumFin (R := Int) N (fun w => adjMatInt adj u w * (if S w then (1 : Int) else 0))) +
          (-(N : Int) * (d : Int) * s) * (if S u then (1 : Int) else 0) +
          (-(N : Int) * s) * sumFin (R := Int) N (fun w => adjMatInt adj u w * (if S w then (1 : Int) else 0)) +
          (d : Int) * (s * s)) := by
      apply sumFin_congr; intro u
      rw [hAx u]
      dsimp only [x]
      have halg : ∀ (b r : Int),
          ((N : Int) * b - s) * ((N : Int) * r - (d : Int) * s) =
          ((N : Int) * (N : Int)) * (b * r) + (-(N : Int) * (d : Int) * s) * b +
          (-(N : Int) * s) * r + (d : Int) * (s * s) := by
        intro b r
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have e1 : (N : Int) * b * ((N : Int) * r) = (N : Int) * (N : Int) * (b * r) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b (N : Int) r, Int.mul_comm b (N : Int),
              Int.mul_assoc (N : Int) b r, ← Int.mul_assoc]
        have e2 : (N : Int) * b * ((d : Int) * s) = (N : Int) * (d : Int) * s * b := by
          rw [Int.mul_assoc, Int.mul_comm b ((d : Int) * s), ← Int.mul_assoc, ← Int.mul_assoc]
        have e3 : s * ((N : Int) * r) = (N : Int) * s * r := by
          rw [← Int.mul_assoc, Int.mul_comm s (N : Int)]
        have e4 : s * ((d : Int) * s) = (d : Int) * (s * s) := by
          rw [← Int.mul_assoc, Int.mul_comm s (d : Int), Int.mul_assoc]
        have e5 : -(N : Int) * (d : Int) * s * b = -((N : Int) * (d : Int) * s * b) := by
          rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
        have e6 : -(N : Int) * s * r = -((N : Int) * s * r) := by
          rw [Int.neg_mul, Int.neg_mul]
        rw [e1, e2, e3, e4, e5, e6]; omega
      exact halg _ _
    rw [hcongr, sumFinInt_add, sumFinInt_add, sumFinInt_add]
    rw [sumFinInt_mul_left, sumFinInt_mul_left, sumFinInt_mul_left, sumFinInt_const]
    rw [h1SA1S, cardBool_sumInt, hA1S]
    have t1 : (N : Int) * (N : Int) * twoE = (N : Int) * ((N : Int) * twoE) := Int.mul_assoc _ _ _
    have t2 : -(N : Int) * (d : Int) * s * s = -((N : Int) * ((d : Int) * (s * s))) := by
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc (N : Int) (d : Int) s,
          Int.mul_assoc (N : Int) ((d : Int) * s) s, Int.mul_assoc (d : Int) s s]
    have t3 : -(N : Int) * s * ((d : Int) * s) = -((N : Int) * ((d : Int) * (s * s))) := by
      rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc (N : Int) s ((d : Int) * s),
          ← Int.mul_assoc s (d : Int) s, Int.mul_comm s (d : Int), Int.mul_assoc (d : Int) s s]
    rw [t1, t2, t3, Int.mul_sub]; omega
  -- 4. Combine with hGap and cancel N > 0
  have hgap := hGap x hsumX
  rw [hsqX, hquadX] at hgap
  have hl : -((mu : Int) * ((N : Int) * (s * ((N : Int) - s)))) =
      (N : Int) * (-((mu : Int) * (s * ((N : Int) - s)))) := by
    rw [← Int.mul_assoc, Int.mul_comm (mu : Int) (N : Int), Int.mul_assoc, Int.mul_neg]
  rw [hl] at hgap
  have hcancel := Int.le_of_mul_le_mul_left hgap hNpos
  have hexp : s * (((d : Int) + (mu : Int)) * s - (mu : Int) * (N : Int)) =
      (d : Int) * (s * s) - (mu : Int) * (s * ((N : Int) - s)) := by
    rw [Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_sub]
    have a1 : s * ((d : Int) * s) = (d : Int) * (s * s) := by
      rw [← Int.mul_assoc, Int.mul_comm s (d : Int), Int.mul_assoc]
    have a2 : s * ((mu : Int) * s) = (mu : Int) * (s * s) := by
      rw [← Int.mul_assoc, Int.mul_comm s (mu : Int), Int.mul_assoc]
    have a3 : s * ((mu : Int) * (N : Int)) = (mu : Int) * (s * (N : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm s (mu : Int), Int.mul_assoc]
    rw [a1, a2, a3, Int.mul_sub]; omega
  omega

/-- COROLLARY 3A (Hoffman-Delsarte Independence Bound, 1973):
    For any `d`-regular graph with spectral lower bound `-mu` on `1^perp`,
    every independent set `S` satisfies `(d + mu) * |S| <= mu * N`. -/
theorem hoffman_delsarte_independence
    {N d mu : Nat} (adj : Fin N → Fin N → Bool) (S : Fin N → Bool)
    (hReg : ∀ u : Fin N, cardBool N (fun w => adj u w) = d)
    (hSym : ∀ u w : Fin N, adj u w = adj w u)
    (hGap : ∀ x : Fin N → Int, sumFin (R := Int) N x = 0 →
      -((mu : Int) * sumSq (R := Int) N x) ≤ quadForm (R := Int) N (adjMatInt adj) x)
    (hIndep : ∀ u w, S u = true → S w = true → adj u w = false) :
    (d + mu) * cardBool N S ≤ mu * N := by
  by_cases hs0 : cardBool N S = 0
  · rw [hs0, Nat.mul_zero]; exact Nat.zero_le _
  have hmain := hoffman_delsarte_induced_degree adj S hReg hSym hGap
  have htwoE : sumFin (R := Int) N (fun u => if S u then (degIn N adj S u : Int) else 0) = 0 := by
    calc
      sumFin (R := Int) N (fun u => if S u then (degIn N adj S u : Int) else 0)
        = sumFin (R := Int) N (fun _ => (0 : Int)) := by
          apply sumFin_congr; intro u
          cases hSu : S u
          · simp
          · simp [degIn_eq_zero_of_indep adj S hIndep u hSu]
      _ = 0 := sumFin_zero (R := Int) N
  dsimp only at hmain
  rw [htwoE, Int.mul_zero] at hmain
  have hspos : 0 < (cardBool N S : Int) := by omega
  have hle0 : ((d : Int) + (mu : Int)) * (cardBool N S : Int) - (mu : Int) * (N : Int) ≤ 0 := by
    by_cases h : ((d : Int) + (mu : Int)) * (cardBool N S : Int) - (mu : Int) * (N : Int) ≤ 0
    · exact h
    · have hpos := Int.mul_pos hspos
        (by omega : 0 < ((d : Int) + (mu : Int)) * (cardBool N S : Int) - (mu : Int) * (N : Int))
      omega
  have hint : (((d + mu) * cardBool N S : Nat) : Int) ≤ ((mu * N : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul]
    omega
  exact Int.ofNat_le.mp hint

/-! ### Unification Corollary 2: Strongly Regular Graphs & Generalized Quadrangles -/

/-- Exact 1-line integer PSD certificate for any Strongly Regular Graph:
    If symmetric `A` satisfies `(A - r I)(A + mu I) = c J` with `r + mu > 0`,
    then `x^T A x >= -mu * ||x||^2` for every `x` with `sum x = 0`. -/
theorem srg_spectral_gap_cert
    {N : Nat} (A : Fin N → Fin N → Int) (r mu c : Int)
    (hSym : ∀ u w, A u w = A w u)
    (hrmu : 0 < r + mu)
    (hQuad : ∀ u w : Fin N,
      sumFin (R := Int) N (fun t => A u t * A t w) =
      (r - mu) * A u w + (r * mu) * (if u = w then 1 else 0) + c)
    (x : Fin N → Int) (hsum : sumFin (R := Int) N x = 0) :
    -(mu * sumSq (R := Int) N x) ≤ quadForm (R := Int) N A x := by
  let y : Fin N → Int := fun u => matVec (R := Int) A x u + mu * x u
  have hy_norm : sumSq (R := Int) N y =
      (r + mu) * (quadForm (R := Int) N A x + mu * sumSq (R := Int) N x) := by
    have hA2 : sumSq (R := Int) N (matVec (R := Int) A x) =
        (r - mu) * quadForm (R := Int) N A x + (r * mu) * sumSq (R := Int) N x := by
      rw [sumSqInt_eq, quadFormInt_eq, sumSqInt_eq]
      calc
        sumFin (R := Int) N (fun t =>
            matVec (R := Int) A x t * matVec (R := Int) A x t)
          = sumFin (R := Int) N (fun t => sumFin (R := Int) N (fun u =>
              sumFin (R := Int) N (fun w => (A t u * x u) * (A t w * x w)))) := by
            apply sumFin_congr; intro t
            rw [matVecInt_eq, ← sumFinInt_mul_right]
            apply sumFin_congr; intro u
            rw [← sumFinInt_mul_left]
        _ = sumFin (R := Int) N (fun u => sumFin (R := Int) N (fun w =>
              (x u * x w) * sumFin (R := Int) N (fun t => A u t * A t w))) := by
            rw [sumFin_comm (R := Int)]
            apply sumFin_congr; intro u
            rw [sumFin_comm (R := Int)]
            apply sumFin_congr; intro w
            rw [← sumFinInt_mul_left]
            apply sumFin_congr; intro t
            rw [hSym t u]
            rw [Int.mul_assoc (A u t) (x u) _, ← Int.mul_assoc (x u) (A t w) (x w),
                Int.mul_comm (x u) (A t w), Int.mul_assoc (A t w) (x u) (x w),
                ← Int.mul_assoc (A u t) (A t w) _, Int.mul_comm (A u t * A t w) (x u * x w)]
        _ = sumFin (R := Int) N (fun u => sumFin (R := Int) N (fun w =>
              (x u * x w) * ((r - mu) * A u w + (r * mu) * (if u = w then 1 else 0) + c))) := by
            apply sumFin_congr; intro u; apply sumFin_congr; intro w; rw [hQuad u w]
        _ = (r - mu) * sumFin (R := Int) N (fun u => x u * matVec (R := Int) A x u) +
            (r * mu) * sumFin (R := Int) N (fun u => x u * x u) +
            c * (sumFin (R := Int) N x * sumFin (R := Int) N x) := by
            have hsum3 : sumFin (R := Int) N (fun u => sumFin (R := Int) N (fun w =>
                  (x u * x w) * ((r - mu) * A u w + (r * mu) * (if u = w then 1 else 0) + c))) =
                sumFin (R := Int) N (fun u => sumFin (R := Int) N (fun w => (r - mu) * (x u * (A u w * x w)))) +
                sumFin (R := Int) N (fun u => sumFin (R := Int) N (fun w => (r * mu) * (if u = w then x u * x w else 0))) +
                sumFin (R := Int) N (fun u => sumFin (R := Int) N (fun w => c * (x u * x w))) := by
              rw [← sumFinInt_add, ← sumFinInt_add]
              apply sumFin_congr; intro u
              rw [← sumFinInt_add, ← sumFinInt_add]
              apply sumFin_congr; intro w
              rw [Int.mul_add, Int.mul_add]
              have t1 : (x u * x w) * ((r - mu) * A u w) = (r - mu) * (x u * (A u w * x w)) := by
                rw [Int.mul_comm (x u * x w) _, Int.mul_assoc (r - mu) (A u w) (x u * x w),
                    ← Int.mul_assoc (A u w) (x u) (x w), Int.mul_comm (A u w) (x u), Int.mul_assoc]
              have t2 : (x u * x w) * ((r * mu) * (if u = w then (1 : Int) else 0)) =
                  (r * mu) * (if u = w then x u * x w else 0) := by
                by_cases h : u = w <;> simp [h, Int.mul_comm]
              have t3 : (x u * x w) * c = c * (x u * x w) := Int.mul_comm _ _
              rw [t1, t2, t3]
            rw [hsum3]
            congr 1; congr 1
            · rw [← sumFinInt_mul_left]
              apply sumFin_congr; intro u
              rw [sumFinInt_mul_left, sumFinInt_mul_left, matVecInt_eq]
            · rw [← sumFinInt_mul_left]
              apply sumFin_congr; intro u
              rw [sumFinInt_mul_left, sumFinInt_single_fn N u (fun w => x u * x w)]
            · have hprod : sumFin (R := Int) N x * sumFin (R := Int) N x =
                  sumFin (R := Int) N (fun u => sumFin (R := Int) N (fun w => x u * x w)) := by
                rw [← sumFinInt_mul_right]
                apply sumFin_congr; intro u; rw [← sumFinInt_mul_left]
              rw [hprod, ← sumFinInt_mul_left]
              apply sumFin_congr; intro u; rw [sumFinInt_mul_left]
        _ = (r - mu) * sumFin (R := Int) N (fun u => x u * matVec (R := Int) A x u) +
            (r * mu) * sumFin (R := Int) N (fun u => x u * x u) := by
            rw [hsum, Int.mul_zero, Int.mul_zero, Int.add_zero]
    have hExpand : sumSq (R := Int) N y =
        sumSq (R := Int) N (matVec (R := Int) A x) +
        (2 * mu) * quadForm (R := Int) N A x +
        (mu * mu) * sumSq (R := Int) N x := by
      rw [sumSqInt_eq, sumSqInt_eq, quadFormInt_eq, sumSqInt_eq]
      have hsplit : sumFin (R := Int) N (fun u => y u * y u) =
          sumFin (R := Int) N (fun u => matVec (R := Int) A x u * matVec (R := Int) A x u) +
          sumFin (R := Int) N (fun u => (2 * mu) * (x u * matVec (R := Int) A x u)) +
          sumFin (R := Int) N (fun u => (mu * mu) * (x u * x u)) := by
        rw [← sumFinInt_add, ← sumFinInt_add]
        apply sumFin_congr; intro u; dsimp only [y]
        have halg : ∀ a b : Int, (a + mu * b) * (a + mu * b) =
            a * a + (2 * mu) * (b * a) + (mu * mu) * (b * b) := by
          intro a b
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have t1 : a * (mu * b) = mu * (b * a) := by
            rw [← Int.mul_assoc, Int.mul_comm a mu, Int.mul_assoc, Int.mul_comm a b]
          have t2 : mu * b * a = mu * (b * a) := Int.mul_assoc _ _ _
          have t3 : mu * b * (mu * b) = (mu * mu) * (b * b) := by
            rw [Int.mul_assoc, ← Int.mul_assoc b mu b, Int.mul_comm b mu,
                Int.mul_assoc mu b b, ← Int.mul_assoc]
          rw [t1, t2, t3, Int.mul_assoc 2 mu (b * a)]; omega
        exact halg _ _
      rw [hsplit, sumFinInt_mul_left, sumFinInt_mul_left]
    rw [hExpand, hA2]
    have hfin : ∀ Q S2 : Int,
        ((r - mu) * Q + (r * mu) * S2) + (2 * mu) * Q + (mu * mu) * S2 =
        (r + mu) * (Q + mu * S2) := by
      intro Q S2
      rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.sub_mul,
          Int.mul_assoc r mu S2, Int.mul_assoc mu mu S2, Int.mul_assoc 2 mu Q]
      omega
    exact hfin _ _
  have hy_nn : 0 ≤ sumSq (R := Int) N y := sumSq_nonneg (R := Int) N y
  rw [hy_norm] at hy_nn
  have hprod_nn : 0 ≤ quadForm (R := Int) N A x + mu * sumSq (R := Int) N x := by
    by_cases h : 0 ≤ quadForm (R := Int) N A x + mu * sumSq (R := Int) N x
    · exact h
    · have hneg := Int.mul_neg_of_pos_of_neg hrmu
        (by omega : quadForm (R := Int) N A x + mu * sumSq (R := Int) N x < 0)
      omega
  omega

/-- Universal Positive-Subspace Rayleigh Certificate for any Strongly Regular Graph:
    If symmetric `d`-regular `A` satisfies `(A - r I)(A + mu I) = c J` with `c >= 0` and `d + mu >= 0`,
    then EVERY vector `v = (A + mu I) y` satisfies `v^T A v >= r * ||v||^2`!
    Combined with `universal_rayleigh_interlacing`, this immediately gives BOTH
    `Delta(G[S]) >= r` for `|S| > N - rank(A + mu I)` AND Cvetkovic's inertia bound
    `alpha(G) <= N - rank(A + mu I)` (proving e.g. non-existence of ovoids in `GQ(s, s^2)`!). -/
theorem srg_positive_subspace_rayleigh
    {N : Nat} (A : Fin N → Fin N → Int) (d r mu c : Int)
    (hSym : ∀ u w, A u w = A w u)
    (hReg : ∀ u : Fin N, sumFin (R := Int) N (fun w => A u w) = d)
    (hc : 0 ≤ c) (hdmu : 0 ≤ d + mu)
    (hQuad : ∀ u w : Fin N,
      sumFin (R := Int) N (fun t => A u t * A t w) =
      (r - mu) * A u w + (r * mu) * (if u = w then 1 else 0) + c)
    (y : Fin N → Int) :
    let v : Fin N → Int := fun u => matVec (R := Int) A y u + mu * y u
    r * sumSq (R := Int) N v ≤ quadForm (R := Int) N A v := by
  intro v
  have hAv_sub : ∀ u : Fin N, matVec (R := Int) A v u - r * v u = c * sumFin (R := Int) N y := by
    intro u
    have hA2y : sumFin (R := Int) N (fun t => A u t * matVec (R := Int) A y t) =
        (r - mu) * matVec (R := Int) A y u + (r * mu) * y u + c * sumFin (R := Int) N y := by
      calc
        sumFin (R := Int) N (fun t => A u t * matVec (R := Int) A y t)
          = sumFin (R := Int) N (fun t => sumFin (R := Int) N (fun w => A u t * (A t w * y w))) := by
            apply sumFin_congr; intro t; rw [matVecInt_eq, ← sumFinInt_mul_left]
        _ = sumFin (R := Int) N (fun w => sumFin (R := Int) N (fun t => (A u t * A t w) * y w)) := by
            rw [sumFin_comm (R := Int)]
            apply sumFin_congr; intro w; apply sumFin_congr; intro t; rw [Int.mul_assoc]
        _ = sumFin (R := Int) N (fun w => sumFin (R := Int) N (fun t => A u t * A t w) * y w) := by
            apply sumFin_congr; intro w; rw [sumFinInt_mul_right]
        _ = sumFin (R := Int) N (fun w =>
              ((r - mu) * A u w + (r * mu) * (if u = w then 1 else 0) + c) * y w) := by
            apply sumFin_congr; intro w; rw [hQuad u w]
        _ = (r - mu) * matVec (R := Int) A y u +
            (r * mu) * y u + c * sumFin (R := Int) N y := by
            have hsplit : sumFin (R := Int) N (fun w =>
                  ((r - mu) * A u w + (r * mu) * (if u = w then 1 else 0) + c) * y w) =
                sumFin (R := Int) N (fun w => (r - mu) * (A u w * y w)) +
                sumFin (R := Int) N (fun w => (r * mu) * (if u = w then y w else 0)) +
                sumFin (R := Int) N (fun w => c * y w) := by
              rw [← sumFinInt_add, ← sumFinInt_add]
              apply sumFin_congr; intro w
              rw [Int.add_mul, Int.add_mul, Int.mul_assoc]
              congr 1; congr 1
              by_cases h : u = w <;> simp [h]
            rw [hsplit, sumFinInt_mul_left, sumFinInt_mul_left, sumFinInt_mul_left,
                sumFinInt_single_fn N u y, matVecInt_eq]
    have hAv : matVec (R := Int) A v u =
        sumFin (R := Int) N (fun t => A u t * matVec (R := Int) A y t) +
        mu * matVec (R := Int) A y u := by
      rw [matVecInt_eq]
      have hsplit : sumFin (R := Int) N (fun t => A u t * v t) =
          sumFin (R := Int) N (fun t => A u t * matVec (R := Int) A y t) +
          sumFin (R := Int) N (fun t => mu * (A u t * y t)) := by
        rw [← sumFinInt_add]
        apply sumFin_congr; intro t; dsimp only [v]
        rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (A u t) mu, Int.mul_assoc]
      rw [hsplit, sumFinInt_mul_left, matVecInt_eq]
    rw [hAv, hA2y]
    dsimp only [v]
    rw [Int.mul_add, Int.sub_mul, Int.mul_assoc]; omega
  have hsumV : sumFin (R := Int) N v = (d + mu) * sumFin (R := Int) N y := by
    have hA1 : sumFin (R := Int) N (matVec (R := Int) A y) = d * sumFin (R := Int) N y := by
      have h1 : sumFin (R := Int) N (matVec (R := Int) A y) =
          sumFin (R := Int) N (fun w => sumFin (R := Int) N (fun u => A u w * y w)) := by
        rw [← sumFin_comm (R := Int)]
        apply sumFin_congr; intro u; rw [matVecInt_eq]
      rw [h1]
      have hcongr : sumFin (R := Int) N (fun w => sumFin (R := Int) N (fun u => A u w * y w)) =
          sumFin (R := Int) N (fun w => d * y w) := by
        apply sumFin_congr; intro w
        rw [sumFinInt_mul_right]
        have hcol : sumFin (R := Int) N (fun u => A u w) = d := by
          rw [← hReg w]; apply sumFin_congr; intro u; exact hSym u w
        rw [hcol]
      rw [hcongr, sumFinInt_mul_left]
    dsimp only [v]
    rw [sumFinInt_add, hA1, sumFinInt_mul_left, Int.add_mul]
  have hdiff : quadForm (R := Int) N A v - r * sumSq (R := Int) N v =
      (c * (d + mu)) * (sumFin (R := Int) N y * sumFin (R := Int) N y) := by
    have hlhs : quadForm (R := Int) N A v - r * sumSq (R := Int) N v =
        sumFin (R := Int) N (fun u => v u * (matVec (R := Int) A v u - r * v u)) := by
      rw [quadFormInt_eq, sumSqInt_eq, ← sumFinInt_mul_left]
      have hsub : sumFin (R := Int) N (fun u => v u * matVec (R := Int) A v u) -
          sumFin (R := Int) N (fun u => r * (v u * v u)) =
          sumFin (R := Int) N (fun u => v u * matVec (R := Int) A v u + -(r * (v u * v u))) := by
        rw [sumFinInt_add, sumFinInt_neg]; omega
      rw [hsub]
      apply sumFin_congr; intro u
      rw [Int.mul_sub]
      have hre : v u * (r * v u) = r * (v u * v u) := by
        rw [← Int.mul_assoc, Int.mul_comm (v u) r, Int.mul_assoc]
      rw [hre]; omega
    rw [hlhs]
    have hcongr : sumFin (R := Int) N (fun u => v u * (matVec (R := Int) A v u - r * v u)) =
        sumFin (R := Int) N (fun u => v u * (c * sumFin (R := Int) N y)) := by
      apply sumFin_congr; intro u; rw [hAv_sub u]
    rw [hcongr, sumFinInt_mul_right, hsumV]
    have halg : ∀ S : Int, (d + mu) * S * (c * S) = (c * (d + mu)) * (S * S) := by
      intro S
      rw [Int.mul_assoc (d + mu) S _, ← Int.mul_assoc S c S, Int.mul_comm S c,
          Int.mul_assoc c S S, ← Int.mul_assoc (d + mu) c (S * S), Int.mul_comm (d + mu) c]
    exact halg _
  have hnn : 0 ≤ (c * (d + mu)) * (sumFin (R := Int) N y * sumFin (R := Int) N y) :=
    Int.mul_nonneg (Int.mul_nonneg hc hdmu) (sq_nonneg (R := Int) _)
  omega

end HoffmanDelsarte

end SignedInterlacing
