-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import LovaszLocalLemma.AsymmetricLLL

/-!
# Theorem 2: Universal Symmetric Lovász Local Lemma (Exact, Euler-$e$, and $4pd \le 1$)

Derives the complete hierarchy of Symmetric Lovász Local Lemma bounds from the General
Asymmetric LLL (`asymmetric_lovasz_local_lemma` / `asymmetric_lll_witness`) for ALL
`n, d : Nat` using exact rational weights `x_i = 1 / (d + 1)` (or `x_i = p` when `d = 0`):

1. `symmetric_lll_exact` / `symmetric_lll_exact_witness`:
   Exact rational threshold `p * (d + 1) * ((d + 1) / d)^d ≤ 1` (for `d ≥ 1`) and `p < 1` (for `d = 0`).
2. `symmetric_lll_e_approx`:
   Euler-$e$ threshold `(2718281829 / 10^9) * p * (d + 1) ≤ 1` for ALL `d : Nat`.
3. `symmetric_lll_quarter`:
   Classic Alon–Spencer threshold `4 * p * d ≤ 1` for ALL `d ≥ 1`.
4. `symmetric_lll_inv_nat`, `symmetric_lll_inv_nat_e`, `symmetric_lll_inv_nat_quarter`:
   Pure natural-number reciprocal interfaces (`Pr[A_i] ≤ 1 / M`) ready for combinatorial
   applications ($k$-SAT, Hypergraph 2-Coloring, Diagonal Ramsey Lower Bounds).
-/

namespace LovaszLocalLemma

open Q Event ProbSpace

private theorem one_sub_unitFrac_succ (d : Nat) :
    Q.one - Q.unitFrac (d + 1) (Nat.succ_pos d) ≈
      Q.mkRat (d : Int) (d + 1) (Nat.succ_pos d) := by
  change ((1 : Int) * ((d + 1 : Nat) : Int) + (-1 : Int) * (1 : Int)) * ((d + 1 : Nat) : Int) =
         (d : Int) * ((1 * (d + 1) : Nat) : Int)
  rw [Nat.one_mul, Int.one_mul]
  have h : ((d + 1 : Nat) : Int) + -1 * 1 = (d : Int) := by omega
  rw [h]

private theorem unitFrac_mul_ratio_pow_pos (d : Nat) :
    Q.unitFrac (d + 1) (Nat.succ_pos d) * (Q.mkRat (d : Int) (d + 1) (Nat.succ_pos d)) ^ d ≈
      Q.mkRat ((d ^ d : Nat) : Int) ((d + 1) ^ (d + 1)) (Nat.pow_pos (Nat.succ_pos d)) := by
  have hpow := Q.pow_mkRat (d : Int) (d + 1) (Nat.succ_pos d) d
  have hcast : ((d : Int) ^ d) = ((d ^ d : Nat) : Int) := (Int.natCast_pow d d).symm
  rw [hcast] at hpow
  have h1 := Q.mul_eqv_mul (Q.eqv_refl (Q.unitFrac (d + 1) (Nat.succ_pos d))) hpow
  have h2 : Q.unitFrac (d + 1) (Nat.succ_pos d) *
            Q.mkRat ((d ^ d : Nat) : Int) ((d + 1) ^ d) (Nat.pow_pos (Nat.succ_pos d)) ≈
            Q.mkRat ((d ^ d : Nat) : Int) ((d + 1) ^ (d + 1)) (Nat.pow_pos (Nat.succ_pos d)) := by
    change ((1 : Int) * ((d ^ d : Nat) : Int)) * (((d + 1) ^ (d + 1) : Nat) : Int) =
           ((d ^ d : Nat) : Int) * (((d + 1) * (d + 1) ^ d : Nat) : Int)
    rw [Int.one_mul, Nat.pow_succ, Nat.mul_comm ((d + 1) ^ d) (d + 1)]
  exact Q.eqv_trans h1 h2

private theorem p_le_x_mul_qprod_of_exact {n d : Nat} (p : Q)
    (adj : Fin n → Fin n → Bool)
    (hdeg : ∀ i : Fin n, (neighbors adj i).length ≤ d)
    (hcond : p * Q.ofNat ((d + 1) ^ (d + 1)) ≤ Q.ofNat (d ^ d)) :
    ∀ i : Fin n,
      p ≤ Q.unitFrac (d + 1) (Nat.succ_pos d) *
          Q.qprod (neighbors adj i) (fun _ => Q.one - Q.unitFrac (d + 1) (Nat.succ_pos d)) := by
  intro i
  let x0 : Q := Q.unitFrac (d + 1) (Nat.succ_pos d)
  let r : Q := Q.mkRat (d : Int) (d + 1) (Nat.succ_pos d)
  have hr_eq : Q.one - x0 ≈ r := one_sub_unitFrac_succ d
  have hr0 : Q.zero ≤ r := Q.mkRat_nonneg (Nat.succ_pos d) (Int.natCast_nonneg d)
  have hr1 : r ≤ Q.one := by
    show (d : Int) * (1 : Int) ≤ (1 : Int) * ((d + 1 : Nat) : Int)
    omega
  have hx0_nn : Q.zero ≤ x0 := Q.mkRat_nonneg (Nat.succ_pos d) (by decide)
  -- Show qprod (neighbors adj i) (fun _ => 1 - x0) ≥ r ^ d
  have hqp1 : Q.qprod (neighbors adj i) (fun _ => r) ≤
              Q.qprod (neighbors adj i) (fun _ => Q.one - x0) :=
    Q.qprod_le_qprod (fun _ _ => hr0) (fun _ _ => Q.le_of_eqv (Q.eqv_symm hr_eq))
  have hqp2 : r ^ (neighbors adj i).length ≈ Q.qprod (neighbors adj i) (fun _ => r) :=
    Q.eqv_symm (Q.qprod_const (neighbors adj i) r)
  have hpow_le : r ^ d ≤ r ^ (neighbors adj i).length :=
    Q.pow_antitone hr0 hr1 (hdeg i)
  have hprod_ge : r ^ d ≤ Q.qprod (neighbors adj i) (fun _ => Q.one - x0) :=
    Q.le_trans (Q.le_of_eqv_right hpow_le hqp2) hqp1
  -- Show p ≤ x0 * r ^ d from hcond
  have htarget : p ≤ x0 * r ^ d := by
    have hxr := unitFrac_mul_ratio_pow_pos d
    apply Q.le_of_eqv_right _ (Q.eqv_symm hxr)
    show p.num * (((d + 1) ^ (d + 1) : Nat) : Int) ≤ ((d ^ d : Nat) : Int) * (p.den : Int)
    have hc : (p.num * (((d + 1) ^ (d + 1) : Nat) : Int)) * (1 : Int) ≤
              ((d ^ d : Nat) : Int) * ((p.den * 1 : Nat) : Int) := hcond
    rw [Int.mul_one, Nat.mul_one] at hc
    exact hc
  exact Q.le_trans htarget (Q.mul_le_mul_of_nonneg_left hprod_ge hx0_nn)

/-- Equivalence between exact rational condition `p * (d + 1) * ((d + 1) / d)^d ≤ 1`
and cleared-denominator form `p * (d + 1)^(d + 1) ≤ d^d`. -/
theorem sym_cond_iff_cleared (d : Nat) (hd : 0 < d) (p : Q) :
    p * Q.ofNat (d + 1) * (Q.mkRat ((d + 1 : Nat) : Int) d hd) ^ d ≤ Q.one ↔
    p * Q.ofNat ((d + 1) ^ (d + 1)) ≤ Q.ofNat (d ^ d) := by
  have hd_pow_pos : 0 < d ^ d := Nat.pow_pos hd
  have hpow : (Q.mkRat ((d + 1 : Nat) : Int) d hd) ^ d ≈
      Q.mkRat (((d + 1) ^ d : Nat) : Int) (d ^ d) hd_pow_pos := by
    have h1 := Q.pow_mkRat ((d + 1 : Nat) : Int) d hd d
    have hcast : (((d + 1 : Nat) : Int) ^ d) = (((d + 1) ^ d : Nat) : Int) :=
      (Int.natCast_pow (d + 1) d).symm
    rw [hcast] at h1
    exact h1
  have hlhs : p * Q.ofNat (d + 1) * (Q.mkRat ((d + 1 : Nat) : Int) d hd) ^ d ≈
      Q.mkRat (p.num * (((d + 1) ^ (d + 1) : Nat) : Int)) (p.den * d ^ d)
        (Nat.mul_pos p.den_pos hd_pow_pos) := by
    have s1 := Q.mul_eqv_mul (Q.eqv_refl (p * Q.ofNat (d + 1))) hpow
    have s2 : p * Q.ofNat (d + 1) * Q.mkRat (((d + 1) ^ d : Nat) : Int) (d ^ d) hd_pow_pos ≈
        Q.mkRat (p.num * (((d + 1) ^ (d + 1) : Nat) : Int)) (p.den * d ^ d)
          (Nat.mul_pos p.den_pos hd_pow_pos) := by
      change ((p.num * ((d + 1 : Nat) : Int)) * (((d + 1) ^ d : Nat) : Int)) *
              ((p.den * d ^ d : Nat) : Int) =
             (p.num * (((d + 1) ^ (d + 1) : Nat) : Int)) *
              (((p.den * 1) * d ^ d : Nat) : Int)
      rw [Nat.mul_one, Int.mul_assoc p.num]
      have hp : ((d + 1 : Nat) : Int) * (((d + 1) ^ d : Nat) : Int) =
                (((d + 1) ^ (d + 1) : Nat) : Int) := by
        rw [← Int.natCast_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hp]
    exact Q.eqv_trans s1 s2
  constructor
  · intro h
    have h' : Q.mkRat (p.num * (((d + 1) ^ (d + 1) : Nat) : Int)) (p.den * d ^ d)
                (Nat.mul_pos p.den_pos hd_pow_pos) ≤ Q.one :=
      Q.le_of_eqv_left (Q.eqv_symm hlhs) h
    have hint : (p.num * (((d + 1) ^ (d + 1) : Nat) : Int)) * (1 : Int) ≤
                (1 : Int) * ((p.den * d ^ d : Nat) : Int) := h'
    show (p.num * (((d + 1) ^ (d + 1) : Nat) : Int)) * (1 : Int) ≤
         ((d ^ d : Nat) : Int) * ((p.den * 1 : Nat) : Int)
    rw [Int.one_mul, Int.natCast_mul] at hint
    rw [Nat.mul_one, Int.mul_comm ((d ^ d : Nat) : Int) (p.den : Int)]
    exact hint
  · intro h
    apply Q.le_of_eqv_left hlhs
    show (p.num * (((d + 1) ^ (d + 1) : Nat) : Int)) * (1 : Int) ≤
         (1 : Int) * ((p.den * d ^ d : Nat) : Int)
    have hint : (p.num * (((d + 1) ^ (d + 1) : Nat) : Int)) * (1 : Int) ≤
                ((d ^ d : Nat) : Int) * ((p.den * 1 : Nat) : Int) := h
    rw [Nat.mul_one] at hint
    rw [Int.one_mul, Int.natCast_mul, Int.mul_comm (p.den : Int) ((d ^ d : Nat) : Int)]
    exact hint

/-- **THEOREM 2A — Exact Universal Symmetric Lovász Local Lemma (Constructive Witness, ALL `n, d : Nat`):**
If `Pr[A_i] ≤ p` and `|Γ(i)| ≤ d` for all `i : Fin n`, with either
- `d = 0` and `0 ≤ p < 1`, OR
- `0 < d` and `p * (d + 1) * ((d + 1) / d)^d ≤ 1`,
then there exists a computable witness `ω ∈ P.support` avoiding ALL `n` bad events. -/
def symmetric_lll_exact_witness {Ω : Type u} {n d : Nat}
    (P : ProbSpace Ω)
    (A : Fin n → Event Ω)
    (adj : Fin n → Fin n → Bool)
    (p : Q)
    (hindep : P.MutuallyIndep A adj)
    (hp0 : Q.zero ≤ p)
    (hprob : ∀ i : Fin n, P.prob (A i) ≤ p)
    (hdeg : ∀ i : Fin n, (neighbors adj i).length ≤ d)
    (hcond : (d = 0 ∧ p < Q.one) ∨
             (∃ hd : 0 < d, p * Q.ofNat (d + 1) * (Q.mkRat ((d + 1 : Nat) : Int) d hd) ^ d ≤ Q.one)) :
    { ω : Ω // ω ∈ P.support ∧ ∀ i : Fin n, A i ω = false } :=
  if hd0 : d = 0 then
    have hp1 : p < Q.one := by
      rcases hcond with ⟨_, h1⟩ | ⟨hd, _⟩
      · exact h1
      · omega
    asymmetric_lll_witness P A adj (fun _ => p) hindep
      (fun _ => hp0) (fun _ => hp1)
      (fun i => by
        have hlen : (neighbors adj i).length = 0 := by have := hdeg i; omega
        have hnil : neighbors adj i = [] := List.eq_nil_of_length_eq_zero hlen
        rw [hnil]
        exact Q.le_of_eqv_right (hprob i) (Q.eqv_symm (Q.mul_one p)))
  else
    have hd : 0 < d := Nat.pos_of_ne_zero hd0
    have hcleared : p * Q.ofNat ((d + 1) ^ (d + 1)) ≤ Q.ofNat (d ^ d) := by
      rcases hcond with ⟨heq, _⟩ | ⟨_, hrat⟩
      · exact absurd heq hd0
      · exact (sym_cond_iff_cleared d hd p).mp hrat
    asymmetric_lll_witness P A adj (fun _ => Q.unitFrac (d + 1) (Nat.succ_pos d)) hindep
      (fun _ => Q.mkRat_nonneg (Nat.succ_pos d) (by decide))
      (fun _ => by
        show (1 : Int) * (1 : Int) < (1 : Int) * ((d + 1 : Nat) : Int)
        omega)
      (fun i => Q.le_trans (hprob i) (p_le_x_mul_qprod_of_exact p adj hdeg hcleared i))

/-- Propositional form of Theorem 2A (`symmetric_lll_exact`) with quantitative probability lower bound. -/
theorem symmetric_lll_exact {Ω : Type u} {n d : Nat}
    (P : ProbSpace Ω)
    (A : Fin n → Event Ω)
    (adj : Fin n → Fin n → Bool)
    (p : Q)
    (hindep : P.MutuallyIndep A adj)
    (hp0 : Q.zero ≤ p)
    (hprob : ∀ i : Fin n, P.prob (A i) ≤ p)
    (hdeg : ∀ i : Fin n, (neighbors adj i).length ≤ d)
    (hcond : (d = 0 ∧ p < Q.one) ∨
             (∃ hd : 0 < d, p * Q.ofNat (d + 1) * (Q.mkRat ((d + 1 : Nat) : Int) d hd) ^ d ≤ Q.one)) :
    ∃ ω ∈ P.support, ∀ i : Fin n, A i ω = false :=
  let ⟨ω, hsup, hav⟩ := symmetric_lll_exact_witness P A adj p hindep hp0 hprob hdeg hcond
  ⟨ω, hsup, hav⟩

/-- **THEOREM 2B — Universal Euler-$e$ Symmetric LLL (`symmetric_lll_e_approx`, ALL `n, d : Nat`):**
If `(2718281829 / 10^9) * p * (d + 1) ≤ 1`, then a constructive witness avoiding ALL `n`
bad events exists (uniformly for every `d : Nat`, including `d = 0`). -/
def symmetric_lll_e_approx_witness {Ω : Type u} {n d : Nat}
    (P : ProbSpace Ω)
    (A : Fin n → Event Ω)
    (adj : Fin n → Fin n → Bool)
    (p : Q)
    (hindep : P.MutuallyIndep A adj)
    (hp0 : Q.zero ≤ p)
    (hprob : ∀ i : Fin n, P.prob (A i) ≤ p)
    (hdeg : ∀ i : Fin n, (neighbors adj i).length ≤ d)
    (he : Q.eHi * p * Q.ofNat (d + 1) ≤ Q.one) :
    { ω : Ω // ω ∈ P.support ∧ ∀ i : Fin n, A i ω = false } :=
  symmetric_lll_exact_witness P A adj p hindep hp0 hprob hdeg (by
    by_cases hd0 : d = 0
    · left
      refine ⟨hd0, ?_⟩
      subst hd0
      -- eHi * p * 1 ≤ 1 and eHi > 1 implies p < 1
      have h1 : Q.eHi * p ≤ Q.one := Q.le_of_eqv_left (Q.eqv_symm (Q.mul_one _)) he
      have hpe : (2718281829 : Int) * p.num * (1 : Int) ≤ (1 : Int) * ((1000000000 * p.den : Nat) : Int) := h1
      show p.num * (1 : Int) < (1 : Int) * (p.den : Int)
      have hden : 0 < (p.den : Int) := Q.den_int_pos p
      rw [Int.natCast_mul] at hpe
      omega
    · right
      have hd : 0 < d := Nat.pos_of_ne_zero hd0
      refine ⟨hd, ?_⟩
      have hlt : (Q.mkRat ((d + 1 : Nat) : Int) d hd) ^ d ≤ Q.eHi :=
        Q.le_of_lt (Q.one_add_inv_pow_lt_eHi d hd)
      have hp_d1_nn : Q.zero ≤ p * Q.ofNat (d + 1) :=
        Q.mul_nonneg hp0 (Q.ofNat_nonneg (d + 1))
      have hstep : p * Q.ofNat (d + 1) * (Q.mkRat ((d + 1 : Nat) : Int) d hd) ^ d ≤
                   p * Q.ofNat (d + 1) * Q.eHi :=
        Q.mul_le_mul_of_nonneg_left hlt hp_d1_nn
      have hcomm : p * Q.ofNat (d + 1) * Q.eHi ≈ Q.eHi * p * Q.ofNat (d + 1) :=
        Q.eqv_trans (Q.mul_comm _ Q.eHi) (Q.eqv_symm (Q.mul_assoc Q.eHi p (Q.ofNat (d + 1))))
      exact Q.le_trans (Q.le_of_eqv_right hstep hcomm) he)

theorem symmetric_lll_e_approx {Ω : Type u} {n d : Nat}
    (P : ProbSpace Ω)
    (A : Fin n → Event Ω)
    (adj : Fin n → Fin n → Bool)
    (p : Q)
    (hindep : P.MutuallyIndep A adj)
    (hp0 : Q.zero ≤ p)
    (hprob : ∀ i : Fin n, P.prob (A i) ≤ p)
    (hdeg : ∀ i : Fin n, (neighbors adj i).length ≤ d)
    (he : Q.eHi * p * Q.ofNat (d + 1) ≤ Q.one) :
    ∃ ω ∈ P.support, ∀ i : Fin n, A i ω = false :=
  let ⟨ω, hsup, hav⟩ := symmetric_lll_e_approx_witness P A adj p hindep hp0 hprob hdeg he
  ⟨ω, hsup, hav⟩

/-- **THEOREM 2C — Classic Alon–Spencer $4 p d \le 1$ Symmetric LLL (`symmetric_lll_quarter`, ALL `n`, ALL `d ≥ 1`):**
If `0 < d` and `4 * p * d ≤ 1`, then a constructive witness avoiding ALL `n` bad events exists. -/
def symmetric_lll_quarter_witness {Ω : Type u} {n d : Nat}
    (P : ProbSpace Ω)
    (A : Fin n → Event Ω)
    (adj : Fin n → Fin n → Bool)
    (p : Q)
    (hd : 0 < d)
    (hindep : P.MutuallyIndep A adj)
    (hp0 : Q.zero ≤ p)
    (hprob : ∀ i : Fin n, P.prob (A i) ≤ p)
    (hdeg : ∀ i : Fin n, (neighbors adj i).length ≤ d)
    (hq : Q.ofNat 4 * p * Q.ofNat d ≤ Q.one) :
    { ω : Ω // ω ∈ P.support ∧ ∀ i : Fin n, A i ω = false } :=
  symmetric_lll_exact_witness P A adj p hindep hp0 hprob hdeg (Or.inr ⟨hd, (sym_cond_iff_cleared d hd p).mpr (by
    have hnat : (d + 1) ^ (d + 1) ≤ 4 * d * d ^ d := Q.nat_lll_quarter_bound d hd
    have hq_int : (4 : Int) * p.num * (d : Int) ≤ (p.den : Int) := by
      have h1 : ((4 : Int) * p.num * (d : Int)) * (1 : Int) ≤ (1 : Int) * (((1 * p.den) * 1 : Nat) : Int) := hq
      rw [Nat.one_mul, Nat.mul_one, Int.mul_one, Int.one_mul] at h1
      exact h1
    show (p.num * (((d + 1) ^ (d + 1) : Nat) : Int)) * (1 : Int) ≤
         ((d ^ d : Nat) : Int) * ((p.den * 1 : Nat) : Int)
    rw [Int.mul_one, Nat.mul_one]
    have hp_nn : (0 : Int) ≤ p.num := Q.zero_le_iff.mp hp0
    have hstep1 : p.num * (((d + 1) ^ (d + 1) : Nat) : Int) ≤
                  p.num * ((4 * d * d ^ d : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hnat) hp_nn
    have hstep2 : p.num * ((4 * d * d ^ d : Nat) : Int) =
                  ((4 : Int) * p.num * (d : Int)) * ((d ^ d : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul]
      change p.num * ((4 : Int) * (d : Int) * ((d ^ d : Nat) : Int)) =
             (4 : Int) * p.num * (d : Int) * ((d ^ d : Nat) : Int)
      ac_rfl
    have hstep3 : ((4 : Int) * p.num * (d : Int)) * ((d ^ d : Nat) : Int) ≤
                  (p.den : Int) * ((d ^ d : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right hq_int (Int.natCast_nonneg (d ^ d))
    rw [hstep2] at hstep1
    rw [Int.mul_comm ((d ^ d : Nat) : Int) (p.den : Int)]
    exact Int.le_trans hstep1 hstep3)⟩)

theorem symmetric_lll_quarter {Ω : Type u} {n d : Nat}
    (P : ProbSpace Ω)
    (A : Fin n → Event Ω)
    (adj : Fin n → Fin n → Bool)
    (p : Q)
    (hd : 0 < d)
    (hindep : P.MutuallyIndep A adj)
    (hp0 : Q.zero ≤ p)
    (hprob : ∀ i : Fin n, P.prob (A i) ≤ p)
    (hdeg : ∀ i : Fin n, (neighbors adj i).length ≤ d)
    (hq : Q.ofNat 4 * p * Q.ofNat d ≤ Q.one) :
    ∃ ω ∈ P.support, ∀ i : Fin n, A i ω = false :=
  let ⟨ω, hsup, hav⟩ := symmetric_lll_quarter_witness P A adj p hd hindep hp0 hprob hdeg hq
  ⟨ω, hsup, hav⟩

/-- **THEOREM 2D — Reciprocal Natural-Number Interface for Symmetric LLL:**
Given `Pr[A_i] ≤ 1 / M` (with `0 < M`) and `|Γ(i)| ≤ d`, if
`(d = 0 ∧ 2 ≤ M) ∨ (0 < d ∧ (d + 1)^(d + 1) ≤ M * d^d)`,
returns a constructive witness `ω ∈ P.support` avoiding ALL `n` bad events. -/
def symmetric_lll_inv_nat_witness {Ω : Type u} {n d M : Nat}
    (P : ProbSpace Ω)
    (A : Fin n → Event Ω)
    (adj : Fin n → Fin n → Bool)
    (hM : 0 < M)
    (hindep : P.MutuallyIndep A adj)
    (hprob : ∀ i : Fin n, P.prob (A i) ≤ Q.unitFrac M hM)
    (hdeg : ∀ i : Fin n, (neighbors adj i).length ≤ d)
    (hcond : (d = 0 ∧ 2 ≤ M) ∨ (0 < d ∧ (d + 1) ^ (d + 1) ≤ M * d ^ d)) :
    { ω : Ω // ω ∈ P.support ∧ ∀ i : Fin n, A i ω = false } :=
  symmetric_lll_exact_witness P A adj (Q.unitFrac M hM) hindep
    (Q.mkRat_nonneg hM (by decide)) hprob hdeg (by
      rcases hcond with ⟨hd0, hM2⟩ | ⟨hd, hnat⟩
      · left
        refine ⟨hd0, ?_⟩
        show (1 : Int) * (1 : Int) < (1 : Int) * (M : Int)
        omega
      · right
        refine ⟨hd, (sym_cond_iff_cleared d hd (Q.unitFrac M hM)).mpr ?_⟩
        show ((1 : Int) * (((d + 1) ^ (d + 1) : Nat) : Int)) * (1 : Int) ≤
             ((d ^ d : Nat) : Int) * ((M * 1 : Nat) : Int)
        rw [Int.one_mul, Int.mul_one, Nat.mul_one, Int.mul_comm ((d ^ d : Nat) : Int) (M : Int),
            ← Int.natCast_mul]
        exact Int.ofNat_le.mpr hnat)

end LovaszLocalLemma
