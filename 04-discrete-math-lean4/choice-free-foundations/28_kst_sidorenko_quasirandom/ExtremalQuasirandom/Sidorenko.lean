/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

  ExtremalQuasirandom/Sidorenko.lean
  THEOREM 2 — Universal Positive Sidorenko Theory (ALL finite symmetric graphs G, zero reals, zero choice):
  - Stars K_{1,k} (`sidorenko_star`, all k >= 1)
  - Complete Bipartite Graphs K_{s,t} (`sidorenko_Kst`, all s, t >= 1, + exact tuple bijection)
  - Even Paths P_{2k} and ALL Even Cycles C_{2k} (`sidorenko_even_path`, `sidorenko_even_cycle`, all k >= 1)
  - ALL Finite Trees T (`sidorenko_all_trees`, all m = |E(T)| >= 1) via pure-Nat de-logarithmized Markov weights
  - Full Blakley–Roy Path Inequality (`sidorenko_path_all_k`, ALL k >= 1, both even and odd!)
-/

import ExtremalQuasirandom.Basic
import ExtremalQuasirandom.RatQ

namespace ExtremalQuasirandom

/-! ### 1. Finite Products over `Fin n` and `List` Helpers -/

def prodFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodFinNat n (fun i => f i.castSucc) * f (Fin.last n)

theorem prodFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    prodFinNat n f = prodFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodFinNat]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem prodFinNat_const (n c : Nat) : prodFinNat n (fun _ => c) = c ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodFinNat, Nat.pow_succ]
    rw [ih]

theorem prodFinNat_mul (n : Nat) (f g : Fin n → Nat) :
    prodFinNat n (fun i => f i * g i) = prodFinNat n f * prodFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodFinNat]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm (prodFinNat n (fun i => g i.castSucc)) (f (Fin.last n)) (g (Fin.last n))]

theorem prodFinNat_pow (n k : Nat) (f : Fin n → Nat) :
    prodFinNat n (fun i => (f i) ^ k) = (prodFinNat n f) ^ k := by
  induction n with
  | zero => simp [prodFinNat]
  | succ n ih =>
    simp only [prodFinNat]
    rw [ih (fun i => f i.castSucc), Nat.mul_pow]

theorem prodFinNat_pow_exp (n c : Nat) (e : Fin n → Nat) :
    prodFinNat n (fun i => c ^ (e i)) = c ^ (sumFinNat n e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodFinNat, sumFinNat]
    rw [ih (fun i => e i.castSucc), Nat.pow_add]

theorem prodFinNat_pos {n : Nat} {f : Fin n → Nat} (h : ∀ i, 0 < f i) :
    0 < prodFinNat n f := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    simp only [prodFinNat]
    exact Nat.mul_pos (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem dvd_prodFinNat {n : Nat} (f : Fin n → Nat) (k : Fin n) :
    f k ∣ prodFinNat n f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [prodFinNat]
    refine Fin.lastCases ?_ ?_ k
    · exact Nat.dvd_mul_left _ _
    · intro j
      exact Nat.dvd_trans (ih (fun i => f i.castSucc) j) (Nat.dvd_mul_right _ _)

theorem prodFinNat_comm (m n : Nat) (f : Fin m → Fin n → Nat) :
    prodFinNat m (fun i => prodFinNat n (fun j => f i j)) =
    prodFinNat n (fun j => prodFinNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [prodFinNat]
    symm
    rw [prodFinNat_const, Nat.one_pow]
  | succ m ih =>
    simp only [prodFinNat]
    rw [ih (fun i j => f i.castSucc j), ← prodFinNat_mul]

/-! ### 2. Sidorenko for ALL Stars `K_{1,k}` (`sidorenko_star`) -/

/-- Number of graph homomorphisms `K_{1,k} → G`: `∑_v d(v)^k`. -/
def homStar {n : Nat} (G : SymGraph n) (k : Nat) : Nat :=
  sumFinNat n (fun v => (G.deg v) ^ k)

/-- **THEOREM 2A — Universal Sidorenko Inequality for ALL Stars `K_{1,k}` (`k >= 1`):**
    `(2|E|)^k ≤ n^(k-1) * hom(K_{1,k}, G)`. -/
theorem sidorenko_star {n : Nat} (G : SymGraph n) (k : Nat) (hk : 1 ≤ k) :
    G.twiceEdges ^ k ≤ n ^ (k - 1) * homStar G k :=
  power_mean_nat n (fun v => G.deg v) k hk

/-! ### 3. Sidorenko for ALL Complete Bipartite Graphs `K_{s,t}` (`sidorenko_Kst`) -/

def finSnoc {s : Nat} {α : Type} (g : Fin s → α) (x : α) (i : Fin (s + 1)) : α :=
  if h : i.val < s then g ⟨i.val, h⟩ else x

theorem finSnoc_castSucc {s : Nat} {α : Type} (g : Fin s → α) (x : α) (i : Fin s) :
    finSnoc g x i.castSucc = g i := by
  simp only [finSnoc, Fin.val_castSucc, i.isLt, dite_true]

theorem finSnoc_last {s : Nat} {α : Type} (g : Fin s → α) (x : α) :
    finSnoc g x (Fin.last s) = x := by
  simp only [finSnoc, Fin.val_last, Nat.lt_irrefl, dite_false]

/-- Sum of `f : (Fin s → Fin n) → Nat` over all `s`-tuples in `(Fin n)^s`. -/
def sumTuple (n : Nat) : (s : Nat) → ((Fin s → Fin n) → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | s + 1, f => sumFinNat n (fun x => sumTuple n s (fun g => f (finSnoc g x)))

theorem sumTuple_congr {n s : Nat} {f g : (Fin s → Fin n) → Nat} (h : ∀ u, f u = g u) :
    sumTuple n s f = sumTuple n s g := by
  induction s with
  | zero => exact h _
  | succ s ih =>
    simp only [sumTuple]
    exact sumFinNat_congr (fun x => ih (fun u => h (finSnoc u x)))

theorem sumTuple_add (n s : Nat) (f g : (Fin s → Fin n) → Nat) :
    sumTuple n s (fun u => f u + g u) = sumTuple n s f + sumTuple n s g := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [sumTuple]
    rw [sumFinNat_congr (fun x => ih (fun u => f (finSnoc u x)) (fun u => g (finSnoc u x)))]
    exact sumFinNat_add n _ _

theorem sumTuple_mul_left (n s c : Nat) (f : (Fin s → Fin n) → Nat) :
    sumTuple n s (fun u => c * f u) = c * sumTuple n s f := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [sumTuple]
    rw [sumFinNat_congr (fun x => ih (fun u => f (finSnoc u x)))]
    exact sumFinNat_mul_left n c _

theorem sumTuple_sumFinNat_comm (n s m : Nat) (f : (Fin s → Fin n) → Fin m → Nat) :
    sumTuple n s (fun u => sumFinNat m (fun v => f u v)) =
    sumFinNat m (fun v => sumTuple n s (fun u => f u v)) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [sumTuple]
    rw [sumFinNat_congr (fun x => ih (fun u v => f (finSnoc u x) v))]
    exact sumFinNat_comm n m _

/-- Exact `s`-tuple codegree: number of common neighbors of `(u 0, ..., u (s-1))`. -/
def tupleCodeg {n : Nat} (G : SymGraph n) (s : Nat) (u : Fin s → Fin n) : Nat :=
  sumFinNat n (fun v => prodFinNat s (fun i => G.adjNat (u i) v))

/-- Number of graph homomorphisms `K_{s,t} → G`. -/
def homKst {n : Nat} (G : SymGraph n) (s t : Nat) : Nat :=
  sumTuple n s (fun u => (tupleCodeg G s u) ^ t)

/-- Exact tuple-homomorphism identity: `homKst G s t` literally counts all pairs `(u, v)`
    mapping the bipartition of `K_{s,t}` into `G` preserving every edge. -/
theorem homKst_eq_hom_count {n : Nat} (G : SymGraph n) (s t : Nat) :
    homKst G s t =
    sumTuple n s (fun u => sumTuple n t (fun v =>
      prodFinNat s (fun i => prodFinNat t (fun j => G.adjNat (u i) (v j))))) := by
  unfold homKst
  refine sumTuple_congr (fun u => ?_)
  have hpow : ∀ k : Nat, (tupleCodeg G s u) ^ k =
      sumTuple n k (fun v => prodFinNat k (fun j => prodFinNat s (fun i => G.adjNat (u i) (v j)))) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.pow_succ, ih]
      simp only [sumTuple]
      unfold tupleCodeg
      rw [Nat.mul_comm]
      rw [← sumFinNat_mul_right]
      refine sumFinNat_congr (fun x => ?_)
      rw [← sumTuple_mul_left]
      refine sumTuple_congr (fun v => ?_)
      rw [Nat.mul_comm]
      simp only [prodFinNat]
      congr 1
      · refine prodFinNat_congr (fun j => ?_)
        simp only [finSnoc_castSucc]
      · simp only [finSnoc_last]
  rw [hpow t]
  refine sumTuple_congr (fun v => ?_)
  exact prodFinNat_comm t s (fun j i => G.adjNat (u i) (v j))

theorem sumTuple_tupleCodeg {n : Nat} (G : SymGraph n) (s : Nat) :
    sumTuple n s (tupleCodeg G s) = homStar G s := by
  unfold tupleCodeg homStar
  rw [sumTuple_sumFinNat_comm]
  refine sumFinNat_congr (fun v => ?_)
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [sumTuple, Nat.pow_succ]
    have hstep : ∀ x : Fin n,
        sumTuple n s (fun g => prodFinNat (s + 1) (fun i => G.adjNat (finSnoc g x i) v)) =
        G.adjNat x v * sumTuple n s (fun g => prodFinNat s (fun i => G.adjNat (g i) v)) := by
      intro x
      rw [← sumTuple_mul_left]
      refine sumTuple_congr (fun g => ?_)
      simp only [prodFinNat, finSnoc_last]
      rw [Nat.mul_comm]
      congr 1
      refine prodFinNat_congr (fun i => ?_)
      simp only [finSnoc_castSucc]
    rw [sumFinNat_congr hstep, sumFinNat_mul_right, ih]
    have hdeg : sumFinNat n (fun x => G.adjNat x v) = G.deg v := by
      rw [SymGraph.deg_eq_sum_adjNat]
      refine sumFinNat_congr (fun x => ?_)
      unfold SymGraph.adjNat
      simp only [G.symm x v]
    rw [hdeg, Nat.mul_comm]

/-- Direct power-mean inequality for `sumTuple`:
    `(sumTuple n s f)^t ≤ (n^s)^(t-1) * sumTuple n s (fun u => (f u)^t)`. -/
theorem power_mean_tuple (n s : Nat) (f : (Fin s → Fin n) → Nat) (t : Nat) (ht : 1 ≤ t) :
    (sumTuple n s f) ^ t ≤ (n ^ s) ^ (t - 1) * sumTuple n s (fun u => (f u) ^ t) := by
  induction s with
  | zero =>
    simp only [sumTuple, Nat.pow_zero, Nat.one_pow, Nat.one_mul]
    exact Nat.le_refl _
  | succ s ih =>
    simp only [sumTuple]
    have houter := power_mean_nat n (fun x => sumTuple n s (fun g => f (finSnoc g x))) t ht
    have hinner : sumFinNat n (fun x => (sumTuple n s (fun g => f (finSnoc g x))) ^ t) ≤
                  sumFinNat n (fun x => (n ^ s) ^ (t - 1) * sumTuple n s (fun g => (f (finSnoc g x)) ^ t)) :=
      sumFinNat_le (fun x => ih (fun g => f (finSnoc g x)))
    rw [sumFinNat_mul_left] at hinner
    calc (sumFinNat n (fun x => sumTuple n s (fun g => f (finSnoc g x)))) ^ t
        ≤ n ^ (t - 1) * sumFinNat n (fun x => (sumTuple n s (fun g => f (finSnoc g x))) ^ t) := houter
      _ ≤ n ^ (t - 1) * ((n ^ s) ^ (t - 1) * sumFinNat n (fun x => sumTuple n s (fun g => (f (finSnoc g x)) ^ t))) :=
          Nat.mul_le_mul_left _ hinner
      _ = (n ^ (t - 1) * (n ^ s) ^ (t - 1)) * sumFinNat n (fun x => sumTuple n s (fun g => (f (finSnoc g x)) ^ t)) :=
          (Nat.mul_assoc _ _ _).symm
      _ = (n ^ (s + 1)) ^ (t - 1) * sumFinNat n (fun x => sumTuple n s (fun g => (f (finSnoc g x)) ^ t)) := by
          rw [← Nat.mul_pow, Nat.mul_comm n (n ^ s), ← Nat.pow_succ]

/-- **THEOREM 2B — Universal Sidorenko Inequality for ALL Complete Bipartite Graphs `K_{s,t}` (`s, t >= 1`):**
    `(2|E|)^(s*t) ≤ n^(2*s*t - s - t) * hom(K_{s,t}, G)`. -/
theorem sidorenko_Kst {n : Nat} (G : SymGraph n) (s t : Nat) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    G.twiceEdges ^ (s * t) ≤ n ^ (2 * s * t - s - t) * homKst G s t := by
  have hstar := sidorenko_star G s hs
  have hstar_t : (G.twiceEdges ^ s) ^ t ≤ (n ^ (s - 1) * homStar G s) ^ t :=
    nat_pow_le_pow_left hstar t
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← sumTuple_tupleCodeg G s] at hstar_t
  have hpm := power_mean_tuple n s (tupleCodeg G s) t ht
  rw [← Nat.pow_mul] at hpm
  have hexp : (s - 1) * t + s * (t - 1) = 2 * s * t - s - t := by
    have hs1 : s = (s - 1) + 1 := by omega
    have ht1 : t = (t - 1) + 1 := by omega
    have hst1 : (s - 1) * t + t = s * t := by
      calc (s - 1) * t + t = (s - 1) * t + 1 * t := by rw [Nat.one_mul]
        _ = ((s - 1) + 1) * t := (Nat.add_mul _ _ _).symm
        _ = s * t := by rw [← hs1]
    have hst2 : s * (t - 1) + s = s * t := by
      calc s * (t - 1) + s = s * (t - 1) + s * 1 := by rw [Nat.mul_one]
        _ = s * ((t - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = s * t := by rw [← ht1]
    have h2st : 2 * s * t = s * t + s * t := by rw [Nat.mul_assoc, Nat.two_mul]
    omega
  calc G.twiceEdges ^ (s * t)
      ≤ n ^ ((s - 1) * t) * (sumTuple n s (tupleCodeg G s)) ^ t := hstar_t
    _ ≤ n ^ ((s - 1) * t) * (n ^ (s * (t - 1)) * homKst G s t) := Nat.mul_le_mul_left _ hpm
    _ = (n ^ ((s - 1) * t) * n ^ (s * (t - 1))) * homKst G s t := (Nat.mul_assoc _ _ _).symm
    _ = n ^ ((s - 1) * t + s * (t - 1)) * homKst G s t := by rw [← Nat.pow_add]
    _ = n ^ (2 * s * t - s - t) * homKst G s t := by rw [hexp]

/-! ### 4. Sidorenko for ALL Even Paths `P_{2k}` and ALL Even Cycles `C_{2k}` (`k >= 1`) -/

/-- Exact log-convexity of even walk counts: `w_{2m}^2 ≤ w_{2(m-1)} * w_{2(m+1)}`. -/
theorem walkCount_even_log_convex {n : Nat} (G : SymGraph n) (m : Nat) (hm : 1 ≤ m) :
    G.walkCount (2 * m) * G.walkCount (2 * m) ≤
    G.walkCount (2 * (m - 1)) * G.walkCount (2 * (m + 1)) := by
  have h1 : 2 * m = (m - 1) + (m + 1) := by omega
  have h2 : 2 * (m - 1) = (m - 1) + (m - 1) := by omega
  have h3 : 2 * (m + 1) = (m + 1) + (m + 1) := by omega
  rw [h1, h2, h3, G.walkCount_add, G.walkCount_add, G.walkCount_add]
  exact cauchy_schwarz_nat n (fun v => G.walkVec (m - 1) v) (fun v => G.walkVec (m + 1) v)

/-- Pure-`Nat` log-convexity ratio monotonicity: `w_2 * w_{2m} ≤ n * w_{2(m+1)}`. -/
theorem walkCount_even_ratio_mono {n : Nat} (G : SymGraph n) :
    ∀ m : Nat, G.walkCount 2 * G.walkCount (2 * m) ≤ n * G.walkCount (2 * (m + 1)) := by
  intro m
  induction m with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    rw [G.walkCount_zero, Nat.mul_comm]
    exact Nat.le_refl _
  | succ m ih =>
    cases Nat.eq_zero_or_pos (G.walkCount (2 * (m + 1))) with
    | inl hz =>
      rw [hz, Nat.mul_zero]
      exact Nat.zero_le _
    | inr hpos1 =>
      have hpos2 : 0 < G.walkCount (2 * m) ∨ G.walkCount 2 = 0 := by
        cases Nat.eq_zero_or_pos (G.walkCount (2 * m)) with
        | inl hz0 =>
          right
          have hlc0 := walkCount_even_log_convex G (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hsub, hz0, Nat.zero_mul] at hlc0
          have : G.walkCount (2 * (m + 1)) * G.walkCount (2 * (m + 1)) = 0 := Nat.eq_zero_of_le_zero hlc0
          have hpos_sq : 0 < G.walkCount (2 * (m + 1)) * G.walkCount (2 * (m + 1)) := Nat.mul_pos hpos1 hpos1
          omega
        | inr hp => exact Or.inl hp
      cases hpos2 with
      | inr hz2 => rw [hz2, Nat.zero_mul]; exact Nat.zero_le _
      | inl hpos0 =>
        have hlc := walkCount_even_log_convex G (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hsub] at hlc
        have hmul : (G.walkCount 2 * G.walkCount (2 * m)) * (G.walkCount (2 * (m + 1)) * G.walkCount (2 * (m + 1))) ≤
                    (n * G.walkCount (2 * (m + 1))) * (G.walkCount (2 * m) * G.walkCount (2 * (m + 2))) :=
          Nat.mul_le_mul ih hlc
        have hcancel_pos : 0 < G.walkCount (2 * m) * G.walkCount (2 * (m + 1)) := Nat.mul_pos hpos0 hpos1
        have hl : (G.walkCount 2 * G.walkCount (2 * m)) * (G.walkCount (2 * (m + 1)) * G.walkCount (2 * (m + 1))) =
                  (G.walkCount (2 * m) * G.walkCount (2 * (m + 1))) * (G.walkCount 2 * G.walkCount (2 * (m + 1))) := by
          simp only [Nat.mul_assoc]
          rw [Nat.mul_left_comm (G.walkCount 2) (G.walkCount (2 * m))]
          rw [Nat.mul_left_comm (G.walkCount 2) (G.walkCount (2 * (m + 1)))]
        have hr : (n * G.walkCount (2 * (m + 1))) * (G.walkCount (2 * m) * G.walkCount (2 * (m + 2))) =
                  (G.walkCount (2 * m) * G.walkCount (2 * (m + 1))) * (n * G.walkCount (2 * (m + 2))) := by
          simp only [Nat.mul_assoc]
          rw [Nat.mul_left_comm n (G.walkCount (2 * (m + 1)))]
          rw [Nat.mul_left_comm n (G.walkCount (2 * m))]
          rw [Nat.mul_left_comm (G.walkCount (2 * (m + 1))) (G.walkCount (2 * m))]
        rw [hl, hr] at hmul
        exact Nat.le_of_mul_le_mul_left hmul hcancel_pos

theorem walkCount_even_ge_pow {n : Nat} (G : SymGraph n) :
    ∀ k : Nat, 1 ≤ k → G.walkCount 2 ^ k ≤ n ^ (k - 1) * G.walkCount (2 * k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hih := ih hk1
      have hmono := walkCount_even_ratio_mono G (k + 1)
      calc G.walkCount 2 ^ (k + 2)
          = G.walkCount 2 ^ (k + 1) * G.walkCount 2 := Nat.pow_succ _ _
        _ ≤ (n ^ k * G.walkCount (2 * (k + 1))) * G.walkCount 2 := Nat.mul_le_mul_right _ hih
        _ = n ^ k * (G.walkCount 2 * G.walkCount (2 * (k + 1))) := by
            rw [Nat.mul_assoc, Nat.mul_comm (G.walkCount (2 * (k + 1))) (G.walkCount 2)]
        _ ≤ n ^ k * (n * G.walkCount (2 * (k + 2))) := Nat.mul_le_mul_left _ hmono
        _ = n ^ (k + 1) * G.walkCount (2 * (k + 2)) := by
            rw [← Nat.mul_assoc, ← Nat.pow_succ]

/-- **THEOREM 2C — Universal Sidorenko Inequality for ALL Even Paths `P_{2k}` (`k >= 1`):**
    `(2|E|)^(2k) ≤ n^(2k-1) * hom(P_{2k}, G)`. -/
theorem sidorenko_even_path {n : Nat} (G : SymGraph n) (k : Nat) (hk : 1 ≤ k) :
    G.twiceEdges ^ (2 * k) ≤ n ^ (2 * k - 1) * G.walkCount (2 * k) := by
  have h2 : G.twiceEdges ^ 2 ≤ n * G.walkCount 2 := by
    rw [Nat.pow_two, G.walkCount_two]
    exact sum_sq_ge_sq_sum_nat n (fun v => G.deg v)
  have h2k : (G.twiceEdges ^ 2) ^ k ≤ (n * G.walkCount 2) ^ k := nat_pow_le_pow_left h2 k
  rw [← Nat.pow_mul, Nat.mul_pow] at h2k
  have heven := walkCount_even_ge_pow G k hk
  have hexp : k + (k - 1) = 2 * k - 1 := by omega
  calc G.twiceEdges ^ (2 * k)
      ≤ n ^ k * G.walkCount 2 ^ k := h2k
    _ ≤ n ^ k * (n ^ (k - 1) * G.walkCount (2 * k)) := Nat.mul_le_mul_left _ heven
    _ = (n ^ k * n ^ (k - 1)) * G.walkCount (2 * k) := (Nat.mul_assoc _ _ _).symm
    _ = n ^ (2 * k - 1) * G.walkCount (2 * k) := by rw [← Nat.pow_add, hexp]

/-- Exact Frobenius-to-walk comparison (zero eigenvalues!): `w_{2k} ≤ n * tr(A^{2k})` for ALL `k`. -/
theorem walkCount_even_le_n_mul_tracePow {n : Nat} (G : SymGraph n) (k : Nat) :
    G.walkCount (2 * k) ≤ n * G.tracePow (2 * k) := by
  have h2k : 2 * k = k + k := Nat.two_mul k
  rw [h2k, G.walkCount_add, ← h2k, G.tracePow_even_eq_sum_sq]
  rw [← sumFinNat_mul_left]
  refine sumFinNat_le (fun u => ?_)
  rw [G.walkVec_eq_sum_adjPow k u]
  exact sum_sq_ge_sq_sum_nat n (fun v => G.adjPow k u v)

/-- **THEOREM 2D — Universal Sidorenko Inequality for ALL Even Cycles `C_{2k}` (`k >= 1`):**
    `(2|E|)^(2k) ≤ n^(2k) * hom(C_{2k}, G) = n^(2k) * tr(A^{2k})` (ZERO eigenvalues, ZERO reals!). -/
theorem sidorenko_even_cycle {n : Nat} (G : SymGraph n) (k : Nat) (hk : 1 ≤ k) :
    G.twiceEdges ^ (2 * k) ≤ n ^ (2 * k) * G.tracePow (2 * k) := by
  have hp := sidorenko_even_path G k hk
  have ht := walkCount_even_le_n_mul_tracePow G k
  have hexp : (2 * k - 1) + 1 = 2 * k := by omega
  calc G.twiceEdges ^ (2 * k)
      ≤ n ^ (2 * k - 1) * G.walkCount (2 * k) := hp
    _ ≤ n ^ (2 * k - 1) * (n * G.tracePow (2 * k)) := Nat.mul_le_mul_left _ ht
    _ = (n ^ (2 * k - 1) * n) * G.tracePow (2 * k) := (Nat.mul_assoc _ _ _).symm
    _ = n ^ (2 * k) * G.tracePow (2 * k) := by
        rw [← Nat.pow_succ]
        change n ^ (2 * k - 1 + 1) * _ = _
        rw [hexp]

/-! ### 5. Sidorenko for ALL Finite Trees `T` & Full Blakley–Roy Path Inequality (`ALL k >= 1`) -/

inductive RTree where
  | node : List RTree → RTree

def RTree.edges : RTree → Nat
  | RTree.node cs => edgesList cs
where
  edgesList : List RTree → Nat
    | [] => 0
    | c :: cs => 1 + c.edges + edgesList cs

/-- Rooted tree homomorphism count `hom_v(T, G)`: homomorphisms `T → G` mapping root to `v`. -/
def homTreeRooted {n : Nat} (G : SymGraph n) : RTree → Fin n → Nat
  | RTree.node cs, v => homChildren cs v
where
  homChildren : List RTree → Fin n → Nat
    | [], _ => 1
    | c :: cs, v =>
      sumFinNat n (fun u => G.adjNat v u * homTreeRooted G c u) * homChildren cs v

/-- Total tree homomorphism count `hom(T, G) = ∑_v hom_v(T, G)`. -/
def homTree {n : Nat} (G : SymGraph n) (T : RTree) : Nat :=
  sumFinNat n (fun v => homTreeRooted G T v)

/-- Path tree `P_k` with `k` edges (`k + 1` vertices). -/
def pathTree : Nat → RTree
  | 0 => RTree.node []
  | k + 1 => RTree.node [pathTree k]

theorem pathTree_edges (k : Nat) : (pathTree k).edges = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show 1 + (pathTree k).edges + 0 = k + 1
    rw [ih]; omega

theorem homTreeRooted_pathTree {n : Nat} (G : SymGraph n) (k : Nat) (v : Fin n) :
    homTreeRooted G (pathTree k) v = G.walkVec k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    show sumFinNat n (fun u => G.adjNat v u * homTreeRooted G (pathTree k) u) * 1 =
         sumFinNat n (fun u => G.adjNat v u * G.walkVec k u)
    rw [Nat.mul_one]
    exact sumFinNat_congr (fun u => by rw [ih u])

theorem homTree_pathTree_eq_walkCount {n : Nat} (G : SymGraph n) (k : Nat) :
    homTree G (pathTree k) = G.walkCount k :=
  sumFinNat_congr (fun v => homTreeRooted_pathTree G k v)

/-- Star tree `K_{1,k}` with `k` edges (`k + 1` vertices). -/
def starTree (k : Nat) : RTree :=
  RTree.node (List.replicate k (RTree.node []))

theorem starTree_edges (k : Nat) : (starTree k).edges = k := by
  unfold starTree
  show RTree.edges.edgesList (List.replicate k (RTree.node [])) = k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, RTree.edges.edgesList]
    rw [ih]
    show 1 + 0 + k = k + 1
    omega

theorem homTree_starTree_eq_homStar {n : Nat} (G : SymGraph n) (k : Nat) :
    homTree G (starTree k) = homStar G k := by
  unfold homTree homStar starTree
  refine sumFinNat_congr (fun v => ?_)
  show homTreeRooted.homChildren G (List.replicate k (RTree.node [])) v = G.deg v ^ k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, homTreeRooted.homChildren, Nat.pow_succ]
    rw [ih]
    have h1 : sumFinNat n (fun u => G.adjNat v u * homTreeRooted G (RTree.node []) u) = G.deg v := by
      rw [SymGraph.deg_eq_sum_adjNat]
      exact sumFinNat_congr (fun u => Nat.mul_one _)
    rw [h1, Nat.mul_comm]

/-! #### Pure-`Nat` Algebra for `Q.prodSelfPow` on Lists, Scaling, Concatenation, and Cartesian Products -/

theorem prodSelfPow_append (xs ys : List Nat) :
    Q.prodSelfPow (xs ++ ys) = Q.prodSelfPow xs * Q.prodSelfPow ys := by
  induction xs with
  | nil => simp [Q.prodSelfPow]
  | cons x xs ih =>
    simp only [List.cons_append, Q.prodSelfPow]
    rw [ih, Nat.mul_assoc]

theorem prodSelfPow_map_mul (c : Nat) (xs : List Nat) :
    Q.prodSelfPow (xs.map (fun x => c * x)) = c ^ (c * xs.sum) * (Q.prodSelfPow xs) ^ c := by
  induction xs with
  | nil => simp [Q.prodSelfPow]
  | cons x xs ih =>
    simp only [List.map_cons, Q.prodSelfPow, List.sum_cons]
    have h1 : (c * x) ^ (c * x) = c ^ (c * x) * (x ^ x) ^ c := by
      rw [Nat.mul_pow]
      congr 1
      rw [Nat.mul_comm, Nat.pow_mul]
    rw [ih, h1, Nat.mul_pow, Nat.mul_add, Nat.pow_add]
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm ((x ^ x) ^ c) (c ^ (c * xs.sum)) ((Q.prodSelfPow xs) ^ c)]

def cartMul (xs ys : List Nat) : List Nat :=
  xs.flatMap (fun x => ys.map (fun y => x * y))

theorem cartMul_length (xs ys : List Nat) :
    (cartMul xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cartMul]
  | cons x xs ih =>
    simp only [cartMul, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem list_sum_map_mul_left (c : Nat) (ys : List Nat) :
    (ys.map (fun y => c * y)).sum = c * ys.sum := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp [Nat.mul_add, ih]

theorem cartMul_sum (xs ys : List Nat) :
    (cartMul xs ys).sum = xs.sum * ys.sum := by
  induction xs with
  | nil => simp [cartMul]
  | cons x xs ih =>
    simp only [cartMul, List.flatMap_cons, List.sum_append, List.sum_cons] at ih ⊢
    rw [list_sum_map_mul_left, ih, Nat.add_mul]

theorem cartMul_pos {xs ys : List Nat} (hx : ∀ x ∈ xs, 0 < x) (hy : ∀ y ∈ ys, 0 < y) :
    ∀ z ∈ cartMul xs ys, 0 < z := by
  intro z hz
  simp only [cartMul, List.mem_flatMap, List.mem_map] at hz
  rcases hz with ⟨x, hxm, y, hym, rfl⟩
  exact Nat.mul_pos (hx x hxm) (hy y hym)

theorem prodSelfPow_cartMul (xs ys : List Nat) :
    Q.prodSelfPow (cartMul xs ys) = (Q.prodSelfPow xs) ^ ys.sum * (Q.prodSelfPow ys) ^ xs.sum := by
  induction xs with
  | nil => simp [cartMul, Q.prodSelfPow]
  | cons x xs ih =>
    simp only [cartMul, List.flatMap_cons, Q.prodSelfPow, List.sum_cons] at ih ⊢
    rw [prodSelfPow_append, prodSelfPow_map_mul, ih]
    rw [Nat.mul_pow, Nat.pow_add, ← Nat.pow_mul]
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm ((Q.prodSelfPow ys) ^ x) ((Q.prodSelfPow xs) ^ ys.sum) ((Q.prodSelfPow ys) ^ xs.sum)]

/-- Concatenate `f i` for all `i : Fin n`. -/
def concatFin : (n : Nat) → (Fin n → List Nat) → List Nat
  | 0, _ => []
  | n + 1, f => concatFin n (fun i => f i.castSucc) ++ f (Fin.last n)

theorem concatFin_length (n : Nat) (f : Fin n → List Nat) :
    (concatFin n f).length = sumFinNat n (fun i => (f i).length) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [concatFin, sumFinNat, List.length_append]
    rw [ih (fun i => f i.castSucc)]

theorem concatFin_sum (n : Nat) (f : Fin n → List Nat) :
    (concatFin n f).sum = sumFinNat n (fun i => (f i).sum) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [concatFin, sumFinNat, List.sum_append]
    rw [ih (fun i => f i.castSucc)]

theorem concatFin_pos {n : Nat} {f : Fin n → List Nat} (h : ∀ i, ∀ w ∈ f i, 0 < w) :
    ∀ w ∈ concatFin n f, 0 < w := by
  induction n with
  | zero => intro _ hw; cases hw
  | succ n ih =>
    intro w hw
    simp only [concatFin, List.mem_append] at hw
    cases hw with
    | inl h1 => exact ih (fun i => h i.castSucc) w h1
    | inr h2 => exact h (Fin.last n) w h2

theorem prodSelfPow_concatFin (n : Nat) (f : Fin n → List Nat) :
    Q.prodSelfPow (concatFin n f) = prodFinNat n (fun i => Q.prodSelfPow (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [concatFin, prodFinNat]
    rw [prodSelfPow_append, ih (fun i => f i.castSucc)]

/-! #### Markov Integer-Scaled Conditional Weights on Any Rooted Tree `T` -/

def degProd {n : Nat} (G : SymGraph n) : Nat :=
  prodFinNat n (fun v => if G.deg v = 0 then 1 else G.deg v)

theorem degProd_pos {n : Nat} (G : SymGraph n) : 0 < degProd G :=
  prodFinNat_pos (fun v => by
    by_cases h : G.deg v = 0
    · simp [h]
    · simp only [h, ite_false]; omega)

theorem deg_dvd_degProd {n : Nat} (G : SymGraph n) (v : Fin n) (hv : 0 < G.deg v) :
    G.deg v ∣ degProd G := by
  have h1 := dvd_prodFinNat (fun u => if G.deg u = 0 then 1 else G.deg u) v
  have hne : G.deg v ≠ 0 := by omega
  simp only [hne, ite_false] at h1
  exact h1

theorem deg_mul_div_degProd {n : Nat} (G : SymGraph n) (v : Fin n) (hv : 0 < G.deg v) :
    G.deg v * (degProd G / G.deg v) = degProd G :=
  Nat.mul_div_cancel' (deg_dvd_degProd G v hv)

theorem degProd_div_pos {n : Nat} (G : SymGraph n) (v : Fin n) (hv : 0 < G.deg v) :
    0 < degProd G / G.deg v := by
  have hmul := deg_mul_div_degProd G v hv
  have hpos := degProd_pos G
  cases Nat.eq_zero_or_pos (degProd G / G.deg v) with
  | inl hz => rw [hz, Nat.mul_zero] at hmul; omega
  | inr hp => exact hp

theorem deg_pos_of_adj {n : Nat} (G : SymGraph n) {u v : Fin n} (h : G.adj u v = true) :
    0 < G.deg u := by
  have hle := sumFinNat_single_le (fun w => G.adjNat u w) v
  have h1 : G.adjNat u v = 1 := by unfold SymGraph.adjNat; simp [h]
  rw [SymGraph.deg_eq_sum_adjNat]
  omega

/-- Pure-`Nat` degree-entropy factor `Q_G = ∏_v d(v)^{d(v)}` (note `0^0 = 1`). -/
def degSelfPowProd {n : Nat} (G : SymGraph n) : Nat :=
  prodFinNat n (fun v => (G.deg v) ^ (G.deg v))

theorem degSelfPowProd_pos {n : Nat} (G : SymGraph n) : 0 < degSelfPowProd G :=
  prodFinNat_pos (fun v => by
    cases hv : G.deg v with
    | zero => exact Nat.zero_lt_one
    | succ d => exact Nat.pow_pos (Nat.succ_pos d))

/-- Integer-scaled Markov weights for homomorphisms of `T` rooted at `v` (scaling factor `L = degProd G`). -/
def condWeights {n : Nat} (G : SymGraph n) : RTree → Fin n → List Nat
  | RTree.node cs, v => condWeightsChildren cs v
where
  condWeightsChildren : List RTree → Fin n → List Nat
    | [], _ => [1]
    | c :: cs, v =>
      let childList := concatFin n (fun u =>
        if G.adj v u then (condWeights G c u).map (fun w => (degProd G / G.deg v) * w) else [])
      cartMul childList (condWeightsChildren cs v)

/-- Combined structural induction theorem for `condWeights` on EVERY tree `T` and EVERY child list `cs`. -/
theorem condWeights_spec {n : Nat} (G : SymGraph n) :
    (∀ T : RTree,
      (∀ v : Fin n, 0 < G.deg v → (condWeights G T v).length = homTreeRooted G T v) ∧
      (∀ v : Fin n, 0 < G.deg v → (condWeights G T v).sum = degProd G ^ T.edges) ∧
      (∀ v : Fin n, 0 < G.deg v → ∀ w ∈ condWeights G T v, 0 < w) ∧
      (degSelfPowProd G ^ (T.edges * degProd G ^ T.edges) *
       prodFinNat n (fun v => Q.prodSelfPow (condWeights G T v) ^ G.deg v) =
       degProd G ^ (G.twiceEdges * T.edges * degProd G ^ T.edges))) ∧
    (∀ cs : List RTree,
      (∀ v : Fin n, 0 < G.deg v → (condWeights.condWeightsChildren G cs v).length = homTreeRooted.homChildren G cs v) ∧
      (∀ v : Fin n, 0 < G.deg v → (condWeights.condWeightsChildren G cs v).sum = degProd G ^ RTree.edges.edgesList cs) ∧
      (∀ v : Fin n, 0 < G.deg v → ∀ w ∈ condWeights.condWeightsChildren G cs v, 0 < w) ∧
      (degSelfPowProd G ^ (RTree.edges.edgesList cs * degProd G ^ RTree.edges.edgesList cs) *
       prodFinNat n (fun v => Q.prodSelfPow (condWeights.condWeightsChildren G cs v) ^ G.deg v) =
       degProd G ^ (G.twiceEdges * RTree.edges.edgesList cs * degProd G ^ RTree.edges.edgesList cs))) := by
  let L := degProd G
  let QG := degSelfPowProd G
  -- Prove mutually by recursion on RTree and List RTree!
  have hmut : ∀ T : RTree,
      (∀ v : Fin n, 0 < G.deg v → (condWeights G T v).length = homTreeRooted G T v) ∧
      (∀ v : Fin n, 0 < G.deg v → (condWeights G T v).sum = L ^ T.edges) ∧
      (∀ v : Fin n, 0 < G.deg v → ∀ w ∈ condWeights G T v, 0 < w) ∧
      (QG ^ (T.edges * L ^ T.edges) *
       prodFinNat n (fun v => Q.prodSelfPow (condWeights G T v) ^ G.deg v) =
       L ^ (G.twiceEdges * T.edges * L ^ T.edges)) := by
    intro T
    -- Define the list-level step helper cleanly
    have hstepList : ∀ cs : List RTree,
        (∀ c ∈ cs,
          (∀ v : Fin n, 0 < G.deg v → (condWeights G c v).length = homTreeRooted G c v) ∧
          (∀ v : Fin n, 0 < G.deg v → (condWeights G c v).sum = L ^ c.edges) ∧
          (∀ v : Fin n, 0 < G.deg v → ∀ w ∈ condWeights G c v, 0 < w) ∧
          (QG ^ (c.edges * L ^ c.edges) *
           prodFinNat n (fun v => Q.prodSelfPow (condWeights G c v) ^ G.deg v) =
           L ^ (G.twiceEdges * c.edges * L ^ c.edges))) →
        (∀ v : Fin n, 0 < G.deg v → (condWeights.condWeightsChildren G cs v).length = homTreeRooted.homChildren G cs v) ∧
        (∀ v : Fin n, 0 < G.deg v → (condWeights.condWeightsChildren G cs v).sum = L ^ RTree.edges.edgesList cs) ∧
        (∀ v : Fin n, 0 < G.deg v → ∀ w ∈ condWeights.condWeightsChildren G cs v, 0 < w) ∧
        (QG ^ (RTree.edges.edgesList cs * L ^ RTree.edges.edgesList cs) *
         prodFinNat n (fun v => Q.prodSelfPow (condWeights.condWeightsChildren G cs v) ^ G.deg v) =
         L ^ (G.twiceEdges * RTree.edges.edgesList cs * L ^ RTree.edges.edgesList cs)) := by
      intro cs hcs
      induction cs with
      | nil =>
        refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
        · intro _ _ w hw
          simp only [condWeights.condWeightsChildren, List.mem_singleton] at hw
          rw [hw]; exact Nat.zero_lt_one
        · simp only [RTree.edges.edgesList, Nat.zero_mul, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
                     condWeights.condWeightsChildren, Q.prodSelfPow, Nat.one_pow, prodFinNat_const]
      | cons c cs ih =>
        rcases hcs c (List.Mem.head _) with ⟨hclen, hcsum, hcpos, hcent⟩
        rcases ih (fun c' hc' => hcs c' (List.Mem.tail _ hc')) with ⟨hslen, hssum, hspos, hsent⟩
        let mc := c.edges
        let ms := RTree.edges.edgesList cs
        let childList : Fin n → List Nat := fun v =>
          concatFin n (fun u => if G.adj v u then (condWeights G c u).map (fun w => (L / G.deg v) * w) else [])
        -- Properties of childList v for deg v > 0
        have hCL_len : ∀ v : Fin n, 0 < G.deg v →
            (childList v).length = sumFinNat n (fun u => G.adjNat v u * homTreeRooted G c u) := by
          intro v _
          rw [concatFin_length]
          refine sumFinNat_congr (fun u => ?_)
          cases hadj : G.adj v u with
          | false => unfold SymGraph.adjNat; simp [hadj]
          | true =>
            have hu : 0 < G.deg u := deg_pos_of_adj G (G.symm v u ▸ hadj)
            unfold SymGraph.adjNat
            simp only [hadj, ite_true, List.length_map, Nat.one_mul]
            exact hclen u hu
        have hCL_sum : ∀ v : Fin n, 0 < G.deg v → (childList v).sum = L ^ (1 + mc) := by
          intro v hv
          rw [concatFin_sum]
          have hterm : sumFinNat n (fun u => (if G.adj v u then (condWeights G c u).map (fun w => (L / G.deg v) * w) else []).sum) =
                       sumFinNat n (fun u => G.adjNat v u * ((L / G.deg v) * L ^ mc)) := by
            refine sumFinNat_congr (fun u => ?_)
            cases hadj : G.adj v u with
            | false => unfold SymGraph.adjNat; simp [hadj]
            | true =>
              have hu : 0 < G.deg u := deg_pos_of_adj G (G.symm v u ▸ hadj)
              unfold SymGraph.adjNat
              simp only [hadj, ite_true, Nat.one_mul]
              rw [list_sum_map_mul_left, hcsum u hu]
          rw [hterm, sumFinNat_mul_right, ← SymGraph.deg_eq_sum_adjNat]
          rw [← Nat.mul_assoc, deg_mul_div_degProd G v hv]
          rw [Nat.add_comm 1 mc, Nat.pow_succ, Nat.mul_comm]
        have hCL_pos : ∀ v : Fin n, 0 < G.deg v → ∀ w ∈ childList v, 0 < w := by
          intro v hv
          refine concatFin_pos (fun u w hw => ?_)
          cases hadj : G.adj v u with
          | false => simp [hadj] at hw
          | true =>
            simp only [hadj, ite_true, List.mem_map] at hw
            rcases hw with ⟨w0, hw0, rfl⟩
            have hu : 0 < G.deg u := deg_pos_of_adj G (G.symm v u ▸ hadj)
            exact Nat.mul_pos (degProd_div_pos G v hv) (hcpos u hu w0 hw0)
        -- Key Markov identity for childList!
        have hCL_ent : QG ^ ((1 + mc) * L ^ (1 + mc)) *
                       prodFinNat n (fun v => Q.prodSelfPow (childList v) ^ G.deg v) =
                       L ^ (G.twiceEdges * (1 + mc) * L ^ (1 + mc)) := by
          -- For each v, compute Q.prodSelfPow (childList v) ^ G.deg v
          have hv_id : ∀ v : Fin n,
              (G.deg v ^ G.deg v) ^ (L ^ (1 + mc)) * Q.prodSelfPow (childList v) ^ G.deg v =
              L ^ (G.deg v * L ^ (1 + mc)) *
              prodFinNat n (fun u => (if G.adj v u then Q.prodSelfPow (condWeights G c u) ^ L else 1)) := by
            intro v
            cases Nat.eq_zero_or_pos (G.deg v) with
            | inl hv0 =>
              have hno : ∀ u, G.adj v u = false := by
                intro u
                cases hadj : G.adj v u with
                | false => rfl
                | true => exfalso; have := deg_pos_of_adj G hadj; omega
              rw [hv0]
              simp only [Nat.pow_zero, Nat.one_pow, Nat.one_mul, Nat.zero_mul]
              symm
              rw [prodFinNat_congr (g := fun _ => 1) (fun u => by simp [hno u])]
              rw [prodFinNat_const, Nat.one_pow]
            | inr hv =>
              rw [prodSelfPow_concatFin, ← prodFinNat_pow]
              have hstep_u : prodFinNat n (fun u =>
                  Q.prodSelfPow (if G.adj v u then (condWeights G c u).map (fun w => (L / G.deg v) * w) else []) ^ G.deg v) =
                  prodFinNat n (fun u =>
                    (if G.adj v u then (L / G.deg v) ^ (L * L ^ mc) else 1) *
                    (if G.adj v u then Q.prodSelfPow (condWeights G c u) ^ L else 1)) := by
                refine prodFinNat_congr (fun u => ?_)
                cases hadj : G.adj v u with
                | false => simp [Q.prodSelfPow]
                | true =>
                  have hu : 0 < G.deg u := deg_pos_of_adj G (G.symm v u ▸ hadj)
                  simp only [ite_true]
                  rw [prodSelfPow_map_mul, hcsum u hu, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
                  have he1 : (L / G.deg v) * L ^ mc * G.deg v = L * L ^ mc := by
                    rw [Nat.mul_right_comm, Nat.mul_comm (L / G.deg v) (G.deg v), deg_mul_div_degProd G v hv]
                  have he2 : (L / G.deg v) * G.deg v = L := by
                    rw [Nat.mul_comm, deg_mul_div_degProd G v hv]
                  rw [he1, he2]
              rw [hstep_u, prodFinNat_mul, ← Nat.mul_assoc]
              congr 1
              -- Now compute (d(v)^d(v))^(L^(1+mc)) * ∏_{u~v} (L/d(v))^(L * L^mc) = L^(d(v) * L^(1+mc))
              have hL1 : L * L ^ mc = L ^ (1 + mc) := by
                rw [Nat.add_comm 1 mc, Nat.pow_succ, Nat.mul_comm]
              rw [hL1]
              have hprod_div : prodFinNat n (fun u => if G.adj v u then (L / G.deg v) ^ (L ^ (1 + mc)) else 1) =
                               ((L / G.deg v) ^ (L ^ (1 + mc))) ^ G.deg v := by
                rw [SymGraph.deg_eq_sum_adjNat, ← prodFinNat_pow_exp]
                refine prodFinNat_congr (fun u => ?_)
                unfold SymGraph.adjNat
                cases G.adj v u <;> simp
              rw [hprod_div, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (L ^ (1 + mc)) (G.deg v)]
              rw [← Nat.mul_pow, deg_mul_div_degProd G v hv]
          -- Multiply hv_id over all v : Fin n!
          have hall_v : prodFinNat n (fun v => (G.deg v ^ G.deg v) ^ (L ^ (1 + mc)) * Q.prodSelfPow (childList v) ^ G.deg v) =
                        prodFinNat n (fun v => L ^ (G.deg v * L ^ (1 + mc)) *
                          prodFinNat n (fun u => if G.adj v u then Q.prodSelfPow (condWeights G c u) ^ L else 1)) :=
            prodFinNat_congr hv_id
          rw [prodFinNat_mul, prodFinNat_mul, prodFinNat_pow] at hall_v
          -- Simplify RHS first factor: ∏_v L^(d(v) * L^(1+mc)) = L^(2e * L^(1+mc))
          have hr1 : prodFinNat n (fun v => L ^ (G.deg v * L ^ (1 + mc))) = L ^ (G.twiceEdges * L ^ (1 + mc)) := by
            rw [prodFinNat_pow_exp, sumFinNat_mul_right]
            rfl
          -- Simplify RHS second factor by Fubini (prodFinNat_comm):
          have hr2 : prodFinNat n (fun v => prodFinNat n (fun u => if G.adj v u then Q.prodSelfPow (condWeights G c u) ^ L else 1)) =
                     (prodFinNat n (fun u => Q.prodSelfPow (condWeights G c u) ^ G.deg u)) ^ L := by
            rw [prodFinNat_comm, ← prodFinNat_pow]
            refine prodFinNat_congr (fun u => ?_)
            have hdeg_u : G.deg u = sumFinNat n (fun v => G.adjNat v u) := by
              rw [SymGraph.deg_eq_sum_adjNat]
              refine sumFinNat_congr (fun v => ?_)
              unfold SymGraph.adjNat; simp only [G.symm u v]
            rw [← Nat.pow_mul, Nat.mul_comm (G.deg u) L, Nat.pow_mul, hdeg_u, ← prodFinNat_pow_exp]
            refine prodFinNat_congr (fun v => ?_)
            unfold SymGraph.adjNat
            cases G.adj v u <;> simp
          rw [hr1, hr2] at hall_v
          -- Multiply hall_v by QG^(mc * L^(1+mc)) and use hcent^L!
          have hcent_L : QG ^ (mc * L ^ (1 + mc)) *
                         (prodFinNat n (fun u => Q.prodSelfPow (condWeights G c u) ^ G.deg u)) ^ L =
                         L ^ (G.twiceEdges * mc * L ^ (1 + mc)) := by
            have hpow := congrArg (fun x => x ^ L) hcent
            rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
            have hL1 : L ^ mc * L = L ^ (1 + mc) := by
              rw [Nat.add_comm 1 mc, Nat.pow_succ]
            rw [Nat.mul_assoc mc (L ^ mc) L, Nat.mul_assoc (G.twiceEdges * mc) (L ^ mc) L, hL1] at hpow
            exact hpow
          have hQG_split : QG ^ ((1 + mc) * L ^ (1 + mc)) =
                           QG ^ (mc * L ^ (1 + mc)) * QG ^ (L ^ (1 + mc)) := by
            rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          have hL_split : L ^ (G.twiceEdges * (1 + mc) * L ^ (1 + mc)) =
                          L ^ (G.twiceEdges * L ^ (1 + mc)) * L ^ (G.twiceEdges * mc * L ^ (1 + mc)) := by
            rw [← Nat.pow_add]
            congr 1
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
          change QG ^ (L ^ (1 + mc)) * prodFinNat n (fun v => Q.prodSelfPow (childList v) ^ G.deg v) = _ at hall_v
          rw [hQG_split, Nat.mul_assoc, hall_v]
          rw [Nat.mul_left_comm (QG ^ (mc * L ^ (1 + mc))) (L ^ (G.twiceEdges * L ^ (1 + mc)))]
          rw [hcent_L, hL_split]
        -- Now combine childList and condWeightsChildren cs via cartMul!
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v hv
          show (cartMul (childList v) (condWeights.condWeightsChildren G cs v)).length =
               sumFinNat n (fun u => G.adjNat v u * homTreeRooted G c u) * homTreeRooted.homChildren G cs v
          rw [cartMul_length, hCL_len v hv, hslen v hv]
        · intro v hv
          show (cartMul (childList v) (condWeights.condWeightsChildren G cs v)).sum = L ^ (1 + mc + ms)
          rw [cartMul_sum, hCL_sum v hv, hssum v hv, ← Nat.pow_add]
        · intro v hv
          exact cartMul_pos (hCL_pos v hv) (hspos v hv)
        · -- Combine hCL_ent and hsent!
          have hprod_comb :
              prodFinNat n (fun v => Q.prodSelfPow (cartMul (childList v) (condWeights.condWeightsChildren G cs v)) ^ G.deg v) =
              (prodFinNat n (fun v => Q.prodSelfPow (childList v) ^ G.deg v)) ^ (L ^ ms) *
              (prodFinNat n (fun v => Q.prodSelfPow (condWeights.condWeightsChildren G cs v) ^ G.deg v)) ^ (L ^ (1 + mc)) := by
            rw [← prodFinNat_pow, ← prodFinNat_pow, ← prodFinNat_mul]
            refine prodFinNat_congr (fun v => ?_)
            cases Nat.eq_zero_or_pos (G.deg v) with
            | inl hv0 => simp [hv0]
            | inr hv =>
              rw [prodSelfPow_cartMul, hCL_sum v hv, hssum v hv, Nat.mul_pow]
              rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
              rw [Nat.mul_comm (L ^ ms) (G.deg v), Nat.mul_comm (L ^ (1 + mc)) (G.deg v)]
          show QG ^ ((1 + mc + ms) * L ^ (1 + mc + ms)) *
               prodFinNat n (fun v => Q.prodSelfPow (cartMul (childList v) (condWeights.condWeightsChildren G cs v)) ^ G.deg v) =
               L ^ (G.twiceEdges * (1 + mc + ms) * L ^ (1 + mc + ms))
          rw [hprod_comb]
          have hCL_pow := congrArg (fun x => x ^ (L ^ ms)) hCL_ent
          have hs_pow := congrArg (fun x => x ^ (L ^ (1 + mc))) hsent
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hCL_pow hs_pow
          have hLadd : L ^ (1 + mc) * L ^ ms = L ^ (1 + mc + ms) := (Nat.pow_add L (1 + mc) ms).symm
          have hLadd' : L ^ ms * L ^ (1 + mc) = L ^ (1 + mc + ms) := by rw [Nat.mul_comm, hLadd]
          rw [Nat.mul_assoc (1 + mc) (L ^ (1 + mc)) (L ^ ms), Nat.mul_assoc (G.twiceEdges * (1 + mc)) (L ^ (1 + mc)) (L ^ ms), hLadd] at hCL_pow
          rw [Nat.mul_assoc ms (L ^ ms) (L ^ (1 + mc)), Nat.mul_assoc (G.twiceEdges * ms) (L ^ ms) (L ^ (1 + mc)), hLadd'] at hs_pow
          have hmul :
              (QG ^ ((1 + mc) * L ^ (1 + mc + ms)) * (prodFinNat n (fun v => Q.prodSelfPow (childList v) ^ G.deg v)) ^ L ^ ms) *
              (QG ^ (ms * L ^ (1 + mc + ms)) * (prodFinNat n (fun v => Q.prodSelfPow (condWeights.condWeightsChildren G cs v) ^ G.deg v)) ^ L ^ (1 + mc)) =
              L ^ (G.twiceEdges * (1 + mc) * L ^ (1 + mc + ms)) * L ^ (G.twiceEdges * ms * L ^ (1 + mc + ms)) := by
            rw [hCL_pow, hs_pow]
          -- Rearrange LHS and RHS of hmul!
          have hlhs : (QG ^ ((1 + mc) * L ^ (1 + mc + ms)) * (prodFinNat n (fun v => Q.prodSelfPow (childList v) ^ G.deg v)) ^ L ^ ms) *
                      (QG ^ (ms * L ^ (1 + mc + ms)) * (prodFinNat n (fun v => Q.prodSelfPow (condWeights.condWeightsChildren G cs v) ^ G.deg v)) ^ L ^ (1 + mc)) =
                      QG ^ ((1 + mc + ms) * L ^ (1 + mc + ms)) *
                      ((prodFinNat n (fun v => Q.prodSelfPow (childList v) ^ G.deg v)) ^ L ^ ms *
                       (prodFinNat n (fun v => Q.prodSelfPow (condWeights.condWeightsChildren G cs v) ^ G.deg v)) ^ L ^ (1 + mc)) := by
            have hQG_add : QG ^ ((1 + mc) * L ^ (1 + mc + ms)) * QG ^ (ms * L ^ (1 + mc + ms)) =
                           QG ^ ((1 + mc + ms) * L ^ (1 + mc + ms)) := by
              rw [← Nat.pow_add, ← Nat.add_mul]
            rw [← hQG_add]
            simp only [Nat.mul_assoc]
            congr 1
            rw [Nat.mul_left_comm ((prodFinNat n (fun v => Q.prodSelfPow (childList v) ^ G.deg v)) ^ L ^ ms) (QG ^ (ms * L ^ (1 + mc + ms)))]
          have hrhs : L ^ (G.twiceEdges * (1 + mc) * L ^ (1 + mc + ms)) * L ^ (G.twiceEdges * ms * L ^ (1 + mc + ms)) =
                      L ^ (G.twiceEdges * (1 + mc + ms) * L ^ (1 + mc + ms)) := by
            rw [← Nat.pow_add]
            congr 1
            rw [← Nat.add_mul, ← Nat.mul_add]
          rw [hlhs, hrhs] at hmul
          exact hmul
    -- Complete the structural recursion on `T` using `RTree.rec`!
    refine RTree.rec (motive_1 := fun T =>
      (∀ v : Fin n, 0 < G.deg v → (condWeights G T v).length = homTreeRooted G T v) ∧
      (∀ v : Fin n, 0 < G.deg v → (condWeights G T v).sum = L ^ T.edges) ∧
      (∀ v : Fin n, 0 < G.deg v → ∀ w ∈ condWeights G T v, 0 < w) ∧
      (QG ^ (T.edges * L ^ T.edges) *
       prodFinNat n (fun v => Q.prodSelfPow (condWeights G T v) ^ G.deg v) =
       L ^ (G.twiceEdges * T.edges * L ^ T.edges)))
      (motive_2 := fun cs => ∀ c ∈ cs,
        (∀ v : Fin n, 0 < G.deg v → (condWeights G c v).length = homTreeRooted G c v) ∧
        (∀ v : Fin n, 0 < G.deg v → (condWeights G c v).sum = L ^ c.edges) ∧
        (∀ v : Fin n, 0 < G.deg v → ∀ w ∈ condWeights G c v, 0 < w) ∧
        (QG ^ (c.edges * L ^ c.edges) *
         prodFinNat n (fun v => Q.prodSelfPow (condWeights G c v) ^ G.deg v) =
         L ^ (G.twiceEdges * c.edges * L ^ c.edges)))
      (fun cs ih => hstepList cs ih)
      (fun _ hc => by cases hc)
      (fun c cs ihc ihcs c' hc' => by
        cases hc' with
        | head => exact ihc
        | tail _ hct => exact ihcs c' hct) T
  refine ⟨hmut, fun cs => ?_⟩
  have hT := hmut (RTree.node cs)
  exact hT

theorem homTreeRooted_zero_of_deg_zero {n : Nat} (G : SymGraph n) (T : RTree)
    (hT : 1 ≤ T.edges) (v : Fin n) (hv : G.deg v = 0) :
    homTreeRooted G T v = 0 := by
  cases T with
  | node cs =>
    cases cs with
    | nil => simp [RTree.edges, RTree.edges.edgesList] at hT
    | cons c cs =>
      show sumFinNat n (fun u => G.adjNat v u * homTreeRooted G c u) * homTreeRooted.homChildren G cs v = 0
      have h0 : sumFinNat n (fun u => G.adjNat v u * homTreeRooted G c u) = 0 := by
        rw [sumFinNat_eq_zero_iff]
        intro u
        cases hadj : G.adj v u with
        | false => unfold SymGraph.adjNat; simp [hadj]
        | true => exfalso; have := deg_pos_of_adj G hadj; omega
      rw [h0, Nat.zero_mul]

/-- Pure-`Nat` degree-entropy bound: `(2|E|)^(2|E|) ≤ n^(2|E|) * ∏_v d(v)^{d(v)}`. -/
theorem degSelfPowProd_lower_bound {n : Nat} (G : SymGraph n) :
    G.twiceEdges ^ G.twiceEdges ≤ n ^ G.twiceEdges * degSelfPowProd G := by
  let ws : List Nat := concatFin n (fun v => if 0 < G.deg v then [G.deg v] else [])
  have hws_pos : ∀ w ∈ ws, 0 < w := by
    refine concatFin_pos (fun v w hw => ?_)
    by_cases hv : 0 < G.deg v
    · simp only [hv, ite_true, List.mem_singleton] at hw; rw [hw]; exact hv
    · simp [hv] at hw
  have hws_sum : ws.sum = G.twiceEdges := by
    rw [concatFin_sum]
    unfold SymGraph.twiceEdges
    refine sumFinNat_congr (fun v => ?_)
    by_cases hv : 0 < G.deg v
    · simp [hv]
    · simp only [hv, ite_false, List.sum_nil]; omega
  have hws_len : ws.length ≤ n := by
    rw [concatFin_length]
    have hle : sumFinNat n (fun v => (if 0 < G.deg v then [G.deg v] else []).length) ≤ sumFinNat n (fun _ => 1) :=
      sumFinNat_le (fun v => by by_cases hv : 0 < G.deg v <;> simp [hv])
    rw [sumFinNat_const, Nat.mul_one] at hle
    exact hle
  have hws_prod : Q.prodSelfPow ws = degSelfPowProd G := by
    rw [prodSelfPow_concatFin]
    unfold degSelfPowProd
    refine prodFinNat_congr (fun v => ?_)
    by_cases hv : 0 < G.deg v
    · simp [hv, Q.prodSelfPow]
    · have hv0 : G.deg v = 0 := by omega
      simp [hv0, Q.prodSelfPow]
  have hmain := Q.prod_self_pow_mul_len_pow_ge_sum_pow ws hws_pos
  rw [hws_sum, hws_prod] at hmain
  exact Nat.le_trans hmain (Nat.mul_le_mul_right _ (nat_pow_le_pow_left hws_len G.twiceEdges))

/-- **THEOREM 2E — Universal Sidorenko Inequality for ALL Finite Trees `T` (`|E(T)| >= 1`):**
    For EVERY finite tree `T` with `m = T.edges ≥ 1` edges and EVERY finite symmetric graph `G` on `Fin n`:
    `(2|E|)^m ≤ n^(m - 1) * hom(T, G)`.
    (100% pure-`Nat` / choice-free `Q`, ZERO logs, ZERO reals, ZERO `Classical.choice`!) -/
theorem sidorenko_all_trees {n : Nat} (G : SymGraph n) (T : RTree) (hT : 1 ≤ T.edges) :
    G.twiceEdges ^ T.edges ≤ n ^ (T.edges - 1) * homTree G T := by
  cases Nat.eq_zero_or_pos G.twiceEdges with
  | inl he0 =>
    rw [he0, Nat.zero_pow hT]
    exact Nat.zero_le _
  | inr hepos =>
    let L := degProd G
    let QG := degSelfPowProd G
    let m := T.edges
    have hLpos : 0 < L := degProd_pos G
    have hLm_pos : 0 < L ^ m := Nat.pow_pos hLpos
    rcases (condWeights_spec G).1 T with ⟨hlen, hsum, hpos, hent⟩
    let totalW : List Nat := concatFin n (fun v =>
      if 0 < G.deg v then (condWeights G T v).map (fun w => G.deg v * w) else [])
    have htot_pos : ∀ w ∈ totalW, 0 < w := by
      refine concatFin_pos (fun v w hw => ?_)
      by_cases hv : 0 < G.deg v
      · simp only [hv, ite_true, List.mem_map] at hw
        rcases hw with ⟨w0, hw0, rfl⟩
        exact Nat.mul_pos hv (hpos v hv w0 hw0)
      · simp [hv] at hw
    have htot_len : totalW.length = homTree G T := by
      rw [concatFin_length]
      unfold homTree
      refine sumFinNat_congr (fun v => ?_)
      by_cases hv : 0 < G.deg v
      · simp only [hv, ite_true, List.length_map]
        exact hlen v hv
      · have hv0 : G.deg v = 0 := by omega
        simp only [hv, ite_false, List.length_nil]
        exact (homTreeRooted_zero_of_deg_zero G T hT v hv0).symm
    have htot_sum : totalW.sum = G.twiceEdges * L ^ m := by
      rw [concatFin_sum]
      unfold SymGraph.twiceEdges
      rw [← sumFinNat_mul_right]
      refine sumFinNat_congr (fun v => ?_)
      by_cases hv : 0 < G.deg v
      · simp only [hv, ite_true]
        rw [list_sum_map_mul_left, hsum v hv]
      · have hv0 : G.deg v = 0 := by omega
        simp [hv0]
    have htot_prod : QG ^ ((m - 1) * L ^ m) * Q.prodSelfPow totalW = L ^ (G.twiceEdges * m * L ^ m) := by
      rw [prodSelfPow_concatFin]
      have hterm : prodFinNat n (fun v => Q.prodSelfPow (if 0 < G.deg v then (condWeights G T v).map (fun w => G.deg v * w) else [])) =
                   QG ^ (L ^ m) * prodFinNat n (fun v => Q.prodSelfPow (condWeights G T v) ^ G.deg v) := by
        unfold QG degSelfPowProd
        rw [← prodFinNat_pow, ← prodFinNat_mul]
        refine prodFinNat_congr (fun v => ?_)
        by_cases hv : 0 < G.deg v
        · simp only [hv, ite_true]
          rw [prodSelfPow_map_mul, hsum v hv, ← Nat.pow_mul]
        · have hv0 : G.deg v = 0 := by omega
          simp [hv0, Q.prodSelfPow]
      rw [hterm, ← Nat.mul_assoc, ← Nat.pow_add]
      have hexp : (m - 1) * L ^ m + L ^ m = m * L ^ m := by
        calc (m - 1) * L ^ m + L ^ m = (m - 1) * L ^ m + 1 * L ^ m := by rw [Nat.one_mul]
          _ = ((m - 1) + 1) * L ^ m := (Nat.add_mul _ _ _).symm
          _ = m * L ^ m := by congr 1; omega
      rw [hexp]
      exact hent
    -- Apply pure-Nat master inequality S^S ≤ H^S * P to totalW!
    have hamgm := Q.prod_self_pow_mul_len_pow_ge_sum_pow totalW htot_pos
    rw [htot_len, htot_sum] at hamgm
    -- Multiply by QG^((m - 1) * L^m)
    have hmul := Nat.mul_le_mul_left (QG ^ ((m - 1) * L ^ m)) hamgm
    rw [Nat.mul_left_comm (QG ^ ((m - 1) * L ^ m)) (homTree G T ^ (G.twiceEdges * L ^ m)), htot_prod] at hmul
    -- Expand (2e * L^m)^(2e * L^m) = (2e)^(2e * L^m) * L^(2e * m * L^m)
    have hlhs_exp : (G.twiceEdges * L ^ m) ^ (G.twiceEdges * L ^ m) =
                    G.twiceEdges ^ (G.twiceEdges * L ^ m) * L ^ (G.twiceEdges * m * L ^ m) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      congr 2
      rw [Nat.mul_left_comm m G.twiceEdges (L ^ m), ← Nat.mul_assoc]
    rw [hlhs_exp] at hmul
    have hmul_rearr : (QG ^ ((m - 1) * L ^ m) * G.twiceEdges ^ (G.twiceEdges * L ^ m)) * L ^ (G.twiceEdges * m * L ^ m) ≤
                      (homTree G T ^ (G.twiceEdges * L ^ m)) * L ^ (G.twiceEdges * m * L ^ m) := by
      rw [Nat.mul_assoc]
      exact hmul
    have hcancel := Nat.le_of_mul_le_mul_right hmul_rearr (Nat.pow_pos hLpos)
    -- Rewrite both sides as (·)^(L^m) and take L^m-th root!
    have hl_pow : QG ^ ((m - 1) * L ^ m) * G.twiceEdges ^ (G.twiceEdges * L ^ m) =
                  (QG ^ (m - 1) * G.twiceEdges ^ G.twiceEdges) ^ (L ^ m) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    have hr_pow : homTree G T ^ (G.twiceEdges * L ^ m) = (homTree G T ^ G.twiceEdges) ^ (L ^ m) :=
      Nat.pow_mul _ _ _
    rw [hl_pow, hr_pow] at hcancel
    have hroot1 : QG ^ (m - 1) * G.twiceEdges ^ G.twiceEdges ≤ homTree G T ^ G.twiceEdges :=
      nat_le_of_pow_le_pow hLm_pos hcancel
    -- Now combine with degSelfPowProd_lower_bound: (2e)^(2e) ≤ n^(2e) * QG!
    have hdeg := degSelfPowProd_lower_bound G
    have hdeg_m1 : (G.twiceEdges ^ G.twiceEdges) ^ (m - 1) ≤ (n ^ G.twiceEdges * QG) ^ (m - 1) :=
      nat_pow_le_pow_left hdeg (m - 1)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hdeg_m1
    have hcomb : (G.twiceEdges ^ m) ^ G.twiceEdges ≤ (n ^ (m - 1) * homTree G T) ^ G.twiceEdges := by
      have hm_eq : G.twiceEdges * (m - 1) + G.twiceEdges = m * G.twiceEdges := by
        calc G.twiceEdges * (m - 1) + G.twiceEdges
            = G.twiceEdges * (m - 1) + G.twiceEdges * 1 := by rw [Nat.mul_one]
          _ = G.twiceEdges * ((m - 1) + 1) := (Nat.mul_add _ _ _).symm
          _ = G.twiceEdges * m := by congr 1; omega
          _ = m * G.twiceEdges := Nat.mul_comm _ _
      calc (G.twiceEdges ^ m) ^ G.twiceEdges
          = G.twiceEdges ^ (m * G.twiceEdges) := (Nat.pow_mul _ _ _).symm
        _ = G.twiceEdges ^ (G.twiceEdges * (m - 1)) * G.twiceEdges ^ G.twiceEdges := by
            rw [← hm_eq, Nat.pow_add]
        _ ≤ (n ^ (G.twiceEdges * (m - 1)) * QG ^ (m - 1)) * G.twiceEdges ^ G.twiceEdges :=
            Nat.mul_le_mul_right _ hdeg_m1
        _ = n ^ (G.twiceEdges * (m - 1)) * (QG ^ (m - 1) * G.twiceEdges ^ G.twiceEdges) :=
            Nat.mul_assoc _ _ _
        _ ≤ n ^ (G.twiceEdges * (m - 1)) * homTree G T ^ G.twiceEdges :=
            Nat.mul_le_mul_left _ hroot1
        _ = (n ^ (m - 1) * homTree G T) ^ G.twiceEdges := by
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (m - 1) G.twiceEdges]
    exact nat_le_of_pow_le_pow hepos hcomb

/-- **THEOREM 2F — Full Blakley–Roy Path Inequality (`sidorenko_path_all_k`, ALL `k >= 1`, even AND odd!):**
    For EVERY `k ≥ 1` and EVERY finite symmetric graph `G` on `Fin n`,
    `(2|E|)^k ≤ n^(k - 1) * hom(P_k, G)`. -/
theorem sidorenko_path_all_k {n : Nat} (G : SymGraph n) (k : Nat) (hk : 1 ≤ k) :
    G.twiceEdges ^ k ≤ n ^ (k - 1) * G.walkCount k := by
  have h := sidorenko_all_trees G (pathTree k) (by rw [pathTree_edges]; exact hk)
  rw [pathTree_edges, homTree_pathTree_eq_walkCount] at h
  exact h

/-- Direct corollary: `P_3` Sidorenko (`(2|E|)^3 ≤ n^2 * hom(P_3, G)`). -/
theorem sidorenko_path_P3 {n : Nat} (G : SymGraph n) :
    G.twiceEdges ^ 3 ≤ n ^ 2 * G.walkCount 3 :=
  sidorenko_path_all_k G 3 (by decide)

end ExtremalQuasirandom
