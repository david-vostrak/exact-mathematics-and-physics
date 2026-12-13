-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Log-Sum Inequality, Data Processing Inequality and the Markov-Chain H-Theorem over `Nat`

Core Lean 4 (`Init` only). Relative-entropy statements are proved in exact
multiplicative form over `Nat`, by clearing denominators into integer power products.

1. Integer AM–GM by Muirhead pair replacement (`integer_am_gm_weak`, `integer_am_gm_strict`).
2. Integer log-sum inequality (`exact_integer_log_sum_weak`, `exact_integer_log_sum_strict`,
   `exact_integer_log_sum_eq_iff`): for `a, b : Fin k → Nat` with `∀ i, 0 < a i → 0 < b i`,
   `A = ∑ a_i`, `B = ∑ b_i`, `A ^ A * ∏ b_i ^ a_i ≤ B ^ A * ∏ a_i ^ a_i`, strict iff
   `∃ i, a i * B ≠ b i * A`. Zero entries are allowed (`0 ^ 0 = 1`).
3. Data processing inequality for integer-scaled column-stochastic channels
   (`markov_dpi_weak`, `markov_dpi_strict`, `coarse_graining_dpi_weak`,
   `coarse_graining_dpi_strict`): the multiplicative form of
   `D_KL(Tp ‖ Tq) ≤ D_KL(p ‖ q)`, strict whenever one output mixes two inputs with
   distinct likelihood ratios.
4. Markov-chain H-theorem (`detailed_balance_implies_stationary`,
   `markov_h_theorem_weak`, `markov_h_theorem_strict`,
   `markov_h_theorem_multistep`, `markov_h_theorem_equilibrium_floor`): for a finite
   Markov chain with positive stationary vector `π` (in particular any chain in detailed
   balance), relative entropy to `π` is non-increasing at every step, bounded below by
   the equilibrium floor, and strictly decreasing under the stated mixing condition.
   This is the Markov-chain H-theorem, not Boltzmann's kinetic H-theorem for a gas.
5. Doubly stochastic kernels, T-transforms and Robin-Hood transfers increase Shannon
   entropy (`doubly_stochastic_shannon_entropy_*`, `t_transform_shannon_entropy_strict`,
   `robin_hood_*`, `uniform_maximizes_shannon_entropy`).
6. Concrete witnesses, including a 3-state detailed-balance chain with stationary vector
   `(4, 2, 1)` and strict contraction at two consecutive steps.

Scope: finite state spaces and integer-scaled kernels only; no continuous-time dynamics
and no limit theorems.
-/

namespace DiscreteMath.Thermo.LogSumDpiHTheorem

/-! ## Section 1: Elementary `Nat`, `List`, and `Fin` Sum/Product Infrastructure -/

/-- Exact sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Exact product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Sum of `f : Fin k → Nat`. -/
def sumFinNat : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumFinNat k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

/-- Product of `f : Fin k → Nat`. -/
def prodFinNat : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 1
  | k + 1, f => prodFinNat k (fun i => f i.castSucc) * f ⟨k, Nat.lt_succ_self k⟩

/-- Weighted power product `∏_i (base i) ^ (exp i)`. -/
def prodPowFin (k : Nat) (base exp : Fin k → Nat) : Nat :=
  prodFinNat k (fun i => base i ^ exp i)

/-- Flattened list of `exp i` copies of `val i` across `i : Fin k`. -/
def expandWeightedList : (k : Nat) → (Fin k → Nat) → (Fin k → Nat) → List Nat
  | 0, _, _ => []
  | k + 1, exp, val =>
      expandWeightedList k (fun i => exp i.castSucc) (fun i => val i.castSucc) ++
        List.replicate (exp ⟨k, Nat.lt_succ_self k⟩) (val ⟨k, Nat.lt_succ_self k⟩)

theorem nat_pow_pos {x : Nat} (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hx

theorem nat_pow_lt_pow_left {x y : Nat} (hxy : x < y) :
    ∀ {n : Nat}, 0 < n → x ^ n < y ^ n := by
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    induction k with
    | zero => simpa using hxy
    | succ m ih =>
      rw [Nat.pow_succ x (m + 1), Nat.pow_succ y (m + 1)]
      have h1 : x ^ (m + 1) * x ≤ x ^ (m + 1) * y :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hxy)
      have h2 : x ^ (m + 1) * y < y ^ (m + 1) * y :=
        Nat.mul_lt_mul_of_pos_right ih (by omega)
      exact Nat.lt_of_le_of_lt h1 h2

theorem nat_pow_le_pow_left {x y : Nat} (hxy : x ≤ y) :
    ∀ n : Nat, x ^ n ≤ y ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ x k, Nat.pow_succ y k]
    exact Nat.mul_le_mul ih hxy

theorem nat_lt_of_pow_lt_pow_left {x y n : Nat} (h : x ^ n < y ^ n) : x < y := by
  rcases Nat.lt_or_ge x y with hlt | hge
  · exact hlt
  · have hle : y ^ n ≤ x ^ n := nat_pow_le_pow_left hge n
    omega

theorem nat_le_of_mul_le_mul_left {k a b : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hgt | hle
  · have hlt : k * b < k * a := Nat.mul_lt_mul_of_pos_left hgt hk
    omega
  · exact hle

theorem nat_le_of_mul_le_mul_right {k a b : Nat} (hk : 0 < k) (h : a * k ≤ b * k) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hgt | hle
  · have hlt : b * k < a * k := Nat.mul_lt_mul_of_pos_right hgt hk
    omega
  · exact hle

theorem nat_lt_of_mul_lt_mul_left {k a b : Nat} (h : k * a < k * b) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · have hle : k * b ≤ k * a := Nat.mul_le_mul_left k hge
    omega

theorem nat_lt_of_mul_lt_mul_right {k a b : Nat} (h : a * k < b * k) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · have hle : b * k ≤ a * k := Nat.mul_le_mul_right k hge
    omega

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [List.cons_append, listSum]
    rw [ih]; omega

theorem listProd_append (xs ys : List Nat) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x rest ih =>
    simp only [List.cons_append, listProd]
    rw [ih, Nat.mul_assoc]

theorem listSum_replicate (n a : Nat) :
    listSum (List.replicate n a) = n * a := by
  induction n with
  | zero => simp [listSum]
  | succ k ih =>
    simp only [List.replicate_succ, listSum]
    rw [ih, Nat.succ_mul]
    omega

theorem listProd_replicate (n a : Nat) :
    listProd (List.replicate n a) = a ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, listProd]
    rw [ih, Nat.pow_succ, Nat.mul_comm]

theorem listProd_pos {xs : List Nat} (hpos : ∀ x ∈ xs, 0 < x) : 0 < listProd xs := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    simp only [listProd]
    exact Nat.mul_pos (hpos x (List.Mem.head rest))
      (ih (fun y hy => hpos y (List.Mem.tail x hy)))

/-- Constructive decidable dichotomy on a list. -/
theorem list_all_or_exists_not (p : Nat → Bool) (xs : List Nat) :
    (∀ x ∈ xs, p x = true) ∨ (∃ x ∈ xs, p x = false) := by
  induction xs with
  | nil =>
    left
    intro _ h
    cases h
  | cons x rest ih =>
    cases hx : p x
    · right
      exact ⟨x, List.Mem.head rest, hx⟩
    · rcases ih with hall | ⟨y, hy, hpy⟩
      · left
        intro z hz
        cases hz with
        | head => exact hx
        | tail _ hmem => exact hall z hmem
      · right
        exact ⟨y, List.Mem.tail x hy, hpy⟩

/-- Constructive decidable dichotomy on `Fin k`. -/
theorem fin_all_or_exists_not :
    ∀ (k : Nat) (p : Fin k → Bool),
      (∀ i : Fin k, p i = true) ∨ (∃ i : Fin k, p i = false) := by
  intro k
  induction k with
  | zero =>
    intro _
    left
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    intro p
    cases hlast : p ⟨m, Nat.lt_succ_self m⟩
    · right
      exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
    · rcases ih (fun i => p i.castSucc) with hall | ⟨j, hj⟩
      · left
        intro i
        by_cases hm : i.val = m
        · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm
          rw [hi]; exact hlast
        · have hlt : i.val < m := by have := i.isLt; omega
          have hcast : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
          rw [← hcast]
          exact hall ⟨i.val, hlt⟩
      · right
        exact ⟨j.castSucc, hj⟩

theorem extract_mem {xs : List Nat} {x : Nat} (hmem : x ∈ xs) :
    ∃ rs : List Nat,
      xs.length = rs.length + 1 ∧
      listSum xs = x + listSum rs ∧
      listProd xs = x * listProd rs ∧
      (∀ y ∈ rs, y ∈ xs) := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    cases hmem with
    | head =>
      refine ⟨rest, rfl, rfl, rfl, fun y hy => List.Mem.tail _ hy⟩
    | tail _ htail =>
      rcases ih htail with ⟨rs, hlen, hsum, hprod, hsub⟩
      refine ⟨a :: rs, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [listSum]; omega
      · simp only [listProd]
        rw [hprod, ← Nat.mul_assoc, Nat.mul_comm a x, Nat.mul_assoc]
      · intro y hy
        cases hy with
        | head => exact List.Mem.head rest
        | tail _ hmr => exact List.Mem.tail a (hsub y hmr)

theorem sumFinNat_congr {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i = g i) :
    sumFinNat k f = sumFinNat k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

theorem prodFinNat_congr {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i = g i) :
    prodFinNat k f = prodFinNat k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [prodFinNat]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

theorem sumFinNat_zero (k : Nat) : sumFinNat k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [sumFinNat, ih]

theorem sumFinNat_const (k M : Nat) : sumFinNat k (fun _ => M) = k * M := by
  induction k with
  | zero => simp [sumFinNat]
  | succ m ih => simp only [sumFinNat, ih, Nat.succ_mul]

theorem prodFinNat_one (k : Nat) : prodFinNat k (fun _ => 1) = 1 := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [prodFinNat, ih, Nat.mul_one]

theorem sumFinNat_add (k : Nat) (f g : Fin k → Nat) :
    sumFinNat k (fun i => f i + g i) = sumFinNat k f + sumFinNat k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFinNat_mul_left (k : Nat) (c : Nat) (f : Fin k → Nat) :
    sumFinNat k (fun i => c * f i) = c * sumFinNat k f := by
  induction k with
  | zero => simp [sumFinNat]
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih, Nat.mul_add]

theorem sumFinNat_mul_right (k : Nat) (f : Fin k → Nat) (c : Nat) :
    sumFinNat k (fun i => f i * c) = sumFinNat k f * c := by
  induction k with
  | zero => simp [sumFinNat]
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih, Nat.add_mul]

theorem sumFinNat_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumFinNat m (fun j => sumFinNat n (fun i => f j i)) =
      sumFinNat n (fun i => sumFinNat m (fun j => f j i)) := by
  induction m with
  | zero =>
    simp only [sumFinNat]
    exact (sumFinNat_zero n).symm
  | succ k ih =>
    simp only [sumFinNat]
    rw [ih (fun j i => f j.castSucc i), ← sumFinNat_add]

theorem sumFinNat_le_sumFinNat {k : Nat} {f g : Fin k → Nat} (hle : ∀ i, f i ≤ g i) :
    sumFinNat k f ≤ sumFinNat k g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumFinNat]
    have h1 := ih (fun i => hle i.castSucc)
    have h2 := hle ⟨m, Nat.lt_succ_self m⟩
    omega

theorem le_sumFinNat {k : Nat} (f : Fin k → Nat) (i : Fin k) :
    f i ≤ sumFinNat k f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [sumFinNat]
    by_cases hlast : i.val = m
    · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      rw [hi]; omega
    · have hlt : i.val < m := by have := i.isLt; omega
      have hcast : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
      have h1 := ih (fun j => f j.castSucc) ⟨i.val, hlt⟩
      rw [hcast] at h1
      omega

theorem sumFinNat_lt_of_le_exists_lt {k : Nat} {f g : Fin k → Nat}
    (hle : ∀ i, f i ≤ g i) (hlt : ∃ i, f i < g i) :
    sumFinNat k f < sumFinNat k g := by
  induction k with
  | zero => rcases hlt with ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [sumFinNat]
    rcases hlt with ⟨i, hi⟩
    by_cases hlast : i.val = m
    · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      rw [heq] at hi
      have h1 := sumFinNat_le_sumFinNat (fun j : Fin m => hle j.castSucc)
      omega
    · have hltm : i.val < m := by have := i.isLt; omega
      have hcast : (⟨i.val, hltm⟩ : Fin m).castSucc = i := Fin.ext rfl
      have hi' : f (⟨i.val, hltm⟩ : Fin m).castSucc < g (⟨i.val, hltm⟩ : Fin m).castSucc := by
        rw [hcast]; exact hi
      have h1 := ih (fun j => hle j.castSucc) ⟨⟨i.val, hltm⟩, hi'⟩
      have h2 := hle ⟨m, Nat.lt_succ_self m⟩
      omega

theorem sumFinNat_single {k : Nat} (i₀ : Fin k) (v : Nat) :
    sumFinNat k (fun i => if i = i₀ then v else 0) = v := by
  induction k with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    simp only [sumFinNat]
    by_cases hlast : i₀.val = m
    · have hi₀ : i₀ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      subst hi₀
      have hzero : sumFinNat m (fun i : Fin m =>
          if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then v else 0) = 0 := by
        have hcongr : ∀ i : Fin m,
            (if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then v else 0) = 0 := by
          intro i
          have hne : i.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hne]
        rw [sumFinNat_congr hcongr, sumFinNat_zero]
      simp [hzero]
    · have hlt : i₀.val < m := by have := i₀.isLt; omega
      have hcast : (⟨i₀.val, hlt⟩ : Fin m).castSucc = i₀ := Fin.ext rfl
      have hne_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ i₀ := by
        intro h; have := congrArg Fin.val h; exact hlast this.symm
      have hcongr : ∀ i : Fin m,
          (if i.castSucc = i₀ then v else 0) =
            (if i = ⟨i₀.val, hlt⟩ then v else 0) := by
        intro i
        by_cases h : i = ⟨i₀.val, hlt⟩
        · subst h; simp [hcast]
        · have hne' : i.castSucc ≠ i₀ := by
            intro heq
            apply h
            apply Fin.ext
            have := congrArg Fin.val heq
            simpa using this
          simp [h, hne']
      rw [sumFinNat_congr hcongr, ih ⟨i₀.val, hlt⟩]
      simp [hne_last]

theorem sumFinNat_pair {k : Nat} {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) (v₁ v₂ : Nat) :
    sumFinNat k (fun i => if i = i₁ then v₁ else if i = i₂ then v₂ else 0) = v₁ + v₂ := by
  have hsplit : ∀ i : Fin k,
      (if i = i₁ then v₁ else if i = i₂ then v₂ else 0) =
        (if i = i₁ then v₁ else 0) + (if i = i₂ then v₂ else 0) := by
    intro i
    by_cases h1 : i = i₁
    · subst h1; simp [hne]
    · by_cases h2 : i = i₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [sumFinNat_congr hsplit, sumFinNat_add, sumFinNat_single, sumFinNat_single]

theorem prodFinNat_pos {k : Nat} {f : Fin k → Nat} (hpos : ∀ i, 0 < f i) :
    0 < prodFinNat k f := by
  induction k with
  | zero => simp [prodFinNat]
  | succ m ih =>
    simp only [prodFinNat]
    exact Nat.mul_pos (ih (fun i => hpos i.castSucc)) (hpos ⟨m, Nat.lt_succ_self m⟩)

theorem dvd_prodFinNat {k : Nat} (f : Fin k → Nat) (i : Fin k) :
    f i ∣ prodFinNat k f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [prodFinNat]
    by_cases hlast : i.val = m
    · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      subst hi
      exact Nat.dvd_mul_left _ _
    · have hlt : i.val < m := by have := i.isLt; omega
      have hcast : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
      have hdvd := ih (fun j => f j.castSucc) ⟨i.val, hlt⟩
      rw [hcast] at hdvd
      exact Nat.dvd_mul_right_of_dvd hdvd _

theorem prodFinNat_mul (k : Nat) (f g : Fin k → Nat) :
    prodFinNat k (fun i => f i * g i) = prodFinNat k f * prodFinNat k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [prodFinNat]
    rw [ih]
    calc (prodFinNat m (fun i => f i.castSucc) * prodFinNat m (fun i => g i.castSucc)) *
            (f ⟨m, Nat.lt_succ_self m⟩ * g ⟨m, Nat.lt_succ_self m⟩)
        = prodFinNat m (fun i => f i.castSucc) *
            (prodFinNat m (fun i => g i.castSucc) *
              (f ⟨m, Nat.lt_succ_self m⟩ * g ⟨m, Nat.lt_succ_self m⟩)) :=
          Nat.mul_assoc _ _ _
      _ = prodFinNat m (fun i => f i.castSucc) *
            ((f ⟨m, Nat.lt_succ_self m⟩ * prodFinNat m (fun i => g i.castSucc)) *
              g ⟨m, Nat.lt_succ_self m⟩) := by
          congr 1
          rw [← Nat.mul_assoc, Nat.mul_comm (prodFinNat m (fun i => g i.castSucc))]
      _ = (prodFinNat m (fun i => f i.castSucc) * f ⟨m, Nat.lt_succ_self m⟩) *
            (prodFinNat m (fun i => g i.castSucc) * g ⟨m, Nat.lt_succ_self m⟩) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (prodFinNat m (fun i => f i.castSucc))]

theorem prodFinNat_pow (k : Nat) (f : Fin k → Nat) (d : Nat) :
    prodFinNat k (fun i => f i ^ d) = (prodFinNat k f) ^ d := by
  induction k with
  | zero => simp [prodFinNat]
  | succ m ih =>
    simp only [prodFinNat]
    rw [ih, Nat.mul_pow]

theorem prodFinNat_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    prodFinNat m (fun j => prodFinNat n (fun i => f j i)) =
      prodFinNat n (fun i => prodFinNat m (fun j => f j i)) := by
  induction m with
  | zero =>
    simp only [prodFinNat]
    exact (prodFinNat_one n).symm
  | succ k ih =>
    simp only [prodFinNat]
    rw [ih (fun j i => f j.castSucc i), ← prodFinNat_mul]

theorem pow_sumFinNat (k : Nat) (P : Nat) (exp : Fin k → Nat) :
    P ^ (sumFinNat k exp) = prodFinNat k (fun i => P ^ exp i) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinNat, prodFinNat, Nat.pow_add]
    rw [ih]

theorem prodFinNat_le_prodFinNat {k : Nat} {f g : Fin k → Nat} (hle : ∀ i, f i ≤ g i) :
    prodFinNat k f ≤ prodFinNat k g := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    simp only [prodFinNat]
    exact Nat.mul_le_mul (ih (fun i => hle i.castSucc)) (hle ⟨m, Nat.lt_succ_self m⟩)

theorem prodFinNat_lt_prodFinNat {k : Nat} {f g : Fin k → Nat}
    (hle : ∀ i, f i ≤ g i) (hpos : ∀ i, 0 < g i) (hlt : ∃ i, f i < g i) :
    prodFinNat k f < prodFinNat k g := by
  induction k with
  | zero => rcases hlt with ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [prodFinNat]
    rcases hlt with ⟨i, hi⟩
    by_cases hlast : i.val = m
    · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      rw [heq] at hi
      have hm_le := prodFinNat_le_prodFinNat (fun j : Fin m => hle j.castSucc)
      have hm_pos := prodFinNat_pos (fun j : Fin m => hpos j.castSucc)
      have h1 : prodFinNat m (fun j => f j.castSucc) * f ⟨m, Nat.lt_succ_self m⟩ ≤
          prodFinNat m (fun j => g j.castSucc) * f ⟨m, Nat.lt_succ_self m⟩ :=
        Nat.mul_le_mul_right _ hm_le
      have h2 : prodFinNat m (fun j => g j.castSucc) * f ⟨m, Nat.lt_succ_self m⟩ <
          prodFinNat m (fun j => g j.castSucc) * g ⟨m, Nat.lt_succ_self m⟩ :=
        Nat.mul_lt_mul_of_pos_left hi hm_pos
      exact Nat.lt_of_le_of_lt h1 h2
    · have hltm : i.val < m := by have := i.isLt; omega
      have hcast : (⟨i.val, hltm⟩ : Fin m).castSucc = i := Fin.ext rfl
      have hi' : f (⟨i.val, hltm⟩ : Fin m).castSucc < g (⟨i.val, hltm⟩ : Fin m).castSucc := by
        rw [hcast]; exact hi
      have hm_lt := ih (fun j => hle j.castSucc) (fun j => hpos j.castSucc) ⟨⟨i.val, hltm⟩, hi'⟩
      have h1 : prodFinNat m (fun j => f j.castSucc) * f ⟨m, Nat.lt_succ_self m⟩ ≤
          prodFinNat m (fun j => f j.castSucc) * g ⟨m, Nat.lt_succ_self m⟩ :=
        Nat.mul_le_mul_left _ (hle ⟨m, Nat.lt_succ_self m⟩)
      have h2 : prodFinNat m (fun j => f j.castSucc) * g ⟨m, Nat.lt_succ_self m⟩ <
          prodFinNat m (fun j => g j.castSucc) * g ⟨m, Nat.lt_succ_self m⟩ :=
        Nat.mul_lt_mul_of_pos_right hm_lt (hpos ⟨m, Nat.lt_succ_self m⟩)
      exact Nat.lt_of_le_of_lt h1 h2

theorem expandWeightedList_length (k : Nat) (exp val : Fin k → Nat) :
    (expandWeightedList k exp val).length = sumFinNat k exp := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [expandWeightedList, sumFinNat, List.length_append, List.length_replicate]
    rw [ih]

theorem expandWeightedList_sum (k : Nat) (exp val : Fin k → Nat) :
    listSum (expandWeightedList k exp val) = sumFinNat k (fun i => exp i * val i) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [expandWeightedList, sumFinNat, listSum_append, listSum_replicate]
    rw [ih]

theorem expandWeightedList_prod (k : Nat) (exp val : Fin k → Nat) :
    listProd (expandWeightedList k exp val) = prodPowFin k val exp := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [expandWeightedList, prodPowFin, prodFinNat, listProd_append, listProd_replicate]
    exact congrArg (· * _) (ih (fun i => exp i.castSucc) (fun i => val i.castSucc))

theorem mem_expandWeightedList_iff {k : Nat} {exp val : Fin k → Nat} {x : Nat} :
    x ∈ expandWeightedList k exp val ↔ ∃ i : Fin k, 0 < exp i ∧ x = val i := by
  induction k with
  | zero =>
    constructor
    · intro h; cases h
    · intro ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [expandWeightedList, List.mem_append, List.mem_replicate]
    constructor
    · intro h
      rcases h with hleft | ⟨hne, hval⟩
      · rcases (ih.mp hleft) with ⟨j, hjpos, hjval⟩
        exact ⟨j.castSucc, hjpos, hjval⟩
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, Nat.pos_of_ne_zero hne, hval⟩
    · intro ⟨i, hipos, hival⟩
      by_cases hlast : i.val = m
      · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
        subst hi
        right
        exact ⟨Nat.ne_of_gt hipos, hival⟩
      · have hlt : i.val < m := by have := i.isLt; omega
        have hcast : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
        left
        apply ih.mpr
        refine ⟨⟨i.val, hlt⟩, ?_, ?_⟩
        · rw [hcast]; exact hipos
        · rw [hcast]; exact hival

/-! ## Section 2: Constructive Muirhead Exact Integer AM–GM (Weak and Strict) -/

private theorem listSum_le_of_all_le {xs : List Nat} {M : Nat} (hle : ∀ x ∈ xs, x ≤ M) :
    listSum xs ≤ xs.length * M := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [listSum, List.length_cons, Nat.succ_mul]
    have hx := hle x (List.Mem.head rest)
    have hrest := ih (fun y hy => hle y (List.Mem.tail x hy))
    omega

private theorem listSum_ge_of_all_ge {xs : List Nat} {M : Nat} (hge : ∀ x ∈ xs, M ≤ x) :
    xs.length * M ≤ listSum xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [listSum, List.length_cons, Nat.succ_mul]
    have hx := hge x (List.Mem.head rest)
    have hrest := ih (fun y hy => hge y (List.Mem.tail x hy))
    omega

private theorem listSum_gt_of_all_ge_exists_gt {xs : List Nat} {M : Nat}
    (hge : ∀ x ∈ xs, M ≤ x) (hgt : ∃ x ∈ xs, M < x) :
    xs.length * M < listSum xs := by
  rcases hgt with ⟨x, hmem, hx⟩
  rcases extract_mem hmem with ⟨rs, hlen, hsum, _, hsub⟩
  have hrest := listSum_ge_of_all_ge (fun y hy => hge y (hsub y hy))
  rw [hlen, Nat.succ_mul, hsum]
  omega

private theorem extract_pair_around_mean {xs : List Nat} {M : Nat}
    (hsum : listSum xs = xs.length * M) (hne : ∃ x ∈ xs, x ≠ M) :
    ∃ (u v : Nat) (ys : List Nat),
      u < M ∧ M < v ∧
      xs.length = ys.length + 2 ∧
      listSum xs = u + v + listSum ys ∧
      listProd xs = u * v * listProd ys ∧
      (∀ y ∈ ys, y ∈ xs) := by
  have hex_lt : ∃ u ∈ xs, u < M := by
    rcases list_all_or_exists_not (fun x => decide (M ≤ x)) xs with hall | ⟨u, hu, hfalse⟩
    · have hge : ∀ x ∈ xs, M ≤ x := fun x hx => of_decide_eq_true (hall x hx)
      rcases hne with ⟨x, hx, hxne⟩
      have hxgt : M < x := by have := hge x hx; omega
      have hstrict := listSum_gt_of_all_ge_exists_gt hge ⟨x, hx, hxgt⟩
      omega
    · have hnot : ¬ (M ≤ u) := of_decide_eq_false hfalse
      exact ⟨u, hu, by omega⟩
  rcases hex_lt with ⟨u, hu_mem, hu_lt⟩
  rcases extract_mem hu_mem with ⟨rs, hlen1, hsum1, hprod1, hsub1⟩
  have hex_gt : ∃ v ∈ rs, M < v := by
    rcases list_all_or_exists_not (fun x => decide (x ≤ M)) rs with hall | ⟨v, hv, hfalse⟩
    · have hle : ∀ y ∈ rs, y ≤ M := fun y hy => of_decide_eq_true (hall y hy)
      have hbound := listSum_le_of_all_le hle
      rw [hlen1, Nat.succ_mul] at hsum
      omega
    · have hnot : ¬ (v ≤ M) := of_decide_eq_false hfalse
      exact ⟨v, hv, by omega⟩
  rcases hex_gt with ⟨v, hv_mem, hv_gt⟩
  rcases extract_mem hv_mem with ⟨ys, hlen2, hsum2, hprod2, hsub2⟩
  refine ⟨u, v, ys, hu_lt, hv_gt, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [hprod1, hprod2, Nat.mul_assoc]
  · intro y hy; exact hsub1 y (hsub2 y hy)

/-- Elementary Muirhead pair-replacement step: for `u < M < v`, `u * v < M * (u + v - M)`. -/
theorem muirhead_pair_lt {u v M : Nat} (hu : u < M) (hv : M < v) :
    u * v < M * (u + v - M) := by
  have h1 : (M - u) * (v - M) > 0 := Nat.mul_pos (by omega) (by omega)
  have heq : M * (u + v - M) = u * v + (M - u) * (v - M) := by
    have hM : M = u + (M - u) := by omega
    have hv' : v = M + (v - M) := by omega
    have hsub : u + v - M = u + (v - M) := by omega
    rw [hsub]
    calc M * (u + (v - M))
        = M * u + M * (v - M) := Nat.mul_add M u (v - M)
      _ = M * u + (u + (M - u)) * (v - M) := by congr 1; rw [← hM]
      _ = M * u + (u * (v - M) + (M - u) * (v - M)) := by rw [Nat.add_mul]
      _ = (u * M + u * (v - M)) + (M - u) * (v - M) := by rw [Nat.mul_comm M u]; omega
      _ = u * (M + (v - M)) + (M - u) * (v - M) := by rw [← Nat.mul_add]
      _ = u * v + (M - u) * (v - M) := by rw [← hv']
  omega

private theorem listProd_eq_pow_of_all_eq {xs : List Nat} {M : Nat} (heq : ∀ x ∈ xs, x = M) :
    listProd xs = M ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listProd, List.length_cons, Nat.pow_succ]
    rw [heq x (List.Mem.head rest), ih (fun y hy => heq y (List.Mem.tail x hy)), Nat.mul_comm]

/-- **Weak General `n`-Term Exact Integer AM–GM Inequality:**
    If `listSum xs = xs.length * M`, then `listProd xs ≤ M ^ xs.length`. -/
theorem integer_am_gm_weak :
    ∀ (n : Nat) (xs : List Nat) (M : Nat),
      xs.length = n → listSum xs = n * M → listProd xs ≤ M ^ n := by
  intro n
  induction n with
  | zero =>
    intro xs M hlen _
    cases xs with
    | nil => simp [listProd]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro xs M hlen hsum
    rcases list_all_or_exists_not (fun x => decide (x = M)) xs with hall | ⟨x, hx, hfalse⟩
    · have heq : ∀ y ∈ xs, y = M := fun y hy => of_decide_eq_true (hall y hy)
      rw [listProd_eq_pow_of_all_eq heq, hlen]
      exact Nat.le_refl _
    · have hxne : x ≠ M := of_decide_eq_false hfalse
      have hsum' : listSum xs = xs.length * M := by rw [hlen]; exact hsum
      rcases extract_pair_around_mean hsum' ⟨x, hx, hxne⟩ with
        ⟨u, v, ys, hu, hv, hlen_ys, hsum_ys, hprod_ys, _⟩
      let xs' : List Nat := (u + v - M) :: ys
      have hlen' : xs'.length = k := by show ys.length + 1 = k; omega
      have hsum'2 : listSum xs' = k * M := by
        show (u + v - M) + listSum ys = k * M
        have hkm : (k + 1) * M = k * M + M := Nat.succ_mul k M
        omega
      have hih : listProd xs' ≤ M ^ k := ih xs' M hlen' hsum'2
      have hmu : u * v < M * (u + v - M) := muirhead_pair_lt hu hv
      have hstep1 : u * v * listProd ys ≤ M * (u + v - M) * listProd ys :=
        Nat.mul_le_mul_right (listProd ys) (Nat.le_of_lt hmu)
      have hstep2 : M * listProd xs' ≤ M * M ^ k := Nat.mul_le_mul_left M hih
      rw [hprod_ys, Nat.pow_succ, Nat.mul_comm (M ^ k) M]
      have hassoc : M * (u + v - M) * listProd ys = M * listProd xs' :=
        Nat.mul_assoc M (u + v - M) (listProd ys)
      rw [hassoc] at hstep1
      exact Nat.le_trans hstep1 hstep2

/-- **Strict General `n`-Term Exact Integer AM–GM Inequality:**
    If all entries of `xs` are strictly positive, `listSum xs = xs.length * M`, and
    `∃ x ∈ xs, x ≠ M`, then `listProd xs < M ^ xs.length`. -/
theorem integer_am_gm_strict {xs : List Nat} {M : Nat}
    (hpos : ∀ x ∈ xs, 0 < x)
    (hsum : listSum xs = xs.length * M)
    (hne : ∃ x ∈ xs, x ≠ M) :
    listProd xs < M ^ xs.length := by
  rcases extract_pair_around_mean hsum hne with
    ⟨u, v, ys, hu, hv, hlen_ys, hsum_ys, hprod_ys, hsub_ys⟩
  let xs' : List Nat := (u + v - M) :: ys
  have hlen' : xs'.length = ys.length + 1 := rfl
  have hsum' : listSum xs' = (ys.length + 1) * M := by
    show (u + v - M) + listSum ys = (ys.length + 1) * M
    rw [hlen_ys] at hsum
    have h1 : (ys.length + 2) * M = (ys.length + 1) * M + M := Nat.succ_mul (ys.length + 1) M
    omega
  have hweak : listProd xs' ≤ M ^ (ys.length + 1) :=
    integer_am_gm_weak (ys.length + 1) xs' M hlen' hsum'
  have hy_pos : 0 < listProd ys := listProd_pos (fun y hy => hpos y (hsub_ys y hy))
  have hmu : u * v < M * (u + v - M) := muirhead_pair_lt hu hv
  have hstrict : u * v * listProd ys < M * (u + v - M) * listProd ys :=
    Nat.mul_lt_mul_of_pos_right hmu hy_pos
  have hstep2 : M * listProd xs' ≤ M * M ^ (ys.length + 1) := Nat.mul_le_mul_left M hweak
  rw [hprod_ys, hlen_ys, Nat.pow_succ, Nat.mul_comm (M ^ (ys.length + 1)) M]
  have hassoc : M * (u + v - M) * listProd ys = M * listProd xs' :=
    Nat.mul_assoc M (u + v - M) (listProd ys)
  rw [hassoc] at hstrict
  exact Nat.lt_of_lt_of_le hstrict hstep2

/-! ## Section 3: Exact Integer Log-Sum Inequality -/

/-- Support-safe nonzero replacement: maps `0` to `1` and keeps positive values unchanged. -/
private def nzVal (n : Nat) : Nat := if n = 0 then 1 else n

private theorem nzVal_pos (n : Nat) : 0 < nzVal n := by
  unfold nzVal
  by_cases h : n = 0 <;> simp [h] <;> omega

private theorem nzVal_eq_self {n : Nat} (hn : 0 < n) : nzVal n = n := by
  unfold nzVal
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp [hne]

/-- Support-restricted sum of `b` over indices where `a i > 0`. -/
private def suppSum (k : Nat) (a b : Fin k → Nat) : Nat :=
  sumFinNat k (fun i => if a i = 0 then 0 else b i)

private theorem suppSum_le_sumFinNat (k : Nat) (a b : Fin k → Nat) :
    suppSum k a b ≤ sumFinNat k b := by
  unfold suppSum
  apply sumFinNat_le_sumFinNat
  intro i
  by_cases h : a i = 0 <;> simp [h]

private theorem suppSum_eq_sumFinNat_imp_zero {k : Nat} {a b : Fin k → Nat}
    (heq : suppSum k a b = sumFinNat k b) (i : Fin k) (hai : a i = 0) : b i = 0 := by
  by_cases hbi : b i = 0
  · exact hbi
  · have hlt : suppSum k a b < sumFinNat k b := by
      unfold suppSum
      apply sumFinNat_lt_of_le_exists_lt
      · intro j; by_cases h : a j = 0 <;> simp [h]
      · refine ⟨i, ?_⟩
        simp [hai]
        omega
    omega

/-- **Exact Integer Log-Sum Inequality (Generalized Weak Form):**
    For ANY `k : Nat` and ANY `a, b : Fin k → Nat` with absolute continuity
    `∀ i, 0 < a i → 0 < b i`, letting `A = ∑ a_i` and `B = ∑ b_i`:
    `A ^ A * ∏_i b_i ^ a_i ≤ B ^ A * ∏_i a_i ^ a_i`.
    Notice that zero entries (`a i = 0` or `a i = b i = 0`) are supported seamlessly. -/
theorem exact_integer_log_sum_weak {k : Nat} (a b : Fin k → Nat) :
    let A := sumFinNat k a
    let B := sumFinNat k b
    A ^ A * prodPowFin k b a ≤ B ^ A * prodPowFin k a a := by
  intro A B
  let P : Nat := prodFinNat k (fun i => nzVal (a i))
  have hP_pos : 0 < P := prodFinNat_pos (fun i => nzVal_pos (a i))
  let cofac : Fin k → Nat := fun i => P / nzVal (a i)
  have hcofac_mul_nz : ∀ i : Fin k, nzVal (a i) * cofac i = P := fun i =>
    Nat.mul_div_cancel' (dvd_prodFinNat (fun j => nzVal (a j)) i)
  have hcofac_pos : ∀ i : Fin k, 0 < cofac i := by
    intro i
    have hm := hcofac_mul_nz i
    by_cases hz : cofac i = 0
    · rw [hz, Nat.mul_zero] at hm; omega
    · exact Nat.pos_of_ne_zero hz
  have ha_cofac : ∀ i : Fin k, 0 < a i → a i * cofac i = P := by
    intro i hai
    have h := hcofac_mul_nz i
    rw [nzVal_eq_self hai] at h
    exact h
  let Bsupp : Nat := suppSum k a b
  let val : Fin k → Nat := fun i => A * b i * cofac i
  let xs : List Nat := expandWeightedList k a val
  have hlen : xs.length = A := expandWeightedList_length k a val
  have hsum : listSum xs = A * (Bsupp * P) := by
    simp only [xs, expandWeightedList_sum]
    have hterm : ∀ i : Fin k, a i * val i = (if a i = 0 then 0 else b i) * (A * P) := by
      intro i
      by_cases hai : a i = 0
      · simp [hai]
      · have hpos : 0 < a i := Nat.pos_of_ne_zero hai
        simp only [hai, ↓reduceIte, val]
        calc a i * (A * b i * cofac i)
            = b i * (A * (a i * cofac i)) := by
                rw [Nat.mul_comm (A * b i) (cofac i)]
                calc a i * (cofac i * (A * b i))
                    = (a i * cofac i) * (A * b i) := (Nat.mul_assoc _ _ _).symm
                  _ = (A * b i) * (a i * cofac i) := Nat.mul_comm _ _
                  _ = (b i * A) * (a i * cofac i) := by rw [Nat.mul_comm A (b i)]
                  _ = b i * (A * (a i * cofac i)) := Nat.mul_assoc _ _ _
          _ = b i * (A * P) := by rw [ha_cofac i hpos]
    rw [sumFinNat_congr hterm, sumFinNat_mul_right]
    change Bsupp * (A * P) = A * (Bsupp * P)
    rw [← Nat.mul_assoc, Nat.mul_comm Bsupp A, Nat.mul_assoc]
  have ham : listProd xs ≤ (Bsupp * P) ^ A :=
    integer_am_gm_weak A xs (Bsupp * P) hlen hsum
  have hBsupp_le : Bsupp ≤ B := suppSum_le_sumFinNat k a b
  have hpow_le : (Bsupp * P) ^ A ≤ (B * P) ^ A :=
    nat_pow_le_pow_left (Nat.mul_le_mul_right P hBsupp_le) A
  have hcomb : listProd xs ≤ (B * P) ^ A := Nat.le_trans ham hpow_le
  have hC_pos : 0 < prodPowFin k cofac a :=
    prodFinNat_pos (fun i => nat_pow_pos (hcofac_pos i) (a i))
  have hprod_lhs : listProd xs = (A ^ A * prodPowFin k b a) * prodPowFin k cofac a := by
    simp only [xs, expandWeightedList_prod, prodPowFin]
    have h1 : ∀ i : Fin k, val i ^ a i = (A ^ a i * b i ^ a i) * cofac i ^ a i := by
      intro i
      simp only [val, Nat.mul_pow]
    rw [prodFinNat_congr h1, prodFinNat_mul, prodFinNat_mul, ← pow_sumFinNat]
  have hprod_rhs : (B * P) ^ A = (B ^ A * prodPowFin k a a) * prodPowFin k cofac a := by
    rw [Nat.mul_pow, pow_sumFinNat k P a]
    have h1 : ∀ i : Fin k, P ^ a i = a i ^ a i * cofac i ^ a i := by
      intro i
      by_cases hai : a i = 0
      · simp [hai]
      · have hpos : 0 < a i := Nat.pos_of_ne_zero hai
        rw [← ha_cofac i hpos, Nat.mul_pow]
    rw [prodFinNat_congr h1, prodFinNat_mul, ← Nat.mul_assoc]
    rfl
  rw [hprod_lhs, hprod_rhs] at hcomb
  exact nat_le_of_mul_le_mul_right hC_pos hcomb

/-- **Exact Integer Log-Sum Inequality (Strict Form):**
    For ANY `a, b : Fin k → Nat` with absolute continuity `∀ i, 0 < a i → 0 < b i`,
    letting `A = ∑ a_i` and `B = ∑ b_i`, if `a` and `b` are NOT proportional
    (`∃ i, a i * B ≠ b i * A`), then STRICT inequality holds:
    `A ^ A * ∏_i b_i ^ a_i < B ^ A * ∏_i a_i ^ a_i`. -/
theorem exact_integer_log_sum_strict {k : Nat} (a b : Fin k → Nat)
    (hab : ∀ i, 0 < a i → 0 < b i)
    (hnonprop : ∃ i : Fin k, a i * sumFinNat k b ≠ b i * sumFinNat k a) :
    let A := sumFinNat k a
    let B := sumFinNat k b
    A ^ A * prodPowFin k b a < B ^ A * prodPowFin k a a := by
  intro A B
  have hA_pos : 0 < A := by
    rcases hnonprop with ⟨i₀, hi₀⟩
    by_cases hA0 : A = 0
    · have hA0' : sumFinNat k a = 0 := hA0
      have hai₀ : a i₀ = 0 := by
        have hle := le_sumFinNat a i₀
        omega
      rw [hA0', hai₀] at hi₀
      simp at hi₀
    · exact Nat.pos_of_ne_zero hA0
  let P : Nat := prodFinNat k (fun i => nzVal (a i))
  have hP_pos : 0 < P := prodFinNat_pos (fun i => nzVal_pos (a i))
  let cofac : Fin k → Nat := fun i => P / nzVal (a i)
  have hcofac_mul_nz : ∀ i : Fin k, nzVal (a i) * cofac i = P := fun i =>
    Nat.mul_div_cancel' (dvd_prodFinNat (fun j => nzVal (a j)) i)
  have hcofac_pos : ∀ i : Fin k, 0 < cofac i := by
    intro i
    have hm := hcofac_mul_nz i
    by_cases hz : cofac i = 0
    · rw [hz, Nat.mul_zero] at hm; omega
    · exact Nat.pos_of_ne_zero hz
  have ha_cofac : ∀ i : Fin k, 0 < a i → a i * cofac i = P := by
    intro i hai
    have h := hcofac_mul_nz i
    rw [nzVal_eq_self hai] at h
    exact h
  let Bsupp : Nat := suppSum k a b
  let val : Fin k → Nat := fun i => A * b i * cofac i
  let xs : List Nat := expandWeightedList k a val
  have hlen : xs.length = A := expandWeightedList_length k a val
  have hsum : listSum xs = A * (Bsupp * P) := by
    simp only [xs, expandWeightedList_sum]
    have hterm : ∀ i : Fin k, a i * val i = (if a i = 0 then 0 else b i) * (A * P) := by
      intro i
      by_cases hai : a i = 0
      · simp [hai]
      · have hpos : 0 < a i := Nat.pos_of_ne_zero hai
        simp only [hai, ↓reduceIte, val]
        calc a i * (A * b i * cofac i)
            = b i * (A * (a i * cofac i)) := by
                rw [Nat.mul_comm (A * b i) (cofac i)]
                calc a i * (cofac i * (A * b i))
                    = (a i * cofac i) * (A * b i) := (Nat.mul_assoc _ _ _).symm
                  _ = (A * b i) * (a i * cofac i) := Nat.mul_comm _ _
                  _ = (b i * A) * (a i * cofac i) := by rw [Nat.mul_comm A (b i)]
                  _ = b i * (A * (a i * cofac i)) := Nat.mul_assoc _ _ _
          _ = b i * (A * P) := by rw [ha_cofac i hpos]
    rw [sumFinNat_congr hterm, sumFinNat_mul_right]
    change Bsupp * (A * P) = A * (Bsupp * P)
    rw [← Nat.mul_assoc, Nat.mul_comm Bsupp A, Nat.mul_assoc]
  have hstrict_raw : listProd xs < (B * P) ^ A := by
    have hBsupp_le : Bsupp ≤ B := suppSum_le_sumFinNat k a b
    by_cases hBeq : Bsupp = B
    · have hsumB : listSum xs = xs.length * (B * P) := by
        rw [hlen, hsum, hBeq]
      have hpos_xs : ∀ x ∈ xs, 0 < x := by
        intro x hx
        rcases mem_expandWeightedList_iff.mp hx with ⟨i, hai, rfl⟩
        exact Nat.mul_pos (Nat.mul_pos hA_pos (hab i hai)) (hcofac_pos i)
      have hne_xs : ∃ x ∈ xs, x ≠ B * P := by
        rcases hnonprop with ⟨i₀, hi₀⟩
        have hai₀_pos : 0 < a i₀ := by
          by_cases h0 : a i₀ = 0
          · have hb0 : b i₀ = 0 := suppSum_eq_sumFinNat_imp_zero hBeq i₀ h0
            rw [h0, hb0] at hi₀
            simp at hi₀
          · exact Nat.pos_of_ne_zero h0
        refine ⟨val i₀, mem_expandWeightedList_iff.mpr ⟨i₀, hai₀_pos, rfl⟩, ?_⟩
        intro hEq
        have h1 : (A * b i₀) * cofac i₀ = (B * a i₀) * cofac i₀ := by
          calc (A * b i₀) * cofac i₀ = B * P := hEq
            _ = B * (a i₀ * cofac i₀) := by rw [ha_cofac i₀ hai₀_pos]
            _ = (B * a i₀) * cofac i₀ := (Nat.mul_assoc _ _ _).symm
        have h2 : A * b i₀ = B * a i₀ := Nat.eq_of_mul_eq_mul_right (hcofac_pos i₀) h1
        apply hi₀
        calc a i₀ * B = B * a i₀ := Nat.mul_comm _ _
          _ = A * b i₀ := h2.symm
          _ = b i₀ * A := Nat.mul_comm _ _
      have ham := integer_am_gm_strict hpos_xs hsumB hne_xs
      rw [hlen] at ham
      exact ham
    · have hBsupp_lt : Bsupp < B := by omega
      have ham_w : listProd xs ≤ (Bsupp * P) ^ A :=
        integer_am_gm_weak A xs (Bsupp * P) hlen hsum
      have hM_lt : Bsupp * P < B * P := Nat.mul_lt_mul_of_pos_right hBsupp_lt hP_pos
      have hpow_lt : (Bsupp * P) ^ A < (B * P) ^ A := nat_pow_lt_pow_left hM_lt hA_pos
      exact Nat.lt_of_le_of_lt ham_w hpow_lt
  have hprod_lhs : listProd xs = (A ^ A * prodPowFin k b a) * prodPowFin k cofac a := by
    simp only [xs, expandWeightedList_prod, prodPowFin]
    have h1 : ∀ i : Fin k, val i ^ a i = (A ^ a i * b i ^ a i) * cofac i ^ a i := by
      intro i; simp only [val, Nat.mul_pow]
    rw [prodFinNat_congr h1, prodFinNat_mul, prodFinNat_mul, ← pow_sumFinNat]
  have hprod_rhs : (B * P) ^ A = (B ^ A * prodPowFin k a a) * prodPowFin k cofac a := by
    rw [Nat.mul_pow, pow_sumFinNat k P a]
    have h1 : ∀ i : Fin k, P ^ a i = a i ^ a i * cofac i ^ a i := by
      intro i
      by_cases hai : a i = 0
      · simp [hai]
      · have hpos : 0 < a i := Nat.pos_of_ne_zero hai
        rw [← ha_cofac i hpos, Nat.mul_pow]
    rw [prodFinNat_congr h1, prodFinNat_mul, ← Nat.mul_assoc]
    rfl
  rw [hprod_lhs, hprod_rhs] at hstrict_raw
  exact nat_lt_of_mul_lt_mul_right hstrict_raw

/-- **Exact Proportionality Characterization of Log-Sum Equality:**
    Under absolute continuity `∀ i, 0 < a i → 0 < b i`, equality in the exact integer
    Log-Sum inequality holds **if and only if** `a` and `b` are proportional (`∀ i, a i * B = b i * A`). -/
theorem exact_integer_log_sum_eq_iff {k : Nat} (a b : Fin k → Nat)
    (hab : ∀ i, 0 < a i → 0 < b i) :
    let A := sumFinNat k a
    let B := sumFinNat k b
    (A ^ A * prodPowFin k b a = B ^ A * prodPowFin k a a) ↔
      (∀ i : Fin k, a i * B = b i * A) := by
  intro A B
  constructor
  · intro heq
    rcases fin_all_or_exists_not k (fun i => decide (a i * B = b i * A)) with hall | ⟨i₀, hfalse⟩
    · exact fun i => of_decide_eq_true (hall i)
    · have hne : a i₀ * B ≠ b i₀ * A := of_decide_eq_false hfalse
      have hlt : A ^ A * prodPowFin k b a < B ^ A * prodPowFin k a a :=
        exact_integer_log_sum_strict a b hab ⟨i₀, hne⟩
      omega
  · intro hprop
    calc A ^ A * prodPowFin k b a
        = prodFinNat k (fun i => A ^ a i) * prodFinNat k (fun i => b i ^ a i) := by
            rw [pow_sumFinNat]; rfl
      _ = prodFinNat k (fun i => (b i * A) ^ a i) := by
            rw [← prodFinNat_mul]
            apply prodFinNat_congr
            intro i
            rw [Nat.mul_pow, Nat.mul_comm]
      _ = prodFinNat k (fun i => (a i * B) ^ a i) := by
            apply prodFinNat_congr
            intro i
            rw [hprop i]
      _ = prodFinNat k (fun i => B ^ a i) * prodFinNat k (fun i => a i ^ a i) := by
            rw [← prodFinNat_mul]
            apply prodFinNat_congr
            intro i
            rw [Nat.mul_pow, Nat.mul_comm]
      _ = B ^ A * prodPowFin k a a := by
            rw [← pow_sumFinNat]; rfl

/-- **Positive-Vector Exact Integer Log-Sum Corollary (Weak & Strict):**
    Direct statement for strictly positive integer vectors `a, b : Fin k → Nat`. -/
theorem log_sum_pos_weak {k : Nat} (a b : Fin k → Nat) :
    (sumFinNat k a) ^ (sumFinNat k a) * prodPowFin k b a ≤
      (sumFinNat k b) ^ (sumFinNat k a) * prodPowFin k a a :=
  exact_integer_log_sum_weak a b

theorem log_sum_pos_strict {k : Nat} (a b : Fin k → Nat)
    (hb : ∀ i, 0 < b i)
    (hnonprop : ∃ i : Fin k, a i * sumFinNat k b ≠ b i * sumFinNat k a) :
    (sumFinNat k a) ^ (sumFinNat k a) * prodPowFin k b a <
      (sumFinNat k b) ^ (sumFinNat k a) * prodPowFin k a a :=
  exact_integer_log_sum_strict a b (fun i _ => hb i) hnonprop

/-- **Gibbs Inequality / Non-Negativity of Multiplicative KL Divergence (Equal Mass):**
    When `∑ p_i = ∑ q_i`, `∏ q_i^{p_i} ≤ ∏ p_i^{p_i}`; when additionally `∀ i, 0 < q i` and
    `∃ i, p i ≠ q i`, strict `<` holds (`gibbs_kl_strict_equal_mass`). -/
theorem gibbs_kl_nonneg_equal_mass {k : Nat} (p q : Fin k → Nat)
    (htot : sumFinNat k p = sumFinNat k q) :
    prodPowFin k q p ≤ prodPowFin k p p := by
  by_cases hS : sumFinNat k p = 0
  · have hzero : ∀ i, p i = 0 := by
      intro i; have := le_sumFinNat p i; omega
    have hq1 : prodPowFin k q p = 1 := by
      unfold prodPowFin
      rw [prodFinNat_congr (fun i => by rw [hzero i, Nat.pow_zero]), prodFinNat_one]
    have hp1 : prodPowFin k p p = 1 := by
      unfold prodPowFin
      rw [prodFinNat_congr (fun i => by rw [hzero i, Nat.pow_zero]), prodFinNat_one]
    omega
  · have hS_pos : 0 < sumFinNat k p := Nat.pos_of_ne_zero hS
    have h := exact_integer_log_sum_weak p q
    simp only [htot] at h
    have hpow_pos : 0 < (sumFinNat k q) ^ (sumFinNat k q) :=
      nat_pow_pos (by omega) _
    exact nat_le_of_mul_le_mul_left hpow_pos h

theorem gibbs_kl_strict_equal_mass {k : Nat} (p q : Fin k → Nat)
    (hq : ∀ i, 0 < q i)
    (htot : sumFinNat k p = sumFinNat k q)
    (hne : ∃ i : Fin k, p i ≠ q i) :
    prodPowFin k q p < prodPowFin k p p := by
  have hnonprop : ∃ i : Fin k, p i * sumFinNat k q ≠ q i * sumFinNat k p := by
    rcases hne with ⟨i₀, hi₀⟩
    have hq_pos : 0 < sumFinNat k q := Nat.lt_of_lt_of_le (hq i₀) (le_sumFinNat q i₀)
    refine ⟨i₀, ?_⟩
    rw [htot]
    intro hEq
    exact hi₀ (Nat.eq_of_mul_eq_mul_right hq_pos hEq)
  have h := log_sum_pos_strict p q hq hnonprop
  simp only [htot] at h
  exact nat_lt_of_mul_lt_mul_left h

/-! ## Section 4: Exact Integer Coarse-Graining & Data Processing Inequality (DPI) -/

/-- An integer-scaled column-stochastic finite Markov channel from `Fin n` to `Fin m`
    with common positive column denominator `D` (representing transition probabilities
    `P(j | i) = T j i / D`). -/
structure MarkovKernel (m n : Nat) where
  T : Fin m → Fin n → Nat
  D : Nat
  D_pos : 0 < D
  col_sum : ∀ i : Fin n, sumFinNat m (fun j => T j i) = D

/-- Exact integer pushforward `(Tp)_j = ∑_i T(j, i) * p_i`. -/
def markovApply {m n : Nat} (K : MarkovKernel m n) (p : Fin n → Nat) : Fin m → Nat :=
  fun j => sumFinNat n (fun i => K.T j i * p i)

/-- Total mass scales by `D` under any column-stochastic kernel: `∑_j (Tp)_j = D * ∑_i p_i`. -/
theorem markovApply_total_mass {m n : Nat} (K : MarkovKernel m n) (p : Fin n → Nat) :
    sumFinNat m (markovApply K p) = K.D * sumFinNat n p := by
  unfold markovApply
  rw [sumFinNat_swap]
  have hcol : ∀ i : Fin n, sumFinNat m (fun j => K.T j i * p i) = K.D * p i := by
    intro i
    rw [sumFinNat_mul_right, K.col_sum i]
  rw [sumFinNat_congr hcol, sumFinNat_mul_left]

/-- Exact multiplicative KL numerator `∏_i p_i^{p_i}` and denominator `∏_i q_i^{p_i}`.
    When `∑ p_i = ∑ q_i = S`, the ratio `klNum / klDen` equals `exp(S * D_KL(p ‖ q))`. -/
def klNum (k : Nat) (p : Fin k → Nat) : Nat := prodPowFin k p p
def klDen (k : Nat) (p q : Fin k → Nat) : Nat := prodPowFin k q p

private theorem self_pow_pos_for_kernel {n : Nat} (Trow p : Fin n → Nat) :
    0 < prodFinNat n (fun i => Trow i ^ (Trow i * p i)) := by
  apply prodFinNat_pos
  intro i
  by_cases h0 : Trow i = 0
  · simp [h0]
  · exact nat_pow_pos (Nat.pos_of_ne_zero h0) _

/-- Per-output-state contraction lemma (weak): canceling the common factor `∏_i T(j, i)^{T(j, i) p_i}`
    from Log-Sum applied to `a_i = T(j, i) p_i`, `b_i = T(j, i) q_i`. -/
theorem markov_per_state_contraction_weak {m n : Nat} (K : MarkovKernel m n)
    (p q : Fin n → Nat) (j : Fin m) :
    (markovApply K p j) ^ (markovApply K p j) *
      prodFinNat n (fun i => q i ^ (K.T j i * p i)) ≤
    (markovApply K q j) ^ (markovApply K p j) *
      prodFinNat n (fun i => p i ^ (K.T j i * p i)) := by
  let a : Fin n → Nat := fun i => K.T j i * p i
  let b : Fin n → Nat := fun i => K.T j i * q i
  have hls := exact_integer_log_sum_weak a b
  let C : Nat := prodFinNat n (fun i => K.T j i ^ (K.T j i * p i))
  have hC_pos : 0 < C := self_pow_pos_for_kernel (K.T j) p
  have hlhs : prodPowFin n b a = C * prodFinNat n (fun i => q i ^ (K.T j i * p i)) := by
    unfold prodPowFin
    have h1 : ∀ i : Fin n, b i ^ a i = K.T j i ^ (K.T j i * p i) * q i ^ (K.T j i * p i) := by
      intro i; exact Nat.mul_pow (K.T j i) (q i) (K.T j i * p i)
    rw [prodFinNat_congr h1, prodFinNat_mul]
  have hrhs : prodPowFin n a a = C * prodFinNat n (fun i => p i ^ (K.T j i * p i)) := by
    unfold prodPowFin
    have h1 : ∀ i : Fin n, a i ^ a i = K.T j i ^ (K.T j i * p i) * p i ^ (K.T j i * p i) := by
      intro i; exact Nat.mul_pow (K.T j i) (p i) (K.T j i * p i)
    rw [prodFinNat_congr h1, prodFinNat_mul]
  change sumFinNat n a ^ sumFinNat n a * prodPowFin n b a ≤
    sumFinNat n b ^ sumFinNat n a * prodPowFin n a a at hls
  rw [hlhs, hrhs] at hls
  have hrew1 : sumFinNat n a ^ sumFinNat n a *
      (C * prodFinNat n (fun i => q i ^ (K.T j i * p i))) =
      C * (sumFinNat n a ^ sumFinNat n a * prodFinNat n (fun i => q i ^ (K.T j i * p i))) := by
    rw [← Nat.mul_assoc, Nat.mul_comm _ C, Nat.mul_assoc]
  have hrew2 : sumFinNat n b ^ sumFinNat n a *
      (C * prodFinNat n (fun i => p i ^ (K.T j i * p i))) =
      C * (sumFinNat n b ^ sumFinNat n a * prodFinNat n (fun i => p i ^ (K.T j i * p i))) := by
    rw [← Nat.mul_assoc, Nat.mul_comm _ C, Nat.mul_assoc]
  rw [hrew1, hrew2] at hls
  exact nat_le_of_mul_le_mul_left hC_pos hls

/-- Per-output-state contraction lemma (strict): if output state `j` receives positive mass from
    two input states `i₁, i₂` with distinct likelihood ratios `p i₁ * q i₂ ≠ p i₂ * q i₁`,
    the contraction at state `j` is STRICT. -/
theorem markov_per_state_contraction_strict {m n : Nat} (K : MarkovKernel m n)
    (p q : Fin n → Nat) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (j : Fin m) (i₁ i₂ : Fin n)
    (hT1 : 0 < K.T j i₁) (hT2 : 0 < K.T j i₂)
    (hratio : p i₁ * q i₂ ≠ p i₂ * q i₁) :
    (markovApply K p j) ^ (markovApply K p j) *
      prodFinNat n (fun i => q i ^ (K.T j i * p i)) <
    (markovApply K q j) ^ (markovApply K p j) *
      prodFinNat n (fun i => p i ^ (K.T j i * p i)) := by
  let a : Fin n → Nat := fun i => K.T j i * p i
  let b : Fin n → Nat := fun i => K.T j i * q i
  have hab : ∀ i : Fin n, 0 < a i → 0 < b i := by
    intro i hai
    have hTi : 0 < K.T j i := by
      by_cases h0 : K.T j i = 0
      · simp [a, h0] at hai
      · exact Nat.pos_of_ne_zero h0
    exact Nat.mul_pos hTi (hq i)
  have hnonprop : ∃ i : Fin n, a i * sumFinNat n b ≠ b i * sumFinNat n a := by
    rcases fin_all_or_exists_not n (fun i => decide (a i * sumFinNat n b = b i * sumFinNat n a)) with
      hall | ⟨i₀, hfalse⟩
    · exfalso
      have h1 : a i₁ * sumFinNat n b = b i₁ * sumFinNat n a := of_decide_eq_true (hall i₁)
      have h2 : a i₂ * sumFinNat n b = b i₂ * sumFinNat n a := of_decide_eq_true (hall i₂)
      have h1' : K.T j i₁ * (p i₁ * sumFinNat n b) = K.T j i₁ * (q i₁ * sumFinNat n a) := by
        simpa [a, b, Nat.mul_assoc] using h1
      have h2' : K.T j i₂ * (p i₂ * sumFinNat n b) = K.T j i₂ * (q i₂ * sumFinNat n a) := by
        simpa [a, b, Nat.mul_assoc] using h2
      have hp1 : p i₁ * sumFinNat n b = q i₁ * sumFinNat n a :=
        Nat.eq_of_mul_eq_mul_left hT1 h1'
      have hp2 : p i₂ * sumFinNat n b = q i₂ * sumFinNat n a :=
        Nat.eq_of_mul_eq_mul_left hT2 h2'
      have hA_pos : 0 < sumFinNat n a :=
        Nat.lt_of_lt_of_le (Nat.mul_pos hT1 (hp i₁)) (le_sumFinNat a i₁)
      have hcross : (p i₁ * q i₂) * sumFinNat n a = (p i₂ * q i₁) * sumFinNat n a := by
        calc (p i₁ * q i₂) * sumFinNat n a
            = p i₁ * (q i₂ * sumFinNat n a) := Nat.mul_assoc _ _ _
          _ = p i₁ * (p i₂ * sumFinNat n b) := by rw [← hp2]
          _ = p i₂ * (p i₁ * sumFinNat n b) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (p i₁) (p i₂), Nat.mul_assoc]
          _ = p i₂ * (q i₁ * sumFinNat n a) := by rw [hp1]
          _ = (p i₂ * q i₁) * sumFinNat n a := (Nat.mul_assoc _ _ _).symm
      exact hratio (Nat.eq_of_mul_eq_mul_right hA_pos hcross)
    · exact ⟨i₀, of_decide_eq_false hfalse⟩
  have hls := exact_integer_log_sum_strict a b hab hnonprop
  let C : Nat := prodFinNat n (fun i => K.T j i ^ (K.T j i * p i))
  have hlhs : prodPowFin n b a = C * prodFinNat n (fun i => q i ^ (K.T j i * p i)) := by
    unfold prodPowFin
    have h1 : ∀ i : Fin n, b i ^ a i = K.T j i ^ (K.T j i * p i) * q i ^ (K.T j i * p i) := by
      intro i; exact Nat.mul_pow (K.T j i) (q i) (K.T j i * p i)
    rw [prodFinNat_congr h1, prodFinNat_mul]
  have hrhs : prodPowFin n a a = C * prodFinNat n (fun i => p i ^ (K.T j i * p i)) := by
    unfold prodPowFin
    have h1 : ∀ i : Fin n, a i ^ a i = K.T j i ^ (K.T j i * p i) * p i ^ (K.T j i * p i) := by
      intro i; exact Nat.mul_pow (K.T j i) (p i) (K.T j i * p i)
    rw [prodFinNat_congr h1, prodFinNat_mul]
  change sumFinNat n a ^ sumFinNat n a * prodPowFin n b a <
    sumFinNat n b ^ sumFinNat n a * prodPowFin n a a at hls
  rw [hlhs, hrhs] at hls
  have hrew1 : sumFinNat n a ^ sumFinNat n a *
      (C * prodFinNat n (fun i => q i ^ (K.T j i * p i))) =
      C * (sumFinNat n a ^ sumFinNat n a * prodFinNat n (fun i => q i ^ (K.T j i * p i))) := by
    rw [← Nat.mul_assoc, Nat.mul_comm _ C, Nat.mul_assoc]
  have hrew2 : sumFinNat n b ^ sumFinNat n a *
      (C * prodFinNat n (fun i => p i ^ (K.T j i * p i))) =
      C * (sumFinNat n b ^ sumFinNat n a * prodFinNat n (fun i => p i ^ (K.T j i * p i))) := by
    rw [← Nat.mul_assoc, Nat.mul_comm _ C, Nat.mul_assoc]
  rw [hrew1, hrew2] at hls
  exact nat_lt_of_mul_lt_mul_left hls

private theorem markov_double_prod_collapse {m n : Nat} (K : MarkovKernel m n)
    (base p : Fin n → Nat) :
    prodFinNat m (fun j => prodFinNat n (fun i => base i ^ (K.T j i * p i))) =
      (prodPowFin n base p) ^ K.D := by
  rw [prodFinNat_swap]
  have hinner : ∀ i : Fin n,
      prodFinNat m (fun j => base i ^ (K.T j i * p i)) = (base i ^ p i) ^ K.D := by
    intro i
    rw [← pow_sumFinNat, sumFinNat_mul_right, K.col_sum i, Nat.mul_comm K.D (p i), Nat.pow_mul]
  rw [prodFinNat_congr hinner, prodFinNat_pow]
  rfl

/-- **Exact Integer Data Processing Inequality (DPI — Weak Form):**
    For ANY finite column-stochastic integer Markov channel `K` (column sum `D > 0`) and
    ANY distributions `p, q : Fin n → Nat`:
    `klNum (Tp) * (klDen p q) ^ D ≤ klDen (Tp) (Tq) * (klNum p) ^ D`,
    i.e., `D_KL^mult(Tp ‖ Tq) ≤ (D_KL^mult(p ‖ q))^D`, algebraically equivalent to
    `D_KL(Tp ‖ Tq) ≤ D_KL(p ‖ q)`. -/
theorem markov_dpi_weak {m n : Nat} (K : MarkovKernel m n) (p q : Fin n → Nat) :
    klNum m (markovApply K p) * (klDen n p q) ^ K.D ≤
      klDen m (markovApply K p) (markovApply K q) * (klNum n p) ^ K.D := by
  have hprod := prodFinNat_le_prodFinNat (fun j => markov_per_state_contraction_weak K p q j)
  rw [prodFinNat_mul, prodFinNat_mul] at hprod
  rw [markov_double_prod_collapse K q p, markov_double_prod_collapse K p p] at hprod
  exact hprod

/-- **Exact Integer Data Processing Inequality (DPI — Strict Contraction):**
    Whenever there exists an output state `j` and two input states `i₁, i₂` with positive
    transition weights `T j i₁ > 0`, `T j i₂ > 0` and distinct likelihood ratios
    `p i₁ * q i₂ ≠ p i₂ * q i₁`, relative entropy contracts STRICTLY:
    `klNum (Tp) * (klDen p q) ^ D < klDen (Tp) (Tq) * (klNum p) ^ D`. -/
theorem markov_dpi_strict {m n : Nat} (K : MarkovKernel m n)
    (p q : Fin n → Nat) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hmix : ∃ (j : Fin m) (i₁ i₂ : Fin n),
      0 < K.T j i₁ ∧ 0 < K.T j i₂ ∧ p i₁ * q i₂ ≠ p i₂ * q i₁) :
    klNum m (markovApply K p) * (klDen n p q) ^ K.D <
      klDen m (markovApply K p) (markovApply K q) * (klNum n p) ^ K.D := by
  rcases hmix with ⟨j₀, i₁, i₂, hT1, hT2, hratio⟩
  have hrhs_pos : ∀ j : Fin m,
      0 < (markovApply K q j) ^ (markovApply K p j) *
            prodFinNat n (fun i => p i ^ (K.T j i * p i)) := by
    intro j
    apply Nat.mul_pos
    · by_cases h0 : markovApply K p j = 0
      · simp [h0]
      · have hpos_p : 0 < markovApply K p j := Nat.pos_of_ne_zero h0
        have hex : ∃ i : Fin n, 0 < K.T j i := by
          rcases fin_all_or_exists_not n (fun i => decide (K.T j i = 0)) with hall | ⟨i, hfalse⟩
          · exfalso
            have hz : markovApply K p j = 0 := by
              unfold markovApply
              have hcongr : ∀ i : Fin n, K.T j i * p i = 0 := by
                intro i; rw [of_decide_eq_true (hall i), Nat.zero_mul]
              rw [sumFinNat_congr hcongr, sumFinNat_zero]
            omega
          · exact ⟨i, Nat.pos_of_ne_zero (of_decide_eq_false hfalse)⟩
        rcases hex with ⟨i, hTi⟩
        have hq_j : 0 < markovApply K q j :=
          Nat.lt_of_lt_of_le (Nat.mul_pos hTi (hq i))
            (le_sumFinNat (fun r => K.T j r * q r) i)
        exact nat_pow_pos hq_j _
    · exact prodFinNat_pos (fun i => nat_pow_pos (hp i) _)
  have hprod := prodFinNat_lt_prodFinNat
    (fun j => markov_per_state_contraction_weak K p q j)
    hrhs_pos
    ⟨j₀, markov_per_state_contraction_strict K p q hp hq j₀ i₁ i₂ hT1 hT2 hratio⟩
  rw [prodFinNat_mul, prodFinNat_mul] at hprod
  rw [markov_double_prod_collapse K q p, markov_double_prod_collapse K p p] at hprod
  exact hprod

/-- Deterministic coarse-graining kernel induced by a microstate-to-macrostate partition map
    `f : Fin n → Fin m` (`D = 1`). -/
def coarseGrainingKernel {m n : Nat} (f : Fin n → Fin m) : MarkovKernel m n where
  T := fun j i => if f i = j then 1 else 0
  D := 1
  D_pos := by decide
  col_sum := by
    intro i
    have hcongr : ∀ j : Fin m, (if f i = j then 1 else 0) = (if j = f i then 1 else 0) := by
      intro j
      by_cases h : f i = j
      · simp [h]
      · have h' : j ≠ f i := fun he => h he.symm
        simp [h, h']
    rw [sumFinNat_congr hcongr, sumFinNat_single]

/-- **Exact Integer Coarse-Graining Monotonicity (Weak & Strict):**
    Lumping microstates `Fin n` into macrostates `Fin m` via `f` never increases relative
    entropy (`D = 1`), and strictly decreases it whenever two microstates in the same
    macrostate have distinct likelihood ratios `p i₁ * q i₂ ≠ p i₂ * q i₁`. -/
theorem coarse_graining_dpi_weak {m n : Nat} (f : Fin n → Fin m) (p q : Fin n → Nat) :
    let K := coarseGrainingKernel f
    klNum m (markovApply K p) * klDen n p q ≤
      klDen m (markovApply K p) (markovApply K q) * klNum n p := by
  intro K
  have h := markov_dpi_weak K p q
  simpa [K, coarseGrainingKernel] using h

theorem coarse_graining_dpi_strict {m n : Nat} (f : Fin n → Fin m)
    (p q : Fin n → Nat) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (i₁ i₂ : Fin n) (hsame : f i₁ = f i₂) (hratio : p i₁ * q i₂ ≠ p i₂ * q i₁) :
    let K := coarseGrainingKernel f
    klNum m (markovApply K p) * klDen n p q <
      klDen m (markovApply K p) (markovApply K q) * klNum n p := by
  intro K
  have h := markov_dpi_strict K p q hp hq ⟨f i₁, i₁, i₂,
    by simp [K, coarseGrainingKernel],
    by simp [K, coarseGrainingKernel, hsame],
    hratio⟩
  simpa [K, coarseGrainingKernel] using h

/-! ## Section 5: Detailed Balance & Exact Multiplicative Discrete Markov-Chain H-Theorem -/

/-- Exact integer detailed balance with respect to `π`: `T(j, i) * π_i = T(i, j) * π_j`. -/
def SatisfiesDetailedBalance {n : Nat} (K : MarkovKernel n n) (π : Fin n → Nat) : Prop :=
  ∀ i j : Fin n, K.T j i * π i = K.T i j * π j

/-- Exact integer stationarity: `(T π)_j = D * π_j` for every state `j`. -/
def IsStationary {n : Nat} (K : MarkovKernel n n) (π : Fin n → Nat) : Prop :=
  ∀ j : Fin n, markovApply K π j = K.D * π j

/-- **Microscopic Reversibility Implies Macroscopic Stationarity:**
    Every integer Markov kernel satisfying detailed balance with respect to `π` leaves
    `π` stationary (`T π = D · π`). -/
theorem detailed_balance_implies_stationary {n : Nat} (K : MarkovKernel n n) (π : Fin n → Nat)
    (hdb : SatisfiesDetailedBalance K π) : IsStationary K π := by
  intro j
  unfold markovApply
  have hswap : ∀ i : Fin n, K.T j i * π i = K.T i j * π j := fun i => hdb i j
  rw [sumFinNat_congr hswap, sumFinNat_mul_right, K.col_sum j]

/-- Helper: scaling the reference distribution in `klDen` by a constant `c` pulls out `c ^ (∑ p_i)`. -/
theorem klDen_scale_right {n : Nat} (p q : Fin n → Nat) (c : Nat) :
    klDen n p (fun i => c * q i) = c ^ (sumFinNat n p) * klDen n p q := by
  unfold klDen prodPowFin
  have h1 : ∀ i : Fin n, (c * q i) ^ p i = c ^ p i * q i ^ p i :=
    fun i => Nat.mul_pow c (q i) (p i)
  rw [prodFinNat_congr h1, prodFinNat_mul, ← pow_sumFinNat]

/-- **Exact Multiplicative Discrete Markov-Chain H-Theorem (Single-Step Weak Form):**
    For ANY finite Markov chain `K` with stationary distribution `π` (`T π = D · π`) and
    ANY distribution `p`, the relative entropy against `π` is non-increasing in one step:
    `klNum(Tp) * (klDen p π)^D ≤ D^(D * ∑ p_i) * klDen(Tp, π) * (klNum p)^D`. -/
theorem markov_h_theorem_weak {n : Nat} (K : MarkovKernel n n)
    (π p : Fin n → Nat) (hstat : IsStationary K π) :
    klNum n (markovApply K p) * (klDen n p π) ^ K.D ≤
      K.D ^ (K.D * sumFinNat n p) * klDen n (markovApply K p) π * (klNum n p) ^ K.D := by
  have hdpi := markov_dpi_weak K p π
  have hTpi : klDen n (markovApply K p) (markovApply K π) =
      K.D ^ (K.D * sumFinNat n p) * klDen n (markovApply K p) π := by
    have hcongr : klDen n (markovApply K p) (markovApply K π) =
        klDen n (markovApply K p) (fun j => K.D * π j) := by
      unfold klDen prodPowFin
      exact prodFinNat_congr (fun j => by rw [hstat j])
    rw [hcongr, klDen_scale_right, markovApply_total_mass]
  rw [hTpi] at hdpi
  exact hdpi

/-- **Exact Multiplicative Discrete Markov-Chain H-Theorem (Single-Step Strict Form):**
    If `π` is a positive stationary distribution, `p` is strictly positive, and two states with
    different equilibrium ratios `p i₁ * π i₂ ≠ p i₂ * π i₁` have positive transition
    weight into a common target state `j`, then relative entropy strictly decreases. -/
theorem markov_h_theorem_strict {n : Nat} (K : MarkovKernel n n)
    (π p : Fin n → Nat) (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i)
    (hstat : IsStationary K π)
    (hmix : ∃ (j i₁ i₂ : Fin n),
      0 < K.T j i₁ ∧ 0 < K.T j i₂ ∧ p i₁ * π i₂ ≠ p i₂ * π i₁) :
    klNum n (markovApply K p) * (klDen n p π) ^ K.D <
      K.D ^ (K.D * sumFinNat n p) * klDen n (markovApply K p) π * (klNum n p) ^ K.D := by
  have hdpi := markov_dpi_strict K p π hp hπ hmix
  have hTpi : klDen n (markovApply K p) (markovApply K π) =
      K.D ^ (K.D * sumFinNat n p) * klDen n (markovApply K p) π := by
    have hcongr : klDen n (markovApply K p) (markovApply K π) =
        klDen n (markovApply K p) (fun j => K.D * π j) := by
      unfold klDen prodPowFin
      exact prodFinNat_congr (fun j => by rw [hstat j])
    rw [hcongr, klDen_scale_right, markovApply_total_mass]
  rw [hTpi] at hdpi
  exact hdpi

/-- `t`-step iterated Markov evolution `p^{(t)} = T^t p`. -/
def iterMarkov {n : Nat} (K : MarkovKernel n n) : Nat → (Fin n → Nat) → (Fin n → Nat)
  | 0, p => p
  | t + 1, p => markovApply K (iterMarkov K t p)

/-- Stationarity is preserved at every step: `T^t π = D^t · π`. -/
theorem iterMarkov_stationary {n : Nat} (K : MarkovKernel n n) (π : Fin n → Nat)
    (hstat : IsStationary K π) :
    ∀ (t : Nat) (j : Fin n), iterMarkov K t π j = K.D ^ t * π j := by
  intro t
  induction t with
  | zero =>
    intro j; simp [iterMarkov]
  | succ s ih =>
    intro j
    change markovApply K (iterMarkov K s π) j = K.D ^ (s + 1) * π j
    unfold markovApply
    have h1 : ∀ i : Fin n, K.T j i * iterMarkov K s π i = K.D ^ s * (K.T j i * π i) := by
      intro i
      rw [ih i, ← Nat.mul_assoc, Nat.mul_comm (K.T j i) (K.D ^ s), Nat.mul_assoc]
    rw [sumFinNat_congr h1, sumFinNat_mul_left]
    change K.D ^ s * markovApply K π j = K.D ^ (s + 1) * π j
    rw [hstat j, ← Nat.mul_assoc, ← Nat.pow_succ]

/-- Step-`t` scaled multiplicative KL numerator `N_t = ∏ (p^{(t)}_i)^{p^{(t)}_i}` and
    stationary-reference denominator `M_t = ∏ (D^t π_i)^{p^{(t)}_i}`. -/
def stepKlNum {n : Nat} (K : MarkovKernel n n) (p : Fin n → Nat) (t : Nat) : Nat :=
  klNum n (iterMarkov K t p)

def stepKlDen {n : Nat} (K : MarkovKernel n n) (π p : Fin n → Nat) (t : Nat) : Nat :=
  klDen n (iterMarkov K t p) (fun i => K.D ^ t * π i)

theorem stepKlDen_pos {n : Nat} (K : MarkovKernel n n) (π p : Fin n → Nat)
    (hπ : ∀ i, 0 < π i) (t : Nat) :
    0 < stepKlDen K π p t := by
  unfold stepKlDen klDen prodPowFin
  exact prodFinNat_pos (fun i => nat_pow_pos (Nat.mul_pos (nat_pow_pos K.D_pos t) (hπ i)) _)

/-- Single-step inequality in telescoping `(N_t, M_t)` form: `N_{t+1} * M_t^D ≤ M_{t+1} * N_t^D`. -/
theorem boltzmann_h_step_telescope {n : Nat} (K : MarkovKernel n n)
    (π p : Fin n → Nat) (hstat : IsStationary K π) (t : Nat) :
    stepKlNum K p (t + 1) * (stepKlDen K π p t) ^ K.D ≤
      stepKlDen K π p (t + 1) * (stepKlNum K p t) ^ K.D := by
  have hdpi := markov_dpi_weak K (iterMarkov K t p) (iterMarkov K t π)
  have heq_t : klDen n (iterMarkov K t p) (iterMarkov K t π) = stepKlDen K π p t := by
    unfold stepKlDen klDen prodPowFin
    exact prodFinNat_congr (fun i => by rw [iterMarkov_stationary K π hstat t i])
  have heq_t1 : klDen n (markovApply K (iterMarkov K t p)) (markovApply K (iterMarkov K t π)) =
      stepKlDen K π p (t + 1) := by
    unfold stepKlDen klDen prodPowFin
    exact prodFinNat_congr (fun i => by
      change (iterMarkov K (t + 1) π i) ^ (iterMarkov K (t + 1) p i) = _
      rw [iterMarkov_stationary K π hstat (t + 1) i])
  rw [heq_t, heq_t1] at hdpi
  exact hdpi

/-- **Multi-Step Discrete Markov-Chain H-Theorem (Arbitrary Horizon `k`):**
    For ANY starting time `t` and ANY horizon `k : Nat`,
    `N_{t + k} * M_t^(D^k) ≤ M_{t + k} * N_t^(D^k)`,
    i.e., `D_KL(p^{(t+k)} ‖ π) ≤ D_KL(p^{(t)} ‖ π)` across arbitrary discrete time intervals. -/
theorem markov_h_theorem_multistep {n : Nat} (K : MarkovKernel n n)
    (π p : Fin n → Nat) (hπ : ∀ i, 0 < π i) (hstat : IsStationary K π) (t : Nat) :
    ∀ k : Nat,
      stepKlNum K p (t + k) * (stepKlDen K π p t) ^ (K.D ^ k) ≤
        stepKlDen K π p (t + k) * (stepKlNum K p t) ^ (K.D ^ k) := by
  intro k
  induction k with
  | zero =>
    simp [Nat.mul_comm]
  | succ s ih =>
    have hpow := nat_pow_le_pow_left ih K.D
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_succ] at hpow
    have hstep := boltzmann_h_step_telescope K π p hstat (t + s)
    have hmul1 : (stepKlNum K p (t + s + 1) * (stepKlDen K π p (t + s)) ^ K.D) *
        (stepKlDen K π p t) ^ (K.D ^ (s + 1)) ≤
        (stepKlDen K π p (t + s + 1) * (stepKlNum K p (t + s)) ^ K.D) *
        (stepKlDen K π p t) ^ (K.D ^ (s + 1)) :=
      Nat.mul_le_mul_right _ hstep
    have hmul2 : stepKlDen K π p (t + s + 1) *
        ((stepKlNum K p (t + s)) ^ K.D * (stepKlDen K π p t) ^ (K.D ^ (s + 1))) ≤
        stepKlDen K π p (t + s + 1) *
        ((stepKlDen K π p (t + s)) ^ K.D * (stepKlNum K p t) ^ (K.D ^ (s + 1))) :=
      Nat.mul_le_mul_left _ hpow
    have hmul1' : (stepKlNum K p (t + s + 1) * (stepKlDen K π p (t + s)) ^ K.D) *
        (stepKlDen K π p t) ^ (K.D ^ (s + 1)) ≤
        stepKlDen K π p (t + s + 1) *
        ((stepKlNum K p (t + s)) ^ K.D * (stepKlDen K π p t) ^ (K.D ^ (s + 1))) := by
      rw [← Nat.mul_assoc]
      exact hmul1
    have hcomb := Nat.le_trans hmul1' hmul2
    have hM_pos : 0 < (stepKlDen K π p (t + s)) ^ K.D :=
      nat_pow_pos (stepKlDen_pos K π p hπ (t + s)) K.D
    have hrewL : stepKlNum K p (t + s + 1) * (stepKlDen K π p (t + s)) ^ K.D *
        (stepKlDen K π p t) ^ (K.D ^ (s + 1)) =
        (stepKlDen K π p (t + s)) ^ K.D *
        (stepKlNum K p (t + s + 1) * (stepKlDen K π p t) ^ (K.D ^ (s + 1))) := by
      calc stepKlNum K p (t + s + 1) * (stepKlDen K π p (t + s)) ^ K.D *
              (stepKlDen K π p t) ^ (K.D ^ (s + 1))
          = ((stepKlDen K π p (t + s)) ^ K.D * stepKlNum K p (t + s + 1)) *
              (stepKlDen K π p t) ^ (K.D ^ (s + 1)) := by rw [Nat.mul_comm (stepKlNum _ _ _)]
        _ = (stepKlDen K π p (t + s)) ^ K.D *
              (stepKlNum K p (t + s + 1) * (stepKlDen K π p t) ^ (K.D ^ (s + 1))) :=
            Nat.mul_assoc _ _ _
    have hrewR : stepKlDen K π p (t + s + 1) *
        ((stepKlDen K π p (t + s)) ^ K.D * (stepKlNum K p t) ^ (K.D ^ (s + 1))) =
        (stepKlDen K π p (t + s)) ^ K.D *
        (stepKlDen K π p (t + s + 1) * (stepKlNum K p t) ^ (K.D ^ (s + 1))) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (stepKlDen K π p (t + s + 1)), Nat.mul_assoc]
    rw [hrewL, hrewR] at hcomb
    have hres := nat_le_of_mul_le_mul_left hM_pos hcomb
    simpa [Nat.add_assoc] using hres

/-- **Exact Equilibrium Floor (Second-Law Lower Bound):**
    For `p` of the same total mass as `π` (`∑ p_i = ∑ π_i`), at EVERY time step `t`,
    `M_t ≤ N_t` (i.e., `D_KL(p^{(t)} ‖ π) ≥ 0`), with strict `<` whenever `∀ i, 0 < π i`
    and `p^{(t)} ≠ D^t · π`. -/
theorem markov_h_theorem_equilibrium_floor {n : Nat} (K : MarkovKernel n n)
    (π p : Fin n → Nat)
    (hmass : sumFinNat n p = sumFinNat n π) (t : Nat) :
    stepKlDen K π p t ≤ stepKlNum K p t := by
  have htot : sumFinNat n (iterMarkov K t p) = sumFinNat n (fun i => K.D ^ t * π i) := by
    have hiter : ∀ s : Nat, sumFinNat n (iterMarkov K s p) = K.D ^ s * sumFinNat n p := by
      intro s
      induction s with
      | zero => simp [iterMarkov]
      | succ r ih =>
        change sumFinNat n (markovApply K (iterMarkov K r p)) = K.D ^ (r + 1) * sumFinNat n p
        rw [markovApply_total_mass, ih, ← Nat.mul_assoc, Nat.mul_comm K.D (K.D ^ r), ← Nat.pow_succ]
    rw [hiter t, hmass, sumFinNat_mul_left]
  exact gibbs_kl_nonneg_equal_mass (iterMarkov K t p) (fun i => K.D ^ t * π i) htot

theorem markov_h_theorem_equilibrium_floor_strict {n : Nat} (K : MarkovKernel n n)
    (π p : Fin n → Nat) (hπ : ∀ i, 0 < π i)
    (hmass : sumFinNat n p = sumFinNat n π) (t : Nat)
    (hne : ∃ i : Fin n, iterMarkov K t p i ≠ K.D ^ t * π i) :
    stepKlDen K π p t < stepKlNum K p t := by
  have htot : sumFinNat n (iterMarkov K t p) = sumFinNat n (fun i => K.D ^ t * π i) := by
    have hiter : ∀ s : Nat, sumFinNat n (iterMarkov K s p) = K.D ^ s * sumFinNat n p := by
      intro s
      induction s with
      | zero => simp [iterMarkov]
      | succ r ih =>
        change sumFinNat n (markovApply K (iterMarkov K r p)) = K.D ^ (r + 1) * sumFinNat n p
        rw [markovApply_total_mass, ih, ← Nat.mul_assoc, Nat.mul_comm K.D (K.D ^ r), ← Nat.pow_succ]
    rw [hiter t, hmass, sumFinNat_mul_left]
  have hqpos : ∀ i : Fin n, 0 < K.D ^ t * π i :=
    fun i => Nat.mul_pos (nat_pow_pos K.D_pos t) (hπ i)
  exact gibbs_kl_strict_equal_mass (iterMarkov K t p) (fun i => K.D ^ t * π i) hqpos htot hne

/-! ## Section 6: Exact Doubly-Stochastic Arrow of Time (T-Transforms & Majorization) -/

/-- A doubly-stochastic integer-scaled Markov matrix (`∀ i, ∑_j T j i = D` AND `∀ j, ∑_i T j i = D`). -/
structure DoublyStochasticKernel (n : Nat) extends MarkovKernel n n where
  row_sum : ∀ j : Fin n, sumFinNat n (fun i => T j i) = D

/-- The uniform vector `1 = (1, …, 1)` is stationary under every doubly-stochastic kernel. -/
theorem doubly_stochastic_uniform_stationary {n : Nat} (K : DoublyStochasticKernel n) :
    IsStationary K.toMarkovKernel (fun _ => 1) := by
  intro j
  unfold markovApply
  have h1 : ∀ i : Fin n, K.T j i * 1 = K.T j i := fun i => Nat.mul_one _
  rw [sumFinNat_congr h1, K.row_sum j, Nat.mul_one]

private theorem klDen_ones (n : Nat) (p : Fin n → Nat) : klDen n p (fun _ => 1) = 1 := by
  unfold klDen prodPowFin
  rw [prodFinNat_congr (fun i => Nat.one_pow (p i)), prodFinNat_one]

/-- **Doubly-Stochastic Entropy Monotonicity:**
    For EVERY doubly-stochastic integer Markov matrix `K` (row & column sum `D > 0`) and
    EVERY distribution `p : Fin n → Nat`:
    `∏_j (Tp)_j^{(Tp)_j} ≤ D^{D * ∑ p_i} * (∏_i p_i^{p_i})^D`,
    algebraically equivalent to `S(Tp) ≥ S(p)` for Shannon entropy. -/
theorem doubly_stochastic_shannon_entropy_weak {n : Nat} (K : DoublyStochasticKernel n)
    (p : Fin n → Nat) :
    prodPowFin n (markovApply K.toMarkovKernel p) (markovApply K.toMarkovKernel p) ≤
      K.D ^ (K.D * sumFinNat n p) * (prodPowFin n p p) ^ K.D := by
  have h := markov_h_theorem_weak K.toMarkovKernel (fun _ => 1) p
    (doubly_stochastic_uniform_stationary K)
  simpa [klNum, klDen_ones, Nat.one_pow] using h

/-- **Strict Doubly-Stochastic Entropy Monotonicity:**
    For strictly positive `p`, whenever any target state `j` mixes two states `i₁, i₂`
    with `p i₁ ≠ p i₂` (`T j i₁ > 0`, `T j i₂ > 0`), Shannon entropy
    STRICTLY increases. -/
theorem doubly_stochastic_shannon_entropy_strict {n : Nat} (K : DoublyStochasticKernel n)
    (p : Fin n → Nat) (hp : ∀ i, 0 < p i)
    (hmix : ∃ (j i₁ i₂ : Fin n), 0 < K.T j i₁ ∧ 0 < K.T j i₂ ∧ p i₁ ≠ p i₂) :
    prodPowFin n (markovApply K.toMarkovKernel p) (markovApply K.toMarkovKernel p) <
      K.D ^ (K.D * sumFinNat n p) * (prodPowFin n p p) ^ K.D := by
  rcases hmix with ⟨j, i₁, i₂, hT1, hT2, hne⟩
  have h := markov_h_theorem_strict K.toMarkovKernel (fun _ => 1) p
    (fun _ => Nat.zero_lt_one) hp (doubly_stochastic_uniform_stationary K)
    ⟨j, i₁, i₂, hT1, hT2, by simpa using hne⟩
  simpa [klNum, klDen_ones, Nat.one_pow] using h

/-- Elementary T-transform matrix mixing two distinct coordinates
    `i₁ ≠ i₂` by rational fraction `λ = r / D` (`0 < r < D`) and fixing all other coordinates. -/
def tTransformEntry {n : Nat} (i₁ i₂ : Fin n) (r D : Nat) (j i : Fin n) : Nat :=
  if i = i₁ then
    if j = i₁ then D - r else if j = i₂ then r else 0
  else if i = i₂ then
    if j = i₁ then r else if j = i₂ then D - r else 0
  else
    if j = i then D else 0

theorem tTransformEntry_symm {n : Nat} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (r D : Nat)
    (j i : Fin n) :
    tTransformEntry i₁ i₂ r D j i = tTransformEntry i₁ i₂ r D i j := by
  unfold tTransformEntry
  have hne' : i₂ ≠ i₁ := Ne.symm hne
  by_cases hi1 : i = i₁
  · rw [hi1]
    by_cases hj1 : j = i₁
    · rw [hj1]
    · by_cases hj2 : j = i₂
      · rw [hj2]; simp [hne']
      · simp [hj1, hj2, Ne.symm hj1]
  · by_cases hi2 : i = i₂
    · rw [hi2]
      by_cases hj1 : j = i₁
      · rw [hj1]; simp [hne']
      · by_cases hj2 : j = i₂
        · rw [hj2]
        · simp [hj1, hj2, hne', Ne.symm hj2]
    · by_cases hj1 : j = i₁
      · rw [hj1]; simp [hi1, hi2, Ne.symm hi1]
      · by_cases hj2 : j = i₂
        · rw [hj2]; simp [hi1, hi2, hne', Ne.symm hi2]
        · by_cases hij : j = i
          · rw [hij]
          · have hji : i ≠ j := fun h => hij h.symm
            simp [hi1, hi2, hj1, hj2, hij, hji]

def tTransformKernel {n : Nat} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (r D : Nat) (hr_lt : r < D) : DoublyStochasticKernel n where
  T := tTransformEntry i₁ i₂ r D
  D := D
  D_pos := by omega
  col_sum := by
    intro i
    unfold tTransformEntry
    by_cases hi1 : i = i₁
    · simp only [hi1, ↓reduceIte]
      rw [sumFinNat_pair hne (D - r) r]
      omega
    · by_cases hi2 : i = i₂
      · have hne' : i₂ ≠ i₁ := Ne.symm hne
        simp only [hi2, hne', ↓reduceIte]
        rw [sumFinNat_pair hne r (D - r)]
        omega
      · simp only [hi1, hi2, ↓reduceIte]
        rw [sumFinNat_single]
  row_sum := by
    intro j
    have hsym : ∀ i : Fin n, tTransformEntry i₁ i₂ r D j i = tTransformEntry i₁ i₂ r D i j :=
      fun i => tTransformEntry_symm hne r D j i
    rw [sumFinNat_congr hsym]
    unfold tTransformEntry
    by_cases hj1 : j = i₁
    · simp only [hj1, ↓reduceIte]
      rw [sumFinNat_pair hne (D - r) r]
      omega
    · by_cases hj2 : j = i₂
      · have hne' : i₂ ≠ i₁ := Ne.symm hne
        simp only [hj2, hne', ↓reduceIte]
        rw [sumFinNat_pair hne r (D - r)]
        omega
      · simp only [hj1, hj2, ↓reduceIte]
        rw [sumFinNat_single]

/-- Explicit coordinate formula for the action of an elementary T-transform on `p`. -/
theorem tTransform_apply_eq {n : Nat} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (r D : Nat) (hr_lt : r < D) (p : Fin n → Nat) (j : Fin n) :
    markovApply (tTransformKernel hne r D hr_lt).toMarkovKernel p j =
      if j = i₁ then (D - r) * p i₁ + r * p i₂
      else if j = i₂ then r * p i₁ + (D - r) * p i₂
      else D * p j := by
  unfold markovApply
  change sumFinNat n (fun i => tTransformEntry i₁ i₂ r D j i * p i) = _
  have hsym : ∀ i : Fin n,
      tTransformEntry i₁ i₂ r D j i * p i = tTransformEntry i₁ i₂ r D i j * p i :=
    fun i => by rw [tTransformEntry_symm hne r D j i]
  rw [sumFinNat_congr hsym]
  unfold tTransformEntry
  by_cases hj1 : j = i₁
  · rw [hj1]
    simp only [↓reduceIte]
    have hterm : ∀ i : Fin n,
        (if i = i₁ then D - r else if i = i₂ then r else 0) * p i =
          if i = i₁ then (D - r) * p i₁ else if i = i₂ then r * p i₂ else 0 := by
      intro i
      by_cases hi1 : i = i₁
      · rw [hi1]; simp
      · by_cases hi2 : i = i₂
        · rw [hi2]; simp [Ne.symm hne]
        · simp [hi1, hi2]
    rw [sumFinNat_congr hterm, sumFinNat_pair hne]
  · by_cases hj2 : j = i₂
    · rw [hj2]
      have hne' : i₂ ≠ i₁ := Ne.symm hne
      simp only [hne', ↓reduceIte]
      have hterm : ∀ i : Fin n,
          (if i = i₁ then r else if i = i₂ then D - r else 0) * p i =
            if i = i₁ then r * p i₁ else if i = i₂ then (D - r) * p i₂ else 0 := by
        intro i
        by_cases hi1 : i = i₁
        · rw [hi1]; simp
        · by_cases hi2 : i = i₂
          · rw [hi2]; simp [hne']
          · simp [hi1, hi2]
      rw [sumFinNat_congr hterm, sumFinNat_pair hne]
    · simp only [hj1, hj2, ↓reduceIte]
      have hterm : ∀ i : Fin n,
          (if i = j then D else 0) * p i = if i = j then D * p j else 0 := by
        intro i
        by_cases hij : i = j
        · rw [hij]; simp
        · simp [hij]
      rw [sumFinNat_congr hterm, sumFinNat_single]

/-- **Exact Elementary T-Transform Arrow of Time (All `n`, Rational `λ = r / D ∈ (0, 1)`):**
    Averaging any two distinct unequal states `p i₁ ≠ p i₂` strictly increases true
    Shannon–Boltzmann entropy. -/
theorem t_transform_shannon_entropy_strict {n : Nat} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (r D : Nat) (hr_pos : 0 < r) (hr_lt : r < D)
    (p : Fin n → Nat) (hp : ∀ i, 0 < p i) (hpne : p i₁ ≠ p i₂) :
    let K := tTransformKernel hne r D hr_lt
    prodPowFin n (markovApply K.toMarkovKernel p) (markovApply K.toMarkovKernel p) <
      D ^ (D * sumFinNat n p) * (prodPowFin n p p) ^ D := by
  intro K
  apply doubly_stochastic_shannon_entropy_strict K p hp
  refine ⟨i₁, i₁, i₂, ?_, ?_, hpne⟩
  · show 0 < tTransformEntry i₁ i₂ r D i₁ i₁
    simp [tTransformEntry]; omega
  · show 0 < tTransformEntry i₁ i₂ r D i₁ i₂
    simp [tTransformEntry, Ne.symm hne]; exact hr_pos

/-- **Binary Rational Robin-Hood / T-Transform Strict Entropy Increase:**
    For `a, b > 0` with `a ≠ b` and `0 < r < D`, setting `a' = (D - r) a + r b` and
    `b' = r a + (D - r) b`:
    `(a')^(a') * (b')^(b') < D^(D * (a + b)) * (a^a * b^b)^D`. -/
theorem robin_hood_two_state_strict {a b r D : Nat}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hr_pos : 0 < r) (hr_lt : r < D) :
    let a' := (D - r) * a + r * b
    let b' := r * a + (D - r) * b
    a' ^ a' * b' ^ b' < D ^ (D * (a + b)) * (a ^ a * b ^ b) ^ D := by
  intro a' b'
  let i₀ : Fin 2 := ⟨0, by decide⟩
  let i₁ : Fin 2 := ⟨1, by decide⟩
  have hne01 : i₀ ≠ i₁ := by decide
  let p : Fin 2 → Nat := fun i => if i = i₀ then a else b
  have hp : ∀ i : Fin 2, 0 < p i := by
    intro i; rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact ha
    | 1 => exact hb
  have hpne : p i₀ ≠ p i₁ := by simpa [p, i₀, i₁] using hne
  have h := t_transform_shannon_entropy_strict hne01 r D hr_pos hr_lt p hp hpne
  have hsum : sumFinNat 2 p = a + b := by
    simp [sumFinNat, p, i₀]
  have hprod : prodPowFin 2 p p = a ^ a * b ^ b := by
    simp [prodPowFin, prodFinNat, p, i₀]
  have hTp0 : markovApply (tTransformKernel hne01 r D hr_lt).toMarkovKernel p i₀ = a' := by
    rw [tTransform_apply_eq]; simp [p, i₀, i₁, a']
  have hTp1 : markovApply (tTransformKernel hne01 r D hr_lt).toMarkovKernel p i₁ = b' := by
    rw [tTransform_apply_eq]; simp [p, i₀, i₁, b']
  have hprodTp : prodPowFin 2
      (markovApply (tTransformKernel hne01 r D hr_lt).toMarkovKernel p)
      (markovApply (tTransformKernel hne01 r D hr_lt).toMarkovKernel p) =
      a' ^ a' * b' ^ b' := by
    simp only [prodPowFin, prodFinNat]
    change 1 * (markovApply (tTransformKernel hne01 r D hr_lt).toMarkovKernel p i₀) ^
        (markovApply (tTransformKernel hne01 r D hr_lt).toMarkovKernel p i₀) *
      (markovApply (tTransformKernel hne01 r D hr_lt).toMarkovKernel p i₁) ^
        (markovApply (tTransformKernel hne01 r D hr_lt).toMarkovKernel p i₁) = _
    rw [Nat.one_mul, hTp0, hTp1]
  dsimp only at h
  rw [hprodTp, hsum, hprod] at h
  exact h

/-- **Exact Unscaled Integer Robin-Hood Entropy Increase (Binary):**
    Moving integer mass `δ` from a richer state `a` to a poorer state `b` (`0 < b`, `0 < δ`,
    `b + δ < a`) strictly decreases `a^a * b^b` (strictly increases Shannon–Boltzmann entropy)
    with NO denominator scaling at all:
    `(a - δ)^(a - δ) * (b + δ)^(b + δ) < a^a * b^b`. -/
theorem robin_hood_unscaled_strict {a b δ : Nat}
    (hb : 0 < b) (hδ : 0 < δ) (hgap : b + δ < a) :
    (a - δ) ^ (a - δ) * (b + δ) ^ (b + δ) < a ^ a * b ^ b := by
  let D := a - b
  have ha : 0 < a := by omega
  have hne : a ≠ b := by omega
  have hδ_lt : δ < D := by omega
  have h := robin_hood_two_state_strict ha hb hne hδ hδ_lt
  have ha' : (D - δ) * a + δ * b = D * (a - δ) := by
    have h1 : D * a = D * (a - δ) + D * δ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : D * a = (D - δ) * a + δ * a := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h3 : δ * a = δ * b + δ * D := by
      rw [← Nat.mul_add]; congr 1; omega
    have h4 : D * δ = δ * D := Nat.mul_comm D δ
    omega
  have hb' : δ * a + (D - δ) * b = D * (b + δ) := by
    have h1 : D * b = (D - δ) * b + δ * b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : δ * a = δ * b + δ * D := by
      rw [← Nat.mul_add]; congr 1; omega
    have h3 : D * (b + δ) = D * b + D * δ := Nat.mul_add D b δ
    have h4 : D * δ = δ * D := Nat.mul_comm D δ
    omega
  simp only [] at h
  rw [ha', hb'] at h
  have hL : (D * (a - δ)) ^ (D * (a - δ)) * (D * (b + δ)) ^ (D * (b + δ)) =
      D ^ (D * (a + b)) * ((a - δ) ^ (a - δ) * (b + δ) ^ (b + δ)) ^ D := by
    rw [Nat.mul_pow, Nat.mul_pow]
    have hpow1 : (a - δ) ^ (D * (a - δ)) = ((a - δ) ^ (a - δ)) ^ D := by
      rw [Nat.mul_comm D (a - δ), Nat.pow_mul]
    have hpow2 : (b + δ) ^ (D * (b + δ)) = ((b + δ) ^ (b + δ)) ^ D := by
      rw [Nat.mul_comm D (b + δ), Nat.pow_mul]
    rw [hpow1, hpow2]
    have hDexp : D ^ (D * (a - δ)) * D ^ (D * (b + δ)) = D ^ (D * (a + b)) := by
      rw [← Nat.pow_add, ← Nat.mul_add]
      congr 2; omega
    calc (D ^ (D * (a - δ)) * ((a - δ) ^ (a - δ)) ^ D) *
            (D ^ (D * (b + δ)) * ((b + δ) ^ (b + δ)) ^ D)
        = (D ^ (D * (a - δ)) * D ^ (D * (b + δ))) *
            (((a - δ) ^ (a - δ)) ^ D * ((b + δ) ^ (b + δ)) ^ D) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (((a - δ) ^ (a - δ)) ^ D),
                Nat.mul_comm (((a - δ) ^ (a - δ)) ^ D) (D ^ (D * (b + δ))),
                Nat.mul_assoc (D ^ (D * (b + δ))), ← Nat.mul_assoc]
      _ = D ^ (D * (a + b)) * ((a - δ) ^ (a - δ) * (b + δ) ^ (b + δ)) ^ D := by
            rw [hDexp, ← Nat.mul_pow]
  rw [hL] at h
  exact nat_lt_of_pow_lt_pow_left (nat_lt_of_mul_lt_mul_left h)

/-- **Exact Unscaled `n`-State Robin-Hood Majorization Entropy Increase:**
    For ANY positive distribution `p : Fin n → Nat`, two distinct states `i₁ ≠ i₂`, and any
    integer transfer `0 < δ < p i₁ - p i₂`, transferring `δ` from `i₁` to `i₂` strictly
    decreases `∏ p_k^{p_k}` (strictly increases Shannon–Boltzmann entropy). -/
theorem robin_hood_kary_unscaled_strict {n : Nat} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (p : Fin n → Nat) (hp : ∀ i, 0 < p i) (δ : Nat)
    (hδ : 0 < δ) (hgap : p i₂ + δ < p i₁) :
    let p' : Fin n → Nat := fun k =>
      if k = i₁ then p i₁ - δ else if k = i₂ then p i₂ + δ else p k
    prodPowFin n p' p' < prodPowFin n p p := by
  intro p'
  let D := p i₁ - p i₂
  have hδ_lt : δ < D := by omega
  have hpne : p i₁ ≠ p i₂ := by omega
  have h := t_transform_shannon_entropy_strict hne δ D hδ hδ_lt p hp hpne
  have hTp_eq : ∀ k : Fin n,
      markovApply (tTransformKernel hne δ D hδ_lt).toMarkovKernel p k = D * p' k := by
    intro k
    rw [tTransform_apply_eq]
    by_cases hk1 : k = i₁
    · simp only [hk1, ↓reduceIte, p']
      have h1 : D * p i₁ = D * (p i₁ - δ) + D * δ := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h2 : D * p i₁ = (D - δ) * p i₁ + δ * p i₁ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h3 : δ * p i₁ = δ * p i₂ + δ * D := by
        rw [← Nat.mul_add]; congr 1; omega
      have h4 : D * δ = δ * D := Nat.mul_comm D δ
      omega
    · by_cases hk2 : k = i₂
      · rw [hk2]
        have hne' : i₂ ≠ i₁ := Ne.symm hne
        simp only [hne', ↓reduceIte, p']
        have h1 : D * p i₂ = (D - δ) * p i₂ + δ * p i₂ := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : δ * p i₁ = δ * p i₂ + δ * D := by
          rw [← Nat.mul_add]; congr 1; omega
        have h3 : D * (p i₂ + δ) = D * p i₂ + D * δ := Nat.mul_add D (p i₂) δ
        have h4 : D * δ = δ * D := Nat.mul_comm D δ
        omega
      · simp [hk1, hk2, p']
  have hsum_eq : sumFinNat n p' = sumFinNat n p := by
    have h1 : D * sumFinNat n p' = D * sumFinNat n p := by
      rw [← sumFinNat_mul_left, ← sumFinNat_congr hTp_eq, markovApply_total_mass]
      rfl
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) h1
  have hLHS : prodPowFin n
      (markovApply (tTransformKernel hne δ D hδ_lt).toMarkovKernel p)
      (markovApply (tTransformKernel hne δ D hδ_lt).toMarkovKernel p) =
      D ^ (D * sumFinNat n p) * (prodPowFin n p' p') ^ D := by
    unfold prodPowFin
    have h1 : ∀ k : Fin n,
        (markovApply (tTransformKernel hne δ D hδ_lt).toMarkovKernel p k) ^
          (markovApply (tTransformKernel hne δ D hδ_lt).toMarkovKernel p k) =
        D ^ (D * p' k) * (p' k ^ p' k) ^ D := by
      intro k
      rw [hTp_eq k, Nat.mul_pow]
      congr 1
      rw [Nat.mul_comm D (p' k), Nat.pow_mul]
    rw [prodFinNat_congr h1, prodFinNat_mul, ← pow_sumFinNat, sumFinNat_mul_left,
        hsum_eq, prodFinNat_pow]
  dsimp only at h
  rw [hLHS] at h
  exact nat_lt_of_pow_lt_pow_left (nat_lt_of_mul_lt_mul_left h)

/-- **Maximum-Entropy Theorem (Uniform Equilibrium Minimizes `∏ p_i^{p_i}`):**
    Among all integer distributions `p : Fin n → Nat` with fixed total mass `∑ p_i = n * M`
    (`M > 0`), the uniform distribution `(M, …, M)` uniquely minimizes `∏ p_i^{p_i}`
    (uniquely maximizes Shannon–Boltzmann entropy): `M^(n * M) ≤ ∏ p_i^{p_i}`,
    strictly `<` whenever `∃ i, p i ≠ M`. -/
theorem uniform_maximizes_shannon_entropy {n M : Nat} (p : Fin n → Nat)
    (htot : sumFinNat n p = n * M) :
    M ^ (n * M) ≤ prodPowFin n p p := by
  have hunif_sum : sumFinNat n (fun _ => M) = n * M := sumFinNat_const n M
  have hunif_prod : prodPowFin n (fun _ => M) p = M ^ (n * M) := by
    unfold prodPowFin
    rw [← pow_sumFinNat, htot]
  have h := gibbs_kl_nonneg_equal_mass p (fun _ => M) (by rw [htot, hunif_sum])
  rw [hunif_prod] at h
  exact h

theorem uniform_uniquely_maximizes_shannon_entropy {n M : Nat} (hM : 0 < M) (p : Fin n → Nat)
    (htot : sumFinNat n p = n * M) (hne : ∃ i : Fin n, p i ≠ M) :
    M ^ (n * M) < prodPowFin n p p := by
  have hunif_sum : sumFinNat n (fun _ => M) = n * M := sumFinNat_const n M
  have hunif_prod : prodPowFin n (fun _ => M) p = M ^ (n * M) := by
    unfold prodPowFin
    rw [← pow_sumFinNat, htot]
  have h := gibbs_kl_strict_equal_mass p (fun _ => M) (fun _ => hM)
    (by rw [htot, hunif_sum]) hne
  rw [hunif_prod] at h
  exact h

/-! ## Section 7: Concrete Non-Vacuity Witnesses -/

/-- Witness 1a: Exact Integer Log-Sum strict inequality for `a = (2, 1, 1)` (`A = 4`),
    `b = (1, 2, 3)` (`B = 6`): `4^4 * 1^2 * 2^1 * 3^1 = 1536 < 5184 = 6^4 * 2^2 * 1^1 * 1^1`. -/
def logSumWitnessA : Fin 3 → Nat
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1

def logSumWitnessB : Fin 3 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3

theorem log_sum_witness_strict_verified :
    let A := sumFinNat 3 logSumWitnessA
    let B := sumFinNat 3 logSumWitnessB
    A = 4 ∧ B = 6 ∧
    A ^ A * prodPowFin 3 logSumWitnessB logSumWitnessA = 1536 ∧
    B ^ A * prodPowFin 3 logSumWitnessA logSumWitnessA = 5184 ∧
    A ^ A * prodPowFin 3 logSumWitnessB logSumWitnessA <
      B ^ A * prodPowFin 3 logSumWitnessA logSumWitnessA := by
  decide

/-- Witness 1b: Exact proportionality equality for `a = (2, 4)` (`A = 6`), `b = (3, 6)` (`B = 9`). -/
def logSumPropA : Fin 2 → Nat | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4
def logSumPropB : Fin 2 → Nat | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 6

theorem log_sum_witness_proportional_eq_verified :
    let A := sumFinNat 2 logSumPropA
    let B := sumFinNat 2 logSumPropB
    A ^ A * prodPowFin 2 logSumPropB logSumPropA =
      B ^ A * prodPowFin 2 logSumPropA logSumPropA := by
  exact (exact_integer_log_sum_eq_iff logSumPropA logSumPropB
    (by intro i _; rcases i with ⟨v, _⟩; match v with | 0 => simp [logSumPropB] | 1 => simp [logSumPropB])).mpr
    (by intro i; rcases i with ⟨v, _⟩; match v with | 0 => rfl | 1 => rfl)

/-- Witness 2: 3-state asymmetric nearest-neighbor thermal Markov chain (`D = 4`)
    with Boltzmann Gibbs energies `E = (0, 1, 2)` at `β = ln 2`, giving non-uniform
    stationary distribution `π = (4, 2, 1)`.
    Transition matrix (column `i →` row `j`):
    ```
        [ 3  2  0 ]
    T = [ 1  1  2 ]    (each column sums to D = 4)
        [ 0  1  2 ]
    ```
    Notice `T(2, 0) = T(0, 2) = 0` (sparse nearest-neighbor birth-death chain). -/
def thermalBoltzmannChain : MarkovKernel 3 3 where
  T := fun j i =>
    match j, i with
    | ⟨0, _⟩, ⟨0, _⟩ => 3 | ⟨0, _⟩, ⟨1, _⟩ => 2 | ⟨0, _⟩, ⟨2, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => 2
    | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨2, _⟩ => 2
  D := 4
  D_pos := by decide
  col_sum := by
    intro i; rcases i with ⟨v, _⟩
    match v with | 0 => rfl | 1 => rfl | 2 => rfl

/-- Non-uniform Boltzmann stationary weights `π = (4, 2, 1)`. -/
def thermalPi : Fin 3 → Nat
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1

/-- Hot population-inverted initial state `p⁽⁰⁾ = (1, 2, 4)` (same total mass `7`). -/
def thermalInitP : Fin 3 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4

theorem thermal_chain_detailed_balance :
    SatisfiesDetailedBalance thermalBoltzmannChain thermalPi := by
  intro i j
  rcases i with ⟨vi, _⟩; rcases j with ⟨vj, _⟩
  match vi, vj with
  | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl
  | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl
  | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl

theorem thermal_chain_stationary :
    IsStationary thermalBoltzmannChain thermalPi :=
  detailed_balance_implies_stationary thermalBoltzmannChain thermalPi thermal_chain_detailed_balance

/-- Exact trajectory values:
    `p⁽⁰⁾ = (1, 2, 4)` → `p⁽¹⁾ = (7, 11, 10)` (scaled by 4) → `p⁽²⁾ = (43, 38, 31)` (scaled by 16),
    converging monotonically toward `π = (4, 2, 1)` (`16 · π = (64, 32, 16)`). -/
theorem thermal_chain_trajectory_values :
    iterMarkov thermalBoltzmannChain 1 thermalInitP ⟨0, by decide⟩ = 7 ∧
    iterMarkov thermalBoltzmannChain 1 thermalInitP ⟨1, by decide⟩ = 11 ∧
    iterMarkov thermalBoltzmannChain 1 thermalInitP ⟨2, by decide⟩ = 10 ∧
    iterMarkov thermalBoltzmannChain 2 thermalInitP ⟨0, by decide⟩ = 43 ∧
    iterMarkov thermalBoltzmannChain 2 thermalInitP ⟨1, by decide⟩ = 38 ∧
    iterMarkov thermalBoltzmannChain 2 thermalInitP ⟨2, by decide⟩ = 31 := by
  decide

/-- Strict Markov-chain H-theorem contraction at Step 0 → 1 (`p⁽⁰⁾ → p⁽¹⁾`) on the
    non-uniform Boltzmann witness `π = (4, 2, 1)`. -/
theorem thermal_chain_h_theorem_step0_strict :
    klNum 3 (iterMarkov thermalBoltzmannChain 1 thermalInitP) *
      (klDen 3 thermalInitP thermalPi) ^ 4 <
    4 ^ 28 * klDen 3 (iterMarkov thermalBoltzmannChain 1 thermalInitP) thermalPi *
      (klNum 3 thermalInitP) ^ 4 := by
  have hp : ∀ i : Fin 3, 0 < thermalInitP i := by
    intro i; rcases i with ⟨v, _⟩
    match v with | 0 => simp [thermalInitP] | 1 => simp [thermalInitP] | 2 => simp [thermalInitP]
  have hπ : ∀ i : Fin 3, 0 < thermalPi i := by
    intro i; rcases i with ⟨v, _⟩
    match v with | 0 => simp [thermalPi] | 1 => simp [thermalPi] | 2 => simp [thermalPi]
  have h := markov_h_theorem_strict thermalBoltzmannChain thermalPi thermalInitP
    hπ hp thermal_chain_stationary
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide⟩
  have hsum0 : sumFinNat 3 thermalInitP = 7 := by decide
  have hD : thermalBoltzmannChain.D = 4 := rfl
  rw [hD, hsum0] at h
  exact h

/-- Strict Markov-chain H-theorem contraction at Step 1 → 2 (`p⁽¹⁾ → p⁽²⁾`) as well, plus
    strictly positive remaining relative entropy `M₂ < N₂` above equilibrium. -/
theorem thermal_chain_h_theorem_step1_strict_and_floor :
    (klNum 3 (iterMarkov thermalBoltzmannChain 2 thermalInitP) *
      (klDen 3 (iterMarkov thermalBoltzmannChain 1 thermalInitP) thermalPi) ^ 4 <
    4 ^ 112 * klDen 3 (iterMarkov thermalBoltzmannChain 2 thermalInitP) thermalPi *
      (klNum 3 (iterMarkov thermalBoltzmannChain 1 thermalInitP)) ^ 4) ∧
    (stepKlDen thermalBoltzmannChain thermalPi thermalInitP 2 <
      stepKlNum thermalBoltzmannChain thermalInitP 2) := by
  have hp1 : ∀ i : Fin 3, 0 < iterMarkov thermalBoltzmannChain 1 thermalInitP i := by
    intro i; rcases i with ⟨v, _⟩
    match v with
    | 0 => change 0 < 7; omega
    | 1 => change 0 < 11; omega
    | 2 => change 0 < 10; omega
  have hπ : ∀ i : Fin 3, 0 < thermalPi i := by
    intro i; rcases i with ⟨v, _⟩
    match v with | 0 => simp [thermalPi] | 1 => simp [thermalPi] | 2 => simp [thermalPi]
  constructor
  · have h := markov_h_theorem_strict thermalBoltzmannChain thermalPi
      (iterMarkov thermalBoltzmannChain 1 thermalInitP)
      hπ hp1 thermal_chain_stationary
      ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide⟩
    have hsum1 : sumFinNat 3 (iterMarkov thermalBoltzmannChain 1 thermalInitP) = 28 := by decide
    have hD : thermalBoltzmannChain.D = 4 := rfl
    rw [hD, hsum1] at h
    exact h
  · exact markov_h_theorem_equilibrium_floor_strict thermalBoltzmannChain thermalPi thermalInitP
      hπ (by decide) 2 ⟨⟨0, by decide⟩, by decide⟩

/-- Witness 3: Deterministic coarse-graining `Fin 3 → Fin 2` lumping microstates `0, 1 ↦ 0`
    and `2 ↦ 1` strictly contracts relative entropy on `p = (3, 1, 2)` vs `q = (1, 3, 2)`:
    `klNum (Kp) * klDen p q = 1024 * 12 = 12288 < 110592 = 1024 * 108 = klDen (Kp) (Kq) * klNum p`. -/
def coarseMap3to2 : Fin 3 → Fin 2
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

theorem coarse_graining_witness_strict_verified :
    let K := coarseGrainingKernel coarseMap3to2
    let p : Fin 3 → Nat := fun i => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
    let q : Fin 3 → Nat := fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2
    klNum 2 (markovApply K p) * klDen 3 p q = 12288 ∧
    klDen 2 (markovApply K p) (markovApply K q) * klNum 3 p = 110592 ∧
    klNum 2 (markovApply K p) * klDen 3 p q <
      klDen 2 (markovApply K p) (markovApply K q) * klNum 3 p := by
  intro K p q
  refine ⟨by decide, by decide, ?_⟩
  have hp : ∀ i : Fin 3, 0 < p i := by
    intro i; rcases i with ⟨v, _⟩
    match v with | 0 => simp [p] | 1 => simp [p] | 2 => simp [p]
  have hq : ∀ i : Fin 3, 0 < q i := by
    intro i; rcases i with ⟨v, _⟩
    match v with | 0 => simp [q] | 1 => simp [q] | 2 => simp [q]
  exact coarse_graining_dpi_strict coarseMap3to2 p q hp hq ⟨0, by decide⟩ ⟨1, by decide⟩ rfl (by decide)

/-- Witness 4: Unscaled integer Robin-Hood entropy increase `(5, 1) ↦ (4, 2)` (`δ = 1`):
    `4^4 * 2^2 = 1024 < 3125 = 5^5 * 1^1`, and rational T-transform `λ = 1/3` on `(4, 1) ↦ (9, 6)`. -/
theorem robin_hood_witness_verified :
    ((5 - 1) ^ (5 - 1) * (1 + 1) ^ (1 + 1) = 1024 ∧
     5 ^ 5 * 1 ^ 1 = 3125 ∧
     (5 - 1) ^ (5 - 1) * (1 + 1) ^ (1 + 1) < 5 ^ 5 * 1 ^ 1) ∧
    (((3 - 1) * 4 + 1 * 1) ^ ((3 - 1) * 4 + 1 * 1) *
     (1 * 4 + (3 - 1) * 1) ^ (1 * 4 + (3 - 1) * 1) <
     3 ^ (3 * (4 + 1)) * (4 ^ 4 * 1 ^ 1) ^ 3) := by
  refine ⟨⟨by decide, by decide, robin_hood_unscaled_strict (a := 5) (b := 1) (δ := 1) (by decide) (by decide) (by decide)⟩, ?_⟩
  exact robin_hood_two_state_strict (by decide) (by decide) (by decide) (by decide) (by decide)

end DiscreteMath.Thermo.LogSumDpiHTheorem
