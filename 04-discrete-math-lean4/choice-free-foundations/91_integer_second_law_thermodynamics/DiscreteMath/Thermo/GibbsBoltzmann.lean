-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Gibbs Inequality, Maximum Entropy, Canonical Equilibrium and Mutual Information over `Nat`

Core Lean 4 (`Init` only). Every logarithmic or exponential statement of equilibrium
statistical mechanics treated here is replaced by its exact cleared-denominator
multiplicative form over `Nat`; the logarithmic reading is given only as commentary.

1. General `n`-term integer AM–GM (`integer_am_gm_weak`, `integer_am_gm_strict`,
   `integer_am_gm_weak_le`, `integer_am_gm_strict_of_sum_lt`), proved by Muirhead
   pair replacement on `List Nat`, including the sub-mean form needed for
   distributions with unpopulated states (`p i = 0`).
2. Integer Gibbs inequality (`gibbs_equal_sum_*`, `gibbs_scaled_weak`,
   `gibbs_scaled_strict`, `gibbs_scaled_eq_iff`): for `p, q : Fin k → Nat` with
   `∀ i, 0 < p i → 0 < q i`, `N = ∑ p_i`, `Z = ∑ q_i > 0`,
   `N ^ N * ∏ q_i ^ p_i ≤ Z ^ N * ∏ p_i ^ p_i`, strict iff `∃ i, Z * p i ≠ N * q i`.
   This is the multiplicative form of `D_KL(p/N ‖ q/Z) ≥ 0`.
3. Maximum entropy and entropy sandwich (`entropy_lower_bound_*`,
   `max_entropy_uniform_*`): `∏ p_i ^ p_i ≤ N ^ N ≤ k ^ N * ∏ p_i ^ p_i`, with the
   uniform distribution as the unique equality case on the right.
4. Canonical equilibrium with a rational Boltzmann factor `r = u / v` (standing for
   `e^(-β)`) and integer energies bounded by `Emax`: cleared weights
   `w_i = u ^ (E i) * v ^ (Emax - E i)`, partition function `Z = ∑ w_i`, the exact
   Helmholtz–KL identity (`helmholtz_kl_exact_identity`), the variational minimum of the
   multiplicative Helmholtz free energy (`helmholtz_free_energy_min_*`) and the Jaynes
   maximum-entropy principle at fixed mean energy
   (`boltzmann_max_entropy_fixed_mean_energy_*`, `boltzmann_max_entropy_fixed_energy_equal_mass`).
5. Subadditivity, mutual information and conditional entropy for finite `m × n` integer
   tables (`mutual_information_*`, `entropy_subadditivity_*`, `conditional_entropy_nonneg`).
6. Concrete witnesses checked by `decide` for each family above.

Scope: all statements concern finite integer (or cleared rational) distributions. Real
temperatures, logarithms and limits are not formalised; the statements use a rational
factor `r = u / v`, so an irrational `β` is outside their scope.
-/

namespace DiscreteMath.Thermo.GibbsBoltzmann

/-! ## Section 1: Elementary `Nat` Arithmetic and List Helpers -/

theorem nat_pow_pos {x : Nat} (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hx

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

theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem nat_pow_lt_pow_left {a b : Nat} (h : a < b) : ∀ {k : Nat}, 0 < k → a ^ k < b ^ k := by
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
    clear hk
    induction m with
    | zero => simpa using h
    | succ t ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have hbpos : 0 < b := by omega
      have h1 : a ^ (t + 1) * a ≤ a ^ (t + 1) * b :=
        Nat.mul_le_mul_left (a ^ (t + 1)) (Nat.le_of_lt h)
      have h2 : a ^ (t + 1) * b < b ^ (t + 1) * b :=
        Nat.mul_lt_mul_of_pos_right ih hbpos
      exact Nat.lt_of_le_of_lt h1 h2

theorem nat_le_of_pow_le_pow_left {a b k : Nat} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hgt | hle
  · have hlt : b ^ k < a ^ k := nat_pow_lt_pow_left hgt hk
    omega
  · exact hle

theorem nat_lt_of_pow_lt_pow_left {a b k : Nat} (h : a ^ k < b ^ k) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · have hle : b ^ k ≤ a ^ k := nat_pow_le_pow_left hge k
    omega

/-- Exact sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Exact product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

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
    have hx : 0 < x := hpos x (List.Mem.head rest)
    have hrest : 0 < listProd rest := ih (fun y hy => hpos y (List.Mem.tail x hy))
    exact Nat.mul_pos hx hrest

/-- Constructive decidable dichotomy on any list. -/
theorem list_all_or_exists_not {α : Type} (p : α → Bool) (xs : List α) :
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

/-- Extract a single member `x ∈ xs`, preserving length, sum, product, and membership. -/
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

theorem listSum_le_of_all_le {xs : List Nat} {M : Nat} (hle : ∀ x ∈ xs, x ≤ M) :
    listSum xs ≤ xs.length * M := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [listSum, List.length_cons, Nat.succ_mul]
    have hx : x ≤ M := hle x (List.Mem.head rest)
    have hrest : listSum rest ≤ rest.length * M :=
      ih (fun y hy => hle y (List.Mem.tail x hy))
    omega

theorem listSum_ge_of_all_ge {xs : List Nat} {M : Nat} (hge : ∀ x ∈ xs, M ≤ x) :
    xs.length * M ≤ listSum xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [listSum, List.length_cons, Nat.succ_mul]
    have hx : M ≤ x := hge x (List.Mem.head rest)
    have hrest : rest.length * M ≤ listSum rest :=
      ih (fun y hy => hge y (List.Mem.tail x hy))
    omega

theorem listSum_gt_of_all_ge_exists_gt {xs : List Nat} {M : Nat}
    (hge : ∀ x ∈ xs, M ≤ x) (hgt : ∃ x ∈ xs, M < x) :
    xs.length * M < listSum xs := by
  rcases hgt with ⟨x, hmem, hx⟩
  rcases extract_mem hmem with ⟨rs, hlen, hsum, _, hsub⟩
  have hrest : rs.length * M ≤ listSum rs :=
    listSum_ge_of_all_ge (fun y hy => hge y (hsub y hy))
  rw [hlen, Nat.succ_mul, hsum]
  omega

/-- If `listSum xs = xs.length * M` and some element differs from `M`, constructively
    extract a pair `u < M < v` and remaining list `ys`. -/
theorem extract_pair_around_mean {xs : List Nat} {M : Nat}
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
  · intro y hy
    exact hsub1 y (hsub2 y hy)

/-! ## Section 2: General `n`-Term Exact Integer AM–GM (Weak, Strict, and Sub-Mean Forms) -/

/-- Elementary Muirhead inequality: for `u < M < v`, `u * v < M * (u + v - M)`. -/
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

theorem listProd_eq_pow_of_all_eq {xs : List Nat} {M : Nat} (heq : ∀ x ∈ xs, x = M) :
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
      have hstep2 : M * listProd xs' ≤ M * M ^ k :=
        Nat.mul_le_mul_left M hih
      rw [hprod_ys, Nat.pow_succ, Nat.mul_comm (M ^ k) M]
      have hassoc : M * (u + v - M) * listProd ys = M * listProd xs' :=
        Nat.mul_assoc M (u + v - M) (listProd ys)
      rw [hassoc] at hstep1
      exact Nat.le_trans hstep1 hstep2

/-- **Strict General `n`-Term Exact Integer AM–GM Inequality:**
    If all elements are positive, `listSum xs = xs.length * M`, and at least one
    element differs from `M`, then `listProd xs < M ^ xs.length`. -/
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
  have hstep2 : M * listProd xs' ≤ M * M ^ (ys.length + 1) :=
    Nat.mul_le_mul_left M hweak
  rw [hprod_ys, hlen_ys, Nat.pow_succ, Nat.mul_comm (M ^ (ys.length + 1)) M]
  have hassoc : M * (u + v - M) * listProd ys = M * listProd xs' :=
    Nat.mul_assoc M (u + v - M) (listProd ys)
  rw [hassoc] at hstrict
  exact Nat.lt_of_lt_of_le hstrict hstep2

/-- **Sub-Mean Weak Integer AM–GM:**
    If `listSum xs ≤ xs.length * M`, then `listProd xs ≤ M ^ xs.length`. -/
theorem integer_am_gm_weak_le {xs : List Nat} {M : Nat}
    (hsum : listSum xs ≤ xs.length * M) :
    listProd xs ≤ M ^ xs.length := by
  cases xs with
  | nil => simp [listProd]
  | cons x rest =>
    let d : Nat := (x :: rest).length * M - listSum (x :: rest)
    let xs' : List Nat := (x + d) :: rest
    have hlen' : xs'.length = (x :: rest).length := rfl
    have hsum' : listSum xs' = xs'.length * M := by
      show (x + d) + listSum rest = (x :: rest).length * M
      simp only [d, listSum] at hsum ⊢
      omega
    have hweak : listProd xs' ≤ M ^ xs'.length :=
      integer_am_gm_weak xs'.length xs' M rfl hsum'
    have hprod_le : listProd (x :: rest) ≤ listProd xs' := by
      show x * listProd rest ≤ (x + d) * listProd rest
      exact Nat.mul_le_mul_right (listProd rest) (Nat.le_add_right x d)
    rw [hlen'] at hweak
    exact Nat.le_trans hprod_le hweak

/-- **Sub-Mean Strict Integer AM–GM:**
    If all elements are positive and `listSum xs < xs.length * M`, then
    `listProd xs < M ^ xs.length` strictly. -/
theorem integer_am_gm_strict_of_sum_lt {xs : List Nat} {M : Nat}
    (hpos : ∀ x ∈ xs, 0 < x)
    (hsum : listSum xs < xs.length * M) :
    listProd xs < M ^ xs.length := by
  cases xs with
  | nil => simp [listSum] at hsum
  | cons x rest =>
    let d : Nat := (x :: rest).length * M - listSum (x :: rest)
    have hd_pos : 0 < d := by simp only [d]; omega
    let xs' : List Nat := (x + d) :: rest
    have hlen' : xs'.length = (x :: rest).length := rfl
    have hsum' : listSum xs' = xs'.length * M := by
      show (x + d) + listSum rest = (x :: rest).length * M
      simp only [d, listSum] at hsum ⊢
      omega
    have hweak : listProd xs' ≤ M ^ xs'.length :=
      integer_am_gm_weak xs'.length xs' M rfl hsum'
    have hrest_pos : 0 < listProd rest :=
      listProd_pos (fun y hy => hpos y (List.Mem.tail x hy))
    have hprod_lt : listProd (x :: rest) < listProd xs' := by
      show x * listProd rest < (x + d) * listProd rest
      exact Nat.mul_lt_mul_of_pos_right (by omega) hrest_pos
    rw [hlen'] at hweak
    exact Nat.lt_of_lt_of_le hprod_lt hweak

/-! ## Section 3: List-Level Exact Integer Gibbs Inequality (Allowing Zero Microstates) -/

/-- Positive proxy for `n`: equals `1` if `n = 0`, else `n`. Satisfies `posOrOne n ^ n = n ^ n`. -/
def posOrOne (n : Nat) : Nat := if n = 0 then 1 else n

theorem posOrOne_pos (n : Nat) : 0 < posOrOne n := by
  unfold posOrOne
  split <;> omega

theorem posOrOne_pow_self (n : Nat) : posOrOne n ^ n = n ^ n := by
  cases n with
  | zero => decide
  | succ m =>
    unfold posOrOne
    simp

def pairSumP : List (Nat × Nat) → Nat
  | [] => 0
  | (p, _) :: rest => p + pairSumP rest

def pairSumQ : List (Nat × Nat) → Nat
  | [] => 0
  | (_, q) :: rest => q + pairSumQ rest

def pairProdQP : List (Nat × Nat) → Nat
  | [] => 1
  | (p, q) :: rest => q ^ p * pairProdQP rest

def pairProdPP : List (Nat × Nat) → Nat
  | [] => 1
  | (p, _) :: rest => p ^ p * pairProdPP rest

def pairProdPosP : List (Nat × Nat) → Nat
  | [] => 1
  | (p, _) :: rest => posOrOne p * pairProdPosP rest

def pairProdCofac (P : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (p, _) :: rest => (P / posOrOne p) ^ p * pairProdCofac P rest

def expandPairList (P : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (p, q) :: rest => List.replicate p (q * (P / posOrOne p)) ++ expandPairList P rest

theorem pairProdPosP_pos (L : List (Nat × Nat)) : 0 < pairProdPosP L := by
  induction L with
  | nil => simp [pairProdPosP]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    exact Nat.mul_pos (posOrOne_pos p) ih

theorem posOrOne_dvd_pairProdPosP {L : List (Nat × Nat)} {pq : Nat × Nat} (h : pq ∈ L) :
    posOrOne pq.1 ∣ pairProdPosP L := by
  induction L with
  | nil => cases h
  | cons a rest ih =>
    rcases a with ⟨pa, qa⟩
    cases h with
    | head => exact Nat.dvd_mul_right _ _
    | tail _ htail => exact Nat.dvd_mul_left_of_dvd (ih htail) _

theorem expandPairList_length (P : Nat) (L : List (Nat × Nat)) :
    (expandPairList P L).length = pairSumP L := by
  induction L with
  | nil => rfl
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [expandPairList, pairSumP, List.length_append, List.length_replicate, ih]

theorem mem_expandPairList_iff {P : Nat} {L : List (Nat × Nat)} {x : Nat} :
    x ∈ expandPairList P L ↔ ∃ pq ∈ L, 0 < pq.1 ∧ x = pq.2 * (P / posOrOne pq.1) := by
  induction L with
  | nil =>
    constructor
    · intro h; cases h
    · intro ⟨_, h, _⟩; cases h
  | cons a rest ih =>
    rcases a with ⟨p, q⟩
    simp only [expandPairList, List.mem_append, List.mem_replicate]
    constructor
    · intro h
      rcases h with ⟨hne, hval⟩ | hright
      · exact ⟨(p, q), List.Mem.head rest, Nat.pos_of_ne_zero hne, hval⟩
      · rcases ih.mp hright with ⟨pq, hmem, hp, hval⟩
        exact ⟨pq, List.Mem.tail _ hmem, hp, hval⟩
    · intro ⟨pq, hmem, hp, hval⟩
      cases hmem with
      | head =>
        left
        exact ⟨Nat.ne_of_gt hp, hval⟩
      | tail _ htail =>
        right
        exact ih.mpr ⟨pq, htail, hp, hval⟩

theorem expandPairList_prod (P : Nat) (L : List (Nat × Nat)) :
    listProd (expandPairList P L) = pairProdQP L * pairProdCofac P L := by
  induction L with
  | nil => rfl
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [expandPairList, pairProdQP, pairProdCofac, listProd_append, listProd_replicate,
      ih, Nat.mul_pow]
    calc (q ^ p * (P / posOrOne p) ^ p) * (pairProdQP rest * pairProdCofac P rest)
        = q ^ p * ((P / posOrOne p) ^ p * (pairProdQP rest * pairProdCofac P rest)) :=
          Nat.mul_assoc _ _ _
      _ = q ^ p * ((pairProdQP rest * (P / posOrOne p) ^ p) * pairProdCofac P rest) := by
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm ((P / posOrOne p) ^ p)]
      _ = (q ^ p * pairProdQP rest) * ((P / posOrOne p) ^ p * pairProdCofac P rest) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (q ^ p)]

theorem pow_pairSumP_eq (P : Nat) (L : List (Nat × Nat))
    (hdvd : ∀ pq ∈ L, posOrOne pq.1 ∣ P) :
    P ^ pairSumP L = pairProdPP L * pairProdCofac P L := by
  induction L with
  | nil => simp [pairSumP, pairProdPP, pairProdCofac]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    have hmul : posOrOne p * (P / posOrOne p) = P :=
      Nat.mul_div_cancel' (hdvd (p, q) (List.Mem.head rest))
    have ih' := ih (fun x hx => hdvd x (List.Mem.tail _ hx))
    simp only [pairSumP, pairProdPP, pairProdCofac, Nat.pow_add, ih']
    have hpP : P ^ p = p ^ p * (P / posOrOne p) ^ p := by
      calc P ^ p = (posOrOne p * (P / posOrOne p)) ^ p := by rw [hmul]
        _ = posOrOne p ^ p * (P / posOrOne p) ^ p := Nat.mul_pow _ _ _
        _ = p ^ p * (P / posOrOne p) ^ p := by rw [posOrOne_pow_self]
    rw [hpP]
    calc (p ^ p * (P / posOrOne p) ^ p) * (pairProdPP rest * pairProdCofac P rest)
        = p ^ p * ((P / posOrOne p) ^ p * (pairProdPP rest * pairProdCofac P rest)) :=
          Nat.mul_assoc _ _ _
      _ = p ^ p * ((pairProdPP rest * (P / posOrOne p) ^ p) * pairProdCofac P rest) := by
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm ((P / posOrOne p) ^ p)]
      _ = (p ^ p * pairProdPP rest) * ((P / posOrOne p) ^ p * pairProdCofac P rest) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (p ^ p)]

theorem pairProdCofac_pos {P : Nat} {L : List (Nat × Nat)}
    (hP : 0 < P) (hdvd : ∀ pq ∈ L, posOrOne pq.1 ∣ P) :
    0 < pairProdCofac P L := by
  induction L with
  | nil => simp [pairProdCofac]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    have hmul : posOrOne p * (P / posOrOne p) = P :=
      Nat.mul_div_cancel' (hdvd (p, q) (List.Mem.head rest))
    have hcpos : 0 < P / posOrOne p := by
      by_cases hz : P / posOrOne p = 0
      · rw [hz, Nat.mul_zero] at hmul; omega
      · exact Nat.pos_of_ne_zero hz
    exact Nat.mul_pos (nat_pow_pos hcpos p) (ih (fun x hx => hdvd x (List.Mem.tail _ hx)))

theorem expandPairList_sum_le (P : Nat) (L : List (Nat × Nat))
    (hdvd : ∀ pq ∈ L, posOrOne pq.1 ∣ P) :
    listSum (expandPairList P L) ≤ pairSumQ L * P := by
  induction L with
  | nil => simp [expandPairList, listSum, pairSumQ]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    have hmul : posOrOne p * (P / posOrOne p) = P :=
      Nat.mul_div_cancel' (hdvd (p, q) (List.Mem.head rest))
    have ih' := ih (fun x hx => hdvd x (List.Mem.tail _ hx))
    simp only [expandPairList, pairSumQ, listSum_append, listSum_replicate, Nat.add_mul]
    have hterm : p * (q * (P / posOrOne p)) ≤ q * P := by
      cases p with
      | zero => simp
      | succ m =>
        have hpo : posOrOne (m + 1) = m + 1 := by unfold posOrOne; simp
        rw [hpo] at hmul
        calc (m + 1) * (q * (P / (m + 1)))
            = q * ((m + 1) * (P / (m + 1))) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) q, Nat.mul_assoc]
          _ = q * P := by rw [hmul]
        exact Nat.le_refl _
    omega

theorem expandPairList_sum_lt_of_zero_pos (P : Nat) (L : List (Nat × Nat))
    (hP : 0 < P) (hdvd : ∀ pq ∈ L, posOrOne pq.1 ∣ P)
    (hzero : ∃ pq ∈ L, pq.1 = 0 ∧ 0 < pq.2) :
    listSum (expandPairList P L) < pairSumQ L * P := by
  induction L with
  | nil => rcases hzero with ⟨_, h, _⟩; cases h
  | cons a rest ih =>
    rcases a with ⟨p, q⟩
    have hmul : posOrOne p * (P / posOrOne p) = P :=
      Nat.mul_div_cancel' (hdvd (p, q) (List.Mem.head rest))
    have hdvd_rest : ∀ x ∈ rest, posOrOne x.1 ∣ P := fun x hx => hdvd x (List.Mem.tail _ hx)
    simp only [expandPairList, pairSumQ, listSum_append, listSum_replicate, Nat.add_mul]
    rcases hzero with ⟨pq, hmem, hpz, hqpos⟩
    cases hmem with
    | head =>
      simp only at hpz hqpos
      subst hpz
      have hrest := expandPairList_sum_le P rest hdvd_rest
      have hqP : 0 < q * P := Nat.mul_pos hqpos hP
      simp only [Nat.zero_mul, Nat.zero_add]
      omega
    | tail _ htail =>
      have hlt_rest := ih hdvd_rest ⟨pq, htail, hpz, hqpos⟩
      have hterm : p * (q * (P / posOrOne p)) ≤ q * P := by
        cases p with
        | zero => simp
        | succ m =>
          have hpo : posOrOne (m + 1) = m + 1 := by unfold posOrOne; simp
          rw [hpo] at hmul
          calc (m + 1) * (q * (P / (m + 1)))
              = q * ((m + 1) * (P / (m + 1))) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) q, Nat.mul_assoc]
            _ = q * P := by rw [hmul]
          exact Nat.le_refl _
      omega

theorem expandPairList_sum_eq_of_same_support (P : Nat) (L : List (Nat × Nat))
    (hdvd : ∀ pq ∈ L, posOrOne pq.1 ∣ P)
    (hsame : ∀ pq ∈ L, pq.1 = 0 → pq.2 = 0) :
    listSum (expandPairList P L) = pairSumQ L * P := by
  induction L with
  | nil => simp [expandPairList, listSum, pairSumQ]
  | cons a rest ih =>
    rcases a with ⟨p, q⟩
    have hmul : posOrOne p * (P / posOrOne p) = P :=
      Nat.mul_div_cancel' (hdvd (p, q) (List.Mem.head rest))
    have ih' := ih (fun x hx => hdvd x (List.Mem.tail _ hx))
                   (fun x hx => hsame x (List.Mem.tail _ hx))
    simp only [expandPairList, pairSumQ, listSum_append, listSum_replicate, Nat.add_mul, ih']
    cases p with
    | zero =>
      have hqz : q = 0 := hsame (0, q) (List.Mem.head rest) rfl
      subst hqz
      simp
    | succ m =>
      have hpo : posOrOne (m + 1) = m + 1 := by unfold posOrOne; simp
      rw [hpo] at hmul
      have hterm : (m + 1) * (q * (P / (m + 1))) = q * P := by
        calc (m + 1) * (q * (P / (m + 1)))
            = q * ((m + 1) * (P / (m + 1))) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) q, Nat.mul_assoc]
          _ = q * P := by rw [hmul]
      rw [hpo, hterm]

/-- **List-Level Weak Equal-Sum Gibbs Inequality (Allowing Zero Entries under `P ≪ Q`):** -/
theorem list_gibbs_equal_sum_weak (L : List (Nat × Nat))
    (htot : pairSumP L = pairSumQ L) :
    pairProdQP L ≤ pairProdPP L := by
  let P : Nat := pairProdPosP L
  have hP_pos : 0 < P := pairProdPosP_pos L
  have hdvd : ∀ pq ∈ L, posOrOne pq.1 ∣ P := fun pq h => posOrOne_dvd_pairProdPosP h
  let xs : List Nat := expandPairList P L
  have hlen : xs.length = pairSumP L := expandPairList_length P L
  have hsum : listSum xs ≤ xs.length * P := by
    rw [hlen, htot]
    exact expandPairList_sum_le P L hdvd
  have ham := integer_am_gm_weak_le hsum
  rw [hlen, expandPairList_prod, pow_pairSumP_eq P L hdvd] at ham
  exact nat_le_of_mul_le_mul_right (pairProdCofac_pos hP_pos hdvd) ham

/-- **List-Level Strict Equal-Sum Gibbs Inequality (Allowing Zero Entries under `P ≪ Q`):** -/
theorem list_gibbs_equal_sum_strict (L : List (Nat × Nat))
    (habs : ∀ pq ∈ L, 0 < pq.1 → 0 < pq.2)
    (htot : pairSumP L = pairSumQ L)
    (hne : ∃ pq ∈ L, pq.1 ≠ pq.2) :
    pairProdQP L < pairProdPP L := by
  let P : Nat := pairProdPosP L
  have hP_pos : 0 < P := pairProdPosP_pos L
  have hdvd : ∀ pq ∈ L, posOrOne pq.1 ∣ P := fun pq h => posOrOne_dvd_pairProdPosP h
  let xs : List Nat := expandPairList P L
  have hlen : xs.length = pairSumP L := expandPairList_length P L
  have hpos : ∀ x ∈ xs, 0 < x := by
    intro x hx
    rcases mem_expandPairList_iff.mp hx with ⟨pq, hmem, hp, rfl⟩
    have hq : 0 < pq.2 := habs pq hmem hp
    have hmul : posOrOne pq.1 * (P / posOrOne pq.1) = P :=
      Nat.mul_div_cancel' (hdvd pq hmem)
    have hcpos : 0 < P / posOrOne pq.1 := by
      by_cases hz : P / posOrOne pq.1 = 0
      · rw [hz, Nat.mul_zero] at hmul; omega
      · exact Nat.pos_of_ne_zero hz
    exact Nat.mul_pos hq hcpos
  have ham : listProd xs < P ^ xs.length := by
    rcases list_all_or_exists_not (fun pq : Nat × Nat => decide (pq.1 = 0 → pq.2 = 0)) L with
      hall | ⟨pq0, hmem0, hfalse0⟩
    · have hsame : ∀ pq ∈ L, pq.1 = 0 → pq.2 = 0 :=
        fun pq h => of_decide_eq_true (hall pq h)
      have hsum : listSum xs = xs.length * P := by
        rw [hlen, htot]
        exact expandPairList_sum_eq_of_same_support P L hdvd hsame
      rcases hne with ⟨pq1, hmem1, hne1⟩
      have hp1 : 0 < pq1.1 := by
        by_cases hz : pq1.1 = 0
        · have hqz : pq1.2 = 0 := hsame pq1 hmem1 hz
          omega
        · exact Nat.pos_of_ne_zero hz
      have hmul1 : posOrOne pq1.1 * (P / posOrOne pq1.1) = P :=
        Nat.mul_div_cancel' (hdvd pq1 hmem1)
      have hpo1 : posOrOne pq1.1 = pq1.1 := by
        unfold posOrOne
        have : pq1.1 ≠ 0 := Nat.ne_of_gt hp1
        simp [this]
      rw [hpo1] at hmul1
      have hcpos1 : 0 < P / posOrOne pq1.1 := by
        rw [hpo1]
        by_cases hz : P / pq1.1 = 0
        · rw [hz, Nat.mul_zero] at hmul1; omega
        · exact Nat.pos_of_ne_zero hz
      have hxne : ∃ x ∈ xs, x ≠ P := by
        refine ⟨pq1.2 * (P / posOrOne pq1.1),
          mem_expandPairList_iff.mpr ⟨pq1, hmem1, hp1, rfl⟩, ?_⟩
        intro hEq
        rw [hpo1] at hEq hcpos1
        have h1 : pq1.2 * (P / pq1.1) = pq1.1 * (P / pq1.1) := by rw [hmul1]; exact hEq
        have hqp : pq1.2 = pq1.1 := Nat.eq_of_mul_eq_mul_right hcpos1 h1
        exact hne1 hqp.symm
      exact integer_am_gm_strict hpos hsum hxne
    · have hnot : ¬ (pq0.1 = 0 → pq0.2 = 0) := of_decide_eq_false hfalse0
      have hpz : pq0.1 = 0 := by
        by_cases hz : pq0.1 = 0
        · exact hz
        · exfalso; exact hnot (fun h => absurd h hz)
      have hqpos : 0 < pq0.2 := by
        by_cases hqz : pq0.2 = 0
        · exfalso; exact hnot (fun _ => hqz)
        · exact Nat.pos_of_ne_zero hqz
      have hsum_lt : listSum xs < xs.length * P := by
        rw [hlen, htot]
        exact expandPairList_sum_lt_of_zero_pos P L hP_pos hdvd ⟨pq0, hmem0, hpz, hqpos⟩
      exact integer_am_gm_strict_of_sum_lt hpos hsum_lt
  rw [hlen, expandPairList_prod, pow_pairSumP_eq P L hdvd] at ham
  exact nat_lt_of_mul_lt_mul_right ham

/-- Scaling helper for lists of pairs: `(p, q) ↦ (Z * p, N * q)`. -/
def scalePairList (Z N : Nat) (L : List (Nat × Nat)) : List (Nat × Nat) :=
  L.map (fun pq => (Z * pq.1, N * pq.2))

theorem pairSumP_scale (Z N : Nat) (L : List (Nat × Nat)) :
    pairSumP (scalePairList Z N L) = Z * pairSumP L := by
  induction L with
  | nil => simp [scalePairList, pairSumP]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    change Z * p + pairSumP (scalePairList Z N rest) = Z * (p + pairSumP rest)
    rw [ih, Nat.mul_add]

theorem pairSumQ_scale (Z N : Nat) (L : List (Nat × Nat)) :
    pairSumQ (scalePairList Z N L) = N * pairSumQ L := by
  induction L with
  | nil => simp [scalePairList, pairSumQ]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    change N * q + pairSumQ (scalePairList Z N rest) = N * (q + pairSumQ rest)
    rw [ih, Nat.mul_add]

theorem pairProdQP_scale (Z N : Nat) (L : List (Nat × Nat)) :
    pairProdQP (scalePairList Z N L) = (N ^ pairSumP L * pairProdQP L) ^ Z := by
  induction L with
  | nil => simp [scalePairList, pairProdQP, pairSumP]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    change (N * q) ^ (Z * p) * pairProdQP (scalePairList Z N rest) =
      (N ^ (p + pairSumP rest) * (q ^ p * pairProdQP rest)) ^ Z
    rw [ih]
    have h1 : (N * q) ^ (Z * p) = (N ^ p * q ^ p) ^ Z := by
      rw [Nat.mul_comm Z p, Nat.pow_mul, Nat.mul_pow]
    rw [h1, ← Nat.mul_pow]
    congr 1
    rw [Nat.pow_add]
    calc (N ^ p * q ^ p) * (N ^ pairSumP rest * pairProdQP rest)
        = N ^ p * (q ^ p * (N ^ pairSumP rest * pairProdQP rest)) := Nat.mul_assoc _ _ _
      _ = N ^ p * ((N ^ pairSumP rest * q ^ p) * pairProdQP rest) := by
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (q ^ p)]
      _ = (N ^ p * N ^ pairSumP rest) * (q ^ p * pairProdQP rest) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (N ^ p)]

theorem pairProdPP_scale (Z N : Nat) (L : List (Nat × Nat)) :
    pairProdPP (scalePairList Z N L) = (Z ^ pairSumP L * pairProdPP L) ^ Z := by
  induction L with
  | nil => simp [scalePairList, pairProdPP, pairSumP]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    change (Z * p) ^ (Z * p) * pairProdPP (scalePairList Z N rest) =
      (Z ^ (p + pairSumP rest) * (p ^ p * pairProdPP rest)) ^ Z
    rw [ih]
    have h1 : (Z * p) ^ (Z * p) = (Z ^ p * p ^ p) ^ Z := by
      rw [Nat.mul_comm Z p, Nat.pow_mul, Nat.mul_pow, Nat.mul_comm (p ^ p) (Z ^ p)]
    rw [h1, ← Nat.mul_pow]
    congr 1
    rw [Nat.pow_add]
    calc (Z ^ p * p ^ p) * (Z ^ pairSumP rest * pairProdPP rest)
        = Z ^ p * (p ^ p * (Z ^ pairSumP rest * pairProdPP rest)) := Nat.mul_assoc _ _ _
      _ = Z ^ p * ((Z ^ pairSumP rest * p ^ p) * pairProdPP rest) := by
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (p ^ p)]
      _ = (Z ^ p * Z ^ pairSumP rest) * (p ^ p * pairProdPP rest) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (Z ^ p)]

theorem pairProdQP_eq_one_of_sumP_zero {L : List (Nat × Nat)} (h : pairSumP L = 0) :
    pairProdQP L = 1 := by
  induction L with
  | nil => rfl
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [pairSumP] at h
    have hp : p = 0 := by omega
    have hr : pairSumP rest = 0 := by omega
    subst hp
    simp [pairProdQP, ih hr]

theorem pairProdPP_eq_one_of_sumP_zero {L : List (Nat × Nat)} (h : pairSumP L = 0) :
    pairProdPP L = 1 := by
  induction L with
  | nil => rfl
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [pairSumP] at h
    have hp : p = 0 := by omega
    have hr : pairSumP rest = 0 := by omega
    subst hp
    simp [pairProdPP, ih hr]

theorem all_p_zero_of_sumP_zero {L : List (Nat × Nat)} (h : pairSumP L = 0) :
    ∀ pq ∈ L, pq.1 = 0 := by
  induction L with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    rcases a with ⟨p, q⟩
    simp only [pairSumP] at h
    intro pq hm
    cases hm with
    | head => omega
    | tail _ htail => exact ih (by omega) pq htail

/-- **Master List-Level Scaled Gibbs Inequality (Weak):**
    For ANY `L : List (Nat × Nat)` with `N = ∑ p_i` and `Z = ∑ q_i > 0`:
    `N ^ N * ∏ q_i ^ (p_i) ≤ Z ^ N * ∏ p_i ^ (p_i)`. -/
theorem list_gibbs_scaled_weak (L : List (Nat × Nat)) (hZ : 0 < pairSumQ L) :
    let N := pairSumP L
    let Z := pairSumQ L
    N ^ N * pairProdQP L ≤ Z ^ N * pairProdPP L := by
  intro N Z
  let L' := scalePairList Z N L
  have htot : pairSumP L' = pairSumQ L' := by
    simp only [L', pairSumP_scale, pairSumQ_scale, N, Z, Nat.mul_comm]
  have hweak := list_gibbs_equal_sum_weak L' htot
  simp only [L', pairProdQP_scale, pairProdPP_scale] at hweak
  exact nat_le_of_pow_le_pow_left hZ hweak

/-- **Master List-Level Scaled Gibbs Inequality (Strict):**
    If `0 < Z`, `P ≪ Q`, and `∃ (p, q) ∈ L, Z * p ≠ N * q`, then
    `N ^ N * ∏ q_i ^ (p_i) < Z ^ N * ∏ p_i ^ (p_i)`. -/
theorem list_gibbs_scaled_strict (L : List (Nat × Nat))
    (habs : ∀ pq ∈ L, 0 < pq.1 → 0 < pq.2)
    (hne : ∃ pq ∈ L, pairSumQ L * pq.1 ≠ pairSumP L * pq.2) :
    let N := pairSumP L
    let Z := pairSumQ L
    N ^ N * pairProdQP L < Z ^ N * pairProdPP L := by
  intro N Z
  have hN : 0 < N := by
    by_cases hNz : N = 0
    · exfalso
      rcases hne with ⟨pq, hmem, hneq⟩
      have hpz : pq.1 = 0 := all_p_zero_of_sumP_zero hNz pq hmem
      change pairSumP L = 0 at hNz
      rw [hpz, hNz] at hneq
      simp at hneq
    · exact Nat.pos_of_ne_zero hNz
  let L' := scalePairList Z N L
  have htot : pairSumP L' = pairSumQ L' := by
    simp only [L', pairSumP_scale, pairSumQ_scale, N, Z, Nat.mul_comm]
  have habs' : ∀ pq' ∈ L', 0 < pq'.1 → 0 < pq'.2 := by
    intro pq' hmem' hp'
    rcases List.mem_map.mp hmem' with ⟨pq, hmem, rfl⟩
    have hp : 0 < pq.1 := by
      by_cases hpz : pq.1 = 0
      · rw [hpz, Nat.mul_zero] at hp'; omega
      · exact Nat.pos_of_ne_zero hpz
    exact Nat.mul_pos hN (habs pq hmem hp)
  have hne' : ∃ pq' ∈ L', pq'.1 ≠ pq'.2 := by
    rcases hne with ⟨pq, hmem, hneq⟩
    exact ⟨(Z * pq.1, N * pq.2), List.mem_map.mpr ⟨pq, hmem, rfl⟩, hneq⟩
  have hstrict := list_gibbs_equal_sum_strict L' habs' htot hne'
  simp only [L', pairProdQP_scale, pairProdPP_scale] at hstrict
  exact nat_lt_of_pow_lt_pow_left hstrict

/-! ## Section 4: `Fin k` Sums, Products, and General `k`-ary Exact Integer Gibbs Inequality -/

/-- Exact sum of `f : Fin k → Nat`. -/
def sumFinNat : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumFinNat k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

/-- Exact product of `f : Fin k → Nat`. -/
def prodFinNat : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 1
  | k + 1, f => prodFinNat k (fun i => f i.castSucc) * f ⟨k, Nat.lt_succ_self k⟩

/-- Exact weighted power product `∏_i (base i) ^ (exp i)`. -/
def prodPowFin (k : Nat) (base exp : Fin k → Nat) : Nat :=
  prodFinNat k (fun i => base i ^ exp i)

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

theorem prodFinNat_pos {k : Nat} {f : Fin k → Nat} (hpos : ∀ i, 0 < f i) :
    0 < prodFinNat k f := by
  induction k with
  | zero => simp [prodFinNat]
  | succ m ih =>
    simp only [prodFinNat]
    exact Nat.mul_pos (ih (fun i => hpos i.castSucc)) (hpos ⟨m, Nat.lt_succ_self m⟩)

theorem prodPowFin_self_pos (k : Nat) (p : Fin k → Nat) :
    0 < prodPowFin k p p := by
  apply prodFinNat_pos
  intro i
  cases h : p i with
  | zero => decide
  | succ m => exact nat_pow_pos (Nat.succ_pos m) (m + 1)

theorem prodFinNat_mul (k : Nat) (f g : Fin k → Nat) :
    prodFinNat k (fun i => f i * g i) = prodFinNat k f * prodFinNat k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [prodFinNat, ih]
    calc (prodFinNat m (fun i => f i.castSucc) * prodFinNat m (fun i => g i.castSucc)) *
            (f ⟨m, Nat.lt_succ_self m⟩ * g ⟨m, Nat.lt_succ_self m⟩)
        = prodFinNat m (fun i => f i.castSucc) *
            (prodFinNat m (fun i => g i.castSucc) * (f ⟨m, Nat.lt_succ_self m⟩ * g ⟨m, Nat.lt_succ_self m⟩)) :=
          Nat.mul_assoc _ _ _
      _ = prodFinNat m (fun i => f i.castSucc) *
            ((f ⟨m, Nat.lt_succ_self m⟩ * prodFinNat m (fun i => g i.castSucc)) * g ⟨m, Nat.lt_succ_self m⟩) := by
          congr 1
          rw [← Nat.mul_assoc, Nat.mul_comm (prodFinNat m (fun i => g i.castSucc))]
      _ = (prodFinNat m (fun i => f i.castSucc) * f ⟨m, Nat.lt_succ_self m⟩) *
            (prodFinNat m (fun i => g i.castSucc) * g ⟨m, Nat.lt_succ_self m⟩) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (prodFinNat m (fun i => f i.castSucc))]

theorem pow_sumFinNat (k : Nat) (P : Nat) (exp : Fin k → Nat) :
    P ^ sumFinNat k exp = prodFinNat k (fun i => P ^ exp i) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinNat, prodFinNat, Nat.pow_add, ih]

theorem sumFinNat_add (k : Nat) (f g : Fin k → Nat) :
    sumFinNat k (fun i => f i + g i) = sumFinNat k f + sumFinNat k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinNat, ih]; omega

theorem sumFinNat_mul_left (k : Nat) (c : Nat) (f : Fin k → Nat) :
    sumFinNat k (fun i => c * f i) = c * sumFinNat k f := by
  induction k with
  | zero => simp [sumFinNat]
  | succ m ih =>
    simp only [sumFinNat, ih, Nat.mul_add]

theorem sumFinNat_mul_right (k : Nat) (f : Fin k → Nat) (c : Nat) :
    sumFinNat k (fun i => f i * c) = sumFinNat k f * c := by
  induction k with
  | zero => simp [sumFinNat]
  | succ m ih =>
    simp only [sumFinNat, ih, Nat.add_mul]

theorem sumFinNat_const (k c : Nat) :
    sumFinNat k (fun _ => c) = k * c := by
  induction k with
  | zero => simp [sumFinNat]
  | succ m ih =>
    simp only [sumFinNat, ih, Nat.succ_mul]

theorem prodFinNat_const_one (k : Nat) :
    prodFinNat k (fun _ => 1) = 1 := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [prodFinNat, ih, Nat.mul_one]

theorem le_sumFinNat {k : Nat} (f : Fin k → Nat) (i : Fin k) :
    f i ≤ sumFinNat k f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [sumFinNat]
    by_cases hlast : i.val = m
    · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      subst hi; omega
    · have hlt : i.val < m := by have := i.isLt; omega
      have hcast : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
      have hle := ih (fun j => f j.castSucc) ⟨i.val, hlt⟩
      rw [hcast] at hle; omega

theorem sumFinNat_le_sumFinNat {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i ≤ g i) :
    sumFinNat k f ≤ sumFinNat k g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumFinNat]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

theorem prodFinNat_le_prodFinNat {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i ≤ g i) :
    prodFinNat k f ≤ prodFinNat k g := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    simp only [prodFinNat]
    exact Nat.mul_le_mul (ih (fun i => h i.castSucc)) (h ⟨m, Nat.lt_succ_self m⟩)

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
      subst heq
      have h1 : prodFinNat m (fun j => f j.castSucc) ≤ prodFinNat m (fun j => g j.castSucc) :=
        prodFinNat_le_prodFinNat (fun j => hle j.castSucc)
      have h2 : prodFinNat m (fun j => f j.castSucc) * f ⟨m, Nat.lt_succ_self m⟩ ≤
          prodFinNat m (fun j => g j.castSucc) * f ⟨m, Nat.lt_succ_self m⟩ :=
        Nat.mul_le_mul_right _ h1
      have h3 : prodFinNat m (fun j => g j.castSucc) * f ⟨m, Nat.lt_succ_self m⟩ <
          prodFinNat m (fun j => g j.castSucc) * g ⟨m, Nat.lt_succ_self m⟩ :=
        Nat.mul_lt_mul_of_pos_left hi (prodFinNat_pos (fun j => hpos j.castSucc))
      exact Nat.lt_of_le_of_lt h2 h3
    · have hltm : i.val < m := by have := i.isLt; omega
      have hcast : (⟨i.val, hltm⟩ : Fin m).castSucc = i := Fin.ext rfl
      have hih : prodFinNat m (fun j => f j.castSucc) < prodFinNat m (fun j => g j.castSucc) :=
        ih (fun j => hle j.castSucc) (fun j => hpos j.castSucc) ⟨⟨i.val, hltm⟩, by rw [hcast]; exact hi⟩
      have h1 : prodFinNat m (fun j => f j.castSucc) * f ⟨m, Nat.lt_succ_self m⟩ ≤
          prodFinNat m (fun j => f j.castSucc) * g ⟨m, Nat.lt_succ_self m⟩ :=
        Nat.mul_le_mul_left _ (hle ⟨m, Nat.lt_succ_self m⟩)
      have h2 : prodFinNat m (fun j => f j.castSucc) * g ⟨m, Nat.lt_succ_self m⟩ <
          prodFinNat m (fun j => g j.castSucc) * g ⟨m, Nat.lt_succ_self m⟩ :=
        Nat.mul_lt_mul_of_pos_right hih (hpos ⟨m, Nat.lt_succ_self m⟩)
      exact Nat.lt_of_le_of_lt h1 h2

/-- Convert two `Fin k → Nat` distributions into a `List (Nat × Nat)`. -/
def finPairList : (k : Nat) → (Fin k → Nat) → (Fin k → Nat) → List (Nat × Nat)
  | 0, _, _ => []
  | k + 1, p, q =>
      (p ⟨k, Nat.lt_succ_self k⟩, q ⟨k, Nat.lt_succ_self k⟩) ::
        finPairList k (fun i => p i.castSucc) (fun i => q i.castSucc)

theorem pairSumP_finPairList (k : Nat) (p q : Fin k → Nat) :
    pairSumP (finPairList k p q) = sumFinNat k p := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finPairList, pairSumP, sumFinNat, ih]; omega

theorem pairSumQ_finPairList (k : Nat) (p q : Fin k → Nat) :
    pairSumQ (finPairList k p q) = sumFinNat k q := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finPairList, pairSumQ, sumFinNat, ih]; omega

theorem pairProdQP_finPairList (k : Nat) (p q : Fin k → Nat) :
    pairProdQP (finPairList k p q) = prodPowFin k q p := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finPairList, pairProdQP, prodPowFin, prodFinNat, ih, Nat.mul_comm]

theorem pairProdPP_finPairList (k : Nat) (p q : Fin k → Nat) :
    pairProdPP (finPairList k p q) = prodPowFin k p p := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finPairList, pairProdPP, prodPowFin, prodFinNat, ih, Nat.mul_comm]

theorem mem_finPairList_iff {k : Nat} {p q : Fin k → Nat} {pq : Nat × Nat} :
    pq ∈ finPairList k p q ↔ ∃ i : Fin k, pq = (p i, q i) := by
  induction k with
  | zero =>
    constructor
    · intro h; cases h
    · intro ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [finPairList, List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | htail
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩
      · rcases ih.mp htail with ⟨j, rfl⟩
        exact ⟨j.castSucc, rfl⟩
    · intro ⟨i, hEq⟩
      by_cases hlast : i.val = m
      · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
        subst hi; left; exact hEq
      · have hlt : i.val < m := by have := i.isLt; omega
        have hcast : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
        right
        exact ih.mpr ⟨⟨i.val, hlt⟩, by rw [hcast]; exact hEq⟩

/-- Constructive decidable dichotomy on `Fin k`. -/
theorem fin_all_or_exists_not {k : Nat} (pred : Fin k → Bool) :
    (∀ i, pred i = true) ∨ (∃ i, pred i = false) := by
  induction k with
  | zero =>
    left; intro i; exact Fin.elim0 i
  | succ m ih =>
    cases hlast : pred ⟨m, Nat.lt_succ_self m⟩
    · right; exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
    · rcases ih (fun j => pred j.castSucc) with hall | ⟨j, hj⟩
      · left
        intro i
        by_cases hm : i.val = m
        · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm
          subst hi; exact hlast
        · have hlt : i.val < m := by have := i.isLt; omega
          have hcast : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
          rw [← hcast]; exact hall ⟨i.val, hlt⟩
      · right; exact ⟨j.castSucc, hj⟩

/-- **General `k`-ary Exact Integer Gibbs Inequality (Equal-Sum Weak Form):**
    For ANY nonnegative `p, q : Fin k → Nat` with `∑ p_i = ∑ q_i`:
    `∏ q_i ^ (p_i) ≤ ∏ p_i ^ (p_i)`. -/
theorem gibbs_equal_sum_weak {k : Nat} (p q : Fin k → Nat)
    (htot : sumFinNat k p = sumFinNat k q) :
    prodPowFin k q p ≤ prodPowFin k p p := by
  have h := list_gibbs_equal_sum_weak (finPairList k p q)
    (by rw [pairSumP_finPairList, pairSumQ_finPairList]; exact htot)
  rwa [pairProdQP_finPairList, pairProdPP_finPairList] at h

/-- **General `k`-ary Exact Integer Gibbs Inequality (Equal-Sum Strict Form / `D_KL > 0`):**
    Under `P ≪ Q`, `∑ p_i = ∑ q_i`, and `∃ i, p i ≠ q i`:
    `∏ q_i ^ (p_i) < ∏ p_i ^ (p_i)`. -/
theorem gibbs_equal_sum_strict {k : Nat} (p q : Fin k → Nat)
    (habs : ∀ i, 0 < p i → 0 < q i)
    (htot : sumFinNat k p = sumFinNat k q)
    (hne : ∃ i, p i ≠ q i) :
    prodPowFin k q p < prodPowFin k p p := by
  have habsL : ∀ pq ∈ finPairList k p q, 0 < pq.1 → 0 < pq.2 := by
    intro pq hmem hp
    rcases mem_finPairList_iff.mp hmem with ⟨i, rfl⟩
    exact habs i hp
  have hneL : ∃ pq ∈ finPairList k p q, pq.1 ≠ pq.2 := by
    rcases hne with ⟨i, hi⟩
    exact ⟨(p i, q i), mem_finPairList_iff.mpr ⟨i, rfl⟩, hi⟩
  have h := list_gibbs_equal_sum_strict (finPairList k p q) habsL
    (by rw [pairSumP_finPairList, pairSumQ_finPairList]; exact htot) hneL
  rwa [pairProdQP_finPairList, pairProdPP_finPairList] at h

/-- **Exact Equality Characterization of `k`-ary Equal-Sum Gibbs Inequality (`D_KL = 0 ↔ P = Q`):** -/
theorem gibbs_equal_sum_eq_iff {k : Nat} (p q : Fin k → Nat)
    (habs : ∀ i, 0 < p i → 0 < q i)
    (htot : sumFinNat k p = sumFinNat k q) :
    prodPowFin k q p = prodPowFin k p p ↔ ∀ i, p i = q i := by
  constructor
  · intro heq
    rcases fin_all_or_exists_not (fun i => decide (p i = q i)) with hall | ⟨i, hfalse⟩
    · exact fun j => of_decide_eq_true (hall j)
    · have hne : p i ≠ q i := of_decide_eq_false hfalse
      have hlt := gibbs_equal_sum_strict p q habs htot ⟨i, hne⟩
      omega
  · intro hall
    exact prodFinNat_congr (fun i => by rw [hall i])

/-- **Master `k`-ary Scaled Gibbs Inequality (Weak Form, Arbitrary Total Masses `N`, `Z > 0`):**
    `N ^ N * ∏ q_i ^ (p_i) ≤ Z ^ N * ∏ p_i ^ (p_i)` (exact integer form of `D_KL(p/N ‖ q/Z) ≥ 0`). -/
theorem gibbs_scaled_weak {k : Nat} (p q : Fin k → Nat)
    (hZ : 0 < sumFinNat k q) :
    let N := sumFinNat k p
    let Z := sumFinNat k q
    N ^ N * prodPowFin k q p ≤ Z ^ N * prodPowFin k p p := by
  have h := list_gibbs_scaled_weak (finPairList k p q)
    (by rw [pairSumQ_finPairList]; exact hZ)
  simpa only [pairSumP_finPairList, pairSumQ_finPairList,
    pairProdQP_finPairList, pairProdPP_finPairList] using h

/-- **Master `k`-ary Scaled Gibbs Inequality (Strict Form / `D_KL(p/N ‖ q/Z) > 0`):** -/
theorem gibbs_scaled_strict {k : Nat} (p q : Fin k → Nat)
    (habs : ∀ i, 0 < p i → 0 < q i)
    (hne : ∃ i, sumFinNat k q * p i ≠ sumFinNat k p * q i) :
    let N := sumFinNat k p
    let Z := sumFinNat k q
    N ^ N * prodPowFin k q p < Z ^ N * prodPowFin k p p := by
  have habsL : ∀ pq ∈ finPairList k p q, 0 < pq.1 → 0 < pq.2 := by
    intro pq hmem hp
    rcases mem_finPairList_iff.mp hmem with ⟨i, rfl⟩
    exact habs i hp
  have hneL : ∃ pq ∈ finPairList k p q,
      pairSumQ (finPairList k p q) * pq.1 ≠ pairSumP (finPairList k p q) * pq.2 := by
    rcases hne with ⟨i, hi⟩
    refine ⟨(p i, q i), mem_finPairList_iff.mpr ⟨i, rfl⟩, ?_⟩
    rw [pairSumP_finPairList, pairSumQ_finPairList]
    exact hi
  have h := list_gibbs_scaled_strict (finPairList k p q) habsL hneL
  simpa only [pairSumP_finPairList, pairSumQ_finPairList,
    pairProdQP_finPairList, pairProdPP_finPairList] using h

/-- **Master `k`-ary Scaled Gibbs Equality Characterization (`D_KL(p/N ‖ q/Z) = 0 ↔ p/N = q/Z`):** -/
theorem gibbs_scaled_eq_iff {k : Nat} (p q : Fin k → Nat)
    (hZ : 0 < sumFinNat k q)
    (habs : ∀ i, 0 < p i → 0 < q i) :
    let N := sumFinNat k p
    let Z := sumFinNat k q
    N ^ N * prodPowFin k q p = Z ^ N * prodPowFin k p p ↔
      ∀ i, Z * p i = N * q i := by
  intro N Z
  constructor
  · intro heq
    rcases fin_all_or_exists_not (fun i => decide (Z * p i = N * q i)) with hall | ⟨i, hfalse⟩
    · exact fun j => of_decide_eq_true (hall j)
    · have hne : Z * p i ≠ N * q i := of_decide_eq_false hfalse
      have hlt := gibbs_scaled_strict p q habs ⟨i, hne⟩
      dsimp only [N, Z] at heq
      omega
  · intro hall
    have hmul : (N ^ N * prodPowFin k q p) ^ Z = (Z ^ N * prodPowFin k p p) ^ Z := by
      have h1 : (N ^ N * prodPowFin k q p) ^ Z =
          pairProdQP (scalePairList Z N (finPairList k p q)) := by
        rw [pairProdQP_scale, pairSumP_finPairList, pairProdQP_finPairList]
      have h2 : (Z ^ N * prodPowFin k p p) ^ Z =
          pairProdPP (scalePairList Z N (finPairList k p q)) := by
        rw [pairProdPP_scale, pairSumP_finPairList, pairProdPP_finPairList]
      rw [h1, h2]
      have hsame : ∀ pq' ∈ scalePairList Z N (finPairList k p q), pq'.1 = pq'.2 := by
        intro pq' hmem'
        rcases List.mem_map.mp hmem' with ⟨pq, hmem, rfl⟩
        rcases mem_finPairList_iff.mp hmem with ⟨i, rfl⟩
        exact hall i
      generalize scalePairList Z N (finPairList k p q) = L' at hsame
      induction L' with
      | nil => rfl
      | cons a rest ih =>
        rcases a with ⟨x, y⟩
        have hxy : x = y := hsame (x, y) (List.Mem.head rest)
        have ihr := ih (fun z hz => hsame z (List.Mem.tail _ hz))
        simp only [pairProdQP, pairProdPP, hxy, ihr]
    have hle1 : N ^ N * prodPowFin k q p ≤ Z ^ N * prodPowFin k p p :=
      nat_le_of_pow_le_pow_left hZ (Nat.le_of_eq hmul)
    have hle2 : Z ^ N * prodPowFin k p p ≤ N ^ N * prodPowFin k q p :=
      nat_le_of_pow_le_pow_left hZ (Nat.le_of_eq hmul.symm)
    omega

/-! ## Section 5: Exact Multiplicative Maximum Entropy Principle & Entropy Sandwich -/

/-- **Exact Multiplicative Entropy Lower Bound (`H(p/N) ≥ 0`):**
    For ANY nonnegative distribution `p : Fin k → Nat` with `N = ∑ p_i`,
    `∏ p_i ^ (p_i) ≤ N ^ N` (equivalently `N ^ N / ∏ p_i ^ (p_i) ≥ 1`). -/
theorem entropy_lower_bound_weak {k : Nat} (p : Fin k → Nat) :
    prodPowFin k p p ≤ sumFinNat k p ^ sumFinNat k p := by
  rw [pow_sumFinNat]
  apply prodFinNat_le_prodFinNat
  intro i
  exact nat_pow_le_pow_left (le_sumFinNat p i) (p i)

/-- **Strict Positivity of Multiplicative Entropy for Non-Degenerate Distributions (`H(p/N) > 0`):**
    Whenever at least two distinct microstates carry positive weight, `∏ p_i ^ (p_i) < N ^ N`. -/
theorem entropy_lower_bound_strict {k : Nat} (p : Fin k → Nat)
    (htwo : ∃ i j : Fin k, i ≠ j ∧ 0 < p i ∧ 0 < p j) :
    prodPowFin k p p < sumFinNat k p ^ sumFinNat k p := by
  rcases htwo with ⟨i₀, j₀, hij, hi₀, hj₀⟩
  have hNpos : 0 < sumFinNat k p := Nat.lt_of_lt_of_le hi₀ (le_sumFinNat p i₀)
  have hlt_i₀ : p i₀ < sumFinNat k p := by
    have hsum_ge : p i₀ + p j₀ ≤ sumFinNat k p := by
      clear hNpos
      induction k with
      | zero => exact Fin.elim0 i₀
      | succ m ih =>
        simp only [sumFinNat]
        by_cases hi_last : i₀.val = m
        · have hi' : i₀ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi_last
          have hj_lt : j₀.val < m := by
            have := j₀.isLt
            have : j₀.val ≠ m := by intro heq; exact hij (hi'.trans (Fin.ext heq).symm)
            omega
          have hj_cast : (⟨j₀.val, hj_lt⟩ : Fin m).castSucc = j₀ := Fin.ext rfl
          have hle := le_sumFinNat (fun r => p r.castSucc) ⟨j₀.val, hj_lt⟩
          rw [hj_cast] at hle; rw [hi']; omega
        · by_cases hj_last : j₀.val = m
          · have hj' : j₀ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj_last
            have hi_lt : i₀.val < m := by have := i₀.isLt; omega
            have hi_cast : (⟨i₀.val, hi_lt⟩ : Fin m).castSucc = i₀ := Fin.ext rfl
            have hle := le_sumFinNat (fun r => p r.castSucc) ⟨i₀.val, hi_lt⟩
            rw [hi_cast] at hle; rw [hj']; omega
          · have hi_lt : i₀.val < m := by have := i₀.isLt; omega
            have hj_lt : j₀.val < m := by have := j₀.isLt; omega
            have hi_cast : (⟨i₀.val, hi_lt⟩ : Fin m).castSucc = i₀ := Fin.ext rfl
            have hj_cast : (⟨j₀.val, hj_lt⟩ : Fin m).castSucc = j₀ := Fin.ext rfl
            have hne' : (⟨i₀.val, hi_lt⟩ : Fin m) ≠ ⟨j₀.val, hj_lt⟩ := by
              intro heq; apply hij; rw [← hi_cast, ← hj_cast, heq]
            have hih := ih (fun r => p r.castSucc) ⟨i₀.val, hi_lt⟩ ⟨j₀.val, hj_lt⟩
              hne' (by rw [hi_cast]; exact hi₀) (by rw [hj_cast]; exact hj₀)
            rw [hi_cast, hj_cast] at hih; omega
    omega
  rw [pow_sumFinNat]
  apply prodFinNat_lt_prodFinNat
  · intro i; exact nat_pow_le_pow_left (le_sumFinNat p i) (p i)
  · intro i; exact nat_pow_pos hNpos (p i)
  · exact ⟨i₀, nat_pow_lt_pow_left hlt_i₀ hi₀⟩

/-- **Exact Multiplicative Maximum Entropy Principle (Weak Form — `H(p/N) ≤ ln k`):**
    For ANY `k > 0` and ANY nonnegative integer distribution `p : Fin k → Nat` of total mass
    `N = ∑ p_i`, `N ^ N ≤ k ^ N * ∏ p_i ^ (p_i)`. -/
theorem max_entropy_uniform_weak {k : Nat} (hk : 0 < k) (p : Fin k → Nat) :
    let N := sumFinNat k p
    N ^ N ≤ k ^ N * prodPowFin k p p := by
  have h := gibbs_scaled_weak p (fun _ => 1) (by rw [sumFinNat_const, Nat.mul_one]; exact hk)
  have hq : prodPowFin k (fun _ => 1) p = 1 := by
    unfold prodPowFin
    rw [prodFinNat_congr (fun i => Nat.one_pow (p i)), prodFinNat_const_one]
  simpa only [sumFinNat_const, Nat.mul_one, hq, Nat.mul_one] using h

/-- **Exact Multiplicative Maximum Entropy Principle (Strict Form — Unique Uniform Equilibrium):**
    For ANY non-uniform distribution `p : Fin k → Nat` (`∃ i, k * p i ≠ N`),
    `N ^ N < k ^ N * ∏ p_i ^ (p_i)` strictly. -/
theorem max_entropy_uniform_strict {k : Nat} (p : Fin k → Nat)
    (hnonunif : ∃ i, k * p i ≠ sumFinNat k p) :
    let N := sumFinNat k p
    N ^ N < k ^ N * prodPowFin k p p := by
  have h := gibbs_scaled_strict p (fun _ => 1)
    (fun _ _ => Nat.zero_lt_one)
    (by
      rcases hnonunif with ⟨i, hi⟩
      exact ⟨i, by rw [sumFinNat_const, Nat.mul_one, Nat.mul_one]; exact hi⟩)
  have hq : prodPowFin k (fun _ => 1) p = 1 := by
    unfold prodPowFin
    rw [prodFinNat_congr (fun i => Nat.one_pow (p i)), prodFinNat_const_one]
  simpa only [sumFinNat_const, Nat.mul_one, hq, Nat.mul_one] using h

/-- **Exact Uniform Equilibrium Characterization (`H(p/N) = ln k ↔ p is uniform`):** -/
theorem max_entropy_uniform_eq_iff {k : Nat} (hk : 0 < k) (p : Fin k → Nat) :
    let N := sumFinNat k p
    N ^ N = k ^ N * prodPowFin k p p ↔ ∀ i, k * p i = N := by
  have h := gibbs_scaled_eq_iff p (fun _ => 1)
    (by rw [sumFinNat_const, Nat.mul_one]; exact hk)
    (fun _ _ => Nat.zero_lt_one)
  have hq : prodPowFin k (fun _ => 1) p = 1 := by
    unfold prodPowFin
    rw [prodFinNat_congr (fun i => Nat.one_pow (p i)), prodFinNat_const_one]
  simpa only [sumFinNat_const, Nat.mul_one, hq, Nat.mul_one] using h

/-- **Exact Multiplicative Entropy Sandwich (`0 ≤ H(p/N) ≤ ln k`):** -/
theorem multiplicative_entropy_sandwich {k : Nat} (hk : 0 < k) (p : Fin k → Nat) :
    let N := sumFinNat k p
    prodPowFin k p p ≤ N ^ N ∧ N ^ N ≤ k ^ N * prodPowFin k p p :=
  ⟨entropy_lower_bound_weak p, max_entropy_uniform_weak hk p⟩

/-! ## Section 6: Exact Canonical Boltzmann–Gibbs Equilibrium & Variational Helmholtz Free Energy -/

/-- Canonical maximum energy across `k` microstates. -/
def maxEnergy : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, E => Nat.max (maxEnergy k (fun i => E i.castSucc)) (E ⟨k, Nat.lt_succ_self k⟩)

theorem le_maxEnergy {k : Nat} (E : Fin k → Nat) (i : Fin k) :
    E i ≤ maxEnergy k E := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [maxEnergy]
    by_cases hlast : i.val = m
    · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      subst hi; exact Nat.le_max_right _ _
    · have hlt : i.val < m := by have := i.isLt; omega
      have hcast : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
      have h1 := ih (fun j => E j.castSucc) ⟨i.val, hlt⟩
      rw [hcast] at h1
      exact Nat.le_trans h1 (Nat.le_max_left _ _)

/-- A finite canonical physical system with `k > 0` microstates, exact integer energies
    `E : Fin k → Nat` bounded by `Emax`, and rational Boltzmann decay factor `r = u / v`
    (exact algebraic counterpart of `e^(-β)` with `0 < u`, `0 < v`). -/
structure CanonicalSystem (k : Nat) where
  k_pos : 0 < k
  E : Fin k → Nat
  Emax : Nat
  E_le_Emax : ∀ i, E i ≤ Emax
  u : Nat
  v : Nat
  u_pos : 0 < u
  v_pos : 0 < v

/-- Cleared-denominator Boltzmann weights `w_i = u ^ (E i) * v ^ (Emax - E i) > 0`.
    Note `w_i / v ^ Emax = (u / v) ^ (E i) = r ^ (E i)`. -/
def CanonicalSystem.weight {k : Nat} (sys : CanonicalSystem k) (i : Fin k) : Nat :=
  sys.u ^ sys.E i * sys.v ^ (sys.Emax - sys.E i)

/-- Exact integer Partition Function `Z = ∑_i w_i > 0`. -/
def CanonicalSystem.partitionZ {k : Nat} (sys : CanonicalSystem k) : Nat :=
  sumFinNat k sys.weight

/-- Exact total ensemble energy `E(p) = ∑_i p_i * E_i` (`= N * ⟨E⟩_p`). -/
def CanonicalSystem.totalEnergy {k : Nat} (sys : CanonicalSystem k) (p : Fin k → Nat) : Nat :=
  sumFinNat k (fun i => p i * sys.E i)

/-- Multiplicative Helmholtz Free Energy numerator `v ^ E(p) * ∏ p_i ^ (p_i)`
    representing the numerator of `e ^ (N * β * F[p])`. -/
def CanonicalSystem.helmholtzNum {k : Nat} (sys : CanonicalSystem k) (p : Fin k → Nat) : Nat :=
  sys.v ^ sys.totalEnergy p * prodPowFin k p p

/-- Multiplicative Helmholtz Free Energy denominator `N ^ N * u ^ E(p)`
    representing the denominator of `e ^ (N * β * F[p])`. -/
def CanonicalSystem.helmholtzDen {k : Nat} (sys : CanonicalSystem k) (p : Fin k → Nat) : Nat :=
  sumFinNat k p ^ sumFinNat k p * sys.u ^ sys.totalEnergy p

/-- Equilibrium Helmholtz Free Energy numerator `v ^ (N * Emax)`
    representing the numerator of `e ^ (N * β * F_eq) = (v ^ Emax / Z) ^ N`. -/
def CanonicalSystem.eqFreeEnergyNum {k : Nat} (sys : CanonicalSystem k) (N : Nat) : Nat :=
  sys.v ^ (N * sys.Emax)

/-- Equilibrium Helmholtz Free Energy denominator `Z ^ N`. -/
def CanonicalSystem.eqFreeEnergyDen {k : Nat} (sys : CanonicalSystem k) (N : Nat) : Nat :=
  sys.partitionZ ^ N

theorem CanonicalSystem.weight_pos {k : Nat} (sys : CanonicalSystem k) (i : Fin k) :
    0 < sys.weight i :=
  Nat.mul_pos (nat_pow_pos sys.u_pos (sys.E i)) (nat_pow_pos sys.v_pos (sys.Emax - sys.E i))

theorem CanonicalSystem.partitionZ_pos {k : Nat} (sys : CanonicalSystem k) :
    0 < sys.partitionZ := by
  let i0 : Fin k := ⟨0, sys.k_pos⟩
  exact Nat.lt_of_lt_of_le (sys.weight_pos i0) (le_sumFinNat sys.weight i0)

theorem CanonicalSystem.totalEnergy_complement_add {k : Nat} (sys : CanonicalSystem k)
    (p : Fin k → Nat) :
    sumFinNat k (fun i => p i * (sys.Emax - sys.E i)) + sys.totalEnergy p =
      sumFinNat k p * sys.Emax := by
  unfold CanonicalSystem.totalEnergy
  rw [← sumFinNat_add, ← sumFinNat_mul_right]
  apply sumFinNat_congr
  intro i
  rw [← Nat.mul_add, Nat.sub_add_cancel (sys.E_le_Emax i)]

theorem CanonicalSystem.totalEnergy_le_mass_mul_Emax {k : Nat} (sys : CanonicalSystem k)
    (p : Fin k → Nat) :
    sys.totalEnergy p ≤ sumFinNat k p * sys.Emax := by
  have h := sys.totalEnergy_complement_add p
  omega

/-- Exact identity evaluating `∏_i w_i ^ (p_i) = u ^ E(p) * v ^ (N * Emax - E(p))`. -/
theorem CanonicalSystem.prodPowFin_weight {k : Nat} (sys : CanonicalSystem k)
    (p : Fin k → Nat) :
    prodPowFin k sys.weight p =
      sys.u ^ sys.totalEnergy p * sys.v ^ (sumFinNat k p * sys.Emax - sys.totalEnergy p) := by
  unfold prodPowFin CanonicalSystem.weight CanonicalSystem.totalEnergy
  have hterm : ∀ i : Fin k,
      (sys.u ^ sys.E i * sys.v ^ (sys.Emax - sys.E i)) ^ p i =
        sys.u ^ (p i * sys.E i) * sys.v ^ (p i * (sys.Emax - sys.E i)) := by
    intro i
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm (sys.E i) (p i), Nat.mul_comm (sys.Emax - sys.E i) (p i)]
  rw [prodFinNat_congr hterm, prodFinNat_mul, ← pow_sumFinNat, ← pow_sumFinNat]
  congr 2
  have hadd := sys.totalEnergy_complement_add p
  unfold CanonicalSystem.totalEnergy at hadd
  omega

/-- **Exact Integer Helmholtz–KL Identity (`β(F[p] - F_eq) = D_KL(p/N ‖ w/Z)`):**
    Cross-multiplying the equilibrium and trial multiplicative Helmholtz free energies
    reproduces the exact scaled Gibbs–KL quantities multiplied by the positive factor `v ^ E(p)`. -/
theorem helmholtz_kl_exact_identity {k : Nat} (sys : CanonicalSystem k) (p : Fin k → Nat) :
    let N := sumFinNat k p
    sys.eqFreeEnergyNum N * sys.helmholtzDen p =
      (N ^ N * prodPowFin k sys.weight p) * sys.v ^ sys.totalEnergy p ∧
    sys.helmholtzNum p * sys.eqFreeEnergyDen N =
      (sys.partitionZ ^ N * prodPowFin k p p) * sys.v ^ sys.totalEnergy p := by
  intro N
  constructor
  · unfold CanonicalSystem.eqFreeEnergyNum CanonicalSystem.helmholtzDen
    rw [sys.prodPowFin_weight p]
    have hsplit : sys.v ^ (N * sys.Emax) =
        sys.v ^ (N * sys.Emax - sys.totalEnergy p) * sys.v ^ sys.totalEnergy p := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (sys.totalEnergy_le_mass_mul_Emax p)]
    rw [hsplit]
    calc (sys.v ^ (N * sys.Emax - sys.totalEnergy p) * sys.v ^ sys.totalEnergy p) *
            (N ^ N * sys.u ^ sys.totalEnergy p)
        = (N ^ N * sys.u ^ sys.totalEnergy p) *
            (sys.v ^ (N * sys.Emax - sys.totalEnergy p) * sys.v ^ sys.totalEnergy p) :=
          Nat.mul_comm _ _
      _ = ((N ^ N * sys.u ^ sys.totalEnergy p) *
            sys.v ^ (N * sys.Emax - sys.totalEnergy p)) * sys.v ^ sys.totalEnergy p :=
          (Nat.mul_assoc _ _ _).symm
      _ = (N ^ N * (sys.u ^ sys.totalEnergy p *
            sys.v ^ (N * sys.Emax - sys.totalEnergy p))) * sys.v ^ sys.totalEnergy p := by
          rw [Nat.mul_assoc (N ^ N)]
  · unfold CanonicalSystem.helmholtzNum CanonicalSystem.eqFreeEnergyDen
    calc (sys.v ^ sys.totalEnergy p * prodPowFin k p p) * sys.partitionZ ^ N
        = sys.partitionZ ^ N * (sys.v ^ sys.totalEnergy p * prodPowFin k p p) :=
          Nat.mul_comm _ _
      _ = sys.partitionZ ^ N * (prodPowFin k p p * sys.v ^ sys.totalEnergy p) := by
          rw [Nat.mul_comm (sys.v ^ sys.totalEnergy p)]
      _ = (sys.partitionZ ^ N * prodPowFin k p p) * sys.v ^ sys.totalEnergy p :=
          (Nat.mul_assoc _ _ _).symm

/-- **Variational Helmholtz Free Energy Global Minimum (Weak Form — `F_eq ≤ F[p]`):**
    For EVERY nonnegative distribution `p : Fin k → Nat` of total mass `N`:
    `eqFreeEnergyNum N * helmholtzDen p ≤ helmholtzNum p * eqFreeEnergyDen N`. -/
theorem helmholtz_free_energy_min_weak {k : Nat} (sys : CanonicalSystem k) (p : Fin k → Nat) :
    let N := sumFinNat k p
    sys.eqFreeEnergyNum N * sys.helmholtzDen p ≤
      sys.helmholtzNum p * sys.eqFreeEnergyDen N := by
  intro N
  rcases helmholtz_kl_exact_identity sys p with ⟨hL, hR⟩
  rw [hL, hR]
  have hgibbs := gibbs_scaled_weak p sys.weight sys.partitionZ_pos
  exact Nat.mul_le_mul_right (sys.v ^ sys.totalEnergy p) hgibbs

/-- **Variational Helmholtz Free Energy Unique Strict Minimum (`F_eq < F[p]` for `p/N ≠ w/Z`):**
    Every distribution `p` not proportional to the canonical Boltzmann weights `w` has
    strictly greater multiplicative Helmholtz free energy than equilibrium. -/
theorem helmholtz_free_energy_min_strict {k : Nat} (sys : CanonicalSystem k) (p : Fin k → Nat)
    (hneq : ∃ i, sys.partitionZ * p i ≠ sumFinNat k p * sys.weight i) :
    let N := sumFinNat k p
    sys.eqFreeEnergyNum N * sys.helmholtzDen p <
      sys.helmholtzNum p * sys.eqFreeEnergyDen N := by
  intro N
  rcases helmholtz_kl_exact_identity sys p with ⟨hL, hR⟩
  rw [hL, hR]
  have hgibbs := gibbs_scaled_strict p sys.weight (fun i _ => sys.weight_pos i) hneq
  exact Nat.mul_lt_mul_of_pos_right hgibbs (nat_pow_pos sys.v_pos (sys.totalEnergy p))

/-- **Exact Characterization of Canonical Boltzmann–Gibbs Equilibrium (`F[p] = F_eq ↔ p/N = w/Z`):** -/
theorem helmholtz_free_energy_min_eq_iff {k : Nat} (sys : CanonicalSystem k) (p : Fin k → Nat) :
    let N := sumFinNat k p
    sys.eqFreeEnergyNum N * sys.helmholtzDen p =
      sys.helmholtzNum p * sys.eqFreeEnergyDen N ↔
      ∀ i, sys.partitionZ * p i = N * sys.weight i := by
  intro N
  rcases helmholtz_kl_exact_identity sys p with ⟨hL, hR⟩
  rw [hL, hR]
  have hvpos : 0 < sys.v ^ sys.totalEnergy p := nat_pow_pos sys.v_pos (sys.totalEnergy p)
  constructor
  · intro heq
    have h1 := Nat.eq_of_mul_eq_mul_right hvpos heq
    exact (gibbs_scaled_eq_iff p sys.weight sys.partitionZ_pos (fun i _ => sys.weight_pos i)).mp h1
  · intro hall
    have h1 := (gibbs_scaled_eq_iff p sys.weight sys.partitionZ_pos (fun i _ => sys.weight_pos i)).mpr hall
    change N ^ N * prodPowFin k sys.weight p = sys.partitionZ ^ N * prodPowFin k p p at h1
    rw [h1]

/-- **Cleared-Denominator Boltzmann Form of Variational Helmholtz Minimum:**
    `N ^ N * u ^ E(p) * v ^ (N * Emax - E(p)) ≤ Z ^ N * ∏ p_i ^ (p_i)` (strict if `p/N ≠ w/Z`). -/
theorem boltzmann_helmholtz_cleared_weak {k : Nat} (sys : CanonicalSystem k) (p : Fin k → Nat) :
    let N := sumFinNat k p
    N ^ N * (sys.u ^ sys.totalEnergy p * sys.v ^ (N * sys.Emax - sys.totalEnergy p)) ≤
      sys.partitionZ ^ N * prodPowFin k p p := by
  intro N
  rw [← sys.prodPowFin_weight p]
  exact gibbs_scaled_weak p sys.weight sys.partitionZ_pos

theorem boltzmann_helmholtz_cleared_strict {k : Nat} (sys : CanonicalSystem k) (p : Fin k → Nat)
    (hneq : ∃ i, sys.partitionZ * p i ≠ sumFinNat k p * sys.weight i) :
    let N := sumFinNat k p
    N ^ N * (sys.u ^ sys.totalEnergy p * sys.v ^ (N * sys.Emax - sys.totalEnergy p)) <
      sys.partitionZ ^ N * prodPowFin k p p := by
  intro N
  rw [← sys.prodPowFin_weight p]
  exact gibbs_scaled_strict p sys.weight (fun i _ => sys.weight_pos i) hneq

/-- **Jaynes Maximum Entropy Principle Under Fixed Mean Energy (General Arbitrary-Mass Form):**
    For ANY nonnegative distribution `p : Fin k → Nat` of total mass `N` having the exact
    same rational mean energy as the canonical Boltzmann distribution `w` (`Z * E(p) = N * E(w)`):
    `N ^ (N * Z) * (∏ w_i ^ w_i) ^ N ≤ Z ^ (N * Z) * (∏ p_i ^ p_i) ^ Z`
    (equivalently `H(p/N) ≤ H(w/Z)`). -/
theorem boltzmann_max_entropy_fixed_mean_energy_general {k : Nat}
    (sys : CanonicalSystem k) (p : Fin k → Nat)
    (hmean : sys.partitionZ * sys.totalEnergy p = sumFinNat k p * sys.totalEnergy sys.weight) :
    let N := sumFinNat k p
    let Z := sys.partitionZ
    N ^ (N * Z) * prodPowFin k sys.weight sys.weight ^ N ≤
      Z ^ (N * Z) * prodPowFin k p p ^ Z := by
  intro N Z
  have hZ : 0 < Z := sys.partitionZ_pos
  have hp_le := boltzmann_helmholtz_cleared_weak sys p
  have hp_pow : (N ^ N * (sys.u ^ sys.totalEnergy p *
      sys.v ^ (N * sys.Emax - sys.totalEnergy p))) ^ Z ≤
      (Z ^ N * prodPowFin k p p) ^ Z :=
    nat_pow_le_pow_left hp_le Z
  have hw_eq : prodPowFin k sys.weight sys.weight =
      sys.u ^ sys.totalEnergy sys.weight *
        sys.v ^ (Z * sys.Emax - sys.totalEnergy sys.weight) :=
    sys.prodPowFin_weight sys.weight
  have huv_eq : (sys.u ^ sys.totalEnergy p *
      sys.v ^ (N * sys.Emax - sys.totalEnergy p)) ^ Z =
      prodPowFin k sys.weight sys.weight ^ N := by
    rw [hw_eq, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_mul, ← Nat.pow_mul]
    have h1 : sys.totalEnergy p * Z = sys.totalEnergy sys.weight * N := by
      rw [Nat.mul_comm (sys.totalEnergy p) Z, Nat.mul_comm (sys.totalEnergy sys.weight) N]
      exact hmean
    have h2 : (N * sys.Emax - sys.totalEnergy p) * Z =
        (Z * sys.Emax - sys.totalEnergy sys.weight) * N := by
      have hle1 := sys.totalEnergy_le_mass_mul_Emax p
      have hle2 := sys.totalEnergy_le_mass_mul_Emax sys.weight
      change sys.totalEnergy sys.weight ≤ Z * sys.Emax at hle2
      rw [Nat.sub_mul, Nat.sub_mul]
      have hprod : N * sys.Emax * Z = Z * sys.Emax * N := by
        calc N * sys.Emax * Z = (N * Z) * sys.Emax := by
                rw [Nat.mul_assoc, Nat.mul_comm sys.Emax Z, ← Nat.mul_assoc]
          _ = (Z * N) * sys.Emax := by rw [Nat.mul_comm N Z]
          _ = Z * sys.Emax * N := by
                rw [Nat.mul_assoc, Nat.mul_comm N sys.Emax, ← Nat.mul_assoc]
      rw [hprod, h1]
    rw [h1, h2]
  rw [Nat.mul_pow (N ^ N), Nat.mul_pow (Z ^ N), ← Nat.pow_mul, ← Nat.pow_mul, huv_eq] at hp_pow
  exact hp_pow

/-- **Jaynes Maximum Entropy Strict Uniqueness (General Arbitrary-Mass Form):**
    Under fixed rational mean energy `Z * E(p) = N * E(w)`, any distribution `p` not
    proportional to the canonical Boltzmann distribution `w` has STRICTLY lower
    multiplicative Shannon–Boltzmann entropy (`H(p/N) < H(w/Z)`). -/
theorem boltzmann_max_entropy_fixed_mean_energy_strict {k : Nat}
    (sys : CanonicalSystem k) (p : Fin k → Nat)
    (hmean : sys.partitionZ * sys.totalEnergy p = sumFinNat k p * sys.totalEnergy sys.weight)
    (hneq : ∃ i, sys.partitionZ * p i ≠ sumFinNat k p * sys.weight i) :
    let N := sumFinNat k p
    let Z := sys.partitionZ
    N ^ (N * Z) * prodPowFin k sys.weight sys.weight ^ N <
      Z ^ (N * Z) * prodPowFin k p p ^ Z := by
  intro N Z
  have hZ : 0 < Z := sys.partitionZ_pos
  have hp_lt := boltzmann_helmholtz_cleared_strict sys p hneq
  have hp_pow : (N ^ N * (sys.u ^ sys.totalEnergy p *
      sys.v ^ (N * sys.Emax - sys.totalEnergy p))) ^ Z <
      (Z ^ N * prodPowFin k p p) ^ Z :=
    nat_pow_lt_pow_left hp_lt hZ
  have hw_eq : prodPowFin k sys.weight sys.weight =
      sys.u ^ sys.totalEnergy sys.weight *
        sys.v ^ (Z * sys.Emax - sys.totalEnergy sys.weight) :=
    sys.prodPowFin_weight sys.weight
  have huv_eq : (sys.u ^ sys.totalEnergy p *
      sys.v ^ (N * sys.Emax - sys.totalEnergy p)) ^ Z =
      prodPowFin k sys.weight sys.weight ^ N := by
    rw [hw_eq, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_mul, ← Nat.pow_mul]
    have h1 : sys.totalEnergy p * Z = sys.totalEnergy sys.weight * N := by
      rw [Nat.mul_comm (sys.totalEnergy p) Z, Nat.mul_comm (sys.totalEnergy sys.weight) N]
      exact hmean
    have h2 : (N * sys.Emax - sys.totalEnergy p) * Z =
        (Z * sys.Emax - sys.totalEnergy sys.weight) * N := by
      rw [Nat.sub_mul, Nat.sub_mul]
      have hprod : N * sys.Emax * Z = Z * sys.Emax * N := by
        calc N * sys.Emax * Z = (N * Z) * sys.Emax := by
                rw [Nat.mul_assoc, Nat.mul_comm sys.Emax Z, ← Nat.mul_assoc]
          _ = (Z * N) * sys.Emax := by rw [Nat.mul_comm N Z]
          _ = Z * sys.Emax * N := by
                rw [Nat.mul_assoc, Nat.mul_comm N sys.Emax, ← Nat.mul_assoc]
      rw [hprod, h1]
    rw [h1, h2]
  rw [Nat.mul_pow (N ^ N), Nat.mul_pow (Z ^ N), ← Nat.pow_mul, ← Nat.pow_mul, huv_eq] at hp_pow
  exact hp_pow

/-- **Jaynes Maximum Entropy Principle (Equal-Mass Clean Form):**
    If `p*` is a canonical Boltzmann distribution of total mass `N` (`∀ i, Z * p* i = N * w i`)
    and `p` is ANY competing distribution of the same mass `N` and same total energy
    `E(p) = E(p*)`, then `∏ (p*_i)^(p*_i) ≤ ∏ p_i^(p_i)` (strictly `<` whenever `p ≠ p*`). -/
theorem boltzmann_max_entropy_fixed_energy_equal_mass {k : Nat}
    (sys : CanonicalSystem k) (p pStar : Fin k → Nat)
    (hmass : sumFinNat k p = sumFinNat k pStar)
    (hboltz : ∀ i, sys.partitionZ * pStar i = sumFinNat k pStar * sys.weight i)
    (henergy : sys.totalEnergy p = sys.totalEnergy pStar) :
    prodPowFin k pStar pStar ≤ prodPowFin k p p ∧
    ((∃ i, p i ≠ pStar i) → prodPowFin k pStar pStar < prodPowFin k p p) := by
  let N := sumFinNat k p
  have hZpos : 0 < sys.partitionZ := sys.partitionZ_pos
  have hZNpos : 0 < sys.partitionZ ^ N := nat_pow_pos hZpos N
  have hpStar_eq : N ^ N * (sys.u ^ sys.totalEnergy pStar *
      sys.v ^ (N * sys.Emax - sys.totalEnergy pStar)) =
      sys.partitionZ ^ N * prodPowFin k pStar pStar := by
    have h1 := (gibbs_scaled_eq_iff pStar sys.weight hZpos (fun i _ => sys.weight_pos i)).mpr hboltz
    rw [sys.prodPowFin_weight pStar] at h1
    change sumFinNat k pStar ^ sumFinNat k pStar *
        (sys.u ^ sys.totalEnergy pStar * sys.v ^ (sumFinNat k pStar * sys.Emax - sys.totalEnergy pStar)) =
      sys.partitionZ ^ sumFinNat k pStar * prodPowFin k pStar pStar at h1
    simpa only [N, hmass] using h1
  constructor
  · have hle := boltzmann_helmholtz_cleared_weak sys p
    change N ^ N * (sys.u ^ sys.totalEnergy p * sys.v ^ (N * sys.Emax - sys.totalEnergy p)) ≤
      sys.partitionZ ^ N * prodPowFin k p p at hle
    rw [henergy, hpStar_eq] at hle
    exact nat_le_of_mul_le_mul_left hZNpos hle
  · intro ⟨i, hi⟩
    have hneq : sys.partitionZ * p i ≠ sumFinNat k p * sys.weight i := by
      intro heq
      rw [hmass, ← hboltz i] at heq
      exact hi (Nat.eq_of_mul_eq_mul_left hZpos heq)
    have hlt := boltzmann_helmholtz_cleared_strict sys p ⟨i, hneq⟩
    change N ^ N * (sys.u ^ sys.totalEnergy p * sys.v ^ (N * sys.Emax - sys.totalEnergy p)) <
      sys.partitionZ ^ N * prodPowFin k p p at hlt
    rw [henergy, hpStar_eq] at hlt
    exact nat_lt_of_mul_lt_mul_left hlt

/-! ## Section 7: Exact Integer Subadditivity, Positivity of Mutual Information `I(X;Y) ≥ 0`, and Conditional Entropy `H(Y|X) ≥ 0` -/

/-- Row marginal `r_i = ∑_j p_{ij}`. -/
def rowSum (m n : Nat) (p : Fin m → Fin n → Nat) (i : Fin m) : Nat :=
  sumFinNat n (fun j => p i j)

/-- Column marginal `c_j = ∑_i p_{ij}`. -/
def colSum (m n : Nat) (p : Fin m → Fin n → Nat) (j : Fin n) : Nat :=
  sumFinNat m (fun i => p i j)

/-- Total mass of a finite 2D joint table `N = ∑_i ∑_j p_{ij}`. -/
def sumFin2 (m n : Nat) (p : Fin m → Fin n → Nat) : Nat :=
  sumFinNat m (fun i => sumFinNat n (fun j => p i j))

/-- Double weighted power product `∏_i ∏_j (base i j) ^ (exp i j)`. -/
def prodPowFin2 (m n : Nat) (base exp : Fin m → Fin n → Nat) : Nat :=
  prodFinNat m (fun i => prodFinNat n (fun j => base i j ^ exp i j))

theorem sumFin2_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumFinNat m (fun i => sumFinNat n (fun j => f i j)) =
      sumFinNat n (fun j => sumFinNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinNat]
    rw [sumFinNat_const, Nat.mul_zero]
  | succ k ih =>
    simp only [sumFinNat]
    rw [ih (fun i j => f i.castSucc j), ← sumFinNat_add]

theorem prodFin2_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    prodFinNat m (fun i => prodFinNat n (fun j => f i j)) =
      prodFinNat n (fun j => prodFinNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [prodFinNat]
    rw [prodFinNat_const_one]
  | succ k ih =>
    simp only [prodFinNat]
    rw [ih (fun i j => f i.castSucc j), ← prodFinNat_mul]

theorem sumFinNat_rowSum (m n : Nat) (p : Fin m → Fin n → Nat) :
    sumFinNat m (rowSum m n p) = sumFin2 m n p := rfl

theorem sumFinNat_colSum (m n : Nat) (p : Fin m → Fin n → Nat) :
    sumFinNat n (colSum m n p) = sumFin2 m n p :=
  (sumFin2_swap m n p).symm

theorem sumFin2_outer_mul (m n : Nat) (r : Fin m → Nat) (c : Fin n → Nat) :
    sumFin2 m n (fun i j => r i * c j) = sumFinNat m r * sumFinNat n c := by
  unfold sumFin2
  rw [sumFinNat_congr (fun i => sumFinNat_mul_left n (r i) c), sumFinNat_mul_right]

/-- Exact marginal-factorization identity:
    `∏_{i,j} (r_i * c_j) ^ (p_{ij}) = (∏_i r_i ^ r_i) * (∏_j c_j ^ c_j)`. -/
theorem prodPowFin2_marginal_product (m n : Nat) (p : Fin m → Fin n → Nat) :
    prodPowFin2 m n (fun i j => rowSum m n p i * colSum m n p j) p =
      prodPowFin m (rowSum m n p) (rowSum m n p) *
        prodPowFin n (colSum m n p) (colSum m n p) := by
  unfold prodPowFin2 prodPowFin
  have hinner : ∀ i : Fin m,
      prodFinNat n (fun j => (rowSum m n p i * colSum m n p j) ^ p i j) =
        rowSum m n p i ^ rowSum m n p i * prodFinNat n (fun j => colSum m n p j ^ p i j) := by
    intro i
    rw [prodFinNat_congr (fun j => Nat.mul_pow (rowSum m n p i) (colSum m n p j) (p i j)),
      prodFinNat_mul, ← pow_sumFinNat]
    rfl
  rw [prodFinNat_congr hinner, prodFinNat_mul, prodFin2_swap]
  congr 1
  apply prodFinNat_congr
  intro j
  rw [← pow_sumFinNat]
  rfl

/-- Flatten a 2D pair of tables `p, q : Fin m → Fin n → Nat` into a `List (Nat × Nat)`. -/
def tablePairList : (m n : Nat) → (Fin m → Fin n → Nat) → (Fin m → Fin n → Nat) → List (Nat × Nat)
  | 0, _, _, _ => []
  | m + 1, n, p, q =>
      finPairList n (p ⟨m, Nat.lt_succ_self m⟩) (q ⟨m, Nat.lt_succ_self m⟩) ++
        tablePairList m n (fun i => p i.castSucc) (fun i => q i.castSucc)

theorem pairSumP_append (L1 L2 : List (Nat × Nat)) :
    pairSumP (L1 ++ L2) = pairSumP L1 + pairSumP L2 := by
  induction L1 with
  | nil => simp [pairSumP]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [List.cons_append, pairSumP, ih]; omega

theorem pairSumQ_append (L1 L2 : List (Nat × Nat)) :
    pairSumQ (L1 ++ L2) = pairSumQ L1 + pairSumQ L2 := by
  induction L1 with
  | nil => simp [pairSumQ]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [List.cons_append, pairSumQ, ih]; omega

theorem pairProdQP_append (L1 L2 : List (Nat × Nat)) :
    pairProdQP (L1 ++ L2) = pairProdQP L1 * pairProdQP L2 := by
  induction L1 with
  | nil => simp [pairProdQP]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [List.cons_append, pairProdQP, ih, Nat.mul_assoc]

theorem pairProdPP_append (L1 L2 : List (Nat × Nat)) :
    pairProdPP (L1 ++ L2) = pairProdPP L1 * pairProdPP L2 := by
  induction L1 with
  | nil => simp [pairProdPP]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [List.cons_append, pairProdPP, ih, Nat.mul_assoc]

theorem pairSumP_tablePairList (m n : Nat) (p q : Fin m → Fin n → Nat) :
    pairSumP (tablePairList m n p q) = sumFin2 m n p := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [tablePairList, sumFin2, sumFinNat, pairSumP_append, pairSumP_finPairList, ih]
    exact Nat.add_comm _ _

theorem pairSumQ_tablePairList (m n : Nat) (p q : Fin m → Fin n → Nat) :
    pairSumQ (tablePairList m n p q) = sumFin2 m n q := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [tablePairList, sumFin2, sumFinNat, pairSumQ_append, pairSumQ_finPairList, ih]
    exact Nat.add_comm _ _

theorem pairProdQP_tablePairList (m n : Nat) (p q : Fin m → Fin n → Nat) :
    pairProdQP (tablePairList m n p q) = prodPowFin2 m n q p := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [tablePairList, prodPowFin2, prodFinNat, pairProdQP_append,
      pairProdQP_finPairList, prodPowFin, ih, Nat.mul_comm]

theorem pairProdPP_tablePairList (m n : Nat) (p q : Fin m → Fin n → Nat) :
    pairProdPP (tablePairList m n p q) = prodPowFin2 m n p p := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [tablePairList, prodPowFin2, prodFinNat, pairProdPP_append,
      pairProdPP_finPairList, prodPowFin, ih, Nat.mul_comm]

theorem mem_tablePairList_iff {m n : Nat} {p q : Fin m → Fin n → Nat} {pq : Nat × Nat} :
    pq ∈ tablePairList m n p q ↔ ∃ (i : Fin m) (j : Fin n), pq = (p i j, q i j) := by
  induction m with
  | zero =>
    constructor
    · intro h; cases h
    · intro ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    simp only [tablePairList, List.mem_append, mem_finPairList_iff]
    constructor
    · intro h
      rcases h with ⟨j, rfl⟩ | hright
      · exact ⟨⟨k, Nat.lt_succ_self k⟩, j, rfl⟩
      · rcases ih.mp hright with ⟨i, j, rfl⟩
        exact ⟨i.castSucc, j, rfl⟩
    · intro ⟨i, j, hEq⟩
      by_cases hlast : i.val = k
      · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
        subst hi; left; exact ⟨j, hEq⟩
      · have hlt : i.val < k := by have := i.isLt; omega
        have hcast : (⟨i.val, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
        right
        exact ih.mpr ⟨⟨i.val, hlt⟩, j, by rw [hcast]; exact hEq⟩

theorem table_all_zero_of_sum_zero {m n : Nat} {p : Fin m → Fin n → Nat}
    (h : sumFin2 m n p = 0) (i : Fin m) (j : Fin n) : p i j = 0 := by
  have hle1 : p i j ≤ rowSum m n p i := le_sumFinNat (fun j' => p i j') j
  have hle2 : rowSum m n p i ≤ sumFin2 m n p := le_sumFinNat (rowSum m n p) i
  omega

/-- **Exact Integer Positivity of Mutual Information (Weak Form — `I(X;Y) ≥ 0`):**
    For EVERY finite `m × n` nonnegative integer joint table `p` with marginals `r, c` and
    total mass `N`: `∏_{i,j} (r_i * c_j) ^ (p_{ij}) ≤ N ^ N * ∏_{i,j} (p_{ij}) ^ (p_{ij})`. -/
theorem mutual_information_nonneg (m n : Nat) (p : Fin m → Fin n → Nat) :
    let r := rowSum m n p
    let c := colSum m n p
    let N := sumFin2 m n p
    prodPowFin2 m n (fun i j => r i * c j) p ≤ N ^ N * prodPowFin2 m n p p := by
  intro r c N
  let q : Fin m → Fin n → Nat := fun i j => r i * c j
  by_cases hNz : N = 0
  · have hL : prodPowFin2 m n q p = 1 := by
      rw [← pairProdQP_tablePairList]
      exact pairProdQP_eq_one_of_sumP_zero (by rw [pairSumP_tablePairList]; exact hNz)
    have hR : prodPowFin2 m n p p = 1 := by
      rw [← pairProdPP_tablePairList m n p q]
      exact pairProdPP_eq_one_of_sumP_zero (by rw [pairSumP_tablePairList]; exact hNz)
    rw [hL, hR, hNz]
    decide
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hNz
    have hZeq : sumFin2 m n q = N * N := by
      change sumFin2 m n (fun i j => r i * c j) = N * N
      rw [sumFin2_outer_mul, sumFinNat_rowSum, sumFinNat_colSum]
    have hZpos : 0 < sumFin2 m n q := by rw [hZeq]; exact Nat.mul_pos hNpos hNpos
    have hgibbs := list_gibbs_scaled_weak (tablePairList m n p q)
      (by rw [pairSumQ_tablePairList]; exact hZpos)
    rw [pairSumP_tablePairList, pairSumQ_tablePairList,
      pairProdQP_tablePairList, pairProdPP_tablePairList] at hgibbs
    change N ^ N * prodPowFin2 m n q p ≤ (sumFin2 m n q) ^ N * prodPowFin2 m n p p at hgibbs
    rw [hZeq, Nat.mul_pow, Nat.mul_assoc] at hgibbs
    exact nat_le_of_mul_le_mul_left (nat_pow_pos hNpos N) hgibbs

/-- **Exact Integer Strict Positivity of Mutual Information (`I(X;Y) > 0` for Non-Independent Tables):**
    Whenever `∃ i j, N * p_{ij} ≠ r_i * c_j`,
    `∏_{i,j} (r_i * c_j) ^ (p_{ij}) < N ^ N * ∏_{i,j} (p_{ij}) ^ (p_{ij})` strictly. -/
theorem mutual_information_pos_strict (m n : Nat) (p : Fin m → Fin n → Nat)
    (hdep : ∃ (i : Fin m) (j : Fin n),
      sumFin2 m n p * p i j ≠ rowSum m n p i * colSum m n p j) :
    let r := rowSum m n p
    let c := colSum m n p
    let N := sumFin2 m n p
    prodPowFin2 m n (fun i j => r i * c j) p < N ^ N * prodPowFin2 m n p p := by
  intro r c N
  let q : Fin m → Fin n → Nat := fun i j => r i * c j
  have hNpos : 0 < N := by
    by_cases hNz : N = 0
    · exfalso
      rcases hdep with ⟨i, j, hneq⟩
      have hpz : p i j = 0 := table_all_zero_of_sum_zero hNz i j
      have hrz : rowSum m n p i = 0 := by
        have hle := le_sumFinNat (rowSum m n p) i
        change sumFin2 m n p = 0 at hNz
        change rowSum m n p i ≤ sumFin2 m n p at hle
        omega
      change sumFin2 m n p = 0 at hNz
      rw [hNz, hpz, hrz] at hneq; simp at hneq
    · exact Nat.pos_of_ne_zero hNz
  have hZeq : sumFin2 m n q = N * N := by
    change sumFin2 m n (fun i j => r i * c j) = N * N
    rw [sumFin2_outer_mul, sumFinNat_rowSum, sumFinNat_colSum]
  have hZpos : 0 < sumFin2 m n q := by rw [hZeq]; exact Nat.mul_pos hNpos hNpos
  have habs : ∀ pq ∈ tablePairList m n p q, 0 < pq.1 → 0 < pq.2 := by
    intro pq hmem hp
    rcases mem_tablePairList_iff.mp hmem with ⟨i, j, rfl⟩
    have hr : 0 < r i := Nat.lt_of_lt_of_le hp (le_sumFinNat (fun j' => p i j') j)
    have hc : 0 < c j := Nat.lt_of_lt_of_le hp (le_sumFinNat (fun i' => p i' j) i)
    exact Nat.mul_pos hr hc
  have hneL : ∃ pq ∈ tablePairList m n p q,
      pairSumQ (tablePairList m n p q) * pq.1 ≠ pairSumP (tablePairList m n p q) * pq.2 := by
    rcases hdep with ⟨i, j, hneq⟩
    refine ⟨(p i j, q i j), mem_tablePairList_iff.mpr ⟨i, j, rfl⟩, ?_⟩
    rw [pairSumP_tablePairList, pairSumQ_tablePairList]
    change sumFin2 m n q * p i j ≠ N * (r i * c j)
    rw [hZeq, Nat.mul_assoc]
    intro heq
    exact hneq (Nat.eq_of_mul_eq_mul_left hNpos heq)
  have hgibbs := list_gibbs_scaled_strict (tablePairList m n p q) habs hneL
  rw [pairSumP_tablePairList, pairSumQ_tablePairList,
    pairProdQP_tablePairList, pairProdPP_tablePairList] at hgibbs
  change N ^ N * prodPowFin2 m n q p < (sumFin2 m n q) ^ N * prodPowFin2 m n p p at hgibbs
  rw [hZeq, Nat.mul_pow, Nat.mul_assoc] at hgibbs
  exact nat_lt_of_mul_lt_mul_left hgibbs

/-- **Exact Characterization of Zero Mutual Information (`I(X;Y) = 0 ↔ Exact Independence`):** -/
theorem mutual_information_eq_iff_independent (m n : Nat) (p : Fin m → Fin n → Nat) :
    let r := rowSum m n p
    let c := colSum m n p
    let N := sumFin2 m n p
    prodPowFin2 m n (fun i j => r i * c j) p = N ^ N * prodPowFin2 m n p p ↔
      ∀ (i : Fin m) (j : Fin n), N * p i j = r i * c j := by
  intro r c N
  constructor
  · intro heq i j
    by_cases h : N * p i j = r i * c j
    · exact h
    · exfalso
      have hlt := mutual_information_pos_strict m n p ⟨i, j, h⟩
      dsimp only [r, c, N] at heq
      omega
  · intro hind
    by_cases hNz : N = 0
    · let q : Fin m → Fin n → Nat := fun i j => r i * c j
      have hL : prodPowFin2 m n q p = 1 := by
        rw [← pairProdQP_tablePairList]
        exact pairProdQP_eq_one_of_sumP_zero (by rw [pairSumP_tablePairList]; exact hNz)
      have hR : prodPowFin2 m n p p = 1 := by
        rw [← pairProdPP_tablePairList m n p q]
        exact pairProdPP_eq_one_of_sumP_zero (by rw [pairSumP_tablePairList]; exact hNz)
      rw [hL, hR, hNz]
    · have hpow : prodPowFin2 m n (fun i j => r i * c j) p =
          prodPowFin2 m n (fun i j => N * p i j) p := by
        unfold prodPowFin2
        apply prodFinNat_congr; intro i
        apply prodFinNat_congr; intro j
        dsimp only
        rw [hind i j]
      rw [hpow]
      unfold prodPowFin2
      have hinner : ∀ i : Fin m,
          prodFinNat n (fun j => (N * p i j) ^ p i j) =
            N ^ rowSum m n p i * prodFinNat n (fun j => p i j ^ p i j) := by
        intro i
        rw [prodFinNat_congr (fun j => Nat.mul_pow N (p i j) (p i j)),
          prodFinNat_mul, ← pow_sumFinNat]
        rfl
      rw [prodFinNat_congr hinner, prodFinNat_mul, ← pow_sumFinNat]
      rfl

/-- **Exact Multiplicative Subadditivity of Entropy (`H(X, Y) ≤ H(X) + H(Y)`):**
    `(∏_i r_i ^ r_i) * (∏_j c_j ^ c_j) ≤ N ^ N * ∏_{i,j} (p_{ij}) ^ (p_{ij})`. -/
theorem entropy_subadditivity_weak (m n : Nat) (p : Fin m → Fin n → Nat) :
    let r := rowSum m n p
    let c := colSum m n p
    let N := sumFin2 m n p
    prodPowFin m r r * prodPowFin n c c ≤ N ^ N * prodPowFin2 m n p p := by
  intro r c N
  dsimp only [r, c, N]
  rw [← prodPowFin2_marginal_product]
  exact mutual_information_nonneg m n p

/-- **Strict Multiplicative Subadditivity (`H(X, Y) < H(X) + H(Y)` for Correlated Variables):** -/
theorem entropy_subadditivity_strict (m n : Nat) (p : Fin m → Fin n → Nat)
    (hdep : ∃ (i : Fin m) (j : Fin n),
      sumFin2 m n p * p i j ≠ rowSum m n p i * colSum m n p j) :
    let r := rowSum m n p
    let c := colSum m n p
    let N := sumFin2 m n p
    prodPowFin m r r * prodPowFin n c c < N ^ N * prodPowFin2 m n p p := by
  intro r c N
  dsimp only [r, c, N]
  rw [← prodPowFin2_marginal_product]
  exact mutual_information_pos_strict m n p hdep

/-- **Exact Subadditivity Equality Characterization (`H(X, Y) = H(X) + H(Y) ↔ Independence`):** -/
theorem entropy_subadditivity_eq_iff_independent (m n : Nat) (p : Fin m → Fin n → Nat) :
    let r := rowSum m n p
    let c := colSum m n p
    let N := sumFin2 m n p
    prodPowFin m r r * prodPowFin n c c = N ^ N * prodPowFin2 m n p p ↔
      ∀ (i : Fin m) (j : Fin n), N * p i j = r i * c j := by
  intro r c N
  dsimp only [r, c, N]
  rw [← prodPowFin2_marginal_product]
  exact mutual_information_eq_iff_independent m n p

/-- **Exact Nonnegativity of Multiplicative Conditional Entropy (`H(Y | X) ≥ 0`):**
    `∏_{i,j} (p_{ij}) ^ (p_{ij}) ≤ ∏_i r_i ^ r_i`. -/
theorem conditional_entropy_nonneg (m n : Nat) (p : Fin m → Fin n → Nat) :
    prodPowFin2 m n p p ≤ prodPowFin m (rowSum m n p) (rowSum m n p) := by
  unfold prodPowFin2 prodPowFin
  apply prodFinNat_le_prodFinNat
  intro i
  exact entropy_lower_bound_weak (fun j => p i j)

/-! ## Section 8: Concrete Non-Vacuity Numerical Witnesses (Kernel-Verified by `decide`) -/

/-- Witness 1a: Interior ternary Gibbs inequality `p = (5, 3, 2)` vs `q = (4, 4, 2)`:
    `4^5 * 4^3 * 2^2 = 262,144 < 337,500 = 5^5 * 3^3 * 2^2`. -/
theorem witness_gibbs_ternary_interior :
    let p : Fin 3 → Nat := fun i => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2
    let q : Fin 3 → Nat := fun i => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 2
    sumFinNat 3 p = 10 ∧ sumFinNat 3 q = 10 ∧
    prodPowFin 3 q p = 262144 ∧ prodPowFin 3 p p = 337500 ∧
    prodPowFin 3 q p < prodPowFin 3 p p := by
  decide

/-- Witness 1b: Boundary (zero-support) ternary Gibbs inequality `p = (2, 0, 2)` vs `q = (1, 2, 1)`:
    `1^2 * 2^0 * 1^2 = 1 < 16 = 2^2 * 0^0 * 2^2`. -/
theorem witness_gibbs_boundary_zero_support :
    let p : Fin 3 → Nat := fun i => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2
    let q : Fin 3 → Nat := fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
    sumFinNat 3 p = 4 ∧ sumFinNat 3 q = 4 ∧
    prodPowFin 3 q p = 1 ∧ prodPowFin 3 p p = 16 ∧
    prodPowFin 3 q p < prodPowFin 3 p p := by
  decide

/-- Witness 2: Maximum Entropy Sandwich for `k = 3`, `N = 6`:
    - Uniform `(2, 2, 2)`: exact maximum entropy `6^6 = 46,656 = 3^6 * 64`.
    - Non-uniform `(3, 2, 1)`: strictly sub-maximal `46,656 < 78,732 = 3^6 * 108`.
    - Deterministic `(6, 0, 0)`: exact zero entropy `∏ p_i^p_i = 46,656 = 6^6`. -/
theorem witness_max_entropy_three_regimes :
    let pUnif : Fin 3 → Nat := fun _ => 2
    let pSkew : Fin 3 → Nat := fun i => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
    let pDet  : Fin 3 → Nat := fun i => match i with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
    sumFinNat 3 pUnif ^ sumFinNat 3 pUnif = 46656 ∧
    3 ^ sumFinNat 3 pUnif * prodPowFin 3 pUnif pUnif = 46656 ∧
    3 ^ sumFinNat 3 pSkew * prodPowFin 3 pSkew pSkew = 78732 ∧
    sumFinNat 3 pSkew ^ sumFinNat 3 pSkew < 3 ^ sumFinNat 3 pSkew * prodPowFin 3 pSkew pSkew ∧
    prodPowFin 3 pDet pDet = sumFinNat 3 pDet ^ sumFinNat 3 pDet := by
  decide

/-- Concrete 3-level canonical physical system with energies `E = (0, 1, 2)` and rational
    Boltzmann decay factor `r = u / v = 1 / 2` (exact counterpart of `β = ln 2`), yielding
    Boltzmann weights `w = (4, 2, 1)` and exact partition function `Z = 7`. -/
def threeLevelBoltzmannSystem : CanonicalSystem 3 where
  k_pos := by decide
  E := fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
  Emax := 2
  E_le_Emax := by
    intro i; rcases i with ⟨v, _⟩
    match v with
    | 0 => exact Nat.zero_le 2
    | 1 => exact Nat.le_succ 1
    | 2 => exact Nat.le_refl 2
  u := 1
  v := 2
  u_pos := by decide
  v_pos := by decide

/-- Witness 3a: Exact canonical Boltzmann equilibrium (`w = (4, 2, 1)`, `Z = 7`, `E(w) = 4`)
    attains exact Helmholtz free-energy minimum, whereas same-mass same-energy competitor
    `p_comp = (5, 0, 2)` (`N = 7`, `E(p_comp) = 4`) has strictly higher Helmholtz free energy
    and strictly lower entropy (`1,024 < 12,500`). -/
theorem witness_boltzmann_helmholtz_and_jaynes_maxent :
    let sys := threeLevelBoltzmannSystem
    let w := sys.weight
    let pComp : Fin 3 → Nat := fun i => match i with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2
    sys.partitionZ = 7 ∧
    sys.totalEnergy w = 4 ∧
    sys.totalEnergy pComp = 4 ∧
    sumFinNat 3 pComp = 7 ∧
    sys.eqFreeEnergyNum 7 * sys.helmholtzDen w =
      sys.helmholtzNum w * sys.eqFreeEnergyDen 7 ∧
    sys.eqFreeEnergyNum 7 * sys.helmholtzDen pComp <
      sys.helmholtzNum pComp * sys.eqFreeEnergyDen 7 ∧
    prodPowFin 3 w w = 1024 ∧
    prodPowFin 3 pComp pComp = 12500 ∧
    prodPowFin 3 w w < prodPowFin 3 pComp pComp := by
  decide

/-- Witness 3b: Strictly positive same-mean-energy competitor `pPos = (9, 2, 3)` (`N = 14`,
    `E(pPos) = 8`, mean energy `8 / 14 = 4 / 7`) vs doubled canonical state `2w = (8, 4, 2)`:
    `∏ (2w)_i^(2w)_i = 17,179,869,184 < 41,841,412,812 = ∏ pPos_i^pPos_i`. -/
theorem witness_boltzmann_positive_competitor_maxent :
    let sys := threeLevelBoltzmannSystem
    let pEq2 : Fin 3 → Nat := fun i => match i with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 2
    let pPos : Fin 3 → Nat := fun i => match i with | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3
    sumFinNat 3 pEq2 = 14 ∧
    sumFinNat 3 pPos = 14 ∧
    sys.totalEnergy pEq2 = 8 ∧
    sys.totalEnergy pPos = 8 ∧
    prodPowFin 3 pEq2 pEq2 = 17179869184 ∧
    prodPowFin 3 pPos pPos = 41841412812 ∧
    prodPowFin 3 pEq2 pEq2 < prodPowFin 3 pPos pPos := by
  decide

/-- Witness 4: Exact Subadditivity & Mutual Information across all three `2 × 2` regimes:
    - Independent `[[2, 4], [1, 2]]` (`N = 9`): exact equality (`I(X;Y) = 0`).
    - Correlated interior `[[3, 1], [1, 3]]` (`N = 8`): `4,294,967,296 < 12,230,590,464`.
    - Perfectly correlated diagonal `[[2, 0], [0, 2]]` (`N = 4`): `256 < 4,096`
      (exact ratio `4096 / 256 = 16 = 2 ^ 4`, corresponding to `I(X;Y) = 1` bit). -/
theorem witness_mutual_information_three_regimes :
    let pInd : Fin 2 → Fin 2 → Nat := fun i j =>
      match i, j with | ⟨0, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨1, _⟩ => 4
                      | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 2
    let pCor : Fin 2 → Fin 2 → Nat := fun i j =>
      match i, j with | ⟨0, _⟩, ⟨0, _⟩ => 3 | ⟨0, _⟩, ⟨1, _⟩ => 1
                      | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 3
    let pDiag : Fin 2 → Fin 2 → Nat := fun i j =>
      match i, j with | ⟨0, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨1, _⟩ => 0
                      | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 2
    prodPowFin 2 (rowSum 2 2 pInd) (rowSum 2 2 pInd) *
        prodPowFin 2 (colSum 2 2 pInd) (colSum 2 2 pInd) =
      sumFin2 2 2 pInd ^ sumFin2 2 2 pInd * prodPowFin2 2 2 pInd pInd ∧
    prodPowFin 2 (rowSum 2 2 pCor) (rowSum 2 2 pCor) *
        prodPowFin 2 (colSum 2 2 pCor) (colSum 2 2 pCor) = 4294967296 ∧
    sumFin2 2 2 pCor ^ sumFin2 2 2 pCor * prodPowFin2 2 2 pCor pCor = 12230590464 ∧
    prodPowFin 2 (rowSum 2 2 pDiag) (rowSum 2 2 pDiag) *
        prodPowFin 2 (colSum 2 2 pDiag) (colSum 2 2 pDiag) = 256 ∧
    sumFin2 2 2 pDiag ^ sumFin2 2 2 pDiag * prodPowFin2 2 2 pDiag pDiag = 4096 := by
  decide

/-- **Synthesis Theorem (`thermo_pillar1_gibbs_boltzmann_synthesis`):**
    Bundles four exact integer equilibrium statistical mechanics laws
    for an arbitrary finite canonical system `sys : CanonicalSystem k`, arbitrary
    nonnegative distribution `p : Fin k → Nat`, and arbitrary `m × n` joint table `t`:
    (1) Exact multiplicative entropy sandwich `0 ≤ H(p/N) ≤ ln k`;
    (2) Variational Helmholtz free-energy global minimum & uniqueness at canonical Boltzmann `w`;
    (3) Jaynes maximum entropy under fixed mean energy `Z * E(p) = N * E(w)`;
    (4) Exact subadditivity / mutual information nonnegativity `I(X;Y) ≥ 0` with equality iff
        exact statistical independence `N * t_{ij} = r_i * c_j`. -/
theorem thermo_pillar1_gibbs_boltzmann_synthesis
    {k m n : Nat} (sys : CanonicalSystem k) (p : Fin k → Nat) (t : Fin m → Fin n → Nat) :
    let N := sumFinNat k p
    let Z := sys.partitionZ
    (prodPowFin k p p ≤ N ^ N ∧ N ^ N ≤ k ^ N * prodPowFin k p p) ∧
    (sys.eqFreeEnergyNum N * sys.helmholtzDen p ≤
      sys.helmholtzNum p * sys.eqFreeEnergyDen N) ∧
    (sys.eqFreeEnergyNum N * sys.helmholtzDen p =
      sys.helmholtzNum p * sys.eqFreeEnergyDen N ↔
      ∀ i, Z * p i = N * sys.weight i) ∧
    (Z * sys.totalEnergy p = N * sys.totalEnergy sys.weight →
      N ^ (N * Z) * prodPowFin k sys.weight sys.weight ^ N ≤
        Z ^ (N * Z) * prodPowFin k p p ^ Z) ∧
    (prodPowFin m (rowSum m n t) (rowSum m n t) *
        prodPowFin n (colSum m n t) (colSum m n t) ≤
      sumFin2 m n t ^ sumFin2 m n t * prodPowFin2 m n t t) ∧
    (prodPowFin m (rowSum m n t) (rowSum m n t) *
        prodPowFin n (colSum m n t) (colSum m n t) =
      sumFin2 m n t ^ sumFin2 m n t * prodPowFin2 m n t t ↔
      ∀ (i : Fin m) (j : Fin n),
        sumFin2 m n t * t i j = rowSum m n t i * colSum m n t j) :=
  ⟨multiplicative_entropy_sandwich sys.k_pos p,
   helmholtz_free_energy_min_weak sys p,
   helmholtz_free_energy_min_eq_iff sys p,
   fun hmean => boltzmann_max_entropy_fixed_mean_energy_general sys p hmean,
   entropy_subadditivity_weak m n t,
   entropy_subadditivity_eq_iff_independent m n t⟩

end DiscreteMath.Thermo.GibbsBoltzmann
