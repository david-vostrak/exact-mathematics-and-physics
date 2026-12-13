-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  Theory4/MobiusComplement.lean
  Universal Infinite-Family Obstruction Theorem for M_m = K_{m,m} \ C_{2m}:
    For EVERY integer m >= 5, M_m admits ZERO Cauchy-Schwarz reflection cuts!
  Also proves exact automorphism cycle-rigidity (|Fix(tau)| <= 2) and connectivity.
  100% Choice-Free Lean 4 (zero Mathlib, zero Classical.choice, zero sorry).
-/
import Theory4.Basic

namespace Theory4

/-- Cycle adjacency on `Fin (2 * m)`: `u` and `v` differ by ±1 modulo `2 * m`. -/
def cycleAdj (m : Nat) (u v : Fin (2 * m)) : Prop :=
  (u.val + 1) % (2 * m) = v.val ∨ (v.val + 1) % (2 * m) = u.val

theorem cycleAdj_symm {m : Nat} {u v : Fin (2 * m)} (h : cycleAdj m u v) : cycleAdj m v u := by
  cases h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

/-- Adjacency of `M_m = K_{m,m} \ C_{2m}` on `Fin (2 * m)`:
    opposite parity and not adjacent in the missing 2m-cycle `C_{2m}`. -/
def Mm (m : Nat) : Graph (Fin (2 * m)) where
  adj u v := u.val % 2 ≠ v.val % 2 ∧ ¬ cycleAdj m u v
  symm := fun ⟨hp, hc⟩ => ⟨Ne.symm hp, fun h => hc (cycleAdj_symm h)⟩
  loopless := fun _ ⟨hp, _⟩ => hp rfl

/-- Modular shift on `Fin (2 * m)` for `m ≥ 1`. -/
def shiftFin {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) (k : Nat) : Fin (2 * m) :=
  ⟨(x.val + k) % (2 * m), Nat.mod_lt _ (by omega)⟩

/-! ### Elementary Modular Arithmetic Helpers (100% Linear & Choice-Free) -/

private theorem mod_two_mul_mod_two (n m : Nat) : (n % (2 * m)) % 2 = n % 2 := by
  have hdiv := Nat.div_add_mod n (2 * m)
  have hassoc : 2 * m * (n / (2 * m)) = 2 * (m * (n / (2 * m))) := Nat.mul_assoc 2 m _
  omega

private theorem mod_add_lt_cases {N x : Nat} (_hN : 0 < N) (hx : x < 2 * N) :
    (x < N ∧ x % N = x) ∨ (N ≤ x ∧ x % N = x - N) := by
  by_cases h : x < N
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · right
    refine ⟨by omega, ?_⟩
    have hsub : x = (x - N) + N := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem add_mod_cancel {N a b c : Nat} (hb : b < N) (hc : c < N)
    (h : (a + b) % N = (a + c) % N) : b = c := by
  have hN : 0 < N := by omega
  rw [Nat.add_mod a b N, Nat.add_mod a c N] at h
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] at h
  have ha : a % N < N := Nat.mod_lt a hN
  cases mod_add_lt_cases hN (x := a % N + b) (by omega) with
  | inl h1 =>
    cases mod_add_lt_cases hN (x := a % N + c) (by omega) with
    | inl h2 => omega
    | inr h2 => omega
  | inr h1 =>
    cases mod_add_lt_cases hN (x := a % N + c) (by omega) with
    | inl h2 => omega
    | inr h2 => omega

private theorem add_mod_diff_cancel {N u v : Nat} (hu : u < N) (hv : v < N) :
    (u + (v + N - u) % N) % N = v := by
  have hN : 0 < N := by omega
  rw [Nat.add_mod_mod]
  have h1 : u + (v + N - u) = v + N := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

private theorem shiftFin_add {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) (a b : Nat) :
    shiftFin hm (shiftFin hm x a) b = shiftFin hm x (a + b) := by
  apply Fin.ext
  simp only [shiftFin]
  rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem shiftFin_zero {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) :
    shiftFin hm x 0 = x := by
  apply Fin.ext
  simp only [shiftFin, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem shiftFin_mod {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) (k : Nat) :
    shiftFin hm x (k % (2 * m)) = shiftFin hm x k := by
  apply Fin.ext
  simp only [shiftFin, Nat.add_mod_mod]

private theorem shiftFin_add_period {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) (k : Nat) :
    shiftFin hm x (k + 2 * m) = shiftFin hm x k := by
  apply Fin.ext
  simp only [shiftFin, ← Nat.add_assoc, Nat.add_mod_right]

/-- Adjacent vertices in `C_{2m}` have opposite parity. -/
theorem cycleAdj_opp_parity {m : Nat} {u v : Fin (2 * m)}
    (h : cycleAdj m u v) : u.val % 2 ≠ v.val % 2 := by
  cases h with
  | inl h1 =>
    rw [← h1, mod_two_mul_mod_two]
    omega
  | inr h2 =>
    rw [← h2, mod_two_mul_mod_two]
    omega

/-- Helper: `shiftFin hm u d` is adjacent to `u` in `M_m` whenever `d` is odd and `3 ≤ d ≤ 2*m - 3`. -/
private theorem Mm_adj_shift {m : Nat} (hm : 4 ≤ m) (u : Fin (2 * m)) (d : Nat)
    (hodd : d % 2 = 1) (hlo : 3 ≤ d) (hhi : d + 3 ≤ 2 * m) :
    (Mm m).adj u (shiftFin (by omega) u d) := by
  constructor
  · simp only [shiftFin, mod_two_mul_mod_two]
    omega
  · intro hc
    simp only [cycleAdj, shiftFin] at hc
    cases hc with
    | inl h1 =>
      have hd := add_mod_cancel (N := 2 * m) (a := u.val) (b := 1) (c := d)
        (by omega) (by omega) h1
      omega
    | inr h2 =>
      rw [Nat.mod_add_mod, Nat.add_assoc] at h2
      have hu0 : (u.val + 0) % (2 * m) = u.val := by
        rw [Nat.add_zero, Nat.mod_eq_of_lt u.isLt]
      have h0 := add_mod_cancel (N := 2 * m) (a := u.val) (b := d + 1) (c := 0)
        (by omega) (by omega) (h2.trans hu0.symm)
      omega

/-- For `m ≥ 4`, `u` connects to `u + 1 (mod 2m)` by a 3-edge walk in `M_m`:
    `u — (u + 3) — (u + 6) — (u + 1)`. -/
theorem Mm_walk_step_one {m : Nat} (hm : 4 ≤ m) (u : Fin (2 * m)) :
    Walk (Mm m) u (shiftFin (by omega) u 1) := by
  have hm0 : 0 < m := by omega
  let v1 := shiftFin hm0 u 3
  let v2 := shiftFin hm0 u 6
  let v3 := shiftFin hm0 u 1
  have h1 : (Mm m).adj u v1 := Mm_adj_shift hm u 3 (by decide) (by omega) (by omega)
  have h2 : (Mm m).adj v1 v2 := by
    have heq : v2 = shiftFin hm0 v1 3 := (shiftFin_add hm0 u 3 3).symm
    rw [heq]
    exact Mm_adj_shift hm v1 3 (by decide) (by omega) (by omega)
  have h3 : (Mm m).adj v2 v3 := by
    have heq : v2 = shiftFin hm0 v3 5 := (shiftFin_add hm0 u 1 5).symm
    rw [heq]
    exact (Mm m).symm (Mm_adj_shift hm v3 5 (by decide) (by omega) (by omega))
  exact Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.nil v3)))

/-- For every `m ≥ 4`, `M_m` is connected. -/
theorem Mm_connected {m : Nat} (hm : 4 ≤ m) (u v : Fin (2 * m)) : Walk (Mm m) u v := by
  have hm0 : 0 < m := by omega
  have hshift : ∀ (k : Nat) (x : Fin (2 * m)), Walk (Mm m) x (shiftFin hm0 x k) := by
    intro k
    induction k with
    | zero =>
      intro x
      rw [shiftFin_zero hm0 x]
      exact Walk.nil x
    | succ k' ih =>
      intro x
      rw [← shiftFin_add hm0 x k' 1]
      exact Walk.trans (ih x) (Mm_walk_step_one hm (shiftFin hm0 x k'))
  let d := (v.val + 2 * m - u.val) % (2 * m)
  have heq : shiftFin hm0 u d = v := by
    apply Fin.ext
    exact add_mod_diff_cancel u.isLt v.isLt
  rw [← heq]
  exact hshift d u

/-- Every automorphism of `M_m` (`m ≥ 4`) preserves the missing cycle `C_{2m}`. -/
theorem Mm_aut_preserves_cycle {m : Nat} (hm : 4 ≤ m) (tau : GraphAut (Mm m))
    {u v : Fin (2 * m)} (hc : cycleAdj m u v) :
    cycleAdj m (tau.toFun u) (tau.toFun v) := by
  let color : Fin (2 * m) → Bool := fun x => x.val % 2 == 1
  have hcol_ne : ∀ {a b : Fin (2 * m)}, a.val % 2 ≠ b.val % 2 → color a ≠ color b := by
    intro a b hp heq
    have ha : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
    have hb : b.val % 2 = 0 ∨ b.val % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hp (ha.trans hb.symm)
    · simp only [color, ha, hb] at heq; exact Bool.noConfusion heq
    · simp only [color, ha, hb] at heq; exact Bool.noConfusion heq
    · exact hp (ha.trans hb.symm)
  have hbip : ∀ {a b : Fin (2 * m)}, (Mm m).adj a b → color a ≠ color b :=
    fun ⟨hp, _⟩ => hcol_ne hp
  have v0 : Fin (2 * m) := ⟨0, by omega⟩
  have hdich := aut_bipartite_dichotomy color hbip (Mm_connected hm) tau v0
  have hopp_uv : u.val % 2 ≠ v.val % 2 := cycleAdj_opp_parity hc
  have hopp_tuv : (tau.toFun u).val % 2 ≠ (tau.toFun v).val % 2 := by
    have hcu_ne_cv : color u ≠ color v := hcol_ne hopp_uv
    have hctu_ne_ctv : color (tau.toFun u) ≠ color (tau.toFun v) := by
      cases hdich with
      | inl hpres => rw [hpres u, hpres v]; exact hcu_ne_cv
      | inr hswap =>
        have h1 := hswap u
        have h2 := hswap v
        cases hu : color u <;> cases hv : color v <;>
          cases htu : color (tau.toFun u) <;> cases htv : color (tau.toFun v)
        all_goals
          first
          | (rw [hu, hv] at hcu_ne_cv; exact False.elim (hcu_ne_cv rfl))
          | (rw [htu, hu] at h1; exact False.elim (h1 rfl))
          | (rw [htv, hv] at h2; exact False.elim (h2 rfl))
          | (intro h; exact Bool.noConfusion h)
    intro heq
    apply hctu_ne_ctv
    simp [color, heq]
  have hdec : cycleAdj m (tau.toFun u) (tau.toFun v) ∨ ¬ cycleAdj m (tau.toFun u) (tau.toFun v) := by
    unfold cycleAdj
    by_cases h1 : ((tau.toFun u).val + 1) % (2 * m) = (tau.toFun v).val
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : ((tau.toFun v).val + 1) % (2 * m) = (tau.toFun u).val
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (fun h => h.elim h1 h2)
  cases hdec with
  | inl hct => exact hct
  | inr hct =>
    have hadj_t : (Mm m).adj (tau.toFun u) (tau.toFun v) := ⟨hopp_tuv, hct⟩
    have hadj_uv : (Mm m).adj u v := tau.map_adj_inv hadj_t
    exact False.elim (hadj_uv.2 hc)

/-- Next and previous vertices around `C_{2m}`. -/
private def cNext {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) : Fin (2 * m) :=
  shiftFin hm x 1

private def cPrev {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) : Fin (2 * m) :=
  shiftFin hm x (2 * m - 1)

private theorem cNext_cPrev {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) :
    cNext hm (cPrev hm x) = x := by
  simp only [cNext, cPrev]
  rw [shiftFin_add, Nat.sub_add_cancel (by omega)]
  have h := shiftFin_add_period hm x 0
  simp only [Nat.zero_add] at h
  rw [h, shiftFin_zero]

private theorem cPrev_cNext {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) :
    cPrev hm (cNext hm x) = x := by
  simp only [cNext, cPrev]
  rw [shiftFin_add, Nat.add_comm 1 (2 * m - 1), Nat.sub_add_cancel (by omega)]
  have h := shiftFin_add_period hm x 0
  simp only [Nat.zero_add] at h
  rw [h, shiftFin_zero]

private theorem cycleAdj_iff_next_or_prev {m : Nat} (hm : 2 ≤ m) (x y : Fin (2 * m)) :
    cycleAdj m x y ↔ y = cNext (by omega) x ∨ y = cPrev (by omega) x := by
  have hm0 : 0 < m := by omega
  constructor
  · intro hc
    cases hc with
    | inl h1 =>
      left; apply Fin.ext; simp [cNext, shiftFin, h1]
    | inr h2 =>
      right
      have hcy : cNext hm0 y = x := by apply Fin.ext; simp [cNext, shiftFin, h2]
      have hpy := congrArg (cPrev hm0) hcy
      rw [cPrev_cNext hm0 y] at hpy
      exact hpy
  · intro h
    cases h with
    | inl h1 =>
      subst h1; left; simp [cNext, shiftFin]
    | inr h2 =>
      subst h2; right
      have := congrArg Fin.val (cNext_cPrev hm0 x)
      simpa [cNext, cPrev, shiftFin] using this

private theorem cNext_ne_cPrev {m : Nat} (hm : 2 ≤ m) (x : Fin (2 * m)) :
    cNext (by omega) x ≠ cPrev (by omega) x := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [cNext, cPrev, shiftFin] at hv
  have h1 := add_mod_cancel (N := 2 * m) (a := x.val) (b := 1) (c := 2 * m - 1)
    (by omega) (by omega) hv
  omega

/-- Clean 2-step Cycle Rigidity (fixing `x` and `next x` forces `tau = id`). -/
private theorem cycle_aut_fix_two_adj_eq_id {m : Nat} (hm : 2 ≤ m)
    (tau : GraphAut (Mm m))
    (hcyc : ∀ {u v}, cycleAdj m u v → cycleAdj m (tau.toFun u) (tau.toFun v))
    (x : Fin (2 * m)) (hx : tau.toFun x = x)
    (hnext : tau.toFun (cNext (by omega) x) = cNext (by omega) x) :
    ∀ v : Fin (2 * m), tau.toFun v = v := by
  have hm0 : 0 < m := by omega
  have hinj : ∀ a b, tau.toFun a = tau.toFun b → a = b := by
    intro a b h
    have := congrArg tau.invFun h
    rw [tau.left_inv, tau.left_inv] at this
    exact this
  have hpair : ∀ k : Nat,
      tau.toFun (shiftFin hm0 x k) = shiftFin hm0 x k ∧
      tau.toFun (shiftFin hm0 x (k + 1)) = shiftFin hm0 x (k + 1) := by
    intro k
    induction k with
    | zero =>
      rw [shiftFin_zero hm0 x]
      exact ⟨hx, hnext⟩
    | succ k' ih =>
      obtain ⟨hk', hk1⟩ := ih
      refine ⟨hk1, ?_⟩
      let cur := shiftFin hm0 x (k' + 1)
      let nxt := shiftFin hm0 x (k' + 2)
      let prv := shiftFin hm0 x k'
      have hnxt_eq : nxt = cNext hm0 cur := (shiftFin_add hm0 x (k' + 1) 1).symm
      have hprv_eq : prv = cPrev hm0 cur := by
        dsimp only [prv, cur]
        rw [← shiftFin_add hm0 x k' 1]
        exact (cPrev_cNext hm0 (shiftFin hm0 x k')).symm
      have hadj : cycleAdj m cur nxt := (cycleAdj_iff_next_or_prev hm cur nxt).mpr (Or.inl hnxt_eq)
      have hadj_t : cycleAdj m cur (tau.toFun nxt) := by
        have := hcyc hadj
        rw [hk1] at this; exact this
      cases (cycleAdj_iff_next_or_prev hm cur (tau.toFun nxt)).mp hadj_t with
      | inl h => exact h.trans hnxt_eq.symm
      | inr h =>
        have hEq : tau.toFun nxt = tau.toFun prv := by rw [h, ← hprv_eq, hk']
        have hnp : nxt = prv := hinj nxt prv hEq
        rw [hnxt_eq, hprv_eq] at hnp
        exact False.elim (cNext_ne_cPrev hm cur hnp)
  intro v
  let d := (v.val + 2 * m - x.val) % (2 * m)
  have heq : shiftFin hm0 x d = v := by
    apply Fin.ext; exact add_mod_diff_cancel x.isLt v.isLt
  rw [← heq]
  exact (hpair d).1

/-- Backward shift around `C_{2m}` defined recursively via `cPrev` (avoids all modular subtraction!). -/
private def backFin {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) : Nat → Fin (2 * m)
  | 0 => x
  | k + 1 => cPrev hm (backFin hm x k)

private theorem backFin_val_shift {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) (k : Nat) (hk : k ≤ 2 * m) :
    backFin hm x k = shiftFin hm x (2 * m - k) := by
  induction k with
  | zero =>
    simp only [backFin, Nat.sub_zero]
    have h := shiftFin_add_period hm x 0
    simp only [Nat.zero_add] at h
    rw [h, shiftFin_zero]
  | succ k' ih =>
    simp only [backFin, ih (by omega), cPrev, shiftFin_add]
    have h1 : 2 * m - k' + (2 * m - 1) = (2 * m - (k' + 1)) + 2 * m := by omega
    rw [h1, shiftFin_add_period]

/-- Clean 2-step Cycle Reflection Rigidity:
    If `tau` preserves `C_{2m}`, fixes `x`, and sends `cNext x` to `cPrev x`,
    then `tau (shiftFin x k) = backFin x k` for ALL `k : Nat`! -/
private theorem cycle_aut_reflection_formula {m : Nat} (hm : 2 ≤ m)
    (tau : GraphAut (Mm m))
    (hcyc : ∀ {u v}, cycleAdj m u v → cycleAdj m (tau.toFun u) (tau.toFun v))
    (x : Fin (2 * m)) (hx : tau.toFun x = x)
    (hflip : tau.toFun (cNext (by omega) x) = cPrev (by omega) x) :
    ∀ k : Nat, tau.toFun (shiftFin (by omega) x k) = backFin (by omega) x k := by
  have hm0 : 0 < m := by omega
  have hinj : ∀ a b, tau.toFun a = tau.toFun b → a = b := by
    intro a b h
    have := congrArg tau.invFun h
    rw [tau.left_inv, tau.left_inv] at this
    exact this
  have hpair : ∀ k : Nat,
      tau.toFun (shiftFin hm0 x k) = backFin hm0 x k ∧
      tau.toFun (shiftFin hm0 x (k + 1)) = backFin hm0 x (k + 1) := by
    intro k
    induction k with
    | zero =>
      rw [shiftFin_zero hm0 x]
      exact ⟨hx, hflip⟩
    | succ k' ih =>
      obtain ⟨hk', hk1⟩ := ih
      refine ⟨hk1, ?_⟩
      let cur := shiftFin hm0 x (k' + 1)
      let nxt := shiftFin hm0 x (k' + 2)
      let prv := shiftFin hm0 x k'
      have hnxt_eq : nxt = cNext hm0 cur := (shiftFin_add hm0 x (k' + 1) 1).symm
      have hprv_eq : prv = cPrev hm0 cur := by
        dsimp only [prv, cur]
        rw [← shiftFin_add hm0 x k' 1]
        exact (cPrev_cNext hm0 (shiftFin hm0 x k')).symm
      have hr_prv : backFin hm0 x k' = cNext hm0 (backFin hm0 x (k' + 1)) :=
        (cNext_cPrev hm0 (backFin hm0 x k')).symm
      have hr_nxt : backFin hm0 x (k' + 2) = cPrev hm0 (backFin hm0 x (k' + 1)) := rfl
      have hadj : cycleAdj m cur nxt := (cycleAdj_iff_next_or_prev hm cur nxt).mpr (Or.inl hnxt_eq)
      have hadj_t : cycleAdj m (backFin hm0 x (k' + 1)) (tau.toFun nxt) := by
        have := hcyc hadj
        rw [hk1] at this; exact this
      cases (cycleAdj_iff_next_or_prev hm (backFin hm0 x (k' + 1)) (tau.toFun nxt)).mp hadj_t with
      | inl h =>
        have hEq : tau.toFun nxt = tau.toFun prv := by rw [h, ← hr_prv, hk']
        have hnp : nxt = prv := hinj nxt prv hEq
        rw [hnxt_eq, hprv_eq] at hnp
        exact False.elim (cNext_ne_cPrev hm cur hnp)
      | inr h => exact h.trans hr_nxt.symm
  intro k
  exact (hpair k).1

/-- Exact Fixed-Point Bound for `Aut(M_m)` (`m ≥ 4`):
    Every non-identity automorphism of `M_m` fixes AT MOST TWO vertices
    (if it fixes any `x`, its fixed points are contained in `{x, x + m}`). -/
theorem Mm_aut_fix_subset_antipodal {m : Nat} (hm : 4 ≤ m)
    (tau : GraphAut (Mm m)) (hne : ∃ v, tau.toFun v ≠ v)
    (x : Fin (2 * m)) (hx : tau.toFun x = x) :
    ∀ z : Fin (2 * m), tau.toFun z = z →
      z = x ∨ z = shiftFin (by omega) x m := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hcyc : ∀ {u v}, cycleAdj m u v → cycleAdj m (tau.toFun u) (tau.toFun v) :=
    fun h => Mm_aut_preserves_cycle hm tau h
  have hadj_x : cycleAdj m x (cNext hm0 x) :=
    (cycleAdj_iff_next_or_prev hm2 x (cNext hm0 x)).mpr (Or.inl rfl)
  have hadj_tx : cycleAdj m x (tau.toFun (cNext hm0 x)) := by
    have := hcyc hadj_x
    rw [hx] at this; exact this
  cases (cycleAdj_iff_next_or_prev hm2 x (tau.toFun (cNext hm0 x))).mp hadj_tx with
  | inl hfix_next =>
    have hid := cycle_aut_fix_two_adj_eq_id hm2 tau hcyc x hx hfix_next
    obtain ⟨v, hv⟩ := hne
    exact False.elim (hv (hid v))
  | inr hflip_next =>
    have hform := cycle_aut_reflection_formula hm2 tau hcyc x hx hflip_next
    intro z hz
    let d := (z.val + 2 * m - x.val) % (2 * m)
    have hdlt : d < 2 * m := Nat.mod_lt _ (by omega)
    have hzd : z = shiftFin hm0 x d := by
      apply Fin.ext; exact (add_mod_diff_cancel x.isLt z.isLt).symm
    have htd : shiftFin hm0 x d = shiftFin hm0 x (2 * m - d) := by
      rw [← hzd, ← hz, hzd, hform d, backFin_val_shift hm0 x d (by omega)]
    by_cases hd0 : d = 0
    · left; rw [hzd, hd0, shiftFin_zero]
    · right
      have hval := congrArg Fin.val htd
      simp only [shiftFin] at hval
      have hcancel := add_mod_cancel (N := 2 * m) (a := x.val) (b := d) (c := 2 * m - d)
        hdlt (by omega) hval
      have hdm : d = m := by omega
      rw [hzd, hdm]

/-- **THEOREM 1 (Universal Infinite-Family Obstruction Theorem for `M_m = K_{m,m} \ C_{2m}`):**
    For EVERY integer `m ≥ 5`, the $(m-2)$-regular bipartite graph `M_m = K_{m,m} \ C_{2m}`
    admits **ZERO Cauchy-Schwarz reflection cuts**! -/
theorem mobius_complement_no_reflection_cut_all_m (m : Nat) (hm : 5 ≤ m)
    (rc : ReflectionCut (Mm m)) : False := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm4 : 4 ≤ m := by omega
  -- Constructive check whether rc.tau fixes ANY vertex of Fin (2 * m) (zero Classical.choice!).
  cases hfind : (List.finRange (2 * m)).any (fun x => rc.tau.toFun x == x) with
  | true =>
    have hex : ∃ x : Fin (2 * m), rc.tau.toFun x = x := by
      rw [List.any_eq_true] at hfind
      obtain ⟨x, _, hx⟩ := hfind
      exact ⟨x, beq_iff_eq.mp hx⟩
    obtain ⟨x, hx⟩ := hex
    have hcyc : ∀ {u v}, cycleAdj m u v → cycleAdj m (rc.tau.toFun u) (rc.tau.toFun v) :=
      fun h => Mm_aut_preserves_cycle hm4 rc.tau h
    have hadj_x : cycleAdj m x (cNext hm0 x) :=
      (cycleAdj_iff_next_or_prev hm2 x (cNext hm0 x)).mpr (Or.inl rfl)
    have hadj_tx : cycleAdj m x (rc.tau.toFun (cNext hm0 x)) := by
      have := hcyc hadj_x
      rw [hx] at this; exact this
    cases (cycleAdj_iff_next_or_prev hm2 x (rc.tau.toFun (cNext hm0 x))).mp hadj_tx with
    | inl hfix_next =>
      have hid := cycle_aut_fix_two_adj_eq_id hm2 rc.tau hcyc x hx hfix_next
      obtain ⟨v, hv⟩ := rc.tau_ne_id
      exact hv (hid v)
    | inr hflip_next =>
      have hform := cycle_aut_reflection_formula hm2 rc.tau hcyc x hx hflip_next
      -- Explicit 2-edge walk in M_m - Fix(tau): (x + 1) — (x + 4) — (x - 1) = tau(x + 1)!
      let u := shiftFin hm0 x 1
      let w := shiftFin hm0 x 4
      let tu := rc.tau.toFun u
      have htu_eq : tu = shiftFin hm0 x (2 * m - 1) := by
        dsimp only [tu, u]
        rw [hform 1, backFin_val_shift hm0 x 1 (by omega)]
      have hnf_u : rc.tau.toFun u ≠ u := by
        intro heq
        have hval := congrArg Fin.val (htu_eq.symm.trans heq)
        simp only [u, shiftFin] at hval
        have hc := add_mod_cancel (N := 2 * m) (a := x.val) (b := 2 * m - 1) (c := 1)
          (by omega) (by omega) hval
        omega
      have hnf_w : rc.tau.toFun w ≠ w := by
        intro heq
        have hw_form : rc.tau.toFun w = shiftFin hm0 x (2 * m - 4) := by
          dsimp only [w]
          rw [hform 4, backFin_val_shift hm0 x 4 (by omega)]
        have hval := congrArg Fin.val (hw_form.symm.trans heq)
        simp only [w, shiftFin] at hval
        have hc := add_mod_cancel (N := 2 * m) (a := x.val) (b := 2 * m - 4) (c := 4)
          (by omega) (by omega) hval
        omega
      have hnf_tu : rc.tau.toFun tu ≠ tu := by
        dsimp only [tu]
        rw [rc.tau_invol u]
        intro heq
        exact hnf_u heq.symm
      have hadj_uw : (Mm m).adj u w := by
        have heq : w = shiftFin hm0 u 3 := (shiftFin_add hm0 x 1 3).symm
        rw [heq]
        exact Mm_adj_shift hm4 u 3 (by decide) (by omega) (by omega)
      have hadj_wtu : (Mm m).adj w tu := by
        have heq : w = shiftFin hm0 tu 5 := by
          rw [htu_eq, shiftFin_add]
          have h1 : 2 * m - 1 + 5 = 4 + 2 * m := by omega
          rw [h1, shiftFin_add_period]
        rw [heq]
        exact (Mm m).symm (Mm_adj_shift hm4 tu 5 (by decide) (by omega) (by omega))
      have p : WalkAvoid (Mm m) (fun z => rc.tau.toFun z = z) u (rc.tau.toFun u) :=
        WalkAvoid.cons hnf_u hadj_uw (WalkAvoid.cons hnf_w hadj_wtu (WalkAvoid.nil hnf_tu))
      exact no_reflection_cut_of_walk_to_image rc p
  | false =>
    -- Zero fixed points: Fix(tau) = empty, and M_m is connected!
    have hnf : ∀ z : Fin (2 * m), rc.tau.toFun z ≠ z := by
      intro z hz
      have hmem : z ∈ List.finRange (2 * m) := List.mem_finRange z
      have htrue : (List.finRange (2 * m)).any (fun x => rc.tau.toFun x == x) = true :=
        List.any_eq_true.mpr ⟨z, hmem, beq_iff_eq.mpr hz⟩
      rw [hfind] at htrue
      exact Bool.noConfusion htrue
    obtain ⟨u, _⟩ := rc.tau_ne_id
    have lift : ∀ {a b : Fin (2 * m)}, Walk (Mm m) a b →
        WalkAvoid (Mm m) (fun z => rc.tau.toFun z = z) a b := by
      intro a b w
      induction w with
      | nil z => exact WalkAvoid.nil (hnf z)
      | cons hadj _ ih => exact WalkAvoid.cons (hnf _) hadj ih
    exact no_reflection_cut_of_walk_to_image rc (lift (Mm_connected hm4 u (rc.tau.toFun u)))

end Theory4
