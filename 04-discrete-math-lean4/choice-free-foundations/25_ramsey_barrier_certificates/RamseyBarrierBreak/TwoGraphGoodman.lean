/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

Choice-free Lean 4 formalization of the 8-vertex two-graph monochromatic
K_4^(3) lower bounds needed by Paper 39, Theorem 3.4:
  1. Analytic Goodman 7-Vertex Theorem:
       For every 7-vertex graph G, monoTri7 G >= 4 (via exact Goodman identity
       `2 * monoTri7 G + sum_u d_u (6 - d_u) = 70` + Handshaking parity).
  2. Analytic 8-Vertex Two-Graph Lower Bound (8/70):
       For every 8-vertex two-graph H, `8 <= monoK4Count8 H`
       (via `4 * monoK4Count8 H = sum_{v : Fin 8} monoTri7 (linkGraph8 H v)`).
  3. Sharp Exact 8-Vertex Two-Graph Minimum (10/70):
       For every 8-vertex two-graph H, `10 <= monoK4Count8 H`!
       Proved unconditionally without external tables by combining Goodman's
       extremal degree-sequence rigidity (unique vertex of degree 2 or 4, all
       other 6 vertices of degree 3) with a fast kernel check of all 54 labeled
       6-vertex graphs of degree sequence `(2, 2, 3, 3, 3, 3)` (every one yields
       `monoK4Count8 >= 11 >= 10`). Plus an explicit witness attaining `10/70`!
  4. Bridge to n = 9 Case (A):
       Every `{1, 5}`-even 9-vertex 3-graph H satisfies
       `70 <= even4Count9 H ∧ 8 <= monoK4Count9 H ∧ 10 <= monoK4Count9 H`.

Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `axiom`,
zero `native_decide`. Pure Lean 4 core `Init` only.
-/

import RamseyBarrierBreak.Even4Classification

namespace RamseyBarrierBreak

/-! ## General Order-Preserving Skip Injection `Fin n → Fin (n + 1)` -/

/-- Order-preserving injection `Fin n → Fin (n + 1)` omitting `v : Fin (n + 1)`. -/
def skipFin {n : Nat} (v : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < v.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipFin_val {n : Nat} (v : Fin (n + 1)) (i : Fin n) :
    (skipFin v i).val = if i.val < v.val then i.val else i.val + 1 := by
  unfold skipFin
  split <;> rfl

theorem skipFin_ne {n : Nat} (v : Fin (n + 1)) (i : Fin n) : skipFin v i ≠ v := by
  intro h
  have hv := congrArg Fin.val h
  rw [skipFin_val] at hv
  split at hv <;> omega

theorem skipFin_lt_iff {n : Nat} (v : Fin (n + 1)) (i j : Fin n) :
    (skipFin v i).val < (skipFin v j).val ↔ i.val < j.val := by
  rw [skipFin_val, skipFin_val]
  split <;> split <;> constructor <;> intro h <;> omega

theorem skipFin_inj {n : Nat} (v : Fin (n + 1)) {i j : Fin n}
    (h : skipFin v i = skipFin v j) : i = j := by
  have hv := congrArg Fin.val h
  rw [skipFin_val, skipFin_val] at hv
  apply Fin.ext
  split at hv <;> split at hv <;> omega

/-- General sum re-indexing over `skipFin v` (works cleanly for any `n` with zero case-splits!). -/
theorem sumFin_skip {n : Nat} (v : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    sumFin (fun i : Fin n => f (skipFin v i)) =
    sumFin (fun x : Fin (n + 1) => if x ≠ v then f x else 0) := by
  -- Prove by induction on `k ≤ n`:
  --   * If `k ≤ v.val`: `sumFinAux n k _ (f ∘ skipFin v) = sumFinAux (n+1) k _ (if x ≠ v then f x else 0)`.
  --   * If `v.val < k` (so `k ≤ n`): `sumFinAux n k _ (f ∘ skipFin v) = sumFinAux (n+1) (k+1) _ (if x ≠ v then f x else 0)`.
  have hbelow : ∀ (k : Nat) (hk : k ≤ n), k ≤ v.val →
      sumFinAux n k hk (fun i => f (skipFin v i)) =
      sumFinAux (n + 1) k (Nat.le_trans hk (Nat.le_succ n)) (fun x => if x ≠ v then f x else 0) := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro hk hmv
      simp only [sumFinAux]
      rw [ih (Nat.le_of_succ_le hk) (by omega)]
      have hlt : m < v.val := by omega
      have hskip : skipFin v ⟨m, hk⟩ = ⟨m, Nat.le_trans hk (Nat.le_succ n)⟩ := by
        apply Fin.ext; rw [skipFin_val]; simp [hlt]
      have hne : (⟨m, Nat.le_trans hk (Nat.le_succ n)⟩ : Fin (n + 1)) ≠ v := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      rw [hskip, ite_eq_left_iff.mpr (fun hn => absurd hne hn)]
  have habove : ∀ (k : Nat) (hk : k ≤ n), v.val ≤ k →
      sumFinAux n k hk (fun i => f (skipFin v i)) =
      sumFinAux (n + 1) (k + 1) (Nat.succ_le_succ hk) (fun x => if x ≠ v then f x else 0) := by
    intro k
    induction k with
    | zero =>
      intro hk hv0
      have hvz : v = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (by dsimp only; omega)
      simp only [sumFinAux, hvz]
      simp
    | succ m ih =>
      intro hk hvm
      by_cases hmv : m < v.val
      · have hv_eq : v = ⟨m + 1, Nat.succ_le_succ hk⟩ := Fin.ext (by dsimp only; omega)
        simp only [sumFinAux]
        have hlt : m < v.val := hmv
        have hskip : skipFin v ⟨m, hk⟩ = ⟨m, Nat.le_of_succ_le (Nat.succ_le_succ hk)⟩ := by
          apply Fin.ext; rw [skipFin_val]; simp [hlt]
        have hne : (⟨m, Nat.le_of_succ_le (Nat.succ_le_succ hk)⟩ : Fin (n + 1)) ≠ v := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have heq_v : ¬ ((⟨m + 1, Nat.succ_le_succ hk⟩ : Fin (n + 1)) ≠ v) := by
          intro h; exact h hv_eq.symm
        rw [hbelow m (Nat.le_of_succ_le hk) (by omega), hskip,
            ite_eq_left_iff.mpr (fun hn => absurd hne hn),
            ite_eq_right_iff.mpr (fun hh => absurd hh heq_v)]
        omega
      · simp only [sumFinAux]
        rw [ih (Nat.le_of_succ_le hk) (by omega)]
        have hnlt : ¬ m < v.val := hmv
        have hskip : skipFin v ⟨m, hk⟩ = ⟨m + 1, Nat.succ_le_succ hk⟩ := by
          apply Fin.ext; rw [skipFin_val]; simp [hnlt]
        have hne : (⟨m + 1, Nat.succ_le_succ hk⟩ : Fin (n + 1)) ≠ v := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [hskip, ite_eq_left_iff.mpr (fun hn => absurd hne hn)]
        simp only [sumFinAux]
  unfold sumFin
  exact habove n (Nat.le_refl n) (Nat.le_of_lt_succ v.isLt)

/-! ## Simple 7-Vertex Graphs & Analytic Goodman Theorem -/

/-- A simple undirected graph on `Fin 7`. -/
structure SimpleGraph7 where
  adj : Fin 7 → Fin 7 → Bool
  symm : ∀ u v : Fin 7, adj u v = adj v u
  irrefl : ∀ u : Fin 7, adj u u = false

/-- Complement of a 7-vertex simple graph. -/
def SimpleGraph7.compl (G : SimpleGraph7) : SimpleGraph7 where
  adj u v := if u = v then false else !G.adj u v
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp [huv, hvu, G.symm u v]
  irrefl u := by simp

/-- Degree of vertex `u` in `G`. -/
def deg7 (G : SimpleGraph7) (u : Fin 7) : Nat :=
  sumFin (fun v : Fin 7 => (G.adj u v).toNat)

theorem deg7_le_6 (G : SimpleGraph7) (u : Fin 7) : deg7 G u ≤ 6 := by
  have hsum : sumFin (fun v : Fin 7 => (G.adj u v).toNat + (if v = u then 1 else 0)) ≤ 7 := by
    have hle : sumFin (fun v : Fin 7 => (G.adj u v).toNat + (if v = u then 1 else 0)) ≤
        sumFin (fun _ : Fin 7 => 1) := by
      apply sumFin_le; intro v
      by_cases hvu : v = u
      · subst hvu; simp [G.irrefl v]
      · cases G.adj u v <;> simp [hvu]
    rw [sumFin_const] at hle
    exact hle
  rw [sumFin_add, sumFin_single] at hsum
  unfold deg7
  omega

/-- Monochromatic triangle indicator on `{a, b, c}` in `G`. -/
def isMonoTri7 (G : SimpleGraph7) (a b c : Fin 7) : Bool :=
  (G.adj a b == G.adj a c) && (G.adj a b == G.adj b c)

/-- Number of unordered monochromatic triangles `a < b < c` in `G` (out of C(7,3) = 35). -/
def monoTri7 (G : SimpleGraph7) : Nat :=
  sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
    if a.val < b.val ∧ b.val < c.val then (isMonoTri7 G a b c).toNat else 0)))

/-- Number of unordered non-monochromatic triangles `a < b < c` in `G`. -/
def nonMonoTri7 (G : SimpleGraph7) : Nat :=
  sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
    if a.val < b.val ∧ b.val < c.val then (!isMonoTri7 G a b c).toNat else 0)))

theorem binom_7_3_eq_35 :
    sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
      if a.val < b.val ∧ b.val < c.val then 1 else 0))) = 35 := by
  decide

theorem mono_plus_nonMono_7 (G : SimpleGraph7) :
    monoTri7 G + nonMonoTri7 G = 35 := by
  rw [← binom_7_3_eq_35]
  unfold monoTri7 nonMonoTri7
  simp only [← sumFin_add]
  apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c
  by_cases h : a.val < b.val ∧ b.val < c.val
  · cases isMonoTri7 G a b c <;> simp [h]
  · simp [h]

/-- Bichromatic wedge indicator at apex `u` with distinct endpoints `v < w`. -/
def isBichromWedge (G : SimpleGraph7) (u v w : Fin 7) : Bool :=
  decide (v.val < w.val) && decide (v ≠ u) && decide (w ≠ u) && (G.adj u v != G.adj u w)

/-- Number of bichromatic wedges at apex `u` equals `deg7 G u * (6 - deg7 G u)`. -/
theorem bichrom_wedges_at_u (G : SimpleGraph7) (u : Fin 7) :
    sumFin (fun v : Fin 7 => sumFin (fun w : Fin 7 => (isBichromWedge G u v w).toNat)) =
      deg7 G u * (6 - deg7 G u) := by
  let ordRedBlue :=
    sumFin (fun v : Fin 7 => sumFin (fun w : Fin 7 =>
      if v ≠ u ∧ w ≠ u ∧ G.adj u v = true ∧ G.adj u w = false then 1 else 0))
  have hprod : ordRedBlue = deg7 G u * (6 - deg7 G u) := by
    dsimp only [ordRedBlue]
    have hnon : sumFin (fun w : Fin 7 => if w ≠ u ∧ G.adj u w = false then 1 else 0) = 6 - deg7 G u := by
      have htot :
          sumFin (fun w : Fin 7 =>
            (if w ≠ u ∧ G.adj u w = false then 1 else 0) +
            (G.adj u w).toNat + (if w = u then 1 else 0)) = 7 := by
        have hpt : ∀ w : Fin 7,
            (if w ≠ u ∧ G.adj u w = false then 1 else 0) +
            (G.adj u w).toNat + (if w = u then 1 else 0) = 1 := by
          intro w
          by_cases hwu : w = u
          · subst hwu; simp [G.irrefl w]
          · cases G.adj u w <;> simp [hwu]
        rw [sumFin_congr hpt, sumFin_const]
      rw [sumFin_add, sumFin_add, sumFin_single] at htot
      unfold deg7; omega
    have hinner : ∀ v : Fin 7,
        sumFin (fun w : Fin 7 =>
          if v ≠ u ∧ w ≠ u ∧ G.adj u v = true ∧ G.adj u w = false then 1 else 0) =
        (G.adj u v).toNat * (6 - deg7 G u) := by
      intro v
      by_cases hvu : v = u
      · subst hvu
        have h0 : ∀ w : Fin 7,
            (if v ≠ v ∧ w ≠ v ∧ G.adj v v = true ∧ G.adj v w = false then 1 else 0) = 0 := by
          intro w; simp
        rw [sumFin_congr h0, sumFin_const, G.irrefl v]; simp
      · cases h : G.adj u v
        · have h0 : ∀ w : Fin 7,
              (if v ≠ u ∧ w ≠ u ∧ false = true ∧ G.adj u w = false then 1 else 0) = 0 := by
            intro w; simp
          rw [sumFin_congr h0, sumFin_const]; simp
        · have heq : ∀ w : Fin 7,
              (if v ≠ u ∧ w ≠ u ∧ true = true ∧ G.adj u w = false then 1 else 0) =
              (if w ≠ u ∧ G.adj u w = false then 1 else 0) := by
            intro w; simp [hvu]
          rw [sumFin_congr heq, hnon]; simp
    rw [sumFin_congr hinner]
    have hcomm : ∀ v : Fin 7, (G.adj u v).toNat * (6 - deg7 G u) = (6 - deg7 G u) * (G.adj u v).toNat :=
      fun v => Nat.mul_comm _ _
    rw [sumFin_congr hcomm, sumFin_mul_left, Nat.mul_comm]
    rfl
  rw [← hprod]
  dsimp only [ordRedBlue]
  have hsplit : ∀ v w : Fin 7,
      (isBichromWedge G u v w).toNat =
      (if v.val < w.val ∧ v ≠ u ∧ w ≠ u ∧ G.adj u v = true ∧ G.adj u w = false then 1 else 0) +
      (if v.val < w.val ∧ v ≠ u ∧ w ≠ u ∧ G.adj u v = false ∧ G.adj u w = true then 1 else 0) := by
    intro v w
    unfold isBichromWedge
    by_cases hlt : v.val < w.val <;> by_cases hvu : v = u <;> by_cases hwu : w = u <;>
      cases G.adj u v <;> cases G.adj u w <;> simp [hlt, hvu, hwu]
  rw [sumFin_congr (fun v => by rw [sumFin_congr (hsplit v), sumFin_add]), sumFin_add]
  have hswap :
      sumFin (fun v : Fin 7 => sumFin (fun w : Fin 7 =>
        if v.val < w.val ∧ v ≠ u ∧ w ≠ u ∧ G.adj u v = false ∧ G.adj u w = true then 1 else 0)) =
      sumFin (fun v : Fin 7 => sumFin (fun w : Fin 7 =>
        if w.val < v.val ∧ v ≠ u ∧ w ≠ u ∧ G.adj u v = true ∧ G.adj u w = false then 1 else 0)) := by
    rw [sumFin_comm]
    apply sumFin_congr; intro v; apply sumFin_congr; intro w
    by_cases hlt : w.val < v.val <;> by_cases hvu : v = u <;> by_cases hwu : w = u <;>
      cases G.adj u v <;> cases G.adj u w <;> simp [hlt, hvu, hwu]
  rw [hswap, ← sumFin_add]
  apply sumFin_congr; intro v
  rw [← sumFin_add]
  apply sumFin_congr; intro w
  by_cases hvu : v = u
  · subst hvu; simp
  · by_cases hwu : w = u
    · subst hwu; simp
    · cases h1 : G.adj u v
      · simp
      · cases h2 : G.adj u w
        · have hne : v.val ≠ w.val := by
            intro heq; have : v = w := Fin.ext heq; subst this; rw [h1] at h2; cases h2
          simp [hvu, hwu]
          split <;> split <;> omega
        · simp

/--
Goodman's Exact Identity on 7 Vertices:
  `2 * monoTri7 G + ∑_{u : Fin 7} deg7 G u * (6 - deg7 G u) = 70`.
-/
theorem goodman_identity_7 (G : SimpleGraph7) :
    2 * monoTri7 G + sumFin (fun u : Fin 7 => deg7 G u * (6 - deg7 G u)) = 70 := by
  have hsum_wedges :
      sumFin (fun u : Fin 7 => deg7 G u * (6 - deg7 G u)) = 2 * nonMonoTri7 G := by
    rw [← sumFin_congr (bichrom_wedges_at_u G)]
    have hpart : ∀ u v w : Fin 7,
        (isBichromWedge G u v w).toNat =
        (if u.val < v.val ∧ v.val < w.val then (G.adj u v != G.adj u w).toNat else 0) +
        (if v.val < u.val ∧ u.val < w.val then (G.adj u v != G.adj u w).toNat else 0) +
        (if v.val < w.val ∧ w.val < u.val then (G.adj u v != G.adj u w).toNat else 0) := by
      intro u v w
      unfold isBichromWedge
      by_cases hvw : v.val < w.val
      · by_cases hvu : v = u
        · subst hvu
          have h2 : ¬ (v.val < w.val ∧ w.val < v.val) := by omega
          simp [h2]
        · by_cases hwu : w = u
          · subst hwu
            have h1 : ¬ (w.val < v.val ∧ v.val < w.val) := by omega
            simp [h1]
          · have nvu : v.val ≠ u.val := fun h => hvu (Fin.ext h)
            have nwu : w.val ≠ u.val := fun h => hwu (Fin.ext h)
            have hcond : (decide (v.val < w.val) && decide (v ≠ u) && decide (w ≠ u)) = true := by
              simp [hvw, hvu, hwu]
            rw [hcond, Bool.true_and]
            by_cases h1 : u.val < v.val
            · have n2 : ¬ v.val < u.val := by omega
              have n3 : ¬ w.val < u.val := by omega
              simp only [h1, hvw, n2, n3, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero]
            · have p1 : v.val < u.val := by omega
              by_cases h2 : u.val < w.val
              · have n3 : ¬ w.val < u.val := by omega
                simp only [h1, p1, h2, n3, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
              · have p2 : w.val < u.val := by omega
                simp only [h1, h2, hvw, p2, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
      · have h2 : ¬ (v.val < u.val ∧ u.val < w.val) := fun h => hvw (Nat.lt_trans h.1 h.2)
        simp [hvw, h2]
    simp only [hpart, sumFin_add]
    have s2 :
        sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 => sumFin (fun w : Fin 7 =>
          if v.val < u.val ∧ u.val < w.val then (G.adj u v != G.adj u w).toNat else 0))) =
        sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
          if a.val < b.val ∧ b.val < c.val then (G.adj a b != G.adj b c).toNat else 0))) := by
      rw [sumFin_comm]
      apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c
      rw [G.symm b a]
    have s3 :
        sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 => sumFin (fun w : Fin 7 =>
          if v.val < w.val ∧ w.val < u.val then (G.adj u v != G.adj u w).toNat else 0))) =
        sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
          if a.val < b.val ∧ b.val < c.val then (G.adj a c != G.adj b c).toNat else 0))) := by
      rw [sumFin_comm]
      apply sumFin_congr; intro a
      rw [sumFin_comm]
      apply sumFin_congr; intro b; apply sumFin_congr; intro c
      rw [G.symm c a, G.symm c b]
    rw [s2, s3]
    unfold nonMonoTri7
    rw [← sumFin_mul_left]
    simp only [← sumFin_add]
    apply sumFin_congr; intro a
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro b
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro c
    by_cases h : a.val < b.val ∧ b.val < c.val
    · simp only [h, and_self, ↓reduceIte, isMonoTri7]
      cases G.adj a b <;> cases G.adj a c <;> cases G.adj b c <;> decide
    · simp [h]
  have htot := mono_plus_nonMono_7 G
  omega

/-- Handshaking Lemma on 7 vertices: the sum of degrees of any simple graph is even. -/
theorem handshaking_even_7 (G : SimpleGraph7) :
    sumFin (deg7 G) % 2 = 0 := by
  unfold deg7
  have hpart : ∀ u v : Fin 7,
      (G.adj u v).toNat =
      (if u.val < v.val then (G.adj u v).toNat else 0) +
      (if v.val < u.val then (G.adj u v).toNat else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [G.irrefl u]
    · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      split <;> split <;> omega
  rw [sumFin_congr (fun u => by rw [sumFin_congr (hpart u), sumFin_add]), sumFin_add]
  have hsym :
      sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 => if v.val < u.val then (G.adj u v).toNat else 0)) =
      sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 => if u.val < v.val then (G.adj u v).toNat else 0)) := by
    rw [sumFin_comm]
    apply sumFin_congr; intro u; apply sumFin_congr; intro v
    rw [G.symm v u]
  rw [hsym]
  omega

/--
Analytic Goodman 7-Vertex Lower Bound (Paper 39, Theorem 3.4):
Every 7-vertex graph `G` contains at least `4` monochromatic triangles (`4 ≤ monoTri7 G`).
-/
theorem goodman_lower_bound_7 (G : SimpleGraph7) : 4 ≤ monoTri7 G := by
  have hid := goodman_identity_7 G
  have heven := handshaking_even_7 G
  have hex : ∃ u0 : Fin 7, deg7 G u0 ≠ 3 := by
    cases hf : findFin (fun u : Fin 7 => decide (deg7 G u ≠ 3)) with
    | some u0 => exact ⟨u0, of_decide_eq_true (findFin_some hf)⟩
    | none =>
      exfalso
      have hall3 : ∀ u : Fin 7, deg7 G u = 3 := by
        intro u
        have hfu := findFin_none hf u
        by_cases h : deg7 G u = 3
        · exact h
        · simp [h] at hfu
      have hsum21 : sumFin (deg7 G) = 21 := by
        rw [sumFin_congr hall3, sumFin_const]
      omega
  rcases hex with ⟨u0, hu0⟩
  have hbound : sumFin (fun u : Fin 7 => deg7 G u * (6 - deg7 G u)) ≤ 62 := by
    have hle :
        sumFin (fun u : Fin 7 => deg7 G u * (6 - deg7 G u)) ≤
        sumFin (fun u : Fin 7 => if u = u0 then 8 else 9) := by
      apply sumFin_le; intro u
      have hd := deg7_le_6 G u
      by_cases hu : u = u0
      · subst hu; simp only [↓reduceIte]
        have : deg7 G u = 0 ∨ deg7 G u = 1 ∨ deg7 G u = 2 ∨ deg7 G u = 4 ∨ deg7 G u = 5 ∨ deg7 G u = 6 := by omega
        rcases this with h | h | h | h | h | h <;> rw [h] <;> decide
      · simp only [hu, ↓reduceIte]
        have : deg7 G u = 0 ∨ deg7 G u = 1 ∨ deg7 G u = 2 ∨ deg7 G u = 3 ∨ deg7 G u = 4 ∨ deg7 G u = 5 ∨ deg7 G u = 6 := by omega
        rcases this with h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hrhs : sumFin (fun u : Fin 7 => if u = u0 then 8 else 9) = 62 := by
      have hadd : sumFin (fun u : Fin 7 => (if u = u0 then 8 else 9) + (if u = u0 then 1 else 0)) = 63 := by
        have hpt : ∀ u : Fin 7, (if u = u0 then 8 else 9) + (if u = u0 then 1 else 0) = 9 := by
          intro u; by_cases hu : u = u0 <;> simp [hu]
        rw [sumFin_congr hpt, sumFin_const]
      rw [sumFin_add, sumFin_single] at hadd
      omega
    omega
  omega

/--
Goodman Extremal Degree-Sequence Rigidity on 7 Vertices:
If `monoTri7 G = 4`, then there exists a UNIQUE vertex `w : Fin 7` with `deg7 G w ∈ {2, 4}`,
and EVERY other vertex `u ≠ w` has `deg7 G u = 3`!
-/
theorem goodman_eq_four_deg_seq (G : SimpleGraph7) (h4 : monoTri7 G = 4) :
    ∃ w : Fin 7, (deg7 G w = 2 ∨ deg7 G w = 4) ∧ ∀ u : Fin 7, u ≠ w → deg7 G u = 3 := by
  have hid := goodman_identity_7 G
  have hsum62 : sumFin (fun u : Fin 7 => deg7 G u * (6 - deg7 G u)) = 62 := by omega
  let defG : Fin 7 → Nat := fun u => 9 - deg7 G u * (6 - deg7 G u)
  have hle9 : ∀ u : Fin 7, deg7 G u * (6 - deg7 G u) ≤ 9 := by
    intro u
    have hd := deg7_le_6 G u
    have : deg7 G u = 0 ∨ deg7 G u = 1 ∨ deg7 G u = 2 ∨ deg7 G u = 3 ∨ deg7 G u = 4 ∨ deg7 G u = 5 ∨ deg7 G u = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hdef_sum : sumFin defG = 1 := by
    have hadd : sumFin (fun u : Fin 7 => deg7 G u * (6 - deg7 G u) + defG u) = 63 := by
      have hpt : ∀ u : Fin 7, deg7 G u * (6 - deg7 G u) + defG u = 9 := by
        intro u; dsimp only [defG]; have := hle9 u; omega
      rw [sumFin_congr hpt, sumFin_const]
    rw [sumFin_add, hsum62] at hadd
    omega
  have hex : ∃ w : Fin 7, 0 < defG w := by
    cases hf : findFin (fun u : Fin 7 => decide (0 < defG u)) with
    | some w => exact ⟨w, of_decide_eq_true (findFin_some hf)⟩
    | none =>
      exfalso
      have hall0 : ∀ u : Fin 7, defG u = 0 := by
        intro u
        have hfu := findFin_none hf u
        by_cases h : 0 < defG u
        · simp [h] at hfu
        · omega
      have h0 : sumFin defG = 0 := by rw [sumFin_congr hall0, sumFin_const]
      omega
  rcases hex with ⟨w, hwpos⟩
  have hdef_w : defG w = 1 := by
    have hle : sumFin (fun u : Fin 7 => if u = w then defG w else 0) ≤ sumFin defG := by
      apply sumFin_le; intro u; by_cases hu : u = w <;> simp [hu]
    rw [sumFin_single, hdef_sum] at hle
    omega
  have hdef_other : ∀ u : Fin 7, u ≠ w → defG u = 0 := by
    intro u huw
    have hle :
        sumFin (fun x : Fin 7 => (if x = w then defG w else 0) + (if x = u then defG u else 0)) ≤
        sumFin defG := by
      apply sumFin_le; intro x
      by_cases hxw : x = w
      · subst hxw; simp [Ne.symm huw]
      · by_cases hxu : x = u
        · subst hxu; simp [hxw]
        · simp [hxw, hxu]
    rw [sumFin_add, sumFin_single, sumFin_single, hdef_sum, hdef_w] at hle
    omega
  refine ⟨w, ?_, ?_⟩
  · have hd := deg7_le_6 G w
    dsimp only [defG] at hdef_w
    have : deg7 G w = 0 ∨ deg7 G w = 1 ∨ deg7 G w = 2 ∨ deg7 G w = 3 ∨ deg7 G w = 4 ∨ deg7 G w = 5 ∨ deg7 G w = 6 := by omega
    rcases this with h | h | h | h | h | h | h
    · rw [h] at hdef_w; simp at hdef_w
    · rw [h] at hdef_w; simp at hdef_w
    · left; exact h
    · rw [h] at hdef_w; simp at hdef_w
    · right; exact h
    · rw [h] at hdef_w; simp at hdef_w
    · rw [h] at hdef_w; simp at hdef_w
  · intro u huw
    have hd := deg7_le_6 G u
    have h0 := hdef_other u huw
    dsimp only [defG] at h0
    have : deg7 G u = 0 ∨ deg7 G u = 1 ∨ deg7 G u = 2 ∨ deg7 G u = 3 ∨ deg7 G u = 4 ∨ deg7 G u = 5 ∨ deg7 G u = 6 := by omega
    rcases this with h | h | h | h | h | h | h
    · rw [h] at h0; simp at h0
    · rw [h] at h0; simp at h0
    · rw [h] at h0; simp at h0
    · exact h
    · rw [h] at h0; simp at h0
    · rw [h] at h0; simp at h0
    · rw [h] at h0; simp at h0

/-! ## 8-Vertex Two-Graphs: Analytic `8/70` Bound & Sharp `10/70` Minimum -/

/-- Monochromatic K_4^(3) indicator on a 4-tuple `(a, b, c, d)` in a 3-graph `H`. -/
def isMonoK4_3 {n : Nat} (H : Uniform3Graph n) (a b c d : Fin n) : Bool :=
  let t0 := H.edge3 a b c
  let t1 := H.edge3 a b d
  let t2 := H.edge3 a c d
  let t3 := H.edge3 b c d
  (t0 == t1) && (t0 == t2) && (t0 == t3)

/-- An 8-vertex 3-graph `H` is a two-graph iff every 4-subset has an even number of triples. -/
def IsTwoGraph8 (H : Uniform3Graph 8) : Prop :=
  ∀ a b c d : Fin 8, PairwiseDistinct4 a b c d → (even4Graph H).edge a b c d = true

/-- Exact count of unordered monochromatic K_4^(3) in an 8-vertex 3-graph (out of C(8,4) = 70). -/
def monoK4Count8 (H : Uniform3Graph 8) : Nat :=
  sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
    if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoK4_3 H a b c d).toNat else 0))))

/-- Exact count of unordered monochromatic K_4^(3) in a 9-vertex 3-graph (out of C(9,4) = 126). -/
def monoK4Count9 (H : Uniform3Graph 9) : Nat :=
  sumFin (fun a : Fin 9 => sumFin (fun b : Fin 9 => sumFin (fun c : Fin 9 => sumFin (fun d : Fin 9 =>
    if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoK4_3 H a b c d).toNat else 0))))

/-- The 7-vertex link graph of `v0` in an 8-vertex 3-graph `H`. -/
def linkGraph8 (H : Uniform3Graph 8) (v0 : Fin 8) : SimpleGraph7 where
  adj i j := if i = j then false else H.edge3 v0 (skipFin v0 i) (skipFin v0 j)
  symm i j := by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, H.symm12]
  irrefl i := by simp

/--
In an 8-vertex two-graph `H`, a 4-set `{v0, skipFin v0 a, skipFin v0 b, skipFin v0 c}`
is a monochromatic `K_4^(3)` iff `{a, b, c}` is a monochromatic triangle in `linkGraph8 H v0`.
-/
theorem twograph8_link_mono_iff {H : Uniform3Graph 8} (h2 : IsTwoGraph8 H) (v0 : Fin 8)
    {a b c : Fin 7} (hpd : PairwiseDistinct3 a b c) :
    isMonoK4_3 H v0 (skipFin v0 a) (skipFin v0 b) (skipFin v0 c) = isMonoTri7 (linkGraph8 H v0) a b c := by
  rcases hpd with ⟨hab, hac, hbc⟩
  have hpd4 : PairwiseDistinct4 v0 (skipFin v0 a) (skipFin v0 b) (skipFin v0 c) :=
    ⟨Ne.symm (skipFin_ne v0 a), Ne.symm (skipFin_ne v0 b), Ne.symm (skipFin_ne v0 c),
     fun h => hab (skipFin_inj v0 h), fun h => hac (skipFin_inj v0 h), fun h => hbc (skipFin_inj v0 h)⟩
  have hev := h2 v0 (skipFin v0 a) (skipFin v0 b) (skipFin v0 c) hpd4
  unfold even4Graph even4Edge at hev; dsimp only at hev
  unfold isMonoK4_3 isMonoTri7 linkGraph8
  simp only [hab, hac, hbc, ↓reduceIte]
  generalize H.edge3 v0 (skipFin v0 a) (skipFin v0 b) = e0 at *
  generalize H.edge3 v0 (skipFin v0 a) (skipFin v0 c) = e1 at *
  generalize H.edge3 v0 (skipFin v0 b) (skipFin v0 c) = e2 at *
  generalize H.edge3 (skipFin v0 a) (skipFin v0 b) (skipFin v0 c) = e3 at *
  cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;> simp at hev ⊢

private theorem isMonoK4_3_symm01 {n : Nat} (H : Uniform3Graph n) (a b c d : Fin n) :
    isMonoK4_3 H a b c d = isMonoK4_3 H b a c d := by
  unfold isMonoK4_3
  rw [H.symm01 a b c, H.symm01 a b d]
  cases H.edge3 b a c <;> cases H.edge3 b a d <;> cases H.edge3 a c d <;> cases H.edge3 b c d <;> decide

private theorem isMonoK4_3_symm12 {n : Nat} (H : Uniform3Graph n) (a b c d : Fin n) :
    isMonoK4_3 H a b c d = isMonoK4_3 H a c b d := by
  unfold isMonoK4_3
  rw [H.symm12 a b c, H.symm01 b c d]
  cases H.edge3 a c b <;> cases H.edge3 a b d <;> cases H.edge3 a c d <;> cases H.edge3 c b d <;> decide

private theorem isMonoK4_3_symm23 {n : Nat} (H : Uniform3Graph n) (a b c d : Fin n) :
    isMonoK4_3 H a b c d = isMonoK4_3 H a b d c := by
  unfold isMonoK4_3
  rw [H.symm12 a c d, H.symm12 b c d]
  cases H.edge3 a b c <;> cases H.edge3 a b d <;> cases H.edge3 a d c <;> cases H.edge3 b d c <;> decide

/-- Reusable helper: for any 8-vertex two-graph `H` and any vertex `v0`, the number of
    monochromatic `K_4^(3)`'s in `H` containing `v0` equals `monoTri7 (linkGraph8 H v0)`. -/
private theorem monoK4_8_containing_v0_eq_link {H : Uniform3Graph 8} (h2 : IsTwoGraph8 H) (v0 : Fin 8) :
    sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
      if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
         (v0 = a ∨ v0 = b ∨ v0 = c ∨ v0 = d) then (isMonoK4_3 H a b c d).toNat else 0)))) =
    monoTri7 (linkGraph8 H v0) := by
  have hsp : ∀ a b c d : Fin 8,
      (if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
          (v0 = a ∨ v0 = b ∨ v0 = c ∨ v0 = d) then (isMonoK4_3 H a b c d).toNat else 0) =
      (if a = v0 ∧ v0.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoK4_3 H v0 b c d).toNat else 0) +
      (if b = v0 ∧ a.val < v0.val ∧ v0.val < c.val ∧ c.val < d.val then (isMonoK4_3 H v0 a c d).toNat else 0) +
      (if c = v0 ∧ a.val < b.val ∧ b.val < v0.val ∧ v0.val < d.val then (isMonoK4_3 H v0 a b d).toNat else 0) +
      (if d = v0 ∧ a.val < b.val ∧ b.val < c.val ∧ c.val < v0.val then (isMonoK4_3 H v0 a b c).toNat else 0) := by
    intro a b c d
    by_cases hord : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
    · rcases hord with ⟨hab, hbc, hcd⟩
      by_cases ha : a = v0
      · subst ha
        have nb : b ≠ a := fun h => by have := congrArg Fin.val h; omega
        have nc : c ≠ a := fun h => by have := congrArg Fin.val h; omega
        have nd : d ≠ a := fun h => by have := congrArg Fin.val h; omega
        simp [hab, hbc, hcd, nb, nc, nd]
      · by_cases hb : b = v0
        · subst hb
          have nc : c ≠ b := fun h => by have := congrArg Fin.val h; omega
          have nd : d ≠ b := fun h => by have := congrArg Fin.val h; omega
          simp [hab, hbc, hcd, ha, nc, nd, Ne.symm ha, isMonoK4_3_symm01 H a b c d]
        · by_cases hc : c = v0
          · subst hc
            have nd : d ≠ c := fun h => by have := congrArg Fin.val h; omega
            have hrot : isMonoK4_3 H a b c d = isMonoK4_3 H c a b d := by
              rw [isMonoK4_3_symm12 H a b c d, isMonoK4_3_symm01 H a c b d]
            simp [hab, hbc, hcd, ha, hb, nd, Ne.symm ha, Ne.symm hb, hrot]
          · by_cases hd : d = v0
            · subst hd
              have hrot : isMonoK4_3 H a b c d = isMonoK4_3 H d a b c := by
                rw [isMonoK4_3_symm23 H a b c d, isMonoK4_3_symm12 H a b d c, isMonoK4_3_symm01 H a d b c]
              simp [hab, hbc, hcd, ha, hb, hc, Ne.symm ha, Ne.symm hb, Ne.symm hc, hrot]
            · simp [hab, hbc, hcd, ha, hb, hc, hd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd]
    · have hmain : ¬ (a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
          (v0 = a ∨ v0 = b ∨ v0 = c ∨ v0 = d)) := fun h => hord ⟨h.1, h.2.1, h.2.2.1⟩
      have c0 : ¬ (a = v0 ∧ v0.val < b.val ∧ b.val < c.val ∧ c.val < d.val) := by
        rintro ⟨rfl, h1, h2, h3⟩; exact hord ⟨h1, h2, h3⟩
      have c1 : ¬ (b = v0 ∧ a.val < v0.val ∧ v0.val < c.val ∧ c.val < d.val) := by
        rintro ⟨rfl, h1, h2, h3⟩; exact hord ⟨h1, h2, h3⟩
      have c2 : ¬ (c = v0 ∧ a.val < b.val ∧ b.val < v0.val ∧ v0.val < d.val) := by
        rintro ⟨rfl, h1, h2, h3⟩; exact hord ⟨h1, h2, h3⟩
      have c3 : ¬ (d = v0 ∧ a.val < b.val ∧ b.val < c.val ∧ c.val < v0.val) := by
        rintro ⟨rfl, h1, h2, h3⟩; exact hord ⟨h1, h2, h3⟩
      simp [hmain, c0, c1, c2, c3]
  simp only [hsp, sumFin_add]
  have col0 :
      sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
        if a = v0 ∧ v0.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoK4_3 H v0 b c d).toNat else 0)))) =
      sumFin (fun x : Fin 8 => sumFin (fun y : Fin 8 => sumFin (fun z : Fin 8 =>
        if v0.val < x.val ∧ x.val < y.val ∧ y.val < z.val then (isMonoK4_3 H v0 x y z).toNat else 0))) := by
    have h : ∀ a : Fin 8,
        sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
          if a = v0 ∧ v0.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoK4_3 H v0 b c d).toNat else 0))) =
        if a = v0 then
          sumFin (fun x : Fin 8 => sumFin (fun y : Fin 8 => sumFin (fun z : Fin 8 =>
            if v0.val < x.val ∧ x.val < y.val ∧ y.val < z.val then (isMonoK4_3 H v0 x y z).toNat else 0)))
        else 0 := fun a => by by_cases ha : a = v0; subst ha; simp; simp [ha, sumFin_const]
    rw [sumFin_congr h, sumFin_single]
  have col1 :
      sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
        if b = v0 ∧ a.val < v0.val ∧ v0.val < c.val ∧ c.val < d.val then (isMonoK4_3 H v0 a c d).toNat else 0)))) =
      sumFin (fun x : Fin 8 => sumFin (fun y : Fin 8 => sumFin (fun z : Fin 8 =>
        if x.val < v0.val ∧ v0.val < y.val ∧ y.val < z.val then (isMonoK4_3 H v0 x y z).toNat else 0))) := by
    rw [sumFin_comm]
    have h : ∀ b : Fin 8,
        sumFin (fun a : Fin 8 => sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
          if b = v0 ∧ a.val < v0.val ∧ v0.val < c.val ∧ c.val < d.val then (isMonoK4_3 H v0 a c d).toNat else 0))) =
        if b = v0 then
          sumFin (fun x : Fin 8 => sumFin (fun y : Fin 8 => sumFin (fun z : Fin 8 =>
            if x.val < v0.val ∧ v0.val < y.val ∧ y.val < z.val then (isMonoK4_3 H v0 x y z).toNat else 0)))
        else 0 := fun b => by by_cases hb : b = v0; subst hb; simp; simp [hb, sumFin_const]
    rw [sumFin_congr h, sumFin_single]
  have col2 :
      sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
        if c = v0 ∧ a.val < b.val ∧ b.val < v0.val ∧ v0.val < d.val then (isMonoK4_3 H v0 a b d).toNat else 0)))) =
      sumFin (fun x : Fin 8 => sumFin (fun y : Fin 8 => sumFin (fun z : Fin 8 =>
        if x.val < y.val ∧ y.val < v0.val ∧ v0.val < z.val then (isMonoK4_3 H v0 x y z).toNat else 0))) := by
    rw [sumFin_congr (fun a => sumFin_comm _), sumFin_comm]
    have h : ∀ c : Fin 8,
        sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun d : Fin 8 =>
          if c = v0 ∧ a.val < b.val ∧ b.val < v0.val ∧ v0.val < d.val then (isMonoK4_3 H v0 a b d).toNat else 0))) =
        if c = v0 then
          sumFin (fun x : Fin 8 => sumFin (fun y : Fin 8 => sumFin (fun z : Fin 8 =>
            if x.val < y.val ∧ y.val < v0.val ∧ v0.val < z.val then (isMonoK4_3 H v0 x y z).toNat else 0)))
        else 0 := fun c => by by_cases hc : c = v0; subst hc; simp; simp [hc, sumFin_const]
    rw [sumFin_congr h, sumFin_single]
  have col3 :
      sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
        if d = v0 ∧ a.val < b.val ∧ b.val < c.val ∧ c.val < v0.val then (isMonoK4_3 H v0 a b c).toNat else 0)))) =
      sumFin (fun x : Fin 8 => sumFin (fun y : Fin 8 => sumFin (fun z : Fin 8 =>
        if x.val < y.val ∧ y.val < z.val ∧ z.val < v0.val then (isMonoK4_3 H v0 x y z).toNat else 0))) := by
    rw [sumFin_congr (fun a => by rw [sumFin_congr (fun b => sumFin_comm _), sumFin_comm]), sumFin_comm]
    have h : ∀ d : Fin 8,
        sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 =>
          if d = v0 ∧ a.val < b.val ∧ b.val < c.val ∧ c.val < v0.val then (isMonoK4_3 H v0 a b c).toNat else 0))) =
        if d = v0 then
          sumFin (fun x : Fin 8 => sumFin (fun y : Fin 8 => sumFin (fun z : Fin 8 =>
            if x.val < y.val ∧ y.val < z.val ∧ z.val < v0.val then (isMonoK4_3 H v0 x y z).toNat else 0)))
        else 0 := fun d => by by_cases hd : d = v0; subst hd; simp; simp [hd, sumFin_const]
    rw [sumFin_congr h, sumFin_single]
  rw [col0, col1, col2, col3]
  simp only [← sumFin_add]
  have hrecomb :
      sumFin (fun x : Fin 8 => sumFin (fun y : Fin 8 => sumFin (fun z : Fin 8 =>
        (if v0.val < x.val ∧ x.val < y.val ∧ y.val < z.val then (isMonoK4_3 H v0 x y z).toNat else 0) +
        (if x.val < v0.val ∧ v0.val < y.val ∧ y.val < z.val then (isMonoK4_3 H v0 x y z).toNat else 0) +
        (if x.val < y.val ∧ y.val < v0.val ∧ v0.val < z.val then (isMonoK4_3 H v0 x y z).toNat else 0) +
        (if x.val < y.val ∧ y.val < z.val ∧ z.val < v0.val then (isMonoK4_3 H v0 x y z).toNat else 0)))) =
      sumFin (fun x : Fin 8 => if x ≠ v0 then
        sumFin (fun y : Fin 8 => if y ≠ v0 then
          sumFin (fun z : Fin 8 => if z ≠ v0 then
            (if x.val < y.val ∧ y.val < z.val then (isMonoK4_3 H v0 x y z).toNat else 0)
          else 0)
        else 0)
      else 0) := by
    apply sumFin_congr; intro x
    by_cases hx : x = v0
    · subst hx
      have h0 : ∀ y z : Fin 8,
          (if x.val < x.val ∧ x.val < y.val ∧ y.val < z.val then (isMonoK4_3 H x x y z).toNat else 0) +
          (if x.val < x.val ∧ x.val < y.val ∧ y.val < z.val then (isMonoK4_3 H x x y z).toNat else 0) +
          (if x.val < y.val ∧ y.val < x.val ∧ x.val < z.val then (isMonoK4_3 H x x y z).toNat else 0) +
          (if x.val < y.val ∧ y.val < z.val ∧ z.val < x.val then (isMonoK4_3 H x x y z).toNat else 0) = 0 := by
        intro y z
        have n1 : ¬ (x.val < x.val ∧ x.val < y.val ∧ y.val < z.val) := by omega
        have n2 : ¬ (x.val < y.val ∧ y.val < x.val ∧ x.val < z.val) := by omega
        have n3 : ¬ (x.val < y.val ∧ y.val < z.val ∧ z.val < x.val) := by omega
        simp only [n1, n2, n3, ↓reduceIte, Nat.add_zero]
      rw [sumFin_congr (fun y => by rw [sumFin_congr (h0 y), sumFin_const]), sumFin_const]
      simp
    · simp only [ne_eq, hx, not_false_eq_true, ↓reduceIte]
      apply sumFin_congr; intro y
      by_cases hy : y = v0
      · subst hy
        have h0 : ∀ z : Fin 8,
            (if y.val < x.val ∧ x.val < y.val ∧ y.val < z.val then (isMonoK4_3 H y x y z).toNat else 0) +
            (if x.val < y.val ∧ y.val < y.val ∧ y.val < z.val then (isMonoK4_3 H y x y z).toNat else 0) +
            (if x.val < y.val ∧ y.val < y.val ∧ y.val < z.val then (isMonoK4_3 H y x y z).toNat else 0) +
            (if x.val < y.val ∧ y.val < z.val ∧ z.val < y.val then (isMonoK4_3 H y x y z).toNat else 0) = 0 := by
          intro z
          have n1 : ¬ (y.val < x.val ∧ x.val < y.val ∧ y.val < z.val) := by omega
          have n2 : ¬ (x.val < y.val ∧ y.val < y.val ∧ y.val < z.val) := by omega
          have n3 : ¬ (x.val < y.val ∧ y.val < z.val ∧ z.val < y.val) := by omega
          simp only [n1, n2, n3, ↓reduceIte, Nat.add_zero]
        rw [sumFin_congr h0, sumFin_const]
        simp
      · simp only [hy, not_false_eq_true, ↓reduceIte]
        apply sumFin_congr; intro z
        by_cases hz : z = v0
        · subst hz
          have h0 :
              (if z.val < x.val ∧ x.val < y.val ∧ y.val < z.val then (isMonoK4_3 H z x y z).toNat else 0) +
              (if x.val < z.val ∧ z.val < y.val ∧ y.val < z.val then (isMonoK4_3 H z x y z).toNat else 0) +
              (if x.val < y.val ∧ y.val < z.val ∧ z.val < z.val then (isMonoK4_3 H z x y z).toNat else 0) +
              (if x.val < y.val ∧ y.val < z.val ∧ z.val < z.val then (isMonoK4_3 H z x y z).toNat else 0) = 0 := by
            have n1 : ¬ (z.val < x.val ∧ x.val < y.val ∧ y.val < z.val) := by omega
            have n2 : ¬ (x.val < z.val ∧ z.val < y.val ∧ y.val < z.val) := by omega
            have n3 : ¬ (x.val < y.val ∧ y.val < z.val ∧ z.val < z.val) := by omega
            simp only [n1, n2, n3, ↓reduceIte, Nat.add_zero]
          rw [h0]
          simp
        · simp only [hz, not_false_eq_true, ↓reduceIte]
          have nx : x.val ≠ v0.val := fun h => hx (Fin.ext h)
          have ny : y.val ≠ v0.val := fun h => hy (Fin.ext h)
          have nz : z.val ≠ v0.val := fun h => hz (Fin.ext h)
          by_cases hxy : x.val < y.val
          · by_cases hyz : y.val < z.val
            · simp only [hxy, hyz, and_self, ↓reduceIte]
              by_cases h1 : v0.val < x.val
              · have n2 : ¬ x.val < v0.val := by omega
                have n3 : ¬ y.val < v0.val := by omega
                have n4 : ¬ z.val < v0.val := by omega
                simp only [h1, n2, n3, n4, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero]
              · have p1 : x.val < v0.val := by omega
                by_cases h2 : v0.val < y.val
                · have n3 : ¬ y.val < v0.val := by omega
                  have n4 : ¬ z.val < v0.val := by omega
                  simp only [h1, p1, h2, n3, n4, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
                · have p2 : y.val < v0.val := by omega
                  by_cases h3 : v0.val < z.val
                  · have n4 : ¬ z.val < v0.val := by omega
                    simp only [h1, h2, p2, h3, n4, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
                  · have p3 : z.val < v0.val := by omega
                    simp only [h1, h2, h3, p3, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
            · have n3 : ¬ (x.val < y.val ∧ y.val < v0.val ∧ v0.val < z.val) := fun h => hyz (Nat.lt_trans h.2.1 h.2.2)
              simp only [hyz, n3, and_false, false_and, ↓reduceIte, Nat.add_zero]
          · have n2 : ¬ (x.val < v0.val ∧ v0.val < y.val ∧ y.val < z.val) := fun h => hxy (Nat.lt_trans h.1 h.2.1)
            simp only [hxy, n2, false_and, and_false, ↓reduceIte, Nat.add_zero]
  rw [hrecomb, ← sumFin_skip v0]
  unfold monoTri7
  apply sumFin_congr; intro i
  rw [← sumFin_skip v0]
  apply sumFin_congr; intro j
  rw [← sumFin_skip v0]
  apply sumFin_congr; intro k
  simp only [skipFin_lt_iff]
  by_cases hord : i.val < j.val ∧ j.val < k.val
  · have hpd3 : PairwiseDistinct3 i j k := by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> omega
    simp only [hord.1, hord.2, and_self, ↓reduceIte]
    rw [twograph8_link_mono_iff h2 v0 hpd3]
  · simp [hord]

/--
Exact Double-Counting Identity for 8-Vertex Two-Graphs:
  `4 * monoK4Count8 H = ∑_{v0 : Fin 8} monoTri7 (linkGraph8 H v0)`.
-/
theorem four_mul_monoK4_8_eq_sum_links {H : Uniform3Graph 8} (h2 : IsTwoGraph8 H) :
    4 * monoK4Count8 H = sumFin (fun v0 : Fin 8 => monoTri7 (linkGraph8 H v0)) := by
  rw [sumFin_congr (fun v0 => (monoK4_8_containing_v0_eq_link h2 v0).symm)]
  rw [sumFin_comm]
  have hmove :
      sumFin (fun a : Fin 8 => sumFin (fun v0 : Fin 8 => sumFin (fun b : Fin 8 =>
        sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
          if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
             (v0 = a ∨ v0 = b ∨ v0 = c ∨ v0 = d) then (isMonoK4_3 H a b c d).toNat else 0))))) =
      sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 =>
        sumFin (fun d : Fin 8 => sumFin (fun v0 : Fin 8 =>
          if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
             (v0 = a ∨ v0 = b ∨ v0 = c ∨ v0 = d) then (isMonoK4_3 H a b c d).toNat else 0))))) := by
    apply sumFin_congr; intro a; rw [sumFin_comm]
    apply sumFin_congr; intro b; rw [sumFin_comm]
    apply sumFin_congr; intro c; rw [sumFin_comm]
  rw [hmove]
  unfold monoK4Count8
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro a; rw [← sumFin_mul_left]
  apply sumFin_congr; intro b; rw [← sumFin_mul_left]
  apply sumFin_congr; intro c; rw [← sumFin_mul_left]
  apply sumFin_congr; intro d
  by_cases hord : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
  · rcases hord with ⟨hab, hbc, hcd⟩
    have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> omega
    have h4v :
        sumFin (fun v0 : Fin 8 =>
          if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
             (v0 = a ∨ v0 = b ∨ v0 = c ∨ v0 = d) then (isMonoK4_3 H a b c d).toNat else 0) =
        sumFin (fun v0 : Fin 8 =>
          (if v0 = a then (isMonoK4_3 H a b c d).toNat else 0) +
          (if v0 = b then (isMonoK4_3 H a b c d).toNat else 0) +
          (if v0 = c then (isMonoK4_3 H a b c d).toNat else 0) +
          (if v0 = d then (isMonoK4_3 H a b c d).toNat else 0)) := by
      apply sumFin_congr; intro v0
      by_cases h1 : v0 = a
      · subst h1; simp [hab, hbc, hcd, hne.1, hne.2.1, hne.2.2.1]
      · by_cases h2' : v0 = b
        · subst h2'; simp [hab, hbc, hcd, h1, hne.2.2.2.1, hne.2.2.2.2.1]
        · by_cases h3 : v0 = c
          · subst h3; simp [hab, hbc, hcd, h1, h2', hne.2.2.2.2.2]
          · by_cases h4' : v0 = d
            · subst h4'; simp [hab, hbc, hcd, h1, h2', h3]
            · simp [hab, hbc, hcd, h1, h2', h3, h4']
    rw [h4v, sumFin_add, sumFin_add, sumFin_add,
        sumFin_single, sumFin_single, sumFin_single, sumFin_single]
    simp [hab, hbc, hcd]; omega
  · have hn : ∀ v0 : Fin 8, ¬ (a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
        (v0 = a ∨ v0 = b ∨ v0 = c ∨ v0 = d)) := fun _ h => hord ⟨h.1, h.2.1, h.2.2.1⟩
    simp [hord, hn, sumFin_const]

/--
Analytic 8-Vertex Two-Graph Lower Bound (8/70, Paper 39 Theorem 3.4):
Every 8-vertex two-graph `H` contains at least `8` monochromatic `K_4^(3)`'s out of `70`.
-/
theorem twograph8_goodman_ge_8 (H : Uniform3Graph 8) (h2 : IsTwoGraph8 H) :
    8 ≤ monoK4Count8 H := by
  have h4 := four_mul_monoK4_8_eq_sum_links h2
  have hsum : 32 ≤ sumFin (fun v0 : Fin 8 => monoTri7 (linkGraph8 H v0)) := by
    have hle : sumFin (fun _ : Fin 8 => 4) ≤ sumFin (fun v0 : Fin 8 => monoTri7 (linkGraph8 H v0)) :=
      sumFin_le (fun v0 => goodman_lower_bound_7 (linkGraph8 H v0))
    rw [sumFin_const] at hle
    exact hle
  omega

/-! ## Sharp Exact 8-Vertex Two-Graph Minimum (`10/70`) — Unconditional Choice-Free Proof -/

/-- Canonical 8-vertex two-graph `delta(G ⊔ {7})` generated by a 7-vertex graph `G`. -/
def twoGraphOf7 (G : SimpleGraph7) : Uniform3Graph 8 where
  edge3 a b c :=
    if ha : a.val < 7 then
      if hb : b.val < 7 then
        if hc : c.val < 7 then
          G.adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ ^^ G.adj ⟨a.val, ha⟩ ⟨c.val, hc⟩ ^^ G.adj ⟨b.val, hb⟩ ⟨c.val, hc⟩
        else G.adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
      else
        if hc : c.val < 7 then G.adj ⟨a.val, ha⟩ ⟨c.val, hc⟩ else false
    else
      if hb : b.val < 7 then
        if hc : c.val < 7 then G.adj ⟨b.val, hb⟩ ⟨c.val, hc⟩ else false
      else false
  symm01 a b c := by
    by_cases ha : a.val < 7 <;> by_cases hb : b.val < 7 <;> by_cases hc : c.val < 7
    · simp only [ha, hb, hc, ↓reduceDIte]
      rw [G.symm ⟨a.val, ha⟩ ⟨b.val, hb⟩]
      cases G.adj ⟨b.val, hb⟩ ⟨a.val, ha⟩ <;> cases G.adj ⟨a.val, ha⟩ ⟨c.val, hc⟩ <;>
        cases G.adj ⟨b.val, hb⟩ ⟨c.val, hc⟩ <;> decide
    · simp only [ha, hb, hc, ↓reduceDIte]; exact G.symm _ _
    · simp [ha, hb, hc]
    · simp [ha, hb, hc]
    · simp [ha, hb, hc]
    · simp [ha, hb, hc]
    · simp only [ha, hb, ↓reduceDIte]
    · simp only [ha, hb, ↓reduceDIte]
  symm12 a b c := by
    by_cases ha : a.val < 7 <;> by_cases hb : b.val < 7 <;> by_cases hc : c.val < 7
    · simp only [ha, hb, hc, ↓reduceDIte]
      rw [G.symm ⟨b.val, hb⟩ ⟨c.val, hc⟩]
      cases G.adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ <;> cases G.adj ⟨a.val, ha⟩ ⟨c.val, hc⟩ <;>
        cases G.adj ⟨c.val, hc⟩ ⟨b.val, hb⟩ <;> decide
    · simp [ha, hb, hc]
    · simp [ha, hb, hc]
    · simp [ha, hb, hc]
    · simp only [ha, hb, hc, ↓reduceDIte]; exact G.symm _ _
    · simp [ha, hb, hc]
    · simp [ha, hb, hc]
    · simp [ha, hb, hc]

/-- Indicator for monochromatic coboundary 4-set inside `{0..6}`. -/
def isMonoQuad7 (G : SimpleGraph7) (a b c d : Fin 7) : Bool :=
  let t0 := G.adj a b ^^ G.adj a c ^^ G.adj b c
  let t1 := G.adj a b ^^ G.adj a d ^^ G.adj b d
  let t2 := G.adj a c ^^ G.adj a d ^^ G.adj c d
  let t3 := G.adj b c ^^ G.adj b d ^^ G.adj c d
  (t0 == t1) && (t0 == t2) && (t0 == t3)

/-- Direct 7-vertex formula for `monoK4Count8 (twoGraphOf7 G)`. -/
def monoK4OfG7 (G : SimpleGraph7) : Nat :=
  monoTri7 G +
  sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
    if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoQuad7 G a b c d).toNat else 0))))

theorem monoK4OfG7_congr {G1 G2 : SimpleGraph7} (h : ∀ u v : Fin 7, G1.adj u v = G2.adj u v) :
    monoK4OfG7 G1 = monoK4OfG7 G2 := by
  unfold monoK4OfG7 monoTri7 isMonoTri7 isMonoQuad7
  have h1 :
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
        if a.val < b.val ∧ b.val < c.val then ((G1.adj a b == G1.adj a c) && (G1.adj a b == G1.adj b c)).toNat else 0))) =
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
        if a.val < b.val ∧ b.val < c.val then ((G2.adj a b == G2.adj a c) && (G2.adj a b == G2.adj b c)).toNat else 0))) := by
    apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c
    rw [h a b, h a c, h b c]
  have h2 :
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
          (((G1.adj a b ^^ G1.adj a c ^^ G1.adj b c) == (G1.adj a b ^^ G1.adj a d ^^ G1.adj b d) &&
            (G1.adj a b ^^ G1.adj a c ^^ G1.adj b c) == (G1.adj a c ^^ G1.adj a d ^^ G1.adj c d) &&
            (G1.adj a b ^^ G1.adj a c ^^ G1.adj b c) == (G1.adj b c ^^ G1.adj b d ^^ G1.adj c d))).toNat
        else 0)))) =
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then
          (((G2.adj a b ^^ G2.adj a c ^^ G2.adj b c) == (G2.adj a b ^^ G2.adj a d ^^ G2.adj b d) &&
            (G2.adj a b ^^ G2.adj a c ^^ G2.adj b c) == (G2.adj a c ^^ G2.adj a d ^^ G2.adj c d) &&
            (G2.adj a b ^^ G2.adj a c ^^ G2.adj b c) == (G2.adj b c ^^ G2.adj b d ^^ G2.adj c d))).toNat
        else 0)))) := by
    apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c; apply sumFin_congr; intro d
    rw [h a b, h a c, h a d, h b c, h b d, h c d]
  rw [h1, h2]

/-- Every 8-vertex two-graph `H` has `monoK4Count8 H = monoK4OfG7 (linkGraph8 H v0)` for ANY `v0`! -/
theorem twograph8_mono_eq_monoK4OfG7 {H : Uniform3Graph 8} (h2 : IsTwoGraph8 H) (v0 : Fin 8) :
    monoK4Count8 H = monoK4OfG7 (linkGraph8 H v0) := by
  have hsplit :
      monoK4Count8 H =
      sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
           (v0 = a ∨ v0 = b ∨ v0 = c ∨ v0 = d) then (isMonoK4_3 H a b c d).toNat else 0)))) +
      sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
           a ≠ v0 ∧ b ≠ v0 ∧ c ≠ v0 ∧ d ≠ v0 then (isMonoK4_3 H a b c d).toNat else 0)))) := by
    unfold monoK4Count8
    simp only [← sumFin_add]
    apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c; apply sumFin_congr; intro d
    by_cases hord : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
    · by_cases ha : v0 = a <;> by_cases hb : v0 = b <;> by_cases hc : v0 = c <;> by_cases hd : v0 = d <;>
        simp [hord, ha, hb, hc, hd, Ne.symm]
    · have hn1 : ¬ (a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
          (v0 = a ∨ v0 = b ∨ v0 = c ∨ v0 = d)) := fun h => hord ⟨h.1, h.2.1, h.2.2.1⟩
      have hn2 : ¬ (a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
          a ≠ v0 ∧ b ≠ v0 ∧ c ≠ v0 ∧ d ≠ v0) := fun h => hord ⟨h.1, h.2.1, h.2.2.1⟩
      simp [hord, hn1, hn2]
  have htriple : ∀ i j k : Fin 7, PairwiseDistinct3 i j k →
      H.edge3 (skipFin v0 i) (skipFin v0 j) (skipFin v0 k) =
      (((linkGraph8 H v0).adj i j ^^ (linkGraph8 H v0).adj i k) ^^ (linkGraph8 H v0).adj j k) := by
    intro i j k ⟨hij, hik, hjk⟩
    have hpd4 : PairwiseDistinct4 v0 (skipFin v0 i) (skipFin v0 j) (skipFin v0 k) :=
      ⟨Ne.symm (skipFin_ne v0 i), Ne.symm (skipFin_ne v0 j), Ne.symm (skipFin_ne v0 k),
       fun h => hij (skipFin_inj v0 h), fun h => hik (skipFin_inj v0 h), fun h => hjk (skipFin_inj v0 h)⟩
    have hev := h2 v0 (skipFin v0 i) (skipFin v0 j) (skipFin v0 k) hpd4
    unfold even4Graph even4Edge at hev; dsimp only at hev
    unfold linkGraph8; simp only [hij, hik, hjk, ↓reduceIte]
    generalize H.edge3 v0 (skipFin v0 i) (skipFin v0 j) = e0 at *
    generalize H.edge3 v0 (skipFin v0 i) (skipFin v0 k) = e1 at *
    generalize H.edge3 v0 (skipFin v0 j) (skipFin v0 k) = e2 at *
    generalize H.edge3 (skipFin v0 i) (skipFin v0 j) (skipFin v0 k) = e3 at *
    cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;> simp at hev ⊢
  have hpart2 :
      sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
           a ≠ v0 ∧ b ≠ v0 ∧ c ≠ v0 ∧ d ≠ v0 then (isMonoK4_3 H a b c d).toNat else 0)))) =
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoQuad7 (linkGraph8 H v0) a b c d).toNat else 0)))) := by
    have hrew :
        sumFin (fun a : Fin 8 => sumFin (fun b : Fin 8 => sumFin (fun c : Fin 8 => sumFin (fun d : Fin 8 =>
          if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
             a ≠ v0 ∧ b ≠ v0 ∧ c ≠ v0 ∧ d ≠ v0 then (isMonoK4_3 H a b c d).toNat else 0)))) =
        sumFin (fun a : Fin 8 => if a ≠ v0 then
          sumFin (fun b : Fin 8 => if b ≠ v0 then
            sumFin (fun c : Fin 8 => if c ≠ v0 then
              sumFin (fun d : Fin 8 => if d ≠ v0 then
                (if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoK4_3 H a b c d).toNat else 0)
              else 0)
            else 0)
          else 0)
        else 0) := by
      apply sumFin_congr; intro a
      by_cases ha : a = v0
      · subst ha; simp [sumFin_const]
      · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte]
        apply sumFin_congr; intro b
        by_cases hb : b = v0
        · subst hb; simp [sumFin_const]
        · simp only [hb, not_false_eq_true, ↓reduceIte]
          apply sumFin_congr; intro c
          by_cases hc : c = v0
          · subst hc; simp [sumFin_const]
          · simp only [hc, not_false_eq_true, ↓reduceIte]
            apply sumFin_congr; intro d
            by_cases hd : d = v0
            · subst hd; simp
            · simp [hd]
    rw [hrew, ← sumFin_skip v0]
    apply sumFin_congr; intro a; rw [← sumFin_skip v0]
    apply sumFin_congr; intro b; rw [← sumFin_skip v0]
    apply sumFin_congr; intro c; rw [← sumFin_skip v0]
    apply sumFin_congr; intro d
    simp only [skipFin_lt_iff]
    by_cases hord : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
    · simp only [hord.1, hord.2.1, hord.2.2, and_self, ↓reduceIte]
      unfold isMonoK4_3 isMonoQuad7; dsimp only
      have hpd_abc : PairwiseDistinct3 a b c := by
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> omega
      have hpd_abd : PairwiseDistinct3 a b d := by
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> omega
      have hpd_acd : PairwiseDistinct3 a c d := by
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> omega
      have hpd_bcd : PairwiseDistinct3 b c d := by
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> omega
      rw [htriple a b c hpd_abc, htriple a b d hpd_abd, htriple a c d hpd_acd, htriple b c d hpd_bcd]
    · simp [hord]
  rw [hsplit, monoK4_8_containing_v0_eq_link h2 v0, hpart2]
  rfl

/-- Complementing `G` preserves `monoK4OfG7 G` identically! -/
theorem monoK4OfG7_compl (G : SimpleGraph7) :
    monoK4OfG7 G.compl = monoK4OfG7 G := by
  unfold monoK4OfG7
  have h1 : monoTri7 G.compl = monoTri7 G := by
    unfold monoTri7
    apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c
    by_cases h : a.val < b.val ∧ b.val < c.val
    · have hab : a ≠ b := fun e => by have := congrArg Fin.val e; omega
      have hac : a ≠ c := fun e => by have := congrArg Fin.val e; omega
      have hbc : b ≠ c := fun e => by have := congrArg Fin.val e; omega
      simp only [h, and_self, ↓reduceIte, isMonoTri7, SimpleGraph7.compl, hab, hac, hbc]
      cases G.adj a b <;> cases G.adj a c <;> cases G.adj b c <;> decide
    · simp [h]
  have h2 :
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoQuad7 G.compl a b c d).toNat else 0)))) =
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoQuad7 G a b c d).toNat else 0)))) := by
    apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c; apply sumFin_congr; intro d
    by_cases h : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
    · have hab : a ≠ b := fun e => by have := congrArg Fin.val e; omega
      have hac : a ≠ c := fun e => by have := congrArg Fin.val e; omega
      have had : a ≠ d := fun e => by have := congrArg Fin.val e; omega
      have hbc : b ≠ c := fun e => by have := congrArg Fin.val e; omega
      have hbd : b ≠ d := fun e => by have := congrArg Fin.val e; omega
      have hcd : c ≠ d := fun e => by have := congrArg Fin.val e; omega
      simp only [h, and_self, ↓reduceIte, isMonoQuad7, SimpleGraph7.compl, hab, hac, had, hbc, hbd, hcd]
      cases G.adj a b <;> cases G.adj a c <;> cases G.adj a d <;>
        cases G.adj b c <;> cases G.adj b d <;> cases G.adj c d <;> decide
    · simp [h]
  rw [h1, h2]

/-- Relabeling a 7-vertex simple graph by a bijection `π : Fin 7 → Fin 7`. -/
def SimpleGraph7.relabel (G : SimpleGraph7) (π : Fin 7 → Fin 7) : SimpleGraph7 where
  adj u v := G.adj (π u) (π v)
  symm u v := G.symm (π u) (π v)
  irrefl u := G.irrefl (π u)

theorem sumFin7_perm (π : Fin 7 → Fin 7) (hbij : ∀ y : Fin 7, ∃ x : Fin 7, π x = y)
    (hinj : ∀ x y : Fin 7, π x = π y → x = y) (f : Fin 7 → Nat) :
    sumFin (fun x : Fin 7 => f (π x)) = sumFin f := by
  have h1 : sumFin (fun x : Fin 7 => f (π x)) =
      sumFin (fun x : Fin 7 => sumFin (fun y : Fin 7 => if π x = y then f y else 0)) := by
    apply sumFin_congr; intro x
    have hpt : ∀ y : Fin 7, (if π x = y then f y else 0) = (if y = π x then f (π x) else 0) := by
      intro y; by_cases h : y = π x
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [sumFin_congr hpt, sumFin_single]
  rw [h1, sumFin_comm]
  apply sumFin_congr; intro y
  rcases hbij y with ⟨x0, hx0⟩
  have hpt : ∀ x : Fin 7, (if π x = y then f y else 0) = (if x = x0 then f y else 0) := by
    intro x
    by_cases h : x = x0
    · subst h; simp [hx0]
    · have hne : π x ≠ y := fun heq => h (hinj x x0 (heq.trans hx0.symm))
      simp [h, hne]
  rw [sumFin_congr hpt, sumFin_single]

/-- General 6-permutation identity for any symmetric 3-variable function on `Fin 7`. -/
private theorem six_mul_ordered3 (f : Fin 7 → Fin 7 → Fin 7 → Nat)
    (hsym01 : ∀ a b c, f a b c = f b a c)
    (hsym12 : ∀ a b c, f a b c = f a c b) :
    6 * sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
          if a.val < b.val ∧ b.val < c.val then f a b c else 0))) =
    sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
      if distinct3B a b c then f a b c else 0))) := by
  let S := sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
    if a.val < b.val ∧ b.val < c.val then f a b c else 0)))
  have hpart : ∀ a b c : Fin 7,
      (if distinct3B a b c then f a b c else 0) =
      (if a.val < b.val ∧ b.val < c.val then f a b c else 0) +
      (if a.val < c.val ∧ c.val < b.val then f a c b else 0) +
      (if b.val < a.val ∧ a.val < c.val then f b a c else 0) +
      (if b.val < c.val ∧ c.val < a.val then f b c a else 0) +
      (if c.val < a.val ∧ a.val < b.val then f c a b else 0) +
      (if c.val < b.val ∧ b.val < a.val then f c b a else 0) := by
    intro a b c
    have e1 : f a c b = f a b c := (hsym12 a b c).symm
    have e2 : f b a c = f a b c := (hsym01 a b c).symm
    have e3 : f b c a = f a b c := by rw [hsym12 b c a, hsym01 b a c]
    have e4 : f c a b = f a b c := by rw [hsym01 c a b, hsym12 a c b]
    have e5 : f c b a = f a b c := by rw [hsym01 c b a, hsym12 b c a, hsym01 b a c]
    rw [e1, e2, e3, e4, e5]
    by_cases hab : a = b
    · subst hab
      have h1 : ¬ (a.val < c.val ∧ c.val < a.val) := by omega
      simp [distinct3B, h1]
    · by_cases hac : a = c
      · subst hac
        have h1 : ¬ (a.val < b.val ∧ b.val < a.val) := by omega
        simp [distinct3B, h1]
      · by_cases hbc : b = c
        · subst hbc
          have h1 : ¬ (b.val < a.val ∧ a.val < b.val) := by omega
          simp [distinct3B, h1]
        · have nab : a.val ≠ b.val := fun h => hab (Fin.ext h)
          have nac : a.val ≠ c.val := fun h => hac (Fin.ext h)
          have nbc : b.val ≠ c.val := fun h => hbc (Fin.ext h)
          have hd : distinct3B a b c = true := distinct3B_eq_true.mpr ⟨hab, hac, hbc⟩
          simp only [hd, ↓reduceIte]
          by_cases h1 : a.val < b.val <;> by_cases h2 : b.val < c.val <;> by_cases h3 : a.val < c.val
          · have n1 : ¬ c.val < b.val := by omega
            have n2 : ¬ b.val < a.val := by omega
            have n3 : ¬ c.val < a.val := by omega
            simp only [h1, h2, n1, n2, n3, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero]
          · omega
          · have p1 : c.val < b.val := by omega
            have n1 : ¬ b.val < a.val := by omega
            have n2 : ¬ c.val < a.val := by omega
            simp only [h1, h2, h3, p1, n1, n2, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
          · have p1 : c.val < a.val := by omega
            have p2 : c.val < b.val := by omega
            have n1 : ¬ b.val < a.val := by omega
            simp only [h1, h2, h3, p1, p2, n1, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
          · have p1 : b.val < a.val := by omega
            have n1 : ¬ c.val < b.val := by omega
            have n2 : ¬ c.val < a.val := by omega
            simp only [h1, h2, h3, p1, n1, n2, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
          · have p1 : b.val < a.val := by omega
            have p2 : c.val < a.val := by omega
            have n1 : ¬ c.val < b.val := by omega
            simp only [h1, h2, h3, p1, p2, n1, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
          · omega
          · have p1 : b.val < a.val := by omega
            have p2 : c.val < b.val := by omega
            have p3 : c.val < a.val := by omega
            simp only [h1, h2, h3, p1, p2, p3, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
  simp only [hpart, sumFin_add]
  have p1 : sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
      if a.val < c.val ∧ c.val < b.val then f a c b else 0))) = S := by
    dsimp only [S]; apply sumFin_congr; intro a; rw [sumFin_comm]
  have p2 : sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
      if b.val < a.val ∧ a.val < c.val then f b a c else 0))) = S := by
    dsimp only [S]; rw [sumFin_comm]
  have p3 : sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
      if b.val < c.val ∧ c.val < a.val then f b c a else 0))) = S := by
    dsimp only [S]; rw [sumFin_comm]; apply sumFin_congr; intro b; rw [sumFin_comm]
  have p4 : sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
      if c.val < a.val ∧ a.val < b.val then f c a b else 0))) = S := by
    dsimp only [S]; rw [sumFin_congr (fun a => sumFin_comm _), sumFin_comm]
  have p5 : sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
      if c.val < b.val ∧ b.val < a.val then f c b a else 0))) = S := by
    dsimp only [S]; rw [sumFin_congr (fun a => sumFin_comm _), sumFin_comm]
    apply sumFin_congr; intro c; rw [sumFin_comm]
  rw [p1, p2, p3, p4, p5]; dsimp only [S]; omega

/-- General 24-permutation identity (`4 * 6 = 24`) for any symmetric 4-variable function on `Fin 7`! -/
private theorem twentyfour_mul_ordered4 (f : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Nat)
    (hsym01 : ∀ a b c d, f a b c d = f b a c d)
    (hsym12 : ∀ a b c d, f a b c d = f a c b d)
    (hsym23 : ∀ a b c d, f a b c d = f a b d c) :
    24 * sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
          if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then f a b c d else 0)))) =
    sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
      if distinct4B a b c d then f a b c d else 0)))) := by
  let S4 := sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
    if a.val < b.val ∧ a.val < c.val ∧ a.val < d.val ∧ distinct3B b c d = true then f a b c d else 0))))
  -- Step 1: Split distinct 4-tuples into 4 disjoint cases by minimum element → `4 * S4`!
  have h4 :
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if distinct4B a b c d then f a b c d else 0)))) = 4 * S4 := by
    have hsym02 : ∀ a b c d, f a b c d = f c b a d := fun a b c d => by rw [hsym01, hsym12, hsym01]
    have hsym03 : ∀ a b c d, f a b c d = f d b c a := fun a b c d => by rw [hsym02, hsym23, hsym02]
    have hpart : ∀ a b c d : Fin 7,
        (if distinct4B a b c d then f a b c d else 0) =
        (if a.val < b.val ∧ a.val < c.val ∧ a.val < d.val ∧ distinct3B b c d = true then f a b c d else 0) +
        (if b.val < a.val ∧ b.val < c.val ∧ b.val < d.val ∧ distinct3B a c d = true then f b a c d else 0) +
        (if c.val < b.val ∧ c.val < a.val ∧ c.val < d.val ∧ distinct3B b a d = true then f c b a d else 0) +
        (if d.val < b.val ∧ d.val < c.val ∧ d.val < a.val ∧ distinct3B b c a = true then f d b c a else 0) := by
      intro a b c d
      rw [← hsym01 a b c d, ← hsym02 a b c d, ← hsym03 a b c d]
      cases h4b : distinct4B a b c d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hf1 : ¬ (a.val < b.val ∧ a.val < c.val ∧ a.val < d.val ∧ distinct3B b c d = true) := by
          rintro ⟨h1, h2, h3, hd3⟩
          have ⟨hbc, hbd, hcd⟩ := distinct3B_eq_true.mp hd3
          have ht : distinct4B a b c d = true := distinct4B_eq_true.mpr
            ⟨fun h => by rw [h] at h1; exact Nat.lt_irrefl _ h1,
             fun h => by rw [h] at h2; exact Nat.lt_irrefl _ h2,
             fun h => by rw [h] at h3; exact Nat.lt_irrefl _ h3, hbc, hbd, hcd⟩
          rw [h4b] at ht; cases ht
        have hf2 : ¬ (b.val < a.val ∧ b.val < c.val ∧ b.val < d.val ∧ distinct3B a c d = true) := by
          rintro ⟨h1, h2, h3, hd3⟩
          have ⟨hac, had, hcd⟩ := distinct3B_eq_true.mp hd3
          have ht : distinct4B a b c d = true := distinct4B_eq_true.mpr
            ⟨fun h => by rw [h] at h1; exact Nat.lt_irrefl _ h1,
             hac, had,
             fun h => by rw [h] at h2; exact Nat.lt_irrefl _ h2,
             fun h => by rw [h] at h3; exact Nat.lt_irrefl _ h3, hcd⟩
          rw [h4b] at ht; cases ht
        have hf3 : ¬ (c.val < b.val ∧ c.val < a.val ∧ c.val < d.val ∧ distinct3B b a d = true) := by
          rintro ⟨h1, h2, h3, hd3⟩
          have ⟨hba, hbd, had⟩ := distinct3B_eq_true.mp hd3
          have ht : distinct4B a b c d = true := distinct4B_eq_true.mpr
            ⟨Ne.symm hba,
             fun h => by rw [h] at h2; exact Nat.lt_irrefl _ h2,
             had,
             fun h => by rw [h] at h1; exact Nat.lt_irrefl _ h1,
             hbd,
             fun h => by rw [h] at h3; exact Nat.lt_irrefl _ h3⟩
          rw [h4b] at ht; cases ht
        have hf4 : ¬ (d.val < b.val ∧ d.val < c.val ∧ d.val < a.val ∧ distinct3B b c a = true) := by
          rintro ⟨h1, h2, h3, hd3⟩
          have ⟨hbc, hba, hca⟩ := distinct3B_eq_true.mp hd3
          have ht : distinct4B a b c d = true := distinct4B_eq_true.mpr
            ⟨Ne.symm hba, Ne.symm hca,
             fun h => by rw [h] at h3; exact Nat.lt_irrefl _ h3,
             hbc,
             fun h => by rw [h] at h1; exact Nat.lt_irrefl _ h1,
             fun h => by rw [h] at h2; exact Nat.lt_irrefl _ h2⟩
          rw [h4b] at ht; cases ht
        simp [hf1, hf2, hf3, hf4]
      · have ⟨hab, hac, had, hbc, hbd, hcd⟩ := distinct4B_eq_true.mp h4b
        have d1 : distinct3B b c d = true := distinct3B_eq_true.mpr ⟨hbc, hbd, hcd⟩
        have d2 : distinct3B a c d = true := distinct3B_eq_true.mpr ⟨hac, had, hcd⟩
        have d3 : distinct3B b a d = true := distinct3B_eq_true.mpr ⟨Ne.symm hab, hbd, had⟩
        have d4 : distinct3B b c a = true := distinct3B_eq_true.mpr ⟨hbc, Ne.symm hab, Ne.symm hac⟩
        have nab : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have nac : a.val ≠ c.val := fun h => hac (Fin.ext h)
        have nad : a.val ≠ d.val := fun h => had (Fin.ext h)
        have nbc : b.val ≠ c.val := fun h => hbc (Fin.ext h)
        have nbd : b.val ≠ d.val := fun h => hbd (Fin.ext h)
        have ncd : c.val ≠ d.val := fun h => hcd (Fin.ext h)
        simp only [d1, d2, d3, d4, and_true, ↓reduceIte]
        by_cases h_ab : a.val < b.val
        · have n_ba : ¬ b.val < a.val := by omega
          by_cases h_cd : c.val < d.val
          · have n_dc : ¬ d.val < c.val := by omega
            by_cases h_ac : a.val < c.val
            · have p_ad : a.val < d.val := by omega
              have n_ca : ¬ c.val < a.val := by omega
              simp only [h_ab, h_ac, p_ad, n_ba, n_ca, n_dc, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero]
            · have p_ca : c.val < a.val := by omega
              have p_cb : c.val < b.val := by omega
              simp only [h_ac, n_ba, p_cb, p_ca, h_cd, n_dc, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
          · have p_dc : d.val < c.val := by omega
            by_cases h_ad : a.val < d.val
            · have p_ac : a.val < c.val := by omega
              have n_da : ¬ d.val < a.val := by omega
              simp only [h_ab, p_ac, h_ad, n_ba, h_cd, n_da, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero]
            · have p_da : d.val < a.val := by omega
              have p_db : d.val < b.val := by omega
              simp only [h_ad, n_ba, h_cd, p_db, p_dc, p_da, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
        · have p_ba : b.val < a.val := by omega
          by_cases h_cd : c.val < d.val
          · have n_dc : ¬ d.val < c.val := by omega
            by_cases h_bc : b.val < c.val
            · have p_bd : b.val < d.val := by omega
              have n_cb : ¬ c.val < b.val := by omega
              simp only [h_ab, p_ba, h_bc, p_bd, n_cb, n_dc, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
            · have p_cb : c.val < b.val := by omega
              have p_ca : c.val < a.val := by omega
              simp only [h_ab, h_bc, p_cb, p_ca, h_cd, n_dc, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
          · have p_dc : d.val < c.val := by omega
            by_cases h_bd : b.val < d.val
            · have p_bc : b.val < c.val := by omega
              have n_db : ¬ d.val < b.val := by omega
              simp only [h_ab, p_ba, p_bc, h_bd, h_cd, n_db, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
            · have p_db : d.val < b.val := by omega
              have p_da : d.val < a.val := by omega
              simp only [h_ab, h_bd, h_cd, p_db, p_dc, p_da, and_self, false_and, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
    simp only [hpart, sumFin_add]
    have p1 : sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if b.val < a.val ∧ b.val < c.val ∧ b.val < d.val ∧ distinct3B a c d = true then f b a c d else 0)))) = S4 := by
      dsimp only [S4]; rw [sumFin_comm]
    have p2 : sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if c.val < b.val ∧ c.val < a.val ∧ c.val < d.val ∧ distinct3B b a d = true then f c b a d else 0)))) = S4 := by
      dsimp only [S4]
      rw [sumFin_congr (fun a => sumFin_comm _), sumFin_comm]
      apply sumFin_congr; intro c; rw [sumFin_comm]
    have p3 : sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if d.val < b.val ∧ d.val < c.val ∧ d.val < a.val ∧ distinct3B b c a = true then f d b c a else 0)))) = S4 := by
      dsimp only [S4]
      rw [sumFin_congr (fun a => by rw [sumFin_congr (fun b => sumFin_comm _), sumFin_comm]), sumFin_comm]
      apply sumFin_congr; intro d; rw [sumFin_comm]
      apply sumFin_congr; intro b; rw [sumFin_comm]
    rw [p1, p2, p3]; dsimp only [S4]; omega
  -- Step 2: For each fixed `a`, apply `six_mul_ordered3` to `(b, c, d)` → `S4 = 6 * Q`!
  have h6 : S4 = 6 * sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
      if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then f a b c d else 0)))) := by
    dsimp only [S4]
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro a
    let g : Fin 7 → Fin 7 → Fin 7 → Nat := fun b c d =>
      if a.val < b.val ∧ a.val < c.val ∧ a.val < d.val then f a b c d else 0
    have hg01 : ∀ b c d, g b c d = g c b d := by
      intro b c d; dsimp only [g]; rw [hsym12 a b c d]
      by_cases h1 : a.val < b.val <;> by_cases h2 : a.val < c.val <;> by_cases h3 : a.val < d.val <;> simp [h1, h2, h3]
    have hg12 : ∀ b c d, g b c d = g b d c := by
      intro b c d; dsimp only [g]; rw [hsym23 a b c d]
      by_cases h1 : a.val < b.val <;> by_cases h2 : a.val < c.val <;> by_cases h3 : a.val < d.val <;> simp [h1, h2, h3]
    have h6g := six_mul_ordered3 g hg01 hg12
    have hL :
        sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
          if a.val < b.val ∧ a.val < c.val ∧ a.val < d.val ∧ distinct3B b c d = true then f a b c d else 0))) =
        sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
          if distinct3B b c d then g b c d else 0))) := by
      apply sumFin_congr; intro b; apply sumFin_congr; intro c; apply sumFin_congr; intro d
      dsimp only [g]
      cases distinct3B b c d <;> by_cases h : a.val < b.val ∧ a.val < c.val ∧ a.val < d.val <;> simp [h]
    have hR :
        sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
          if b.val < c.val ∧ c.val < d.val then g b c d else 0))) =
        sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
          if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then f a b c d else 0))) := by
      apply sumFin_congr; intro b; apply sumFin_congr; intro c; apply sumFin_congr; intro d
      dsimp only [g]
      by_cases h1 : b.val < c.val ∧ c.val < d.val
      · by_cases h2 : a.val < b.val
        · have h3 : a.val < c.val := Nat.lt_trans h2 h1.1
          have h4' : a.val < d.val := Nat.lt_trans h3 h1.2
          simp [h1, h2, h3, h4']
        · simp [h1, h2]
      · simp [h1]
    rw [hL, ← h6g, hR]
  rw [h4, h6]; omega

theorem monoTri7_relabel (G : SimpleGraph7) (π : Fin 7 → Fin 7)
    (hbij : ∀ y : Fin 7, ∃ x : Fin 7, π x = y) (hinj : ∀ x y : Fin 7, π x = π y → x = y) :
    monoTri7 (G.relabel π) = monoTri7 G := by
  have hsym : ∀ H : SimpleGraph7,
      (∀ a b c, (isMonoTri7 H a b c).toNat = (isMonoTri7 H b a c).toNat) ∧
      (∀ a b c, (isMonoTri7 H a b c).toNat = (isMonoTri7 H a c b).toNat) := by
    intro H; constructor
    · intro a b c; congr 1; unfold isMonoTri7; rw [H.symm a b]
      cases H.adj b a <;> cases H.adj a c <;> cases H.adj b c <;> decide
    · intro a b c; congr 1; unfold isMonoTri7; rw [H.symm b c]
      cases H.adj a b <;> cases H.adj a c <;> cases H.adj c b <;> decide
  have h1 := six_mul_ordered3 (fun a b c => (isMonoTri7 (G.relabel π) a b c).toNat) (hsym _).1 (hsym _).2
  have h2 := six_mul_ordered3 (fun a b c => (isMonoTri7 G a b c).toNat) (hsym _).1 (hsym _).2
  have hd : ∀ a b c : Fin 7, distinct3B a b c = distinct3B (π a) (π b) (π c) := by
    intro a b c
    cases ha : distinct3B a b c <;> cases hb : distinct3B (π a) (π b) (π c) <;> try rfl
    · exfalso; have ⟨p1, p2, p3⟩ := distinct3B_eq_true.mp hb
      have ht : distinct3B a b c = true := distinct3B_eq_true.mpr
        ⟨fun h => p1 (congrArg π h), fun h => p2 (congrArg π h), fun h => p3 (congrArg π h)⟩
      rw [ha] at ht; cases ht
    · exfalso; have ⟨p1, p2, p3⟩ := distinct3B_eq_true.mp ha
      have ht : distinct3B (π a) (π b) (π c) = true := distinct3B_eq_true.mpr
        ⟨fun h => p1 (hinj _ _ h), fun h => p2 (hinj _ _ h), fun h => p3 (hinj _ _ h)⟩
      rw [hb] at ht; cases ht
  have hord :
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
        if distinct3B a b c then (isMonoTri7 (G.relabel π) a b c).toNat else 0))) =
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
        if distinct3B a b c then (isMonoTri7 G a b c).toNat else 0))) := by
    have hpt : ∀ a b c : Fin 7,
        (if distinct3B a b c then (isMonoTri7 (G.relabel π) a b c).toNat else 0) =
        (if distinct3B (π a) (π b) (π c) then (isMonoTri7 G (π a) (π b) (π c)).toNat else 0) :=
      fun a b c => by rw [hd a b c]; rfl
    simp only [hpt]
    have hstep1 : ∀ a : Fin 7,
        sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
          if distinct3B (π a) (π b) (π c) then (isMonoTri7 G (π a) (π b) (π c)).toNat else 0)) =
        sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
          if distinct3B (π a) b c then (isMonoTri7 G (π a) b c).toNat else 0)) := by
      intro a
      rw [sumFin_congr (fun b => sumFin7_perm π hbij hinj (fun c =>
            if distinct3B (π a) (π b) c then (isMonoTri7 G (π a) (π b) c).toNat else 0))]
      exact sumFin7_perm π hbij hinj (fun b => sumFin (fun c =>
        if distinct3B (π a) b c then (isMonoTri7 G (π a) b c).toNat else 0))
    rw [sumFin_congr hstep1]
    exact sumFin7_perm π hbij hinj (fun a => sumFin (fun b => sumFin (fun c =>
      if distinct3B a b c then (isMonoTri7 G a b c).toNat else 0)))
  unfold monoTri7
  omega

/-- Relabeling `G` by ANY bijection `π : Fin 7 → Fin 7` preserves `monoK4OfG7`! -/
theorem monoK4OfG7_relabel (G : SimpleGraph7) (π : Fin 7 → Fin 7)
    (hbij : ∀ y : Fin 7, ∃ x : Fin 7, π x = y) (hinj : ∀ x y : Fin 7, π x = π y → x = y) :
    monoK4OfG7 (G.relabel π) = monoK4OfG7 G := by
  unfold monoK4OfG7
  rw [monoTri7_relabel G π hbij hinj]
  suffices hq :
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoQuad7 (G.relabel π) a b c d).toNat else 0)))) =
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoQuad7 G a b c d).toNat else 0)))) by
    rw [hq]
  have hsym : ∀ H : SimpleGraph7,
      (∀ a b c d, (isMonoQuad7 H a b c d).toNat = (isMonoQuad7 H b a c d).toNat) ∧
      (∀ a b c d, (isMonoQuad7 H a b c d).toNat = (isMonoQuad7 H a c b d).toNat) ∧
      (∀ a b c d, (isMonoQuad7 H a b c d).toNat = (isMonoQuad7 H a b d c).toNat) := by
    intro H; refine ⟨?_, ?_, ?_⟩
    · intro a b c d; congr 1; unfold isMonoQuad7; rw [H.symm a b]
      cases H.adj b a <;> cases H.adj a c <;> cases H.adj a d <;>
        cases H.adj b c <;> cases H.adj b d <;> cases H.adj c d <;> decide
    · intro a b c d; congr 1; unfold isMonoQuad7; rw [H.symm b c]
      cases H.adj a b <;> cases H.adj a c <;> cases H.adj a d <;>
        cases H.adj c b <;> cases H.adj b d <;> cases H.adj c d <;> decide
    · intro a b c d; congr 1; unfold isMonoQuad7; rw [H.symm c d]
      cases H.adj a b <;> cases H.adj a c <;> cases H.adj a d <;>
        cases H.adj b c <;> cases H.adj b d <;> cases H.adj d c <;> decide
  have h1 := twentyfour_mul_ordered4 (fun a b c d => (isMonoQuad7 (G.relabel π) a b c d).toNat)
    (hsym _).1 (hsym _).2.1 (hsym _).2.2
  have h2 := twentyfour_mul_ordered4 (fun a b c d => (isMonoQuad7 G a b c d).toNat)
    (hsym _).1 (hsym _).2.1 (hsym _).2.2
  have hd : ∀ a b c d : Fin 7, distinct4B a b c d = distinct4B (π a) (π b) (π c) (π d) := by
    intro a b c d
    cases ha : distinct4B a b c d <;> cases hb : distinct4B (π a) (π b) (π c) (π d) <;> try rfl
    · exfalso; have ⟨p1, p2, p3, p4, p5, p6⟩ := distinct4B_eq_true.mp hb
      have ht : distinct4B a b c d = true := distinct4B_eq_true.mpr
        ⟨fun h => p1 (congrArg π h), fun h => p2 (congrArg π h), fun h => p3 (congrArg π h),
         fun h => p4 (congrArg π h), fun h => p5 (congrArg π h), fun h => p6 (congrArg π h)⟩
      rw [ha] at ht; cases ht
    · exfalso; have ⟨p1, p2, p3, p4, p5, p6⟩ := distinct4B_eq_true.mp ha
      have ht : distinct4B (π a) (π b) (π c) (π d) = true := distinct4B_eq_true.mpr
        ⟨fun h => p1 (hinj _ _ h), fun h => p2 (hinj _ _ h), fun h => p3 (hinj _ _ h),
         fun h => p4 (hinj _ _ h), fun h => p5 (hinj _ _ h), fun h => p6 (hinj _ _ h)⟩
      rw [hb] at ht; cases ht
  have hord :
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if distinct4B a b c d then (isMonoQuad7 (G.relabel π) a b c d).toNat else 0)))) =
      sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if distinct4B a b c d then (isMonoQuad7 G a b c d).toNat else 0)))) := by
    have hpt : ∀ a b c d : Fin 7,
        (if distinct4B a b c d then (isMonoQuad7 (G.relabel π) a b c d).toNat else 0) =
        (if distinct4B (π a) (π b) (π c) (π d) then (isMonoQuad7 G (π a) (π b) (π c) (π d)).toNat else 0) :=
      fun a b c d => by rw [hd a b c d]; rfl
    simp only [hpt]
    have hstep1 : ∀ a b : Fin 7,
        sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
          if distinct4B (π a) (π b) (π c) (π d) then (isMonoQuad7 G (π a) (π b) (π c) (π d)).toNat else 0)) =
        sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
          if distinct4B (π a) (π b) c d then (isMonoQuad7 G (π a) (π b) c d).toNat else 0)) := by
      intro a b
      rw [sumFin_congr (fun c => sumFin7_perm π hbij hinj (fun d =>
            if distinct4B (π a) (π b) (π c) d then (isMonoQuad7 G (π a) (π b) (π c) d).toNat else 0))]
      exact sumFin7_perm π hbij hinj (fun c => sumFin (fun d =>
        if distinct4B (π a) (π b) c d then (isMonoQuad7 G (π a) (π b) c d).toNat else 0))
    have hstep2 : ∀ a : Fin 7,
        sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
          if distinct4B (π a) (π b) (π c) (π d) then (isMonoQuad7 G (π a) (π b) (π c) (π d)).toNat else 0))) =
        sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
          if distinct4B (π a) b c d then (isMonoQuad7 G (π a) b c d).toNat else 0))) := by
      intro a
      rw [sumFin_congr (hstep1 a)]
      exact sumFin7_perm π hbij hinj (fun b => sumFin (fun c => sumFin (fun d =>
        if distinct4B (π a) b c d then (isMonoQuad7 G (π a) b c d).toNat else 0)))
    rw [sumFin_congr hstep2]
    exact sumFin7_perm π hbij hinj (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun d =>
      if distinct4B a b c d then (isMonoQuad7 G a b c d).toNat else 0))))
  omega

/-- Fast canonical 7-vertex graph with vertex 6 adjacent exclusively to `{0, 1}`. -/
def adjFromCanonical (e01 : Bool) (s0 s1 m : Nat) (u v : Fin 7) : Bool :=
  let a := if u.val < v.val then u.val else v.val
  let b := if u.val < v.val then v.val else u.val
  if a == b then false
  else match a, b with
  | 0, 1 => e01
  | 0, 2 => ((s0 >>> 0) &&& 1) == 1
  | 0, 3 => ((s0 >>> 1) &&& 1) == 1
  | 0, 4 => ((s0 >>> 2) &&& 1) == 1
  | 0, 5 => ((s0 >>> 3) &&& 1) == 1
  | 0, 6 => true
  | 1, 2 => ((s1 >>> 0) &&& 1) == 1
  | 1, 3 => ((s1 >>> 1) &&& 1) == 1
  | 1, 4 => ((s1 >>> 2) &&& 1) == 1
  | 1, 5 => ((s1 >>> 3) &&& 1) == 1
  | 1, 6 => true
  | 2, 3 => ((m >>> 0) &&& 1) == 1
  | 2, 4 => ((m >>> 1) &&& 1) == 1
  | 2, 5 => ((m >>> 2) &&& 1) == 1
  | 3, 4 => ((m >>> 3) &&& 1) == 1
  | 3, 5 => ((m >>> 4) &&& 1) == 1
  | 4, 5 => ((m >>> 5) &&& 1) == 1
  | _, _ => false

def canonicalGraph7 (e01 : Bool) (s0 s1 m : Nat) : SimpleGraph7 where
  adj := adjFromCanonical e01 s0 s1 m
  symm u v := by
    unfold adjFromCanonical
    by_cases huv : u = v
    · subst huv; rfl
    · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      by_cases hlt : u.val < v.val
      · have hgt : ¬ v.val < u.val := by omega
        simp only [hlt, hgt, ↓reduceIte]
      · have hgt : v.val < u.val := by omega
        simp only [hlt, hgt, ↓reduceIte]
  irrefl u := by
    rcases u with ⟨u, hu⟩
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

/-- Fast direct check that `deg(2) = deg(3) = deg(4) = deg(5) = 3` for `(s0, s1, m)`. -/
def hasDeg3On2345 (s0 s1 m : Nat) : Bool :=
  let b (x k : Nat) : Nat := (x >>> k) &&& 1
  let d2 := b s0 0 + b s1 0 + b m 0 + b m 1 + b m 2
  let d3 := b s0 1 + b s1 1 + b m 0 + b m 3 + b m 4
  let d4 := b s0 2 + b s1 2 + b m 1 + b m 3 + b m 5
  let d5 := b s0 3 + b s1 3 + b m 2 + b m 4 + b m 5
  (d2 == 3) && (d3 == 3) && (d4 == 3) && (d5 == 3)

/-- Explicit 35-triple and 35-quad expansion for `monoK4OfG7` (zero nested-sum overhead!). -/
def orderedTriSum7 (f : Fin 7 → Fin 7 → Fin 7 → Nat) : Nat :=
  f 0 1 2 + f 0 1 3 + f 0 1 4 + f 0 1 5 + f 0 1 6 +
  f 0 2 3 + f 0 2 4 + f 0 2 5 + f 0 2 6 +
  f 0 3 4 + f 0 3 5 + f 0 3 6 + f 0 4 5 + f 0 4 6 + f 0 5 6 +
  f 1 2 3 + f 1 2 4 + f 1 2 5 + f 1 2 6 +
  f 1 3 4 + f 1 3 5 + f 1 3 6 + f 1 4 5 + f 1 4 6 + f 1 5 6 +
  f 2 3 4 + f 2 3 5 + f 2 3 6 + f 2 4 5 + f 2 4 6 + f 2 5 6 +
  f 3 4 5 + f 3 4 6 + f 3 5 6 + f 4 5 6

def orderedQuadSum7 (f : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Nat) : Nat :=
  f 0 1 2 3 + f 0 1 2 4 + f 0 1 2 5 + f 0 1 2 6 +
  f 0 1 3 4 + f 0 1 3 5 + f 0 1 3 6 + f 0 1 4 5 + f 0 1 4 6 + f 0 1 5 6 +
  f 0 2 3 4 + f 0 2 3 5 + f 0 2 3 6 + f 0 2 4 5 + f 0 2 4 6 + f 0 2 5 6 +
  f 0 3 4 5 + f 0 3 4 6 + f 0 3 5 6 + f 0 4 5 6 +
  f 1 2 3 4 + f 1 2 3 5 + f 1 2 3 6 + f 1 2 4 5 + f 1 2 4 6 + f 1 2 5 6 +
  f 1 3 4 5 + f 1 3 4 6 + f 1 3 5 6 + f 1 4 5 6 +
  f 2 3 4 5 + f 2 3 4 6 + f 2 3 5 6 + f 2 4 5 6 + f 3 4 5 6

private theorem sumFin7_eq (g : Fin 7 → Nat) :
    sumFin g = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := by
  simp [sumFin, sumFinAux]

private theorem fin7_vals :
    (0 : Fin 7).val = 0 ∧ (1 : Fin 7).val = 1 ∧ (2 : Fin 7).val = 2 ∧
    (3 : Fin 7).val = 3 ∧ (4 : Fin 7).val = 4 ∧ (5 : Fin 7).val = 5 ∧ (6 : Fin 7).val = 6 := by
  decide

private theorem sumFin_orderedTri7 (f : Fin 7 → Fin 7 → Fin 7 → Nat) :
    sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 =>
      if a.val < b.val ∧ b.val < c.val then f a b c else 0))) = orderedTriSum7 f := by
  unfold orderedTriSum7
  simp only [sumFin7_eq, fin7_vals.1, fin7_vals.2.1, fin7_vals.2.2.1, fin7_vals.2.2.2.1,
    fin7_vals.2.2.2.2.1, fin7_vals.2.2.2.2.2.1, fin7_vals.2.2.2.2.2.2]
  simp [Nat.add_zero, Nat.zero_add]
  omega

private theorem sumFin_orderedQuad7 (f : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Nat) :
    sumFin (fun a : Fin 7 => sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
      if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then f a b c d else 0)))) = orderedQuadSum7 f := by
  have hfixed : ∀ a : Fin 7,
      sumFin (fun b : Fin 7 => sumFin (fun c : Fin 7 => sumFin (fun d : Fin 7 =>
        if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then f a b c d else 0))) =
      orderedTriSum7 (fun b c d => if a.val < b.val then f a b c d else 0) := by
    intro a
    rw [← sumFin_orderedTri7]
    apply sumFin_congr; intro b; apply sumFin_congr; intro c; apply sumFin_congr; intro d
    by_cases h1 : a.val < b.val <;> by_cases h2 : b.val < c.val ∧ c.val < d.val <;> simp [h1, h2]
  rw [sumFin_congr hfixed, sumFin7_eq]
  unfold orderedTriSum7 orderedQuadSum7
  simp only [fin7_vals.1, fin7_vals.2.1, fin7_vals.2.2.1, fin7_vals.2.2.2.1,
    fin7_vals.2.2.2.2.1, fin7_vals.2.2.2.2.2.1, fin7_vals.2.2.2.2.2.2]
  simp [Nat.add_zero, Nat.zero_add]
  omega

/-- Fast direct computation of `monoK4OfG7` on canonical `(e01, s0, s1, m)` (matches `orderedTriSum7 + orderedQuadSum7`!). -/
def fastMonoK4Canonical (e01 : Bool) (s0 s1 m : Nat) : Nat :=
  let G := canonicalGraph7 e01 s0 s1 m
  orderedTriSum7 (fun a b c => (isMonoTri7 G a b c).toNat) +
  orderedQuadSum7 (fun a b c d => (isMonoQuad7 G a b c d).toNat)

/-- Exact 1-line equivalence between `fastMonoK4Canonical` and `monoK4OfG7 (canonicalGraph7 ...)`. -/
theorem fastMonoK4Canonical_eq (e01 : Bool) (s0 s1 m : Nat) :
    fastMonoK4Canonical e01 s0 s1 m = monoK4OfG7 (canonicalGraph7 e01 s0 s1 m) := by
  unfold fastMonoK4Canonical monoK4OfG7 monoTri7
  rw [sumFin_orderedTri7, sumFin_orderedQuad7]

/-- Valid 4-bit masks of weight 1 (`e01 = true`) and weight 2 (`e01 = false`). -/
def weight1Masks4 : List Nat := [1, 2, 4, 8]
def weight2Masks4 : List Nat := [3, 5, 6, 9, 10, 12]

/-- Binary-tree checker over `m ∈ [0, 64)` (depth 6). -/
def check64 (base : Nat) : (d : Nat) → (Nat → Bool) → Bool
  | 0, P => P base
  | d + 1, P => check64 base d P && check64 (base + 2 ^ d) d P

theorem check64_sound :
    ∀ (d base : Nat) (P : Nat → Bool),
      check64 base d P = true →
      ∀ k : Nat, base ≤ k → k < base + 2 ^ d → P k = true := by
  intro d
  induction d with
  | zero =>
    intro base P h k hlo hhi
    unfold check64 at h
    have : k = base := by omega
    rw [this]; exact h
  | succ m ih =>
    intro base P h k hlo hhi
    unfold check64 at h
    have hsp : check64 base m P = true ∧ check64 (base + 2 ^ m) m P = true := by
      cases h1 : check64 base m P <;> cases h2 : check64 (base + 2 ^ m) m P <;> simp [h1, h2] at h ⊢
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    by_cases hlt : k < base + 2 ^ m
    · exact ih base P hsp.1 k hlo hlt
    · exact ih (base + 2 ^ m) P hsp.2 k (by omega) (by omega)

/--
Core Kernel Check of All 54 Labeled Degree-(2,2,3,3,3,3) Graphs (ZERO `native_decide`):
Every canonical 7-vertex graph with `deg(6)=2` (neighbors `0, 1`) and `deg(0..5) = 3`
yields an 8-vertex two-graph with `monoK4OfG7 >= 11` (strictly above 10!).
-/
theorem all_deg223333_canonical_ge_11 :
    (∀ s0 ∈ weight1Masks4, ∀ s1 ∈ weight1Masks4, ∀ m : Fin 64,
      hasDeg3On2345 s0 s1 m.val = true → 11 ≤ fastMonoK4Canonical true s0 s1 m.val) ∧
    (∀ s0 ∈ weight2Masks4, ∀ s1 ∈ weight2Masks4, ∀ m : Fin 64,
      hasDeg3On2345 s0 s1 m.val = true → 11 ≤ fastMonoK4Canonical false s0 s1 m.val) := by
  have hT :
      weight1Masks4.all (fun s0 =>
        weight1Masks4.all (fun s1 =>
          check64 0 6 (fun m => !hasDeg3On2345 s0 s1 m || decide (11 ≤ fastMonoK4Canonical true s0 s1 m)))) = true := by
    decide
  have hF :
      weight2Masks4.all (fun s0 =>
        weight2Masks4.all (fun s1 =>
          check64 0 6 (fun m => !hasDeg3On2345 s0 s1 m || decide (11 ≤ fastMonoK4Canonical false s0 s1 m)))) = true := by
    decide
  constructor
  · intro s0 hs0 s1 hs1 m hdeg
    have h1 := List.all_eq_true.mp hT s0 hs0
    have h2 := List.all_eq_true.mp h1 s1 hs1
    have h3 := check64_sound 6 0 _ h2 m.val (Nat.zero_le _) m.isLt
    simp [hdeg] at h3
    exact h3
  · intro s0 hs0 s1 hs1 m hdeg
    have h1 := List.all_eq_true.mp hF s0 hs0
    have h2 := List.all_eq_true.mp h1 s1 hs1
    have h3 := check64_sound 6 0 _ h2 m.val (Nat.zero_le _) m.isLt
    simp [hdeg] at h3
    exact h3

private theorem exists_relabel_canonical (w n0 n1 : Fin 7) (hpd : PairwiseDistinct3 w n0 n1) :
    ∃ π : Fin 7 → Fin 7,
      (∀ y : Fin 7, ∃ x : Fin 7, π x = y) ∧
      (∀ x y : Fin 7, π x = π y → x = y) ∧
      π 6 = w ∧ π 0 = n0 ∧ π 1 = n1 := by
  let rem : List (Fin 7) :=
    ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).filter (fun u => decide (u ≠ w) && decide (u ≠ n0) && decide (u ≠ n1))
  have hlen : rem.length = 4 := by
    have hall :
        ∀ (a b c : Fin 7), PairwiseDistinct3 a b c →
          (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).filter
            (fun u => decide (u ≠ a) && decide (u ≠ b) && decide (u ≠ c))).length = 4 := by
      have hchk :
          allFin (fun a : Fin 7 => allFin (fun b : Fin 7 => allFin (fun c : Fin 7 =>
            !distinct3B a b c ||
            decide ((([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).filter
              (fun u => decide (u ≠ a) && decide (u ≠ b) && decide (u ≠ c))).length = 4)))) = true := by
        decide
      intro a b c h3
      have h := allFin_eq_true.mp (allFin_eq_true.mp (allFin_eq_true.mp hchk a) b) c
      rw [distinct3B_eq_true.mpr h3] at h
      exact of_decide_eq_true (by simpa using h)
    exact hall w n0 n1 hpd
  cases hrem : rem with
  | nil => rw [hrem] at hlen; simp at hlen
  | cons r0 l1 =>
    cases l1 with
    | nil => rw [hrem] at hlen; simp at hlen
    | cons r1 l2 =>
      cases l2 with
      | nil => rw [hrem] at hlen; simp at hlen
      | cons r2 l3 =>
        cases l3 with
        | nil => rw [hrem] at hlen; simp at hlen
        | cons r3 l4 =>
          cases l4 with
          | cons _ _ => rw [hrem] at hlen; simp at hlen
          | nil =>
            let π : Fin 7 → Fin 7 := fun i =>
              match i.val with
              | 0 => n0 | 1 => n1 | 2 => r0 | 3 => r1 | 4 => r2 | 5 => r3 | _ => w
            have hrem_spec : ∀ u : Fin 7, u ∈ [r0, r1, r2, r3] ↔ (u ≠ w ∧ u ≠ n0 ∧ u ≠ n1) := by
              intro u
              rw [← hrem]; dsimp only [rem]; rw [List.mem_filter]
              have hmem7 : u ∈ ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)) := by
                rcases u with ⟨k, hk⟩
                match k with
                | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | 5 => simp | 6 => simp
                | _ + 7 => omega
              simp only [hmem7, true_and, Bool.and_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
              · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
            have hbij : ∀ y : Fin 7, ∃ x : Fin 7, π x = y := by
              intro y
              by_cases yw : y = w
              · exact ⟨6, yw.symm⟩
              · by_cases yn0 : y = n0
                · exact ⟨0, yn0.symm⟩
                · by_cases yn1 : y = n1
                  · exact ⟨1, yn1.symm⟩
                  · have hyr : y ∈ [r0, r1, r2, r3] := (hrem_spec y).mpr ⟨yw, yn0, yn1⟩
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hyr
                    rcases hyr with rfl | rfl | rfl | rfl
                    · exact ⟨2, rfl⟩
                    · exact ⟨3, rfl⟩
                    · exact ⟨4, rfl⟩
                    · exact ⟨5, rfl⟩
            have hinj : ∀ x y : Fin 7, π x = π y → x = y := by
              intro x y hxy
              by_cases heq : x = y
              · exact heq
              · exfalso
                have hsum7 : sumFin (fun z : Fin 7 =>
                    sumFin (fun u : Fin 7 => if π u = z then 1 else 0)) = 7 := by
                  rw [sumFin_comm]
                  have h1 : ∀ u : Fin 7, sumFin (fun z : Fin 7 => if π u = z then 1 else 0) = 1 := by
                    intro u
                    have hpt : ∀ z : Fin 7, (if π u = z then 1 else 0) = (if z = π u then 1 else 0) := by
                      intro z; by_cases h : z = π u <;> simp [h, Ne.symm]
                    rw [sumFin_congr hpt, sumFin_single]
                  rw [sumFin_congr h1, sumFin_const]
                have hge : ∀ z : Fin 7,
                    (if z = π x then 2 else 1) ≤ sumFin (fun u : Fin 7 => if π u = z then 1 else 0) := by
                  intro z
                  by_cases hz : z = π x
                  · subst hz; simp only [↓reduceIte]
                    have h2 :
                        sumFin (fun u : Fin 7 => (if u = x then 1 else 0) + (if u = y then 1 else 0)) ≤
                        sumFin (fun u : Fin 7 => if π u = π x then 1 else 0) := by
                      apply sumFin_le; intro u
                      by_cases ux : u = x
                      · subst ux; simp [heq]
                      · by_cases uy : u = y
                        · subst uy; simp [ux, hxy]
                        · simp [ux, uy]
                    rw [sumFin_add, sumFin_single, sumFin_single] at h2
                    exact h2
                  · simp only [hz, ↓reduceIte]
                    rcases hbij z with ⟨u0, hu0⟩
                    have h1 : sumFin (fun u : Fin 7 => if u = u0 then 1 else 0) ≤
                        sumFin (fun u : Fin 7 => if π u = z then 1 else 0) := by
                      apply sumFin_le; intro u
                      by_cases uu : u = u0
                      · subst uu; simp [hu0]
                      · simp [uu]
                    rw [sumFin_single] at h1; exact h1
                have hge8 : sumFin (fun z : Fin 7 => if z = π x then 2 else 1) ≤ 7 :=
                  Nat.le_trans (sumFin_le hge) (Nat.le_of_eq hsum7)
                have hval8 : sumFin (fun z : Fin 7 => if z = π x then 2 else 1) = 8 := by
                  have hpt : ∀ z : Fin 7, (if z = π x then 2 else 1) = 1 + (if z = π x then 1 else 0) := by
                    intro z; by_cases h : z = π x <;> simp [h]
                  rw [sumFin_congr hpt, sumFin_add, sumFin_const, sumFin_single]
                omega
            exact ⟨π, hbij, hinj, rfl, rfl, rfl⟩

/-- Any 7-vertex graph with `monoTri7 G = 4` satisfies `11 ≤ monoK4OfG7 G`! -/
theorem monoK4OfG7_ge_11_of_goodman_eq_4 (G : SimpleGraph7) (h4 : monoTri7 G = 4) :
    11 ≤ monoK4OfG7 G := by
  rcases goodman_eq_four_deg_seq G h4 with ⟨w, hw24, hother3⟩
  have hdeg_compl : ∀ u : Fin 7, deg7 G.compl u = 6 - deg7 G u := by
    intro u
    have htot : sumFin (fun v : Fin 7 => (G.compl.adj u v).toNat + (G.adj u v).toNat + (if v = u then 1 else 0)) = 7 := by
      have hpt : ∀ v : Fin 7, (G.compl.adj u v).toNat + (G.adj u v).toNat + (if v = u then 1 else 0) = 1 := by
        intro v; by_cases hvu : v = u
        · subst hvu; simp [SimpleGraph7.compl, G.irrefl v]
        · simp only [SimpleGraph7.compl, Ne.symm hvu, ↓reduceIte, hvu]
          cases G.adj u v <;> decide
      rw [sumFin_congr hpt, sumFin_const]
    rw [sumFin_add, sumFin_add, sumFin_single] at htot
    unfold deg7; omega
  have hnorm : ∃ G1 : SimpleGraph7, monoK4OfG7 G1 = monoK4OfG7 G ∧
      deg7 G1 w = 2 ∧ ∀ u : Fin 7, u ≠ w → deg7 G1 u = 3 := by
    rcases hw24 with hw2 | hw4
    · exact ⟨G, rfl, hw2, hother3⟩
    · refine ⟨G.compl, monoK4OfG7_compl G, ?_, ?_⟩
      · rw [hdeg_compl w, hw4]
      · intro u huw; rw [hdeg_compl u, hother3 u huw]
  rcases hnorm with ⟨G1, hG1eq, hdw2, hG1other3⟩
  rw [← hG1eq]
  have h2nb : ∃ n0 n1 : Fin 7, PairwiseDistinct3 w n0 n1 ∧
      G1.adj w n0 = true ∧ G1.adj w n1 = true := by
    cases hf0 : findFin (fun u : Fin 7 => G1.adj w u) with
    | none =>
      exfalso
      have h0 : deg7 G1 w = 0 := by
        unfold deg7
        have hpt : ∀ u : Fin 7, (G1.adj w u).toNat = 0 := fun u => by rw [findFin_none hf0 u]; rfl
        rw [sumFin_congr hpt, sumFin_const]
      omega
    | some n0 =>
      have hn0 : G1.adj w n0 = true := findFin_some hf0
      cases hf1 : findFin (fun u : Fin 7 => G1.adj w u && decide (u ≠ n0)) with
      | none =>
        exfalso
        have hle1 : deg7 G1 w ≤ 1 := by
          unfold deg7
          have hle : sumFin (fun u : Fin 7 => (G1.adj w u).toNat) ≤
              sumFin (fun u : Fin 7 => if u = n0 then 1 else 0) := by
            apply sumFin_le; intro u
            by_cases hun0 : u = n0
            · subst hun0; simp [hn0]
            · have hf := findFin_none hf1 u
              simp [hun0] at hf
              simp [hun0, hf]
          rw [sumFin_single] at hle; exact hle
        omega
      | some n1 =>
        have hp1 := findFin_some hf1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp1
        have hwn0 : w ≠ n0 := by intro h; subst h; rw [G1.irrefl] at hn0; cases hn0
        have hwn1 : w ≠ n1 := by intro h; subst h; rw [G1.irrefl] at hp1; cases hp1.1
        exact ⟨n0, n1, ⟨hwn0, hwn1, Ne.symm hp1.2⟩, hn0, hp1.1⟩
  rcases h2nb with ⟨n0, n1, hpd, hn0, hn1⟩
  rcases exists_relabel_canonical w n0 n1 hpd with ⟨π, hbij, hinj, hπ6, hπ0, hπ1⟩
  let G2 := G1.relabel π
  rw [← monoK4OfG7_relabel G1 π hbij hinj]
  change 11 ≤ monoK4OfG7 G2
  have hdeg2 : ∀ u : Fin 7, deg7 G2 u = deg7 G1 (π u) := by
    intro u; unfold deg7 G2 SimpleGraph7.relabel
    exact sumFin7_perm π hbij hinj (fun v => (G1.adj (π u) v).toNat)
  have h6_0 : G2.adj 6 0 = true := by dsimp [G2, SimpleGraph7.relabel]; rw [hπ6, hπ0]; exact hn0
  have h6_1 : G2.adj 6 1 = true := by dsimp [G2, SimpleGraph7.relabel]; rw [hπ6, hπ1]; exact hn1
  have h6_other : ∀ u : Fin 7, u ≠ 0 → u ≠ 1 → G2.adj 6 u = false := by
    intro u hu0 hu1
    have hdeg6 : deg7 G2 6 = 2 := by rw [hdeg2 6, hπ6, hdw2]
    cases h : G2.adj 6 u
    · rfl
    · exfalso
      have hge3 : 3 ≤ deg7 G2 6 := by
        unfold deg7
        have hle : sumFin (fun v : Fin 7 =>
            (if v = 0 then 1 else 0) + (if v = 1 then 1 else 0) + (if v = u then 1 else 0)) ≤
            sumFin (fun v : Fin 7 => (G2.adj 6 v).toNat) := by
          apply sumFin_le; intro v
          by_cases v0 : v = 0
          · subst v0; simp [h6_0, Ne.symm hu0]
          · by_cases v1 : v = 1
            · subst v1; simp [v0, h6_1, Ne.symm hu1]
            · by_cases vu : v = u
              · subst vu; simp [v0, v1, h]
              · simp [v0, v1, vu]
        rw [sumFin_add, sumFin_add, sumFin_single, sumFin_single, sumFin_single] at hle
        exact hle
      omega
  let e01 : Bool := G2.adj 0 1
  let s0 : Nat := (G2.adj 0 2).toNat * 1 + (G2.adj 0 3).toNat * 2 + (G2.adj 0 4).toNat * 4 + (G2.adj 0 5).toNat * 8
  let s1 : Nat := (G2.adj 1 2).toNat * 1 + (G2.adj 1 3).toNat * 2 + (G2.adj 1 4).toNat * 4 + (G2.adj 1 5).toNat * 8
  let m : Nat := (G2.adj 2 3).toNat * 1 + (G2.adj 2 4).toNat * 2 + (G2.adj 2 5).toNat * 4 +
                 (G2.adj 3 4).toNat * 8 + (G2.adj 3 5).toNat * 16 + (G2.adj 4 5).toNat * 32
  have hm_lt : m < 64 := by
    dsimp only [m]
    cases G2.adj 2 3 <;> cases G2.adj 2 4 <;> cases G2.adj 2 5 <;>
      cases G2.adj 3 4 <;> cases G2.adj 3 5 <;> cases G2.adj 4 5 <;> decide
  have hadj_eq : ∀ u v : Fin 7, G2.adj u v = (canonicalGraph7 e01 s0 s1 m).adj u v := by
    have hbit4 : ∀ b0 b1 b2 b3 : Bool,
        let x := b0.toNat * 1 + b1.toNat * 2 + b2.toNat * 4 + b3.toNat * 8
        (((x >>> 0) &&& 1) == 1) = b0 ∧ (((x >>> 1) &&& 1) == 1) = b1 ∧
        (((x >>> 2) &&& 1) == 1) = b2 ∧ (((x >>> 3) &&& 1) == 1) = b3 := by
      intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hbit6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
        let x := b0.toNat * 1 + b1.toNat * 2 + b2.toNat * 4 + b3.toNat * 8 + b4.toNat * 16 + b5.toNat * 32
        (((x >>> 0) &&& 1) == 1) = b0 ∧ (((x >>> 1) &&& 1) == 1) = b1 ∧
        (((x >>> 2) &&& 1) == 1) = b2 ∧ (((x >>> 3) &&& 1) == 1) = b3 ∧
        (((x >>> 4) &&& 1) == 1) = b4 ∧ (((x >>> 5) &&& 1) == 1) = b5 := by
      intro b0 b1 b2 b3 b4 b5
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
    have hs0 := hbit4 (G2.adj 0 2) (G2.adj 0 3) (G2.adj 0 4) (G2.adj 0 5)
    have hs1 := hbit4 (G2.adj 1 2) (G2.adj 1 3) (G2.adj 1 4) (G2.adj 1 5)
    have hm6 := hbit6 (G2.adj 2 3) (G2.adj 2 4) (G2.adj 2 5) (G2.adj 3 4) (G2.adj 3 5) (G2.adj 4 5)
    have h62 : G2.adj 6 2 = false := h6_other 2 (by decide) (by decide)
    have h63 : G2.adj 6 3 = false := h6_other 3 (by decide) (by decide)
    have h64 : G2.adj 6 4 = false := h6_other 4 (by decide) (by decide)
    have h65 : G2.adj 6 5 = false := h6_other 5 (by decide) (by decide)
    have hord_eq : ∀ (ka kb : Nat) (hka : ka < 7) (hkb : kb < 7), ka < kb →
        G2.adj ⟨ka, hka⟩ ⟨kb, hkb⟩ = (canonicalGraph7 e01 s0 s1 m).adj ⟨ka, hka⟩ ⟨kb, hkb⟩ := by
      intro ka kb hka hkb hlt
      match ka, kb with
      | 0, 1 => rfl
      | 0, 2 => exact hs0.1.symm
      | 0, 3 => exact hs0.2.1.symm
      | 0, 4 => exact hs0.2.2.1.symm
      | 0, 5 => exact hs0.2.2.2.symm
      | 0, 6 => rw [G2.symm]; exact h6_0
      | 1, 2 => exact hs1.1.symm
      | 1, 3 => exact hs1.2.1.symm
      | 1, 4 => exact hs1.2.2.1.symm
      | 1, 5 => exact hs1.2.2.2.symm
      | 1, 6 => rw [G2.symm]; exact h6_1
      | 2, 3 => exact hm6.1.symm
      | 2, 4 => exact hm6.2.1.symm
      | 2, 5 => exact hm6.2.2.1.symm
      | 2, 6 => rw [G2.symm]; exact h62
      | 3, 4 => exact hm6.2.2.2.1.symm
      | 3, 5 => exact hm6.2.2.2.2.1.symm
      | 3, 6 => rw [G2.symm]; exact h63
      | 4, 5 => exact hm6.2.2.2.2.2.symm
      | 4, 6 => rw [G2.symm]; exact h64
      | 5, 6 => rw [G2.symm]; exact h65
      | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5
      | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 => omega
      | _ + 7, _ | _, _ + 7 => omega
    intro ⟨ku, hku⟩ ⟨kv, hkv⟩
    by_cases hlt : ku < kv
    · exact hord_eq ku kv hku hkv hlt
    · by_cases heq : ku = kv
      · subst heq; rw [G2.irrefl, (canonicalGraph7 e01 s0 s1 m).irrefl]
      · rw [G2.symm, (canonicalGraph7 e01 s0 s1 m).symm]
        exact hord_eq kv ku hkv hku (by omega)
  rw [monoK4OfG7_congr hadj_eq, ← fastMonoK4Canonical_eq]
  have hdeg_u3 : ∀ u : Fin 7, u ≠ 6 → deg7 G2 u = 3 := by
    intro u hu6
    rw [hdeg2 u]
    apply hG1other3 (π u)
    intro heq
    rw [← hπ6] at heq
    exact hu6 (hinj u 6 heq)
  have hd0 : deg7 G2 0 = 3 := hdeg_u3 0 (by decide)
  have hd1 : deg7 G2 1 = 3 := hdeg_u3 1 (by decide)
  have hd2 : deg7 G2 2 = 3 := hdeg_u3 2 (by decide)
  have hd3 : deg7 G2 3 = 3 := hdeg_u3 3 (by decide)
  have hd4 : deg7 G2 4 = 3 := hdeg_u3 4 (by decide)
  have hd5 : deg7 G2 5 = 3 := hdeg_u3 5 (by decide)
  have h0_sum : (G2.adj 0 1).toNat + (G2.adj 0 2).toNat + (G2.adj 0 3).toNat + (G2.adj 0 4).toNat + (G2.adj 0 5).toNat = 2 := by
    unfold deg7 at hd0; rw [sumFin7_eq] at hd0
    have h06 : G2.adj 0 6 = true := by rw [G2.symm]; exact h6_0
    rw [G2.irrefl 0, h06] at hd0; simp at hd0; omega
  have h1_sum : (G2.adj 0 1).toNat + (G2.adj 1 2).toNat + (G2.adj 1 3).toNat + (G2.adj 1 4).toNat + (G2.adj 1 5).toNat = 2 := by
    unfold deg7 at hd1; rw [sumFin7_eq] at hd1
    have h16 : G2.adj 1 6 = true := by rw [G2.symm]; exact h6_1
    rw [G2.irrefl 1, G2.symm 1 0, h16] at hd1; simp at hd1; omega
  have hdeg2345 : hasDeg3On2345 s0 s1 m = true := by
    have h2s : (G2.adj 0 2).toNat + (G2.adj 1 2).toNat + (G2.adj 2 3).toNat + (G2.adj 2 4).toNat + (G2.adj 2 5).toNat = 3 := by
      unfold deg7 at hd2; rw [sumFin7_eq] at hd2
      rw [G2.irrefl 2, G2.symm 2 0, G2.symm 2 1, G2.symm 2 6, h6_other 2 (by decide) (by decide)] at hd2; simp at hd2; omega
    have h3s : (G2.adj 0 3).toNat + (G2.adj 1 3).toNat + (G2.adj 2 3).toNat + (G2.adj 3 4).toNat + (G2.adj 3 5).toNat = 3 := by
      unfold deg7 at hd3; rw [sumFin7_eq] at hd3
      rw [G2.irrefl 3, G2.symm 3 0, G2.symm 3 1, G2.symm 3 2, G2.symm 3 6, h6_other 3 (by decide) (by decide)] at hd3; simp at hd3; omega
    have h4s : (G2.adj 0 4).toNat + (G2.adj 1 4).toNat + (G2.adj 2 4).toNat + (G2.adj 3 4).toNat + (G2.adj 4 5).toNat = 3 := by
      unfold deg7 at hd4; rw [sumFin7_eq] at hd4
      rw [G2.irrefl 4, G2.symm 4 0, G2.symm 4 1, G2.symm 4 2, G2.symm 4 3, G2.symm 4 6, h6_other 4 (by decide) (by decide)] at hd4; simp at hd4; omega
    have h5s : (G2.adj 0 5).toNat + (G2.adj 1 5).toNat + (G2.adj 2 5).toNat + (G2.adj 3 5).toNat + (G2.adj 4 5).toNat = 3 := by
      unfold deg7 at hd5; rw [sumFin7_eq] at hd5
      rw [G2.irrefl 5, G2.symm 5 0, G2.symm 5 1, G2.symm 5 2, G2.symm 5 3, G2.symm 5 4, G2.symm 5 6, h6_other 5 (by decide) (by decide)] at hd5; simp at hd5; omega
    have hbit4_nat : ∀ b0 b1 b2 b3 : Bool,
        let x := b0.toNat * 1 + b1.toNat * 2 + b2.toNat * 4 + b3.toNat * 8
        ((x >>> 0) &&& 1) = b0.toNat ∧ ((x >>> 1) &&& 1) = b1.toNat ∧
        ((x >>> 2) &&& 1) = b2.toNat ∧ ((x >>> 3) &&& 1) = b3.toNat := by
      intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hbit6_nat : ∀ b0 b1 b2 b3 b4 b5 : Bool,
        let x := b0.toNat * 1 + b1.toNat * 2 + b2.toNat * 4 + b3.toNat * 8 + b4.toNat * 16 + b5.toNat * 32
        ((x >>> 0) &&& 1) = b0.toNat ∧ ((x >>> 1) &&& 1) = b1.toNat ∧
        ((x >>> 2) &&& 1) = b2.toNat ∧ ((x >>> 3) &&& 1) = b3.toNat ∧
        ((x >>> 4) &&& 1) = b4.toNat ∧ ((x >>> 5) &&& 1) = b5.toNat := by
      intro b0 b1 b2 b3 b4 b5
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
    have p0 := hbit4_nat (G2.adj 0 2) (G2.adj 0 3) (G2.adj 0 4) (G2.adj 0 5)
    have p1 := hbit4_nat (G2.adj 1 2) (G2.adj 1 3) (G2.adj 1 4) (G2.adj 1 5)
    have pm := hbit6_nat (G2.adj 2 3) (G2.adj 2 4) (G2.adj 2 5) (G2.adj 3 4) (G2.adj 3 5) (G2.adj 4 5)
    unfold hasDeg3On2345; dsimp only
    rw [p0.1, p0.2.1, p0.2.2.1, p0.2.2.2, p1.1, p1.2.1, p1.2.2.1, p1.2.2.2,
        pm.1, pm.2.1, pm.2.2.1, pm.2.2.2.1, pm.2.2.2.2.1, pm.2.2.2.2.2]
    rw [h2s, h3s, h4s, h5s]; decide
  have hw1 : ∀ b0 b1 b2 b3 : Bool, b0.toNat + b1.toNat + b2.toNat + b3.toNat = 1 →
      (b0.toNat * 1 + b1.toNat * 2 + b2.toNat * 4 + b3.toNat * 8) ∈ weight1Masks4 := by
    intro b0 b1 b2 b3 h; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at h <;> decide
  have hw2 : ∀ b0 b1 b2 b3 : Bool, b0.toNat + b1.toNat + b2.toNat + b3.toNat = 2 →
      (b0.toNat * 1 + b1.toNat * 2 + b2.toNat * 4 + b3.toNat * 8) ∈ weight2Masks4 := by
    intro b0 b1 b2 b3 h; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at h <;> decide
  cases he : e01
  · have he' : G2.adj 0 1 = false := he
    rw [he'] at h0_sum h1_sum; simp at h0_sum h1_sum
    exact all_deg223333_canonical_ge_11.2 s0 (hw2 _ _ _ _ h0_sum) s1 (hw2 _ _ _ _ h1_sum) ⟨m, hm_lt⟩ hdeg2345
  · have he' : G2.adj 0 1 = true := he
    rw [he'] at h0_sum h1_sum; simp at h0_sum h1_sum
    exact all_deg223333_canonical_ge_11.1 s0 (hw1 _ _ _ _ (by omega)) s1 (hw1 _ _ _ _ (by omega)) ⟨m, hm_lt⟩ hdeg2345

/--
Sharp Exact 8-Vertex Two-Graph Minimum (`10/70`, Paper 39 Theorem 3.4):
EVERY 8-vertex two-graph `H` contains at least `10` monochromatic `K_4^(3)`'s out of `70`!
Proved 100% unconditionally inside choice-free Lean 4 with ZERO external tables.
-/
theorem twograph8_exact_min_ge_10 (H : Uniform3Graph 8) (h2 : IsTwoGraph8 H) :
    10 ≤ monoK4Count8 H := by
  cases hf : findFin (fun v0 : Fin 8 => decide (monoTri7 (linkGraph8 H v0) < 5)) with
  | none =>
    have hge5 : ∀ v0 : Fin 8, 5 ≤ monoTri7 (linkGraph8 H v0) := by
      intro v0
      have hfn := findFin_none hf v0
      by_cases h : monoTri7 (linkGraph8 H v0) < 5
      · simp [h] at hfn
      · omega
    have h4 := four_mul_monoK4_8_eq_sum_links h2
    have hsum : 40 ≤ sumFin (fun v0 : Fin 8 => monoTri7 (linkGraph8 H v0)) := by
      have hle : sumFin (fun _ : Fin 8 => 5) ≤ sumFin (fun v0 : Fin 8 => monoTri7 (linkGraph8 H v0)) :=
        sumFin_le hge5
      rw [sumFin_const] at hle
      exact hle
    omega
  | some v0 =>
    have hlt5 : monoTri7 (linkGraph8 H v0) < 5 := of_decide_eq_true (findFin_some hf)
    have hge4 : 4 ≤ monoTri7 (linkGraph8 H v0) := goodman_lower_bound_7 (linkGraph8 H v0)
    have heq4 : monoTri7 (linkGraph8 H v0) = 4 := by omega
    rw [twograph8_mono_eq_monoK4OfG7 h2 v0]
    have h11 := monoK4OfG7_ge_11_of_goodman_eq_4 (linkGraph8 H v0) heq4
    omega

/-- Explicit 7-vertex graph witness (`mask = 44280`, 9 edges) whose 8-vertex two-graph attains `10/70`. -/
def witnessG7_10_adj (u v : Fin 7) : Bool :=
  let a := if u.val < v.val then u.val else v.val
  let b := if u.val < v.val then v.val else u.val
  (a == 0 && (b == 4 || b == 5 || b == 6)) ||
  (a == 1 && (b == 2 || b == 3 || b == 6)) ||
  (a == 2 && (b == 3 || b == 5)) ||
  (a == 3 && b == 4)

def witnessG7_10 : SimpleGraph7 where
  adj := witnessG7_10_adj
  symm u v := by
    have hchk : allFin (fun x : Fin 7 => allFin (fun y : Fin 7 =>
        witnessG7_10_adj x y == witnessG7_10_adj y x)) = true := by decide
    exact beq_iff_eq.mp (allFin_eq_true.mp (allFin_eq_true.mp hchk u) v)
  irrefl u := by
    have hchk : allFin (fun x : Fin 7 => !witnessG7_10_adj x x) = true := by decide
    have h := allFin_eq_true.mp hchk u
    cases hw : witnessG7_10_adj u u <;> simp [hw] at h ⊢

/-- Sharpness Witness: `twoGraphOf7 witnessG7_10` is a two-graph with EXACTLY `10` mono `K_4^(3)`'s! -/
theorem twograph8_witness_attains_10 :
    IsTwoGraph8 (twoGraphOf7 witnessG7_10) ∧
    monoK4Count8 (twoGraphOf7 witnessG7_10) = 10 := by
  constructor
  · have hchk :
        allFin (fun a : Fin 8 => allFin (fun b : Fin 8 => allFin (fun c : Fin 8 => allFin (fun d : Fin 8 =>
          !distinct4B a b c d || (even4Graph (twoGraphOf7 witnessG7_10)).edge a b c d)))) = true := by
      decide
    intro a b c d hpd
    have h := allFin_eq_true.mp (allFin_eq_true.mp (allFin_eq_true.mp (allFin_eq_true.mp hchk a) b) c) d
    simp [distinct4B_eq_true.mpr hpd] at h
    exact h
  · decide

/-! ## Bridge to `n = 9`: Complete Case (A) Bounds -/

/-- Induced 8-vertex subhypergraph `H - {v}` of a 9-vertex 3-graph `H`. -/
def sub8Of9 (H : Uniform3Graph 9) (v : Fin 9) : Uniform3Graph 8 where
  edge3 a b c := H.edge3 (skipFin v a) (skipFin v b) (skipFin v c)
  symm01 _ _ _ := H.symm01 _ _ _
  symm12 _ _ _ := H.symm12 _ _ _

theorem monoK4Count8_sub8_le_monoK4Count9 (H : Uniform3Graph 9) (v : Fin 9) :
    monoK4Count8 (sub8Of9 H v) ≤ monoK4Count9 H := by
  have heq :
      monoK4Count8 (sub8Of9 H v) =
      sumFin (fun a : Fin 9 => if a ≠ v then
        sumFin (fun b : Fin 9 => if b ≠ v then
          sumFin (fun c : Fin 9 => if c ≠ v then
            sumFin (fun d : Fin 9 => if d ≠ v then
              (if a.val < b.val ∧ b.val < c.val ∧ c.val < d.val then (isMonoK4_3 H a b c d).toNat else 0)
            else 0)
          else 0)
        else 0)
      else 0) := by
    rw [← sumFin_skip v]
    unfold monoK4Count8
    apply sumFin_congr; intro a; rw [← sumFin_skip v]
    apply sumFin_congr; intro b; rw [← sumFin_skip v]
    apply sumFin_congr; intro c; rw [← sumFin_skip v]
    apply sumFin_congr; intro d
    simp only [skipFin_lt_iff]
    by_cases hord : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
    · simp [hord.1, hord.2.1, hord.2.2, isMonoK4_3, sub8Of9]
    · simp [hord]
  rw [heq]
  unfold monoK4Count9
  apply sumFin_le; intro a
  by_cases ha : a = v
  · subst ha; simp
  · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte]
    apply sumFin_le; intro b
    by_cases hb : b = v
    · subst hb; simp
    · simp only [hb, not_false_eq_true, ↓reduceIte]
      apply sumFin_le; intro c
      by_cases hc : c = v
      · subst hc; simp
      · simp only [hc, not_false_eq_true, ↓reduceIte]
        apply sumFin_le; intro d
        by_cases hd : d = v
        · subst hd; simp
        · simp [hd]

/--
Complete `n = 9` Case (A) Theorem (Combining Theorem 3.3 + Analytic Goodman 8/70 + Exact 10/70):
Every `{1, 5}`-even 9-vertex 3-graph `H` satisfies ALL THREE lower bounds simultaneously:
  * `70 ≤ even4Count9 H`   (density `≥ 70/126 = 5/9`),
  * `8 ≤ monoK4Count9 H`   (density `≥ 8/126 = 4/63`, analytic Goodman),
  * `10 ≤ monoK4Count9 H`  (density `≥ 10/126 = 5/63`, sharp 8-vertex two-graph minimum).
-/
theorem n9_caseA_complete_bounds (H : Uniform3Graph 9) (hA : IsOneFiveEven (even4Graph H)) :
    70 ≤ even4Count9 H ∧ 8 ≤ monoK4Count9 H ∧ 10 ≤ monoK4Count9 H := by
  have ⟨⟨v, hvAll⟩, hev70⟩ := n9_caseA_even4_ge_70 H hA
  have h2 : IsTwoGraph8 (sub8Of9 H v) := by
    intro a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩
    have hpd9 : PairwiseDistinct4 (skipFin v a) (skipFin v b) (skipFin v c) (skipFin v d) :=
      ⟨fun h => hab (skipFin_inj v h), fun h => hac (skipFin_inj v h), fun h => had (skipFin_inj v h),
       fun h => hbc (skipFin_inj v h), fun h => hbd (skipFin_inj v h), fun h => hcd (skipFin_inj v h)⟩
    exact hvAll (skipFin v a) (skipFin v b) (skipFin v c) (skipFin v d) hpd9
      (skipFin_ne v a) (skipFin_ne v b) (skipFin_ne v c) (skipFin_ne v d)
  have hle := monoK4Count8_sub8_le_monoK4Count9 H v
  have h8 := twograph8_goodman_ge_8 (sub8Of9 H v) h2
  have h10 := twograph8_exact_min_ge_10 (sub8Of9 H v) h2
  exact ⟨hev70, Nat.le_trans h8 hle, Nat.le_trans h10 hle⟩

end RamseyBarrierBreak
