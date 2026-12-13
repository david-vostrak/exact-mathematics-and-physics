-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.HypergraphTuran.FlagAlgebra3Lifting

/-!
# Fast Symmetry-Reduced 6-Vertex Flag Evaluator & Master Certificate Bridges

This module bridges the raw `720`-tuple flag-algebra sum `evalCert6Raw` (used in the
all-`n` finite Cauchy–Schwarz lifting theorem `flag_sdp_cert_all_n_bound`) to a
symmetry-reduced pure-kernel evaluator `evalCert6Fast` that:
1. Pre-extracts the `20` edge bits `b0 .. b19 : Nat` of a `20`-bit encoded 6-graph once.
2. Uses the exact `36 * S^2 * pop20` identity for the edge term.
3. Exploits `{u, w}` symmetry (`2×`) plus a 16-case edge-mask switch on each of the `15`
   4-vertex subsets (`0` edges: 24 perms; `1` edge: 6 perms; `2` edges: 4 perms;
   `3` edges: 6 perms; `4` edges: 0 perms) for the type-4 PSD matrices `q0, q1, q3, q7`.
4. Exploits `(c ↔ d)`, `(u ↔ w)`, and `({c,d} ↔ {u,w})` symmetry (`8×`) on each of the `30`
   ordered pairs `(a, b)` for the type-2 PSD matrix `q2`.

Finally, it exposes two one-call master theorems (`k4_minus_all_n_of_cert` and
`k4_all_n_of_cert`) that turn kernel-verified finite orbit-completeness, PSD-factorization,
and representative-bound checks directly into all-`n` Turán density upper bounds for
`K_4^{3-}`-free and `K_4^3`-free 3-uniform hypergraphs.
-/

namespace DiscreteMath.HypergraphTuran

/-! ### BTree Matrix & Block SOS Helpers -/

private theorem fin6_cases : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide

/-- `O(log N)` entry lookup in a depth-`d` `BTree (BTree Int)` matrix. -/
def btreeMatGet (d : Nat) (M : BTree (BTree Int)) (r c : Nat) : Int :=
  btreeGet d (btreeGet d M r) c

/-- Evaluates a single type-4 block `W` (list of depth-6 `BTree Int` vectors) at `(fu, fw)`. -/
def q4BlockFromW (W : List (BTree Int)) (fu fw : Nat) : Int :=
  match W with
  | [] => 0
  | w :: rest => btreeGet 6 w fu * btreeGet 6 w fw + q4BlockFromW rest fu fw

/-- Combines the 4 canonical type-4 blocks `(sm = 0, 1, 3, 7)` into a unified `W4` list. -/
def mkW4 (w0 w1 w3 w7 : List (BTree Int)) : List (Nat × BTree Int) :=
  w0.map (fun t => (0, t)) ++ w1.map (fun t => (1, t)) ++
  w3.map (fun t => (3, t)) ++ w7.map (fun t => (7, t))

/-- Unified type-4 matrix evaluator supported on canonical masks `{0, 1, 3, 7}`. -/
def q4Eval (q0 q1 q3 q7 : BTree (BTree Int)) (sm fu fw : Nat) : Int :=
  match sm with
  | 0 => btreeMatGet 6 q0 fu fw
  | 1 => btreeMatGet 6 q1 fu fw
  | 3 => btreeMatGet 6 q3 fu fw
  | 7 => btreeMatGet 6 q7 fu fw
  | _ => 0

theorem q4FromW_append (A B : List (Nat × BTree Int)) (sm fu fw : Nat) :
    q4FromW (A ++ B) sm fu fw = q4FromW A sm fu fw + q4FromW B sm fu fw := by
  induction A with
  | nil => simp [q4FromW]
  | cons hd rest ih =>
    rcases hd with ⟨s, w⟩
    simp only [List.cons_append, q4FromW, ih]
    omega

theorem q4FromW_map_const (s : Nat) (W : List (BTree Int)) (sm fu fw : Nat) :
    q4FromW (W.map (fun t => (s, t))) sm fu fw =
    if s == sm then q4BlockFromW W fu fw else 0 := by
  induction W with
  | nil => simp [q4FromW, q4BlockFromW]
  | cons w rest ih =>
    simp only [List.map_cons, q4FromW, q4BlockFromW, ih]
    cases (s == sm) <;> simp

theorem q4FromW_mkW4 (w0 w1 w3 w7 : List (BTree Int)) (sm fu fw : Nat) :
    q4FromW (mkW4 w0 w1 w3 w7) sm fu fw =
    if sm == 0 then q4BlockFromW w0 fu fw
    else if sm == 1 then q4BlockFromW w1 fu fw
    else if sm == 3 then q4BlockFromW w3 fu fw
    else if sm == 7 then q4BlockFromW w7 fu fw
    else 0 := by
  unfold mkW4
  simp only [q4FromW_append, q4FromW_map_const]
  match sm with
  | 0 => simp only [show (0 == 0) = true from rfl, show (1 == 0) = false from rfl,
                    show (3 == 0) = false from rfl, show (7 == 0) = false from rfl,
                    ↓reduceIte, Bool.false_eq_true, Int.add_zero]
  | 1 => simp only [show (0 == 1) = false from rfl, show (1 == 1) = true from rfl,
                    show (3 == 1) = false from rfl, show (7 == 1) = false from rfl,
                    show (1 == 0) = false from rfl,
                    ↓reduceIte, Bool.false_eq_true, Int.zero_add, Int.add_zero]
  | 3 => simp only [show (0 == 3) = false from rfl, show (1 == 3) = false from rfl,
                    show (3 == 3) = true from rfl, show (7 == 3) = false from rfl,
                    show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
                    ↓reduceIte, Bool.false_eq_true, Int.zero_add, Int.add_zero]
  | 7 => simp only [show (0 == 7) = false from rfl, show (1 == 7) = false from rfl,
                    show (3 == 7) = false from rfl, show (7 == 7) = true from rfl,
                    show (7 == 0) = false from rfl, show (7 == 1) = false from rfl,
                    show (7 == 3) = false from rfl,
                    ↓reduceIte, Bool.false_eq_true, Int.zero_add, Int.add_zero]
  | 2 => simp only [show (0 == 2) = false from rfl, show (1 == 2) = false from rfl,
                    show (3 == 2) = false from rfl, show (7 == 2) = false from rfl,
                    show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
                    show (2 == 3) = false from rfl, show (2 == 7) = false from rfl,
                    ↓reduceIte, Bool.false_eq_true, Int.zero_add]
  | 4 => simp only [show (0 == 4) = false from rfl, show (1 == 4) = false from rfl,
                    show (3 == 4) = false from rfl, show (7 == 4) = false from rfl,
                    show (4 == 0) = false from rfl, show (4 == 1) = false from rfl,
                    show (4 == 3) = false from rfl, show (4 == 7) = false from rfl,
                    ↓reduceIte, Bool.false_eq_true, Int.zero_add]
  | 5 => simp only [show (0 == 5) = false from rfl, show (1 == 5) = false from rfl,
                    show (3 == 5) = false from rfl, show (7 == 5) = false from rfl,
                    show (5 == 0) = false from rfl, show (5 == 1) = false from rfl,
                    show (5 == 3) = false from rfl, show (5 == 7) = false from rfl,
                    ↓reduceIte, Bool.false_eq_true, Int.zero_add]
  | 6 => simp only [show (0 == 6) = false from rfl, show (1 == 6) = false from rfl,
                    show (3 == 6) = false from rfl, show (7 == 6) = false from rfl,
                    show (6 == 0) = false from rfl, show (6 == 1) = false from rfl,
                    show (6 == 3) = false from rfl, show (6 == 7) = false from rfl,
                    ↓reduceIte, Bool.false_eq_true, Int.zero_add]
  | n + 8 => simp only [show (0 == n + 8) = false from rfl, show (1 == n + 8) = false from rfl,
                        show (3 == n + 8) = false from rfl, show (7 == n + 8) = false from rfl,
                        show (n + 8 == 0) = false from rfl, show (n + 8 == 1) = false from rfl,
                        show (n + 8 == 3) = false from rfl, show (n + 8 == 7) = false from rfl,
                        ↓reduceIte, Bool.false_eq_true, Int.zero_add]

/-- `btreeGet d t idx` always equals `btreeGet d t j` for some `j < 2 ^ d`. -/
theorem btreeGet_in_range (d : Nat) (t : BTree α) (idx : Nat) :
    ∃ j, j < 2 ^ d ∧ btreeGet d t idx = btreeGet d t j := by
  induction d generalizing t with
  | zero =>
    exact ⟨0, by decide, by cases t <;> rfl⟩
  | succ d ih =>
    cases t with
    | leaf v =>
      exact ⟨0, Nat.pow_pos (by decide), rfl⟩
    | node l r =>
      unfold btreeGet
      by_cases hb : ((idx >>> d) &&& 1 == 0) = true
      · simp only [hb, ↓reduceIte]
        rcases ih l with ⟨j, hj, hjeq⟩
        have hbit : ((j >>> d) &&& 1 == 0) = true := by
          have hdiv : j >>> d = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hj
          rw [hdiv]; rfl
        refine ⟨j, ?_, ?_⟩
        · have : 2 ^ d < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
          omega
        · simp only [hbit, ↓reduceIte, hjeq]
      · have hbf : ((idx >>> d) &&& 1 == 0) = false := by
          cases h : ((idx >>> d) &&& 1 == 0) <;> simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        rcases ih r with ⟨j, hj, hjeq⟩
        have hlt : j + 2 ^ d < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        have hbit : (((j + 2 ^ d) >>> d) &&& 1 == 0) = false := by
          have hdiv : (j + 2 ^ d) >>> d = 1 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (Nat.pow_pos (by decide)),
                Nat.div_eq_of_lt hj]
          rw [hdiv]; rfl
        have hget_r : btreeGet d r (j + 2 ^ d) = btreeGet d r j := by
          have hgen : ∀ k (u : BTree α) (x : Nat), k ≤ d → btreeGet k u (x + 2 ^ d) = btreeGet k u x := by
            intro k
            induction k with
            | zero => intro u x _; cases u <;> rfl
            | succ k ihk =>
              intro u x hk
              cases u with
              | leaf v => rfl
              | node ul ur =>
                unfold btreeGet
                have hbitk : (((x + 2 ^ d) >>> k) &&& 1) = ((x >>> k) &&& 1) := by
                  have hpow : 2 ^ d = 2 ^ k * 2 ^ (d - k) := by
                    rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
                  have heven : 2 ^ (d - k) % 2 = 0 := by
                    have hpos : 1 ≤ d - k := by omega
                    rcases Nat.exists_eq_add_of_le' hpos with ⟨m, hm⟩
                    rw [hm, Nat.pow_succ]; omega
                  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
                      Nat.and_one_is_mod, Nat.and_one_is_mod, hpow,
                      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
                      Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
                rw [hbitk]
                split
                · exact ihk ul x (by omega)
                · exact ihk ur x (by omega)
          exact hgen d r j (Nat.le_refl d)
        refine ⟨j + 2 ^ d, hlt, ?_⟩
        simp only [hbit, Bool.false_eq_true, ↓reduceIte, hget_r, hjeq]

/-! ### Row-Chunked Matrix Equality & Padding Checkers -/

/-- Checks `btreeMatGet d M r c == Q r c` for columns `c ∈ [0, 2^d)`. -/
def checkMatRow (d : Nat) (M : BTree (BTree Int)) (Q : Nat → Nat → Int) (r : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | c, k + 1 => (btreeMatGet d M r c == Q r c) && checkMatRow d M Q r (c + 1) k

theorem checkMatRow_sound (d : Nat) (M : BTree (BTree Int)) (Q : Nat → Nat → Int) (r start len : Nat)
    (h : checkMatRow d M Q r start len = true) :
    ∀ c, start ≤ c → c < start + len → btreeMatGet d M r c = Q r c := by
  induction len generalizing start with
  | zero => intro c h1 h2; omega
  | succ k ih =>
    intro c h1 h2
    unfold checkMatRow at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    by_cases hc : c = start
    · subst hc; exact h.1
    · exact ih (start + 1) h.2 c (by omega) (by omega)

/-- Checks `btreeMatGet d M r c == Q r c` for `r ∈ [rStart, rStart + rLen)` and all `c < 2^d`. -/
def checkSymMatRows (d : Nat) (M : BTree (BTree Int)) (Q : Nat → Nat → Int) : Nat → Nat → Bool
  | _, 0 => true
  | r, k + 1 => checkMatRow d M Q r 0 (1 <<< d) && checkSymMatRows d M Q (r + 1) k

theorem checkSymMatRows_sound (d : Nat) (M : BTree (BTree Int)) (Q : Nat → Nat → Int) (rStart rLen : Nat)
    (h : checkSymMatRows d M Q rStart rLen = true) :
    ∀ r c, rStart ≤ r → r < rStart + rLen → c < 2 ^ d → btreeMatGet d M r c = Q r c := by
  induction rLen generalizing rStart with
  | zero => intro r c h1 h2 _; omega
  | succ k ih =>
    intro r c h1 h2 hc
    unfold checkSymMatRows at h
    simp only [Bool.and_eq_true] at h
    by_cases hr : r = rStart
    · subst hr
      have hpow : (1 <<< d : Nat) = 2 ^ d := by simp [Nat.shiftLeft_eq]
      exact checkMatRow_sound d M Q r 0 (1 <<< d) h.1 c (Nat.zero_le _) (by omega)
    · exact ih (rStart + 1) h.2 r c (by omega) (by omega) hc

/-- Checks that every leaf `idx ∈ [start, start + len)` of a `BTree Nat` equals `btreeGet d t 0`. -/
def checkPadRange (d : Nat) (t : BTree Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, k + 1 => (btreeGet d t i == btreeGet d t 0) && checkPadRange d t (i + 1) k

theorem checkPadRange_sound (d : Nat) (t : BTree Nat) (start len : Nat)
    (h : checkPadRange d t start len = true) :
    ∀ idx, start ≤ idx → idx < start + len → btreeGet d t idx = btreeGet d t 0 := by
  induction len generalizing start with
  | zero => intro idx h1 h2; omega
  | succ k ih =>
    intro idx h1 h2
    unfold checkPadRange at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    by_cases hi : idx = start
    · subst hi; exact h.1
    · exact ih (start + 1) h.2 idx (by omega) (by omega)

/-! ### Fast Symmetry-Reduced 6-Vertex Evaluator -/

/-- Packs 6 edge bits into a 6-bit type-4 flag index `0..63`. -/
@[inline] def mkFlag4 (x01 x02 x03 x12 x13 x23 : Nat) : Nat :=
  x01 + 2 * x02 + 4 * x03 + 8 * x12 + 16 * x13 + 32 * x23

/-- Evaluates the 6 permutations of `(a, b, c)` keeping `d` fixed in slot 3. -/
def eval6PermsD (M : BTree (BTree Int))
    (u01 u02 u03 u12 u13 u23 w01 w02 w03 w12 w13 w23 : Nat) : Int :=
  btreeMatGet 6 M (mkFlag4 u01 u02 u03 u12 u13 u23) (mkFlag4 w01 w02 w03 w12 w13 w23) +
  btreeMatGet 6 M (mkFlag4 u02 u01 u03 u12 u23 u13) (mkFlag4 w02 w01 w03 w12 w23 w13) +
  btreeMatGet 6 M (mkFlag4 u01 u12 u13 u02 u03 u23) (mkFlag4 w01 w12 w13 w02 w03 w23) +
  btreeMatGet 6 M (mkFlag4 u12 u01 u13 u02 u23 u03) (mkFlag4 w12 w01 w13 w02 w23 w03) +
  btreeMatGet 6 M (mkFlag4 u02 u12 u23 u01 u03 u13) (mkFlag4 w02 w12 w23 w01 w03 w13) +
  btreeMatGet 6 M (mkFlag4 u12 u02 u23 u01 u13 u03) (mkFlag4 w12 w02 w23 w01 w13 w03)

/-- Evaluates the 4 permutations `(a, b) ∈ {(0,1),(1,0)}`, `(c, d) ∈ {(2,3),(3,2)}`. -/
def eval4PermsAB (M : BTree (BTree Int))
    (u01 u02 u03 u12 u13 u23 w01 w02 w03 w12 w13 w23 : Nat) : Int :=
  btreeMatGet 6 M (mkFlag4 u01 u02 u03 u12 u13 u23) (mkFlag4 w01 w02 w03 w12 w13 w23) +
  btreeMatGet 6 M (mkFlag4 u01 u03 u02 u13 u12 u23) (mkFlag4 w01 w03 w02 w13 w12 w23) +
  btreeMatGet 6 M (mkFlag4 u01 u12 u13 u02 u03 u23) (mkFlag4 w01 w12 w13 w02 w03 w23) +
  btreeMatGet 6 M (mkFlag4 u01 u13 u12 u03 u02 u23) (mkFlag4 w01 w13 w12 w03 w02 w23)

/-- Evaluates the 6 permutations of `(b, c, d)` keeping `a` fixed in slot 0. -/
def eval6PermsA (M : BTree (BTree Int))
    (u01 u02 u03 u12 u13 u23 w01 w02 w03 w12 w13 w23 : Nat) : Int :=
  btreeMatGet 6 M (mkFlag4 u01 u02 u03 u12 u13 u23) (mkFlag4 w01 w02 w03 w12 w13 w23) +
  btreeMatGet 6 M (mkFlag4 u01 u03 u02 u13 u12 u23) (mkFlag4 w01 w03 w02 w13 w12 w23) +
  btreeMatGet 6 M (mkFlag4 u02 u01 u03 u12 u23 u13) (mkFlag4 w02 w01 w03 w12 w23 w13) +
  btreeMatGet 6 M (mkFlag4 u02 u03 u01 u23 u12 u13) (mkFlag4 w02 w03 w01 w23 w12 w13) +
  btreeMatGet 6 M (mkFlag4 u03 u01 u02 u13 u23 u12) (mkFlag4 w03 w01 w02 w13 w23 w12) +
  btreeMatGet 6 M (mkFlag4 u03 u02 u01 u23 u13 u12) (mkFlag4 w03 w02 w01 w23 w13 w12)

/-- 16-case mask switch over a single 4-vertex subset `{p0, p1, p2, p3}` and root pair `(u, w)`. -/
def evalQuadFast (q0 q1 q3 q7 : BTree (BTree Int))
    (e012 e013 e023 e123 u01 u02 u03 u12 u13 u23 w01 w02 w03 w12 w13 w23 : Nat) : Int :=
  match e012 + 2 * e013 + 4 * e023 + 8 * e123 with
  | 0 =>
    eval6PermsD q0 u01 u02 u03 u12 u13 u23 w01 w02 w03 w12 w13 w23 +
    eval6PermsD q0 u01 u03 u02 u13 u12 u23 w01 w03 w02 w13 w12 w23 +
    eval6PermsD q0 u02 u03 u01 u23 u12 u13 w02 w03 w01 w23 w12 w13 +
    eval6PermsD q0 u12 u13 u01 u23 u02 u03 w12 w13 w01 w23 w02 w03
  | 1 => eval6PermsD q1 u01 u02 u03 u12 u13 u23 w01 w02 w03 w12 w13 w23
  | 2 => eval6PermsD q1 u01 u03 u02 u13 u12 u23 w01 w03 w02 w13 w12 w23
  | 4 => eval6PermsD q1 u02 u03 u01 u23 u12 u13 w02 w03 w01 w23 w12 w13
  | 8 => eval6PermsD q1 u12 u13 u01 u23 u02 u03 w12 w13 w01 w23 w02 w03
  | 3 => eval4PermsAB q3 u01 u02 u03 u12 u13 u23 w01 w02 w03 w12 w13 w23
  | 5 => eval4PermsAB q3 u02 u01 u03 u12 u23 u13 w02 w01 w03 w12 w23 w13
  | 9 => eval4PermsAB q3 u12 u01 u13 u02 u23 u03 w12 w01 w13 w02 w23 w03
  | 6 => eval4PermsAB q3 u03 u01 u02 u13 u23 u12 w03 w01 w02 w13 w23 w12
  | 10 => eval4PermsAB q3 u13 u01 u12 u03 u23 u02 w13 w01 w12 w03 w23 w02
  | 12 => eval4PermsAB q3 u23 u02 u12 u03 u13 u01 w23 w02 w12 w03 w13 w01
  | 7 => eval6PermsA q7 u01 u02 u03 u12 u13 u23 w01 w02 w03 w12 w13 w23
  | 11 => eval6PermsA q7 u01 u12 u13 u02 u03 u23 w01 w12 w13 w02 w03 w23
  | 13 => eval6PermsA q7 u02 u12 u23 u01 u03 u13 w02 w12 w23 w01 w03 w13
  | 14 => eval6PermsA q7 u03 u13 u23 u01 u02 u12 w03 w13 w23 w01 w02 w12
  | _ => 0

/-- Canonical 4-bit type-2 flag index `0..15`. -/
@[inline] def mkFlag2 (b0 b1 a_cd b_cd : Nat) : Nat :=
  (if b0 ≤ b1 then b0 else b1) + 2 * (if b0 ≤ b1 then b1 else b0) + 4 * a_cd + 8 * b_cd

/-- Evaluates the 3 unordered pairings of `{r0, r1, r2, r3}` for fixed ordered root pair `(a, b)`. -/
def evalPair2Fast (q2 : BTree (BTree Int))
    (ab0 ab1 ab2 ab3 a01 a02 a03 a12 a13 a23 b01 b02 b03 b12 b13 b23 : Nat) : Int :=
  btreeMatGet 4 q2 (mkFlag2 ab0 ab1 a01 b01) (mkFlag2 ab2 ab3 a23 b23) +
  btreeMatGet 4 q2 (mkFlag2 ab0 ab2 a02 b02) (mkFlag2 ab1 ab3 a13 b13) +
  btreeMatGet 4 q2 (mkFlag2 ab0 ab3 a03 b03) (mkFlag2 ab1 ab2 a12 b12)

/-- Fast pure-kernel evaluator for the full 6-vertex flag certificate `evalCert6Raw`. -/
def evalCert6Fast (S : Nat) (q0 q1 q3 q7 q2 : BTree (BTree Int)) (m : Nat) : Int :=
  let b0 := m &&& 1
  let b1 := (m >>> 1) &&& 1
  let b2 := (m >>> 2) &&& 1
  let b3 := (m >>> 3) &&& 1
  let b4 := (m >>> 4) &&& 1
  let b5 := (m >>> 5) &&& 1
  let b6 := (m >>> 6) &&& 1
  let b7 := (m >>> 7) &&& 1
  let b8 := (m >>> 8) &&& 1
  let b9 := (m >>> 9) &&& 1
  let b10 := (m >>> 10) &&& 1
  let b11 := (m >>> 11) &&& 1
  let b12 := (m >>> 12) &&& 1
  let b13 := (m >>> 13) &&& 1
  let b14 := (m >>> 14) &&& 1
  let b15 := (m >>> 15) &&& 1
  let b16 := (m >>> 16) &&& 1
  let b17 := (m >>> 17) &&& 1
  let b18 := (m >>> 18) &&& 1
  let b19 := (m >>> 19) &&& 1
  let pop := b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 +
             b10 + b11 + b12 + b13 + b14 + b15 + b16 + b17 + b18 + b19
  let t4 :=
    evalQuadFast q0 q1 q3 q7 b9 b17 b18 b19 b3 b4 b11 b5 b12 b13 b6 b7 b14 b8 b15 b16 +
    evalQuadFast q0 q1 q3 q7 b8 b15 b16 b19 b1 b2 b10 b5 b12 b13 b6 b7 b14 b9 b17 b18 +
    evalQuadFast q0 q1 q3 q7 b7 b14 b16 b18 b0 b2 b10 b4 b11 b13 b6 b8 b15 b9 b17 b19 +
    evalQuadFast q0 q1 q3 q7 b6 b14 b15 b17 b0 b1 b10 b3 b11 b12 b7 b8 b16 b9 b18 b19 +
    evalQuadFast q0 q1 q3 q7 b6 b7 b8 b9 b0 b1 b2 b3 b4 b5 b14 b15 b16 b17 b18 b19 +
    evalQuadFast q0 q1 q3 q7 b5 b12 b13 b19 b1 b2 b10 b8 b15 b16 b3 b4 b11 b9 b17 b18 +
    evalQuadFast q0 q1 q3 q7 b4 b11 b13 b18 b0 b2 b10 b7 b14 b16 b3 b5 b12 b9 b17 b19 +
    evalQuadFast q0 q1 q3 q7 b3 b11 b12 b17 b0 b1 b10 b6 b14 b15 b4 b5 b13 b9 b18 b19 +
    evalQuadFast q0 q1 q3 q7 b3 b4 b5 b9 b0 b1 b2 b6 b7 b8 b11 b12 b13 b17 b18 b19 +
    evalQuadFast q0 q1 q3 q7 b2 b10 b13 b16 b0 b4 b11 b7 b14 b18 b1 b5 b12 b8 b15 b19 +
    evalQuadFast q0 q1 q3 q7 b1 b10 b12 b15 b0 b3 b11 b6 b14 b17 b2 b5 b13 b8 b16 b19 +
    evalQuadFast q0 q1 q3 q7 b1 b2 b5 b8 b0 b3 b4 b6 b7 b9 b10 b12 b13 b15 b16 b19 +
    evalQuadFast q0 q1 q3 q7 b0 b10 b11 b14 b1 b3 b12 b6 b15 b17 b2 b4 b13 b7 b16 b18 +
    evalQuadFast q0 q1 q3 q7 b0 b2 b4 b7 b1 b3 b5 b6 b8 b9 b10 b11 b13 b14 b16 b18 +
    evalQuadFast q0 q1 q3 q7 b0 b1 b3 b6 b2 b4 b5 b7 b8 b9 b10 b11 b12 b14 b15 b17
  let t2 :=
    evalPair2Fast q2 b0 b1 b2 b10 b3 b4 b11 b5 b12 b13 b6 b7 b14 b8 b15 b16 +
    evalPair2Fast q2 b0 b3 b4 b11 b1 b2 b10 b5 b12 b13 b6 b7 b14 b9 b17 b18 +
    evalPair2Fast q2 b1 b3 b5 b12 b0 b2 b10 b4 b11 b13 b6 b8 b15 b9 b17 b19 +
    evalPair2Fast q2 b2 b4 b5 b13 b0 b1 b10 b3 b11 b12 b7 b8 b16 b9 b18 b19 +
    evalPair2Fast q2 b10 b11 b12 b13 b0 b1 b2 b3 b4 b5 b14 b15 b16 b17 b18 b19 +
    evalPair2Fast q2 b0 b1 b2 b10 b6 b7 b14 b8 b15 b16 b3 b4 b11 b5 b12 b13 +
    evalPair2Fast q2 b0 b6 b7 b14 b1 b2 b10 b8 b15 b16 b3 b4 b11 b9 b17 b18 +
    evalPair2Fast q2 b1 b6 b8 b15 b0 b2 b10 b7 b14 b16 b3 b5 b12 b9 b17 b19 +
    evalPair2Fast q2 b2 b7 b8 b16 b0 b1 b10 b6 b14 b15 b4 b5 b13 b9 b18 b19 +
    evalPair2Fast q2 b10 b14 b15 b16 b0 b1 b2 b6 b7 b8 b11 b12 b13 b17 b18 b19 +
    evalPair2Fast q2 b0 b3 b4 b11 b6 b7 b14 b9 b17 b18 b1 b2 b10 b5 b12 b13 +
    evalPair2Fast q2 b0 b6 b7 b14 b3 b4 b11 b9 b17 b18 b1 b2 b10 b8 b15 b16 +
    evalPair2Fast q2 b3 b6 b9 b17 b0 b4 b11 b7 b14 b18 b1 b5 b12 b8 b15 b19 +
    evalPair2Fast q2 b4 b7 b9 b18 b0 b3 b11 b6 b14 b17 b2 b5 b13 b8 b16 b19 +
    evalPair2Fast q2 b11 b14 b17 b18 b0 b3 b4 b6 b7 b9 b10 b12 b13 b15 b16 b19 +
    evalPair2Fast q2 b1 b3 b5 b12 b6 b8 b15 b9 b17 b19 b0 b2 b10 b4 b11 b13 +
    evalPair2Fast q2 b1 b6 b8 b15 b3 b5 b12 b9 b17 b19 b0 b2 b10 b7 b14 b16 +
    evalPair2Fast q2 b3 b6 b9 b17 b1 b5 b12 b8 b15 b19 b0 b4 b11 b7 b14 b18 +
    evalPair2Fast q2 b5 b8 b9 b19 b1 b3 b12 b6 b15 b17 b2 b4 b13 b7 b16 b18 +
    evalPair2Fast q2 b12 b15 b17 b19 b1 b3 b5 b6 b8 b9 b10 b11 b13 b14 b16 b18 +
    evalPair2Fast q2 b2 b4 b5 b13 b7 b8 b16 b9 b18 b19 b0 b1 b10 b3 b11 b12 +
    evalPair2Fast q2 b2 b7 b8 b16 b4 b5 b13 b9 b18 b19 b0 b1 b10 b6 b14 b15 +
    evalPair2Fast q2 b4 b7 b9 b18 b2 b5 b13 b8 b16 b19 b0 b3 b11 b6 b14 b17 +
    evalPair2Fast q2 b5 b8 b9 b19 b2 b4 b13 b7 b16 b18 b1 b3 b12 b6 b15 b17 +
    evalPair2Fast q2 b13 b16 b18 b19 b2 b4 b5 b7 b8 b9 b10 b11 b12 b14 b15 b17 +
    evalPair2Fast q2 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b0 b1 b2 b3 b4 b5 +
    evalPair2Fast q2 b10 b14 b15 b16 b11 b12 b13 b17 b18 b19 b0 b1 b2 b6 b7 b8 +
    evalPair2Fast q2 b11 b14 b17 b18 b10 b12 b13 b15 b16 b19 b0 b3 b4 b6 b7 b9 +
    evalPair2Fast q2 b12 b15 b17 b19 b10 b11 b13 b14 b16 b18 b1 b3 b5 b6 b8 b9 +
    evalPair2Fast q2 b13 b16 b18 b19 b10 b11 b12 b14 b15 b17 b2 b4 b5 b7 b8 b9
  ((36 * (S * S) * pop : Nat) : Int) + 2 * t4 + 8 * t2

/-- Chunked range checker for `evalCert6Fast ... (btreeGet depth6 reps6Tree idx) ≤ U`. -/
def checkRepsRange (S : Nat) (q0 q1 q3 q7 q2 : BTree (BTree Int)) (U depth6 : Nat)
    (reps6Tree : BTree Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, k + 1 =>
    decide (evalCert6Fast S q0 q1 q3 q7 q2 (btreeGet depth6 reps6Tree i) ≤ (U : Int)) &&
      checkRepsRange S q0 q1 q3 q7 q2 U depth6 reps6Tree (i + 1) k

theorem checkRepsRange_sound (S : Nat) (q0 q1 q3 q7 q2 : BTree (BTree Int)) (U depth6 : Nat)
    (reps6Tree : BTree Nat) (start len : Nat)
    (h : checkRepsRange S q0 q1 q3 q7 q2 U depth6 reps6Tree start len = true) :
    ∀ idx, start ≤ idx → idx < start + len →
      evalCert6Fast S q0 q1 q3 q7 q2 (btreeGet depth6 reps6Tree idx) ≤ (U : Int) := by
  induction len generalizing start with
  | zero => intro idx h1 h2; omega
  | succ k ih =>
    intro idx h1 h2
    unfold checkRepsRange at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hi : idx = start
    · subst hi; exact h.1
    · exact ih (start + 1) h.2 idx (by omega) (by omega)

/-! ### Equivalence Proof: `evalCert6Raw = evalCert6Fast` -/

private theorem sumFinInt_6 (f : Fin 6 → Int) :
    sumFinInt 6 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [sumFinInt, Int.zero_add]
  rfl

/-- Explicit 24-permutation sum over 4 vertices `(p0, p1, p2, p3)`. -/
private def sumPerm4 (g : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Int) (p0 p1 p2 p3 : Fin 6) : Int :=
  (g p0 p1 p2 p3 + g p0 p2 p1 p3 + g p1 p0 p2 p3 + g p1 p2 p0 p3 + g p2 p0 p1 p3 + g p2 p1 p0 p3) +
  (g p0 p1 p3 p2 + g p0 p3 p1 p2 + g p1 p0 p3 p2 + g p1 p3 p0 p2 + g p3 p0 p1 p2 + g p3 p1 p0 p2) +
  (g p0 p2 p3 p1 + g p0 p3 p2 p1 + g p2 p0 p3 p1 + g p2 p3 p0 p1 + g p3 p0 p2 p1 + g p3 p2 p0 p1) +
  (g p1 p2 p3 p0 + g p1 p3 p2 p0 + g p2 p1 p3 p0 + g p2 p3 p1 p0 + g p3 p1 p2 p0 + g p3 p2 p1 p0)

/-- Exact 4-loop collapse on `Fin 6` when `u = 4, w = 5`. -/
private theorem inner4_45_eq_sumPerm4 (g : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Int) :
    (sumFinInt 6 fun a => sumFinInt 6 fun b => sumFinInt 6 fun c => sumFinInt 6 fun d =>
      if dist6 a b c d 4 5 then g a b c d else 0) =
    sumPerm4 g 0 1 2 3 := by
  have h1 : ∀ a b c : Fin 6,
      (sumFinInt 6 fun d => if dist6 a b c d 4 5 then g a b c d else 0) =
      (if dist6 a b c 0 4 5 then g a b c 0 else 0) +
      (if dist6 a b c 1 4 5 then g a b c 1 else 0) +
      (if dist6 a b c 2 4 5 then g a b c 2 else 0) +
      (if dist6 a b c 3 4 5 then g a b c 3 else 0) := by
    intro a b c; rw [sumFinInt_6]
    have h4 : dist6 a b c 4 4 5 = false := by simp [dist6]
    have h5 : dist6 a b c 5 4 5 = false := by simp [dist6]
    simp only [h4, h5, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
  rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => sumFinInt_congr (fun c => h1 a b c)))]
  have h2 : ∀ a b : Fin 6,
      (sumFinInt 6 fun c =>
        (if dist6 a b c 0 4 5 then g a b c 0 else 0) +
        (if dist6 a b c 1 4 5 then g a b c 1 else 0) +
        (if dist6 a b c 2 4 5 then g a b c 2 else 0) +
        (if dist6 a b c 3 4 5 then g a b c 3 else 0)) =
      ((if dist6 a b 0 1 4 5 then g a b 0 1 else 0) + (if dist6 a b 0 2 4 5 then g a b 0 2 else 0) + (if dist6 a b 0 3 4 5 then g a b 0 3 else 0)) +
      ((if dist6 a b 1 0 4 5 then g a b 1 0 else 0) + (if dist6 a b 1 2 4 5 then g a b 1 2 else 0) + (if dist6 a b 1 3 4 5 then g a b 1 3 else 0)) +
      ((if dist6 a b 2 0 4 5 then g a b 2 0 else 0) + (if dist6 a b 2 1 4 5 then g a b 2 1 else 0) + (if dist6 a b 2 3 4 5 then g a b 2 3 else 0)) +
      ((if dist6 a b 3 0 4 5 then g a b 3 0 else 0) + (if dist6 a b 3 1 4 5 then g a b 3 1 else 0) + (if dist6 a b 3 2 4 5 then g a b 3 2 else 0)) := by
    intro a b; rw [sumFinInt_6]
    simp only [show ∀ x : Fin 6, dist6 a b x x 4 5 = false from fun x => by simp [dist6],
               show ∀ x : Fin 6, dist6 a b 4 x 4 5 = false from fun x => by simp [dist6],
               show ∀ x : Fin 6, dist6 a b 5 x 4 5 = false from fun x => by simp [dist6],
               Bool.false_eq_true, ↓reduceIte, Int.add_zero, Int.zero_add]
  rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => h2 a b))]
  have h3 : ∀ a : Fin 6,
      (sumFinInt 6 fun b =>
        ((if dist6 a b 0 1 4 5 then g a b 0 1 else 0) + (if dist6 a b 0 2 4 5 then g a b 0 2 else 0) + (if dist6 a b 0 3 4 5 then g a b 0 3 else 0)) +
        ((if dist6 a b 1 0 4 5 then g a b 1 0 else 0) + (if dist6 a b 1 2 4 5 then g a b 1 2 else 0) + (if dist6 a b 1 3 4 5 then g a b 1 3 else 0)) +
        ((if dist6 a b 2 0 4 5 then g a b 2 0 else 0) + (if dist6 a b 2 1 4 5 then g a b 2 1 else 0) + (if dist6 a b 2 3 4 5 then g a b 2 3 else 0)) +
        ((if dist6 a b 3 0 4 5 then g a b 3 0 else 0) + (if dist6 a b 3 1 4 5 then g a b 3 1 else 0) + (if dist6 a b 3 2 4 5 then g a b 3 2 else 0))) =
      ((if dist6 a 0 1 2 4 5 then g a 0 1 2 else 0) + (if dist6 a 0 1 3 4 5 then g a 0 1 3 else 0) +
       (if dist6 a 0 2 1 4 5 then g a 0 2 1 else 0) + (if dist6 a 0 2 3 4 5 then g a 0 2 3 else 0) +
       (if dist6 a 0 3 1 4 5 then g a 0 3 1 else 0) + (if dist6 a 0 3 2 4 5 then g a 0 3 2 else 0)) +
      ((if dist6 a 1 0 2 4 5 then g a 1 0 2 else 0) + (if dist6 a 1 0 3 4 5 then g a 1 0 3 else 0) +
       (if dist6 a 1 2 0 4 5 then g a 1 2 0 else 0) + (if dist6 a 1 2 3 4 5 then g a 1 2 3 else 0) +
       (if dist6 a 1 3 0 4 5 then g a 1 3 0 else 0) + (if dist6 a 1 3 2 4 5 then g a 1 3 2 else 0)) +
      ((if dist6 a 2 0 1 4 5 then g a 2 0 1 else 0) + (if dist6 a 2 0 3 4 5 then g a 2 0 3 else 0) +
       (if dist6 a 2 1 0 4 5 then g a 2 1 0 else 0) + (if dist6 a 2 1 3 4 5 then g a 2 1 3 else 0) +
       (if dist6 a 2 3 0 4 5 then g a 2 3 0 else 0) + (if dist6 a 2 3 1 4 5 then g a 2 3 1 else 0)) +
      ((if dist6 a 3 0 1 4 5 then g a 3 0 1 else 0) + (if dist6 a 3 0 2 4 5 then g a 3 0 2 else 0) +
       (if dist6 a 3 1 0 4 5 then g a 3 1 0 else 0) + (if dist6 a 3 1 2 4 5 then g a 3 1 2 else 0) +
       (if dist6 a 3 2 0 4 5 then g a 3 2 0 else 0) + (if dist6 a 3 2 1 4 5 then g a 3 2 1 else 0)) := by
    intro a; rw [sumFinInt_6]
    simp only [show ∀ x y : Fin 6, dist6 a x x y 4 5 = false from fun x y => by simp [dist6],
               show ∀ x y : Fin 6, dist6 a x y x 4 5 = false from fun x y => by simp [dist6],
               show ∀ x y : Fin 6, dist6 a 4 x y 4 5 = false from fun x y => by simp [dist6],
               show ∀ x y : Fin 6, dist6 a 5 x y 4 5 = false from fun x y => by simp [dist6],
               Bool.false_eq_true, ↓reduceIte, Int.add_zero, Int.zero_add]
    omega
  rw [sumFinInt_congr h3, sumFinInt_6]
  simp only [show ∀ x y z : Fin 6, dist6 x x y z 4 5 = false from fun x y z => by simp [dist6],
             show ∀ x y z : Fin 6, dist6 x y x z 4 5 = false from fun x y z => by simp [dist6],
             show ∀ x y z : Fin 6, dist6 x y z x 4 5 = false from fun x y z => by simp [dist6],
             show ∀ x y z : Fin 6, dist6 4 x y z 4 5 = false from fun x y z => by simp [dist6],
             show ∀ x y z : Fin 6, dist6 5 x y z 4 5 = false from fun x y z => by simp [dist6],
             show dist6 (0 : Fin 6) 1 2 3 4 5 = true from by decide, show dist6 (0 : Fin 6) 1 3 2 4 5 = true from by decide,
             show dist6 (0 : Fin 6) 2 1 3 4 5 = true from by decide, show dist6 (0 : Fin 6) 2 3 1 4 5 = true from by decide,
             show dist6 (0 : Fin 6) 3 1 2 4 5 = true from by decide, show dist6 (0 : Fin 6) 3 2 1 4 5 = true from by decide,
             show dist6 (1 : Fin 6) 0 2 3 4 5 = true from by decide, show dist6 (1 : Fin 6) 0 3 2 4 5 = true from by decide,
             show dist6 (1 : Fin 6) 2 0 3 4 5 = true from by decide, show dist6 (1 : Fin 6) 2 3 0 4 5 = true from by decide,
             show dist6 (1 : Fin 6) 3 0 2 4 5 = true from by decide, show dist6 (1 : Fin 6) 3 2 0 4 5 = true from by decide,
             show dist6 (2 : Fin 6) 0 1 3 4 5 = true from by decide, show dist6 (2 : Fin 6) 0 3 1 4 5 = true from by decide,
             show dist6 (2 : Fin 6) 1 0 3 4 5 = true from by decide, show dist6 (2 : Fin 6) 1 3 0 4 5 = true from by decide,
             show dist6 (2 : Fin 6) 3 0 1 4 5 = true from by decide, show dist6 (2 : Fin 6) 3 1 0 4 5 = true from by decide,
             show dist6 (3 : Fin 6) 0 1 2 4 5 = true from by decide, show dist6 (3 : Fin 6) 0 2 1 4 5 = true from by decide,
             show dist6 (3 : Fin 6) 1 0 2 4 5 = true from by decide, show dist6 (3 : Fin 6) 1 2 0 4 5 = true from by decide,
             show dist6 (3 : Fin 6) 2 0 1 4 5 = true from by decide, show dist6 (3 : Fin 6) 2 1 0 4 5 = true from by decide,
             Bool.false_eq_true, ↓reduceIte, Int.add_zero, Int.zero_add]
  unfold sumPerm4
  omega

/-- Pigeonhole on `Fin 6`: 6 pairwise-distinct elements cover every `x : Fin 6`. -/
private theorem fin6_surj_of_dist6 {p0 p1 p2 p3 u w : Fin 6}
    (hd : dist6 p0 p1 p2 p3 u w = true) (x : Fin 6) :
    x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = u ∨ x = w := by
  by_cases h0 : x = p0; · exact Or.inl h0
  by_cases h1 : x = p1; · exact Or.inr (Or.inl h1)
  by_cases h2 : x = p2; · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : x = p3; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  by_cases h4 : x = u;  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  by_cases h5 : x = w;  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
  exfalso
  unfold dist6 at hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  rcases hd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n01, n02⟩, n03⟩, n04⟩, n05⟩, n12⟩, n13⟩, n14⟩, n15⟩, n23⟩, n24⟩, n25⟩, n34⟩, n35⟩, n45⟩
  have hsum_eq :
      (sumFin 6 fun i =>
        (if i = p0 then 1 else 0) + (if i = p1 then 1 else 0) + (if i = p2 then 1 else 0) +
        (if i = p3 then 1 else 0) + (if i = u then 1 else 0) + (if i = w then 1 else 0)) = 6 := by
    simp only [sumFin_add, sumFin_ite_eq]
  have hsum_le :
      (sumFin 6 fun i =>
        (if i = p0 then 1 else 0) + (if i = p1 then 1 else 0) + (if i = p2 then 1 else 0) +
        (if i = p3 then 1 else 0) + (if i = u then 1 else 0) + (if i = w then 1 else 0)) ≤
      (sumFin 6 fun i => if i = x then 0 else 1) := by
    apply sumFin_le_sumFin; intro i
    by_cases ix : i = x; · subst ix; simp [h0, h1, h2, h3, h4, h5]
    by_cases i0 : i = p0; · subst i0; simp [ix, n01, n02, n03, n04, n05]
    by_cases i1 : i = p1; · subst i1; simp [ix, Ne.symm n01, n12, n13, n14, n15]
    by_cases i2 : i = p2; · subst i2; simp [ix, Ne.symm n02, Ne.symm n12, n23, n24, n25]
    by_cases i3 : i = p3; · subst i3; simp [ix, Ne.symm n03, Ne.symm n13, Ne.symm n23, n34, n35]
    by_cases i4 : i = u;  · subst i4; simp [ix, Ne.symm n04, Ne.symm n14, Ne.symm n24, Ne.symm n34, n45]
    by_cases i5 : i = w;  · subst i5; simp [ix, Ne.symm n05, Ne.symm n15, Ne.symm n25, Ne.symm n35, Ne.symm n45]
    simp [ix, i0, i1, i2, i3, i4, i5]
  have h5_eq : (sumFin 6 fun i => if i = x then 0 else 1) = 5 := by
    have h6 : (sumFin 6 fun i => if i = x then 0 else 1) + (sumFin 6 fun i => if i = x then 1 else 0) = 6 := by
      rw [← sumFin_add]
      have hc : (sumFin 6 fun i => (if i = x then 0 else 1) + (if i = x then 1 else 0)) = sumFin 6 (fun _ => 1) := by
        apply sumFin_congr; intro i; by_cases hi : i = x <;> simp [hi]
      rw [hc, sumFin_const]
    rw [sumFin_ite_eq] at h6; omega
  omega

/-- Generic bijection collapse: for ANY distinct `(p0, p1, p2, p3, u, w) : Fin 6`, the 4-loop
    `sumFinInt` over `(a, b, c, d)` with `dist6 a b c d u w` equals `sumPerm4 g p0 p1 p2 p3`. -/
private theorem inner4_eq_sumPerm4 (g : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Int)
    (p0 p1 p2 p3 u w : Fin 6) (hd : dist6 p0 p1 p2 p3 u w = true) :
    (sumFinInt 6 fun a => sumFinInt 6 fun b => sumFinInt 6 fun c => sumFinInt 6 fun d =>
      if dist6 a b c d u w then g a b c d else 0) =
    sumPerm4 g p0 p1 p2 p3 := by
  let e : Fin 6 → Fin 6 := vec6 p0 p1 p2 p3 u w
  have hinj : Function.Injective e := vec6_injective_of_dist6 hd
  let eInv (x : Fin 6) : Fin 6 :=
    if x == p0 then 0 else if x == p1 then 1 else if x == p2 then 2
    else if x == p3 then 3 else if x == u then 4 else 5
  have hL : ∀ i : Fin 6, eInv (e i) = i := by
    have hd' := hd
    unfold dist6 at hd'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
    rcases hd' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h05⟩, h12⟩, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩
    intro i
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [e, eInv, vec6, Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h04, Ne.symm h05,
            Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15,
            Ne.symm h23, Ne.symm h24, Ne.symm h25, Ne.symm h34, Ne.symm h35, Ne.symm h45]
  have hR : ∀ x : Fin 6, e (eInv x) = x := by
    intro x
    rcases fin6_surj_of_dist6 hd x with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show x = e 0 from rfl, hL 0]
    · rw [show x = e 1 from rfl, hL 1]
    · rw [show x = e 2 from rfl, hL 2]
    · rw [show x = e 3 from rfl, hL 3]
    · rw [show x = e 4 from rfl, hL 4]
    · rw [show x = e 5 from rfl, hL 5]
  have hdist : ∀ a b c d : Fin 6, dist6 (e a) (e b) (e c) (e d) u w = dist6 a b c d 4 5 := by
    intro a b c d
    change dist6 (e a) (e b) (e c) (e d) (e 4) (e 5) = dist6 a b c d 4 5
    have hne : ∀ x y : Fin 6, decide (e x ≠ e y) = decide (x ≠ y) := fun x y => by
      by_cases hxy : x = y
      · subst hxy; simp
      · have : e x ≠ e y := fun h => hxy (hinj h)
        simp [hxy, this]
    unfold dist6; simp only [hne]
  rw [← sumFinInt_equiv e eInv hL hR (fun a => sumFinInt 6 fun b => sumFinInt 6 fun c => sumFinInt 6 fun d => if dist6 a b c d u w then g a b c d else 0)]
  rw [sumFinInt_congr (fun a => (sumFinInt_equiv e eInv hL hR (fun b => sumFinInt 6 fun c => sumFinInt 6 fun d => if dist6 (e a) b c d u w then g (e a) b c d else 0)).symm)]
  rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => (sumFinInt_equiv e eInv hL hR (fun c => sumFinInt 6 fun d => if dist6 (e a) (e b) c d u w then g (e a) (e b) c d else 0)).symm))]
  rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => sumFinInt_congr (fun c => (sumFinInt_equiv e eInv hL hR (fun d => if dist6 (e a) (e b) (e c) d u w then g (e a) (e b) (e c) d else 0)).symm)))]
  have hrew :
      (sumFinInt 6 fun a => sumFinInt 6 fun b => sumFinInt 6 fun c => sumFinInt 6 fun d =>
        if dist6 (e a) (e b) (e c) (e d) u w then g (e a) (e b) (e c) (e d) else 0) =
      (sumFinInt 6 fun a => sumFinInt 6 fun b => sumFinInt 6 fun c => sumFinInt 6 fun d =>
        if dist6 a b c d 4 5 then g (e a) (e b) (e c) (e d) else 0) := by
    apply sumFinInt_congr; intro a; apply sumFinInt_congr; intro b
    apply sumFinInt_congr; intro c; apply sumFinInt_congr; intro d
    rw [hdist a b c d]
  rw [hrew, inner4_45_eq_sumPerm4 (fun a b c d => g (e a) (e b) (e c) (e d))]
  rfl

/-- Symmetry of `flag4` in any pair of edges inside `{a, b, c, d, u}`. -/
private theorem flag4_eq_mkFlag4 (G : Hypergraph3 6) (a b c d u : Fin 6) :
    flag4 G a b c d u =
    mkFlag4 (b2n (G.edge a b u)) (b2n (G.edge a c u)) (b2n (G.edge a d u))
            (b2n (G.edge b c u)) (b2n (G.edge b d u)) (b2n (G.edge c d u)) := rfl

private theorem edge_sym_3 (G : Hypergraph3 6) (x y z : Fin 6) :
    G.edge x z y = G.edge x y z ∧
    G.edge y x z = G.edge x y z ∧
    G.edge y z x = G.edge x y z ∧
    G.edge z x y = G.edge x y z ∧
    G.edge z y x = G.edge x y z := by
  refine ⟨(G.sym23 x y z).symm, (G.sym12 x y z).symm, ?_, ?_, ?_⟩
  · rw [G.sym23 y z x, G.sym12 y x z]
  · rw [G.sym12 z x y, G.sym23 x z y]
  · rw [G.sym12 z y x, G.sym23 y z x, G.sym12 y x z]

/-- **Core Type-4 Quad Collapse**: for ANY 6-graph `G` and ANY 6 vertices `(p0,p1,p2,p3,u,w)`,
    the 24-permutation sum of `q4Eval` equals `evalQuadFast`! -/
private theorem sumPerm4_eq_evalQuadFast (q0 q1 q3 q7 : BTree (BTree Int))
    (G : Hypergraph3 6) (p0 p1 p2 p3 u w : Fin 6) :
    sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d u) (flag4 G a b c d w))
      p0 p1 p2 p3 =
    evalQuadFast q0 q1 q3 q7
      (b2n (G.edge p0 p1 p2)) (b2n (G.edge p0 p1 p3)) (b2n (G.edge p0 p2 p3)) (b2n (G.edge p1 p2 p3))
      (b2n (G.edge p0 p1 u)) (b2n (G.edge p0 p2 u)) (b2n (G.edge p0 p3 u))
      (b2n (G.edge p1 p2 u)) (b2n (G.edge p1 p3 u)) (b2n (G.edge p2 p3 u))
      (b2n (G.edge p0 p1 w)) (b2n (G.edge p0 p2 w)) (b2n (G.edge p0 p3 w))
      (b2n (G.edge p1 p2 w)) (b2n (G.edge p1 p3 w)) (b2n (G.edge p2 p3 w)) := by
  have s012 := edge_sym_3 G p0 p1 p2
  have s013 := edge_sym_3 G p0 p1 p3
  have s023 := edge_sym_3 G p0 p2 p3
  have s123 := edge_sym_3 G p1 p2 p3
  have su01 := G.sym12 p0 p1 u; have su02 := G.sym12 p0 p2 u; have su03 := G.sym12 p0 p3 u
  have su12 := G.sym12 p1 p2 u; have su13 := G.sym12 p1 p3 u; have su23 := G.sym12 p2 p3 u
  have sw01 := G.sym12 p0 p1 w; have sw02 := G.sym12 p0 p2 w; have sw03 := G.sym12 p0 p3 w
  have sw12 := G.sym12 p1 p2 w; have sw13 := G.sym12 p1 p3 w; have sw23 := G.sym12 p2 p3 w
  unfold sumPerm4 mask4 flag4
  simp only [s012.1, s012.2.1, s012.2.2.1, s012.2.2.2.1, s012.2.2.2.2,
             s013.1, s013.2.1, s013.2.2.1, s013.2.2.2.1, s013.2.2.2.2,
             s023.1, s023.2.1, s023.2.2.1, s023.2.2.2.1, s023.2.2.2.2,
             s123.1, s123.2.1, s123.2.2.1, s123.2.2.2.1, s123.2.2.2.2,
             su01, su02, su03, su12, su13, su23,
             sw01, sw02, sw03, sw12, sw13, sw23]
  cases G.edge p0 p1 p2 <;> cases G.edge p0 p1 p3 <;> cases G.edge p0 p2 p3 <;> cases G.edge p1 p2 p3 <;>
    (simp only [show b2n false = 0 from rfl, show b2n true = 1 from rfl]
     dsimp only [q4Eval, evalQuadFast, eval6PermsD, eval4PermsAB, eval6PermsA, mkFlag4]
     simp only [Nat.reduceMul, Nat.reduceAdd]
     try omega)

/-- `flag2 G a b c d` is symmetric in `(c, d)`. -/
private theorem flag2_sym_cd (G : Hypergraph3 6) (a b c d : Fin 6) :
    flag2 G a b d c = flag2 G a b c d := by
  unfold flag2
  rw [G.sym23 a c d, G.sym23 b c d]
  have h01 : ∀ x y : Nat,
      (if y ≤ x then y else x) + 2 * (if y ≤ x then x else y) =
      (if x ≤ y then x else y) + 2 * (if x ≤ y then y else x) := by
    intro x y; split <;> split <;> omega
  dsimp only
  rw [h01 (b2n (G.edge a b c)) (b2n (G.edge a b d))]

/-- **Core Type-2 Pair Collapse**: for ANY symmetric `q2` and ANY 6-graph `G`, the 24-permutation
    sum of `q2 (flag2 a b c d) (flag2 a b u w)` equals `8 * evalPair2Fast`! -/
private theorem sumPerm4_eq_8_evalPair2Fast (q2 : BTree (BTree Int))
    (hq2_sym : ∀ r c, r < 16 → c < 16 → btreeMatGet 4 q2 r c = btreeMatGet 4 q2 c r)
    (G : Hypergraph3 6) (a b r0 r1 r2 r3 : Fin 6) :
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G a b c d) (flag2 G a b u w)) r0 r1 r2 r3 =
    8 * evalPair2Fast q2
      (b2n (G.edge a b r0)) (b2n (G.edge a b r1)) (b2n (G.edge a b r2)) (b2n (G.edge a b r3))
      (b2n (G.edge a r0 r1)) (b2n (G.edge a r0 r2)) (b2n (G.edge a r0 r3))
      (b2n (G.edge a r1 r2)) (b2n (G.edge a r1 r3)) (b2n (G.edge a r2 r3))
      (b2n (G.edge b r0 r1)) (b2n (G.edge b r0 r2)) (b2n (G.edge b r0 r3))
      (b2n (G.edge b r1 r2)) (b2n (G.edge b r1 r3)) (b2n (G.edge b r2 r3)) := by
  have hlt : ∀ x y : Fin 6, flag2 G a b x y < 16 := by
    intro x y; unfold flag2
    cases G.edge a b x <;> cases G.edge a b y <;> cases G.edge a x y <;> cases G.edge b x y <;> decide
  have hsym : ∀ x y z t : Fin 6,
      btreeMatGet 4 q2 (flag2 G a b x y) (flag2 G a b z t) =
      btreeMatGet 4 q2 (flag2 G a b z t) (flag2 G a b x y) :=
    fun x y z t => hq2_sym _ _ (hlt x y) (hlt z t)
  unfold sumPerm4
  simp only [flag2_sym_cd G a b r0 r1, flag2_sym_cd G a b r0 r2, flag2_sym_cd G a b r0 r3,
             flag2_sym_cd G a b r1 r2, flag2_sym_cd G a b r1 r3, flag2_sym_cd G a b r2 r3]
  rw [hsym r2 r3 r0 r1, hsym r1 r3 r0 r2, hsym r1 r2 r0 r3]
  unfold evalPair2Fast mkFlag2 flag2
  dsimp only
  omega

/-- Edge count of `decode6 m` equals the popcount of the 20 bits of `m`. -/
private theorem edgeCount_decode6 (m : Nat) :
    (decode6 m).edgeCount =
    (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) +
    ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1) +
    ((m >>> 8) &&& 1) + ((m >>> 9) &&& 1) + ((m >>> 10) &&& 1) + ((m >>> 11) &&& 1) +
    ((m >>> 12) &&& 1) + ((m >>> 13) &&& 1) + ((m >>> 14) &&& 1) + ((m >>> 15) &&& 1) +
    ((m >>> 16) &&& 1) + ((m >>> 17) &&& 1) + ((m >>> 18) &&& 1) + ((m >>> 19) &&& 1) := by
  have hbit : ∀ k : Nat, (if ((m >>> k) &&& 1) == 1 then 1 else 0) = ((m >>> k) &&& 1) := by
    intro k
    have h01 : (m >>> k) &&& 1 = 0 ∨ (m >>> k) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
    rcases h01 with h | h <;> rw [h] <;> rfl
  have hsum6 : ∀ f : Fin 6 → Nat, sumFin 6 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := fun f => by
    simp only [sumFin, Nat.zero_add]; rfl
  unfold Hypergraph3.edgeCount
  have h1 : ∀ (i j : Fin 6),
      (sumFin 6 fun k => if (decide (i.val < j.val) && decide (j.val < k.val) && (decode6 m).edge i j k) = true then 1 else 0) =
      cond (decide (i.val < j.val))
        (cond (decide (j.val < 0)) (if (decode6 m).edge i j 0 = true then 1 else 0) 0 +
         cond (decide (j.val < 1)) (if (decode6 m).edge i j 1 = true then 1 else 0) 0 +
         cond (decide (j.val < 2)) (if (decode6 m).edge i j 2 = true then 1 else 0) 0 +
         cond (decide (j.val < 3)) (if (decode6 m).edge i j 3 = true then 1 else 0) 0 +
         cond (decide (j.val < 4)) (if (decode6 m).edge i j 4 = true then 1 else 0) 0 +
         cond (decide (j.val < 5)) (if (decode6 m).edge i j 5 = true then 1 else 0) 0)
        0 := by
    intro i j
    cases hij : decide (i.val < j.val)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumFin_const, Nat.mul_zero, Bool.cond_false]
    · rw [hsum6]; simp only [Bool.true_and, Bool.cond_true]
      have hc : ∀ (k : Fin 6),
          (if (decide (j.val < k.val) && (decode6 m).edge i j k) = true then 1 else 0) =
          cond (decide (j.val < k.val)) (if (decode6 m).edge i j k = true then 1 else 0) 0 := by
        intro k; cases decide (j.val < k.val) <;> simp
      simp only [hc]; rfl
  have hv : (0 : Fin 6).val = 0 ∧ (1 : Fin 6).val = 1 ∧ (2 : Fin 6).val = 2 ∧
      (3 : Fin 6).val = 3 ∧ (4 : Fin 6).val = 4 ∧ (5 : Fin 6).val = 5 := by decide
  rw [sumFin_congr (fun i => sumFin_congr (fun j => h1 i j))]
  simp only [hsum6, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2,
             Nat.reduceLT, decide_true, decide_false, Bool.cond_true, Bool.cond_false,
             Nat.add_zero, Nat.zero_add]
  have he : ∀ (a b c : Fin 6), a ≠ b → a ≠ c → b ≠ c →
      (if (decode6 m).edge a b c = true then 1 else 0) = ((m >>> tripleBit6 a.val b.val c.val) &&& 1) := by
    intro a b c h1 h2 h3
    unfold decode6 bitEdge6
    simp only [h1, h2, h3, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    exact hbit (tripleBit6 a.val b.val c.val)
  simp only [
    he 0 1 2 (by decide) (by decide) (by decide), he 0 1 3 (by decide) (by decide) (by decide),
    he 0 1 4 (by decide) (by decide) (by decide), he 0 1 5 (by decide) (by decide) (by decide),
    he 0 2 3 (by decide) (by decide) (by decide), he 0 2 4 (by decide) (by decide) (by decide),
    he 0 2 5 (by decide) (by decide) (by decide), he 0 3 4 (by decide) (by decide) (by decide),
    he 0 3 5 (by decide) (by decide) (by decide), he 0 4 5 (by decide) (by decide) (by decide),
    he 1 2 3 (by decide) (by decide) (by decide), he 1 2 4 (by decide) (by decide) (by decide),
    he 1 2 5 (by decide) (by decide) (by decide), he 1 3 4 (by decide) (by decide) (by decide),
    he 1 3 5 (by decide) (by decide) (by decide), he 1 4 5 (by decide) (by decide) (by decide),
    he 2 3 4 (by decide) (by decide) (by decide), he 2 3 5 (by decide) (by decide) (by decide),
    he 2 4 5 (by decide) (by decide) (by decide), he 3 4 5 (by decide) (by decide) (by decide),
    hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2,
    tripleBit6, Nat.reduceLT, ↓reduceIte, Nat.shiftRight_zero]
  omega

/-- Edge-bit extraction helper for `decode6 m`. -/
private theorem b2n_decode6_edge (m : Nat) (a b c : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    b2n ((decode6 m).edge a b c) = ((m >>> tripleBit6 a.val b.val c.val) &&& 1) := by
  unfold decode6 bitEdge6
  simp only [hab, hac, hbc, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
  have h01 : (m >>> tripleBit6 a.val b.val c.val) &&& 1 = 0 ∨
             (m >>> tripleBit6 a.val b.val c.val) &&& 1 = 1 := by
    rw [Nat.and_one_is_mod]; omega
  rcases h01 with h | h <;> rw [h] <;> rfl

/-- Collapses the type-4 `sumDist6` over `Fin 6` into `2 *` the sum over 15 unordered pairs `{u, w}`. -/
private theorem sumDist6_fin6_type4 (q0 q1 q3 q7 : BTree (BTree Int))
    (hq0_sym : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q0 r c = btreeMatGet 6 q0 c r)
    (hq1_sym : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q1 r c = btreeMatGet 6 q1 c r)
    (hq3_sym : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q3 r c = btreeMatGet 6 q3 c r)
    (hq7_sym : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q7 r c = btreeMatGet 6 q7 c r)
    (G : Hypergraph3 6) :
    sumDist6 (fun a b c d u w => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d u) (flag4 G a b c d w)) =
    2 * (
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 0) (flag4 G a b c d 1)) 2 3 4 5 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 0) (flag4 G a b c d 2)) 1 3 4 5 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 0) (flag4 G a b c d 3)) 1 2 4 5 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 0) (flag4 G a b c d 4)) 1 2 3 5 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 0) (flag4 G a b c d 5)) 1 2 3 4 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 1) (flag4 G a b c d 2)) 0 3 4 5 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 1) (flag4 G a b c d 3)) 0 2 4 5 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 1) (flag4 G a b c d 4)) 0 2 3 5 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 1) (flag4 G a b c d 5)) 0 2 3 4 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 2) (flag4 G a b c d 3)) 0 1 4 5 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 2) (flag4 G a b c d 4)) 0 1 3 5 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 2) (flag4 G a b c d 5)) 0 1 3 4 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 3) (flag4 G a b c d 4)) 0 1 2 5 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 3) (flag4 G a b c d 5)) 0 1 2 4 +
      sumPerm4 (fun a b c d => q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d 4) (flag4 G a b c d 5)) 0 1 2 3) := by
  let F (a b c d u w : Fin 6) : Int :=
    q4Eval q0 q1 q3 q7 (mask4 G a b c d) (flag4 G a b c d u) (flag4 G a b c d w)
  let I (u w : Fin 6) : Int :=
    sumFinInt 6 fun a => sumFinInt 6 fun b => sumFinInt 6 fun c => sumFinInt 6 fun d =>
      if dist6 a b c d u w then F a b c d u w else 0
  -- Move (u, w) to the outer two loops via sumFinInt_swap.
  have hpull_uw : sumDist6 F = sumFinInt 6 (fun u => sumFinInt 6 fun w => I u w) := by
    unfold sumDist6
    -- Pull u past d, c, b, a (4 swaps), then w past d, c, b, a (4 swaps).
    have h1 : ∀ a b c : Fin 6,
        (sumFinInt 6 fun d => sumFinInt 6 fun u => sumFinInt 6 fun w => if dist6 a b c d u w then F a b c d u w else 0) =
        (sumFinInt 6 fun u => sumFinInt 6 fun w => sumFinInt 6 fun d => if dist6 a b c d u w then F a b c d u w else 0) := by
      intro a b c
      rw [sumFinInt_swap]
      apply sumFinInt_congr; intro u; rw [sumFinInt_swap]
    rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => sumFinInt_congr (fun c => h1 a b c)))]
    have h2 : ∀ a b : Fin 6,
        (sumFinInt 6 fun c => sumFinInt 6 fun u => sumFinInt 6 fun w => sumFinInt 6 fun d => if dist6 a b c d u w then F a b c d u w else 0) =
        (sumFinInt 6 fun u => sumFinInt 6 fun w => sumFinInt 6 fun c => sumFinInt 6 fun d => if dist6 a b c d u w then F a b c d u w else 0) := by
      intro a b
      rw [sumFinInt_swap]
      apply sumFinInt_congr; intro u; rw [sumFinInt_swap]
    rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => h2 a b))]
    have h3 : ∀ a : Fin 6,
        (sumFinInt 6 fun b => sumFinInt 6 fun u => sumFinInt 6 fun w => sumFinInt 6 fun c => sumFinInt 6 fun d => if dist6 a b c d u w then F a b c d u w else 0) =
        (sumFinInt 6 fun u => sumFinInt 6 fun w => sumFinInt 6 fun b => sumFinInt 6 fun c => sumFinInt 6 fun d => if dist6 a b c d u w then F a b c d u w else 0) := by
      intro a
      rw [sumFinInt_swap]
      apply sumFinInt_congr; intro u; rw [sumFinInt_swap]
    rw [sumFinInt_congr h3]
    rw [sumFinInt_swap]
    apply sumFinInt_congr; intro u; rw [sumFinInt_swap]
  have hdiag : ∀ u : Fin 6, I u u = 0 := by
    intro u; dsimp only [I]
    have h0 : ∀ a b c d : Fin 6, dist6 a b c d u u = false := fun a b c d => by simp [dist6]
    simp only [h0, Bool.false_eq_true, ↓reduceIte, sumFinInt_const, Int.mul_zero]
  have hsym : ∀ u w : Fin 6, I w u = I u w := by
    intro u w; dsimp only [I]
    apply sumFinInt_congr; intro a; apply sumFinInt_congr; intro b
    apply sumFinInt_congr; intro c; apply sumFinInt_congr; intro d
    have hd : dist6 a b c d w u = dist6 a b c d u w := by
      unfold dist6
      by_cases h1 : a = b; · subst h1; simp
      by_cases h2 : a = c; · subst h2; simp
      by_cases h3 : a = d; · subst h3; simp
      by_cases h4 : a = u; · subst h4; simp
      by_cases h5 : a = w; · subst h5; simp
      by_cases h6 : b = c; · subst h6; simp
      by_cases h7 : b = d; · subst h7; simp
      by_cases h8 : b = u; · subst h8; simp
      by_cases h9 : b = w; · subst h9; simp
      by_cases h10 : c = d; · subst h10; simp
      by_cases h11 : c = u; · subst h11; simp
      by_cases h12 : c = w; · subst h12; simp
      by_cases h13 : d = u; · subst h13; simp
      by_cases h14 : d = w; · subst h14; simp
      by_cases h15 : u = w; · subst h15; simp
      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Ne.symm h15]
    rw [hd]
    have hF : F a b c d w u = F a b c d u w := by
      have hf64 : ∀ x : Fin 6, flag4 G a b c d x < 64 := by
        intro x; unfold flag4
        cases G.edge a b x <;> cases G.edge a c x <;> cases G.edge a d x <;>
        cases G.edge b c x <;> cases G.edge b d x <;> cases G.edge c d x <;> decide
      dsimp only [F]; unfold q4Eval
      split
      · exact hq0_sym _ _ (hf64 w) (hf64 u)
      · exact hq1_sym _ _ (hf64 w) (hf64 u)
      · exact hq3_sym _ _ (hf64 w) (hf64 u)
      · exact hq7_sym _ _ (hf64 w) (hf64 u)
      · rfl
    rw [hF]
  have h15 : sumFinInt 6 (fun u => sumFinInt 6 fun w => I u w) =
      2 * (I 0 1 + I 0 2 + I 0 3 + I 0 4 + I 0 5 +
           I 1 2 + I 1 3 + I 1 4 + I 1 5 +
           I 2 3 + I 2 4 + I 2 5 +
           I 3 4 + I 3 5 + I 4 5) := by
    rw [sumFinInt_6]; simp only [sumFinInt_6, hdiag, hsym 0 1, hsym 0 2, hsym 0 3, hsym 0 4, hsym 0 5,
      hsym 1 2, hsym 1 3, hsym 1 4, hsym 1 5, hsym 2 3, hsym 2 4, hsym 2 5, hsym 3 4, hsym 3 5, hsym 4 5]
    omega
  change sumDist6 F = _
  rw [hpull_uw, h15]
  congr 1
  simp only [I,
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 0 1) 2 3 4 5 0 1 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 0 2) 1 3 4 5 0 2 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 0 3) 1 2 4 5 0 3 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 0 4) 1 2 3 5 0 4 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 0 5) 1 2 3 4 0 5 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 1 2) 0 3 4 5 1 2 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 1 3) 0 2 4 5 1 3 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 1 4) 0 2 3 5 1 4 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 1 5) 0 2 3 4 1 5 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 2 3) 0 1 4 5 2 3 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 2 4) 0 1 3 5 2 4 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 2 5) 0 1 3 4 2 5 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 3 4) 0 1 2 5 3 4 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 3 5) 0 1 2 4 3 5 (by decide),
    inner4_eq_sumPerm4 (fun a b c d => F a b c d 4 5) 0 1 2 3 4 5 (by decide)]
  rfl

/-- Collapses the type-2 `sumDist6` over `Fin 6` into the 30 ordered pairs `(a, b)`. -/
private theorem sumDist6_fin6_type2 (q2 : BTree (BTree Int)) (G : Hypergraph3 6) :
    sumDist6 (fun a b c d u w => btreeMatGet 4 q2 (flag2 G a b c d) (flag2 G a b u w)) =
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 0 1 c d) (flag2 G 0 1 u w)) 2 3 4 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 0 2 c d) (flag2 G 0 2 u w)) 1 3 4 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 0 3 c d) (flag2 G 0 3 u w)) 1 2 4 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 0 4 c d) (flag2 G 0 4 u w)) 1 2 3 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 0 5 c d) (flag2 G 0 5 u w)) 1 2 3 4 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 1 0 c d) (flag2 G 1 0 u w)) 2 3 4 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 1 2 c d) (flag2 G 1 2 u w)) 0 3 4 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 1 3 c d) (flag2 G 1 3 u w)) 0 2 4 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 1 4 c d) (flag2 G 1 4 u w)) 0 2 3 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 1 5 c d) (flag2 G 1 5 u w)) 0 2 3 4 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 2 0 c d) (flag2 G 2 0 u w)) 1 3 4 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 2 1 c d) (flag2 G 2 1 u w)) 0 3 4 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 2 3 c d) (flag2 G 2 3 u w)) 0 1 4 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 2 4 c d) (flag2 G 2 4 u w)) 0 1 3 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 2 5 c d) (flag2 G 2 5 u w)) 0 1 3 4 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 3 0 c d) (flag2 G 3 0 u w)) 1 2 4 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 3 1 c d) (flag2 G 3 1 u w)) 0 2 4 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 3 2 c d) (flag2 G 3 2 u w)) 0 1 4 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 3 4 c d) (flag2 G 3 4 u w)) 0 1 2 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 3 5 c d) (flag2 G 3 5 u w)) 0 1 2 4 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 4 0 c d) (flag2 G 4 0 u w)) 1 2 3 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 4 1 c d) (flag2 G 4 1 u w)) 0 2 3 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 4 2 c d) (flag2 G 4 2 u w)) 0 1 3 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 4 3 c d) (flag2 G 4 3 u w)) 0 1 2 5 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 4 5 c d) (flag2 G 4 5 u w)) 0 1 2 3 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 5 0 c d) (flag2 G 5 0 u w)) 1 2 3 4 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 5 1 c d) (flag2 G 5 1 u w)) 0 2 3 4 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 5 2 c d) (flag2 G 5 2 u w)) 0 1 3 4 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 5 3 c d) (flag2 G 5 3 u w)) 0 1 2 4 +
    sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 5 4 c d) (flag2 G 5 4 u w)) 0 1 2 3 := by
  have hd_rot : ∀ a b c d u w : Fin 6, dist6 a b c d u w = dist6 c d u w a b := by
    intro a b c d u w; unfold dist6
    by_cases h1 : a = b; · subst h1; simp
    by_cases h2 : a = c; · subst h2; simp
    by_cases h3 : a = d; · subst h3; simp
    by_cases h4 : a = u; · subst h4; simp
    by_cases h5 : a = w; · subst h5; simp
    by_cases h6 : b = c; · subst h6; simp
    by_cases h7 : b = d; · subst h7; simp
    by_cases h8 : b = u; · subst h8; simp
    by_cases h9 : b = w; · subst h9; simp
    by_cases h10 : c = d; · subst h10; simp
    by_cases h11 : c = u; · subst h11; simp
    by_cases h12 : c = w; · subst h12; simp
    by_cases h13 : d = u; · subst h13; simp
    by_cases h14 : d = w; · subst h14; simp
    by_cases h15 : u = w; · subst h15; simp
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
          Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5,
          Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9]
  let I (a b : Fin 6) : Int :=
    sumFinInt 6 fun c => sumFinInt 6 fun d => sumFinInt 6 fun u => sumFinInt 6 fun w =>
      if dist6 c d u w a b then btreeMatGet 4 q2 (flag2 G a b c d) (flag2 G a b u w) else 0
  have hrew : sumDist6 (fun a b c d u w => btreeMatGet 4 q2 (flag2 G a b c d) (flag2 G a b u w)) =
      sumFinInt 6 (fun a => sumFinInt 6 fun b => I a b) := by
    unfold sumDist6
    apply sumFinInt_congr; intro a; apply sumFinInt_congr; intro b
    apply sumFinInt_congr; intro c; apply sumFinInt_congr; intro d
    apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro w
    rw [hd_rot a b c d u w]
  have hdiag : ∀ a : Fin 6, I a a = 0 := by
    intro a; dsimp only [I]
    have h0 : ∀ c d u w : Fin 6, dist6 c d u w a a = false := fun c d u w => by simp [dist6]
    simp only [h0, Bool.false_eq_true, ↓reduceIte, sumFinInt_const, Int.mul_zero]
  rw [hrew, sumFinInt_6]; simp only [sumFinInt_6, hdiag, Int.add_zero, Int.zero_add]
  simp only [I,
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 0 1 c d) (flag2 G 0 1 u w)) 2 3 4 5 0 1 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 0 2 c d) (flag2 G 0 2 u w)) 1 3 4 5 0 2 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 0 3 c d) (flag2 G 0 3 u w)) 1 2 4 5 0 3 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 0 4 c d) (flag2 G 0 4 u w)) 1 2 3 5 0 4 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 0 5 c d) (flag2 G 0 5 u w)) 1 2 3 4 0 5 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 1 0 c d) (flag2 G 1 0 u w)) 2 3 4 5 1 0 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 1 2 c d) (flag2 G 1 2 u w)) 0 3 4 5 1 2 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 1 3 c d) (flag2 G 1 3 u w)) 0 2 4 5 1 3 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 1 4 c d) (flag2 G 1 4 u w)) 0 2 3 5 1 4 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 1 5 c d) (flag2 G 1 5 u w)) 0 2 3 4 1 5 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 2 0 c d) (flag2 G 2 0 u w)) 1 3 4 5 2 0 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 2 1 c d) (flag2 G 2 1 u w)) 0 3 4 5 2 1 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 2 3 c d) (flag2 G 2 3 u w)) 0 1 4 5 2 3 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 2 4 c d) (flag2 G 2 4 u w)) 0 1 3 5 2 4 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 2 5 c d) (flag2 G 2 5 u w)) 0 1 3 4 2 5 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 3 0 c d) (flag2 G 3 0 u w)) 1 2 4 5 3 0 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 3 1 c d) (flag2 G 3 1 u w)) 0 2 4 5 3 1 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 3 2 c d) (flag2 G 3 2 u w)) 0 1 4 5 3 2 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 3 4 c d) (flag2 G 3 4 u w)) 0 1 2 5 3 4 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 3 5 c d) (flag2 G 3 5 u w)) 0 1 2 4 3 5 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 4 0 c d) (flag2 G 4 0 u w)) 1 2 3 5 4 0 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 4 1 c d) (flag2 G 4 1 u w)) 0 2 3 5 4 1 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 4 2 c d) (flag2 G 4 2 u w)) 0 1 3 5 4 2 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 4 3 c d) (flag2 G 4 3 u w)) 0 1 2 5 4 3 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 4 5 c d) (flag2 G 4 5 u w)) 0 1 2 3 4 5 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 5 0 c d) (flag2 G 5 0 u w)) 1 2 3 4 5 0 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 5 1 c d) (flag2 G 5 1 u w)) 0 2 3 4 5 1 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 5 2 c d) (flag2 G 5 2 u w)) 0 1 3 4 5 2 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 5 3 c d) (flag2 G 5 3 u w)) 0 1 2 4 5 3 (by decide),
    inner4_eq_sumPerm4 (fun c d u w => btreeMatGet 4 q2 (flag2 G 5 4 c d) (flag2 G 5 4 u w)) 0 1 2 3 5 4 (by decide)]
  omega

/-- **Exact Equivalence Theorem**: for any symmetric `q0, q1, q3, q7` (`64×64`) and `q2` (`16×16`),
    `evalCert6Raw S (q4Eval q0 q1 q3 q7) (btreeMatGet 4 q2) (decode6 m) = evalCert6Fast S q0 q1 q3 q7 q2 m`. -/
theorem evalCert6Raw_eq_fast (S : Nat) (q0 q1 q3 q7 q2 : BTree (BTree Int))
    (hq0_sym : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q0 r c = btreeMatGet 6 q0 c r)
    (hq1_sym : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q1 r c = btreeMatGet 6 q1 c r)
    (hq3_sym : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q3 r c = btreeMatGet 6 q3 c r)
    (hq7_sym : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q7 r c = btreeMatGet 6 q7 c r)
    (hq2_sym : ∀ r c, r < 16 → c < 16 → btreeMatGet 4 q2 r c = btreeMatGet 4 q2 c r)
    (m : Nat) :
    evalCert6Raw S (q4Eval q0 q1 q3 q7) (btreeMatGet 4 q2) (decode6 m) =
    evalCert6Fast S q0 q1 q3 q7 q2 m := by
  unfold evalCert6Raw tupleVal
  rw [sumDist6_add, sumDist6_add, sumDist6_mul_left, sumDist6_edge (decode6 m),
      sumDist6_fin6_type4 q0 q1 q3 q7 hq0_sym hq1_sym hq3_sym hq7_sym (decode6 m),
      sumDist6_fin6_type2 q2 (decode6 m)]
  -- Rewrite edge term to 36 * (S * S) * pop
  have hedge : (S * S : Int) * ((6 * (decode6 m).edgeCount * ((6 - 3) * (6 - 4) * (6 - 5)) : Nat) : Int) =
      ((36 * (S * S) * (decode6 m).edgeCount : Nat) : Int) := by
    have hnat : (S * S) * (6 * (decode6 m).edgeCount * ((6 - 3) * (6 - 4) * (6 - 5))) =
        36 * (S * S) * (decode6 m).edgeCount := by
      have h321 : (6 - 3) * (6 - 4) * (6 - 5) = 6 := rfl
      rw [h321]
      simp only [Nat.mul_assoc]
      rw [Nat.mul_comm (decode6 m).edgeCount 6, ← Nat.mul_assoc 6 6,
          Nat.mul_left_comm S 36, Nat.mul_left_comm S 36]
    rw [← Int.natCast_mul, ← Int.natCast_mul, hnat]
  rw [hedge, edgeCount_decode6 m]
  -- Collapse all 15 type-4 quads and all 30 type-2 pairs
  simp only [sumPerm4_eq_evalQuadFast, sumPerm4_eq_8_evalPair2Fast q2 hq2_sym]
  -- Substitute every triple `(decode6 m).edge i j k` via a single universal rule.
  have hall_b2n : ∀ (i j k : Fin 6), b2n ((decode6 m).edge i j k) =
      if decide (i.val ≠ j.val) && decide (i.val ≠ k.val) && decide (j.val ≠ k.val) then
        ((m >>> tripleBit6 i.val j.val k.val) &&& 1)
      else 0 := by
    intro i j k
    by_cases h1 : i = j; · subst h1; simp [decode6, bitEdge6, b2n]
    by_cases h2 : i = k; · subst h2; simp [decode6, bitEdge6, b2n]
    by_cases h3 : j = k; · subst h3; simp [decode6, bitEdge6, b2n]
    have v1 : i.val ≠ j.val := fun e => h1 (Fin.ext e)
    have v2 : i.val ≠ k.val := fun e => h2 (Fin.ext e)
    have v3 : j.val ≠ k.val := fun e => h3 (Fin.ext e)
    simp only [v1, v2, v3, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
    exact b2n_decode6_edge m i j k h1 h2 h3
  have hv : (0 : Fin 6).val = 0 ∧ (1 : Fin 6).val = 1 ∧ (2 : Fin 6).val = 2 ∧
      (3 : Fin 6).val = 3 ∧ (4 : Fin 6).val = 4 ∧ (5 : Fin 6).val = 5 := by decide
  simp only [hall_b2n, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2,
             tripleBit6, Nat.reduceLT, Nat.reduceEqDiff, ne_eq, not_false_eq_true, decide_true,
             Bool.true_and, ↓reduceIte, Nat.shiftRight_zero]
  unfold evalCert6Fast
  dsimp only
  omega

/-! ### Master Certificate-to-All-`n` Bridge Theorems -/

/-- Symmetry of `q4BlockFromW` in `(fu, fw)`. -/
private theorem q4BlockFromW_sym (W : List (BTree Int)) (fu fw : Nat) :
    q4BlockFromW W fu fw = q4BlockFromW W fw fu := by
  induction W with
  | nil => rfl
  | cons w rest ih =>
    simp only [q4BlockFromW, ih, Int.mul_comm (btreeGet 6 w fu) (btreeGet 6 w fw)]

/-- Core shared bridge: connects `evalCert6Raw` on `q4FromW`/`q2FromW` to `evalCert6Fast` on
    canonical orbit representatives, using the 2-stage orbit-completeness certificates. -/
private theorem cert_6graph_upper_of_orbits
    (maxQ S U depth5 depth6 : Nat) (reps5Tree reps6Tree : BTree Nat)
    (w0 w1 w3 w7 W2 : List (BTree Int)) (q0 q1 q3 q7 q2 : BTree (BTree Int))
    (hq0 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q0 r c = q4BlockFromW w0 r c)
    (hq1 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q1 r c = q4BlockFromW w1 r c)
    (hq3 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q3 r c = q4BlockFromW w3 r c)
    (hq7 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q7 r c = q4BlockFromW w7 r c)
    (hq2 : ∀ r c, r < 16 → c < 16 → btreeMatGet 4 q2 r c = q2FromW W2 r c)
    (hStage1 : ∀ m5, m5 < 1024 → isFree5 maxQ m5 = true →
      ∃ r5Idx p, isBij6 p = true ∧ ((p >>> 15) &&& 7) = 5 ∧
        applyPerm6 p m5 = btreeGet depth5 reps5Tree r5Idx)
    (hStage2 : ∀ r5Idx L, r5Idx < 2 ^ depth5 → L < 1024 →
      isFree6 maxQ (btreeGet depth5 reps5Tree r5Idx ||| (L <<< 10)) = true →
      ∃ r6Idx p, isBij6 p = true ∧
        applyPerm6 p (btreeGet depth5 reps5Tree r5Idx ||| (L <<< 10)) = btreeGet depth6 reps6Tree r6Idx)
    (hReps : ∀ r6Idx, evalCert6Fast S q0 q1 q3 q7 q2 (btreeGet depth6 reps6Tree r6Idx) ≤ (U : Int))
    (G : Hypergraph3 6)
    (hGfree : ∀ p, isBij6 p = true → isFree6 maxQ (applyPerm6 p (encode6 G)) = true)
    (hGfree0 : isFree6 maxQ (encode6 G) = true) :
    evalCert6Raw S (q4FromW (mkW4 w0 w1 w3 w7)) (q2FromW W2) G ≤ (U : Int) := by
  have heval_eq : ∀ H6 : Hypergraph3 6,
      evalCert6Raw S (q4FromW (mkW4 w0 w1 w3 w7)) (q2FromW W2) H6 =
      evalCert6Raw S (q4Eval q0 q1 q3 q7) (btreeMatGet 4 q2) H6 := by
    intro H6
    unfold evalCert6Raw
    apply sumDist6_congr; intro a b c d u w _
    unfold tupleVal
    have hfu : flag4 H6 a b c d u < 64 := by
      unfold flag4
      cases H6.edge a b u <;> cases H6.edge a c u <;> cases H6.edge a d u <;>
      cases H6.edge b c u <;> cases H6.edge b d u <;> cases H6.edge c d u <;> decide
    have hfw : flag4 H6 a b c d w < 64 := by
      unfold flag4
      cases H6.edge a b w <;> cases H6.edge a c w <;> cases H6.edge a d w <;>
      cases H6.edge b c w <;> cases H6.edge b d w <;> cases H6.edge c d w <;> decide
    have hf2a : flag2 H6 a b c d < 16 := by
      unfold flag2
      cases H6.edge a b c <;> cases H6.edge a b d <;> cases H6.edge a c d <;> cases H6.edge b c d <;> decide
    have hf2b : flag2 H6 a b u w < 16 := by
      unfold flag2
      cases H6.edge a b u <;> cases H6.edge a b w <;> cases H6.edge a u w <;> cases H6.edge b u w <;> decide
    rw [q4FromW_mkW4, ← hq2 _ _ hf2a hf2b]
    unfold q4Eval
    match mask4 H6 a b c d with
    | 0 => simp only [show (0 == 0) = true from rfl, ↓reduceIte, hq0 _ _ hfu hfw]
    | 1 => simp only [show (1 == 0) = false from rfl, show (1 == 1) = true from rfl,
                      Bool.false_eq_true, ↓reduceIte, hq1 _ _ hfu hfw]
    | 3 => simp only [show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
                      show (3 == 3) = true from rfl, Bool.false_eq_true, ↓reduceIte, hq3 _ _ hfu hfw]
    | 7 => simp only [show (7 == 0) = false from rfl, show (7 == 1) = false from rfl,
                      show (7 == 3) = false from rfl, show (7 == 7) = true from rfl,
                      Bool.false_eq_true, ↓reduceIte, hq7 _ _ hfu hfw]
    | n + 8 => simp only [show (n + 8 == 0) = false from rfl, show (n + 8 == 1) = false from rfl,
                          show (n + 8 == 3) = false from rfl, show (n + 8 == 7) = false from rfl,
                          Bool.false_eq_true, ↓reduceIte]
    | 2 => simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
                      show (2 == 3) = false from rfl, show (2 == 7) = false from rfl,
                      Bool.false_eq_true, ↓reduceIte]
    | 4 => simp only [show (4 == 0) = false from rfl, show (4 == 1) = false from rfl,
                      show (4 == 3) = false from rfl, show (4 == 7) = false from rfl,
                      Bool.false_eq_true, ↓reduceIte]
    | 5 => simp only [show (5 == 0) = false from rfl, show (5 == 1) = false from rfl,
                      show (5 == 3) = false from rfl, show (5 == 7) = false from rfl,
                      Bool.false_eq_true, ↓reduceIte]
    | 6 => simp only [show (6 == 0) = false from rfl, show (6 == 1) = false from rfl,
                      show (6 == 3) = false from rfl, show (6 == 7) = false from rfl,
                      Bool.false_eq_true, ↓reduceIte]
  have hsplit1 := FlagKernel.nat_split_10 (encode6 G) (encode6_lt G)
  have hf5 : isFree5 maxQ (encode6 G &&& 1023) = true := by
    rw [FlagKernel.isFree5_and_1023]
    unfold isFree6 at hGfree0
    simp only [Bool.and_eq_true] at hGfree0
    exact hGfree0.1.1.1.1.1.1.1.1.1.1
  rcases hStage1 (encode6 G &&& 1023) hsplit1.2.1 hf5 with ⟨r5Idx, p1, hb1, hf5_1, heq1⟩
  rcases btreeGet_in_range depth5 reps5Tree r5Idx with ⟨r5j, hr5j_lt, hr5j_eq⟩
  rw [hr5j_eq] at heq1
  let G1 : Hypergraph3 6 := G.pull (perm6Inv p1)
  have hG1_enc : encode6 G1 = applyPerm6 p1 (encode6 G) := encode6_pull_inv G p1 hb1
  have hG1_free : isFree6 maxQ (encode6 G1) = true := by
    rw [hG1_enc]; exact hGfree p1 hb1
  have hsplit2 := FlagKernel.nat_split_10 (encode6 G1) (encode6_lt G1)
  have hlow1 : encode6 G1 &&& 1023 = btreeGet depth5 reps5Tree r5j := by
    rw [hG1_enc, FlagKernel.applyPerm6_low10_of_fixes5 p1 (encode6 G) hb1 hf5_1, heq1]
  have hG1_decomp : encode6 G1 = btreeGet depth5 reps5Tree r5j ||| ((encode6 G1 >>> 10) <<< 10) := by
    rw [← hlow1]; exact hsplit2.1
  have hfree2 : isFree6 maxQ (btreeGet depth5 reps5Tree r5j ||| ((encode6 G1 >>> 10) <<< 10)) = true := by
    rw [← hG1_decomp]; exact hG1_free
  rcases hStage2 r5j (encode6 G1 >>> 10) hr5j_lt hsplit2.2.2 hfree2 with ⟨r6Idx, p2, hb2, heq2⟩
  rw [← hG1_decomp] at heq2
  let G2 : Hypergraph3 6 := G1.pull (perm6Inv p2)
  have hG2_enc : encode6 G2 = btreeGet depth6 reps6Tree r6Idx := by
    rw [encode6_pull_inv G1 p2 hb2, heq2]
  have hinv1 : evalCert6Raw S (q4FromW (mkW4 w0 w1 w3 w7)) (q2FromW W2) G1 =
      evalCert6Raw S (q4FromW (mkW4 w0 w1 w3 w7)) (q2FromW W2) G :=
    evalCert6Raw_pull_equiv S _ _ G (perm6Inv p1) (perm6Fn p1)
      (isBij6_right_inv p1 hb1) (isBij6_left_inv p1 hb1)
  have hinv2 : evalCert6Raw S (q4FromW (mkW4 w0 w1 w3 w7)) (q2FromW W2) G2 =
      evalCert6Raw S (q4FromW (mkW4 w0 w1 w3 w7)) (q2FromW W2) G1 :=
    evalCert6Raw_pull_equiv S _ _ G1 (perm6Inv p2) (perm6Fn p2)
      (isBij6_right_inv p2 hb2) (isBij6_left_inv p2 hb2)
  rw [← hinv1, ← hinv2, heval_eq G2, evalCert6Raw_eq_decode6, hG2_enc]
  have hq0_sym : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q0 r c = btreeMatGet 6 q0 c r :=
    fun r c hr hc => by rw [hq0 r c hr hc, hq0 c r hc hr, q4BlockFromW_sym]
  have hq1_sym : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q1 r c = btreeMatGet 6 q1 c r :=
    fun r c hr hc => by rw [hq1 r c hr hc, hq1 c r hc hr, q4BlockFromW_sym]
  have hq3_sym : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q3 r c = btreeMatGet 6 q3 c r :=
    fun r c hr hc => by rw [hq3 r c hr hc, hq3 c r hc hr, q4BlockFromW_sym]
  have hq7_sym : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q7 r c = btreeMatGet 6 q7 c r :=
    fun r c hr hc => by rw [hq7 r c hr hc, hq7 c r hc hr, q4BlockFromW_sym]
  have hq2_sym : ∀ r c, r < 16 → c < 16 → btreeMatGet 4 q2 r c = btreeMatGet 4 q2 c r :=
    fun r c hr hc => by rw [hq2 r c hr hc, hq2 c r hc hr, q2FromW_sym]
  rw [evalCert6Raw_eq_fast S q0 q1 q3 q7 q2 hq0_sym hq1_sym hq3_sym hq7_sym hq2_sym]
  exact hReps r6Idx

/-- **Master One-Call Certificate Bridge for `K_4^{3-}`-Free 3-Graphs**:
    Combines 2-stage orbit completeness, PSD matrix equalities, and fast representative
    evaluation bounds into a universal all-`n` finite Turán density upper bound. -/
theorem k4_minus_all_n_of_cert
    (S U depth5 depth6 : Nat) (reps5Tree reps6Tree : BTree Nat)
    (w0 w1 w3 W2 : List (BTree Int)) (q0 q1 q3 q2 : BTree (BTree Int))
    (hq0 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q0 r c = q4BlockFromW w0 r c)
    (hq1 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q1 r c = q4BlockFromW w1 r c)
    (hq3 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q3 r c = q4BlockFromW w3 r c)
    (hq2 : ∀ r c, r < 16 → c < 16 → btreeMatGet 4 q2 r c = q2FromW W2 r c)
    (hStage1 : ∀ m5, m5 < 1024 → isFree5 2 m5 = true →
      ∃ r5Idx p, isBij6 p = true ∧ ((p >>> 15) &&& 7) = 5 ∧
        applyPerm6 p m5 = btreeGet depth5 reps5Tree r5Idx)
    (hStage2 : ∀ r5Idx L, r5Idx < 2 ^ depth5 → L < 1024 →
      isFree6 2 (btreeGet depth5 reps5Tree r5Idx ||| (L <<< 10)) = true →
      ∃ r6Idx p, isBij6 p = true ∧
        applyPerm6 p (btreeGet depth5 reps5Tree r5Idx ||| (L <<< 10)) = btreeGet depth6 reps6Tree r6Idx)
    (hReps : ∀ r6Idx, evalCert6Fast S q0 q1 q3 (BTree.leaf (BTree.leaf 0)) q2 (btreeGet depth6 reps6Tree r6Idx) ≤ (U : Int))
    (n : Nat) (hn : 6 ≤ n) (H : Hypergraph3 n) (hF : H.IsK4MinusFree) :
    720 * (S * S) * H.edgeCount ≤
      U * choose3 n + 120 * (4 * err4W (mkW4 w0 w1 w3 []) + 24 * err2W W2) * (n * n) := by
  apply flag_sdp_cert_all_n_bound S U (mkW4 w0 w1 w3 []) W2 n hn H
  intro v hv
  have hGv : (H.pull v).IsK4MinusFree := hF.pull hv
  have hq7 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 (BTree.leaf (BTree.leaf 0)) r c = q4BlockFromW [] r c := by
    intro r c _ _; rfl
  exact cert_6graph_upper_of_orbits 2 S U depth5 depth6 reps5Tree reps6Tree
    w0 w1 w3 [] W2 q0 q1 q3 (BTree.leaf (BTree.leaf 0)) q2
    hq0 hq1 hq3 hq7 hq2 hStage1 hStage2 hReps (H.pull v)
    (fun p hb => FlagKernel.isFree6_pull_of_k4minus (H.pull v) hGv p hb)
    (isFree6_two_of_K4MinusFree (H.pull v) hGv)

/-- **Master One-Call Certificate Bridge for `K_4^3`-Free 3-Graphs**:
    Combines 2-stage orbit completeness, PSD matrix equalities, and fast representative
    evaluation bounds into a universal all-`n` finite Turán density upper bound. -/
theorem k4_all_n_of_cert
    (S U depth5 depth6 : Nat) (reps5Tree reps6Tree : BTree Nat)
    (w0 w1 w3 w7 W2 : List (BTree Int)) (q0 q1 q3 q7 q2 : BTree (BTree Int))
    (hq0 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q0 r c = q4BlockFromW w0 r c)
    (hq1 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q1 r c = q4BlockFromW w1 r c)
    (hq3 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q3 r c = q4BlockFromW w3 r c)
    (hq7 : ∀ r c, r < 64 → c < 64 → btreeMatGet 6 q7 r c = q4BlockFromW w7 r c)
    (hq2 : ∀ r c, r < 16 → c < 16 → btreeMatGet 4 q2 r c = q2FromW W2 r c)
    (hStage1 : ∀ m5, m5 < 1024 → isFree5 3 m5 = true →
      ∃ r5Idx p, isBij6 p = true ∧ ((p >>> 15) &&& 7) = 5 ∧
        applyPerm6 p m5 = btreeGet depth5 reps5Tree r5Idx)
    (hStage2 : ∀ r5Idx L, r5Idx < 2 ^ depth5 → L < 1024 →
      isFree6 3 (btreeGet depth5 reps5Tree r5Idx ||| (L <<< 10)) = true →
      ∃ r6Idx p, isBij6 p = true ∧
        applyPerm6 p (btreeGet depth5 reps5Tree r5Idx ||| (L <<< 10)) = btreeGet depth6 reps6Tree r6Idx)
    (hReps : ∀ r6Idx, evalCert6Fast S q0 q1 q3 q7 q2 (btreeGet depth6 reps6Tree r6Idx) ≤ (U : Int))
    (n : Nat) (hn : 6 ≤ n) (H : Hypergraph3 n) (hF : H.IsK4Free) :
    720 * (S * S) * H.edgeCount ≤
      U * choose3 n + 120 * (4 * err4W (mkW4 w0 w1 w3 w7) + 24 * err2W W2) * (n * n) := by
  apply flag_sdp_cert_all_n_bound S U (mkW4 w0 w1 w3 w7) W2 n hn H
  intro v hv
  have hGv : (H.pull v).IsK4Free := hF.pull hv
  exact cert_6graph_upper_of_orbits 3 S U depth5 depth6 reps5Tree reps6Tree
    w0 w1 w3 w7 W2 q0 q1 q3 q7 q2
    hq0 hq1 hq3 hq7 hq2 hStage1 hStage2 hReps (H.pull v)
    (fun p hb => FlagKernel.isFree6_pull_of_k4 (H.pull v) hGv p hb)
    (isFree6_three_of_K4Free (H.pull v) hGv)

end DiscreteMath.HypergraphTuran
