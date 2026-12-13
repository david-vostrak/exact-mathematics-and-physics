/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

Choice-free Lean 4 formalization of:
  * Paper 39, Proposition 3.1 (Exhaustive 256 Boolean 3-variable ordered-pair rules):
      Every local Boolean rule f : {0,1}^3 -> {0,1} applied to G(n, 1/2)
      achieves expected monochromatic K_4^(3) density >= 8/64 = 1/8,
      attained exclusively by the 6 two-variable affine parity rules.
  * Paper 39, Theorem 3.2 (Two-Graph Coboundary Reduction on every 4-set):
      Over all 2^6 = 64 graphs G on a 4-set S, the F_2-coboundary delta(G)[S]
      always has even weight; XORing with any odd 4-set yields 0/64 monochromatic
      K_4^(3), while XORing with any even 4-set yields exactly 16/64 = 1/4.

Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `axiom`,
zero `native_decide`. Pure kernel reduction over Lean 4 core `Init`.
-/

namespace RamseyBarrierBreak

/-- Bitmask evaluation of a 3-variable Boolean rule `fmask ∈ [0, 255]`. -/
def evalRuleBit (fmask : Nat) (x y z : Bool) : Bool :=
  ((fmask >>> (x.toNat + 2 * y.toNat + 4 * z.toNat)) &&& 1) == 1

/-- Fast unpacked 8-bit truth table for a 3-variable Boolean rule. -/
structure Rule8 where
  r0 : Bool  -- (false, false, false) -> idx 0
  r1 : Bool  -- (true,  false, false) -> idx 1
  r2 : Bool  -- (false, true,  false) -> idx 2
  r3 : Bool  -- (true,  true,  false) -> idx 3
  r4 : Bool  -- (false, false, true)  -> idx 4
  r5 : Bool  -- (true,  false, true)  -> idx 5
  r6 : Bool  -- (false, true,  true)  -> idx 6
  r7 : Bool  -- (true,  true,  true)  -> idx 7
  deriving DecidableEq, Repr

/-- Unpack an integer bitmask into its 8 Boolean truth-table entries. -/
def decodeRule (fmask : Nat) : Rule8 :=
  { r0 := ((fmask >>> 0) &&& 1) == 1
    r1 := ((fmask >>> 1) &&& 1) == 1
    r2 := ((fmask >>> 2) &&& 1) == 1
    r3 := ((fmask >>> 3) &&& 1) == 1
    r4 := ((fmask >>> 4) &&& 1) == 1
    r5 := ((fmask >>> 5) &&& 1) == 1
    r6 := ((fmask >>> 6) &&& 1) == 1
    r7 := ((fmask >>> 7) &&& 1) == 1 }

/-- Evaluate an unpacked `Rule8` directly by pure Boolean case split. -/
def Rule8.eval (r : Rule8) (x y z : Bool) : Bool :=
  match x, y, z with
  | false, false, false => r.r0
  | true,  false, false => r.r1
  | false, true,  false => r.r2
  | true,  true,  false => r.r3
  | false, false, true  => r.r4
  | true,  false, true  => r.r5
  | false, true,  true  => r.r6
  | true,  true,  true  => r.r7

theorem decodeRule_eval_eq (fmask : Nat) (x y z : Bool) :
    (decodeRule fmask).eval x y z = evalRuleBit fmask x y z := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Check whether the 4 triples of `(0 < 1 < 2 < 3)` are monochromatic under rule `r`. -/
def isMonoK4Rule (r : Rule8) (b01 b02 b03 b12 b13 b23 : Bool) : Bool :=
  let c012 := r.eval b01 b02 b12
  let c013 := r.eval b01 b03 b13
  let c023 := r.eval b02 b03 b23
  let c123 := r.eval b12 b13 b23
  (c012 == c013) && (c012 == c023) && (c012 == c123)

/-- Sum a Boolean predicate over all 2^6 = 64 edge colorings of K_4. -/
def countBool6 (P : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Nat :=
  let s1 (a b c d e : Bool) : Nat := (P a b c d e false).toNat + (P a b c d e true).toNat
  let s2 (a b c d : Bool) : Nat := s1 a b c d false + s1 a b c d true
  let s3 (a b c : Bool) : Nat := s2 a b c false + s2 a b c true
  let s4 (a b : Bool) : Nat := s3 a b false + s3 a b true
  let s5 (a : Bool) : Nat := s4 a false + s4 a true
  s5 false + s5 true

/-- Exact count (out of 64) of pair-colorings of K_4 making the induced 3-graph monochromatic. -/
def monoCount64 (fmask : Nat) : Nat :=
  countBool6 (isMonoK4Rule (decodeRule fmask))

/-- The 6 two-variable affine parity rule masks: `y^z, x^z, x^y, !(x^y), !(x^z), !(y^z)`. -/
def affineAttainerMasks : List Nat := [60, 90, 102, 153, 165, 195]

/-- Binary-tree range checker over `[base, base + 2^d)` (recursion depth `d ≤ 8`). -/
def checkPow2 (base : Nat) : (d : Nat) → (Nat → Bool) → Bool
  | 0, P => P base
  | d + 1, P => checkPow2 base d P && checkPow2 (base + 2 ^ d) d P

theorem checkPow2_sound :
    ∀ (d base : Nat) (P : Nat → Bool),
      checkPow2 base d P = true →
      ∀ k : Nat, base ≤ k → k < base + 2 ^ d → P k = true := by
  intro d
  induction d with
  | zero =>
    intro base P h k hlo hhi
    unfold checkPow2 at h
    have hkb : k = base := by omega
    rw [hkb]
    exact h
  | succ m ih =>
    intro base P h k hlo hhi
    unfold checkPow2 at h
    have hsplit : checkPow2 base m P = true ∧ checkPow2 (base + 2 ^ m) m P = true := by
      cases h1 : checkPow2 base m P <;> cases h2 : checkPow2 (base + 2 ^ m) m P <;>
        simp [h1, h2] at h ⊢
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [Nat.pow_succ]; omega
    by_cases hlt : k < base + 2 ^ m
    · exact ih base P hsplit.1 k hlo hlt
    · exact ih (base + 2 ^ m) P hsplit.2 k (by omega) (by omega)

/--
Proposition 3.1 (Part 1 — Universal 1/8 Barrier):
For EVERY one of the 256 Boolean rules `f : {0,1}^3 -> {0,1}`,
the number of pair-colorings of K_4 (out of 64) yielding a monochromatic K_4^(3)
is at least 8 (i.e., expected monochromatic density >= 8/64 = 1/8).
-/
theorem prop31_all_256_rules_ge_8 :
    ∀ f : Fin 256, 8 ≤ monoCount64 f.val := by
  have hall : checkPow2 0 8 (fun m => decide (8 ≤ monoCount64 m)) = true := by decide
  intro f
  have hf := checkPow2_sound 8 0 _ hall f.val (Nat.zero_le _) f.isLt
  exact of_decide_eq_true hf

/--
Proposition 3.1 (Part 2 — Exact 6 Affine Attainers):
A Boolean rule `f ∈ Fin 256` attains the minimum `8/64 = 1/8` if and only if
its bitmask is one of the 6 two-variable affine parity rules `[60, 90, 102, 153, 165, 195]`.
-/
theorem prop31_exact_6_affine_attainers :
    ∀ f : Fin 256, monoCount64 f.val = 8 ↔ f.val ∈ affineAttainerMasks := by
  have hall :
      checkPow2 0 8 (fun m => decide (monoCount64 m = 8 ↔ m ∈ affineAttainerMasks)) = true := by
    decide
  intro f
  have hf := checkPow2_sound 8 0 _ hall f.val (Nat.zero_le _) f.isLt
  exact of_decide_eq_true hf

/-- Exact number of attainers among all 256 Boolean rules is 6. -/
theorem prop31_attainer_count_eq_6 :
    affineAttainerMasks.length = 6 := by decide

/-- Explicit algebraic identification of all 6 affine attainer masks. -/
theorem prop31_affine_formulas (x y z : Bool) :
    evalRuleBit 60  x y z = (y ^^ z) ∧
    evalRuleBit 90  x y z = (x ^^ z) ∧
    evalRuleBit 102 x y z = (x ^^ y) ∧
    evalRuleBit 153 x y z = !(x ^^ y) ∧
    evalRuleBit 165 x y z = !(x ^^ z) ∧
    evalRuleBit 195 x y z = !(y ^^ z) := by
  cases x <;> cases y <;> cases z <;> decide

/--
The pure 3-variable coboundary rule `f(x, y, z) = x ^^ y ^^ z` (mask `150 = 0x96`)
yields `16/64 = 1/4` monochromatic K_4^(3) density (twice worse than uniform random `1/8`).
-/
theorem prop31_pure_coboundary_mask (x y z : Bool) :
    evalRuleBit 150 x y z = (x ^^ y ^^ z) := by
  cases x <;> cases y <;> cases z <;> decide

theorem prop31_pure_coboundary_is_16 :
    monoCount64 150 = 16 := by decide

/-!
## Theorem 3.2: Exact Two-Graph F_2-Coboundary Reduction on Every 4-Set
-/

/-- The 4 triple parities of the F_2-coboundary `delta(G)` on a 4-set. -/
def coboundary4 (b01 b02 b03 b12 b13 b23 : Bool) : Bool × Bool × Bool × Bool :=
  (b01 ^^ b02 ^^ b12,
   b01 ^^ b03 ^^ b13,
   b02 ^^ b03 ^^ b23,
   b12 ^^ b13 ^^ b23)

/-- Weight (number of `true` entries) of a 4-bit triple vector on a 4-set. -/
def weight4 (t0 t1 t2 t3 : Bool) : Nat :=
  t0.toNat + t1.toNat + t2.toNat + t3.toNat

/--
Coboundary Evenness Identity (Paper 39, Eq. (eq:coboundary-even)):
For EVERY graph `G` on a 4-set, `delta(G)[S]` contains an EVEN number of triples (`0, 2, or 4`).
-/
theorem coboundary4_always_even (b01 b02 b03 b12 b13 b23 : Bool) :
    let (d0, d1, d2, d3) := coboundary4 b01 b02 b03 b12 b13 b23
    weight4 d0 d1 d2 d3 % 2 = 0 := by
  cases b01 <;> cases b02 <;> cases b03 <;> cases b12 <;> cases b13 <;> cases b23 <;> decide

/-- Count of graphs `G` (out of 64) for which `h ⊕ delta(G)` is monochromatic (`0000` or `1111`). -/
def coboundaryMonoCount (h0 h1 h2 h3 : Bool) : Nat :=
  countBool6 fun b01 b02 b03 b12 b13 b23 =>
    let (d0, d1, d2, d3) := coboundary4 b01 b02 b03 b12 b13 b23
    let c0 := h0 ^^ d0
    let c1 := h1 ^^ d1
    let c2 := h2 ^^ d2
    let c3 := h3 ^^ d3
    (c0 == c1) && (c0 == c2) && (c0 == c3)

/--
Theorem 3.2 (Coboundary Parity Annihilation & 1/4 Reduction on Every 4-Set):
For ANY fixed 4-set edge vector `h = (h0, h1, h2, h3) ∈ {0,1}^4`:
  * If `weight4 h` is ODD (`1` or `3`), then `coboundaryMonoCount h = 0` (exact probability `0`);
  * If `weight4 h` is EVEN (`0`, `2`, or `4`), then `coboundaryMonoCount h = 16` (exact probability `16/64 = 1/4`).
-/
theorem thm32_coboundary_reduction_on_4set (h0 h1 h2 h3 : Bool) :
    coboundaryMonoCount h0 h1 h2 h3 =
      if weight4 h0 h1 h2 h3 % 2 = 0 then 16 else 0 := by
  cases h0 <;> cases h1 <;> cases h2 <;> cases h3 <;> decide

end RamseyBarrierBreak
