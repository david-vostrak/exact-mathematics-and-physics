-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import ZykovMaster.Zykov3Graph

/-!
# Literal Zero-Axiom (`[]`) Concrete Induced-7-Subgraph `C1`/`C2` Double-Counting & Unconditional Decay

Formalizes the concrete induced-7 double-counting residual bound in **100% literal `[]`**
(zero `Classical.choice`, zero `propext`, zero `Quot.sound`, zero `sorry`, zero `ite`, zero `simp`):

1. Defines the **concrete** 7-nested sums `C1_pos`, `C1_neg`, `C2_pos`, `C2_neg` over all
   ordered 7-tuples of pairwise distinct vertices in `[n]` (`distinct7`) weighted by ANY
   concrete 4-vertex pattern predicate `P4` (covering all 7 `C1` equations) and ANY concrete
   5-vertex pattern predicate `P5` (covering all 136 active `C2` equations) of
   `cert_k43_n7_exact_selfcontained.json`.
2. Proves the **exact combinatorial double-counting identities** directly in Lean 4:
   - `C1_double_counting_pos`: `C1_pos H P4 = ∑_{distinct4} ind(P4) * E6_disj4(v,s1,s2,s3)`
   - `C1_double_counting_neg`: `C1_neg H P4 = ∑_{distinct4} ind(P4) * ((n - 6) * deg2_disj3(v,s1,s2,s3))`
   - `C2_double_counting_pos`: `C2_pos H P5 = ∑_{distinct5} ind(P5) * deg2_disj4(v, u,x,y,z)`
   - `C2_double_counting_neg`: `C2_neg H P5 = ∑_{distinct5} ind(P5) * deg2_disj4(u, v,x,y,z)`
3. Proves the **unconditional finite-$n$ decay bounds** for EVERY extremal 2-covered `F`-free
   3-graph `H` on `n ≥ 7` vertices (in particular `F = K43`) with **NO abstract `f1, f2` hypotheses**:
   - `C1_induced7_decay_bound`: `natDist (H.C1_pos P4) (H.C1_neg P4) ≤ 26 * n^5 * (n - 2)`
   - `C2_induced7_decay_bound`: `natDist (H.C2_pos P5) (H.C2_neg P5) ≤ 10 * n^5 * (n - 2)`
   - `C1_C2_weighted_induced7_decay_bound`: exact weighted sum over arbitrary finite equation lists.
-/

namespace ZykovMaster
namespace H3

variable {n m : Nat}

/-- Pure `Nat` right distributivity (literal `[]`, avoiding `Nat.add_mul` `propext`). -/
private theorem add_mul_z (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

/-- Pure `Nat` `k + a = k + b → a = b` (literal `[]`, avoiding `Nat.add_left_cancel` `propext`). -/
private theorem add_left_cancel_z : ∀ {k a b : Nat}, k + a = k + b → a = b
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | _ + 1, _, _, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_left_cancel_z (Nat.succ.inj h)

/-- Pure `Nat` `a + b = c + b → a = c` (literal `[]`). -/
private theorem add_right_cancel_z {a b c : Nat} (h : a + b = c + b) : a = c := by
  have h1 : b + a = b + c := by rw [Nat.add_comm b a, Nat.add_comm b c]; exact h
  exact add_left_cancel_z h1

/-- Pure `Nat` `sumN n (fun i => f i * c) = sumN n f * c` (literal `[]`). -/
private theorem sumN_mul_right_z (n c : Nat) (f : Nat → Nat) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  rw [Nat.mul_comm, ← sumN_mul_left]
  exact sumN_congr (fun i _ => Nat.mul_comm (f i) c)

/-- Pure `Nat` `natDist (c * a) (c * b) = c * natDist a b` (literal `[]`). -/
private theorem natDist_mul_left_z (c a b : Nat) : natDist (c * a) (c * b) ≤ c * natDist a b := by
  apply natDist_le_of_bounds
  · have h := Nat.mul_le_mul_left c (natDist_bounds (a := a) (b := b)).1
    rw [Nat.mul_add] at h; exact h
  · have h := Nat.mul_le_mul_left c (natDist_bounds (a := a) (b := b)).2
    rw [Nat.mul_add] at h; exact h

/-- Membership indicator for a 3-vertex tuple `(s1, s2, s3)` (pure `Bool`, literal `[]`). -/
def in3 (s1 s2 s3 x : Nat) : Bool :=
  beqN x s1 || beqN x s2 || beqN x s3

/-- Membership indicator for a 4-vertex tuple `(w0, w1, w2, w3)` (pure `Bool`, literal `[]`). -/
def in4 (w0 w1 w2 w3 x : Nat) : Bool :=
  beqN x w0 || beqN x w1 || beqN x w2 || beqN x w3

/-- Membership indicator for a 5-vertex tuple `(u, v, x, y, z)` (pure `Bool`, literal `[]`). -/
def in5 (u v x y z t : Nat) : Bool :=
  beqN t u || beqN t v || beqN t x || beqN t y || beqN t z

/-- Membership indicator for a 6-vertex tuple `(w0, w1, w2, w3, a, b)` (pure `Bool`, literal `[]`). -/
def in6 (w0 w1 w2 w3 a b x : Nat) : Bool :=
  beqN x w0 || beqN x w1 || beqN x w2 || beqN x w3 || beqN x a || beqN x b

/-- Pairwise distinctness indicator for 4 vertices (pure `Bool`, literal `[]`). -/
def distinct4 (v s1 s2 s3 : Nat) : Bool :=
  !(beqN v s1 || beqN v s2 || beqN v s3 || beqN s1 s2 || beqN s1 s3 || beqN s2 s3)

/-- Pairwise distinctness indicator for 5 vertices (pure `Bool`, literal `[]`). -/
def distinct5 (u v x y z : Nat) : Bool :=
  !(beqN u v || beqN u x || beqN u y || beqN u z ||
    beqN v x || beqN v y || beqN v z ||
    beqN x y || beqN x z || beqN y z)

/-- Pairwise distinctness indicator for 7 vertices split as `(4-tuple) + (a, b, c)`. -/
def distinct7_4_3 (v s1 s2 s3 a b c : Nat) : Bool :=
  distinct4 v s1 s2 s3 &&
  !(in4 v s1 s2 s3 a) && !(in4 v s1 s2 s3 b) && !(in4 v s1 s2 s3 c) &&
  !(beqN a b || beqN a c || beqN b c)

/-- Pairwise distinctness indicator for 7 vertices split as `(5-tuple) + (a, b)`. -/
def distinct7_5_2 (u v x y z a b : Nat) : Bool :=
  distinct5 u v x y z &&
  !(in5 u v x y z a) && !(in5 u v x y z b) &&
  !(beqN a b)

/-- Ordered 6-fold edge count of triples disjoint from `{w0, w1, w2, w3}`. -/
def E6_disj4 (H : H3 n) (w0 w1 w2 w3 : Nat) : Nat :=
  sumN n (fun a => cond (in4 w0 w1 w2 w3 a) 0 (
    sumN n (fun b => cond (in4 w0 w1 w2 w3 b) 0 (
      sumN n (fun c => cond (in4 w0 w1 w2 w3 c) 0 (H.E01 a b c))))))

/-- Ordered 2-fold degree of `v` avoiding `{s1, s2, s3}`. -/
def deg2_disj3 (H : H3 n) (v s1 s2 s3 : Nat) : Nat :=
  sumN n (fun a => cond (in3 s1 s2 s3 a) 0 (
    sumN n (fun b => cond (in3 s1 s2 s3 b) 0 (H.E01 v a b))))

/-- Ordered 2-fold degree of `v` avoiding `{w0, w1, w2, w3}`. -/
def deg2_disj4 (H : H3 n) (v w0 w1 w2 w3 : Nat) : Nat :=
  sumN n (fun a => cond (in4 w0 w1 w2 w3 a) 0 (
    sumN n (fun b => cond (in4 w0 w1 w2 w3 b) 0 (H.E01 v a b))))

/-- **Lemma A (`deg2_le_mul_sub_two`, literal `[]`):** `H.deg2 v ≤ (n - 1) * (n - 2)`. -/
theorem deg2_le_mul_sub_two (H : H3 n) {v : Nat} (hv : v < n) :
    H.deg2 v ≤ (n - 1) * (n - 2) := by
  have hsplit := sumN_split_one hv (fun a => H.codeg v a)
  have hself : H.codeg v v = 0 := sumN_eq_zero (fun w _ => H.E01_irrefl_ab v v w rfl)
  rw [hself, Nat.zero_add] at hsplit
  change H.deg2 v = sumN n (fun a => cond (beqN a v) 0 (H.codeg v a)) at hsplit
  rw [hsplit]
  have h1 : sumN n (fun a => cond (beqN a v) 0 (H.codeg v a)) ≤
            sumN n (fun a => cond (beqN a v) 0 (n - 2)) := by
    apply sumN_le; intro a ha
    cases hav : beqN a v
    · have hne : v ≠ a := fun h => by rw [h, beqN_refl] at hav; exact Bool.noConfusion hav
      exact H.codeg_le_sub_two hv ha hne
    · exact Nat.le_refl 0
  have h2 : sumN n (fun a => cond (beqN a v) 0 (n - 2)) + (n - 2) = n * (n - 2) := by
    have hs := sumN_split_one hv (fun _ => n - 2)
    rw [sumN_const, Nat.add_comm] at hs
    exact hs.symm
  have h3 : n * (n - 2) = (n - 1) * (n - 2) + (n - 2) := by
    cases n with
    | zero => exact absurd hv (Nat.not_lt_zero v)
    | succ k =>
      change (k + 1) * (k + 1 - 2) = (k + 1 - 1) * (k + 1 - 2) + (k + 1 - 2)
      rw [succ_sub_succ_z k 0, sub_zero_z k, Nat.succ_mul]
  rw [h3] at h2
  have h4 : sumN n (fun a => cond (beqN a v) 0 (n - 2)) = (n - 1) * (n - 2) :=
    add_right_cancel_z h2
  rw [← h4]; exact h1

/-- Helper: removing one index from a `{0,1}` sum drops the count by `1` (literal `[]`). -/
private theorem sumN_mask_remove_one {n u : Nat} (hu : u < n) (mask : Nat → Bool) (hmu : mask u = false) :
    sumN n (fun i => cond (beqN i u || mask i) 0 1) + 1 = sumN n (fun i => cond (mask i) 0 1) := by
  have hs := sumN_split_one hu (fun i => cond (mask i) 0 1)
  have hval : cond (mask u) 0 1 = 1 := by rw [hmu]; rfl
  rw [hval] at hs
  have hcongr : sumN n (fun i => cond (beqN i u) 0 (cond (mask i) 0 1)) =
                sumN n (fun i => cond (beqN i u || mask i) 0 1) := by
    apply sumN_congr; intro i _
    cases beqN i u <;> cases mask i <;> rfl
  rw [hcongr, Nat.add_comm 1] at hs
  exact hs.symm

/-- **Lemma B (`sumN_avoid6_ones`, literal `[]`):**
    For any 6 pairwise distinct vertices `w0, w1, w2, w3, a, b < n`, the exact number of
    vertices `c < n` disjoint from `{w0, w1, w2, w3, a, b}` is `n - 6`. -/
theorem sumN_avoid6_ones {n w0 w1 w2 w3 a b : Nat}
    (h0 : w0 < n) (h1 : w1 < n) (h2 : w2 < n) (h3 : w3 < n) (ha : a < n) (hb : b < n)
    (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h03 : w0 ≠ w3) (h0a : w0 ≠ a) (h0b : w0 ≠ b)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h1a : w1 ≠ a) (h1b : w1 ≠ b)
    (h23 : w2 ≠ w3) (h2a : w2 ≠ a) (h2b : w2 ≠ b)
    (h3a : w3 ≠ a) (h3b : w3 ≠ b) (hab : a ≠ b) :
    sumN n (fun c => cond (in6 w0 w1 w2 w3 a b c) 0 1) = n - 6 := by
  have m1 := sumN_mask_remove_one hb (fun _ => false) rfl
  have m2 := sumN_mask_remove_one ha (fun c => beqN c b || false) (by rw [beqN_false_of_ne hab]; rfl)
  have m3 := sumN_mask_remove_one h3 (fun c => beqN c a || (beqN c b || false))
    (by rw [beqN_false_of_ne h3a, beqN_false_of_ne h3b]; rfl)
  have m4 := sumN_mask_remove_one h2 (fun c => beqN c w3 || (beqN c a || (beqN c b || false)))
    (by rw [beqN_false_of_ne h23, beqN_false_of_ne h2a, beqN_false_of_ne h2b]; rfl)
  have m5 := sumN_mask_remove_one h1 (fun c => beqN c w2 || (beqN c w3 || (beqN c a || (beqN c b || false))))
    (by rw [beqN_false_of_ne h12, beqN_false_of_ne h13, beqN_false_of_ne h1a, beqN_false_of_ne h1b]; rfl)
  have m6 := sumN_mask_remove_one h0 (fun c => beqN c w1 || (beqN c w2 || (beqN c w3 || (beqN c a || (beqN c b || false)))))
    (by rw [beqN_false_of_ne h01, beqN_false_of_ne h02, beqN_false_of_ne h03, beqN_false_of_ne h0a, beqN_false_of_ne h0b]; rfl)
  have hsum_all : sumN n (fun _ => cond false 0 1) = n := by
    change sumN n (fun _ => 1) = n
    rw [sumN_const, Nat.mul_one]
  rw [hsum_all] at m1
  have hcongr : sumN n (fun c => cond (in6 w0 w1 w2 w3 a b c) 0 1) =
                sumN n (fun c => cond (beqN c w0 || (beqN c w1 || (beqN c w2 || (beqN c w3 || (beqN c a || (beqN c b || false)))))) 0 1) := by
    apply sumN_congr; intro c _
    unfold in6
    cases beqN c w0 <;> cases beqN c w1 <;> cases beqN c w2 <;> cases beqN c w3 <;> cases beqN c a <;> cases beqN c b <;> rfl
  have hadd6 : sumN n (fun c => cond (in6 w0 w1 w2 w3 a b c) 0 1) + 6 = n := by
    rw [hcongr]
    have hstep1 : sumN n (fun c => cond (beqN c w0 || (beqN c w1 || (beqN c w2 || (beqN c w3 || (beqN c a || (beqN c b || false)))))) 0 1) + 6 =
                  (((((sumN n (fun c => cond (beqN c w0 || (beqN c w1 || (beqN c w2 || (beqN c w3 || (beqN c a || (beqN c b || false)))))) 0 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
    rw [hstep1, m6, m5, m4, m3, m2, m1]
  have h6le : 6 ≤ n := by
    rw [← hadd6]
    exact Nat.le_add_left 6 _
  have hcanc : sumN n (fun c => cond (in6 w0 w1 w2 w3 a b c) 0 1) + 6 = (n - 6) + 6 := by
    rw [hadd6, sub_add_cancel_z h6le]
  exact add_right_cancel_z hcanc

/-! ### Part 1: Literal-`[]` Disjointness & Pointwise `C1`/`C2` Kernel Bounds -/

theorem E6_disj4_le (H : H3 n) (w0 w1 w2 w3 : Nat) : H.E6_disj4 w0 w1 w2 w3 ≤ H.E6 := by
  unfold E6_disj4 E6
  apply sumN_le; intro a _
  cases in4 w0 w1 w2 w3 a
  · apply sumN_le; intro b _
    cases in4 w0 w1 w2 w3 b
    · apply sumN_le; intro c _
      cases in4 w0 w1 w2 w3 c
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem deg2_disj3_le (H : H3 n) (v s1 s2 s3 : Nat) : H.deg2_disj3 v s1 s2 s3 ≤ H.deg2 v := by
  unfold deg2_disj3 deg2
  apply sumN_le; intro a _
  cases in3 s1 s2 s3 a
  · apply sumN_le; intro b _
    cases in3 s1 s2 s3 b
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem deg2_disj4_le (H : H3 n) (v w0 w1 w2 w3 : Nat) : H.deg2_disj4 v w0 w1 w2 w3 ≤ H.deg2 v := by
  unfold deg2_disj4 deg2
  apply sumN_le; intro a _
  cases in4 w0 w1 w2 w3 a
  · apply sumN_le; intro b _
    cases in4 w0 w1 w2 w3 b
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem cond_or2_le (b0 b1 : Bool) (k : Nat) :
    cond (b0 || b1) k 0 ≤ cond b0 k 0 + cond b1 k 0 := by
  cases b0 <;> cases b1
  · exact Nat.le_refl 0
  · change k ≤ 0 + k; rw [Nat.zero_add]; exact Nat.le_refl k
  · exact Nat.le_refl k
  · exact Nat.le_add_right k k

private theorem cond_or3_le (b0 b1 b2 : Bool) (k : Nat) :
    cond (b0 || b1 || b2) k 0 ≤
    cond b0 k 0 + cond b1 k 0 + cond b2 k 0 :=
  Nat.le_trans (cond_or2_le (b0 || b1) b2 k) (Nat.add_le_add_right (cond_or2_le b0 b1 k) _)

private theorem cond_or4_le (b0 b1 b2 b3 : Bool) (k : Nat) :
    cond (b0 || b1 || b2 || b3) k 0 ≤
    cond b0 k 0 + cond b1 k 0 + cond b2 k 0 + cond b3 k 0 :=
  Nat.le_trans (cond_or2_le (b0 || b1 || b2) b3 k) (Nat.add_le_add_right (cond_or3_le b0 b1 b2 k) _)

private theorem le_disj3 (ba bb bc : Bool) (k pa pb pc : Nat)
    (ha : cond ba k 0 ≤ pa) (hb : cond bb k 0 ≤ pb) (hc : cond bc k 0 ≤ pc) :
    k ≤ cond ba 0 (cond bb 0 (cond bc 0 k)) + pa + pb + pc := by
  cases ba
  · cases bb
    · cases bc
      · exact Nat.le_trans (Nat.le_add_right k pa) (Nat.le_trans (Nat.le_add_right _ pb) (Nat.le_add_right _ pc))
      · change k ≤ 0 + pa + pb + pc
        rw [Nat.zero_add]
        exact Nat.le_trans hc (Nat.le_add_left pc (pa + pb))
    · change k ≤ 0 + pa + pb + pc
      rw [Nat.zero_add]
      exact Nat.le_trans (Nat.le_trans hb (Nat.le_add_left pb pa)) (Nat.le_add_right _ pc)
  · change k ≤ 0 + pa + pb + pc
    rw [Nat.zero_add]
    exact Nat.le_trans ha (Nat.le_trans (Nat.le_add_right pa pb) (Nat.le_add_right _ pc))

private theorem le_disj2 (ba bb : Bool) (k pa pb : Nat)
    (ha : cond ba k 0 ≤ pa) (hb : cond bb k 0 ≤ pb) :
    k ≤ cond ba 0 (cond bb 0 k) + pa + pb := by
  cases ba
  · cases bb
    · exact Nat.le_trans (Nat.le_add_right k pa) (Nat.le_add_right _ pb)
    · change k ≤ 0 + pa + pb; rw [Nat.zero_add]; exact Nat.le_trans hb (Nat.le_add_left pb pa)
  · change k ≤ 0 + pa + pb; rw [Nat.zero_add]; exact Nat.le_trans ha (Nat.le_add_right pa pb)

private theorem three_times_z (x : Nat) : x + x + x = 3 * x := by rw [Nat.succ_mul, Nat.two_mul]
private theorem four_times_z (x : Nat) : x + x + x + x = 4 * x := by rw [Nat.succ_mul, Nat.succ_mul, Nat.two_mul]

/-- **Theorem (`E6_le_disj4_add_hit`, literal `[]`):**
    `H.E6 ≤ H.E6_disj4 w0 w1 w2 w3 + 12 * (n - 1) * (n - 2)`. -/
theorem E6_le_disj4_add_hit (H : H3 n) {w0 w1 w2 w3 : Nat}
    (h0 : w0 < n) (h1 : w1 < n) (h2 : w2 < n) (h3 : w3 < n) :
    H.E6 ≤ H.E6_disj4 w0 w1 w2 w3 + 12 * (n - 1) * (n - 2) := by
  have hpoint : ∀ a b c, H.E01 a b c ≤
      cond (in4 w0 w1 w2 w3 a) 0 (cond (in4 w0 w1 w2 w3 b) 0 (cond (in4 w0 w1 w2 w3 c) 0 (H.E01 a b c))) +
      (cond (beqN a w0) (H.E01 a b c) 0 + cond (beqN a w1) (H.E01 a b c) 0 +
       cond (beqN a w2) (H.E01 a b c) 0 + cond (beqN a w3) (H.E01 a b c) 0) +
      (cond (beqN b w0) (H.E01 a b c) 0 + cond (beqN b w1) (H.E01 a b c) 0 +
       cond (beqN b w2) (H.E01 a b c) 0 + cond (beqN b w3) (H.E01 a b c) 0) +
      (cond (beqN c w0) (H.E01 a b c) 0 + cond (beqN c w1) (H.E01 a b c) 0 +
       cond (beqN c w2) (H.E01 a b c) 0 + cond (beqN c w3) (H.E01 a b c) 0) := fun a b c =>
    le_disj3 (in4 w0 w1 w2 w3 a) (in4 w0 w1 w2 w3 b) (in4 w0 w1 w2 w3 c) (H.E01 a b c) _ _ _
      (cond_or4_le (beqN a w0) (beqN a w1) (beqN a w2) (beqN a w3) (H.E01 a b c))
      (cond_or4_le (beqN b w0) (beqN b w1) (beqN b w2) (beqN b w3) (H.E01 a b c))
      (cond_or4_le (beqN c w0) (beqN c w1) (beqN c w2) (beqN c w3) (H.E01 a b c))
  have hsum_a : ∀ w, w < n →
      sumN n (fun a => sumN n (fun b => sumN n (fun c => cond (beqN a w) (H.E01 a b c) 0))) = H.deg2 w := by
    intro w hw
    have hs : sumN n (fun a => sumN n (fun b => sumN n (fun c => cond (beqN a w) (H.E01 a b c) 0))) =
              sumN n (fun a => cond (beqN a w) (H.deg2 a) 0) := by
      apply sumN_congr; intro a _
      cases beqN a w
      · exact sumN_eq_zero (fun _ _ => sumN_eq_zero (fun _ _ => rfl))
      · rfl
    rw [hs, sumN_cond_eq hw]
  have hsum_b : ∀ w, w < n →
      sumN n (fun a => sumN n (fun b => sumN n (fun c => cond (beqN b w) (H.E01 a b c) 0))) = H.deg2 w := by
    intro w hw
    rw [sumN_comm]
    have hs : sumN n (fun b => sumN n (fun a => sumN n (fun c => cond (beqN b w) (H.E01 a b c) 0))) =
              sumN n (fun b => cond (beqN b w) (H.deg2 b) 0) := by
      apply sumN_congr; intro b _
      cases beqN b w
      · exact sumN_eq_zero (fun _ _ => sumN_eq_zero (fun _ _ => rfl))
      · unfold deg2
        exact sumN_congr (fun a _ => sumN_congr (fun c _ => H.E01_symm_ab a b c))
    rw [hs, sumN_cond_eq hw]
  have hsum_c : ∀ w, w < n →
      sumN n (fun a => sumN n (fun b => sumN n (fun c => cond (beqN c w) (H.E01 a b c) 0))) = H.deg2 w := by
    intro w hw
    have hsw : sumN n (fun a => sumN n (fun b => sumN n (fun c => cond (beqN c w) (H.E01 a b c) 0))) =
               sumN n (fun a => sumN n (fun c => sumN n (fun b => cond (beqN c w) (H.E01 a b c) 0))) :=
      sumN_congr (fun a _ => sumN_comm n n _)
    rw [hsw, sumN_comm]
    have hs : sumN n (fun c => sumN n (fun a => sumN n (fun b => cond (beqN c w) (H.E01 a b c) 0))) =
              sumN n (fun c => cond (beqN c w) (H.deg2 c) 0) := by
      apply sumN_congr; intro c _
      cases beqN c w
      · exact sumN_eq_zero (fun _ _ => sumN_eq_zero (fun _ _ => rfl))
      · unfold deg2
        exact sumN_congr (fun a _ => sumN_congr (fun b _ => by rw [H.E01_symm_ac a b c, H.E01_symm_bc c b a]; rfl))
    rw [hs, sumN_cond_eq hw]
  have hdisj_eq : H.E6_disj4 w0 w1 w2 w3 =
      sumN n (fun a => sumN n (fun b => sumN n (fun c =>
        cond (in4 w0 w1 w2 w3 a) 0 (cond (in4 w0 w1 w2 w3 b) 0 (cond (in4 w0 w1 w2 w3 c) 0 (H.E01 a b c)))))) := by
    unfold E6_disj4
    apply sumN_congr; intro a _
    cases in4 w0 w1 w2 w3 a
    · apply sumN_congr; intro b _
      cases in4 w0 w1 w2 w3 b
      · rfl
      · exact (sumN_eq_zero (fun _ _ => rfl)).symm
    · exact (sumN_eq_zero (fun _ _ => sumN_eq_zero (fun _ _ => rfl))).symm
  have hle3 : H.E6 ≤ H.E6_disj4 w0 w1 w2 w3 +
      (H.deg2 w0 + H.deg2 w1 + H.deg2 w2 + H.deg2 w3) +
      (H.deg2 w0 + H.deg2 w1 + H.deg2 w2 + H.deg2 w3) +
      (H.deg2 w0 + H.deg2 w1 + H.deg2 w2 + H.deg2 w3) := by
    have hraw := sumN_le (n := n) (fun a _ => sumN_le (n := n) (fun b _ => sumN_le (n := n) (fun c _ => hpoint a b c)))
    have hpeel : ∀ (p q : Nat → Nat → Nat → Nat),
        sumN n (fun a => sumN n (fun b => sumN n (fun c => p a b c + q a b c))) =
        sumN n (fun a => sumN n (fun b => sumN n (fun c => p a b c))) +
        sumN n (fun a => sumN n (fun b => sumN n (fun c => q a b c))) := by
      intro p q
      have h1' : sumN n (fun a => sumN n (fun b => sumN n (fun c => p a b c + q a b c))) =
                 sumN n (fun a => sumN n (fun b => sumN n (fun c => p a b c)) +
                                  sumN n (fun b => sumN n (fun c => q a b c))) := by
        apply sumN_congr; intro a _
        rw [← sumN_add]
        exact sumN_congr (fun b _ => sumN_add n _ _)
      rw [h1', sumN_add]
    rw [hpeel, hpeel, hpeel, hpeel, hpeel, hpeel, hpeel, hpeel, hpeel, hpeel, hpeel, hpeel] at hraw
    rw [← hdisj_eq, hsum_a w0 h0, hsum_a w1 h1, hsum_a w2 h2, hsum_a w3 h3,
        hsum_b w0 h0, hsum_b w1 h1, hsum_b w2 h2, hsum_b w3 h3,
        hsum_c w0 h0, hsum_c w1 h1, hsum_c w2 h2, hsum_c w3 h3] at hraw
    exact hraw
  let S := H.deg2 w0 + H.deg2 w1 + H.deg2 w2 + H.deg2 w3
  have hS : H.E6 ≤ H.E6_disj4 w0 w1 w2 w3 + 3 * S := by
    have hre : H.E6_disj4 w0 w1 w2 w3 + S + S + S = H.E6_disj4 w0 w1 w2 w3 + 3 * S := by
      rw [Nat.add_assoc (H.E6_disj4 w0 w1 w2 w3) S S, Nat.add_assoc (H.E6_disj4 w0 w1 w2 w3), three_times_z]
    rw [← hre]; exact hle3
  have hSle : S ≤ 4 * ((n - 1) * (n - 2)) := by
    have h4l := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (H.deg2_le_mul_sub_two h0) (H.deg2_le_mul_sub_two h1))
                  (H.deg2_le_mul_sub_two h2)) (H.deg2_le_mul_sub_two h3)
    rw [four_times_z] at h4l; exact h4l
  have h3S : 3 * S ≤ 12 * (n - 1) * (n - 2) := by
    have ha := Nat.mul_le_mul_left 3 hSle
    rw [← mul_assoc_z 3 4, ← mul_assoc_z 12] at ha
    exact ha
  exact Nat.le_trans hS (Nat.add_le_add_left h3S _)

/-- **Theorem (`deg2_le_disj3_add_hit`, literal `[]`):**
    `H.deg2 v ≤ H.deg2_disj3 v s1 s2 s3 + 6 * (n - 2)`. -/
theorem deg2_le_disj3_add_hit (H : H3 n) {v s1 s2 s3 : Nat}
    (hv : v < n) (hs1 : s1 < n) (hs2 : s2 < n) (hs3 : s3 < n) :
    H.deg2 v ≤ H.deg2_disj3 v s1 s2 s3 + 6 * (n - 2) := by
  have hpoint : ∀ a b, H.E01 v a b ≤
      cond (in3 s1 s2 s3 a) 0 (cond (in3 s1 s2 s3 b) 0 (H.E01 v a b)) +
      (cond (beqN a s1) (H.E01 v a b) 0 + cond (beqN a s2) (H.E01 v a b) 0 + cond (beqN a s3) (H.E01 v a b) 0) +
      (cond (beqN b s1) (H.E01 v a b) 0 + cond (beqN b s2) (H.E01 v a b) 0 + cond (beqN b s3) (H.E01 v a b) 0) :=
    fun a b => le_disj2 (in3 s1 s2 s3 a) (in3 s1 s2 s3 b) (H.E01 v a b) _ _
      (cond_or3_le (beqN a s1) (beqN a s2) (beqN a s3) (H.E01 v a b))
      (cond_or3_le (beqN b s1) (beqN b s2) (beqN b s3) (H.E01 v a b))
  have ha_eq : ∀ s, s < n → sumN n (fun a => sumN n (fun b => cond (beqN a s) (H.E01 v a b) 0)) = H.codeg v s := by
    intro s hs
    have h1 : sumN n (fun a => sumN n (fun b => cond (beqN a s) (H.E01 v a b) 0)) =
              sumN n (fun a => cond (beqN a s) (H.codeg v a) 0) := by
      apply sumN_congr; intro a _
      cases beqN a s
      · exact sumN_eq_zero (fun _ _ => rfl)
      · rfl
    rw [h1, sumN_cond_eq hs]
  have hb_eq : ∀ s, s < n → sumN n (fun a => sumN n (fun b => cond (beqN b s) (H.E01 v a b) 0)) = H.codeg v s := by
    intro s hs
    rw [sumN_comm]
    have h1 : sumN n (fun b => sumN n (fun a => cond (beqN b s) (H.E01 v a b) 0)) =
              sumN n (fun b => cond (beqN b s) (H.codeg v b) 0) := by
      apply sumN_congr; intro b _
      cases beqN b s
      · exact sumN_eq_zero (fun _ _ => rfl)
      · unfold codeg; exact sumN_congr (fun a _ => H.E01_symm_bc v a b)
    rw [h1, sumN_cond_eq hs]
  have hdisj_eq : H.deg2_disj3 v s1 s2 s3 =
      sumN n (fun a => sumN n (fun b => cond (in3 s1 s2 s3 a) 0 (cond (in3 s1 s2 s3 b) 0 (H.E01 v a b)))) := by
    unfold deg2_disj3
    apply sumN_congr; intro a _
    cases in3 s1 s2 s3 a
    · rfl
    · exact (sumN_eq_zero (fun _ _ => rfl)).symm
  have hpeel : ∀ (p q : Nat → Nat → Nat),
      sumN n (fun a => sumN n (fun b => p a b + q a b)) =
      sumN n (fun a => sumN n (fun b => p a b)) + sumN n (fun a => sumN n (fun b => q a b)) := by
    intro p q; rw [← sumN_add]; exact sumN_congr (fun a _ => sumN_add n _ _)
  have hle := sumN_le (n := n) (fun a _ => sumN_le (n := n) (fun b _ => hpoint a b))
  rw [hpeel, hpeel, hpeel, hpeel, hpeel, hpeel] at hle
  rw [← hdisj_eq, ha_eq s1 hs1, ha_eq s2 hs2, ha_eq s3 hs3,
      hb_eq s1 hs1, hb_eq s2 hs2, hb_eq s3 hs3] at hle
  have hcod_le : ∀ s, s < n → H.codeg v s ≤ n - 2 := by
    intro s hs
    cases hvs : beqN v s
    · exact H.codeg_le_sub_two hv hs (fun h => by rw [h, beqN_refl] at hvs; exact Bool.noConfusion hvs)
    · rw [eq_of_beqN hvs]; unfold codeg; rw [sumN_eq_zero (fun _ _ => H.E01_irrefl_ab s s _ rfl)]; exact Nat.zero_le _
  let S := H.codeg v s1 + H.codeg v s2 + H.codeg v s3
  have hS : H.deg2 v ≤ H.deg2_disj3 v s1 s2 s3 + 2 * S := by
    rw [Nat.two_mul, ← Nat.add_assoc]; exact hle
  have hSle : S ≤ 3 * (n - 2) := by
    have h3l := Nat.add_le_add (Nat.add_le_add (hcod_le s1 hs1) (hcod_le s2 hs2)) (hcod_le s3 hs3)
    rw [three_times_z] at h3l; exact h3l
  have h2S : 2 * S ≤ 6 * (n - 2) := by
    have ha := Nat.mul_le_mul_left 2 hSle; rw [← mul_assoc_z 2 3] at ha; exact ha
  exact Nat.le_trans hS (Nat.add_le_add_left h2S _)

/-- **Theorem (`deg2_le_disj4_add_hit`, literal `[]`):**
    `H.deg2 v ≤ H.deg2_disj4 v w0 w1 w2 w3 + 8 * (n - 2)`. -/
theorem deg2_le_disj4_add_hit (H : H3 n) {v w0 w1 w2 w3 : Nat}
    (hv : v < n) (h0 : w0 < n) (h1 : w1 < n) (h2 : w2 < n) (h3 : w3 < n) :
    H.deg2 v ≤ H.deg2_disj4 v w0 w1 w2 w3 + 8 * (n - 2) := by
  have hpoint : ∀ a b, H.E01 v a b ≤
      cond (in4 w0 w1 w2 w3 a) 0 (cond (in4 w0 w1 w2 w3 b) 0 (H.E01 v a b)) +
      (cond (beqN a w0) (H.E01 v a b) 0 + cond (beqN a w1) (H.E01 v a b) 0 +
       cond (beqN a w2) (H.E01 v a b) 0 + cond (beqN a w3) (H.E01 v a b) 0) +
      (cond (beqN b w0) (H.E01 v a b) 0 + cond (beqN b w1) (H.E01 v a b) 0 +
       cond (beqN b w2) (H.E01 v a b) 0 + cond (beqN b w3) (H.E01 v a b) 0) :=
    fun a b => le_disj2 (in4 w0 w1 w2 w3 a) (in4 w0 w1 w2 w3 b) (H.E01 v a b) _ _
      (cond_or4_le (beqN a w0) (beqN a w1) (beqN a w2) (beqN a w3) (H.E01 v a b))
      (cond_or4_le (beqN b w0) (beqN b w1) (beqN b w2) (beqN b w3) (H.E01 v a b))
  have ha_eq : ∀ s, s < n → sumN n (fun a => sumN n (fun b => cond (beqN a s) (H.E01 v a b) 0)) = H.codeg v s := by
    intro s hs
    have hq : sumN n (fun a => sumN n (fun b => cond (beqN a s) (H.E01 v a b) 0)) =
              sumN n (fun a => cond (beqN a s) (H.codeg v a) 0) := by
      apply sumN_congr; intro a _
      cases beqN a s
      · exact sumN_eq_zero (fun _ _ => rfl)
      · rfl
    rw [hq, sumN_cond_eq hs]
  have hb_eq : ∀ s, s < n → sumN n (fun a => sumN n (fun b => cond (beqN b s) (H.E01 v a b) 0)) = H.codeg v s := by
    intro s hs
    rw [sumN_comm]
    have hq : sumN n (fun b => sumN n (fun a => cond (beqN b s) (H.E01 v a b) 0)) =
              sumN n (fun b => cond (beqN b s) (H.codeg v b) 0) := by
      apply sumN_congr; intro b _
      cases beqN b s
      · exact sumN_eq_zero (fun _ _ => rfl)
      · unfold codeg; exact sumN_congr (fun a _ => H.E01_symm_bc v a b)
    rw [hq, sumN_cond_eq hs]
  have hdisj_eq : H.deg2_disj4 v w0 w1 w2 w3 =
      sumN n (fun a => sumN n (fun b => cond (in4 w0 w1 w2 w3 a) 0 (cond (in4 w0 w1 w2 w3 b) 0 (H.E01 v a b)))) := by
    unfold deg2_disj4
    apply sumN_congr; intro a _
    cases in4 w0 w1 w2 w3 a
    · rfl
    · exact (sumN_eq_zero (fun _ _ => rfl)).symm
  have hpeel : ∀ (p q : Nat → Nat → Nat),
      sumN n (fun a => sumN n (fun b => p a b + q a b)) =
      sumN n (fun a => sumN n (fun b => p a b)) + sumN n (fun a => sumN n (fun b => q a b)) := by
    intro p q; rw [← sumN_add]; exact sumN_congr (fun a _ => sumN_add n _ _)
  have hle := sumN_le (n := n) (fun a _ => sumN_le (n := n) (fun b _ => hpoint a b))
  rw [hpeel, hpeel, hpeel, hpeel, hpeel, hpeel, hpeel, hpeel] at hle
  rw [← hdisj_eq, ha_eq w0 h0, ha_eq w1 h1, ha_eq w2 h2, ha_eq w3 h3,
      hb_eq w0 h0, hb_eq w1 h1, hb_eq w2 h2, hb_eq w3 h3] at hle
  have hcod_le : ∀ s, s < n → H.codeg v s ≤ n - 2 := by
    intro s hs
    cases hvs : beqN v s
    · exact H.codeg_le_sub_two hv hs (fun h => by rw [h, beqN_refl] at hvs; exact Bool.noConfusion hvs)
    · rw [eq_of_beqN hvs]; unfold codeg; rw [sumN_eq_zero (fun _ _ => H.E01_irrefl_ab s s _ rfl)]; exact Nat.zero_le _
  let S := H.codeg v w0 + H.codeg v w1 + H.codeg v w2 + H.codeg v w3
  have hS : H.deg2 v ≤ H.deg2_disj4 v w0 w1 w2 w3 + 2 * S := by
    rw [Nat.two_mul, ← Nat.add_assoc]; exact hle
  have hSle : S ≤ 4 * (n - 2) := by
    have h4l := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hcod_le w0 h0) (hcod_le w1 h1)) (hcod_le w2 h2)) (hcod_le w3 h3)
    rw [four_times_z] at h4l; exact h4l
  have h2S : 2 * S ≤ 8 * (n - 2) := by
    have ha := Nat.mul_le_mul_left 2 hSle; rw [← mul_assoc_z 2 4] at ha; exact ha
  exact Nat.le_trans hS (Nat.add_le_add_left h2S _)

/-- **Theorem (`finite_C1_pointwise_bound`, literal `[]`):**
    For EVERY extremal 2-covered `F`-free 3-graph `H` on `n ≥ 7` vertices:
    `natDist (H.E6_disj4 v s1 s2 s3) ((n - 6) * H.deg2_disj3 v s1 s2 s3) ≤ 26 * n * (n - 2)`. -/
theorem finite_C1_pointwise_bound (H : H3 n) (F : Forb3 m) (hext : H.IsExtremalFree F)
    (hn : 7 ≤ n) {v s1 s2 s3 : Nat}
    (hv : v < n) (hs1 : s1 < n) (hs2 : s2 < n) (hs3 : s3 < n) :
    natDist (H.E6_disj4 v s1 s2 s3) ((n - 6) * H.deg2_disj3 v s1 s2 s3) ≤ 26 * n * (n - 2) := by
  let M := n * (n - 2)
  have he_lo := H.E6_disj4_le v s1 s2 s3
  have he_hi := H.E6_le_disj4_add_hit hv hs1 hs2 hs3
  have hd_lo := H.deg2_disj3_le v s1 s2 s3
  have hd_hi := H.deg2_le_disj3_add_hit hv hs1 hs2 hs3
  have hdeg_avg := H.extremal_deg2_vs_E6 F hext hv
  have hdeg_ub := H.deg2_le_mul_sub_two hv
  have h_avg_2 : n * H.deg2 v ≤ H.E6 + 2 * M := by
    have hb := (natDist_bounds (a := n * H.deg2 v) (b := H.E6)).1
    rw [mul_assoc_z 2 n (n - 2)] at hdeg_avg
    exact Nat.le_trans hb (Nat.add_le_add_left hdeg_avg _)
  have h_avg_1 : H.E6 ≤ n * H.deg2 v + 2 * M := by
    have hb := (natDist_bounds (a := n * H.deg2 v) (b := H.E6)).2
    rw [mul_assoc_z 2 n (n - 2)] at hdeg_avg
    exact Nat.le_trans hb (Nat.add_le_add_left hdeg_avg _)
  have h_sub_le : ∀ k : Nat, n - k ≤ n := fun k => sub_le_of_le_add_z (Nat.le_add_left n k)
  have h_ddiff : (n - 6) * H.deg2 v ≤ (n - 6) * H.deg2_disj3 v s1 s2 s3 + 6 * M := by
    have hmul := Nat.mul_le_mul_left (n - 6) hd_hi
    rw [Nat.mul_add] at hmul
    have h6 : (n - 6) * (6 * (n - 2)) ≤ 6 * M := by
      have ha : (n - 6) * (6 * (n - 2)) = 6 * ((n - 6) * (n - 2)) := by
        rw [← mul_assoc_z, Nat.mul_comm (n - 6) 6, mul_assoc_z]
      rw [ha]
      exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right (n - 2) (h_sub_le 6))
    exact Nat.le_trans hmul (Nat.add_le_add_left h6 _)
  have h_dlo : (n - 6) * H.deg2_disj3 v s1 s2 s3 ≤ (n - 6) * H.deg2 v :=
    Nat.mul_le_mul_left (n - 6) hd_lo
  have h_6d : 6 * H.deg2 v ≤ 6 * M :=
    Nat.mul_le_mul_left 6 (Nat.le_trans hdeg_ub (Nat.mul_le_mul_right (n - 2) (h_sub_le 1)))
  have h_12 : 12 * (n - 1) * (n - 2) ≤ 12 * M := by
    rw [mul_assoc_z 12 (n - 1) (n - 2)]
    exact Nat.mul_le_mul_left 12 (Nat.mul_le_mul_right (n - 2) (h_sub_le 1))
  have h_e_hi : H.E6 ≤ H.E6_disj4 v s1 s2 s3 + 12 * M :=
    Nat.le_trans he_hi (Nat.add_le_add_left h_12 _)
  have h_n6 : (n - 6) * H.deg2 v + 6 * H.deg2 v = n * H.deg2 v := by
    rw [← add_mul_z, sub_add_cancel_z (Nat.le_trans (Nat.le_succ 6) hn)]
  rw [mul_assoc_z 26 n (n - 2)]
  apply natDist_le_of_bounds
  · have hs1' : H.E6_disj4 v s1 s2 s3 ≤ n * H.deg2 v + 2 * M := Nat.le_trans he_lo h_avg_1
    rw [← h_n6] at hs1'
    have hs2' : (n - 6) * H.deg2 v + 6 * H.deg2 v + 2 * M ≤
                ((n - 6) * H.deg2_disj3 v s1 s2 s3 + 6 * M) + 6 * M + 2 * M :=
      Nat.add_le_add_right (Nat.add_le_add h_ddiff h_6d) (2 * M)
    have hcoeff : ((n - 6) * H.deg2_disj3 v s1 s2 s3 + 6 * M) + 6 * M + 2 * M ≤
                  (n - 6) * H.deg2_disj3 v s1 s2 s3 + 26 * M := by
      rw [Nat.add_assoc, Nat.add_assoc, ← add_mul_z, ← add_mul_z]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right M (by decide : 6 + (6 + 2) ≤ 26)) _
    exact Nat.le_trans hs1' (Nat.le_trans hs2' hcoeff)
  · have hs1' : (n - 6) * H.deg2_disj3 v s1 s2 s3 ≤ n * H.deg2 v := by
      rw [← h_n6]; exact Nat.le_trans h_dlo (Nat.le_add_right _ _)
    have hs2' : n * H.deg2 v ≤ (H.E6_disj4 v s1 s2 s3 + 12 * M) + 2 * M :=
      Nat.le_trans h_avg_2 (Nat.add_le_add_right h_e_hi (2 * M))
    have hcoeff : (H.E6_disj4 v s1 s2 s3 + 12 * M) + 2 * M ≤ H.E6_disj4 v s1 s2 s3 + 26 * M := by
      rw [Nat.add_assoc, ← add_mul_z]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right M (by decide : 12 + 2 ≤ 26)) _
    exact Nat.le_trans hs1' (Nat.le_trans hs2' hcoeff)

/-- **Theorem (`finite_C2_pointwise_bound`, literal `[]`):**
    For EVERY extremal 2-covered `F`-free 3-graph `H`:
    `natDist (H.deg2_disj4 v u x y z) (H.deg2_disj4 u v x y z) ≤ 10 * (n - 2)`. -/
theorem finite_C2_pointwise_bound (H : H3 n) (F : Forb3 m) (hext : H.IsExtremalFree F)
    {u v x y z : Nat}
    (hu : u < n) (hv : v < n) (hx : x < n) (hy : y < n) (hz : z < n) :
    natDist (H.deg2_disj4 v u x y z) (H.deg2_disj4 u v x y z) ≤ 10 * (n - 2) := by
  have hv_lo := H.deg2_disj4_le v u x y z
  have hv_hi := H.deg2_le_disj4_add_hit hv hu hx hy hz
  have hu_lo := H.deg2_disj4_le u v x y z
  have hu_hi := H.deg2_le_disj4_add_hit hu hv hx hy hz
  have hvu := H.extremal_deg2_le F hext hu hv
  have huv := H.extremal_deg2_le F hext hv hu
  apply natDist_le_of_bounds
  · have h1 : H.deg2_disj4 v u x y z ≤ (H.deg2_disj4 u v x y z + 8 * (n - 2)) + 2 * (n - 2) :=
      Nat.le_trans hv_lo (Nat.le_trans hvu (Nat.add_le_add_right hu_hi _))
    rw [Nat.add_assoc, ← add_mul_z] at h1; exact h1
  · have h2 : H.deg2_disj4 u v x y z ≤ (H.deg2_disj4 v u x y z + 8 * (n - 2)) + 2 * (n - 2) :=
      Nat.le_trans hu_lo (Nat.le_trans huv (Nat.add_le_add_right hv_hi _))
    rw [Nat.add_assoc, ← add_mul_z] at h2; exact h2

/-! ### Part 2: Concrete Induced-7-Subgraph `C1`/`C2` Sums & Exact Double-Counting (Literal `[]`) -/

/-- Concrete 7-nested sum for the positive part (`E01(a,b,c)`) of `C1` equation `P4` over all
    ordered distinct 7-tuples `(v, s1, s2, s3, a, b, c)` in `[n]^7`. -/
def C1_pos (H : H3 n) (P4 : Nat → Nat → Nat → Nat → Bool) : Nat :=
  sumN n (fun v => sumN n (fun s1 => sumN n (fun s2 => sumN n (fun s3 =>
    sumN n (fun a => sumN n (fun b => sumN n (fun c =>
      cond (distinct7_4_3 v s1 s2 s3 a b c && P4 v s1 s2 s3) (H.E01 a b c) 0)))))))

/-- Concrete 7-nested sum for the negative part (`E01(v,a,b)`) of `C1` equation `P4` over all
    ordered distinct 7-tuples `(v, s1, s2, s3, a, b, c)` in `[n]^7`. -/
def C1_neg (H : H3 n) (P4 : Nat → Nat → Nat → Nat → Bool) : Nat :=
  sumN n (fun v => sumN n (fun s1 => sumN n (fun s2 => sumN n (fun s3 =>
    sumN n (fun a => sumN n (fun b => sumN n (fun c =>
      cond (distinct7_4_3 v s1 s2 s3 a b c && P4 v s1 s2 s3) (H.E01 v a b) 0)))))))

/-- Concrete 7-nested sum for the positive part (`E01(v,a,b)`) of `C2` equation `P5` over all
    ordered distinct 7-tuples `(u, v, x, y, z, a, b)` in `[n]^7`. -/
def C2_pos (H : H3 n) (P5 : Nat → Nat → Nat → Nat → Nat → Bool) : Nat :=
  sumN n (fun u => sumN n (fun v => sumN n (fun x => sumN n (fun y => sumN n (fun z =>
    sumN n (fun a => sumN n (fun b =>
      cond (distinct7_5_2 u v x y z a b && P5 u v x y z) (H.E01 v a b) 0)))))))

/-- Concrete 7-nested sum for the negative part (`E01(u,a,b)`) of `C2` equation `P5` over all
    ordered distinct 7-tuples `(u, v, x, y, z, a, b)` in `[n]^7`. -/
def C2_neg (H : H3 n) (P5 : Nat → Nat → Nat → Nat → Nat → Bool) : Nat :=
  sumN n (fun u => sumN n (fun v => sumN n (fun x => sumN n (fun y => sumN n (fun z =>
    sumN n (fun a => sumN n (fun b =>
      cond (distinct7_5_2 u v x y z a b && P5 u v x y z) (H.E01 u a b) 0)))))))

private theorem ne_of_beqN_false {a b : Nat} (h : beqN a b = false) : a ≠ b :=
  fun eq => by rw [eq, beqN_refl] at h; exact Bool.noConfusion h

private theorem distinct4_unpack {v s1 s2 s3 : Nat} (h : distinct4 v s1 s2 s3 = true) :
    v ≠ s1 ∧ v ≠ s2 ∧ v ≠ s3 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 := by
  unfold distinct4 at h
  cases h01 : beqN v s1 <;> cases h02 : beqN v s2 <;> cases h03 : beqN v s3 <;>
    cases h12 : beqN s1 s2 <;> cases h13 : beqN s1 s3 <;> cases h23 : beqN s2 s3
  · exact ⟨ne_of_beqN_false h01, ne_of_beqN_false h02, ne_of_beqN_false h03,
           ne_of_beqN_false h12, ne_of_beqN_false h13, ne_of_beqN_false h23⟩
  all_goals (rw [h01, h02, h03, h12, h13, h23] at h; exact Bool.noConfusion h)

private theorem in4_false_unpack {w0 w1 w2 w3 x : Nat} (h : in4 w0 w1 w2 w3 x = false) :
    w0 ≠ x ∧ w1 ≠ x ∧ w2 ≠ x ∧ w3 ≠ x := by
  unfold in4 at h
  cases h0 : beqN x w0 <;> cases h1 : beqN x w1 <;> cases h2 : beqN x w2 <;> cases h3 : beqN x w3
  · exact ⟨(ne_of_beqN_false h0).symm, (ne_of_beqN_false h1).symm,
           (ne_of_beqN_false h2).symm, (ne_of_beqN_false h3).symm⟩
  all_goals (rw [h0, h1, h2, h3] at h; exact Bool.noConfusion h)

/-- **Theorem (`C1_double_counting_pos`, literal `[]`):**
    Exact identity rewriting the concrete 7-nested sum `C1_pos` into the 4-tuple `E6_disj4` sum. -/
theorem C1_double_counting_pos (H : H3 n) (P4 : Nat → Nat → Nat → Nat → Bool) :
    H.C1_pos P4 =
    sumN n (fun v => sumN n (fun s1 => sumN n (fun s2 => sumN n (fun s3 =>
      cond (distinct4 v s1 s2 s3 && P4 v s1 s2 s3) (H.E6_disj4 v s1 s2 s3) 0)))) := by
  unfold C1_pos
  apply sumN_congr; intro v _; apply sumN_congr; intro s1 _
  apply sumN_congr; intro s2 _; apply sumN_congr; intro s3 _
  cases hd4 : distinct4 v s1 s2 s3
  · cases hp4 : P4 v s1 s2 s3 <;>
    exact sumN_eq_zero (fun a _ => sumN_eq_zero (fun b _ => sumN_eq_zero (fun c _ => by
      unfold distinct7_4_3; rw [hd4]; rfl)))
  · cases hp4 : P4 v s1 s2 s3
    · exact sumN_eq_zero (fun a _ => sumN_eq_zero (fun b _ => sumN_eq_zero (fun c _ => by
        unfold distinct7_4_3; rw [hd4]
        cases in4 v s1 s2 s3 a <;> cases in4 v s1 s2 s3 b <;> cases in4 v s1 s2 s3 c <;>
          cases (beqN a b || beqN a c || beqN b c) <;> rfl)))
    · change sumN n (fun a => sumN n (fun b => sumN n (fun c =>
        cond (distinct7_4_3 v s1 s2 s3 a b c && true) (H.E01 a b c) 0))) = H.E6_disj4 v s1 s2 s3
      unfold E6_disj4
      apply sumN_congr; intro a _
      cases ha4 : in4 v s1 s2 s3 a
      · apply sumN_congr; intro b _
        cases hb4 : in4 v s1 s2 s3 b
        · apply sumN_congr; intro c _
          cases hc4 : in4 v s1 s2 s3 c
          · unfold distinct7_4_3
            rw [hd4, ha4, hb4, hc4]
            cases hab : beqN a b
            · cases hac : beqN a c
              · cases hbc : beqN b c
                · rfl
                · exact (H.E01_irrefl_bc a b c (eq_of_beqN hbc)).symm
              · exact (H.E01_irrefl_ac a b c (eq_of_beqN hac)).symm
            · exact (H.E01_irrefl_ab a b c (eq_of_beqN hab)).symm
          · unfold distinct7_4_3; rw [hd4, ha4, hb4, hc4]; rfl
        · exact sumN_eq_zero (fun c _ => by unfold distinct7_4_3; rw [hd4, ha4, hb4]; rfl)
      · exact sumN_eq_zero (fun b _ => sumN_eq_zero (fun c _ => by unfold distinct7_4_3; rw [hd4, ha4]; rfl))

/-- **Theorem (`C1_double_counting_neg`, literal `[]`):**
    Exact identity rewriting the concrete 7-nested sum `C1_neg` into the 4-tuple `(n - 6) * deg2_disj3` sum. -/
theorem C1_double_counting_neg (H : H3 n) (P4 : Nat → Nat → Nat → Nat → Bool) :
    H.C1_neg P4 =
    sumN n (fun v => sumN n (fun s1 => sumN n (fun s2 => sumN n (fun s3 =>
      cond (distinct4 v s1 s2 s3 && P4 v s1 s2 s3) ((n - 6) * H.deg2_disj3 v s1 s2 s3) 0)))) := by
  unfold C1_neg
  apply sumN_congr; intro v hv; apply sumN_congr; intro s1 hs1
  apply sumN_congr; intro s2 hs2; apply sumN_congr; intro s3 hs3
  cases hd4 : distinct4 v s1 s2 s3
  · cases hp4 : P4 v s1 s2 s3 <;>
    exact sumN_eq_zero (fun a _ => sumN_eq_zero (fun b _ => sumN_eq_zero (fun c _ => by
      unfold distinct7_4_3; rw [hd4]; rfl)))
  · cases hp4 : P4 v s1 s2 s3
    · exact sumN_eq_zero (fun a _ => sumN_eq_zero (fun b _ => sumN_eq_zero (fun c _ => by
        unfold distinct7_4_3; rw [hd4]
        cases in4 v s1 s2 s3 a <;> cases in4 v s1 s2 s3 b <;> cases in4 v s1 s2 s3 c <;>
          cases (beqN a b || beqN a c || beqN b c) <;> rfl)))
    · change sumN n (fun a => sumN n (fun b => sumN n (fun c =>
        cond (distinct7_4_3 v s1 s2 s3 a b c && true) (H.E01 v a b) 0))) = (n - 6) * H.deg2_disj3 v s1 s2 s3
      have ⟨h01, h02, h03, h12, h13, h23⟩ := distinct4_unpack hd4
      unfold deg2_disj3
      rw [← sumN_mul_left]
      apply sumN_congr; intro a ha
      cases ha3 : in3 s1 s2 s3 a
      · change sumN n (fun b => sumN n (fun c =>
            cond (distinct7_4_3 v s1 s2 s3 a b c && true) (H.E01 v a b) 0)) =
            (n - 6) * sumN n (fun b => cond (in3 s1 s2 s3 b) 0 (H.E01 v a b))
        rw [← sumN_mul_left]
        cases hav : beqN a v
        · have ha4 : in4 v s1 s2 s3 a = false := by
            unfold in4; unfold in3 at ha3
            cases h1' : beqN a s1 <;> cases h2' : beqN a s2 <;> cases h3' : beqN a s3
            · rw [hav]; rfl
            all_goals (rw [h1', h2', h3'] at ha3; exact Bool.noConfusion ha3)
          have ⟨h0a, h1a, h2a, h3a⟩ := in4_false_unpack ha4
          apply sumN_congr; intro b hb
          cases hb3 : in3 s1 s2 s3 b
          · cases hbv : beqN b v
            · have hb4 : in4 v s1 s2 s3 b = false := by
                unfold in4; unfold in3 at hb3
                cases h1' : beqN b s1 <;> cases h2' : beqN b s2 <;> cases h3' : beqN b s3
                · rw [hbv]; rfl
                all_goals (rw [h1', h2', h3'] at hb3; exact Bool.noConfusion hb3)
              have ⟨h0b, h1b, h2b, h3b⟩ := in4_false_unpack hb4
              cases hab : beqN a b
              · have hab_ne : a ≠ b := ne_of_beqN_false hab
                have hc_match2 : sumN n (fun c => cond (distinct7_4_3 v s1 s2 s3 a b c && true) (H.E01 v a b) 0) =
                                 sumN n (fun c => cond (in6 v s1 s2 s3 a b c) 0 1 * H.E01 v a b) := by
                  apply sumN_congr; intro c _
                  unfold distinct7_4_3
                  rw [hd4, ha4, hb4, hab, beqN_symm a c, beqN_symm b c]
                  unfold in6 in4
                  cases beqN c v <;> cases beqN c s1 <;> cases beqN c s2 <;> cases beqN c s3 <;>
                    cases beqN c a <;> cases beqN c b
                  · exact (Nat.one_mul _).symm
                  all_goals exact (Nat.zero_mul _).symm
                rw [hc_match2, sumN_mul_right_z,
                    sumN_avoid6_ones hv hs1 hs2 hs3 ha hb h01 h02 h03 h0a h0b h12 h13 h1a h1b h23 h2a h2b h3a h3b hab_ne]; rfl
              · dsimp only [cond]; rw [H.E01_irrefl_bc v a b (eq_of_beqN hab), Nat.mul_zero]
                exact sumN_eq_zero (fun c _ => by unfold distinct7_4_3; rw [hd4, ha4, hb4, hab]; cases in4 v s1 s2 s3 c <;> rfl)
            · dsimp only [cond]; rw [H.E01_irrefl_ac v a b (eq_of_beqN hbv).symm, Nat.mul_zero]
              have hb4 : in4 v s1 s2 s3 b = true := by unfold in4; rw [hbv]; rfl
              exact sumN_eq_zero (fun c _ => by unfold distinct7_4_3; rw [hd4, ha4, hb4]; rfl)
          · change sumN n (fun c => cond (distinct7_4_3 v s1 s2 s3 a b c && true) (H.E01 v a b) 0) = (n - 6) * 0
            rw [Nat.mul_zero]
            have hb4 : in4 v s1 s2 s3 b = true := by
              unfold in4; unfold in3 at hb3
              cases beqN b v <;> cases h1' : beqN b s1 <;> cases h2' : beqN b s2 <;> cases h3' : beqN b s3
              · rw [h1', h2', h3'] at hb3; exact Bool.noConfusion hb3
              all_goals rfl
            exact sumN_eq_zero (fun c _ => by unfold distinct7_4_3; rw [hd4, ha4, hb4]; rfl)
        · have hzero : sumN n (fun b => (n - 6) * cond (in3 s1 s2 s3 b) 0 (H.E01 v a b)) = 0 :=
            sumN_eq_zero (fun b _ => by
              cases in3 s1 s2 s3 b
              · dsimp only [cond]; rw [H.E01_irrefl_ab v a b (eq_of_beqN hav).symm, Nat.mul_zero]
              · dsimp only [cond]; exact Nat.mul_zero _)
          rw [hzero]
          have ha4 : in4 v s1 s2 s3 a = true := by unfold in4; rw [hav]; rfl
          exact sumN_eq_zero (fun b _ => sumN_eq_zero (fun c _ => by unfold distinct7_4_3; rw [hd4, ha4]; rfl))
      · change sumN n (fun b => sumN n (fun c =>
            cond (distinct7_4_3 v s1 s2 s3 a b c && true) (H.E01 v a b) 0)) = (n - 6) * 0
        rw [Nat.mul_zero]
        have ha4 : in4 v s1 s2 s3 a = true := by
          unfold in4; unfold in3 at ha3
          cases beqN a v <;> cases h1' : beqN a s1 <;> cases h2' : beqN a s2 <;> cases h3' : beqN a s3
          · rw [h1', h2', h3'] at ha3; exact Bool.noConfusion ha3
          all_goals rfl
        exact sumN_eq_zero (fun b _ => sumN_eq_zero (fun c _ => by unfold distinct7_4_3; rw [hd4, ha4]; rfl))

private theorem in5_eq_or_in4_u (u v x y z t : Nat) :
    in5 u v x y z t = (beqN t v || in4 u x y z t) := by
  unfold in5 in4
  cases beqN t u <;> cases beqN t v <;> cases beqN t x <;> cases beqN t y <;> cases beqN t z <;> rfl

private theorem in5_eq_or_in4_v (u v x y z t : Nat) :
    in5 u v x y z t = (beqN t u || in4 v x y z t) := by
  unfold in5 in4
  cases beqN t u <;> cases beqN t v <;> cases beqN t x <;> cases beqN t y <;> cases beqN t z <;> rfl

/-- **Theorem (`C2_double_counting_pos`, literal `[]`):**
    Exact identity rewriting the concrete 7-nested sum `C2_pos` into the 5-tuple `deg2_disj4` sum. -/
theorem C2_double_counting_pos (H : H3 n) (P5 : Nat → Nat → Nat → Nat → Nat → Bool) :
    H.C2_pos P5 =
    sumN n (fun u => sumN n (fun v => sumN n (fun x => sumN n (fun y => sumN n (fun z =>
      cond (distinct5 u v x y z && P5 u v x y z) (H.deg2_disj4 v u x y z) 0))))) := by
  unfold C2_pos
  apply sumN_congr; intro u _; apply sumN_congr; intro v _
  apply sumN_congr; intro x _; apply sumN_congr; intro y _; apply sumN_congr; intro z _
  cases hd5 : distinct5 u v x y z
  · cases hp5 : P5 u v x y z <;>
    exact sumN_eq_zero (fun a _ => sumN_eq_zero (fun b _ => by unfold distinct7_5_2; rw [hd5]; rfl))
  · cases hp5 : P5 u v x y z
    · exact sumN_eq_zero (fun a _ => sumN_eq_zero (fun b _ => by
        unfold distinct7_5_2; rw [hd5]
        cases in5 u v x y z a <;> cases in5 u v x y z b <;> cases beqN a b <;> rfl))
    · change sumN n (fun a => sumN n (fun b =>
        cond (distinct7_5_2 u v x y z a b && true) (H.E01 v a b) 0)) = H.deg2_disj4 v u x y z
      unfold deg2_disj4
      apply sumN_congr; intro a _
      cases ha4 : in4 u x y z a
      · cases hav : beqN a v
        · have ha5 : in5 u v x y z a = false := by rw [in5_eq_or_in4_u, hav, ha4]; rfl
          apply sumN_congr; intro b _
          cases hb4 : in4 u x y z b
          · cases hbv : beqN b v
            · have hb5 : in5 u v x y z b = false := by rw [in5_eq_or_in4_u, hbv, hb4]; rfl
              unfold distinct7_5_2; rw [hd5, ha5, hb5]
              cases hab : beqN a b
              · rfl
              · exact (H.E01_irrefl_bc v a b (eq_of_beqN hab)).symm
            · rw [H.E01_irrefl_ac v a b (eq_of_beqN hbv).symm]
              have hb5 : in5 u v x y z b = true := by rw [in5_eq_or_in4_u, hbv]; rfl
              unfold distinct7_5_2; rw [hd5, ha5, hb5]; rfl
          · have hb5 : in5 u v x y z b = true := by rw [in5_eq_or_in4_u, hb4]; cases beqN b v <;> rfl
            unfold distinct7_5_2; rw [hd5, ha5, hb5]; rfl
        · have hzero : sumN n (fun b => cond (in4 u x y z b) 0 (H.E01 v a b)) = 0 :=
            sumN_eq_zero (fun b _ => by
              cases in4 u x y z b
              · exact H.E01_irrefl_ab v a b (eq_of_beqN hav).symm
              · rfl)
          change sumN n (fun b => cond (distinct7_5_2 u v x y z a b && true) (H.E01 v a b) 0) =
                 sumN n (fun b => cond (in4 u x y z b) 0 (H.E01 v a b))
          rw [hzero]
          have ha5 : in5 u v x y z a = true := by rw [in5_eq_or_in4_u, hav]; rfl
          exact sumN_eq_zero (fun b _ => by unfold distinct7_5_2; rw [hd5, ha5]; rfl)
      · have ha5 : in5 u v x y z a = true := by rw [in5_eq_or_in4_u, ha4]; cases beqN a v <;> rfl
        exact sumN_eq_zero (fun b _ => by unfold distinct7_5_2; rw [hd5, ha5]; rfl)

/-- **Theorem (`C2_double_counting_neg`, literal `[]`):**
    Exact identity rewriting the concrete 7-nested sum `C2_neg` into the 5-tuple `deg2_disj4` sum. -/
theorem C2_double_counting_neg (H : H3 n) (P5 : Nat → Nat → Nat → Nat → Nat → Bool) :
    H.C2_neg P5 =
    sumN n (fun u => sumN n (fun v => sumN n (fun x => sumN n (fun y => sumN n (fun z =>
      cond (distinct5 u v x y z && P5 u v x y z) (H.deg2_disj4 u v x y z) 0))))) := by
  unfold C2_neg
  apply sumN_congr; intro u _; apply sumN_congr; intro v _
  apply sumN_congr; intro x _; apply sumN_congr; intro y _; apply sumN_congr; intro z _
  cases hd5 : distinct5 u v x y z
  · cases hp5 : P5 u v x y z <;>
    exact sumN_eq_zero (fun a _ => sumN_eq_zero (fun b _ => by unfold distinct7_5_2; rw [hd5]; rfl))
  · cases hp5 : P5 u v x y z
    · exact sumN_eq_zero (fun a _ => sumN_eq_zero (fun b _ => by
        unfold distinct7_5_2; rw [hd5]
        cases in5 u v x y z a <;> cases in5 u v x y z b <;> cases beqN a b <;> rfl))
    · change sumN n (fun a => sumN n (fun b =>
        cond (distinct7_5_2 u v x y z a b && true) (H.E01 u a b) 0)) = H.deg2_disj4 u v x y z
      unfold deg2_disj4
      apply sumN_congr; intro a _
      cases ha4 : in4 v x y z a
      · cases hau : beqN a u
        · have ha5 : in5 u v x y z a = false := by rw [in5_eq_or_in4_v, hau, ha4]; rfl
          apply sumN_congr; intro b _
          cases hb4 : in4 v x y z b
          · cases hbu : beqN b u
            · have hb5 : in5 u v x y z b = false := by rw [in5_eq_or_in4_v, hbu, hb4]; rfl
              unfold distinct7_5_2; rw [hd5, ha5, hb5]
              cases hab : beqN a b
              · rfl
              · exact (H.E01_irrefl_bc u a b (eq_of_beqN hab)).symm
            · rw [H.E01_irrefl_ac u a b (eq_of_beqN hbu).symm]
              have hb5 : in5 u v x y z b = true := by rw [in5_eq_or_in4_v, hbu]; rfl
              unfold distinct7_5_2; rw [hd5, ha5, hb5]; rfl
          · have hb5 : in5 u v x y z b = true := by rw [in5_eq_or_in4_v, hb4]; cases beqN b u <;> rfl
            unfold distinct7_5_2; rw [hd5, ha5, hb5]; rfl
        · have hzero : sumN n (fun b => cond (in4 v x y z b) 0 (H.E01 u a b)) = 0 :=
            sumN_eq_zero (fun b _ => by
              cases in4 v x y z b
              · exact H.E01_irrefl_ab u a b (eq_of_beqN hau).symm
              · rfl)
          change sumN n (fun b => cond (distinct7_5_2 u v x y z a b && true) (H.E01 u a b) 0) =
                 sumN n (fun b => cond (in4 v x y z b) 0 (H.E01 u a b))
          rw [hzero]
          have ha5 : in5 u v x y z a = true := by rw [in5_eq_or_in4_v, hau]; rfl
          exact sumN_eq_zero (fun b _ => by unfold distinct7_5_2; rw [hd5, ha5]; rfl)
      · have ha5 : in5 u v x y z a = true := by rw [in5_eq_or_in4_v, ha4]; cases beqN a u <;> rfl
        exact sumN_eq_zero (fun b _ => by unfold distinct7_5_2; rw [hd5, ha5]; rfl)

/-! ### Part 3: Unconditional Concrete Induced-7 Decay Theorems (Zero Abstract `f1, f2`, Literal `[]`) -/

/-- **Theorem (`C1_induced7_decay_bound`, literal `[]`):**
    For EVERY extremal 2-covered `F`-free 3-graph `H` on `n ≥ 7` vertices and EVERY concrete
    4-vertex pattern predicate `P4`:
      `natDist (H.C1_pos P4) (H.C1_neg P4) ≤ 26 * (n * (n * (n * (n * (n * (n - 2))))))`. -/
theorem C1_induced7_decay_bound (H : H3 n) (F : Forb3 m) (hext : H.IsExtremalFree F)
    (hn : 7 ≤ n) (P4 : Nat → Nat → Nat → Nat → Bool) :
    natDist (H.C1_pos P4) (H.C1_neg P4) ≤ 26 * (n * (n * (n * (n * (n * (n - 2)))))) := by
  rw [H.C1_double_counting_pos P4, H.C1_double_counting_neg P4]
  have hbound : natDist
      (sumN n (fun v => sumN n (fun s1 => sumN n (fun s2 => sumN n (fun s3 =>
        cond (distinct4 v s1 s2 s3 && P4 v s1 s2 s3) (H.E6_disj4 v s1 s2 s3) 0)))))
      (sumN n (fun v => sumN n (fun s1 => sumN n (fun s2 => sumN n (fun s3 =>
        cond (distinct4 v s1 s2 s3 && P4 v s1 s2 s3) ((n - 6) * H.deg2_disj3 v s1 s2 s3) 0))))) ≤
      n * (n * (n * (n * (26 * n * (n - 2))))) := by
    refine Nat.le_trans (natDist_sumN_le n _ _) ?_
    calc sumN n (fun v => natDist _ _)
        ≤ sumN n (fun _ => n * (n * (n * (26 * n * (n - 2))))) := by
          apply sumN_le; intro v hv
          refine Nat.le_trans (natDist_sumN_le n _ _) ?_
          calc sumN n (fun s1 => natDist _ _)
              ≤ sumN n (fun _ => n * (n * (26 * n * (n - 2)))) := by
                apply sumN_le; intro s1 hs1
                refine Nat.le_trans (natDist_sumN_le n _ _) ?_
                calc sumN n (fun s2 => natDist _ _)
                    ≤ sumN n (fun _ => n * (26 * n * (n - 2))) := by
                      apply sumN_le; intro s2 hs2
                      refine Nat.le_trans (natDist_sumN_le n _ _) ?_
                      calc sumN n (fun s3 => natDist _ _)
                          ≤ sumN n (fun _ => 26 * n * (n - 2)) := by
                            apply sumN_le; intro s3 hs3
                            cases (distinct4 v s1 s2 s3 && P4 v s1 s2 s3)
                            · exact Nat.zero_le _
                            · exact H.finite_C1_pointwise_bound F hext hn hv hs1 hs2 hs3
                        _ = n * (26 * n * (n - 2)) := sumN_const n _
                  _ = n * (n * (26 * n * (n - 2))) := sumN_const n _
            _ = n * (n * (n * (26 * n * (n - 2)))) := sumN_const n _
      _ = n * (n * (n * (n * (26 * n * (n - 2))))) := sumN_const n _
  have heq : n * (n * (n * (n * (26 * n * (n - 2))))) =
             26 * (n * (n * (n * (n * (n * (n - 2)))))) := by
    have hb : ∀ a b c : Nat, a * (b * c) = b * (a * c) := fun a b c => by
      rw [← mul_assoc_z, Nat.mul_comm a b, mul_assoc_z]
    rw [mul_assoc_z 26 n (n - 2), hb n 26, hb n 26, hb n 26, hb n 26]
  rw [heq] at hbound; exact hbound

/-- **Theorem (`C2_induced7_decay_bound`, literal `[]`):**
    For EVERY extremal 2-covered `F`-free 3-graph `H` on `[n]` and EVERY concrete
    5-vertex pattern predicate `P5`:
      `natDist (H.C2_pos P5) (H.C2_neg P5) ≤ 10 * (n * (n * (n * (n * (n * (n - 2))))))`. -/
theorem C2_induced7_decay_bound (H : H3 n) (F : Forb3 m) (hext : H.IsExtremalFree F)
    (P5 : Nat → Nat → Nat → Nat → Nat → Bool) :
    natDist (H.C2_pos P5) (H.C2_neg P5) ≤ 10 * (n * (n * (n * (n * (n * (n - 2)))))) := by
  rw [H.C2_double_counting_pos P5, H.C2_double_counting_neg P5]
  have hbound : natDist
      (sumN n (fun u => sumN n (fun v => sumN n (fun x => sumN n (fun y => sumN n (fun z =>
        cond (distinct5 u v x y z && P5 u v x y z) (H.deg2_disj4 v u x y z) 0))))))
      (sumN n (fun u => sumN n (fun v => sumN n (fun x => sumN n (fun y => sumN n (fun z =>
        cond (distinct5 u v x y z && P5 u v x y z) (H.deg2_disj4 u v x y z) 0)))))) ≤
      n * (n * (n * (n * (n * (10 * (n - 2)))))) := by
    refine Nat.le_trans (natDist_sumN_le n _ _) ?_
    calc sumN n (fun u => natDist _ _)
        ≤ sumN n (fun _ => n * (n * (n * (n * (10 * (n - 2)))))) := by
          apply sumN_le; intro u hu
          refine Nat.le_trans (natDist_sumN_le n _ _) ?_
          calc sumN n (fun v => natDist _ _)
              ≤ sumN n (fun _ => n * (n * (n * (10 * (n - 2))))) := by
                apply sumN_le; intro v hv
                refine Nat.le_trans (natDist_sumN_le n _ _) ?_
                calc sumN n (fun x => natDist _ _)
                    ≤ sumN n (fun _ => n * (n * (10 * (n - 2)))) := by
                      apply sumN_le; intro x hx
                      refine Nat.le_trans (natDist_sumN_le n _ _) ?_
                      calc sumN n (fun y => natDist _ _)
                          ≤ sumN n (fun _ => n * (10 * (n - 2))) := by
                            apply sumN_le; intro y hy
                            refine Nat.le_trans (natDist_sumN_le n _ _) ?_
                            calc sumN n (fun z => natDist _ _)
                                ≤ sumN n (fun _ => 10 * (n - 2)) := by
                                  apply sumN_le; intro z hz
                                  cases (distinct5 u v x y z && P5 u v x y z)
                                  · exact Nat.zero_le _
                                  · exact H.finite_C2_pointwise_bound F hext hu hv hx hy hz
                              _ = n * (10 * (n - 2)) := sumN_const n _
                        _ = n * (n * (10 * (n - 2))) := sumN_const n _
                  _ = n * (n * (n * (10 * (n - 2)))) := sumN_const n _
            _ = n * (n * (n * (n * (10 * (n - 2))))) := sumN_const n _
      _ = n * (n * (n * (n * (n * (10 * (n - 2)))))) := sumN_const n _
  have heq : n * (n * (n * (n * (n * (10 * (n - 2)))))) =
             10 * (n * (n * (n * (n * (n * (n - 2)))))) := by
    have hb : ∀ a b c : Nat, a * (b * c) = b * (a * c) := fun a b c => by
      rw [← mul_assoc_z, Nat.mul_comm a b, mul_assoc_z]
    rw [hb n 10, hb n 10, hb n 10, hb n 10, hb n 10]
  rw [heq] at hbound; exact hbound

/-- Sum of nonnegative integer weights across an equation list. -/
def listWeightSum {α : Type} : List (Nat × α) → Nat
  | [] => 0
  | (w, _) :: rest => w + listWeightSum rest

/-- Weighted sum of concrete induced-7 `C1` residuals across any finite list of `(weight, P4)` equations. -/
def C1_weighted_residual (H : H3 n) : List (Nat × (Nat → Nat → Nat → Nat → Bool)) → Nat
  | [] => 0
  | (w, P4) :: rest => w * natDist (H.C1_pos P4) (H.C1_neg P4) + H.C1_weighted_residual rest

/-- Weighted sum of concrete induced-7 `C2` residuals across any finite list of `(weight, P5)` equations. -/
def C2_weighted_residual (H : H3 n) : List (Nat × (Nat → Nat → Nat → Nat → Nat → Bool)) → Nat
  | [] => 0
  | (w, P5) :: rest => w * natDist (H.C2_pos P5) (H.C2_neg P5) + H.C2_weighted_residual rest

/-- **Master Concrete Theorem (`C1_C2_weighted_induced7_decay_bound`, literal `[]`):**
    Unconditional concrete form with zero abstract `f1, f2` hypotheses: for any finite lists
    of concrete `C1` equations `eqs1` and `C2` equations `eqs2`, the concrete induced-7-subgraph
    total `C1 + C2` residual in ANY extremal 2-covered `F`-free 3-graph `H` (`n ≥ 7`) satisfies:
      `C1_weighted_residual H eqs1 + C2_weighted_residual H eqs2 ≤
         (26 * listWeightSum eqs1 + 10 * listWeightSum eqs2) * n^5 * (n - 2)`. -/
theorem C1_C2_weighted_induced7_decay_bound (H : H3 n) (F : Forb3 m) (hext : H.IsExtremalFree F)
    (hn : 7 ≤ n)
    (eqs1 : List (Nat × (Nat → Nat → Nat → Nat → Bool)))
    (eqs2 : List (Nat × (Nat → Nat → Nat → Nat → Nat → Bool))) :
    H.C1_weighted_residual eqs1 + H.C2_weighted_residual eqs2 ≤
    (26 * listWeightSum eqs1 + 10 * listWeightSum eqs2) * (n * (n * (n * (n * (n * (n - 2)))))) := by
  let N6 := n * (n * (n * (n * (n * (n - 2)))))
  have h1 : H.C1_weighted_residual eqs1 ≤ 26 * listWeightSum eqs1 * N6 := by
    induction eqs1 with
    | nil => exact Nat.zero_le _
    | cons hd rest ih =>
      rcases hd with ⟨w, P4⟩
      change w * natDist (H.C1_pos P4) (H.C1_neg P4) + H.C1_weighted_residual rest ≤
             26 * (w + listWeightSum rest) * N6
      have hhd : w * natDist (H.C1_pos P4) (H.C1_neg P4) ≤ 26 * w * N6 := by
        have hstep := Nat.mul_le_mul_left w (H.C1_induced7_decay_bound F hext hn P4)
        rw [← mul_assoc_z w 26 N6, Nat.mul_comm w 26] at hstep
        exact hstep
      have htot := Nat.add_le_add hhd ih
      rw [← add_mul_z, ← Nat.mul_add] at htot
      exact htot
  have h2 : H.C2_weighted_residual eqs2 ≤ 10 * listWeightSum eqs2 * N6 := by
    induction eqs2 with
    | nil => exact Nat.zero_le _
    | cons hd rest ih =>
      rcases hd with ⟨w, P5⟩
      change w * natDist (H.C2_pos P5) (H.C2_neg P5) + H.C2_weighted_residual rest ≤
             10 * (w + listWeightSum rest) * N6
      have hhd : w * natDist (H.C2_pos P5) (H.C2_neg P5) ≤ 10 * w * N6 := by
        have hstep := Nat.mul_le_mul_left w (H.C2_induced7_decay_bound F hext P5)
        rw [← mul_assoc_z w 10 N6, Nat.mul_comm w 10] at hstep
        exact hstep
      have htot := Nat.add_le_add hhd ih
      rw [← add_mul_z, ← Nat.mul_add] at htot
      exact htot
  rw [add_mul_z]
  exact Nat.add_le_add h1 h2

end H3
end ZykovMaster
