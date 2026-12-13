-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Op2HypercubeTuran.Defs
import Op2HypercubeTuran.CertVQ3Q4
import Op2HypercubeTuran.VQ3Coverage
import Op2HypercubeTuran.VQ3LocalBound

/-!
# End-to-End All-`n` Lean 4 Kernel Theorem for Vertex-`Q_3` Turán Density (`π_v(Q_3) ≤ 0.768994`)

Proves with **zero `Mathlib`**, **zero `Classical.choice`**, **zero `native_decide`**, and
**zero `sorry`** that for EVERY dimension `n ≥ 4` and EVERY `Q_3`-free vertex subset
`S : QVertexSubset n` (`IsQ3VertexFree S`):

1. **Exact `Q_4` Flag-SDP all-`n` bound (`vq3_turan_all_n_exact`)**:
   `10^17 * (n - 3) * |S| ≤ 76899342544564473 * (n - 3) * 2^n + 562619860366776420 * 2^n`.
2. **Clean `768994 / 10^6` all-`n` bound (`vq3_turan_all_n_768994`)**:
   `1000000 * n * |S| ≤ 768994 * n * 2^n + 23000000 * 2^n`.
3. **Zero-error large-`n` corollary (`vq3_turan_768994_large_n`)**:
   For all `n ≥ 9792286`, `1000000 * |S| ≤ 768994 * 2^n` (density `≤ 0.768994`).
4. **Asymptotic rational upper bound (`vq3_turan_asymptotic_eps`)**:
   For every rational `p / q > 76899342544564473 / 10^17`, there exists an explicit
   `N_0 ≥ 4` such that `q * |S| ≤ p * 2^n` for all `n ≥ N_0`.
-/

namespace Op2HypercubeTuran.VQ3AllNTheorem

open Op2HypercubeTuran
open Op2HypercubeTuran.CertVQ3Q4
open Op2HypercubeTuran.VQ3Coverage
open Op2HypercubeTuran.VQ3LocalBound

/-! ## Section 1: Finite Sums over `Fin n` and `Q_n = {false, true}^n` -/

private theorem ite_t {p : Prop} [Decidable p] {α : Sort _} {a b : α} (h : p) : (if p then a else b) = a := by
  split; rfl; contradiction

private theorem ite_f {p : Prop} [Decidable p] {α : Sort _} {a b : α} (h : ¬ p) : (if p then a else b) = b := by
  split; contradiction; rfl

def finSum (n : Nat) (f : Fin n → Int) : Int :=
  fsum n (fun i => if h : i < n then f ⟨i, h⟩ else 0)

theorem finSum_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i : Fin n, f i = g i) :
    finSum n f = finSum n g := by
  unfold finSum
  apply fsum_congr; intro i hi
  simp only [hi, ↓reduceDIte, h ⟨i, hi⟩]

theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  unfold finSum
  rw [← fsum_add]
  apply fsum_congr; intro i hi
  simp [hi]

theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  unfold finSum
  rw [fsum_mul_left]
  apply fsum_congr; intro i hi
  simp [hi]

theorem finSum_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  unfold finSum
  rw [fsum_mul_right]
  apply fsum_congr; intro i hi
  simp [hi]

theorem finSum_swap (n m : Nat) (f : Fin n → Fin m → Int) :
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j)) := by
  unfold finSum
  have h1 : fsum n (fun i => if h : i < n then fsum m (fun j => if hj : j < m then f ⟨i, h⟩ ⟨j, hj⟩ else 0) else 0) =
      fsum n (fun i => fsum m (fun j => if h : i < n then (if hj : j < m then f ⟨i, h⟩ ⟨j, hj⟩ else 0) else 0)) := by
    apply fsum_congr; intro i hi; simp [hi]
  have h2 : fsum m (fun j => if hj : j < m then fsum n (fun i => if h : i < n then f ⟨i, h⟩ ⟨j, hj⟩ else 0) else 0) =
      fsum m (fun j => fsum n (fun i => if h : i < n then (if hj : j < m then f ⟨i, h⟩ ⟨j, hj⟩ else 0) else 0)) := by
    apply fsum_congr; intro j hj
    simp only [hj, ↓reduceDIte]
  rw [h1, h2, fsum_swap]

theorem finSum_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i : Fin n, 0 ≤ f i) :
    0 ≤ finSum n f := by
  unfold finSum
  apply fsum_nonneg; intro i hi
  simp only [hi, ↓reduceDIte]; exact h ⟨i, hi⟩

theorem finSum_le (n : Nat) (f g : Fin n → Int) (h : ∀ i : Fin n, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  have hsub : 0 ≤ finSum n (fun i => g i + (- f i)) :=
    finSum_nonneg n _ (fun i => by have := h i; omega)
  rw [finSum_add] at hsub
  have hneg : finSum n (fun i => - f i) = (-1) * finSum n f := by
    rw [← finSum_mul_left]
    apply finSum_congr; intro i; omega
  rw [hneg] at hsub; omega

theorem finSum_const (n : Nat) (c : Int) : finSum n (fun _ => c) = (n : Int) * c := by
  unfold finSum
  have h : fsum n (fun i => if _ : i < n then c else 0) = fsum n (fun _ => c) := by
    apply fsum_congr; intro i hi; simp [hi]
  rw [h]
  clear h
  induction n with
  | zero => simp [fsum]
  | succ k ih =>
    simp only [fsum, ih, Int.natCast_add, Int.natCast_one]
    rw [Int.add_mul, Int.one_mul]

theorem finSum_single (n : Nat) (j : Fin n) (v : Int) :
    finSum n (fun i => if i = j then v else 0) = v := by
  unfold finSum
  have h : fsum n (fun i => if h : i < n then (if (⟨i, h⟩ : Fin n) = j then v else 0) else 0) =
      fsum n (fun i => if i = j.val then v else 0) := by
    apply fsum_congr; intro i hi
    simp only [hi, ↓reduceDIte]
    by_cases hij : i = j.val
    · simp only [hij, ↓reduceIte]
    · have hne : (⟨i, hi⟩ : Fin n) ≠ j := fun h' => hij (congrArg Fin.val h')
      simp only [hij, hne, ↓reduceIte]
  rw [h]
  exact fsum_single n j.val j.isLt v

theorem finSum_eq_fsum (m : Nat) (f : Nat → Int) :
    finSum m (fun i => f i.val) = fsum m f := by
  unfold finSum
  apply fsum_congr; intro i hi
  simp [hi]

theorem finSum_ne_const (n : Nat) (a : Fin n) (c : Int) :
    finSum n (fun b => if b ≠ a then c else 0) = ((n : Int) - 1) * c := by
  have hsplit : finSum n (fun _ => c) =
      finSum n (fun b => if b ≠ a then c else 0) + finSum n (fun b => if b = a then c else 0) := by
    rw [← finSum_add]
    apply finSum_congr; intro b
    by_cases h : b = a <;> simp [h]
  rw [finSum_const, finSum_single] at hsplit
  rw [Int.sub_mul, Int.one_mul]; omega

theorem finSum_ne2_const (n : Nat) (a b : Fin n) (hab : a ≠ b) (c : Int) :
    finSum n (fun x => if x ≠ a ∧ x ≠ b then c else 0) = ((n : Int) - 2) * c := by
  have hsplit : finSum n (fun x => if x ≠ a then c else 0) =
      finSum n (fun x => if x ≠ a ∧ x ≠ b then c else 0) + finSum n (fun x => if x = b then c else 0) := by
    rw [← finSum_add]
    apply finSum_congr; intro x
    by_cases hxb : x = b
    · have hxa : x ≠ a := fun h => hab (h.symm.trans hxb)
      rw [ite_t hxa, ite_f (fun h => h.2 hxb), ite_t hxb, Int.zero_add]
    · by_cases hxa : x = a
      · rw [ite_f (fun h => h hxa), ite_f (fun h => h.1 hxa), ite_f hxb, Int.zero_add]
      · rw [ite_t hxa, ite_t ⟨hxa, hxb⟩, ite_f hxb, Int.add_zero]
  rw [finSum_ne_const, finSum_single] at hsplit
  have e1 : ((n : Int) - 1) * c = (n : Int) * c - c := by rw [Int.sub_mul, Int.one_mul]
  have e2 : ((n : Int) - 2) * c = (n : Int) * c - 2 * c := by rw [Int.sub_mul]
  rw [e1] at hsplit; rw [e2]; omega

theorem finSum_ne3_const (n : Nat) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : Int) :
    finSum n (fun x => if x ≠ a ∧ x ≠ b ∧ x ≠ c then k else 0) = ((n : Int) - 3) * k := by
  have hsplit : finSum n (fun x => if x ≠ a ∧ x ≠ b then k else 0) =
      finSum n (fun x => if x ≠ a ∧ x ≠ b ∧ x ≠ c then k else 0) +
      finSum n (fun x => if x = c then k else 0) := by
    rw [← finSum_add]
    apply finSum_congr; intro x
    by_cases hxc : x = c
    · have hxa : x ≠ a := fun h => hac (h.symm.trans hxc)
      have hxb : x ≠ b := fun h => hbc (h.symm.trans hxc)
      rw [ite_t ⟨hxa, hxb⟩, ite_f (fun h => h.2.2 hxc), ite_t hxc, Int.zero_add]
    · by_cases hxa : x = a
      · rw [ite_f (fun h => h.1 hxa), ite_f (fun h => h.1 hxa), ite_f hxc, Int.zero_add]
      · by_cases hxb : x = b
        · rw [ite_f (fun h => h.2 hxb), ite_f (fun h => h.2.1 hxb), ite_f hxc, Int.zero_add]
        · rw [ite_t ⟨hxa, hxb⟩, ite_t ⟨hxa, hxb, hxc⟩, ite_f hxc, Int.add_zero]
  rw [finSum_ne2_const n a b hab, finSum_single] at hsplit
  have e1 : ((n : Int) - 2) * k = (n : Int) * k - 2 * k := by rw [Int.sub_mul]
  have e2 : ((n : Int) - 3) * k = (n : Int) * k - 3 * k := by rw [Int.sub_mul]
  rw [e1] at hsplit; rw [e2]; omega

def consVert {n : Nat} (b : Bool) (v : CubeVert n) : CubeVert (n + 1) :=
  fun i => match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, hk⟩ => v ⟨k, Nat.lt_of_succ_lt_succ hk⟩

def cubeSum : (n : Nat) → (CubeVert n → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f => cubeSum n (fun v => f (consVert false v)) + cubeSum n (fun v => f (consVert true v))

theorem cubeSum_congr : ∀ (n : Nat) (f g : CubeVert n → Int),
    (∀ v, f v = g v) → cubeSum n f = cubeSum n g
  | 0, _, _, h => h _
  | n + 1, f, g, h => by
    simp only [cubeSum]
    rw [cubeSum_congr n _ _ (fun v => h (consVert false v)),
        cubeSum_congr n _ _ (fun v => h (consVert true v))]

theorem cubeSum_add : ∀ (n : Nat) (f g : CubeVert n → Int),
    cubeSum n (fun v => f v + g v) = cubeSum n f + cubeSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [cubeSum]
    rw [cubeSum_add n, cubeSum_add n]; omega

theorem cubeSum_mul_left : ∀ (n : Nat) (c : Int) (f : CubeVert n → Int),
    cubeSum n (fun v => c * f v) = c * cubeSum n f
  | 0, _, _ => rfl
  | n + 1, c, f => by
    simp only [cubeSum]
    rw [cubeSum_mul_left n, cubeSum_mul_left n, Int.mul_add]

theorem cubeSum_const : ∀ (n : Nat) (c : Int),
    cubeSum n (fun _ => c) = ((2 ^ n : Nat) : Int) * c
  | 0, c => by simp [cubeSum]
  | n + 1, c => by
    simp only [cubeSum, cubeSum_const n c]
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = ((2 ^ n : Nat) : Int) + ((2 ^ n : Nat) : Int) := by
      have hn : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      rw [hn, Int.natCast_add]
    rw [hpow, Int.add_mul]

theorem cubeSum_nonneg : ∀ (n : Nat) (f : CubeVert n → Int),
    (∀ v, 0 ≤ f v) → 0 ≤ cubeSum n f
  | 0, _, h => h _
  | n + 1, f, h => by
    simp only [cubeSum]
    have h0 := cubeSum_nonneg n (fun v => f (consVert false v)) (fun v => h _)
    have h1 := cubeSum_nonneg n (fun v => f (consVert true v)) (fun v => h _)
    omega

theorem cubeSum_le : ∀ (n : Nat) (f g : CubeVert n → Int),
    (∀ v, f v ≤ g v) → cubeSum n f ≤ cubeSum n g
  | 0, _, _, h => h _
  | n + 1, f, g, h => by
    simp only [cubeSum]
    have h0 := cubeSum_le n (fun v => f (consVert false v)) (fun v => g (consVert false v)) (fun v => h _)
    have h1 := cubeSum_le n (fun v => f (consVert true v)) (fun v => g (consVert true v)) (fun v => h _)
    omega

theorem cubeSum_swap_fsum (n m : Nat) (f : CubeVert n → Nat → Int) :
    cubeSum n (fun v => fsum m (fun i => f v i)) =
    fsum m (fun i => cubeSum n (fun v => f v i)) := by
  induction m with
  | zero => simp only [fsum]; rw [cubeSum_const, Int.mul_zero]
  | succ k ih =>
    simp only [fsum]
    rw [cubeSum_add, ih]

theorem cubeSum_swap_fin (n m : Nat) (f : CubeVert n → Fin m → Int) :
    cubeSum n (fun v => finSum m (fun a => f v a)) =
    finSum m (fun a => cubeSum n (fun v => f v a)) := by
  unfold finSum
  rw [cubeSum_swap_fsum]
  apply fsum_congr; intro i hi
  simp only [hi, ↓reduceDIte]

theorem flipCoord_involutive {n : Nat} (v : CubeVert n) (a : Fin n) :
    flipCoord (flipCoord v a) a = v := by
  funext i
  unfold flipCoord
  by_cases h : i = a
  · simp [h]
  · simp [h]

theorem flipCoord_comm {n : Nat} (v : CubeVert n) (a b : Fin n) :
    flipCoord (flipCoord v a) b = flipCoord (flipCoord v b) a := by
  funext i
  unfold flipCoord
  by_cases ha : i = a
  · subst ha
    by_cases hb : i = b
    · subst hb; simp
    · simp [hb]
  · by_cases hb : i = b
    · subst hb; simp [ha]
    · simp [ha, hb]

private theorem flipCoord_consVert_zero {n : Nat} (b : Bool) (v : CubeVert n) :
    flipCoord (consVert b v) ⟨0, Nat.zero_lt_succ n⟩ = consVert (!b) v := by
  funext i
  cases i with
  | mk k hk =>
    cases k with
    | zero => simp [flipCoord, consVert]
    | succ m => simp [flipCoord, consVert]

private theorem flipCoord_consVert_succ {n : Nat} (b : Bool) (v : CubeVert n) (k : Fin n) :
    flipCoord (consVert b v) ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ = consVert b (flipCoord v k) := by
  funext i
  cases i with
  | mk m hm =>
    cases m with
    | zero => simp [flipCoord, consVert]
    | succ r =>
      by_cases hr : r = k.val
      · have heq : (⟨r + 1, hm⟩ : Fin (n + 1)) = ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := Fin.ext (congrArg (· + 1) hr)
        have heq2 : (⟨r, Nat.lt_of_succ_lt_succ hm⟩ : Fin n) = k := Fin.ext hr
        simp [flipCoord, consVert, heq, heq2]
      · have hne1 : (⟨r + 1, hm⟩ : Fin (n + 1)) ≠ ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := fun h => hr (by cases h; rfl)
        have hne2 : (⟨r, Nat.lt_of_succ_lt_succ hm⟩ : Fin n) ≠ k := fun h => hr (congrArg Fin.val h)
        simp [flipCoord, consVert, hne1, hne2]

theorem cubeSum_flipCoord : ∀ (n : Nat) (a : Fin n) (f : CubeVert n → Int),
    cubeSum n (fun v => f (flipCoord v a)) = cubeSum n f
  | 0, a, _ => Fin.elim0 a
  | n + 1, ⟨0, _⟩, f => by
    simp only [cubeSum]
    have h0 : cubeSum n (fun v => f (flipCoord (consVert false v) ⟨0, Nat.zero_lt_succ n⟩)) =
        cubeSum n (fun v => f (consVert true v)) := by
      apply cubeSum_congr; intro v; rw [flipCoord_consVert_zero]; rfl
    have h1 : cubeSum n (fun v => f (flipCoord (consVert true v) ⟨0, Nat.zero_lt_succ n⟩)) =
        cubeSum n (fun v => f (consVert false v)) := by
      apply cubeSum_congr; intro v; rw [flipCoord_consVert_zero]; rfl
    rw [h0, h1, Int.add_comm]
  | n + 1, ⟨k + 1, hk⟩, f => by
    simp only [cubeSum]
    let kFin : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have h0 : cubeSum n (fun v => f (flipCoord (consVert false v) ⟨k + 1, hk⟩)) =
        cubeSum n (fun v => f (consVert false v)) := by
      have hc : cubeSum n (fun v => f (flipCoord (consVert false v) ⟨k + 1, hk⟩)) =
          cubeSum n (fun v => f (consVert false (flipCoord v kFin))) := by
        apply cubeSum_congr; intro v; exact congrArg f (flipCoord_consVert_succ false v kFin)
      rw [hc]; exact cubeSum_flipCoord n kFin (fun v => f (consVert false v))
    have h1 : cubeSum n (fun v => f (flipCoord (consVert true v) ⟨k + 1, hk⟩)) =
        cubeSum n (fun v => f (consVert true v)) := by
      have hc : cubeSum n (fun v => f (flipCoord (consVert true v) ⟨k + 1, hk⟩)) =
          cubeSum n (fun v => f (consVert true (flipCoord v kFin))) := by
        apply cubeSum_congr; intro v; exact congrArg f (flipCoord_consVert_succ true v kFin)
      rw [hc]; exact cubeSum_flipCoord n kFin (fun v => f (consVert true v))
    rw [h0, h1]

/-- Exact vertex count `|S|` of a vertex subset `S ⊆ Q_n`. -/
def QVertexCount {n : Nat} (S : QVertexSubset n) : Int :=
  cubeSum n (fun v => if S.mem v then 1 else 0)

theorem QVertexCount_nonneg {n : Nat} (S : QVertexSubset n) : 0 ≤ QVertexCount S := by
  unfold QVertexCount
  apply cubeSum_nonneg; intro v
  cases S.mem v <;> decide

/-! ## Section 2: Induced `Q_4` Bitmask on `Q_n`, `Q_3`-Freeness & Single-Shot `B_4` Equivariance -/

def distinct4 {n : Nat} (a0 a1 a2 a3 : Fin n) : Prop :=
  a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3

instance {n : Nat} (a0 a1 a2 a3 : Fin n) : Decidable (distinct4 a0 a1 a2 a3) := by
  unfold distinct4; infer_instance

def flipIf {n : Nat} (bit : Nat) (a : Fin n) (v : CubeVert n) : CubeVert n :=
  if (bit &&& 1) == 1 then flipCoord v a else v

def vertQ4 {n : Nat} (v : CubeVert n) (a0 a1 a2 a3 : Fin n) (u : Nat) : CubeVert n :=
  flipIf (u >>> 3) a3 (flipIf (u >>> 2) a2 (flipIf (u >>> 1) a1 (flipIf u a0 v)))

theorem cubeSum_flipIf (n : Nat) (bit : Nat) (a : Fin n) (f : CubeVert n → Int) :
    cubeSum n (fun v => f (flipIf bit a v)) = cubeSum n f := by
  unfold flipIf
  split
  · exact cubeSum_flipCoord n a f
  · rfl

theorem cubeSum_vertQ4 (n : Nat) (a0 a1 a2 a3 : Fin n) (u : Nat) (f : CubeVert n → Int) :
    cubeSum n (fun v => f (vertQ4 v a0 a1 a2 a3 u)) = cubeSum n f := by
  unfold vertQ4
  rw [cubeSum_flipIf n u a0 (fun v => f (flipIf (u >>> 3) a3 (flipIf (u >>> 2) a2 (flipIf (u >>> 1) a1 v)))),
      cubeSum_flipIf n (u >>> 1) a1 (fun v => f (flipIf (u >>> 3) a3 (flipIf (u >>> 2) a2 v))),
      cubeSum_flipIf n (u >>> 2) a2 (fun v => f (flipIf (u >>> 3) a3 v)),
      cubeSum_flipIf n (u >>> 3) a3 f]

theorem flipIf_eval {n : Nat} (bit : Nat) (a : Fin n) (v : CubeVert n) (x : Fin n) :
    flipIf bit a v x = if x = a then (if (bit &&& 1) == 1 then !v x else v x) else v x := by
  unfold flipIf flipCoord
  by_cases hxa : x = a
  · subst hxa
    cases ((bit &&& 1) == 1) <;> simp
  · cases ((bit &&& 1) == 1) <;> simp [hxa]

theorem vertQ4_eval {n : Nat} (v : CubeVert n) (a0 a1 a2 a3 : Fin n) (hd : distinct4 a0 a1 a2 a3)
    (u : Nat) (x : Fin n) :
    vertQ4 v a0 a1 a2 a3 u x =
      if x = a0 then (if ((u >>> 0) &&& 1) == 1 then !v x else v x)
      else if x = a1 then (if ((u >>> 1) &&& 1) == 1 then !v x else v x)
      else if x = a2 then (if ((u >>> 2) &&& 1) == 1 then !v x else v x)
      else if x = a3 then (if ((u >>> 3) &&& 1) == 1 then !v x else v x)
      else v x := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23⟩
  unfold vertQ4
  rw [flipIf_eval, flipIf_eval, flipIf_eval, flipIf_eval]
  by_cases hx0 : x = a0
  · subst hx0; simp [h01, h02, h03]
  · by_cases hx1 : x = a1
    · subst hx1; simp [hx0, h12, h13]
    · by_cases hx2 : x = a2
      · subst hx2; simp [hx0, hx1, h23]
      · by_cases hx3 : x = a3
        · subst hx3; simp [hx0, hx1, hx2]
        · simp [hx0, hx1, hx2, hx3]

/-- Exact 16-bit induced `Q_4` vertex mask of `S ⊆ Q_n` on the oriented 4-cube `(v, a0, a1, a2, a3)`. -/
def inducedQ4Mask {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a0 a1 a2 a3 : Fin n) : Nat :=
  let bit (u : Nat) := if S.mem (vertQ4 v a0 a1 a2 a3 u) then 1 <<< u else 0
  bit 0 ||| bit 1 ||| bit 2 ||| bit 3 |||
  bit 4 ||| bit 5 ||| bit 6 ||| bit 7 |||
  bit 8 ||| bit 9 ||| bit 10 ||| bit 11 |||
  bit 12 ||| bit 13 ||| bit 14 ||| bit 15

theorem inducedQ4Mask_lt_65536 {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a0 a1 a2 a3 : Fin n) :
    inducedQ4Mask S v a0 a1 a2 a3 < 65536 := by
  have hpow : ∀ u : Fin 16, 2 ^ u.val < 2 ^ 16 := by decide +kernel
  have hb : ∀ u : Nat, u < 16 → (if S.mem (vertQ4 v a0 a1 a2 a3 u) then 1 <<< u else 0) < 2 ^ 16 := by
    intro u hu; split
    · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hpow ⟨u, hu⟩
    · decide
  change inducedQ4Mask S v a0 a1 a2 a3 < 2 ^ 16
  unfold inducedQ4Mask
  repeat first | apply Nat.or_lt_two_pow | exact hb _ (by decide)

private theorem bit_eq_if_testBit' (n k : Nat) :
    ((n >>> k) &&& 1) = if n.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (n / 2 ^ k) % 2 with
  | zero => simp
  | succ j =>
    cases j with
    | zero => simp
    | succ _ => omega

theorem bit_inducedQ4Mask {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a0 a1 a2 a3 : Fin n)
    (u : Nat) (hu : u < 16) :
    ((inducedQ4Mask S v a0 a1 a2 a3 >>> u) &&& 1) = if S.mem (vertQ4 v a0 a1 a2 a3 u) then 1 else 0 := by
  have hbit_shift : ∀ (a b : Nat), (((1 <<< a) >>> b) &&& 1) = if a = b then 1 else 0 := by
    intro a b
    rw [bit_eq_if_testBit', Nat.testBit_shiftLeft]
    by_cases hab : a = b
    · subst hab; simp [Nat.testBit]
    · by_cases hle : a ≤ b
      · cases hd : b - a with
        | zero => omega
        | succ k =>
          simp only [hab, ↓reduceIte, hle, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ≤ 2 ^ (k + 1) := by
            have : 1 ≤ k + 1 := by omega
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) this
          have hdiv : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
          rw [hdiv]; rfl
      · simp [hab, hle]
  have hor : ∀ (x y k : Nat), (((x ||| y) >>> k) &&& 1) = (((x >>> k) &&& 1) ||| ((y >>> k) &&& 1)) := by
    intro x y k
    rw [bit_eq_if_testBit', bit_eq_if_testBit', bit_eq_if_testBit', Nat.testBit_or]
    cases x.testBit k <;> cases y.testBit k <;> rfl
  have hterm : ∀ k : Nat,
      (((if S.mem (vertQ4 v a0 a1 a2 a3 k) then 1 <<< k else 0) >>> u) &&& 1) =
      if k = u then (if S.mem (vertQ4 v a0 a1 a2 a3 u) then 1 else 0) else 0 := by
    intro k
    by_cases hku : k = u
    · subst hku; cases S.mem (vertQ4 v a0 a1 a2 a3 k)
      · simp
      · simp only [↓reduceIte]; rw [hbit_shift]; simp
    · cases S.mem (vertQ4 v a0 a1 a2 a3 k)
      · simp [hku]
      · simp only [hku, ↓reduceIte]; rw [hbit_shift]; simp [hku]
  unfold inducedQ4Mask; simp only [hor, hterm]
  match u with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp
  | _ + 16 => omega

private theorem bit_one_imp_mem {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a0 a1 a2 a3 : Fin n)
    (u : Nat) (hu : u < 16) (h : ((inducedQ4Mask S v a0 a1 a2 a3 >>> u) &&& 1) = 1) :
    S.mem (vertQ4 v a0 a1 a2 a3 u) = true := by
  rw [bit_inducedQ4Mask S v a0 a1 a2 a3 u hu] at h
  cases hm : S.mem (vertQ4 v a0 a1 a2 a3 u) with
  | true => rfl
  | false => rw [hm] at h; simp at h

theorem inducedQ4Mask_q3_free {n : Nat} (S : QVertexSubset n) (hFree : IsQ3VertexFree S)
    (v : CubeVert n) (a0 a1 a2 a3 : Fin n) (hd : distinct4 a0 a1 a2 a3) :
    isQ3FreeQ4 (inducedQ4Mask S v a0 a1 a2 a3) = true := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23⟩
  let m := inducedQ4Mask S v a0 a1 a2 a3
  have getB : ∀ (f u : Nat), (m &&& f) = f → u < 16 → ((f >>> u) &&& 1) = 1 →
      S.mem (vertQ4 v a0 a1 a2 a3 u) = true := fun f u hf hu hfu =>
    bit_one_imp_mem S v a0 a1 a2 a3 u hu (facet_contained_imp_bit m f u hf hfu)
  have h5555 : (m &&& 0x5555) ≠ 0x5555 := fun hf => by
    apply hFree v a1 a2 a3 h12 h13 h23
    exact ⟨getB 0x5555 0 hf (by decide) rfl, getB 0x5555 2 hf (by decide) rfl,
           getB 0x5555 4 hf (by decide) rfl, getB 0x5555 6 hf (by decide) rfl,
           getB 0x5555 8 hf (by decide) rfl, getB 0x5555 10 hf (by decide) rfl,
           getB 0x5555 12 hf (by decide) rfl, getB 0x5555 14 hf (by decide) rfl⟩
  have hAAAA : (m &&& 0xAAAA) ≠ 0xAAAA := fun hf => by
    apply hFree (flipCoord v a0) a1 a2 a3 h12 h13 h23
    exact ⟨getB 0xAAAA 1 hf (by decide) rfl, getB 0xAAAA 3 hf (by decide) rfl,
           getB 0xAAAA 5 hf (by decide) rfl, getB 0xAAAA 7 hf (by decide) rfl,
           getB 0xAAAA 9 hf (by decide) rfl, getB 0xAAAA 11 hf (by decide) rfl,
           getB 0xAAAA 13 hf (by decide) rfl, getB 0xAAAA 15 hf (by decide) rfl⟩
  have h3333 : (m &&& 0x3333) ≠ 0x3333 := fun hf => by
    apply hFree v a0 a2 a3 h02 h03 h23
    exact ⟨getB 0x3333 0 hf (by decide) rfl, getB 0x3333 1 hf (by decide) rfl,
           getB 0x3333 4 hf (by decide) rfl, getB 0x3333 5 hf (by decide) rfl,
           getB 0x3333 8 hf (by decide) rfl, getB 0x3333 9 hf (by decide) rfl,
           getB 0x3333 12 hf (by decide) rfl, getB 0x3333 13 hf (by decide) rfl⟩
  have hCCCC : (m &&& 0xCCCC) ≠ 0xCCCC := fun hf => by
    apply hFree (flipCoord v a1) a0 a2 a3 h02 h03 h23
    have e3 : flipCoord (flipCoord v a1) a0 = vertQ4 v a0 a1 a2 a3 3 := flipCoord_comm v a1 a0
    have e7 : flipCoord (flipCoord (flipCoord v a1) a0) a2 = vertQ4 v a0 a1 a2 a3 7 := by
      change flipCoord (flipCoord (flipCoord v a1) a0) a2 = flipCoord (flipCoord (flipCoord v a0) a1) a2
      rw [flipCoord_comm v a1 a0]
    have e11 : flipCoord (flipCoord (flipCoord v a1) a0) a3 = vertQ4 v a0 a1 a2 a3 11 := by
      change flipCoord (flipCoord (flipCoord v a1) a0) a3 = flipCoord (flipCoord (flipCoord v a0) a1) a3
      rw [flipCoord_comm v a1 a0]
    have e15 : flipCoord (flipCoord (flipCoord (flipCoord v a1) a0) a2) a3 = vertQ4 v a0 a1 a2 a3 15 := by
      change flipCoord (flipCoord (flipCoord (flipCoord v a1) a0) a2) a3 =
        flipCoord (flipCoord (flipCoord (flipCoord v a0) a1) a2) a3
      rw [flipCoord_comm v a1 a0]
    refine ⟨getB 0xCCCC 2 hf (by decide) rfl, ?_, getB 0xCCCC 6 hf (by decide) rfl, ?_,
            getB 0xCCCC 10 hf (by decide) rfl, ?_, getB 0xCCCC 14 hf (by decide) rfl, ?_⟩
    · rw [e3]; exact getB 0xCCCC 3 hf (by decide) rfl
    · rw [e7]; exact getB 0xCCCC 7 hf (by decide) rfl
    · rw [e11]; exact getB 0xCCCC 11 hf (by decide) rfl
    · rw [e15]; exact getB 0xCCCC 15 hf (by decide) rfl
  have h0F0F : (m &&& 0x0F0F) ≠ 0x0F0F := fun hf => by
    apply hFree v a0 a1 a3 h01 h03 h13
    exact ⟨getB 0x0F0F 0 hf (by decide) rfl, getB 0x0F0F 1 hf (by decide) rfl,
           getB 0x0F0F 2 hf (by decide) rfl, getB 0x0F0F 3 hf (by decide) rfl,
           getB 0x0F0F 8 hf (by decide) rfl, getB 0x0F0F 9 hf (by decide) rfl,
           getB 0x0F0F 10 hf (by decide) rfl, getB 0x0F0F 11 hf (by decide) rfl⟩
  have hF0F0 : (m &&& 0xF0F0) ≠ 0xF0F0 := fun hf => by
    apply hFree (flipCoord v a2) a0 a1 a3 h01 h03 h13
    have e5 : flipCoord (flipCoord v a2) a0 = vertQ4 v a0 a1 a2 a3 5 := flipCoord_comm v a2 a0
    have e6 : flipCoord (flipCoord v a2) a1 = vertQ4 v a0 a1 a2 a3 6 := flipCoord_comm v a2 a1
    have e7 : flipCoord (flipCoord (flipCoord v a2) a0) a1 = vertQ4 v a0 a1 a2 a3 7 := by
      change flipCoord (flipCoord (flipCoord v a2) a0) a1 = flipCoord (flipCoord (flipCoord v a0) a1) a2
      rw [flipCoord_comm v a2 a0, flipCoord_comm (flipCoord v a0) a2 a1]
    have e13 : flipCoord (flipCoord (flipCoord v a2) a0) a3 = vertQ4 v a0 a1 a2 a3 13 := by
      change flipCoord (flipCoord (flipCoord v a2) a0) a3 = flipCoord (flipCoord (flipCoord v a0) a2) a3
      rw [flipCoord_comm v a2 a0]
    have e14 : flipCoord (flipCoord (flipCoord v a2) a1) a3 = vertQ4 v a0 a1 a2 a3 14 := by
      change flipCoord (flipCoord (flipCoord v a2) a1) a3 = flipCoord (flipCoord (flipCoord v a1) a2) a3
      rw [flipCoord_comm v a2 a1]
    have e15 : flipCoord (flipCoord (flipCoord (flipCoord v a2) a0) a1) a3 = vertQ4 v a0 a1 a2 a3 15 := by
      change flipCoord (flipCoord (flipCoord (flipCoord v a2) a0) a1) a3 =
        flipCoord (flipCoord (flipCoord (flipCoord v a0) a1) a2) a3
      rw [flipCoord_comm v a2 a0, flipCoord_comm (flipCoord v a0) a2 a1]
    refine ⟨getB 0xF0F0 4 hf (by decide) rfl, ?_, ?_, ?_,
            getB 0xF0F0 12 hf (by decide) rfl, ?_, ?_, ?_⟩
    · rw [e5]; exact getB 0xF0F0 5 hf (by decide) rfl
    · rw [e6]; exact getB 0xF0F0 6 hf (by decide) rfl
    · rw [e7]; exact getB 0xF0F0 7 hf (by decide) rfl
    · rw [e13]; exact getB 0xF0F0 13 hf (by decide) rfl
    · rw [e14]; exact getB 0xF0F0 14 hf (by decide) rfl
    · rw [e15]; exact getB 0xF0F0 15 hf (by decide) rfl
  have h00FF : (m &&& 0x00FF) ≠ 0x00FF := fun hf => by
    apply hFree v a0 a1 a2 h01 h02 h12
    exact ⟨getB 0x00FF 0 hf (by decide) rfl, getB 0x00FF 1 hf (by decide) rfl,
           getB 0x00FF 2 hf (by decide) rfl, getB 0x00FF 3 hf (by decide) rfl,
           getB 0x00FF 4 hf (by decide) rfl, getB 0x00FF 5 hf (by decide) rfl,
           getB 0x00FF 6 hf (by decide) rfl, getB 0x00FF 7 hf (by decide) rfl⟩
  have hFF00 : (m &&& 0xFF00) ≠ 0xFF00 := fun hf => by
    apply hFree (flipCoord v a3) a0 a1 a2 h01 h02 h12
    have e9 : flipCoord (flipCoord v a3) a0 = vertQ4 v a0 a1 a2 a3 9 := flipCoord_comm v a3 a0
    have e10 : flipCoord (flipCoord v a3) a1 = vertQ4 v a0 a1 a2 a3 10 := flipCoord_comm v a3 a1
    have e11 : flipCoord (flipCoord (flipCoord v a3) a0) a1 = vertQ4 v a0 a1 a2 a3 11 := by
      change flipCoord (flipCoord (flipCoord v a3) a0) a1 = flipCoord (flipCoord (flipCoord v a0) a1) a3
      rw [flipCoord_comm v a3 a0, flipCoord_comm (flipCoord v a0) a3 a1]
    have e12 : flipCoord (flipCoord v a3) a2 = vertQ4 v a0 a1 a2 a3 12 := flipCoord_comm v a3 a2
    have e13 : flipCoord (flipCoord (flipCoord v a3) a0) a2 = vertQ4 v a0 a1 a2 a3 13 := by
      change flipCoord (flipCoord (flipCoord v a3) a0) a2 = flipCoord (flipCoord (flipCoord v a0) a2) a3
      rw [flipCoord_comm v a3 a0, flipCoord_comm (flipCoord v a0) a3 a2]
    have e14 : flipCoord (flipCoord (flipCoord v a3) a1) a2 = vertQ4 v a0 a1 a2 a3 14 := by
      change flipCoord (flipCoord (flipCoord v a3) a1) a2 = flipCoord (flipCoord (flipCoord v a1) a2) a3
      rw [flipCoord_comm v a3 a1, flipCoord_comm (flipCoord v a1) a3 a2]
    have e15 : flipCoord (flipCoord (flipCoord (flipCoord v a3) a0) a1) a2 = vertQ4 v a0 a1 a2 a3 15 := by
      change flipCoord (flipCoord (flipCoord (flipCoord v a3) a0) a1) a2 =
        flipCoord (flipCoord (flipCoord (flipCoord v a0) a1) a2) a3
      rw [flipCoord_comm v a3 a0, flipCoord_comm (flipCoord v a0) a3 a1,
          flipCoord_comm (flipCoord (flipCoord v a0) a1) a3 a2]
    refine ⟨getB 0xFF00 8 hf (by decide) rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e9]; exact getB 0xFF00 9 hf (by decide) rfl
    · rw [e10]; exact getB 0xFF00 10 hf (by decide) rfl
    · rw [e11]; exact getB 0xFF00 11 hf (by decide) rfl
    · rw [e12]; exact getB 0xFF00 12 hf (by decide) rfl
    · rw [e13]; exact getB 0xFF00 13 hf (by decide) rfl
    · rw [e14]; exact getB 0xFF00 14 hf (by decide) rfl
    · rw [e15]; exact getB 0xFF00 15 hf (by decide) rfl
  simp only [isQ3FreeQ4, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨h5555, hAAAA⟩, h3333⟩, hCCCC⟩, h0F0F⟩, hF0F0⟩, h00FF⟩, hFF00⟩

def pickAxis {n : Nat} (a0 a1 a2 a3 : Fin n) (k : Nat) : Fin n :=
  match k with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

theorem distinct4_s4Perm {n : Nat} (a0 a1 a2 a3 : Fin n) (hd : distinct4 a0 a1 a2 a3) (p : Fin 24) :
    distinct4 (pickAxis a0 a1 a2 a3 (s4Perm p.val).1) (pickAxis a0 a1 a2 a3 (s4Perm p.val).2.1)
              (pickAxis a0 a1 a2 a3 (s4Perm p.val).2.2.1) (pickAxis a0 a1 a2 a3 (s4Perm p.val).2.2.2) := by
  have hp : ∀ q : Fin 24,
      (s4Perm q.val).1 < 4 ∧ (s4Perm q.val).2.1 < 4 ∧ (s4Perm q.val).2.2.1 < 4 ∧ (s4Perm q.val).2.2.2 < 4 ∧
      (s4Perm q.val).1 ≠ (s4Perm q.val).2.1 ∧ (s4Perm q.val).1 ≠ (s4Perm q.val).2.2.1 ∧
      (s4Perm q.val).1 ≠ (s4Perm q.val).2.2.2 ∧ (s4Perm q.val).2.1 ≠ (s4Perm q.val).2.2.1 ∧
      (s4Perm q.val).2.1 ≠ (s4Perm q.val).2.2.2 ∧ (s4Perm q.val).2.2.1 ≠ (s4Perm q.val).2.2.2 := by decide +kernel
  have hpick_ne : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j →
      pickAxis a0 a1 a2 a3 i ≠ pickAxis a0 a1 a2 a3 j := by
    intro i j hi hj hij
    rcases hd with ⟨h01, h02, h03, h12, h13, h23⟩
    match i, j with
    | 0, 1 => exact h01 | 0, 2 => exact h02 | 0, 3 => exact h03
    | 1, 0 => exact h01.symm | 1, 2 => exact h12 | 1, 3 => exact h13
    | 2, 0 => exact h02.symm | 2, 1 => exact h12.symm | 2, 3 => exact h23
    | 3, 0 => exact h03.symm | 3, 1 => exact h13.symm | 3, 2 => exact h23.symm
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hij
    | _ + 4, _ => omega
    | _, _ + 4 => omega
  have h := hp p
  exact ⟨hpick_ne _ _ h.1 h.2.1 h.2.2.2.2.1,
         hpick_ne _ _ h.1 h.2.2.1 h.2.2.2.2.2.1,
         hpick_ne _ _ h.1 h.2.2.2.1 h.2.2.2.2.2.2.1,
         hpick_ne _ _ h.2.1 h.2.2.1 h.2.2.2.2.2.2.2.1,
         hpick_ne _ _ h.2.1 h.2.2.2.1 h.2.2.2.2.2.2.2.2.1,
         hpick_ne _ _ h.2.2.1 h.2.2.2.1 h.2.2.2.2.2.2.2.2.2⟩

/-- Single-shot geometric `B_4` equivariance on `Q_n` for ALL `g < 384`! -/
theorem b4ActMask_inducedQ4Mask {n : Nat} (S : QVertexSubset n)
    (v : CubeVert n) (a0 a1 a2 a3 : Fin n) (hd : distinct4 a0 a1 a2 a3)
    (g : Nat) (hg : g < 384) :
    b4ActMask g (inducedQ4Mask S v a0 a1 a2 a3) =
      inducedQ4Mask S
        (vertQ4 v (pickAxis a0 a1 a2 a3 (s4Perm (g % 24)).1)
                  (pickAxis a0 a1 a2 a3 (s4Perm (g % 24)).2.1)
                  (pickAxis a0 a1 a2 a3 (s4Perm (g % 24)).2.2.1)
                  (pickAxis a0 a1 a2 a3 (s4Perm (g % 24)).2.2.2) (g / 24))
        (pickAxis a0 a1 a2 a3 (s4Perm (g % 24)).1)
        (pickAxis a0 a1 a2 a3 (s4Perm (g % 24)).2.1)
        (pickAxis a0 a1 a2 a3 (s4Perm (g % 24)).2.2.1)
        (pickAxis a0 a1 a2 a3 (s4Perm (g % 24)).2.2.2) := by
  let p := g % 24
  let fl := g / 24
  let p0 := (s4Perm p).1
  let p1 := (s4Perm p).2.1
  let p2 := (s4Perm p).2.2.1
  let p3 := (s4Perm p).2.2.2
  let b0 := pickAxis a0 a1 a2 a3 p0
  let b1 := pickAxis a0 a1 a2 a3 p1
  let b2 := pickAxis a0 a1 a2 a3 p2
  let b3 := pickAxis a0 a1 a2 a3 p3
  have hd' : distinct4 b0 b1 b2 b3 := distinct4_s4Perm a0 a1 a2 a3 hd ⟨p, Nat.mod_lt _ (by decide)⟩
  apply eq_of_bits16 _ _ (b4ActMask_lt g _ hg) (inducedQ4Mask_lt_65536 S _ b0 b1 b2 b3)
  intro k hk
  let u := b4ActVert (b4Inv g) k
  have hu : u < 16 := b4ActVert_lt16 (b4Inv g) k (b4Inv_lt g hg) hk
  have hku : b4ActVert g u = k := b4ActVert_right_inv g k hg hk
  rw [← hku, bit_b4ActMask g _ hg u hu, bit_inducedQ4Mask S v a0 a1 a2 a3 u hu,
      hku, bit_inducedQ4Mask S (vertQ4 v b0 b1 b2 b3 fl) b0 b1 b2 b3 k hk]
  suffices hveq : vertQ4 v a0 a1 a2 a3 u = vertQ4 (vertQ4 v b0 b1 b2 b3 fl) b0 b1 b2 b3 k by
    rw [hveq]
  have hbit_rel : ∀ (g' : Fin 384) (u' : Fin 16),
      let w := b4ActVert g'.val u'.val
      let fl' := g'.val / 24
      ((((w >>> 0) &&& 1) == 1) != (((fl' >>> 0) &&& 1) == 1)) = (((u'.val >>> (s4Perm (g'.val % 24)).1) &&& 1) == 1) ∧
      ((((w >>> 1) &&& 1) == 1) != (((fl' >>> 1) &&& 1) == 1)) = (((u'.val >>> (s4Perm (g'.val % 24)).2.1) &&& 1) == 1) ∧
      ((((w >>> 2) &&& 1) == 1) != (((fl' >>> 2) &&& 1) == 1)) = (((u'.val >>> (s4Perm (g'.val % 24)).2.2.1) &&& 1) == 1) ∧
      ((((w >>> 3) &&& 1) == 1) != (((fl' >>> 3) &&& 1) == 1)) = (((u'.val >>> (s4Perm (g'.val % 24)).2.2.2) &&& 1) == 1) := by
    decide +kernel
  have hbr := hbit_rel ⟨g, hg⟩ ⟨u, hu⟩
  dsimp only at hbr
  rw [hku] at hbr
  have hp_surj : ∀ (q : Fin 24) (j : Fin 4),
      j.val = (s4Perm q.val).1 ∨ j.val = (s4Perm q.val).2.1 ∨
      j.val = (s4Perm q.val).2.2.1 ∨ j.val = (s4Perm q.val).2.2.2 := by decide +kernel
  have hflip2 : ∀ (b c1 c2 : Bool),
      (if c1 = true then !(if c2 = true then !b else b) else (if c2 = true then !b else b)) =
      (if (c1 != c2) = true then !b else b) := by
    intro b c1 c2; cases b <;> cases c1 <;> cases c2 <;> rfl
  funext x
  rw [vertQ4_eval v a0 a1 a2 a3 hd u x,
      vertQ4_eval (vertQ4 v b0 b1 b2 b3 fl) b0 b1 b2 b3 hd' k x,
      vertQ4_eval v b0 b1 b2 b3 hd' fl x]
  have hpick_eval : ∀ r : Nat, r < 4 →
      (if pickAxis a0 a1 a2 a3 r = a0 then (if ((u >>> 0) &&& 1) == 1 then !v (pickAxis a0 a1 a2 a3 r) else v (pickAxis a0 a1 a2 a3 r))
       else if pickAxis a0 a1 a2 a3 r = a1 then (if ((u >>> 1) &&& 1) == 1 then !v (pickAxis a0 a1 a2 a3 r) else v (pickAxis a0 a1 a2 a3 r))
       else if pickAxis a0 a1 a2 a3 r = a2 then (if ((u >>> 2) &&& 1) == 1 then !v (pickAxis a0 a1 a2 a3 r) else v (pickAxis a0 a1 a2 a3 r))
       else if pickAxis a0 a1 a2 a3 r = a3 then (if ((u >>> 3) &&& 1) == 1 then !v (pickAxis a0 a1 a2 a3 r) else v (pickAxis a0 a1 a2 a3 r))
       else v (pickAxis a0 a1 a2 a3 r)) =
      if ((u >>> r) &&& 1) == 1 then !v (pickAxis a0 a1 a2 a3 r) else v (pickAxis a0 a1 a2 a3 r) := by
    intro r hr
    rcases hd with ⟨h01, h02, h03, h12, h13, h23⟩
    match r with
    | 0 => simp [pickAxis]
    | 1 => simp [pickAxis, h01.symm]
    | 2 => simp [pickAxis, h02.symm, h12.symm]
    | 3 => simp [pickAxis, h03.symm, h13.symm, h23.symm]
    | _ + 4 => omega
  have hp_lt : p0 < 4 ∧ p1 < 4 ∧ p2 < 4 ∧ p3 < 4 := by
    have hlt : ∀ q : Fin 24, (s4Perm q.val).1 < 4 ∧ (s4Perm q.val).2.1 < 4 ∧
        (s4Perm q.val).2.2.1 < 4 ∧ (s4Perm q.val).2.2.2 < 4 := by decide +kernel
    exact hlt ⟨p, Nat.mod_lt _ (by decide)⟩
  by_cases hx0 : x = b0
  · subst hx0; simp only [↓reduceIte, hflip2]; rw [hbr.1]; exact hpick_eval p0 hp_lt.1
  · by_cases hx1 : x = b1
    · subst hx1; simp only [hx0, ↓reduceIte, hflip2]; rw [hbr.2.1]; exact hpick_eval p1 hp_lt.2.1
    · by_cases hx2 : x = b2
      · subst hx2; simp only [hx0, hx1, ↓reduceIte, hflip2]; rw [hbr.2.2.1]; exact hpick_eval p2 hp_lt.2.2.1
      · by_cases hx3 : x = b3
        · subst hx3; simp only [hx0, hx1, hx2, ↓reduceIte, hflip2]; rw [hbr.2.2.2]; exact hpick_eval p3 hp_lt.2.2.2
        · simp only [hx0, hx1, hx2, hx3, ↓reduceIte]
          have hna : ∀ j : Fin 4, x ≠ pickAxis a0 a1 a2 a3 j.val := by
            intro j
            rcases hp_surj ⟨p, Nat.mod_lt _ (by decide)⟩ j with h | h | h | h <;> rw [h]
            · exact hx0
            · exact hx1
            · exact hx2
            · exact hx3
          have hn0 : x ≠ a0 := by simpa [pickAxis] using hna ⟨0, by decide⟩
          have hn1 : x ≠ a1 := by simpa [pickAxis] using hna ⟨1, by decide⟩
          have hn2 : x ≠ a2 := by simpa [pickAxis] using hna ⟨2, by decide⟩
          have hn3 : x ≠ a3 := by simpa [pickAxis] using hna ⟨3, by decide⟩
          simp [hn0, hn1, hn2, hn3]

/-! ## Section 3: Oriented `Q_4` Sum, Double Counting, and `B_4` Invariance on `Q_n` -/

def sumOrientedQ4 (n : Nat) (F : CubeVert n → Fin n → Fin n → Fin n → Fin n → Int) : Int :=
  cubeSum n (fun v => finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
    if distinct4 a0 a1 a2 a3 then F v a0 a1 a2 a3 else 0)))))

theorem sumOrientedQ4_congr (n : Nat) (F G : CubeVert n → Fin n → Fin n → Fin n → Fin n → Int)
    (h : ∀ v a0 a1 a2 a3, distinct4 a0 a1 a2 a3 → F v a0 a1 a2 a3 = G v a0 a1 a2 a3) :
    sumOrientedQ4 n F = sumOrientedQ4 n G := by
  unfold sumOrientedQ4
  apply cubeSum_congr; intro v
  apply finSum_congr; intro a0
  apply finSum_congr; intro a1
  apply finSum_congr; intro a2
  apply finSum_congr; intro a3
  by_cases hd : distinct4 a0 a1 a2 a3 <;> simp [hd, h]

theorem sumOrientedQ4_add (n : Nat) (F G : CubeVert n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumOrientedQ4 n (fun v a0 a1 a2 a3 => F v a0 a1 a2 a3 + G v a0 a1 a2 a3) =
    sumOrientedQ4 n F + sumOrientedQ4 n G := by
  unfold sumOrientedQ4
  rw [← cubeSum_add]; apply cubeSum_congr; intro v
  rw [← finSum_add]; apply finSum_congr; intro a0
  rw [← finSum_add]; apply finSum_congr; intro a1
  rw [← finSum_add]; apply finSum_congr; intro a2
  rw [← finSum_add]; apply finSum_congr; intro a3
  by_cases hd : distinct4 a0 a1 a2 a3 <;> simp [hd]

theorem sumOrientedQ4_mul_right (n : Nat) (F : CubeVert n → Fin n → Fin n → Fin n → Fin n → Int) (c : Int) :
    sumOrientedQ4 n (fun v a0 a1 a2 a3 => F v a0 a1 a2 a3 * c) =
    sumOrientedQ4 n F * c := by
  unfold sumOrientedQ4
  have hc : ∀ (x : CubeVert n → Int), cubeSum n (fun v => x v * c) = cubeSum n x * c := by
    intro x; rw [Int.mul_comm, ← cubeSum_mul_left]
    apply cubeSum_congr; intro v; rw [Int.mul_comm]
  rw [← hc]; apply cubeSum_congr; intro v
  rw [← finSum_mul_right]; apply finSum_congr; intro a0
  rw [← finSum_mul_right]; apply finSum_congr; intro a1
  rw [← finSum_mul_right]; apply finSum_congr; intro a2
  rw [← finSum_mul_right]; apply finSum_congr; intro a3
  by_cases hd : distinct4 a0 a1 a2 a3 <;> simp [hd]

theorem sumOrientedQ4_le (n : Nat) (F G : CubeVert n → Fin n → Fin n → Fin n → Fin n → Int)
    (h : ∀ v a0 a1 a2 a3, distinct4 a0 a1 a2 a3 → F v a0 a1 a2 a3 ≤ G v a0 a1 a2 a3) :
    sumOrientedQ4 n F ≤ sumOrientedQ4 n G := by
  unfold sumOrientedQ4
  apply cubeSum_le; intro v
  apply finSum_le; intro a0
  apply finSum_le; intro a1
  apply finSum_le; intro a2
  apply finSum_le; intro a3
  by_cases hd : distinct4 a0 a1 a2 a3
  · simp only [hd, ↓reduceIte]; exact h v a0 a1 a2 a3 hd
  · simp only [hd, ↓reduceIte]; exact Int.le_refl 0

theorem finSum4_distinct_const (n : Nat) (c : Int) :
    finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
      if distinct4 a0 a1 a2 a3 then c else 0)))) =
    (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * c := by
  have h3 : ∀ a0 a1 a2 : Fin n,
      finSum n (fun a3 => if distinct4 a0 a1 a2 a3 then c else 0) =
      if a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 then ((n : Int) - 3) * c else 0 := by
    intro a0 a1 a2
    by_cases h12 : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2
    · rw [ite_t h12]
      have hcongr : finSum n (fun a3 => if distinct4 a0 a1 a2 a3 then c else 0) =
          finSum n (fun a3 => if a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2 then c else 0) := by
        apply finSum_congr; intro a3
        unfold distinct4
        by_cases e0 : a3 = a0 <;> by_cases e1 : a3 = a1 <;> by_cases e2 : a3 = a2
        all_goals try (subst e0; simp [h12])
        all_goals try (subst e1; simp [h12])
        all_goals try (subst e2; simp [h12])
        have h0' : a0 ≠ a3 := fun h => e0 h.symm
        have h1' : a1 ≠ a3 := fun h => e1 h.symm
        have h2' : a2 ≠ a3 := fun h => e2 h.symm
        simp [h12, h0', h1', h2', e0, e1, e2]
      rw [hcongr, finSum_ne3_const n a0 a1 a2 h12.1 h12.2.1 h12.2.2 c]
    · rw [ite_f h12]
      have hz : finSum n (fun a3 => if distinct4 a0 a1 a2 a3 then c else 0) = finSum n (fun _ => 0) := by
        apply finSum_congr; intro a3
        have hnd : ¬ distinct4 a0 a1 a2 a3 := fun hd => h12 ⟨hd.1, hd.2.1, hd.2.2.2.1⟩
        rw [ite_f hnd]
      rw [hz, finSum_const, Int.mul_zero]
  have h2 : ∀ a0 a1 : Fin n,
      finSum n (fun a2 => if a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 then ((n : Int) - 3) * c else 0) =
      if a0 ≠ a1 then ((n : Int) - 2) * (((n : Int) - 3) * c) else 0 := by
    intro a0 a1
    by_cases h01 : a0 ≠ a1
    · rw [ite_t h01]
      have hcongr : finSum n (fun a2 => if a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 then ((n : Int) - 3) * c else 0) =
          finSum n (fun a2 => if a2 ≠ a0 ∧ a2 ≠ a1 then ((n : Int) - 3) * c else 0) := by
        apply finSum_congr; intro a2
        by_cases e0 : a2 = a0
        · subst e0; simp
        · by_cases e1 : a2 = a1
          · subst e1; simp
          · have h0' : a0 ≠ a2 := fun h => e0 h.symm
            have h1' : a1 ≠ a2 := fun h => e1 h.symm
            simp [h01, h0', h1', e0, e1]
      rw [hcongr, finSum_ne2_const n a0 a1 h01]
    · have hz : finSum n (fun a2 => if a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 then ((n : Int) - 3) * c else 0) =
          finSum n (fun _ => 0) := by
        apply finSum_congr; intro a2; simp [h01]
      rw [hz, finSum_const, Int.mul_zero]; simp [h01]
  have h1 : ∀ a0 : Fin n,
      finSum n (fun a1 => if a0 ≠ a1 then ((n : Int) - 2) * (((n : Int) - 3) * c) else 0) =
      ((n : Int) - 1) * (((n : Int) - 2) * (((n : Int) - 3) * c)) := by
    intro a0
    have hcongr : finSum n (fun a1 => if a0 ≠ a1 then ((n : Int) - 2) * (((n : Int) - 3) * c) else 0) =
        finSum n (fun a1 => if a1 ≠ a0 then ((n : Int) - 2) * (((n : Int) - 3) * c) else 0) := by
      apply finSum_congr; intro a1
      by_cases e : a1 = a0
      · subst e; simp
      · have e' : a0 ≠ a1 := fun h => e h.symm; simp [e, e']
    rw [hcongr, finSum_ne_const n a0]
  rw [finSum_congr n _ _ (fun a0 => by
        rw [finSum_congr n _ _ (fun a1 => by
              rw [finSum_congr n _ _ (h3 a0 a1), h2 a0 a1]), h1 a0]),
      finSum_const]
  ac_rfl

theorem sumOrientedQ4_const (n : Nat) (c : Int) :
    sumOrientedQ4 n (fun _ _ _ _ _ => c) =
    ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * c := by
  unfold sumOrientedQ4
  rw [cubeSum_congr n _ (fun _ => (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * c)
        (fun _ => finSum4_distinct_const n c), cubeSum_const]
  ac_rfl

theorem sumOrientedQ4_swap_fsum (n m : Nat)
    (F : CubeVert n → Fin n → Fin n → Fin n → Fin n → Nat → Int) :
    sumOrientedQ4 n (fun v a0 a1 a2 a3 => fsum m (fun g => F v a0 a1 a2 a3 g)) =
    fsum m (fun g => sumOrientedQ4 n (fun v a0 a1 a2 a3 => F v a0 a1 a2 a3 g)) := by
  induction m with
  | zero =>
    simp only [fsum]
    rw [sumOrientedQ4_const, Int.mul_zero]
  | succ k ih =>
    simp only [fsum]
    rw [sumOrientedQ4_add, ih]

theorem sumOrientedQ4_popcount16 {n : Nat} (S : QVertexSubset n) :
    sumOrientedQ4 n (fun v a0 a1 a2 a3 => (popcount16 (inducedQ4Mask S v a0 a1 a2 a3) : Int)) =
    16 * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * QVertexCount S := by
  have hpop : ∀ v a0 a1 a2 a3,
      (popcount16 (inducedQ4Mask S v a0 a1 a2 a3) : Int) =
      fsum 16 (fun u => if S.mem (vertQ4 v a0 a1 a2 a3 u) then 1 else 0) := by
    intro v a0 a1 a2 a3
    rw [popcount16_eq_fsum]
    apply fsum_congr; intro u hu
    rw [bit_inducedQ4Mask S v a0 a1 a2 a3 u hu]
    cases S.mem (vertQ4 v a0 a1 a2 a3 u) <;> rfl
  rw [sumOrientedQ4_congr n _ _ (fun v a0 a1 a2 a3 _ => hpop v a0 a1 a2 a3), sumOrientedQ4_swap_fsum]
  have hsingle : ∀ u : Nat,
      sumOrientedQ4 n (fun v a0 a1 a2 a3 => if S.mem (vertQ4 v a0 a1 a2 a3 u) then 1 else 0) =
      (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * QVertexCount S := by
    intro u
    unfold sumOrientedQ4
    rw [cubeSum_swap_fin]
    have hs1 : ∀ a0, cubeSum n (fun v => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
        if distinct4 a0 a1 a2 a3 then (if S.mem (vertQ4 v a0 a1 a2 a3 u) then 1 else 0) else 0)))) =
        finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
        if distinct4 a0 a1 a2 a3 then QVertexCount S else 0))) := by
      intro a0
      rw [cubeSum_swap_fin]; apply finSum_congr; intro a1
      rw [cubeSum_swap_fin]; apply finSum_congr; intro a2
      rw [cubeSum_swap_fin]; apply finSum_congr; intro a3
      by_cases hd : distinct4 a0 a1 a2 a3
      · simp only [hd, ↓reduceIte]
        exact cubeSum_vertQ4 n a0 a1 a2 a3 u (fun v => if S.mem v then 1 else 0)
      · simp only [hd, ↓reduceIte]; rw [cubeSum_const, Int.mul_zero]
    rw [finSum_congr n _ _ hs1, finSum4_distinct_const]
  rw [fsum_congr 16 _ (fun _ => (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * QVertexCount S)
        (fun u _ => hsingle u)]
  have h16 : ∀ x : Int, fsum 16 (fun _ => x) = 16 * x := by
    intro x; simp only [fsum]; omega
  rw [h16]; ac_rfl

private theorem finSum4_swap01 {n : Nat} (G : Fin n → Fin n → Fin n → Fin n → Int) :
    finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a1 a0 a2 a3)))) =
    finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a0 a1 a2 a3)))) :=
  finSum_swap n n _

private theorem finSum4_swap12 {n : Nat} (G : Fin n → Fin n → Fin n → Fin n → Int) :
    finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a0 a2 a1 a3)))) =
    finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a0 a1 a2 a3)))) := by
  apply finSum_congr; intro a0; exact finSum_swap n n _

private theorem finSum4_swap23 {n : Nat} (G : Fin n → Fin n → Fin n → Fin n → Int) :
    finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a0 a1 a3 a2)))) =
    finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a0 a1 a2 a3)))) := by
  apply finSum_congr; intro a0; apply finSum_congr; intro a1; exact finSum_swap n n _

private theorem finSum4_s4Perm {n : Nat} (G : Fin n → Fin n → Fin n → Fin n → Int) (p : Fin 24) :
    finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
      G (pickAxis a0 a1 a2 a3 (s4Perm p.val).1) (pickAxis a0 a1 a2 a3 (s4Perm p.val).2.1)
        (pickAxis a0 a1 a2 a3 (s4Perm p.val).2.2.1) (pickAxis a0 a1 a2 a3 (s4Perm p.val).2.2.2))))) =
    finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a0 a1 a2 a3)))) := by
  rcases p with ⟨pv, hpv⟩
  match pv with
  | 0  => rfl
  | 1  => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a0 a1 a3 a2)))) = _; exact finSum4_swap23 G
  | 2  => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a0 a2 a1 a3)))) = _; exact finSum4_swap12 G
  | 3  => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a0 a2 a3 a1)))) = _; rw [finSum4_swap12 (fun a0 a1 a2 a3 => G a0 a1 a3 a2)]; exact finSum4_swap23 G
  | 4  => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a0 a3 a1 a2)))) = _; rw [finSum4_swap23 (fun a0 a1 a2 a3 => G a0 a2 a1 a3)]; exact finSum4_swap12 G
  | 5  => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a0 a3 a2 a1)))) = _; rw [finSum4_swap12 (fun a0 a1 a2 a3 => G a0 a3 a1 a2), finSum4_swap23 (fun a0 a1 a2 a3 => G a0 a2 a1 a3)]; exact finSum4_swap12 G
  | 6  => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a1 a0 a2 a3)))) = _; exact finSum4_swap01 G
  | 7  => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a1 a0 a3 a2)))) = _; rw [finSum4_swap23 (fun a0 a1 a2 a3 => G a1 a0 a2 a3)]; exact finSum4_swap01 G
  | 8  => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a1 a2 a0 a3)))) = _; rw [finSum4_swap01 (fun a0 a1 a2 a3 => G a0 a2 a1 a3)]; exact finSum4_swap12 G
  | 9  => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a1 a2 a3 a0)))) = _; rw [finSum4_swap01 (fun a0 a1 a2 a3 => G a0 a2 a3 a1), finSum4_swap12 (fun a0 a1 a2 a3 => G a0 a1 a3 a2)]; exact finSum4_swap23 G
  | 10 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a1 a3 a0 a2)))) = _; rw [finSum4_swap23 (fun a0 a1 a2 a3 => G a1 a2 a0 a3), finSum4_swap01 (fun a0 a1 a2 a3 => G a0 a2 a1 a3)]; exact finSum4_swap12 G
  | 11 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a1 a3 a2 a0)))) = _; rw [finSum4_swap01 (fun a0 a1 a2 a3 => G a0 a3 a2 a1), finSum4_swap12 (fun a0 a1 a2 a3 => G a0 a3 a1 a2), finSum4_swap23 (fun a0 a1 a2 a3 => G a0 a2 a1 a3)]; exact finSum4_swap12 G
  | 12 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a2 a0 a1 a3)))) = _; rw [finSum4_swap12 (fun a0 a1 a2 a3 => G a1 a0 a2 a3)]; exact finSum4_swap01 G
  | 13 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a2 a0 a3 a1)))) = _; rw [finSum4_swap12 (fun a0 a1 a2 a3 => G a1 a0 a3 a2), finSum4_swap23 (fun a0 a1 a2 a3 => G a1 a0 a2 a3)]; exact finSum4_swap01 G
  | 14 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a2 a1 a0 a3)))) = _; rw [finSum4_swap01 (fun a0 a1 a2 a3 => G a2 a0 a1 a3), finSum4_swap12 (fun a0 a1 a2 a3 => G a1 a0 a2 a3)]; exact finSum4_swap01 G
  | 15 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a2 a1 a3 a0)))) = _; rw [finSum4_swap01 (fun a0 a1 a2 a3 => G a2 a0 a3 a1), finSum4_swap12 (fun a0 a1 a2 a3 => G a1 a0 a3 a2), finSum4_swap23 (fun a0 a1 a2 a3 => G a1 a0 a2 a3)]; exact finSum4_swap01 G
  | 16 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a2 a3 a0 a1)))) = _; rw [finSum4_swap12 (fun a0 a1 a2 a3 => G a1 a3 a0 a2), finSum4_swap23 (fun a0 a1 a2 a3 => G a1 a2 a0 a3), finSum4_swap01 (fun a0 a1 a2 a3 => G a0 a2 a1 a3)]; exact finSum4_swap12 G
  | 17 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a2 a3 a1 a0)))) = _; rw [finSum4_swap01 (fun a0 a1 a2 a3 => G a2 a3 a0 a1), finSum4_swap12 (fun a0 a1 a2 a3 => G a1 a3 a0 a2), finSum4_swap23 (fun a0 a1 a2 a3 => G a1 a2 a0 a3), finSum4_swap01 (fun a0 a1 a2 a3 => G a0 a2 a1 a3)]; exact finSum4_swap12 G
  | 18 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a3 a0 a1 a2)))) = _; rw [finSum4_swap23 (fun a0 a1 a2 a3 => G a2 a0 a1 a3), finSum4_swap12 (fun a0 a1 a2 a3 => G a1 a0 a2 a3)]; exact finSum4_swap01 G
  | 19 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a3 a0 a2 a1)))) = _; rw [finSum4_swap12 (fun a0 a1 a2 a3 => G a3 a0 a1 a2), finSum4_swap23 (fun a0 a1 a2 a3 => G a2 a0 a1 a3), finSum4_swap12 (fun a0 a1 a2 a3 => G a1 a0 a2 a3)]; exact finSum4_swap01 G
  | 20 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a3 a1 a0 a2)))) = _; rw [finSum4_swap23 (fun a0 a1 a2 a3 => G a2 a1 a0 a3), finSum4_swap01 (fun a0 a1 a2 a3 => G a2 a0 a1 a3), finSum4_swap12 (fun a0 a1 a2 a3 => G a1 a0 a2 a3)]; exact finSum4_swap01 G
  | 21 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a3 a1 a2 a0)))) = _; rw [finSum4_swap01 (fun a0 a1 a2 a3 => G a3 a0 a2 a1), finSum4_swap12 (fun a0 a1 a2 a3 => G a3 a0 a1 a2), finSum4_swap23 (fun a0 a1 a2 a3 => G a2 a0 a1 a3), finSum4_swap12 (fun a0 a1 a2 a3 => G a1 a0 a2 a3)]; exact finSum4_swap01 G
  | 22 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a3 a2 a0 a1)))) = _; rw [finSum4_swap12 (fun a0 a1 a2 a3 => G a3 a1 a0 a2), finSum4_swap23 (fun a0 a1 a2 a3 => G a2 a1 a0 a3), finSum4_swap01 (fun a0 a1 a2 a3 => G a2 a0 a1 a3), finSum4_swap12 (fun a0 a1 a2 a3 => G a1 a0 a2 a3)]; exact finSum4_swap01 G
  | 23 => change finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 => G a3 a2 a1 a0)))) = _; rw [finSum4_swap01 (fun a0 a1 a2 a3 => G a3 a2 a0 a1), finSum4_swap12 (fun a0 a1 a2 a3 => G a3 a1 a0 a2), finSum4_swap23 (fun a0 a1 a2 a3 => G a2 a1 a0 a3), finSum4_swap01 (fun a0 a1 a2 a3 => G a2 a0 a1 a3), finSum4_swap12 (fun a0 a1 a2 a3 => G a1 a0 a2 a3)]; exact finSum4_swap01 G
  | _ + 24 => omega

/-- Exact `B_4`-invariance of `sumOrientedQ4` for ALL `n`, ALL `S ⊆ Q_n`, ALL `F : Nat → Int`, ALL `g < 384`! -/
theorem sumOrientedQ4_b4Act_invariant {n : Nat} (S : QVertexSubset n) (F : Nat → Int)
    (g : Nat) (hg : g < 384) :
    sumOrientedQ4 n (fun v a0 a1 a2 a3 => F (b4ActMask g (inducedQ4Mask S v a0 a1 a2 a3))) =
    sumOrientedQ4 n (fun v a0 a1 a2 a3 => F (inducedQ4Mask S v a0 a1 a2 a3)) := by
  let p : Fin 24 := ⟨g % 24, Nat.mod_lt _ (by decide)⟩
  let fl := g / 24
  let p0 := (s4Perm p.val).1
  let p1 := (s4Perm p.val).2.1
  let p2 := (s4Perm p.val).2.2.1
  let p3 := (s4Perm p.val).2.2.2
  have hstep1 :
      sumOrientedQ4 n (fun v a0 a1 a2 a3 => F (b4ActMask g (inducedQ4Mask S v a0 a1 a2 a3))) =
      sumOrientedQ4 n (fun v a0 a1 a2 a3 =>
        let b0 := pickAxis a0 a1 a2 a3 p0
        let b1 := pickAxis a0 a1 a2 a3 p1
        let b2 := pickAxis a0 a1 a2 a3 p2
        let b3 := pickAxis a0 a1 a2 a3 p3
        F (inducedQ4Mask S (vertQ4 v b0 b1 b2 b3 fl) b0 b1 b2 b3)) := by
    apply sumOrientedQ4_congr; intro v a0 a1 a2 a3 hd
    exact congrArg F (b4ActMask_inducedQ4Mask S v a0 a1 a2 a3 hd g hg)
  rw [hstep1]
  have hpull : ∀ (H : CubeVert n → Fin n → Fin n → Fin n → Fin n → Int),
      sumOrientedQ4 n H =
      finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
        if distinct4 a0 a1 a2 a3 then cubeSum n (fun v => H v a0 a1 a2 a3) else 0)))) := by
    intro H
    unfold sumOrientedQ4
    rw [cubeSum_swap_fin]; apply finSum_congr; intro a0
    rw [cubeSum_swap_fin]; apply finSum_congr; intro a1
    rw [cubeSum_swap_fin]; apply finSum_congr; intro a2
    rw [cubeSum_swap_fin]; apply finSum_congr; intro a3
    by_cases hd : distinct4 a0 a1 a2 a3
    · simp [hd]
    · simp only [hd, ↓reduceIte]; rw [cubeSum_const, Int.mul_zero]
  rw [hpull, hpull]
  have hcancel_fl :
      finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
        if distinct4 a0 a1 a2 a3 then
          cubeSum n (fun v => F (inducedQ4Mask S (vertQ4 v (pickAxis a0 a1 a2 a3 p0) (pickAxis a0 a1 a2 a3 p1)
            (pickAxis a0 a1 a2 a3 p2) (pickAxis a0 a1 a2 a3 p3) fl)
            (pickAxis a0 a1 a2 a3 p0) (pickAxis a0 a1 a2 a3 p1)
            (pickAxis a0 a1 a2 a3 p2) (pickAxis a0 a1 a2 a3 p3)))
        else 0)))) =
      finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
        let b0 := pickAxis a0 a1 a2 a3 p0
        let b1 := pickAxis a0 a1 a2 a3 p1
        let b2 := pickAxis a0 a1 a2 a3 p2
        let b3 := pickAxis a0 a1 a2 a3 p3
        if distinct4 b0 b1 b2 b3 then cubeSum n (fun v => F (inducedQ4Mask S v b0 b1 b2 b3)) else 0)))) := by
    apply finSum_congr; intro a0; apply finSum_congr; intro a1
    apply finSum_congr; intro a2; apply finSum_congr; intro a3
    have hiff : distinct4 a0 a1 a2 a3 ↔
        distinct4 (pickAxis a0 a1 a2 a3 p0) (pickAxis a0 a1 a2 a3 p1)
                  (pickAxis a0 a1 a2 a3 p2) (pickAxis a0 a1 a2 a3 p3) := by
      constructor
      · intro hd; exact distinct4_s4Perm a0 a1 a2 a3 hd p
      · intro hd'
        have hcomp : ∀ x : Fin 24,
            let pkn (k : Nat) := match k with | 0 => (s4Perm x.val).1 | 1 => (s4Perm x.val).2.1 | 2 => (s4Perm x.val).2.2.1 | _ => (s4Perm x.val).2.2.2
            pkn (s4Perm (s4Inv x.val)).1 = 0 ∧ pkn (s4Perm (s4Inv x.val)).2.1 = 1 ∧
            pkn (s4Perm (s4Inv x.val)).2.2.1 = 2 ∧ pkn (s4Perm (s4Inv x.val)).2.2.2 = 3 := by decide +kernel
        have hpk : ∀ (q0 q1 q2 q3 r : Nat),
            pickAxis (pickAxis a0 a1 a2 a3 q0) (pickAxis a0 a1 a2 a3 q1)
                     (pickAxis a0 a1 a2 a3 q2) (pickAxis a0 a1 a2 a3 q3) r =
            pickAxis a0 a1 a2 a3 (match r with | 0 => q0 | 1 => q1 | 2 => q2 | _ => q3) := by
          intro q0 q1 q2 q3 r; cases r with | zero => rfl | succ r => cases r with | zero => rfl | succ r => cases r with | zero => rfl | succ _ => rfl
        have hs : ∀ q : Fin 24, s4Inv q.val < 24 := by decide +kernel
        have hback := distinct4_s4Perm _ _ _ _ hd' ⟨s4Inv p.val, hs p⟩
        have hc := hcomp p
        dsimp only [p0, p1, p2, p3] at hback hc ⊢
        rw [hpk, hpk, hpk, hpk, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at hback
        exact hback
    by_cases hd : distinct4 a0 a1 a2 a3
    · have hd' := hiff.mp hd
      simp only [hd, hd', ↓reduceIte]
      exact cubeSum_vertQ4 n _ _ _ _ fl (fun v => F (inducedQ4Mask S v _ _ _ _))
    · have hd' : ¬ distinct4 (pickAxis a0 a1 a2 a3 p0) (pickAxis a0 a1 a2 a3 p1)
          (pickAxis a0 a1 a2 a3 p2) (pickAxis a0 a1 a2 a3 p3) := fun h => hd (hiff.mpr h)
      simp [hd, hd']
  rw [hcancel_fl]
  exact finSum4_s4Perm (fun b0 b1 b2 b3 => if distinct4 b0 b1 b2 b3 then cubeSum n (fun v => F (inducedQ4Mask S v b0 b1 b2 b3)) else 0) p

/-! ## Section 4: Finite-`n` Cauchy–Schwarz Lifting for All 3 Root Types (`τ_2`, `τ_1`, `τ_0`) -/

/-- General 1-axis masked Cauchy–Schwarz lifting lemma (used for both `τ_2` and `τ_1`). -/
theorem masked_qf_cs_1 {n F : Nat} (P : Fin n → Prop) [DecidablePred P]
    (Q : Nat → Nat → Int) (hPSD : ∀ x : Nat → Int, 0 ≤ qf F Q x)
    (fl : Fin n → Nat) (hfl : ∀ b, P b → fl b < F)
    (Dmax : Int) (hDiag : ∀ f < F, Q f f ≤ Dmax)
    (K : Int) (hK : finSum n (fun b => if P b then 1 else 0) = K) :
    0 ≤ finSum n (fun b => finSum n (fun c =>
          if P b ∧ P c ∧ b ≠ c then Q (fl b) (fl c) else 0)) + K * Dmax := by
  let cnt : Nat → Int := fun f => finSum n (fun b => if P b ∧ fl b = f then 1 else 0)
  have hquad : qf F Q cnt =
      finSum n (fun b => finSum n (fun c => if P b ∧ P c then Q (fl b) (fl c) else 0)) := by
    unfold qf
    have hstep1 : fsum F (fun f1 => fsum F (fun f2 => Q f1 f2 * cnt f1 * cnt f2)) =
        fsum F (fun f1 => fsum F (fun f2 =>
          finSum n (fun b => finSum n (fun c =>
            if P b ∧ fl b = f1 then (if P c ∧ fl c = f2 then Q f1 f2 else 0) else 0)))) := by
      apply fsum_congr; intro f1 _; apply fsum_congr; intro f2 _
      dsimp only [cnt]
      rw [← finSum_mul_left]
      have hin : ∀ c : Fin n,
          (Q f1 f2 * finSum n (fun b => if P b ∧ fl b = f1 then (1 : Int) else 0)) *
          (if P c ∧ fl c = f2 then 1 else 0) =
          finSum n (fun b => if P b ∧ fl b = f1 then (if P c ∧ fl c = f2 then Q f1 f2 else 0) else 0) := by
        intro c
        rw [← finSum_mul_left, ← finSum_mul_right]
        apply finSum_congr; intro b
        by_cases h1 : P b ∧ fl b = f1 <;> by_cases h2 : P c ∧ fl c = f2 <;> simp [h1, h2]
      rw [finSum_congr n _ _ hin, finSum_swap]
    rw [hstep1]
    rw [← finSum_eq_fsum, finSum_congr F _ _ (fun f1 => (finSum_eq_fsum F _).symm)]
    rw [finSum_congr F _ _ (fun f1 => finSum_swap F n _), finSum_swap]
    apply finSum_congr; intro b
    rw [finSum_congr F _ _ (fun f1 => finSum_swap F n _), finSum_swap]
    apply finSum_congr; intro c
    rw [finSum_eq_fsum F (fun f1 => finSum F (fun i2 => if P b ∧ fl b = f1 then (if P c ∧ fl c = i2.val then Q f1 i2.val else 0) else 0)),
        fsum_congr F _ _ (fun f1 _ => finSum_eq_fsum F (fun f2 => if P b ∧ fl b = f1 then (if P c ∧ fl c = f2 then Q f1 f2 else 0) else 0))]
    by_cases hpb : P b
    · by_cases hpc : P c
      · simp only [hpb, hpc, and_self, ↓reduceIte, true_and]
        have h1 : fsum F (fun f1 => fsum F (fun f2 =>
            if fl b = f1 then (if fl c = f2 then Q f1 f2 else 0) else 0)) =
            fsum F (fun f1 => if f1 = fl b then Q (fl b) (fl c) else 0) := by
          apply fsum_congr; intro f1 _
          by_cases e1 : fl b = f1
          · subst e1; simp only [↓reduceIte]
            have h2 : fsum F (fun f2 => if fl c = f2 then Q (fl b) f2 else 0) =
                fsum F (fun f2 => if f2 = fl c then Q (fl b) (fl c) else 0) := by
              apply fsum_congr; intro f2 _
              by_cases e2 : fl c = f2
              · subst e2; simp
              · have e2' : f2 ≠ fl c := fun h => e2 h.symm; simp [e2, e2']
            rw [h2, fsum_single F (fl c) (hfl c hpc)]
          · have e1' : f1 ≠ fl b := fun h => e1 h.symm
            simp only [e1, e1', ↓reduceIte]
            rw [← finSum_eq_fsum, finSum_const, Int.mul_zero]
        rw [h1, fsum_single F (fl b) (hfl b hpb)]
      · simp only [hpb, hpc, and_false, ↓reduceIte, false_and, true_and]
        have hz : fsum F (fun f1 => fsum F (fun f2 => if fl b = f1 then (0 : Int) else 0)) = 0 := by
          rw [fsum_congr F _ (fun _ => 0) (fun f1 _ => by
                rw [fsum_congr F _ (fun _ => 0) (fun _ _ => by split <;> rfl), ← finSum_eq_fsum, finSum_const, Int.mul_zero]),
              ← finSum_eq_fsum, finSum_const, Int.mul_zero]
        exact hz
    · simp only [hpb, false_and, ↓reduceIte]
      rw [fsum_congr F _ (fun _ => 0) (fun _ _ => by rw [← finSum_eq_fsum, finSum_const, Int.mul_zero]),
          ← finSum_eq_fsum, finSum_const, Int.mul_zero]
  have hsplit :
      finSum n (fun b => finSum n (fun c => if P b ∧ P c then Q (fl b) (fl c) else 0)) =
      finSum n (fun b => finSum n (fun c => if P b ∧ P c ∧ b ≠ c then Q (fl b) (fl c) else 0)) +
      finSum n (fun b => if P b then Q (fl b) (fl b) else 0) := by
    have hdiag : finSum n (fun b => if P b then Q (fl b) (fl b) else 0) =
        finSum n (fun b => finSum n (fun c => if c = b then (if P b then Q (fl b) (fl b) else 0) else 0)) := by
      apply finSum_congr; intro b; exact (finSum_single n b _).symm
    rw [hdiag, ← finSum_add]
    apply finSum_congr; intro b; rw [← finSum_add]
    apply finSum_congr; intro c
    by_cases hpb : P b <;> by_cases hpc : P c <;> by_cases hcb : c = b
    · subst hcb; simp [hpb]
    · have hbc : b ≠ c := fun h => hcb h.symm; simp [hpb, hpc, hcb, hbc]
    · subst hcb; exact absurd hpb hpc
    · simp [hpb, hpc, hcb]
    · subst hcb; exact absurd hpc hpb
    · simp [hpb, hpc, hcb]
    · subst hcb; simp [hpb]
    · simp [hpb, hpc, hcb]
  have hdiag_le : finSum n (fun b => if P b then Q (fl b) (fl b) else 0) ≤ K * Dmax := by
    rw [← hK, ← finSum_mul_right]
    apply finSum_le; intro b
    by_cases hpb : P b
    · simp only [hpb, ↓reduceIte, Int.one_mul]; exact hDiag (fl b) (hfl b hpb)
    · simp [hpb]
  have hnn : 0 ≤ qf F Q cnt := hPSD cnt
  rw [hquad, hsplit] at hnn
  omega

/-- General 2-axis-pair masked Cauchy–Schwarz lifting lemma (used for `τ_0`). -/
theorem masked_qf_cs_2 {n F : Nat}
    (Q : Nat → Nat → Int) (hPSD : ∀ x : Nat → Int, 0 ≤ qf F Q x)
    (fl : Fin n → Fin n → Nat) (hfl : ∀ a b, fl a b < F)
    (Dmax : Int) (hEnt : ∀ f1 < F, ∀ f2 < F, Q f1 f2 ≤ Dmax) :
    0 ≤ finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
          if distinct4 a0 a1 a2 a3 then Q (fl a0 a1) (fl a2 a3) else 0)))) +
        (n : Int) * ((n : Int) - 1) * (4 * (n : Int) - 6) * Dmax := by
  let cnt : Nat → Int := fun f =>
    finSum n (fun a0 => finSum n (fun a1 => if a0 ≠ a1 ∧ fl a0 a1 = f then 1 else 0))
  have hquad : qf F Q cnt =
      finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
        if a0 ≠ a1 ∧ a2 ≠ a3 then Q (fl a0 a1) (fl a2 a3) else 0)))) := by
    unfold qf
    have hstep1 : fsum F (fun f1 => fsum F (fun f2 => Q f1 f2 * cnt f1 * cnt f2)) =
        fsum F (fun f1 => fsum F (fun f2 =>
          finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
            if a0 ≠ a1 ∧ fl a0 a1 = f1 then (if a2 ≠ a3 ∧ fl a2 a3 = f2 then Q f1 f2 else 0) else 0)))))) := by
      apply fsum_congr; intro f1 _; apply fsum_congr; intro f2 _
      dsimp only [cnt]
      rw [← finSum_mul_left]
      have hin1 : ∀ a2 : Fin n,
          (Q f1 f2 * finSum n (fun a0 => finSum n (fun a1 => if a0 ≠ a1 ∧ fl a0 a1 = f1 then (1 : Int) else 0))) *
          finSum n (fun a3 => if a2 ≠ a3 ∧ fl a2 a3 = f2 then 1 else 0) =
          finSum n (fun a3 => finSum n (fun a0 => finSum n (fun a1 =>
            if a0 ≠ a1 ∧ fl a0 a1 = f1 then (if a2 ≠ a3 ∧ fl a2 a3 = f2 then Q f1 f2 else 0) else 0))) := by
        intro a2
        rw [← finSum_mul_left]
        apply finSum_congr; intro a3
        rw [← finSum_mul_left, ← finSum_mul_right]
        apply finSum_congr; intro a0
        rw [← finSum_mul_left, ← finSum_mul_right]
        apply finSum_congr; intro a1
        by_cases h1 : a0 ≠ a1 ∧ fl a0 a1 = f1 <;> by_cases h2 : a2 ≠ a3 ∧ fl a2 a3 = f2
        · rw [ite_t h1, ite_t h2, ite_t h1, ite_t h2, Int.mul_one, Int.mul_one]
        · rw [ite_t h1, ite_f h2, ite_t h1, ite_f h2, Int.mul_one, Int.mul_zero]
        · rw [ite_f h1, ite_t h2, ite_f h1, Int.mul_zero, Int.zero_mul]
        · rw [ite_f h1, ite_f h2, ite_f h1, Int.mul_zero]
      rw [finSum_congr n _ _ hin1]
      rw [finSum_congr n _ _ (fun a2 => finSum_swap n n _), finSum_swap]
      apply finSum_congr; intro a0
      rw [finSum_congr n _ _ (fun a2 => finSum_swap n n _), finSum_swap]
    rw [hstep1]
    rw [← finSum_eq_fsum, finSum_congr F _ _ (fun f1 => (finSum_eq_fsum F _).symm)]
    rw [finSum_congr F _ _ (fun f1 => finSum_swap F n _), finSum_swap]
    apply finSum_congr; intro a0
    rw [finSum_congr F _ _ (fun f1 => finSum_swap F n _), finSum_swap]
    apply finSum_congr; intro a1
    rw [finSum_congr F _ _ (fun f1 => finSum_swap F n _), finSum_swap]
    apply finSum_congr; intro a2
    rw [finSum_congr F _ _ (fun f1 => finSum_swap F n _), finSum_swap]
    apply finSum_congr; intro a3
    rw [finSum_eq_fsum F (fun f1 => finSum F (fun i2 => if a0 ≠ a1 ∧ fl a0 a1 = f1 then (if a2 ≠ a3 ∧ fl a2 a3 = i2.val then Q f1 i2.val else 0) else 0)),
        fsum_congr F _ _ (fun f1 _ => finSum_eq_fsum F (fun f2 => if a0 ≠ a1 ∧ fl a0 a1 = f1 then (if a2 ≠ a3 ∧ fl a2 a3 = f2 then Q f1 f2 else 0) else 0))]
    by_cases h01 : a0 ≠ a1
    · by_cases h23 : a2 ≠ a3
      · rw [ite_t ⟨h01, h23⟩]
        have hcongr0 : fsum F (fun f1 => fsum F (fun f2 =>
            if a0 ≠ a1 ∧ fl a0 a1 = f1 then (if a2 ≠ a3 ∧ fl a2 a3 = f2 then Q f1 f2 else 0) else 0)) =
            fsum F (fun f1 => fsum F (fun f2 =>
            if fl a0 a1 = f1 then (if fl a2 a3 = f2 then Q f1 f2 else 0) else 0)) := by
          apply fsum_congr; intro f1 _; apply fsum_congr; intro f2 _
          simp only [eq_true h01, eq_true h23, true_and]
        rw [hcongr0]
        have h1 : fsum F (fun f1 => fsum F (fun f2 =>
            if fl a0 a1 = f1 then (if fl a2 a3 = f2 then Q f1 f2 else 0) else 0)) =
            fsum F (fun f1 => if f1 = fl a0 a1 then Q (fl a0 a1) (fl a2 a3) else 0) := by
          apply fsum_congr; intro f1 _
          by_cases e1 : fl a0 a1 = f1
          · subst e1; simp only [↓reduceIte]
            have h2 : fsum F (fun f2 => if fl a2 a3 = f2 then Q (fl a0 a1) f2 else 0) =
                fsum F (fun f2 => if f2 = fl a2 a3 then Q (fl a0 a1) (fl a2 a3) else 0) := by
              apply fsum_congr; intro f2 _
              by_cases e2 : fl a2 a3 = f2
              · subst e2; simp
              · have e2' : f2 ≠ fl a2 a3 := fun h => e2 h.symm; simp [e2, e2']
            rw [h2, fsum_single F (fl a2 a3) (hfl a2 a3)]
          · have e1' : f1 ≠ fl a0 a1 := fun h => e1 h.symm
            simp only [e1, e1', ↓reduceIte]
            rw [← finSum_eq_fsum, finSum_const, Int.mul_zero]
        rw [h1, fsum_single F (fl a0 a1) (hfl a0 a1)]
      · simp only [h23, and_false, ↓reduceIte, false_and]
        rw [fsum_congr F _ (fun _ => 0) (fun _ _ => by
              rw [fsum_congr F _ (fun _ => 0) (fun _ _ => by split <;> rfl), ← finSum_eq_fsum, finSum_const, Int.mul_zero]),
            ← finSum_eq_fsum, finSum_const, Int.mul_zero]
    · simp only [h01, false_and, ↓reduceIte]
      rw [fsum_congr F _ (fun _ => 0) (fun _ _ => by rw [← finSum_eq_fsum, finSum_const, Int.mul_zero]),
          ← finSum_eq_fsum, finSum_const, Int.mul_zero]
  have hsplit :
      finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
        if a0 ≠ a1 ∧ a2 ≠ a3 then Q (fl a0 a1) (fl a2 a3) else 0)))) =
      finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
        if distinct4 a0 a1 a2 a3 then Q (fl a0 a1) (fl a2 a3) else 0)))) +
      finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
        if (a0 ≠ a1 ∧ a2 ≠ a3) ∧ ¬ distinct4 a0 a1 a2 a3 then Q (fl a0 a1) (fl a2 a3) else 0)))) := by
    rw [← finSum_add]; apply finSum_congr; intro a0
    rw [← finSum_add]; apply finSum_congr; intro a1
    rw [← finSum_add]; apply finSum_congr; intro a2
    rw [← finSum_add]; apply finSum_congr; intro a3
    by_cases hd : distinct4 a0 a1 a2 a3
    · have h0123 : a0 ≠ a1 ∧ a2 ≠ a3 := ⟨hd.1, hd.2.2.2.2.2⟩
      simp [hd, h0123]
    · by_cases h0123 : a0 ≠ a1 ∧ a2 ≠ a3 <;> simp [hd, h0123]
  have hover_cnt :
      finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
        if (a0 ≠ a1 ∧ a2 ≠ a3) ∧ ¬ distinct4 a0 a1 a2 a3 then Dmax else 0)))) =
      (n : Int) * ((n : Int) - 1) * (4 * (n : Int) - 6) * Dmax := by
    have hsum_all :
        finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
          if a0 ≠ a1 ∧ a2 ≠ a3 then Dmax else 0)))) =
        finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
          if distinct4 a0 a1 a2 a3 then Dmax else 0)))) +
        finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
          if (a0 ≠ a1 ∧ a2 ≠ a3) ∧ ¬ distinct4 a0 a1 a2 a3 then Dmax else 0)))) := by
      rw [← finSum_add]; apply finSum_congr; intro a0
      rw [← finSum_add]; apply finSum_congr; intro a1
      rw [← finSum_add]; apply finSum_congr; intro a2
      rw [← finSum_add]; apply finSum_congr; intro a3
      by_cases hd : distinct4 a0 a1 a2 a3
      · have h0123 : a0 ≠ a1 ∧ a2 ≠ a3 := ⟨hd.1, hd.2.2.2.2.2⟩; simp [hd, h0123]
      · by_cases h0123 : a0 ≠ a1 ∧ a2 ≠ a3 <;> simp [hd, h0123]
    have hpair : ∀ (c : Int),
        finSum n (fun a0 => finSum n (fun a1 => if a0 ≠ a1 then c else 0)) = (n : Int) * ((n : Int) - 1) * c := by
      intro c
      have h1 : ∀ a0, finSum n (fun a1 => if a0 ≠ a1 then c else 0) = ((n : Int) - 1) * c := by
        intro a0
        have hc : finSum n (fun a1 => if a0 ≠ a1 then c else 0) = finSum n (fun a1 => if a1 ≠ a0 then c else 0) := by
          apply finSum_congr; intro a1
          by_cases e : a1 = a0
          · subst e; simp
          · have e' : a0 ≠ a1 := fun h => e h.symm; simp [e, e']
        rw [hc, finSum_ne_const]
      rw [finSum_congr n _ _ h1, finSum_const]; ac_rfl
    have hprod :
        finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
          if a0 ≠ a1 ∧ a2 ≠ a3 then Dmax else 0)))) =
        (n : Int) * ((n : Int) - 1) * ((n : Int) * ((n : Int) - 1) * Dmax) := by
      have hin : ∀ a0 a1 : Fin n,
          finSum n (fun a2 => finSum n (fun a3 => if a0 ≠ a1 ∧ a2 ≠ a3 then Dmax else 0)) =
          if a0 ≠ a1 then (n : Int) * ((n : Int) - 1) * Dmax else 0 := by
        intro a0 a1
        by_cases h01 : a0 ≠ a1
        · rw [ite_t h01, finSum_congr n _ (fun a2 => finSum n (fun a3 => if a2 ≠ a3 then Dmax else 0))
                (fun a2 => finSum_congr n _ (fun a3 => if a2 ≠ a3 then Dmax else 0)
                  (fun a3 => by simp only [eq_true h01, true_and]))]
          exact hpair Dmax
        · have hz : finSum n (fun a2 => finSum n (fun a3 => if a0 ≠ a1 ∧ a2 ≠ a3 then Dmax else 0)) = 0 := by
            rw [finSum_congr n _ (fun _ => 0) (fun _ => by
                  rw [finSum_congr n _ (fun _ => 0) (fun _ => ite_f (fun h => h01 h.1)), finSum_const, Int.mul_zero]),
                finSum_const, Int.mul_zero]
          rw [hz, ite_f h01]
      rw [finSum_congr n _ _ (fun a0 => finSum_congr n _ _ (hin a0)), hpair]
    rw [hprod, finSum4_distinct_const] at hsum_all
    have halg : (n : Int) * ((n : Int) - 1) * ((n : Int) * ((n : Int) - 1) * Dmax) -
        (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * Dmax =
        (n : Int) * ((n : Int) - 1) * (4 * (n : Int) - 6) * Dmax := by
      have hpoly : ((n : Int) * ((n : Int) - 1) - ((n : Int) - 2) * ((n : Int) - 3)) = 4 * (n : Int) - 6 := by
        have e1 : (n : Int) * ((n : Int) - 1) = (n : Int) * (n : Int) - (n : Int) := by rw [Int.mul_sub, Int.mul_one]
        have e2 : ((n : Int) - 2) * ((n : Int) - 3) = (n : Int) * (n : Int) - 5 * (n : Int) + 6 := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        omega
      have eL : (n : Int) * ((n : Int) - 1) * ((n : Int) * ((n : Int) - 1) * Dmax) =
          ((n : Int) * ((n : Int) - 1) * Dmax) * ((n : Int) * ((n : Int) - 1)) := by ac_rfl
      have eR : (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * Dmax =
          ((n : Int) * ((n : Int) - 1) * Dmax) * (((n : Int) - 2) * ((n : Int) - 3)) := by ac_rfl
      have eF : (n : Int) * ((n : Int) - 1) * (4 * (n : Int) - 6) * Dmax =
          ((n : Int) * ((n : Int) - 1) * Dmax) * (4 * (n : Int) - 6) := by ac_rfl
      rw [eL, eR, eF, ← Int.mul_sub, hpoly]
    omega
  have hover_le :
      finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
        if (a0 ≠ a1 ∧ a2 ≠ a3) ∧ ¬ distinct4 a0 a1 a2 a3 then Q (fl a0 a1) (fl a2 a3) else 0)))) ≤
      (n : Int) * ((n : Int) - 1) * (4 * (n : Int) - 6) * Dmax := by
    rw [← hover_cnt]
    apply finSum_le; intro a0; apply finSum_le; intro a1
    apply finSum_le; intro a2; apply finSum_le; intro a3
    split
    · exact hEnt (fl a0 a1) (hfl a0 a1) (fl a2 a3) (hfl a2 a3)
    · exact Int.le_refl 0
  have hnn : 0 ≤ qf F Q cnt := hPSD cnt
  rw [hquad, hsplit] at hnn
  omega

/-! ### Bit-Extraction Lemmas Connecting `inducedQ4Mask` to the 3 Flag Codes -/
def flagRoot2 {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a0 a1 : Fin n) : Nat :=
  (if S.mem v then 1 else 0) +
  (if S.mem (flipCoord v a0) then 2 else 0) +
  (if S.mem (flipCoord v a1) then 4 else 0) +
  (if S.mem (flipCoord (flipCoord v a0) a1) then 8 else 0)

def flagExt2 {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a0 a1 a2 : Fin n) : Nat :=
  flagRoot2 S (flipCoord v a2) a0 a1

def flagRoot1 {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a0 : Fin n) : Nat :=
  (if S.mem v then 1 else 0) + (if S.mem (flipCoord v a0) then 2 else 0)

def flagExt1 {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a0 a1 : Fin n) : Nat :=
  flagRoot1 S (flipCoord v a1) a0

def flagExt0 {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a0 a1 : Fin n) : Nat :=
  (if S.mem (flipCoord v a0) then 1 else 0) +
  (if S.mem (flipCoord v a1) then 2 else 0) +
  (if S.mem (flipCoord (flipCoord v a0) a1) then 4 else 0)

private theorem shr_shr (m k j : Nat) : (m >>> k) >>> j = m >>> (k + j) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, Nat.pow_add]

private theorem and_15_eq_mod_16 (x : Nat) : (x &&& 15) = x % 16 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hmod : (x % 16).testBit k = (decide (k < 4) && x.testBit k) := by
    change (x % 2 ^ 4).testBit k = (decide (k < 4) && x.testBit k)
    exact Nat.testBit_mod_two_pow x 4 k
  rw [Nat.testBit_and, hmod]
  by_cases hk : k < 4
  · have h15 : ∀ j : Fin 4, (15 : Nat).testBit j.val = true := by decide +kernel
    rw [h15 ⟨k, hk⟩]; simp [hk]
  · have hp : 16 ≤ 2 ^ k := by
      change 2 ^ 4 ≤ 2 ^ k
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv : (15 : Nat) >>> k = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 15 < 16) hp)
    have htb : (15 : Nat).testBit k = false := by simp [Nat.testBit, hdiv]
    rw [htb]; simp [hk]

private theorem and_7_eq_mod_8 (x : Nat) : (x &&& 7) = x % 8 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hmod : (x % 8).testBit k = (decide (k < 3) && x.testBit k) := by
    change (x % 2 ^ 3).testBit k = (decide (k < 3) && x.testBit k)
    exact Nat.testBit_mod_two_pow x 3 k
  rw [Nat.testBit_and, hmod]
  by_cases hk : k < 3
  · have h7 : ∀ j : Fin 3, (7 : Nat).testBit j.val = true := by decide +kernel
    rw [h7 ⟨k, hk⟩]; simp [hk]
  · have hp : 8 ≤ 2 ^ k := by
      change 2 ^ 3 ≤ 2 ^ k
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv : (7 : Nat) >>> k = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 7 < 8) hp)
    have htb : (7 : Nat).testBit k = false := by simp [Nat.testBit, hdiv]
    rw [htb]; simp [hk]

private theorem and_3_eq_mod_4 (x : Nat) : (x &&& 3) = x % 4 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hmod : (x % 4).testBit k = (decide (k < 2) && x.testBit k) := by
    change (x % 2 ^ 2).testBit k = (decide (k < 2) && x.testBit k)
    exact Nat.testBit_mod_two_pow x 2 k
  rw [Nat.testBit_and, hmod]
  by_cases hk : k < 2
  · have h3 : ∀ j : Fin 2, (3 : Nat).testBit j.val = true := by decide +kernel
    rw [h3 ⟨k, hk⟩]; simp [hk]
  · have hp : 4 ≤ 2 ^ k := by
      change 2 ^ 2 ≤ 2 ^ k
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv : (3 : Nat) >>> k = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 3 < 4) hp)
    have htb : (3 : Nat).testBit k = false := by simp [Nat.testBit, hdiv]
    rw [htb]; simp [hk]

private theorem mask_bits_extract4 (m k : Nat) :
    ((m >>> k) &&& 15) =
      ((m >>> k) &&& 1) + 2 * ((m >>> (k + 1)) &&& 1) +
      4 * ((m >>> (k + 2)) &&& 1) + 8 * ((m >>> (k + 3)) &&& 1) := by
  have h : ∀ x : Nat, (x &&& 15) = (x &&& 1) + 2 * ((x >>> 1) &&& 1) +
      4 * ((x >>> 2) &&& 1) + 8 * ((x >>> 3) &&& 1) := by
    intro x
    have hm : (x &&& 15) = x % 16 := and_15_eq_mod_16 x
    have h0 : (x &&& 1) = x % 2 := Nat.and_one_is_mod x
    have h1 : ((x >>> 1) &&& 1) = (x / 2) % 2 := by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have h2 : ((x >>> 2) &&& 1) = (x / 4) % 2 := by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have h3 : ((x >>> 3) &&& 1) = (x / 8) % 2 := by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    rw [hm, h0, h1, h2, h3]; omega
  rw [h (m >>> k), shr_shr, shr_shr, shr_shr]

private theorem mask_bits_extract3 (m k : Nat) :
    ((m >>> k) &&& 7) =
      ((m >>> k) &&& 1) + 2 * ((m >>> (k + 1)) &&& 1) + 4 * ((m >>> (k + 2)) &&& 1) := by
  have h : ∀ x : Nat, (x &&& 7) = (x &&& 1) + 2 * ((x >>> 1) &&& 1) + 4 * ((x >>> 2) &&& 1) := by
    intro x
    have hm : (x &&& 7) = x % 8 := and_7_eq_mod_8 x
    have h0 : (x &&& 1) = x % 2 := Nat.and_one_is_mod x
    have h1 : ((x >>> 1) &&& 1) = (x / 2) % 2 := by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have h2 : ((x >>> 2) &&& 1) = (x / 4) % 2 := by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    rw [hm, h0, h1, h2]; omega
  rw [h (m >>> k), shr_shr, shr_shr]

private theorem mask_bits_extract2 (m k : Nat) :
    ((m >>> k) &&& 3) = ((m >>> k) &&& 1) + 2 * ((m >>> (k + 1)) &&& 1) := by
  have h : ∀ x : Nat, (x &&& 3) = (x &&& 1) + 2 * ((x >>> 1) &&& 1) := by
    intro x
    have hm : (x &&& 3) = x % 4 := and_3_eq_mod_4 x
    have h0 : (x &&& 1) = x % 2 := Nat.and_one_is_mod x
    have h1 : ((x >>> 1) &&& 1) = (x / 2) % 2 := by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    rw [hm, h0, h1]; omega
  rw [h (m >>> k), shr_shr]

theorem flagExt2_lt16 {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a0 a1 a2 : Fin n) :
    flagExt2 S v a0 a1 a2 < 16 := by
  unfold flagExt2 flagRoot2
  cases S.mem (flipCoord v a2) <;> cases S.mem (flipCoord (flipCoord v a2) a0) <;>
  cases S.mem (flipCoord (flipCoord v a2) a1) <;> cases S.mem (flipCoord (flipCoord (flipCoord v a2) a0) a1) <;> decide

theorem flagExt2_lt15_of_r15 {n : Nat} (S : QVertexSubset n) (hFree : IsQ3VertexFree S)
    (v : CubeVert n) (a0 a1 a2 : Fin n) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (hr15 : flagRoot2 S v a0 a1 = 15) :
    flagExt2 S v a0 a1 a2 < 15 := by
  unfold flagRoot2 at hr15
  unfold flagExt2 flagRoot2
  have hnf := hFree v a0 a1 a2 h01 h02 h12
  rw [flipCoord_comm v a2 a0, flipCoord_comm v a2 a1,
      flipCoord_comm (flipCoord v a0) a2 a1]
  cases h0 : S.mem v <;> cases h1 : S.mem (flipCoord v a0) <;>
  cases h2 : S.mem (flipCoord v a1) <;> cases h3 : S.mem (flipCoord (flipCoord v a0) a1) <;>
  simp [h0, h1, h2, h3] at hr15
  cases h4 : S.mem (flipCoord v a2) <;> cases h5 : S.mem (flipCoord (flipCoord v a0) a2) <;>
  cases h6 : S.mem (flipCoord (flipCoord v a1) a2) <;> cases h7 : S.mem (flipCoord (flipCoord (flipCoord v a0) a1) a2)
  all_goals try exact False.elim (hnf ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩)
  all_goals decide

theorem flagExt1_lt4 {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a0 a1 : Fin n) :
    flagExt1 S v a0 a1 < 4 := by
  unfold flagExt1 flagRoot1
  cases S.mem (flipCoord v a1) <;> cases S.mem (flipCoord (flipCoord v a1) a0) <;> decide

theorem flagExt0_lt8 {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a0 a1 : Fin n) :
    flagExt0 S v a0 a1 < 8 := by
  unfold flagExt0
  cases S.mem (flipCoord v a0) <;> cases S.mem (flipCoord v a1) <;>
  cases S.mem (flipCoord (flipCoord v a0) a1) <;> decide

theorem localVQ3T2_inducedQ4Mask {n : Nat} (S : QVertexSubset n)
    (v : CubeVert n) (a0 a1 a2 a3 : Fin n) :
    localVQ3T2 (inducedQ4Mask S v a0 a1 a2 a3) =
      let r2 := flagRoot2 S v a0 a1
      let e2 := flagExt2 S v a0 a1 a2
      let e3 := flagExt2 S v a0 a1 a3
      match r2 with
      | 0  => qMatT2_0  e2 e3
      | 1  => qMatT2_1  e2 e3
      | 3  => qMatT2_3  e2 e3
      | 6  => qMatT2_6  e2 e3
      | 7  => qMatT2_7  e2 e3
      | 15 => qMatT2_15 e2 e3
      | _  => 0 := by
  have hr : (inducedQ4Mask S v a0 a1 a2 a3 &&& 15) = flagRoot2 S v a0 a1 := by
    have h0 := mask_bits_extract4 (inducedQ4Mask S v a0 a1 a2 a3) 0
    rw [bit_inducedQ4Mask S v a0 a1 a2 a3 0 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 1 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 2 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 3 (by decide)] at h0
    change (inducedQ4Mask S v a0 a1 a2 a3 &&& 15) =
      (if S.mem v then 1 else 0) + 2 * (if S.mem (flipCoord v a0) then 1 else 0) +
      4 * (if S.mem (flipCoord v a1) then 1 else 0) + 8 * (if S.mem (flipCoord (flipCoord v a0) a1) then 1 else 0) at h0
    rw [h0]; unfold flagRoot2
    cases S.mem v <;> cases S.mem (flipCoord v a0) <;>
    cases S.mem (flipCoord v a1) <;> cases S.mem (flipCoord (flipCoord v a0) a1) <;> rfl
  have ha : ((inducedQ4Mask S v a0 a1 a2 a3 >>> 4) &&& 15) = flagExt2 S v a0 a1 a2 := by
    have h0 := mask_bits_extract4 (inducedQ4Mask S v a0 a1 a2 a3) 4
    rw [bit_inducedQ4Mask S v a0 a1 a2 a3 4 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 5 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 6 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 7 (by decide)] at h0
    change ((inducedQ4Mask S v a0 a1 a2 a3 >>> 4) &&& 15) =
      (if S.mem (flipCoord v a2) then 1 else 0) +
      2 * (if S.mem (flipCoord (flipCoord v a0) a2) then 1 else 0) +
      4 * (if S.mem (flipCoord (flipCoord v a1) a2) then 1 else 0) +
      8 * (if S.mem (flipCoord (flipCoord (flipCoord v a0) a1) a2) then 1 else 0) at h0
    rw [h0]; unfold flagExt2 flagRoot2
    rw [flipCoord_comm v a2 a0, flipCoord_comm v a2 a1, flipCoord_comm (flipCoord v a0) a2 a1]
    cases S.mem (flipCoord v a2) <;> cases S.mem (flipCoord (flipCoord v a0) a2) <;>
    cases S.mem (flipCoord (flipCoord v a1) a2) <;> cases S.mem (flipCoord (flipCoord (flipCoord v a0) a1) a2) <;> rfl
  have hb : ((inducedQ4Mask S v a0 a1 a2 a3 >>> 8) &&& 15) = flagExt2 S v a0 a1 a3 := by
    have h0 := mask_bits_extract4 (inducedQ4Mask S v a0 a1 a2 a3) 8
    rw [bit_inducedQ4Mask S v a0 a1 a2 a3 8 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 9 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 10 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 11 (by decide)] at h0
    change ((inducedQ4Mask S v a0 a1 a2 a3 >>> 8) &&& 15) =
      (if S.mem (flipCoord v a3) then 1 else 0) +
      2 * (if S.mem (flipCoord (flipCoord v a0) a3) then 1 else 0) +
      4 * (if S.mem (flipCoord (flipCoord v a1) a3) then 1 else 0) +
      8 * (if S.mem (flipCoord (flipCoord (flipCoord v a0) a1) a3) then 1 else 0) at h0
    rw [h0]; unfold flagExt2 flagRoot2
    rw [flipCoord_comm v a3 a0, flipCoord_comm v a3 a1, flipCoord_comm (flipCoord v a0) a3 a1]
    cases S.mem (flipCoord v a3) <;> cases S.mem (flipCoord (flipCoord v a0) a3) <;>
    cases S.mem (flipCoord (flipCoord v a1) a3) <;> cases S.mem (flipCoord (flipCoord (flipCoord v a0) a1) a3) <;> rfl
  unfold localVQ3T2; rw [hr, ha, hb]; rfl

theorem localVQ3T1_inducedQ4Mask {n : Nat} (S : QVertexSubset n)
    (v : CubeVert n) (a0 a1 a2 a3 : Fin n) :
    localVQ3T1 (inducedQ4Mask S v a0 a1 a2 a3) =
      let r1 := flagRoot1 S v a0
      let e1 := flagExt1 S v a0 a1
      let e2 := flagExt1 S v a0 a2
      match r1 with
      | 0 => qMatT1_0 e1 e2
      | 1 => qMatT1_1 e1 e2
      | 3 => qMatT1_3 e1 e2
      | _ => 0 := by
  have hr : (inducedQ4Mask S v a0 a1 a2 a3 &&& 3) = flagRoot1 S v a0 := by
    have h0 := mask_bits_extract2 (inducedQ4Mask S v a0 a1 a2 a3) 0
    rw [bit_inducedQ4Mask S v a0 a1 a2 a3 0 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 1 (by decide)] at h0
    change (inducedQ4Mask S v a0 a1 a2 a3 &&& 3) =
      (if S.mem v then 1 else 0) + 2 * (if S.mem (flipCoord v a0) then 1 else 0) at h0
    rw [h0]; unfold flagRoot1
    cases S.mem v <;> cases S.mem (flipCoord v a0) <;> rfl
  have ha : ((inducedQ4Mask S v a0 a1 a2 a3 >>> 2) &&& 3) = flagExt1 S v a0 a1 := by
    have h0 := mask_bits_extract2 (inducedQ4Mask S v a0 a1 a2 a3) 2
    rw [bit_inducedQ4Mask S v a0 a1 a2 a3 2 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 3 (by decide)] at h0
    change ((inducedQ4Mask S v a0 a1 a2 a3 >>> 2) &&& 3) =
      (if S.mem (flipCoord v a1) then 1 else 0) + 2 * (if S.mem (flipCoord (flipCoord v a0) a1) then 1 else 0) at h0
    rw [h0]; unfold flagExt1 flagRoot1; rw [flipCoord_comm v a1 a0]
    cases S.mem (flipCoord v a1) <;> cases S.mem (flipCoord (flipCoord v a0) a1) <;> rfl
  have hb : ((inducedQ4Mask S v a0 a1 a2 a3 >>> 4) &&& 3) = flagExt1 S v a0 a2 := by
    have h0 := mask_bits_extract2 (inducedQ4Mask S v a0 a1 a2 a3) 4
    rw [bit_inducedQ4Mask S v a0 a1 a2 a3 4 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 5 (by decide)] at h0
    change ((inducedQ4Mask S v a0 a1 a2 a3 >>> 4) &&& 3) =
      (if S.mem (flipCoord v a2) then 1 else 0) + 2 * (if S.mem (flipCoord (flipCoord v a0) a2) then 1 else 0) at h0
    rw [h0]; unfold flagExt1 flagRoot1; rw [flipCoord_comm v a2 a0]
    cases S.mem (flipCoord v a2) <;> cases S.mem (flipCoord (flipCoord v a0) a2) <;> rfl
  unfold localVQ3T1; rw [hr, ha, hb]; rfl

theorem localVQ3T0_inducedQ4Mask {n : Nat} (S : QVertexSubset n)
    (v : CubeVert n) (a0 a1 a2 a3 : Fin n) :
    localVQ3T0 (inducedQ4Mask S v a0 a1 a2 a3) =
      let e0 := flagExt0 S v a0 a1
      let e1 := flagExt0 S v a2 a3
      if S.mem v then qMatT0_1 e0 e1 else qMatT0_0 e0 e1 := by
  have hr : (inducedQ4Mask S v a0 a1 a2 a3 &&& 1) = if S.mem v then 1 else 0 := by
    have h0 := bit_inducedQ4Mask S v a0 a1 a2 a3 0 (by decide)
    exact h0
  have ha : ((inducedQ4Mask S v a0 a1 a2 a3 >>> 1) &&& 7) = flagExt0 S v a0 a1 := by
    have h0 := mask_bits_extract3 (inducedQ4Mask S v a0 a1 a2 a3) 1
    rw [bit_inducedQ4Mask S v a0 a1 a2 a3 1 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 2 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 3 (by decide)] at h0
    change ((inducedQ4Mask S v a0 a1 a2 a3 >>> 1) &&& 7) =
      (if S.mem (flipCoord v a0) then 1 else 0) + 2 * (if S.mem (flipCoord v a1) then 1 else 0) +
      4 * (if S.mem (flipCoord (flipCoord v a0) a1) then 1 else 0) at h0
    rw [h0]; unfold flagExt0
    cases S.mem (flipCoord v a0) <;> cases S.mem (flipCoord v a1) <;>
    cases S.mem (flipCoord (flipCoord v a0) a1) <;> rfl
  have hb : (((inducedQ4Mask S v a0 a1 a2 a3 >>> 4) &&& 1) |||
             (((inducedQ4Mask S v a0 a1 a2 a3 >>> 8) &&& 1) <<< 1) |||
             (((inducedQ4Mask S v a0 a1 a2 a3 >>> 12) &&& 1) <<< 2)) = flagExt0 S v a2 a3 := by
    rw [bit_inducedQ4Mask S v a0 a1 a2 a3 4 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 8 (by decide),
        bit_inducedQ4Mask S v a0 a1 a2 a3 12 (by decide)]
    change ((if S.mem (flipCoord v a2) then 1 else 0) |||
            ((if S.mem (flipCoord v a3) then 1 else 0) <<< 1) |||
            ((if S.mem (flipCoord (flipCoord v a2) a3) then 1 else 0) <<< 2)) = flagExt0 S v a2 a3
    unfold flagExt0
    cases S.mem (flipCoord v a2) <;> cases S.mem (flipCoord v a3) <;>
    cases S.mem (flipCoord (flipCoord v a2) a3) <;> rfl
  unfold localVQ3T0; rw [hr, ha, hb]
  cases S.mem v <;> rfl

/-- Cauchy–Schwarz lower bound for `τ_2` (`Q_2 → Q_3`) across all `n ≥ 4`. -/
theorem flag_cs_t2_all_n {n : Nat} (hn : 4 ≤ n) (S : QVertexSubset n) (hFree : IsQ3VertexFree S) :
    0 ≤ sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3T2 (inducedQ4Mask S v a0 a1 a2 a3)) +
        ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * D2_MAX := by
  have hconst : ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * D2_MAX =
      cubeSum n (fun _ => finSum n (fun a0 => finSum n (fun a1 =>
        if a0 ≠ a1 then ((n : Int) - 2) * D2_MAX else 0))) := by
    have hp : ∀ a0 : Fin n, finSum n (fun a1 => if a0 ≠ a1 then ((n : Int) - 2) * D2_MAX else 0) =
        ((n : Int) - 1) * (((n : Int) - 2) * D2_MAX) := by
      intro a0
      have hc : finSum n (fun a1 => if a0 ≠ a1 then ((n : Int) - 2) * D2_MAX else 0) =
          finSum n (fun a1 => if a1 ≠ a0 then ((n : Int) - 2) * D2_MAX else 0) := by
        apply finSum_congr; intro a1
        by_cases e : a1 = a0
        · subst e; simp
        · have e' : a0 ≠ a1 := fun h => e h.symm; simp [e, e']
      rw [hc, finSum_ne_const]
    rw [cubeSum_congr n _ (fun _ => (n : Int) * (((n : Int) - 1) * (((n : Int) - 2) * D2_MAX)))
          (fun _ => by rw [finSum_congr n _ _ hp, finSum_const]), cubeSum_const]
    ac_rfl
  rw [hconst]; unfold sumOrientedQ4
  rw [← cubeSum_add]; apply cubeSum_nonneg; intro v
  rw [← finSum_add]; apply finSum_nonneg; intro a0
  rw [← finSum_add]; apply finSum_nonneg; intro a1
  by_cases h01 : a0 ≠ a1
  · rw [ite_t h01]
    let P : Fin n → Prop := fun b => b ≠ a0 ∧ b ≠ a1
    have hK : finSum n (fun b => if P b then (1 : Int) else 0) = (n : Int) - 2 := by
      have h := finSum_ne2_const n a0 a1 h01 1
      rw [Int.mul_one] at h; exact h
    have hmatch : ∀ (Q : Nat → Nat → Int),
        (∀ a2 a3, distinct4 a0 a1 a2 a3 → localVQ3T2 (inducedQ4Mask S v a0 a1 a2 a3) = Q (flagExt2 S v a0 a1 a2) (flagExt2 S v a0 a1 a3)) →
        finSum n (fun a2 => finSum n (fun a3 => if distinct4 a0 a1 a2 a3 then localVQ3T2 (inducedQ4Mask S v a0 a1 a2 a3) else 0)) =
        finSum n (fun a2 => finSum n (fun a3 => if P a2 ∧ P a3 ∧ a2 ≠ a3 then Q (flagExt2 S v a0 a1 a2) (flagExt2 S v a0 a1 a3) else 0)) := by
      intro Q hQ
      apply finSum_congr; intro a2; apply finSum_congr; intro a3
      have hiff : distinct4 a0 a1 a2 a3 ↔ P a2 ∧ P a3 ∧ a2 ≠ a3 := by
        unfold distinct4 P
        exact ⟨fun h => ⟨⟨h.2.1.symm, h.2.2.2.1.symm⟩, ⟨h.2.2.1.symm, h.2.2.2.2.1.symm⟩, h.2.2.2.2.2⟩,
               fun h => ⟨h01, h.1.1.symm, h.2.1.1.symm, h.1.2.symm, h.2.1.2.symm, h.2.2⟩⟩
      by_cases hd : distinct4 a0 a1 a2 a3
      · rw [ite_t hd, ite_t (hiff.mp hd)]; exact hQ a2 a3 hd
      · rw [ite_f hd, ite_f (fun h => hd (hiff.mpr h))]
    cases hr : flagRoot2 S v a0 a1 with
    | zero =>
      rw [hmatch qMatT2_0 (fun a2 a3 _ => by rw [localVQ3T2_inducedQ4Mask]; dsimp only; rw [hr]; rfl)]
      exact masked_qf_cs_1 P qMatT2_0 qMatT2_0_psd (flagExt2 S v a0 a1) (fun b _ => flagExt2_lt16 S v a0 a1 b)
        D2_MAX (fun f hf => qMatT2_0_diag_le ⟨f, hf⟩) _ hK
    | succ r' =>
      match r' with
      | 0 =>
        rw [hmatch qMatT2_1 (fun a2 a3 _ => by rw [localVQ3T2_inducedQ4Mask]; dsimp only; rw [hr]; rfl)]
        exact masked_qf_cs_1 P qMatT2_1 qMatT2_1_psd (flagExt2 S v a0 a1) (fun b _ => flagExt2_lt16 S v a0 a1 b)
          D2_MAX (fun f hf => qMatT2_1_diag_le ⟨f, hf⟩) _ hK
      | 2 =>
        rw [hmatch qMatT2_3 (fun a2 a3 _ => by rw [localVQ3T2_inducedQ4Mask]; dsimp only; rw [hr]; rfl)]
        exact masked_qf_cs_1 P qMatT2_3 qMatT2_3_psd (flagExt2 S v a0 a1) (fun b _ => flagExt2_lt16 S v a0 a1 b)
          D2_MAX (fun f hf => qMatT2_3_diag_le ⟨f, hf⟩) _ hK
      | 5 =>
        rw [hmatch qMatT2_6 (fun a2 a3 _ => by rw [localVQ3T2_inducedQ4Mask]; dsimp only; rw [hr]; rfl)]
        exact masked_qf_cs_1 P qMatT2_6 qMatT2_6_psd (flagExt2 S v a0 a1) (fun b _ => flagExt2_lt16 S v a0 a1 b)
          D2_MAX (fun f hf => qMatT2_6_diag_le ⟨f, hf⟩) _ hK
      | 6 =>
        rw [hmatch qMatT2_7 (fun a2 a3 _ => by rw [localVQ3T2_inducedQ4Mask]; dsimp only; rw [hr]; rfl)]
        exact masked_qf_cs_1 P qMatT2_7 qMatT2_7_psd (flagExt2 S v a0 a1) (fun b _ => flagExt2_lt16 S v a0 a1 b)
          D2_MAX (fun f hf => qMatT2_7_diag_le ⟨f, hf⟩) _ hK
      | 14 =>
        rw [hmatch qMatT2_15 (fun a2 a3 _ => by rw [localVQ3T2_inducedQ4Mask]; dsimp only; rw [hr]; rfl)]
        exact masked_qf_cs_1 P qMatT2_15 qMatT2_15_psd (flagExt2 S v a0 a1)
          (fun b hb => flagExt2_lt15_of_r15 S hFree v a0 a1 b h01 hb.1.symm hb.2.symm hr)
          D2_MAX (fun f hf => qMatT2_15_diag_le ⟨f, hf⟩) _ hK
      | 1 | 3 | 4 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | _ + 15 =>
        have hz : finSum n (fun a2 => finSum n (fun a3 => if distinct4 a0 a1 a2 a3 then localVQ3T2 (inducedQ4Mask S v a0 a1 a2 a3) else 0)) = 0 := by
          rw [finSum_congr n _ (fun _ => 0) (fun a2 => by
                rw [finSum_congr n _ (fun _ => 0) (fun a3 => by
                      by_cases hd : distinct4 a0 a1 a2 a3
                      · rw [ite_t hd, localVQ3T2_inducedQ4Mask]; dsimp only; rw [hr]; rfl
                      · rw [ite_f hd]), finSum_const, Int.mul_zero]), finSum_const, Int.mul_zero]
        rw [hz]; unfold D2_MAX; omega
  · simp only [h01, ↓reduceIte, Int.add_zero]
    have hz : finSum n (fun a2 => finSum n (fun a3 => if distinct4 a0 a1 a2 a3 then localVQ3T2 (inducedQ4Mask S v a0 a1 a2 a3) else 0)) = 0 := by
      rw [finSum_congr n _ (fun _ => 0) (fun a2 => by
            rw [finSum_congr n _ (fun _ => 0) (fun a3 => by
                  have hnd : ¬ distinct4 a0 a1 a2 a3 := fun hd => h01 hd.1
                  simp [hnd]), finSum_const, Int.mul_zero]), finSum_const, Int.mul_zero]
    rw [hz]; exact Int.le_refl 0

/-- Cauchy–Schwarz lower bound for `τ_1` (`Q_1 → Q_2`) across all `n ≥ 4`. -/
theorem flag_cs_t1_all_n {n : Nat} (hn : 4 ≤ n) (S : QVertexSubset n) :
    0 ≤ sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3T1 (inducedQ4Mask S v a0 a1 a2 a3)) +
        ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 3) * D1_MAX := by
  have hfactor :
      sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3T1 (inducedQ4Mask S v a0 a1 a2 a3)) =
      ((n : Int) - 3) * cubeSum n (fun v => finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 =>
        if a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 then
          match flagRoot1 S v a0 with
          | 0 => qMatT1_0 (flagExt1 S v a0 a1) (flagExt1 S v a0 a2)
          | 1 => qMatT1_1 (flagExt1 S v a0 a1) (flagExt1 S v a0 a2)
          | 3 => qMatT1_3 (flagExt1 S v a0 a1) (flagExt1 S v a0 a2)
          | _ => 0
        else 0)))) := by
    unfold sumOrientedQ4
    rw [← cubeSum_mul_left]; apply cubeSum_congr; intro v
    rw [← finSum_mul_left]; apply finSum_congr; intro a0
    rw [← finSum_mul_left]; apply finSum_congr; intro a1
    rw [← finSum_mul_left]; apply finSum_congr; intro a2
    by_cases h12 : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2
    · rw [ite_t h12]
      have hcongr : finSum n (fun a3 => if distinct4 a0 a1 a2 a3 then localVQ3T1 (inducedQ4Mask S v a0 a1 a2 a3) else 0) =
          finSum n (fun a3 => if a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2 then
            (match flagRoot1 S v a0 with
             | 0 => qMatT1_0 (flagExt1 S v a0 a1) (flagExt1 S v a0 a2)
             | 1 => qMatT1_1 (flagExt1 S v a0 a1) (flagExt1 S v a0 a2)
             | 3 => qMatT1_3 (flagExt1 S v a0 a1) (flagExt1 S v a0 a2)
             | _ => 0) else 0) := by
        apply finSum_congr; intro a3
        have hiff : distinct4 a0 a1 a2 a3 ↔ a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2 := by
          unfold distinct4
          exact ⟨fun h => ⟨h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩,
                 fun h => ⟨h12.1, h12.2.1, h.1.symm, h12.2.2, h.2.1.symm, h.2.2.symm⟩⟩
        by_cases hd : distinct4 a0 a1 a2 a3
        · rw [ite_t hd, ite_t (hiff.mp hd)]; exact localVQ3T1_inducedQ4Mask S v a0 a1 a2 a3
        · rw [ite_f hd, ite_f (fun h => hd (hiff.mpr h))]
      rw [hcongr, finSum_ne3_const n a0 a1 a2 h12.1 h12.2.1 h12.2.2]
      rfl
    · rw [ite_f h12, Int.mul_zero]
      rw [finSum_congr n _ (fun _ => 0) (fun a3 => by
            have hnd : ¬ distinct4 a0 a1 a2 a3 := fun hd => h12 ⟨hd.1, hd.2.1, hd.2.2.2.1⟩
            rw [ite_f hnd]), finSum_const, Int.mul_zero]
  rw [hfactor]
  have hinner :
      0 ≤ cubeSum n (fun v => finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 =>
            if a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 then
              match flagRoot1 S v a0 with
              | 0 => qMatT1_0 (flagExt1 S v a0 a1) (flagExt1 S v a0 a2)
              | 1 => qMatT1_1 (flagExt1 S v a0 a1) (flagExt1 S v a0 a2)
              | 3 => qMatT1_3 (flagExt1 S v a0 a1) (flagExt1 S v a0 a2)
              | _ => 0
            else 0)))) +
          ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * D1_MAX := by
    have hc : ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * D1_MAX =
        cubeSum n (fun _ => finSum n (fun _ => ((n : Int) - 1) * D1_MAX)) := by
      rw [cubeSum_congr n _ (fun _ => (n : Int) * (((n : Int) - 1) * D1_MAX)) (fun _ => finSum_const n _),
          cubeSum_const]; ac_rfl
    rw [hc, ← cubeSum_add]; apply cubeSum_nonneg; intro v
    rw [← finSum_add]; apply finSum_nonneg; intro a0
    let P : Fin n → Prop := fun b => b ≠ a0
    have hK : finSum n (fun b => if P b then (1 : Int) else 0) = (n : Int) - 1 := by
      have h := finSum_ne_const n a0 1; rw [Int.mul_one] at h; exact h
    have hmatch : ∀ Q : Nat → Nat → Int,
        finSum n (fun a1 => finSum n (fun a2 => if a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 then Q (flagExt1 S v a0 a1) (flagExt1 S v a0 a2) else 0)) =
        finSum n (fun a1 => finSum n (fun a2 => if P a1 ∧ P a2 ∧ a1 ≠ a2 then Q (flagExt1 S v a0 a1) (flagExt1 S v a0 a2) else 0)) := by
      intro Q; apply finSum_congr; intro a1; apply finSum_congr; intro a2
      have hiff : (a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2) ↔ (P a1 ∧ P a2 ∧ a1 ≠ a2) := by
        unfold P; exact ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2⟩, fun h => ⟨h.1.symm, h.2.1.symm, h.2.2⟩⟩
      by_cases h1 : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2
      · rw [ite_t h1, ite_t (hiff.mp h1)]
      · rw [ite_f h1, ite_f (fun h => h1 (hiff.mpr h))]
    cases hr : flagRoot1 S v a0 with
    | zero =>
      change 0 ≤ finSum n (fun a1 => finSum n (fun a2 => if a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 then qMatT1_0 (flagExt1 S v a0 a1) (flagExt1 S v a0 a2) else 0)) + ((n : Int) - 1) * D1_MAX
      rw [hmatch qMatT1_0]
      exact masked_qf_cs_1 P qMatT1_0 qMatT1_0_psd (flagExt1 S v a0) (fun b _ => flagExt1_lt4 S v a0 b)
        D1_MAX (fun f hf => qMatT1_0_diag_le ⟨f, hf⟩) _ hK
    | succ r' =>
      match r' with
      | 0 =>
        change 0 ≤ finSum n (fun a1 => finSum n (fun a2 => if a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 then qMatT1_1 (flagExt1 S v a0 a1) (flagExt1 S v a0 a2) else 0)) + ((n : Int) - 1) * D1_MAX
        rw [hmatch qMatT1_1]
        exact masked_qf_cs_1 P qMatT1_1 qMatT1_1_psd (flagExt1 S v a0) (fun b _ => flagExt1_lt4 S v a0 b)
          D1_MAX (fun f hf => qMatT1_1_diag_le ⟨f, hf⟩) _ hK
      | 2 =>
        change 0 ≤ finSum n (fun a1 => finSum n (fun a2 => if a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 then qMatT1_3 (flagExt1 S v a0 a1) (flagExt1 S v a0 a2) else 0)) + ((n : Int) - 1) * D1_MAX
        rw [hmatch qMatT1_3]
        exact masked_qf_cs_1 P qMatT1_3 qMatT1_3_psd (flagExt1 S v a0) (fun b _ => flagExt1_lt4 S v a0 b)
          D1_MAX (fun f hf => qMatT1_3_diag_le ⟨f, hf⟩) _ hK
      | 1 | _ + 3 =>
        change 0 ≤ finSum n (fun a1 => finSum n (fun a2 => if a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 then (0 : Int) else 0)) + ((n : Int) - 1) * D1_MAX
        have hz : finSum n (fun a1 => finSum n (fun a2 => if a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 then (0 : Int) else 0)) = 0 := by
          rw [finSum_congr n _ (fun _ => 0) (fun _ => by
                rw [finSum_congr n _ (fun _ => 0) (fun _ => by split <;> rfl), finSum_const, Int.mul_zero]),
              finSum_const, Int.mul_zero]
        rw [hz]; unfold D1_MAX; omega
  have hmul := Int.mul_nonneg (show (0 : Int) ≤ (n : Int) - 3 by omega) hinner
  rw [Int.mul_add] at hmul
  have heq : ((n : Int) - 3) * (((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * D1_MAX) =
      ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 3) * D1_MAX := by ac_rfl
  rw [heq] at hmul; exact hmul

/-- Cauchy–Schwarz lower bound for `τ_0` (`Q_0 → Q_2`) across all `n`. -/
theorem flag_cs_t0_all_n {n : Nat} (S : QVertexSubset n) :
    0 ≤ sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3T0 (inducedQ4Mask S v a0 a1 a2 a3)) +
        ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * (4 * (n : Int) - 6) * D0_MAX := by
  have hc : ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * (4 * (n : Int) - 6) * D0_MAX =
      cubeSum n (fun _ => (n : Int) * ((n : Int) - 1) * (4 * (n : Int) - 6) * D0_MAX) := by
    rw [cubeSum_const]; ac_rfl
  rw [hc]; unfold sumOrientedQ4
  rw [← cubeSum_add]; apply cubeSum_nonneg; intro v
  cases hmv : S.mem v
  · have hcongr :
        finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
          if distinct4 a0 a1 a2 a3 then localVQ3T0 (inducedQ4Mask S v a0 a1 a2 a3) else 0)))) =
        finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
          if distinct4 a0 a1 a2 a3 then qMatT0_0 (flagExt0 S v a0 a1) (flagExt0 S v a2 a3) else 0)))) := by
      apply finSum_congr; intro a0; apply finSum_congr; intro a1
      apply finSum_congr; intro a2; apply finSum_congr; intro a3
      by_cases hd : distinct4 a0 a1 a2 a3
      · simp only [hd, ↓reduceIte]; rw [localVQ3T0_inducedQ4Mask, hmv]; rfl
      · simp [hd]
    rw [hcongr]
    exact masked_qf_cs_2 qMatT0_0 qMatT0_0_psd (flagExt0 S v) (fun a b => flagExt0_lt8 S v a b)
      D0_MAX (fun i hi j hj => qMatT0_0_ent_le ⟨i, hi⟩ ⟨j, hj⟩)
  · have hcongr :
        finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
          if distinct4 a0 a1 a2 a3 then localVQ3T0 (inducedQ4Mask S v a0 a1 a2 a3) else 0)))) =
        finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun a3 =>
          if distinct4 a0 a1 a2 a3 then qMatT0_1 (flagExt0 S v a0 a1) (flagExt0 S v a2 a3) else 0)))) := by
      apply finSum_congr; intro a0; apply finSum_congr; intro a1
      apply finSum_congr; intro a2; apply finSum_congr; intro a3
      by_cases hd : distinct4 a0 a1 a2 a3
      · simp only [hd, ↓reduceIte]; rw [localVQ3T0_inducedQ4Mask, hmv]; rfl
      · simp [hd]
    rw [hcongr]
    exact masked_qf_cs_2 qMatT0_1 qMatT0_1_psd (flagExt0 S v) (fun a b => flagExt0_lt8 S v a b)
      D0_MAX (fun i hi j hj => qMatT0_1_ent_le ⟨i, hi⟩ ⟨j, hj⟩)

/-- Combined `Q_4` Cauchy–Schwarz lower bound across all 11 PSD blocks (`τ_2 + τ_0 + τ_1`) for all `n ≥ 4`. -/
theorem flag_cs_q4_all_n {n : Nat} (hn : 4 ≤ n) (S : QVertexSubset n) (hFree : IsQ3VertexFree S) :
    0 ≤ sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3Term (inducedQ4Mask S v a0 a1 a2 a3)) +
        562619860366776420 * ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) := by
  have h2 := flag_cs_t2_all_n hn S hFree
  have h1 := flag_cs_t1_all_n hn S
  have h0 := flag_cs_t0_all_n S
  have hsum :
      sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3Term (inducedQ4Mask S v a0 a1 a2 a3)) =
      sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3T2 (inducedQ4Mask S v a0 a1 a2 a3)) +
      sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3T0 (inducedQ4Mask S v a0 a1 a2 a3)) +
      sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3T1 (inducedQ4Mask S v a0 a1 a2 a3)) := by
    unfold localVQ3Term
    rw [sumOrientedQ4_add, sumOrientedQ4_add]
  have hnn : (0 : Int) ≤ ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (by omega)
  have hcoef :
      ((n : Int) - 2) * D2_MAX + ((n : Int) - 3) * D1_MAX + (4 * (n : Int) - 6) * D0_MAX ≤
      562619860366776420 * ((n : Int) - 2) := by
    unfold D2_MAX D1_MAX D0_MAX; omega
  have herr := Int.mul_le_mul_of_nonneg_left hcoef hnn
  have eL : ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) *
      (((n : Int) - 2) * D2_MAX + ((n : Int) - 3) * D1_MAX + (4 * (n : Int) - 6) * D0_MAX) =
      ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * D2_MAX +
      ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 3) * D1_MAX +
      ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * (4 * (n : Int) - 6) * D0_MAX := by
    rw [Int.mul_add, Int.mul_add]
    have t1 : ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * (((n : Int) - 2) * D2_MAX) =
        ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * D2_MAX := by ac_rfl
    have t2 : ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * (((n : Int) - 3) * D1_MAX) =
        ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 3) * D1_MAX := by ac_rfl
    have t3 : ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((4 * (n : Int) - 6) * D0_MAX) =
        ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * (4 * (n : Int) - 6) * D0_MAX := by ac_rfl
    rw [t1, t2, t3]
  have eR : ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * (562619860366776420 * ((n : Int) - 2)) =
      562619860366776420 * ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) := by ac_rfl
  rw [eL, eR] at herr
  rw [hsum]; omega

/-! ## Section 5: Master All-`n` Vertex-`Q_3` Turán Density Theorems (`π_v(Q_3) ≤ 0.768994`) -/

/--
**Exact All-`n` Vertex-`Q_3` Turán Theorem (Choice-Free, Zero `Mathlib`, Zero `native_decide`)**:
For EVERY `n ≥ 4` and EVERY `Q_3`-free vertex subset `S ⊆ Q_n`:
  `10^17 * (n - 3) * |S| ≤ 76899342544564473 * (n - 3) * 2^n + 562619860366776420 * 2^n`
(i.e. `|S| / 2^n ≤ 0.76899342544564473 + 5.6262 / (n - 3)`).
-/
theorem vq3_turan_all_n_exact {n : Nat} (hn : 4 ≤ n) (S : QVertexSubset n) (hFree : IsQ3VertexFree S) :
    100000000000000000 * ((n : Int) - 3) * QVertexCount S ≤
      76899342544564473 * ((n : Int) - 3) * ((2 ^ n : Nat) : Int) +
      562619860366776420 * ((2 ^ n : Nat) : Int) := by
  have hlocal :
      sumOrientedQ4 n (fun v a0 a1 a2 a3 => q4VQ3OrbitScore (inducedQ4Mask S v a0 a1 a2 a3)) ≤
      sumOrientedQ4 n (fun _ _ _ _ _ => q4VQ3ScoreCap) := by
    apply sumOrientedQ4_le; intro v a0 a1 a2 a3 hd
    exact q4VQ3_all_free_masks_le_cap (inducedQ4Mask S v a0 a1 a2 a3)
      (inducedQ4Mask_lt_65536 S v a0 a1 a2 a3)
      (inducedQ4Mask_q3_free S hFree v a0 a1 a2 a3 hd)
  have hexpand :
      sumOrientedQ4 n (fun v a0 a1 a2 a3 => q4VQ3OrbitScore (inducedQ4Mask S v a0 a1 a2 a3)) =
      384 * (100000000000000000 * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * QVertexCount S +
             sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3Term (inducedQ4Mask S v a0 a1 a2 a3))) := by
    unfold q4VQ3OrbitScore
    rw [sumOrientedQ4_add, sumOrientedQ4_mul_right, sumOrientedQ4_popcount16, sumOrientedQ4_swap_fsum]
    have hinv :
        fsum 384 (fun g => sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3Term (b4ActMask g (inducedQ4Mask S v a0 a1 a2 a3)))) =
        384 * sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3Term (inducedQ4Mask S v a0 a1 a2 a3)) := by
      rw [fsum_congr 384 _ (fun _ => sumOrientedQ4 n (fun v a0 a1 a2 a3 => localVQ3Term (inducedQ4Mask S v a0 a1 a2 a3)))
            (fun g hg => sumOrientedQ4_b4Act_invariant S localVQ3Term g hg)]
      rw [← finSum_eq_fsum, finSum_const]; rfl
    rw [hinv, Int.mul_add]
    have hcoeff :
        16 * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * QVertexCount S * 2400000000000000000 =
        384 * (100000000000000000 * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * QVertexCount S) := by
      have h16_24 : (16 : Int) * 2400000000000000000 = 384 * 100000000000000000 := rfl
      calc 16 * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * QVertexCount S * 2400000000000000000
          = (16 * 2400000000000000000) * ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * QVertexCount S) := by ac_rfl
        _ = (384 * 100000000000000000) * ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * QVertexCount S) := by rw [h16_24]
        _ = 384 * (100000000000000000 * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * QVertexCount S) := by ac_rfl
    rw [hcoeff]
  rw [hexpand, sumOrientedQ4_const] at hlocal
  have hrhs384 :
      ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * q4VQ3ScoreCap =
      384 * (76899342544564473 * ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3)) := by
    have hcap : q4VQ3ScoreCap = 384 * 76899342544564473 := rfl
    rw [hcap]; ac_rfl
  rw [hrhs384] at hlocal
  have hsingle := le_of_mul_pos_left 384 _ _ (by decide) hlocal
  have hcs := flag_cs_q4_all_n hn S hFree
  have hcomb :
      100000000000000000 * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * QVertexCount S ≤
      76899342544564473 * ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) +
      562619860366776420 * ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) := by
    omega
  have hpos : 0 < (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have hfact :
      ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) * (100000000000000000 * ((n : Int) - 3) * QVertexCount S) ≤
      ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) *
        (76899342544564473 * ((n : Int) - 3) * ((2 ^ n : Nat) : Int) +
         562619860366776420 * ((2 ^ n : Nat) : Int)) := by
    have eL : ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) * (100000000000000000 * ((n : Int) - 3) * QVertexCount S) =
        100000000000000000 * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * QVertexCount S := by ac_rfl
    have eR : ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) *
        (76899342544564473 * ((n : Int) - 3) * ((2 ^ n : Nat) : Int) +
         562619860366776420 * ((2 ^ n : Nat) : Int)) =
        76899342544564473 * ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) +
        562619860366776420 * ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) := by
      rw [Int.mul_add]
      have t1 : ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) * (76899342544564473 * ((n : Int) - 3) * ((2 ^ n : Nat) : Int)) =
          76899342544564473 * ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) := by ac_rfl
      have t2 : ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) * (562619860366776420 * ((2 ^ n : Nat) : Int)) =
          562619860366776420 * ((2 ^ n : Nat) : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) := by ac_rfl
      rw [t1, t2]
    rw [eL, eR]; exact hcomb
  exact le_of_mul_pos_left _ _ _ hpos hfact

/--
**Clean All-`n` `768994 / 10^6` Vertex-`Q_3` Turán Theorem**:
For EVERY `n ≥ 4` and EVERY `Q_3`-free vertex subset `S ⊆ Q_n`:
  `1000000 * n * |S| ≤ 768994 * n * 2^n + 23000000 * 2^n`
(i.e. `|S| / 2^n ≤ 0.768994 + 23 / n`).
-/
theorem vq3_turan_all_n_768994 {n : Nat} (hn : 4 ≤ n) (S : QVertexSubset n) (hFree : IsQ3VertexFree S) :
    1000000 * (n : Int) * QVertexCount S ≤
      768994 * (n : Int) * ((2 ^ n : Nat) : Int) +
      23000000 * ((2 ^ n : Nat) : Int) := by
  have h := vq3_turan_all_n_exact hn S hFree
  have hn_pos : (0 : Int) < (n : Int) := by omega
  have hmul_n := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ (n : Int) by omega)
  have hpow_nn : (0 : Int) ≤ ((2 ^ n : Nat) : Int) := Int.natCast_nonneg _
  have hcoef :
      (n : Int) * (76899342544564473 * ((n : Int) - 3) + 562619860366776420) ≤
      ((n : Int) - 3) * (76899400000000000 * (n : Int) + 2300000000000000000) := by
    have h1 : (n : Int) * 76899342544564473 * ((n : Int) - 3) ≤ (n : Int) * 76899400000000000 * ((n : Int) - 3) := by
      have ha : (0 : Int) ≤ (n : Int) * ((n : Int) - 3) := Int.mul_nonneg (by omega) (by omega)
      have hb := Int.mul_le_mul_of_nonneg_left (show (76899342544564473 : Int) ≤ 76899400000000000 by decide) ha
      have e1 : (n : Int) * ((n : Int) - 3) * 76899342544564473 = (n : Int) * 76899342544564473 * ((n : Int) - 3) := by ac_rfl
      have e2 : (n : Int) * ((n : Int) - 3) * 76899400000000000 = (n : Int) * 76899400000000000 * ((n : Int) - 3) := by ac_rfl
      rw [e1, e2] at hb; exact hb
    have h2 : (n : Int) * 562619860366776420 ≤ ((n : Int) - 3) * 2300000000000000000 := by omega
    rw [Int.mul_add, Int.mul_add]
    have ea : (n : Int) * (76899342544564473 * ((n : Int) - 3)) = (n : Int) * 76899342544564473 * ((n : Int) - 3) := by ac_rfl
    have eb : ((n : Int) - 3) * (76899400000000000 * (n : Int)) = (n : Int) * 76899400000000000 * ((n : Int) - 3) := by ac_rfl
    rw [ea, eb]; omega
  have hrhs := Int.mul_le_mul_of_nonneg_right hcoef hpow_nn
  have hscale : (100000000000 * ((n : Int) - 3)) * (1000000 * (n : Int) * QVertexCount S) ≤
      (100000000000 * ((n : Int) - 3)) * (768994 * (n : Int) * ((2 ^ n : Nat) : Int) + 23000000 * ((2 ^ n : Nat) : Int)) := by
    have eL : (100000000000 * ((n : Int) - 3)) * (1000000 * (n : Int) * QVertexCount S) =
        (n : Int) * (100000000000000000 * ((n : Int) - 3) * QVertexCount S) := by
      have hm : (100000000000 : Int) * 1000000 = 100000000000000000 := rfl
      calc (100000000000 * ((n : Int) - 3)) * (1000000 * (n : Int) * QVertexCount S)
          = (100000000000 * 1000000) * ((n : Int) * ((n : Int) - 3) * QVertexCount S) := by ac_rfl
        _ = 100000000000000000 * ((n : Int) * ((n : Int) - 3) * QVertexCount S) := by rw [hm]
        _ = (n : Int) * (100000000000000000 * ((n : Int) - 3) * QVertexCount S) := by ac_rfl
    have eM : (n : Int) * (76899342544564473 * ((n : Int) - 3) * ((2 ^ n : Nat) : Int) + 562619860366776420 * ((2 ^ n : Nat) : Int)) =
        (n : Int) * (76899342544564473 * ((n : Int) - 3) + 562619860366776420) * ((2 ^ n : Nat) : Int) := by
      rw [Int.mul_add, Int.mul_add, Int.add_mul]
      have t1 : (n : Int) * (76899342544564473 * ((n : Int) - 3) * ((2 ^ n : Nat) : Int)) =
          (n : Int) * (76899342544564473 * ((n : Int) - 3)) * ((2 ^ n : Nat) : Int) := by ac_rfl
      have t2 : (n : Int) * (562619860366776420 * ((2 ^ n : Nat) : Int)) =
          (n : Int) * 562619860366776420 * ((2 ^ n : Nat) : Int) := by ac_rfl
      rw [t1, t2]
    have eR : (100000000000 * ((n : Int) - 3)) * (768994 * (n : Int) * ((2 ^ n : Nat) : Int) + 23000000 * ((2 ^ n : Nat) : Int)) =
        ((n : Int) - 3) * (76899400000000000 * (n : Int) + 2300000000000000000) * ((2 ^ n : Nat) : Int) := by
      have c1 : (100000000000 : Int) * 768994 = 76899400000000000 := rfl
      have c2 : (100000000000 : Int) * 23000000 = 2300000000000000000 := rfl
      rw [Int.mul_add, Int.mul_add, Int.add_mul]
      have t1 : (100000000000 * ((n : Int) - 3)) * (768994 * (n : Int) * ((2 ^ n : Nat) : Int)) =
          ((n : Int) - 3) * (76899400000000000 * (n : Int)) * ((2 ^ n : Nat) : Int) := by
        calc (100000000000 * ((n : Int) - 3)) * (768994 * (n : Int) * ((2 ^ n : Nat) : Int))
            = (100000000000 * 768994) * (((n : Int) - 3) * (n : Int) * ((2 ^ n : Nat) : Int)) := by ac_rfl
          _ = 76899400000000000 * (((n : Int) - 3) * (n : Int) * ((2 ^ n : Nat) : Int)) := by rw [c1]
          _ = ((n : Int) - 3) * (76899400000000000 * (n : Int)) * ((2 ^ n : Nat) : Int) := by ac_rfl
      have t2 : (100000000000 * ((n : Int) - 3)) * (23000000 * ((2 ^ n : Nat) : Int)) =
          ((n : Int) - 3) * 2300000000000000000 * ((2 ^ n : Nat) : Int) := by
        calc (100000000000 * ((n : Int) - 3)) * (23000000 * ((2 ^ n : Nat) : Int))
            = (100000000000 * 23000000) * (((n : Int) - 3) * ((2 ^ n : Nat) : Int)) := by ac_rfl
          _ = 2300000000000000000 * (((n : Int) - 3) * ((2 ^ n : Nat) : Int)) := by rw [c2]
          _ = ((n : Int) - 3) * 2300000000000000000 * ((2 ^ n : Nat) : Int) := by ac_rfl
      rw [t1, t2]
    rw [eL, eR]; rw [eM] at hmul_n; exact Int.le_trans hmul_n hrhs
  exact le_of_mul_pos_left (100000000000 * ((n : Int) - 3)) _ _ (by omega) hscale

/--
**Zero-Error Large-`n` Corollary (`768994 / 10^6`)**:
For ALL `n ≥ 9792286` and EVERY `Q_3`-free vertex subset `S ⊆ Q_n`:
  `1000000 * |S| ≤ 768994 * 2^n` (vertex density `≤ 0.768994`).
-/
theorem vq3_turan_768994_large_n {n : Nat} (hn : 9792286 ≤ n)
    (S : QVertexSubset n) (hFree : IsQ3VertexFree S) :
    1000000 * QVertexCount S ≤ 768994 * ((2 ^ n : Nat) : Int) := by
  have h := vq3_turan_all_n_exact (by omega) S hFree
  have hpow_nn : (0 : Int) ≤ ((2 ^ n : Nat) : Int) := Int.natCast_nonneg _
  have hcoef : 76899342544564473 * ((n : Int) - 3) + 562619860366776420 ≤
      76899400000000000 * ((n : Int) - 3) := by omega
  have hrhs := Int.mul_le_mul_of_nonneg_right hcoef hpow_nn
  rw [Int.add_mul] at hrhs
  have hscale : (100000000000 * ((n : Int) - 3)) * (1000000 * QVertexCount S) ≤
      (100000000000 * ((n : Int) - 3)) * (768994 * ((2 ^ n : Nat) : Int)) := by
    have eL : (100000000000 * ((n : Int) - 3)) * (1000000 * QVertexCount S) =
        100000000000000000 * ((n : Int) - 3) * QVertexCount S := by
      have c : (100000000000 : Int) * 1000000 = 100000000000000000 := rfl
      calc (100000000000 * ((n : Int) - 3)) * (1000000 * QVertexCount S)
          = (100000000000 * 1000000) * (((n : Int) - 3) * QVertexCount S) := by ac_rfl
        _ = 100000000000000000 * (((n : Int) - 3) * QVertexCount S) := by rw [c]
        _ = 100000000000000000 * ((n : Int) - 3) * QVertexCount S := by ac_rfl
    have eR : (100000000000 * ((n : Int) - 3)) * (768994 * ((2 ^ n : Nat) : Int)) =
        76899400000000000 * ((n : Int) - 3) * ((2 ^ n : Nat) : Int) := by
      have c : (100000000000 : Int) * 768994 = 76899400000000000 := rfl
      calc (100000000000 * ((n : Int) - 3)) * (768994 * ((2 ^ n : Nat) : Int))
          = (100000000000 * 768994) * (((n : Int) - 3) * ((2 ^ n : Nat) : Int)) := by ac_rfl
        _ = 76899400000000000 * (((n : Int) - 3) * ((2 ^ n : Nat) : Int)) := by rw [c]
        _ = 76899400000000000 * ((n : Int) - 3) * ((2 ^ n : Nat) : Int) := by ac_rfl
    rw [eL, eR]; exact Int.le_trans h hrhs
  exact le_of_mul_pos_left (100000000000 * ((n : Int) - 3)) _ _ (by omega) hscale

/--
**Asymptotic Rational Upper Bound Corollary (`π_v(Q_3) ≤ 76899342544564473 / 10^17`)**:
For every positive rational `p / q` strictly exceeding `76899342544564473 / 10^17`
(`76899342544564473 * q < 10^17 * p`, `q > 0`), there exists an explicit dimension threshold
`N_0 ≥ 4` such that for ALL `n ≥ N_0` and EVERY `Q_3`-free vertex subset `S ⊆ Q_n`:
  `q * |S| ≤ p * 2^n`.
-/
theorem vq3_turan_asymptotic_eps (p q : Nat) (_hq : 0 < q)
    (hgt : 76899342544564473 * (q : Int) < 100000000000000000 * (p : Int)) :
    ∃ N0 : Nat, 4 ≤ N0 ∧ ∀ {n : Nat}, N0 ≤ n → ∀ (S : QVertexSubset n), IsQ3VertexFree S →
      (q : Int) * QVertexCount S ≤ (p : Int) * ((2 ^ n : Nat) : Int) := by
  refine ⟨4 + 562619860366776420 * q, by omega, ?_⟩
  intro n hn S hFree
  have h := vq3_turan_all_n_exact (by omega) S hFree
  have hmul_q := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ (q : Int) by omega)
  have hdiff : (1 : Int) ≤ 100000000000000000 * (p : Int) - 76899342544564473 * (q : Int) := by omega
  have herr_le : (q : Int) * 562619860366776420 ≤
      (100000000000000000 * (p : Int) - 76899342544564473 * (q : Int)) * ((n : Int) - 3) := by
    have h1 : (q : Int) * 562619860366776420 ≤ 1 * ((n : Int) - 3) := by omega
    have h2 : 1 * ((n : Int) - 3) ≤
        (100000000000000000 * (p : Int) - 76899342544564473 * (q : Int)) * ((n : Int) - 3) :=
      Int.mul_le_mul_of_nonneg_right hdiff (by omega)
    exact Int.le_trans h1 h2
  have hcoef :
      (q : Int) * (76899342544564473 * ((n : Int) - 3) + 562619860366776420) ≤
      100000000000000000 * (p : Int) * ((n : Int) - 3) := by
    rw [Int.mul_add]
    rw [Int.sub_mul] at herr_le
    have e1 : (q : Int) * (76899342544564473 * ((n : Int) - 3)) =
        76899342544564473 * (q : Int) * ((n : Int) - 3) := by ac_rfl
    rw [e1]; omega
  have hpow_nn : (0 : Int) ≤ ((2 ^ n : Nat) : Int) := Int.natCast_nonneg _
  have hrhs := Int.mul_le_mul_of_nonneg_right hcoef hpow_nn
  have hscale : (100000000000000000 * ((n : Int) - 3)) * ((q : Int) * QVertexCount S) ≤
      (100000000000000000 * ((n : Int) - 3)) * ((p : Int) * ((2 ^ n : Nat) : Int)) := by
    have eL : (100000000000000000 * ((n : Int) - 3)) * ((q : Int) * QVertexCount S) =
        (q : Int) * (100000000000000000 * ((n : Int) - 3) * QVertexCount S) := by ac_rfl
    have eM : (q : Int) * (76899342544564473 * ((n : Int) - 3) * ((2 ^ n : Nat) : Int) +
          562619860366776420 * ((2 ^ n : Nat) : Int)) =
        (q : Int) * (76899342544564473 * ((n : Int) - 3) + 562619860366776420) * ((2 ^ n : Nat) : Int) := by
      rw [Int.mul_add, Int.mul_add, Int.add_mul]
      have t1 : (q : Int) * (76899342544564473 * ((n : Int) - 3) * ((2 ^ n : Nat) : Int)) =
          (q : Int) * (76899342544564473 * ((n : Int) - 3)) * ((2 ^ n : Nat) : Int) := by ac_rfl
      have t2 : (q : Int) * (562619860366776420 * ((2 ^ n : Nat) : Int)) =
          (q : Int) * 562619860366776420 * ((2 ^ n : Nat) : Int) := by ac_rfl
      rw [t1, t2]
    have eR : (100000000000000000 * ((n : Int) - 3)) * ((p : Int) * ((2 ^ n : Nat) : Int)) =
        100000000000000000 * (p : Int) * ((n : Int) - 3) * ((2 ^ n : Nat) : Int) := by ac_rfl
    rw [eL, eR]; rw [eM] at hmul_q; exact Int.le_trans hmul_q hrhs
  exact le_of_mul_pos_left (100000000000000000 * ((n : Int) - 3)) _ _ (by omega) hscale

end Op2HypercubeTuran.VQ3AllNTheorem
