-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Op2HypercubeTuran.VQ3AllNTheorem

/-!
# Kernel-Checked Non-Vacuity & Rejection Probes for `IsQ3VertexFree` and `QVertexCount`

Verifies directly in the Lean 4 kernel (`decide +kernel`) that:
1. The modular-weight subsets `S_n = {x ∈ Q_n : |x| mod 4 ≠ 0}` satisfy `IsQ3VertexFree`
   for `n = 4, 5, 6` (`S4_free`, `S5_free`, `S6_free`), with exact vertex counts `14`, `26`,
   and `48` (`S4_count`, `S5_count`, `S6_count`), achieving exact density `3 / 4` at `n = 6`
   (`S6_three_quarters`).
2. Sets containing a `Q_3`-subcube — the full cube `Q_4`, a single `Q_3`-facet (count `8`),
   and `Q_4` minus one vertex (count `15`) — are rejected (`full4_not_free`,
   `oneCube4_not_free`, `allButOne4_not_free`).
3. The headline theorem `vq3_turan_all_n_exact` instantiates cleanly on `S6` (`headline_S6`).
-/

namespace Op2HypercubeTuran.NonVacuity

open Op2HypercubeTuran
open Op2HypercubeTuran.VQ3AllNTheorem

def bit (b : Bool) : Nat := if b then 1 else 0

def wt4 (v : CubeVert 4) : Nat := bit (v 0) + bit (v 1) + bit (v 2) + bit (v 3)
def wt5 (v : CubeVert 5) : Nat := bit (v 0) + bit (v 1) + bit (v 2) + bit (v 3) + bit (v 4)
def wt6 (v : CubeVert 6) : Nat :=
  bit (v 0) + bit (v 1) + bit (v 2) + bit (v 3) + bit (v 4) + bit (v 5)

def S4 : QVertexSubset 4 := ⟨fun v => wt4 v % 4 != 0⟩
def S5 : QVertexSubset 5 := ⟨fun v => wt5 v % 4 != 0⟩
def S6 : QVertexSubset 6 := ⟨fun v => wt6 v % 4 != 0⟩

def full4 : QVertexSubset 4 := ⟨fun _ => true⟩
def oneCube4 : QVertexSubset 4 := ⟨fun v => v 3 == false⟩
def allButOne4 : QVertexSubset 4 := ⟨fun v => wt4 v != 0⟩

def mk4 (b0 b1 b2 b3 : Bool) : CubeVert 4 := fun i =>
  match i with
  | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨_ + 3, _⟩ => b3

def mk5 (b0 b1 b2 b3 b4 : Bool) : CubeVert 5 := fun i =>
  match i with
  | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨_ + 4, _⟩ => b4

def mk6 (b0 b1 b2 b3 b4 b5 : Bool) : CubeVert 6 := fun i =>
  match i with
  | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4
  | ⟨_ + 5, _⟩ => b5

theorem eta4 (v : CubeVert 4) : v = mk4 (v 0) (v 1) (v 2) (v 3) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

theorem eta5 (v : CubeVert 5) : v = mk5 (v 0) (v 1) (v 2) (v 3) (v 4) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl

theorem eta6 (v : CubeVert 6) : v = mk6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl

def cubeAt {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a b c : Fin n) : Prop :=
  S.mem v = true ∧
  S.mem (flipCoord v a) = true ∧
  S.mem (flipCoord v b) = true ∧
  S.mem (flipCoord (flipCoord v a) b) = true ∧
  S.mem (flipCoord v c) = true ∧
  S.mem (flipCoord (flipCoord v a) c) = true ∧
  S.mem (flipCoord (flipCoord v b) c) = true ∧
  S.mem (flipCoord (flipCoord (flipCoord v a) b) c) = true

instance {n : Nat} (S : QVertexSubset n) (v : CubeVert n) (a b c : Fin n) :
    Decidable (cubeAt S v a b c) := by unfold cubeAt; infer_instance

theorem free_iff {n : Nat} (S : QVertexSubset n) :
    IsQ3VertexFree S ↔ ∀ (v : CubeVert n) (a b c : Fin n), a ≠ b → a ≠ c → b ≠ c → ¬ cubeAt S v a b c :=
  Iff.rfl

theorem S4_free : IsQ3VertexFree S4 := by
  have h : ∀ (b0 b1 b2 b3 : Bool) (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
      ¬ cubeAt S4 (mk4 b0 b1 b2 b3) a b c := by decide +kernel
  intro v a b c hab hac hbc
  rw [eta4 v]
  exact h _ _ _ _ a b c hab hac hbc

theorem S5_free : IsQ3VertexFree S5 := by
  have h : ∀ (b0 b1 b2 b3 b4 : Bool) (a b c : Fin 5), a ≠ b → a ≠ c → b ≠ c →
      ¬ cubeAt S5 (mk5 b0 b1 b2 b3 b4) a b c := by decide +kernel
  intro v a b c hab hac hbc
  rw [eta5 v]
  exact h _ _ _ _ _ a b c hab hac hbc

theorem S6_free : IsQ3VertexFree S6 := by
  have h : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (a b c : Fin 6), a ≠ b → a ≠ c → b ≠ c →
      ¬ cubeAt S6 (mk6 b0 b1 b2 b3 b4 b5) a b c := by decide +kernel
  intro v a b c hab hac hbc
  rw [eta6 v]
  exact h _ _ _ _ _ _ a b c hab hac hbc

theorem S4_count : QVertexCount S4 = 14 := by decide +kernel
theorem S5_count : QVertexCount S5 = 26 := by decide +kernel
theorem S6_count : QVertexCount S6 = 48 := by decide +kernel
theorem S6_three_quarters : 4 * QVertexCount S6 = 3 * ((2 ^ 6 : Nat) : Int) := by decide +kernel

theorem full4_not_free : ¬ IsQ3VertexFree full4 := by
  intro h
  exact h (fun _ => false) 0 1 2 (by decide) (by decide) (by decide)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem oneCube4_not_free : ¬ IsQ3VertexFree oneCube4 := by
  intro h
  exact h (mk4 false false false false) 0 1 2 (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem oneCube4_count : QVertexCount oneCube4 = 8 := by decide +kernel

theorem allButOne4_not_free : ¬ IsQ3VertexFree allButOne4 := by
  intro h
  exact h (mk4 false false false true) 0 1 2 (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem allButOne4_count : QVertexCount allButOne4 = 15 := by decide +kernel

theorem headline_S6 :
    100000000000000000 * ((6 : Int) - 3) * QVertexCount S6 ≤
      76899342544564473 * ((6 : Int) - 3) * ((2 ^ 6 : Nat) : Int) +
      562619860366776420 * ((2 ^ 6 : Nat) : Int) :=
  vq3_turan_all_n_exact (n := 6) (by decide) S6 S6_free

end Op2HypercubeTuran.NonVacuity
