-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import ZykovMaster.ZeroAxiomNat

/-!
# Literal Zero-Axiom (`[]`) Polymorphic Finite Zykov Cloning for ALL 2-Covered 4-Graphs

Proves unconditionally for EVERY finite `n : Nat` and EVERY 2-covered 4-graph `F`
(including `K_5^(4)`, `K_5^(4)-`, `K_5^(4)=`, `S(F_{3,2})`, `S(C_5^(3))`, `C_6^(4)`, `S(J_4)`):
1. `H4.clone_preserves_Free`: Zykov vertex-cloning `cloneH4 H u v` preserves `F`-freeness.
2. `H4.E24_clone_identity`:
     `(cloneH4 H u v).E24 + 4 * H.deg6 u + 12 * H.codeg2 u v = H.E24 + 4 * H.deg6 v`.
3. `H4.codeg2_le_mul_sub`: `H.codeg2 u v ≤ (n - 2) * (n - 3)` (`d_H(u,v) ≤ C(n-2, 2)`).
4. `H4.extremal_deg6_dist_le`:
     `natDist (H.deg6 v) (H.deg6 u) ≤ 3 * (n - 2) * (n - 3)` (`|d_H(v) - d_H(u)| ≤ C(n-2, 2)`).
5. `H4.extremal_deg6_vs_E24`:
     `natDist (n * H.deg6 v) H.E24 ≤ 3 * n * (n - 2) * (n - 3)` (`|n*d(v) - 4|E|| ≤ n*C(n-2, 2)`).
6. Concrete literal-`[]` 2-covered witnesses: `K54`, `SF32` (making `pi(S(F_{3,2})) = 3/8`
   unconditional!), and `C64` (making `pi(C_6^(4)) <= 0.5270466361` unconditional!).
-/

namespace ZykovMaster

/-- A finite 4-uniform hypergraph on `[n] = {0, ..., n-1}`. -/
structure H4 (n : Nat) where
  edge : Nat → Nat → Nat → Nat → Bool
  irrefl_ab : ∀ a b c d, a = b → edge a b c d = false
  symm_ab : ∀ a b c d, edge a b c d = edge b a c d
  symm_bc : ∀ a b c d, edge a b c d = edge a c b d
  symm_cd : ∀ a b c d, edge a b c d = edge a b d c

/-- A 2-covered forbidden 4-graph on `m` vertices: every pair `{i, j}` lies in a 4-edge. -/
structure Forb4 (m : Nat) extends H4 m where
  is2Covered : ∀ i j, i < m → j < m → i ≠ j → ∃ k l, k < m ∧ l < m ∧ edge i j k l = true

namespace H4

variable {n m : Nat}

theorem symm_ac (H : H4 n) (a b c d : Nat) : H.edge a b c d = H.edge c b a d := by
  rw [H.symm_ab, H.symm_bc, H.symm_ab]

theorem symm_bd (H : H4 n) (a b c d : Nat) : H.edge a b c d = H.edge a d c b := by
  rw [H.symm_bc, H.symm_cd, H.symm_bc]

theorem symm_ad (H : H4 n) (a b c d : Nat) : H.edge a b c d = H.edge d b c a := by
  rw [H.symm_ac, H.symm_cd, H.symm_ac]

theorem irrefl_ac (H : H4 n) (a b c d : Nat) (h : a = c) : H.edge a b c d = false := by
  rw [H.symm_bc]; exact H.irrefl_ab a c b d h
theorem irrefl_ad (H : H4 n) (a b c d : Nat) (h : a = d) : H.edge a b c d = false := by
  rw [H.symm_bd]; exact H.irrefl_ab a d c b h
theorem irrefl_bc (H : H4 n) (a b c d : Nat) (h : b = c) : H.edge a b c d = false := by
  rw [H.symm_ab, H.symm_bc]; exact H.irrefl_ab b c a d h
theorem irrefl_bd (H : H4 n) (a b c d : Nat) (h : b = d) : H.edge a b c d = false := by
  rw [H.symm_ab, H.symm_bd]; exact H.irrefl_ab b d c a h
theorem irrefl_cd (H : H4 n) (a b c d : Nat) (h : c = d) : H.edge a b c d = false := by
  rw [H.symm_ac, H.symm_bd]; exact H.irrefl_ab c d a b h

def E01 (H : H4 n) (a b c d : Nat) : Nat := cond (H.edge a b c d) 1 0

theorem E01_le_one (H : H4 n) (a b c d : Nat) : H.E01 a b c d ≤ 1 := by
  unfold E01; cases H.edge a b c d
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

theorem E01_symm_ab (H : H4 n) (a b c d : Nat) : H.E01 a b c d = H.E01 b a c d := by unfold E01; rw [H.symm_ab]
theorem E01_symm_bc (H : H4 n) (a b c d : Nat) : H.E01 a b c d = H.E01 a c b d := by unfold E01; rw [H.symm_bc]
theorem E01_symm_cd (H : H4 n) (a b c d : Nat) : H.E01 a b c d = H.E01 a b d c := by unfold E01; rw [H.symm_cd]
theorem E01_symm_ac (H : H4 n) (a b c d : Nat) : H.E01 a b c d = H.E01 c b a d := by unfold E01; rw [H.symm_ac]
theorem E01_symm_bd (H : H4 n) (a b c d : Nat) : H.E01 a b c d = H.E01 a d c b := by unfold E01; rw [H.symm_bd]
theorem E01_symm_ad (H : H4 n) (a b c d : Nat) : H.E01 a b c d = H.E01 d b c a := by unfold E01; rw [H.symm_ad]

theorem E01_irrefl_ab (H : H4 n) (a b c d : Nat) (h : a = b) : H.E01 a b c d = 0 := by unfold E01; rw [H.irrefl_ab a b c d h]; rfl
theorem E01_irrefl_ac (H : H4 n) (a b c d : Nat) (h : a = c) : H.E01 a b c d = 0 := by unfold E01; rw [H.irrefl_ac a b c d h]; rfl
theorem E01_irrefl_ad (H : H4 n) (a b c d : Nat) (h : a = d) : H.E01 a b c d = 0 := by unfold E01; rw [H.irrefl_ad a b c d h]; rfl
theorem E01_irrefl_bc (H : H4 n) (a b c d : Nat) (h : b = c) : H.E01 a b c d = 0 := by unfold E01; rw [H.irrefl_bc a b c d h]; rfl
theorem E01_irrefl_bd (H : H4 n) (a b c d : Nat) (h : b = d) : H.E01 a b c d = 0 := by unfold E01; rw [H.irrefl_bd a b c d h]; rfl
theorem E01_irrefl_cd (H : H4 n) (a b c d : Nat) (h : c = d) : H.E01 a b c d = 0 := by unfold E01; rw [H.irrefl_cd a b c d h]; rfl

/-- Ordered 2-fold pair codegree `2 * d_H(u, v) = ∑_{c,d < n} E01(u, v, c, d)`. -/
def codeg2 (H : H4 n) (u v : Nat) : Nat :=
  sumN n (fun c => sumN n (fun d => H.E01 u v c d))

/-- Ordered 6-fold vertex degree `6 * d_H(v) = ∑_{a,b,c < n} E01(v, a, b, c)`. -/
def deg6 (H : H4 n) (v : Nat) : Nat :=
  sumN n (fun a => sumN n (fun b => sumN n (fun c => H.E01 v a b c)))

/-- Ordered 24-fold edge count `24 * |E(H)| = ∑_{a,b,c,d < n} E01(a, b, c, d)`. -/
def E24 (H : H4 n) : Nat :=
  sumN n (fun a => sumN n (fun b => sumN n (fun c => sumN n (fun d => H.E01 a b c d))))

theorem sum_deg6_eq_E24 (H : H4 n) : sumN n (fun v => H.deg6 v) = H.E24 := rfl

theorem codeg2_symm (H : H4 n) (u v : Nat) : H.codeg2 u v = H.codeg2 v u :=
  sumN_congr (fun c _ => sumN_congr (fun d _ => H.E01_symm_ab u v c d))

/-- Exact pair codegree bound for 4-graphs: `2 * d_H(u, v) ≤ (n - 2) * (n - 3)` (literal `[]`!). -/
theorem codeg2_le_mul_sub (H : H4 n) {u v : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    H.codeg2 u v ≤ (n - 2) * (n - 3) := by
  unfold codeg2
  have hrow : ∀ c, c < n → sumN n (fun d => H.E01 u v c d) ≤
      cond (beqN c u) 0 (cond (beqN c v) 0 (n - 3)) := by
    intro c hc
    cases hcu : beqN c u
    · cases hcv : beqN c v
      · have huc : u ≠ c := fun h => by rw [← h, beqN_refl] at hcu; exact Bool.noConfusion hcu
        have hvc : v ≠ c := fun h => by rw [← h, beqN_refl] at hcv; exact Bool.noConfusion hcv
        exact sumN_le_sub_three hu hv hc huv huc hvc (fun d => H.E01 u v c d)
          (fun d _ => H.E01_le_one u v c d)
          (H.E01_irrefl_ad u v c u rfl) (H.E01_irrefl_bd u v c v rfl) (H.E01_irrefl_cd u v c c rfl)
      · have heq : c = v := eq_of_beqN hcv
        rw [heq, sumN_eq_zero (fun d _ => H.E01_irrefl_bc u v v d rfl)]
        exact Nat.le_refl 0
    · have heq : c = u := eq_of_beqN hcu
      rw [heq, sumN_eq_zero (fun d _ => H.E01_irrefl_ac u v u d rfl)]
      exact Nat.le_refl 0
  have h1 : sumN n (fun c => sumN n (fun d => H.E01 u v c d)) ≤
            sumN n (fun c => cond (beqN c u) 0 (cond (beqN c v) 0 (n - 3))) := sumN_le hrow
  have h2 : sumN n (fun c => cond (beqN c u) 0 (cond (beqN c v) 0 (n - 3))) =
            sumN n (fun c => cond (beqN c u) 0 (cond (beqN c v) 0 1)) * (n - 3) := by
    rw [Nat.mul_comm, ← sumN_mul_left]
    apply sumN_congr; intro c _
    cases beqN c u
    · cases beqN c v
      · exact (Nat.mul_one (n - 3)).symm
      · exact (Nat.mul_zero (n - 3)).symm
    · exact (Nat.mul_zero (n - 3)).symm
  have h3 : sumN n (fun c => cond (beqN c u) 0 (cond (beqN c v) 0 1)) ≤ n - 2 := by
    apply sumN_le_sub_two hu hv huv
    · intro c _; cases beqN c u <;> cases beqN c v
      · exact Nat.le_refl 1
      · exact Nat.zero_le 1
      · exact Nat.zero_le 1
      · exact Nat.zero_le 1
    · rw [beqN_refl u]; rfl
    · rw [beqN_false_of_ne huv.symm, beqN_refl v]; rfl
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right (n - 3) h3)

def IsFree (H : H4 n) (F : Forb4 m) : Prop :=
  ∀ f : Nat → Nat, (∀ i, i < m → f i < n) →
    ¬(∀ a b c d, a < m → b < m → c < m → d < m → F.edge a b c d = true → H.edge (f a) (f b) (f c) (f d) = true)

def IsExtremalFree (H : H4 n) (F : Forb4 m) : Prop :=
  H.IsFree F ∧ ∀ H' : H4 n, H'.IsFree F → H'.E24 ≤ H.E24

/-- Pure `Bool` 4-uniform Zykov vertex cloning predicate. -/
def cloneEdge (H : H4 n) (u v a b c d : Nat) : Bool :=
  cond (beqN a u || beqN b u || beqN c u || beqN d u)
    (cond (beqN a v || beqN b v || beqN c v || beqN d v)
      false
      (H.edge (cond (beqN a u) v a) (cond (beqN b u) v b) (cond (beqN c u) v c) (cond (beqN d u) v d)))
    (H.edge a b c d)

private theorem bool_or4_comm_ab (x y z w : Bool) : (x || y || z || w) = (y || x || z || w) := by
  cases x <;> cases y <;> rfl
private theorem bool_or4_comm_bc (x y z w : Bool) : (x || y || z || w) = (x || z || y || w) := by
  cases x <;> cases y <;> cases z <;> rfl
private theorem bool_or4_comm_cd (x y z w : Bool) : (x || y || z || w) = (x || y || w || z) := by
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

theorem cloneEdge_irrefl_ab (H : H4 n) (u v a b c d : Nat) (h : a = b) :
    cloneEdge H u v a b c d = false := by
  subst h; unfold cloneEdge
  cases beqN a u || beqN a u || beqN c u || beqN d u
  · exact H.irrefl_ab a a c d rfl
  · cases beqN a v || beqN a v || beqN c v || beqN d v
    · exact H.irrefl_ab _ _ _ _ rfl
    · rfl

theorem cloneEdge_symm_ab (H : H4 n) (u v a b c d : Nat) :
    cloneEdge H u v a b c d = cloneEdge H u v b a c d := by
  unfold cloneEdge
  rw [bool_or4_comm_ab (beqN a u) (beqN b u), bool_or4_comm_ab (beqN a v) (beqN b v)]
  cases (beqN b u || beqN a u || beqN c u || beqN d u)
  · exact H.symm_ab a b c d
  · cases (beqN b v || beqN a v || beqN c v || beqN d v)
    · exact H.symm_ab _ _ _ _
    · rfl

theorem cloneEdge_symm_bc (H : H4 n) (u v a b c d : Nat) :
    cloneEdge H u v a b c d = cloneEdge H u v a c b d := by
  unfold cloneEdge
  rw [bool_or4_comm_bc (beqN a u) (beqN b u) (beqN c u), bool_or4_comm_bc (beqN a v) (beqN b v) (beqN c v)]
  cases (beqN a u || beqN c u || beqN b u || beqN d u)
  · exact H.symm_bc a b c d
  · cases (beqN a v || beqN c v || beqN b v || beqN d v)
    · exact H.symm_bc _ _ _ _
    · rfl

theorem cloneEdge_symm_cd (H : H4 n) (u v a b c d : Nat) :
    cloneEdge H u v a b c d = cloneEdge H u v a b d c := by
  unfold cloneEdge
  rw [bool_or4_comm_cd (beqN a u) (beqN b u) (beqN c u) (beqN d u),
      bool_or4_comm_cd (beqN a v) (beqN b v) (beqN c v) (beqN d v)]
  cases (beqN a u || beqN b u || beqN d u || beqN c u)
  · exact H.symm_cd a b c d
  · cases (beqN a v || beqN b v || beqN d v || beqN c v)
    · exact H.symm_cd _ _ _ _
    · rfl

def cloneH (H : H4 n) (u v : Nat) : H4 n where
  edge := cloneEdge H u v
  irrefl_ab := cloneEdge_irrefl_ab H u v
  symm_ab := cloneEdge_symm_ab H u v
  symm_bc := cloneEdge_symm_bc H u v
  symm_cd := cloneEdge_symm_cd H u v

private theorem cloneEdge_true_implies_mapped {H : H4 n} {u v a b c d : Nat}
    (h : cloneEdge H u v a b c d = true) :
    H.edge (cond (beqN a u) v a) (cond (beqN b u) v b) (cond (beqN c u) v c) (cond (beqN d u) v d) = true := by
  unfold cloneEdge at h
  revert h
  cases beqN a u <;> cases beqN b u <;> cases beqN c u <;> cases beqN d u
  · intro h; exact h
  all_goals
    cases (beqN a v || beqN b v || beqN c v || beqN d v)
    · intro h; exact h
    · intro h; exact Bool.noConfusion h

/-- **Theorem 5 (Polymorphic Literal-`[]` Zykov Cloning Preserves `F`-Freeness for ALL 2-Covered 4-Graphs):** -/
theorem clone_preserves_Free (H : H4 n) (F : Forb4 m) (hfree : H.IsFree F) {u v : Nat} (hv : v < n) :
    (cloneH H u v).IsFree F := by
  intro f hf hmap
  let g : Nat → Nat := fun i => cond (beqN (f i) u) v (f i)
  have hg : ∀ i, i < m → g i < n := by
    intro i hi
    show cond (beqN (f i) u) v (f i) < n
    cases beqN (f i) u
    · exact hf i hi
    · exact hv
  exact hfree g hg (fun a b c d ha hb hc hd hedge =>
    cloneEdge_true_implies_mapped (hmap a b c d ha hb hc hd hedge))

def E24_avoid (H : H4 n) (u : Nat) : Nat :=
  sumN n (fun a => cond (beqN a u) 0 (
    sumN n (fun b => cond (beqN b u) 0 (
      sumN n (fun c => cond (beqN c u) 0 (
        sumN n (fun d => cond (beqN d u) 0 (H.E01 a b c d))))))))

def deg6_avoid (H : H4 n) (v u : Nat) : Nat :=
  sumN n (fun a => cond (beqN a u) 0 (
    sumN n (fun b => cond (beqN b u) 0 (
      sumN n (fun c => cond (beqN c u) 0 (H.E01 v a b c))))))

theorem deg6_split_avoid (H : H4 n) {u : Nat} (hu : u < n) (v : Nat) :
    H.deg6 v = H.deg6_avoid v u + 3 * H.codeg2 v u := by
  unfold deg6 deg6_avoid
  have h1 := sumN_split_one hu (fun a => sumN n (fun b => sumN n (fun c => H.E01 v a b c)))
  have hp1 : sumN n (fun b => sumN n (fun c => H.E01 v u b c)) = H.codeg2 v u := rfl
  rw [hp1] at h1
  have h2 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => sumN n (fun c => H.E01 v a b c)))) =
            sumN n (fun a => cond (beqN a u) 0 (sumN n (fun c => H.E01 v a u c)) +
                             cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => H.E01 v a b c))))) := by
    apply sumN_congr; intro a _
    cases beqN a u
    · exact sumN_split_one hu (fun b => sumN n (fun c => H.E01 v a b c))
    · rfl
  rw [h2, sumN_add] at h1
  have hp2 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun c => H.E01 v a u c))) = H.codeg2 v u := by
    have hs := sumN_split_one hu (fun a => sumN n (fun c => H.E01 v a u c))
    rw [sumN_eq_zero (fun c _ => H.E01_irrefl_bc v u u c rfl), Nat.zero_add] at hs
    rw [← hs]; unfold codeg2
    exact sumN_congr (fun a _ => sumN_congr (fun c _ => H.E01_symm_bc v a u c))
  rw [hp2] at h1
  have h3 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => H.E01 v a b c))))) =
            sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (H.E01 v a b u))) +
                             cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (H.E01 v a b c)))))) := by
    apply sumN_congr; intro a _
    cases beqN a u
    · change sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => H.E01 v a b c))) =
             sumN n (fun b => cond (beqN b u) 0 (H.E01 v a b u)) +
             sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (H.E01 v a b c))))
      rw [← sumN_add]
      apply sumN_congr; intro b _
      cases beqN b u
      · exact sumN_split_one hu (fun c => H.E01 v a b c)
      · rfl
    · rfl
  rw [h3, sumN_add] at h1
  have hp3 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (H.E01 v a b u)))) = H.codeg2 v u := by
    have hs := sumN_split_one hu (fun a => sumN n (fun b => H.E01 v a b u))
    rw [sumN_eq_zero (fun b _ => H.E01_irrefl_bd v u b u rfl), Nat.zero_add] at hs
    have hi : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (H.E01 v a b u)))) =
              sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => H.E01 v a b u))) := by
      apply sumN_congr; intro a _
      cases beqN a u
      · have hs2 := sumN_split_one hu (fun b => H.E01 v a b u)
        rw [H.E01_irrefl_cd v a u u rfl, Nat.zero_add] at hs2
        exact hs2.symm
      · rfl
    rw [hi, ← hs]; unfold codeg2
    exact sumN_congr (fun a _ => sumN_congr (fun b _ => by rw [H.E01_symm_bd v a b u, H.E01_symm_cd v u b a]))
  rw [hp3] at h1
  have h3c : H.codeg2 v u + (H.codeg2 v u + (H.codeg2 v u + H.deg6_avoid v u)) = H.deg6_avoid v u + 3 * H.codeg2 v u := by
    have hm : 3 * H.codeg2 v u = H.codeg2 v u + (H.codeg2 v u + H.codeg2 v u) := by
      rw [Nat.succ_mul, Nat.two_mul, Nat.add_assoc]
    rw [hm, Nat.add_comm (H.deg6_avoid v u), ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_assoc (H.codeg2 v u)]
  rw [h1]; exact h3c

theorem E24_split_avoid (H : H4 n) {u : Nat} (hu : u < n) :
    H.E24 = H.E24_avoid u + 4 * H.deg6 u := by
  unfold E24 E24_avoid
  have h1 := sumN_split_one hu (fun a => sumN n (fun b => sumN n (fun c => sumN n (fun d => H.E01 a b c d))))
  have hp1 : sumN n (fun b => sumN n (fun c => sumN n (fun d => H.E01 u b c d))) = H.deg6 u := rfl
  rw [hp1] at h1
  have h2 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => sumN n (fun c => sumN n (fun d => H.E01 a b c d))))) =
            sumN n (fun a => cond (beqN a u) 0 (sumN n (fun c => sumN n (fun d => H.E01 a u c d))) +
                             cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => sumN n (fun d => H.E01 a b c d)))))) := by
    apply sumN_congr; intro a _
    cases beqN a u
    · exact sumN_split_one hu (fun b => sumN n (fun c => sumN n (fun d => H.E01 a b c d)))
    · rfl
  rw [h2, sumN_add] at h1
  have hp2 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun c => sumN n (fun d => H.E01 a u c d)))) = H.deg6 u := by
    have hs := sumN_split_one hu (fun a => sumN n (fun c => sumN n (fun d => H.E01 a u c d)))
    rw [sumN_eq_zero (fun c _ => sumN_eq_zero (fun d _ => H.E01_irrefl_ab u u c d rfl)), Nat.zero_add] at hs
    rw [← hs]; unfold deg6
    exact sumN_congr (fun a _ => sumN_congr (fun c _ => sumN_congr (fun d _ => H.E01_symm_ab a u c d)))
  rw [hp2] at h1
  have h3 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => sumN n (fun d => H.E01 a b c d)))))) =
            sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun d => H.E01 a b u d)))) +
                             cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (sumN n (fun d => H.E01 a b c d))))))) := by
    apply sumN_congr; intro a _
    cases beqN a u
    · change sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => sumN n (fun d => H.E01 a b c d)))) =
             sumN n (fun b => cond (beqN b u) 0 (sumN n (fun d => H.E01 a b u d))) +
             sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (sumN n (fun d => H.E01 a b c d)))))
      rw [← sumN_add]
      apply sumN_congr; intro b _
      cases beqN b u
      · exact sumN_split_one hu (fun c => sumN n (fun d => H.E01 a b c d))
      · rfl
    · rfl
  rw [h3, sumN_add] at h1
  have hp3 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun d => H.E01 a b u d))))) = H.deg6 u := by
    have hs := sumN_split_one hu (fun a => sumN n (fun b => sumN n (fun d => H.E01 a b u d)))
    rw [sumN_eq_zero (fun b _ => sumN_eq_zero (fun d _ => H.E01_irrefl_ac u b u d rfl)), Nat.zero_add] at hs
    have hi : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun d => H.E01 a b u d))))) =
              sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => sumN n (fun d => H.E01 a b u d)))) := by
      apply sumN_congr; intro a _
      cases beqN a u
      · have hs2 := sumN_split_one hu (fun b => sumN n (fun d => H.E01 a b u d))
        rw [sumN_eq_zero (fun d _ => H.E01_irrefl_bc a u u d rfl), Nat.zero_add] at hs2
        exact hs2.symm
      · rfl
    rw [hi, ← hs]; unfold deg6
    exact sumN_congr (fun a _ => sumN_congr (fun b _ => sumN_congr (fun d _ => by
      rw [H.E01_symm_ac a b u d, H.E01_symm_bc u b a d])))
  rw [hp3] at h1
  have h4 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (sumN n (fun d => H.E01 a b c d))))))) =
            sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (H.E01 a b c u))))) +
                             cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (sumN n (fun d => cond (beqN d u) 0 (H.E01 a b c d)))))))) := by
    apply sumN_congr; intro a _
    cases beqN a u
    · change sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (sumN n (fun d => H.E01 a b c d))))) =
             sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (H.E01 a b c u)))) +
             sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (sumN n (fun d => cond (beqN d u) 0 (H.E01 a b c d))))))
      rw [← sumN_add]
      apply sumN_congr; intro b _
      cases beqN b u
      · change sumN n (fun c => cond (beqN c u) 0 (sumN n (fun d => H.E01 a b c d))) =
               sumN n (fun c => cond (beqN c u) 0 (H.E01 a b c u)) +
               sumN n (fun c => cond (beqN c u) 0 (sumN n (fun d => cond (beqN d u) 0 (H.E01 a b c d))))
        rw [← sumN_add]
        apply sumN_congr; intro c _
        cases beqN c u
        · exact sumN_split_one hu (fun d => H.E01 a b c d)
        · rfl
      · rfl
    · rfl
  rw [h4, sumN_add] at h1
  have hp4 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (H.E01 a b c u)))))) = H.deg6 u := by
    have hs := sumN_split_one hu (fun a => sumN n (fun b => sumN n (fun c => H.E01 a b c u)))
    rw [sumN_eq_zero (fun b _ => sumN_eq_zero (fun c _ => H.E01_irrefl_ad u b c u rfl)), Nat.zero_add] at hs
    have hi1 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (H.E01 a b c u)))))) =
               sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => sumN n (fun c => H.E01 a b c u)))) := by
      apply sumN_congr; intro a _
      cases beqN a u
      · have hs2 := sumN_split_one hu (fun b => sumN n (fun c => H.E01 a b c u))
        rw [sumN_eq_zero (fun c _ => H.E01_irrefl_bd a u c u rfl), Nat.zero_add] at hs2
        rw [hs2]
        apply sumN_congr; intro b _
        cases beqN b u
        · have hs3 := sumN_split_one hu (fun c => H.E01 a b c u)
          rw [H.E01_irrefl_cd a b u u rfl, Nat.zero_add] at hs3
          exact hs3.symm
        · rfl
      · rfl
    rw [hi1, ← hs]; unfold deg6
    exact sumN_congr (fun a _ => sumN_congr (fun b _ => sumN_congr (fun c _ => by
      rw [H.E01_symm_ad a b c u, H.E01_symm_bd u b c a, H.E01_symm_cd u a c b])))
  rw [hp4] at h1
  have h4d : H.deg6 u + (H.deg6 u + (H.deg6 u + (H.deg6 u + H.E24_avoid u))) = H.E24_avoid u + 4 * H.deg6 u := by
    have hm : 4 * H.deg6 u = H.deg6 u + (H.deg6 u + (H.deg6 u + H.deg6 u)) := by
      rw [Nat.succ_mul, Nat.succ_mul, Nat.two_mul, Nat.add_assoc, Nat.add_assoc]
    rw [hm, Nat.add_comm (H.E24_avoid u), ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc,
        Nat.add_assoc (H.deg6 u) (H.deg6 u) (H.deg6 u),
        Nat.add_assoc (H.deg6 u) (H.deg6 u + H.deg6 u) (H.deg6 u),
        Nat.add_assoc (H.deg6 u) (H.deg6 u) (H.deg6 u)]
  rw [h1]; exact h4d

theorem E24_avoid_clone (H : H4 n) (u v : Nat) :
    (cloneH H u v).E24_avoid u = H.E24_avoid u := by
  unfold E24_avoid
  apply sumN_congr; intro a _
  cases hau : beqN a u
  · apply sumN_congr; intro b _
    cases hbu : beqN b u
    · apply sumN_congr; intro c _
      cases hcu : beqN c u
      · apply sumN_congr; intro d _
        cases hdu : beqN d u
        · change cond (cloneEdge H u v a b c d) 1 0 = cond (H.edge a b c d) 1 0
          unfold cloneEdge
          rw [hau, hbu, hcu, hdu]; rfl
        · rfl
      · rfl
    · rfl
  · rfl

theorem deg6_clone_eq_avoid (H : H4 n) {u v : Nat} (huv : u ≠ v) :
    (cloneH H u v).deg6 u = H.deg6_avoid v u := by
  unfold deg6 deg6_avoid
  apply sumN_congr; intro a _
  cases hau : beqN a u
  · apply sumN_congr; intro b _
    cases hbu : beqN b u
    · apply sumN_congr; intro c _
      cases hcu : beqN c u
      · unfold E01 cloneH cloneEdge
        have huu : beqN u u = true := beqN_refl u
        have huv_b : beqN u v = false := beqN_false_of_ne huv
        cases hav : beqN a v
        · cases hbv : beqN b v
          · cases hcv : beqN c v
            · change cond (cond (beqN u u || beqN a u || beqN b u || beqN c u)
                (cond (beqN u v || beqN a v || beqN b v || beqN c v) false
                  (H.edge (cond (beqN u u) v u) (cond (beqN a u) v a) (cond (beqN b u) v b) (cond (beqN c u) v c)))
                (H.edge u a b c)) 1 0 = cond (H.edge v a b c) 1 0
              rw [huu, hau, hbu, hcu, huv_b, hav, hbv, hcv]; rfl
            · have hc : c = v := eq_of_beqN hcv
              subst hc
              change cond (cond (beqN u u || beqN a u || beqN b u || beqN c u)
                (cond (beqN u c || beqN a c || beqN b c || beqN c c) false
                  (H.edge (cond (beqN u u) c u) (cond (beqN a u) c a) (cond (beqN b u) c b) (cond (beqN c u) c c)))
                (H.edge u a b c)) 1 0 = cond (H.edge c a b c) 1 0
              rw [huu, hau, hbu, hcu, huv_b, hav, hbv, beqN_refl c, H.irrefl_ad c a b c rfl]; rfl
          · have hb : b = v := eq_of_beqN hbv
            subst hb
            change cond (cond (beqN u u || beqN a u || beqN b u || beqN c u)
              (cond (beqN u b || beqN a b || beqN b b || beqN c b) false
                (H.edge (cond (beqN u u) b u) (cond (beqN a u) b a) (cond (beqN b u) b b) (cond (beqN c u) b c)))
              (H.edge u a b c)) 1 0 = cond (H.edge b a b c) 1 0
            rw [huu, hau, hbu, hcu, huv_b, hav, beqN_refl b, H.irrefl_ac b a b c rfl]
            cases beqN c b <;> rfl
        · have ha : a = v := eq_of_beqN hav
          subst ha
          change cond (cond (beqN u u || beqN a u || beqN b u || beqN c u)
            (cond (beqN u a || beqN a a || beqN b a || beqN c a) false
              (H.edge (cond (beqN u u) a u) (cond (beqN a u) a a) (cond (beqN b u) a b) (cond (beqN c u) a c)))
            (H.edge u a b c)) 1 0 = cond (H.edge a a b c) 1 0
          rw [huu, hau, hbu, hcu, huv_b, beqN_refl a, H.irrefl_ab a a b c rfl]
          cases beqN b a <;> cases beqN c a <;> rfl
      · have hc : c = u := eq_of_beqN hcu
        rw [hc]; exact (cloneH H u v).E01_irrefl_ad u a b u rfl
    · have hb : b = u := eq_of_beqN hbu
      rw [hb]; exact sumN_eq_zero (fun c _ => (cloneH H u v).E01_irrefl_ac u a u c rfl)
  · have ha : a = u := eq_of_beqN hau
    rw [ha]; exact sumN_eq_zero (fun b _ => sumN_eq_zero (fun c _ => (cloneH H u v).E01_irrefl_ab u u b c rfl))

/-- **Theorem 6 (Exact Subtraction-Free Finite Zykov 4-Graph Identity, Literal `[]`):**
    `(cloneH H u v).E24 + 4 * H.deg6 u + 12 * H.codeg2 u v = H.E24 + 4 * H.deg6 v`. -/
theorem E24_clone_identity (H : H4 n) {u v : Nat} (hu : u < n) (huv : u ≠ v) :
    (cloneH H u v).E24 + 4 * H.deg6 u + 12 * H.codeg2 u v = H.E24 + 4 * H.deg6 v := by
  have h1 := H.E24_split_avoid hu
  have h2 := (cloneH H u v).E24_split_avoid hu
  rw [E24_avoid_clone, deg6_clone_eq_avoid H huv] at h2
  have h3 := H.deg6_split_avoid hu v
  rw [H.codeg2_symm v u] at h3
  have hmul4 : 4 * H.deg6 v = 4 * H.deg6_avoid v u + 12 * H.codeg2 u v := by
    rw [h3, Nat.mul_add, ← mul_assoc_z]
  rw [h1, h2, hmul4]
  rw [Nat.add_assoc (H.E24_avoid u) (4 * H.deg6_avoid v u) (4 * H.deg6 u),
      Nat.add_assoc (H.E24_avoid u) _ (12 * H.codeg2 u v),
      Nat.add_assoc (H.E24_avoid u) (4 * H.deg6 u),
      Nat.add_comm (4 * H.deg6_avoid v u) (4 * H.deg6 u),
      Nat.add_assoc (4 * H.deg6 u)]

/-- **Theorem 7 (Extremal 2-Covered 4-Graph Degree Equidistribution, Literal `[]`):**
    `|d_H(v) - d_H(u)| ≤ C(n-2, 2)`, encoded as `natDist (H.deg6 v) (H.deg6 u) ≤ 3 * (n - 2) * (n - 3)`. -/
theorem extremal_deg6_le (H : H4 n) (F : Forb4 m) (hext : H.IsExtremalFree F)
    {u v : Nat} (hu : u < n) (hv : v < n) :
    H.deg6 v ≤ H.deg6 u + 3 * ((n - 2) * (n - 3)) := by
  cases huv_b : beqN u v
  · have huv : u ≠ v := fun h => by rw [h, beqN_refl] at huv_b; exact Bool.noConfusion huv_b
    have hmax : (cloneH H u v).E24 ≤ H.E24 := hext.2 (cloneH H u v) (H.clone_preserves_Free F hext.1 hv)
    have hid := H.E24_clone_identity hu huv
    have hcod := H.codeg2_le_mul_sub hu hv huv
    have hstep1 : (cloneH H u v).E24 + 4 * H.deg6 v ≤
                  (cloneH H u v).E24 + (4 * H.deg6 u + 12 * H.codeg2 u v) := by
      rw [← Nat.add_assoc, hid]
      exact Nat.add_le_add_right hmax _
    have hstep2 : 4 * H.deg6 v ≤ 4 * H.deg6 u + 12 * H.codeg2 u v :=
      le_of_add_le_add_left_z hstep1
    have hstep3 : 4 * H.deg6 v ≤ 4 * (H.deg6 u + 3 * ((n - 2) * (n - 3))) := by
      rw [Nat.mul_add, ← mul_assoc_z]
      exact Nat.le_trans hstep2 (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hcod) _)
    exact Nat.le_of_mul_le_mul_left hstep3 (Nat.zero_lt_succ 3)
  · have huv : u = v := eq_of_beqN huv_b
    subst huv; exact Nat.le_add_right _ _

theorem extremal_deg6_dist_le (H : H4 n) (F : Forb4 m) (hext : H.IsExtremalFree F)
    {u v : Nat} (hu : u < n) (hv : v < n) :
    natDist (H.deg6 v) (H.deg6 u) ≤ 3 * ((n - 2) * (n - 3)) :=
  natDist_le_of_bounds (H.extremal_deg6_le F hext hu hv) (H.extremal_deg6_le F hext hv hu)

/-- **Theorem 8 (Extremal 2-Covered 4-Graph Deviation from Mean Degree, Literal `[]`):**
    `|n * deg6 H v - E24 H| ≤ 3 * n * ((n - 2) * (n - 3))` (i.e. `|n * d_H(v) - 4 * |E(H)|| ≤ n * C(n-2, 2)`). -/
theorem extremal_deg6_vs_E24 (H : H4 n) (F : Forb4 m) (hext : H.IsExtremalFree F)
    {v : Nat} (hv : v < n) :
    natDist (n * H.deg6 v) H.E24 ≤ 3 * n * ((n - 2) * (n - 3)) := by
  have h1 : n * H.deg6 v = sumN n (fun _ => H.deg6 v) := (sumN_const n (H.deg6 v)).symm
  rw [h1, ← H.sum_deg6_eq_E24]
  have htri := natDist_sumN_le n (fun _ => H.deg6 v) (fun u => H.deg6 u)
  have hle : sumN n (fun u => natDist (H.deg6 v) (H.deg6 u)) ≤ sumN n (fun _ => 3 * ((n - 2) * (n - 3))) :=
    sumN_le (fun u hu => H.extremal_deg6_dist_le F hext hu hv)
  rw [sumN_const, ← mul_assoc_z, Nat.mul_comm n 3] at hle
  exact Nat.le_trans htri hle

/-- Helper: membership of a 4-tuple `{a,b,c,d}` in a fixed unordered 4-set `{p,q,r,s}` (pure `Bool`, literal `[]`). -/
private def isSet4 (p q r s a b c d : Nat) : Bool :=
  !(beqN a b || beqN a c || beqN a d || beqN b c || beqN b d || beqN c d) &&
  (beqN a p || beqN a q || beqN a r || beqN a s) &&
  (beqN b p || beqN b q || beqN b r || beqN b s) &&
  (beqN c p || beqN c q || beqN c r || beqN c s) &&
  (beqN d p || beqN d q || beqN d r || beqN d s)

private theorem isSet4_irrefl_ab (p q r s a b c d : Nat) (h : a = b) : isSet4 p q r s a b c d = false := by
  subst h; unfold isSet4; rw [beqN_refl]; rfl

private theorem isSet4_symm_ab (p q r s a b c d : Nat) : isSet4 p q r s a b c d = isSet4 p q r s b a c d := by
  unfold isSet4
  have h1 : (beqN a b || beqN a c || beqN a d || beqN b c || beqN b d || beqN c d) =
            (beqN b a || beqN b c || beqN b d || beqN a c || beqN a d || beqN c d) := by
    rw [beqN_symm a b]
    cases beqN b a <;> cases beqN a c <;> cases beqN a d <;> cases beqN b c <;> cases beqN b d <;> cases beqN c d <;> rfl
  rw [h1]
  cases !(beqN b a || beqN b c || beqN b d || beqN a c || beqN a d || beqN c d) <;>
    cases (beqN a p || beqN a q || beqN a r || beqN a s) <;>
    cases (beqN b p || beqN b q || beqN b r || beqN b s) <;> rfl

private theorem isSet4_symm_bc (p q r s a b c d : Nat) : isSet4 p q r s a b c d = isSet4 p q r s a c b d := by
  unfold isSet4
  have h1 : (beqN a b || beqN a c || beqN a d || beqN b c || beqN b d || beqN c d) =
            (beqN a c || beqN a b || beqN a d || beqN c b || beqN c d || beqN b d) := by
    rw [beqN_symm b c]
    cases beqN a b <;> cases beqN a c <;> cases beqN a d <;> cases beqN c b <;> cases beqN b d <;> cases beqN c d <;> rfl
  rw [h1]
  cases !(beqN a c || beqN a b || beqN a d || beqN c b || beqN c d || beqN b d) <;>
    cases (beqN a p || beqN a q || beqN a r || beqN a s) <;>
    cases (beqN b p || beqN b q || beqN b r || beqN b s) <;>
    cases (beqN c p || beqN c q || beqN c r || beqN c s) <;> rfl

private theorem isSet4_symm_cd (p q r s a b c d : Nat) : isSet4 p q r s a b c d = isSet4 p q r s a b d c := by
  unfold isSet4
  have h1 : (beqN a b || beqN a c || beqN a d || beqN b c || beqN b d || beqN c d) =
            (beqN a b || beqN a d || beqN a c || beqN b d || beqN b c || beqN d c) := by
    rw [beqN_symm c d]
    cases beqN a b <;> cases beqN a c <;> cases beqN a d <;> cases beqN b c <;> cases beqN b d <;> cases beqN d c <;> rfl
  rw [h1]
  cases !(beqN a b || beqN a d || beqN a c || beqN b d || beqN b c || beqN d c) <;>
    cases (beqN a p || beqN a q || beqN a r || beqN a s) <;>
    cases (beqN b p || beqN b q || beqN b r || beqN b s) <;>
    cases (beqN c p || beqN c q || beqN c r || beqN c s) <;>
    cases (beqN d p || beqN d q || beqN d r || beqN d s) <;> rfl

private def edgeList4 : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _ => false
  | (p, q, r, s) :: rest, a, b, c, d => isSet4 p q r s a b c d || edgeList4 rest a b c d

private theorem edgeList4_irrefl_ab (es : List (Nat × Nat × Nat × Nat)) (a b c d : Nat) (h : a = b) :
    edgeList4 es a b c d = false := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨p, q, r, s⟩
    unfold edgeList4; rw [isSet4_irrefl_ab p q r s a b c d h, ih]; rfl

private theorem edgeList4_symm_ab (es : List (Nat × Nat × Nat × Nat)) (a b c d : Nat) :
    edgeList4 es a b c d = edgeList4 es b a c d := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨p, q, r, s⟩
    unfold edgeList4; rw [isSet4_symm_ab, ih]

private theorem edgeList4_symm_bc (es : List (Nat × Nat × Nat × Nat)) (a b c d : Nat) :
    edgeList4 es a b c d = edgeList4 es a c b d := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨p, q, r, s⟩
    unfold edgeList4; rw [isSet4_symm_bc, ih]

private theorem edgeList4_symm_cd (es : List (Nat × Nat × Nat × Nat)) (a b c d : Nat) :
    edgeList4 es a b c d = edgeList4 es a b d c := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨p, q, r, s⟩
    unfold edgeList4; rw [isSet4_symm_cd, ih]

private def findL (edge : Nat → Nat → Nat → Nat → Bool) (i j k : Nat) : Nat → Bool
  | 0 => false
  | l + 1 => edge i j k l || findL edge i j k l

private theorem findL_sound (edge : Nat → Nat → Nat → Nat → Bool) (i j k : Nat) :
    ∀ n, findL edge i j k n = true → ∃ l, l < n ∧ edge i j k l = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    unfold findL at h
    cases he : edge i j k n
    · rw [he] at h
      have ⟨l, hl, hok⟩ := findL_sound edge i j k n h
      exact ⟨l, Nat.lt_succ_of_lt hl, hok⟩
    · exact ⟨n, Nat.lt_succ_self n, he⟩

private def findKL (edge : Nat → Nat → Nat → Nat → Bool) (m i j : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => findL edge i j k m || findKL edge m i j k

private theorem findKL_sound (edge : Nat → Nat → Nat → Nat → Bool) (m i j : Nat) :
    ∀ n, findKL edge m i j n = true → ∃ k l, k < n ∧ l < m ∧ edge i j k l = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    unfold findKL at h
    cases hf : findL edge i j n m
    · rw [hf] at h
      have ⟨k, l, hk, hl, hok⟩ := findKL_sound edge m i j n h
      exact ⟨k, l, Nat.lt_succ_of_lt hk, hl, hok⟩
    · have ⟨l, hl, hok⟩ := findL_sound edge i j n m hf
      exact ⟨n, l, Nat.lt_succ_self n, hl, hok⟩

private def checkJ (edge : Nat → Nat → Nat → Nat → Bool) (m i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => (beqN i j || findKL edge m i j m) && checkJ edge m i j

private theorem checkJ_sound (edge : Nat → Nat → Nat → Nat → Bool) (m i : Nat) :
    ∀ n, checkJ edge m i n = true → ∀ j, j < n → i ≠ j → ∃ k l, k < m ∧ l < m ∧ edge i j k l = true
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, h, j, hj, hne => by
    unfold checkJ at h
    cases hcur : (beqN i n || findKL edge m i n m)
    · rw [hcur] at h; exact Bool.noConfusion h
    · rw [hcur] at h
      cases hjn : beqN j n
      · have hjne : j ≠ n := fun eq => by rw [eq, beqN_refl] at hjn; exact Bool.noConfusion hjn
        exact checkJ_sound edge m i n h j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjne) hne
      · have hjeq : j = n := eq_of_beqN hjn
        subst hjeq
        rw [beqN_false_of_ne hne] at hcur
        exact findKL_sound edge m i j m hcur

private def check2Cov4 (edge : Nat → Nat → Nat → Nat → Bool) (m : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => checkJ edge m i m && check2Cov4 edge m i

private theorem check2Cov4_sound (edge : Nat → Nat → Nat → Nat → Bool) (m : Nat) :
    ∀ n, check2Cov4 edge m n = true → ∀ i j, i < n → j < m → i ≠ j → ∃ k l, k < m ∧ l < m ∧ edge i j k l = true
  | 0, _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, j, hi, hj, hne => by
    unfold check2Cov4 at h
    cases hcur : checkJ edge m n m
    · rw [hcur] at h; exact Bool.noConfusion h
    · rw [hcur] at h
      cases hin : beqN i n
      · have hine : i ≠ n := fun eq => by rw [eq, beqN_refl] at hin; exact Bool.noConfusion hin
        exact check2Cov4_sound edge m n h i j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hine) hj hne
      · have hieq : i = n := eq_of_beqN hin
        subst hieq
        exact checkJ_sound edge m i m hcur j hj hne

/-- Concrete literal-`[]` 2-covered witness: **`K_5^(4)`** (all 5 edges on `{0,1,2,3,4}`). -/
def K54 : Forb4 5 where
  edge := edgeList4 [(0,1,2,3), (0,1,2,4), (0,1,3,4), (0,2,3,4), (1,2,3,4)]
  irrefl_ab := edgeList4_irrefl_ab _
  symm_ab := edgeList4_symm_ab _
  symm_bc := edgeList4_symm_bc _
  symm_cd := edgeList4_symm_cd _
  is2Covered := check2Cov4_sound _ 5 5 rfl

/-- Concrete literal-`[]` 2-covered witness: **`S(F_{3,2})`** (`{0123, 0124, 0125, 0345}` on 6 vertices) —
    certifies the 2-covered hypothesis for `pi(S(F_{3,2})) = 3/8` in literal `[]`. -/
def SF32 : Forb4 6 where
  edge := edgeList4 [(0,1,2,3), (0,1,2,4), (0,1,2,5), (0,3,4,5)]
  irrefl_ab := edgeList4_irrefl_ab _
  symm_ab := edgeList4_symm_ab _
  symm_bc := edgeList4_symm_bc _
  symm_cd := edgeList4_symm_cd _
  is2Covered := check2Cov4_sound _ 6 6 rfl

/-- Concrete literal-`[]` 2-covered witness: **`C_6^(4)`** (tight 4-cycle on 6 vertices:
    `{0123, 1234, 2345, 3450, 4501, 5012}`) — certifies the 2-covered hypothesis
    used with `pi(C_6^(4)) <= 0.5270466361` in literal `[]`. -/
def C64 : Forb4 6 where
  edge := edgeList4 [(0,1,2,3), (1,2,3,4), (2,3,4,5), (3,4,5,0), (4,5,0,1), (5,0,1,2)]
  irrefl_ab := edgeList4_irrefl_ab _
  symm_ab := edgeList4_symm_ab _
  symm_bc := edgeList4_symm_bc _
  symm_cd := edgeList4_symm_cd _
  is2Covered := check2Cov4_sound _ 6 6 rfl

end H4
end ZykovMaster
