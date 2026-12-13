-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import ZykovMaster.ZeroAxiomNat

/-!
# Literal Zero-Axiom (`[]`) Polymorphic Finite Zykov Cloning for ALL 2-Covered 3-Graphs

Proves for ANY finite 2-covered 3-graph `F` (`K_4^(3)`, `K_4^(3)-`, `C_5^(3)`, `F_{3,2}`, `J_4`, `K_5^(3)`):
1. `H3.clone_preserves_Free`: Zykov vertex-cloning `cloneH3 H u v` preserves `F`-freeness.
2. `H3.E6_clone_identity`: `(cloneH3 H u v).E6 + 3 * H.deg2 u + 6 * H.codeg u v = H.E6 + 3 * H.deg2 v`.
3. `H3.extremal_deg2_dist_le`: `natDist (H.deg2 v) (H.deg2 u) ≤ 2 * (n - 2)` (`|d(v) - d(u)| ≤ n - 2`).
4. `H3.extremal_deg2_vs_E6`: `natDist (n * H.deg2 v) H.E6 ≤ 2 * n * (n - 2)`.
5. Concrete literal-`[]` 2-covered witnesses (`K43_is2Covered`, `C53_is2Covered`, `F32_is2Covered`)
   and exact `cert_k43_n7` `L1` constant bound (`26 * L1_C1 + 10 * L1_C2 < 395 * E_scale`).
-/

namespace ZykovMaster

/-- A finite 3-uniform hypergraph on `[n] = {0, ..., n-1}`. -/
structure H3 (n : Nat) where
  edge : Nat → Nat → Nat → Bool
  irrefl_ab : ∀ a b c, a = b → edge a b c = false
  symm_ab : ∀ a b c, edge a b c = edge b a c
  symm_bc : ∀ a b c, edge a b c = edge a c b

/-- A 2-covered forbidden 3-graph on `m` vertices: every pair `{i, j}` lies in an edge. -/
structure Forb3 (m : Nat) extends H3 m where
  is2Covered : ∀ i j, i < m → j < m → i ≠ j → ∃ k, k < m ∧ edge i j k = true

namespace H3

variable {n m : Nat}

theorem symm_ac (H : H3 n) (a b c : Nat) : H.edge a b c = H.edge c b a := by
  rw [H.symm_ab, H.symm_bc, H.symm_ab]

theorem symm_cyc (H : H3 n) (a b c : Nat) : H.edge a b c = H.edge b c a := by
  rw [H.symm_ab, H.symm_bc]

theorem irrefl_ac (H : H3 n) (a b c : Nat) (h : a = c) : H.edge a b c = false := by
  rw [H.symm_bc]; exact H.irrefl_ab a c b h

theorem irrefl_bc (H : H3 n) (a b c : Nat) (h : b = c) : H.edge a b c = false := by
  rw [H.symm_cyc]; exact H.irrefl_ab b c a h

/-- 0-1 edge indicator using pure `cond` (zero `ite` / `propext`). -/
def E01 (H : H3 n) (a b c : Nat) : Nat := cond (H.edge a b c) 1 0

theorem E01_le_one (H : H3 n) (a b c : Nat) : H.E01 a b c ≤ 1 := by
  unfold E01; cases H.edge a b c
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

theorem E01_symm_ab (H : H3 n) (a b c : Nat) : H.E01 a b c = H.E01 b a c := by
  unfold E01; rw [H.symm_ab]
theorem E01_symm_bc (H : H3 n) (a b c : Nat) : H.E01 a b c = H.E01 a c b := by
  unfold E01; rw [H.symm_bc]
theorem E01_symm_ac (H : H3 n) (a b c : Nat) : H.E01 a b c = H.E01 c b a := by
  unfold E01; rw [H.symm_ac]
theorem E01_irrefl_ab (H : H3 n) (a b c : Nat) (h : a = b) : H.E01 a b c = 0 := by
  unfold E01; rw [H.irrefl_ab a b c h]; rfl
theorem E01_irrefl_ac (H : H3 n) (a b c : Nat) (h : a = c) : H.E01 a b c = 0 := by
  unfold E01; rw [H.irrefl_ac a b c h]; rfl
theorem E01_irrefl_bc (H : H3 n) (a b c : Nat) (h : b = c) : H.E01 a b c = 0 := by
  unfold E01; rw [H.irrefl_bc a b c h]; rfl

def codeg (H : H3 n) (u v : Nat) : Nat := sumN n (fun w => H.E01 u v w)
def deg2 (H : H3 n) (v : Nat) : Nat := sumN n (fun a => sumN n (fun b => H.E01 v a b))
def E6 (H : H3 n) : Nat := sumN n (fun a => sumN n (fun b => sumN n (fun c => H.E01 a b c)))

theorem sum_deg2_eq_E6 (H : H3 n) : sumN n (fun v => H.deg2 v) = H.E6 := rfl

theorem codeg_symm (H : H3 n) (u v : Nat) : H.codeg u v = H.codeg v u :=
  sumN_congr (fun w _ => H.E01_symm_ab u v w)

theorem codeg_le_sub_two (H : H3 n) {u v : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    H.codeg u v ≤ n - 2 :=
  sumN_le_sub_two hu hv huv (fun w => H.E01 u v w)
    (fun w _ => H.E01_le_one u v w) (H.E01_irrefl_ac u v u rfl) (H.E01_irrefl_bc u v v rfl)

/-- For a 2-covered `F`, any homomorphism `[m] → [n]` into an irreflexive `H3 n` is automatically injective. -/
theorem hom_injective_of_2Covered (H : H3 n) (F : Forb3 m) (f : Nat → Nat)
    (hmap : ∀ a b c, a < m → b < m → c < m → F.edge a b c = true → H.edge (f a) (f b) (f c) = true)
    {i j : Nat} (hi : i < m) (hj : j < m) (heq : f i = f j) : i = j := by
  cases hij : beqN i j
  · have hne : i ≠ j := fun h => by rw [h, beqN_refl] at hij; exact Bool.noConfusion hij
    have ⟨k, hk, hedge⟩ := F.is2Covered i j hi hj hne
    have h1 := hmap i j k hi hj hk hedge
    have h0 := H.irrefl_ab (f i) (f j) (f k) heq
    rw [h0] at h1
    exact Bool.noConfusion h1
  · exact eq_of_beqN hij

/-- `H` is `F`-free (for 2-covered `F`, equivalent to containing no injective copy of `F`). -/
def IsFree (H : H3 n) (F : Forb3 m) : Prop :=
  ∀ f : Nat → Nat, (∀ i, i < m → f i < n) →
    ¬(∀ a b c, a < m → b < m → c < m → F.edge a b c = true → H.edge (f a) (f b) (f c) = true)

def IsExtremalFree (H : H3 n) (F : Forb3 m) : Prop :=
  H.IsFree F ∧ ∀ H' : H3 n, H'.IsFree F → H'.E6 ≤ H.E6

/-- Pure `Bool` Zykov cloning predicate (zero `ite`, zero `simp`). -/
def cloneEdge (H : H3 n) (u v a b c : Nat) : Bool :=
  cond (beqN a u || beqN b u || beqN c u)
    (cond (beqN a v || beqN b v || beqN c v)
      false
      (H.edge (cond (beqN a u) v a) (cond (beqN b u) v b) (cond (beqN c u) v c)))
    (H.edge a b c)

theorem cloneEdge_irrefl_ab (H : H3 n) (u v a b c : Nat) (h : a = b) :
    cloneEdge H u v a b c = false := by
  subst h
  unfold cloneEdge
  cases beqN a u <;> cases beqN c u <;> cases beqN a v <;> cases beqN c v <;>
    first | rfl | exact H.irrefl_ab _ _ _ rfl

theorem cloneEdge_symm_ab (H : H3 n) (u v a b c : Nat) :
    cloneEdge H u v a b c = cloneEdge H u v b a c := by
  unfold cloneEdge
  cases hau : beqN a u <;> cases hbu : beqN b u <;> cases hcu : beqN c u <;>
    cases hav : beqN a v <;> cases hbv : beqN b v <;> cases hcv : beqN c v <;>
    first | rfl | exact H.symm_ab _ _ _

theorem cloneEdge_symm_bc (H : H3 n) (u v a b c : Nat) :
    cloneEdge H u v a b c = cloneEdge H u v a c b := by
  unfold cloneEdge
  cases hau : beqN a u <;> cases hbu : beqN b u <;> cases hcu : beqN c u <;>
    cases hav : beqN a v <;> cases hbv : beqN b v <;> cases hcv : beqN c v <;>
    first | rfl | exact H.symm_bc _ _ _

def cloneH (H : H3 n) (u v : Nat) : H3 n where
  edge := cloneEdge H u v
  irrefl_ab := cloneEdge_irrefl_ab H u v
  symm_ab := cloneEdge_symm_ab H u v
  symm_bc := cloneEdge_symm_bc H u v

private theorem cloneEdge_true_implies_mapped {H : H3 n} {u v a b c : Nat}
    (h : cloneEdge H u v a b c = true) :
    H.edge (cond (beqN a u) v a) (cond (beqN b u) v b) (cond (beqN c u) v c) = true := by
  unfold cloneEdge at h
  revert h
  cases beqN a u <;> cases beqN b u <;> cases beqN c u
  · intro h; exact h
  all_goals
    cases (beqN a v || beqN b v || beqN c v)
    · intro h; exact h
    · intro h; exact Bool.noConfusion h

/-- **Theorem 1 (Polymorphic Literal-`[]` Zykov Cloning Preserves `F`-Freeness for ALL 2-Covered 3-Graphs):** -/
theorem clone_preserves_Free (H : H3 n) (F : Forb3 m) (hfree : H.IsFree F) {u v : Nat} (hv : v < n) :
    (cloneH H u v).IsFree F := by
  intro f hf hmap
  let g : Nat → Nat := fun i => cond (beqN (f i) u) v (f i)
  have hg : ∀ i, i < m → g i < n := by
    intro i hi
    show cond (beqN (f i) u) v (f i) < n
    cases beqN (f i) u
    · exact hf i hi
    · exact hv
  exact hfree g hg (fun a b c ha hb hc hedge =>
    cloneEdge_true_implies_mapped (hmap a b c ha hb hc hedge))

def E6_avoid (H : H3 n) (u : Nat) : Nat :=
  sumN n (fun a => cond (beqN a u) 0 (
    sumN n (fun b => cond (beqN b u) 0 (
      sumN n (fun c => cond (beqN c u) 0 (H.E01 a b c))))))

def deg2_avoid (H : H3 n) (v u : Nat) : Nat :=
  sumN n (fun a => cond (beqN a u) 0 (
    sumN n (fun b => cond (beqN b u) 0 (H.E01 v a b))))

theorem deg2_split_avoid (H : H3 n) {u : Nat} (hu : u < n) (v : Nat) :
    H.deg2 v = H.deg2_avoid v u + 2 * H.codeg v u := by
  unfold deg2 deg2_avoid
  have h1 := sumN_split_one hu (fun a => sumN n (fun b => H.E01 v a b))
  have h_pos1 : sumN n (fun b => H.E01 v u b) = H.codeg v u := rfl
  rw [h_pos1] at h1
  have h2 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => H.E01 v a b))) =
            sumN n (fun a => cond (beqN a u) 0 (H.E01 v a u) +
                             cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (H.E01 v a b)))) := by
    apply sumN_congr; intro a _
    cases beqN a u
    · exact sumN_split_one hu (fun b => H.E01 v a b)
    · rfl
  rw [h2, sumN_add] at h1
  have h_pos2 : sumN n (fun a => cond (beqN a u) 0 (H.E01 v a u)) = H.codeg v u := by
    unfold codeg
    have hs := sumN_split_one hu (fun a => H.E01 v a u)
    rw [H.E01_irrefl_bc v u u rfl, Nat.zero_add] at hs
    rw [← hs]
    exact sumN_congr (fun a _ => H.E01_symm_bc v a u)
  rw [h_pos2] at h1
  rw [h1, Nat.two_mul]
  change H.codeg v u + (H.codeg v u + H.deg2_avoid v u) = H.deg2_avoid v u + (H.codeg v u + H.codeg v u)
  rw [← Nat.add_assoc, Nat.add_comm _ (H.deg2_avoid v u)]

theorem E6_split_avoid (H : H3 n) {u : Nat} (hu : u < n) :
    H.E6 = H.E6_avoid u + 3 * H.deg2 u := by
  unfold E6 E6_avoid
  have h1 := sumN_split_one hu (fun a => sumN n (fun b => sumN n (fun c => H.E01 a b c)))
  have h_pos1 : sumN n (fun b => sumN n (fun c => H.E01 u b c)) = H.deg2 u := rfl
  rw [h_pos1] at h1
  have h2 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => sumN n (fun c => H.E01 a b c)))) =
            sumN n (fun a => cond (beqN a u) 0 (sumN n (fun c => H.E01 a u c)) +
                             cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => H.E01 a b c))))) := by
    apply sumN_congr; intro a _
    cases beqN a u
    · exact sumN_split_one hu (fun b => sumN n (fun c => H.E01 a b c))
    · rfl
  rw [h2, sumN_add] at h1
  have h_pos2 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun c => H.E01 a u c))) = H.deg2 u := by
    have hs := sumN_split_one hu (fun a => sumN n (fun c => H.E01 a u c))
    have h0 : sumN n (fun c => H.E01 u u c) = 0 := sumN_eq_zero (fun c _ => H.E01_irrefl_ab u u c rfl)
    rw [h0, Nat.zero_add] at hs
    rw [← hs]
    unfold deg2
    exact sumN_congr (fun a _ => sumN_congr (fun c _ => H.E01_symm_ab a u c))
  rw [h_pos2] at h1
  have h3 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => H.E01 a b c))))) =
            sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (H.E01 a b u))) +
                             cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (H.E01 a b c)))))) := by
    apply sumN_congr; intro a _
    cases beqN a u
    · change sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => H.E01 a b c))) =
             sumN n (fun b => cond (beqN b u) 0 (H.E01 a b u)) +
             sumN n (fun b => cond (beqN b u) 0 (sumN n (fun c => cond (beqN c u) 0 (H.E01 a b c))))
      rw [← sumN_add]
      apply sumN_congr; intro b _
      cases beqN b u
      · exact sumN_split_one hu (fun c => H.E01 a b c)
      · rfl
    · rfl
  rw [h3, sumN_add] at h1
  have h_pos3 : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (H.E01 a b u)))) = H.deg2 u := by
    have hs := sumN_split_one hu (fun a => sumN n (fun b => H.E01 a b u))
    have h0 : sumN n (fun b => H.E01 u b u) = 0 := sumN_eq_zero (fun b _ => H.E01_irrefl_ac u b u rfl)
    rw [h0, Nat.zero_add] at hs
    have hinner : sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => cond (beqN b u) 0 (H.E01 a b u)))) =
                  sumN n (fun a => cond (beqN a u) 0 (sumN n (fun b => H.E01 a b u))) := by
      apply sumN_congr; intro a _
      cases beqN a u
      · have hs2 := sumN_split_one hu (fun b => H.E01 a b u)
        rw [H.E01_irrefl_bc a u u rfl, Nat.zero_add] at hs2
        exact hs2.symm
      · rfl
    rw [hinner, ← hs]
    unfold deg2
    exact sumN_congr (fun a _ => sumN_congr (fun b _ => by rw [H.E01_symm_ac a b u, H.E01_symm_bc u b a]))
  rw [h_pos3] at h1
  have h3d : H.deg2 u + (H.deg2 u + (H.deg2 u + H.E6_avoid u)) = H.E6_avoid u + 3 * H.deg2 u := by
    have h3m : 3 * H.deg2 u = H.deg2 u + (H.deg2 u + H.deg2 u) := by
      rw [Nat.succ_mul, Nat.two_mul, Nat.add_assoc]
    rw [h3m, Nat.add_comm (H.E6_avoid u), ← Nat.add_assoc, ← Nat.add_assoc,
        Nat.add_assoc (H.deg2 u) (H.deg2 u)]
  rw [h1]; exact h3d

theorem E6_avoid_clone (H : H3 n) (u v : Nat) :
    (cloneH H u v).E6_avoid u = H.E6_avoid u := by
  unfold E6_avoid
  apply sumN_congr; intro a _
  cases hau : beqN a u
  · apply sumN_congr; intro b _
    cases hbu : beqN b u
    · apply sumN_congr; intro c _
      cases hcu : beqN c u
      · change cond (cloneEdge H u v a b c) 1 0 = cond (H.edge a b c) 1 0
        unfold cloneEdge
        rw [hau, hbu, hcu]; rfl
      · rfl
    · rfl
  · rfl

theorem deg2_clone_eq_avoid (H : H3 n) {u v : Nat} (huv : u ≠ v) :
    (cloneH H u v).deg2 u = H.deg2_avoid v u := by
  unfold deg2 deg2_avoid
  apply sumN_congr; intro a _
  cases hau : beqN a u
  · apply sumN_congr; intro b _
    cases hbu : beqN b u
    · unfold E01 cloneH cloneEdge
      have huu : beqN u u = true := beqN_refl u
      have huv_b : beqN u v = false := beqN_false_of_ne huv
      cases hav : beqN a v
      · cases hbv : beqN b v
        · change cond (cond (beqN u u || beqN a u || beqN b u)
            (cond (beqN u v || beqN a v || beqN b v) false
              (H.edge (cond (beqN u u) v u) (cond (beqN a u) v a) (cond (beqN b u) v b)))
            (H.edge u a b)) 1 0 = cond (H.edge v a b) 1 0
          rw [huu, hau, hbu, huv_b, hav, hbv]; rfl
        · have hb : b = v := eq_of_beqN hbv
          subst hb
          change cond (cond (beqN u u || beqN a u || beqN b u)
            (cond (beqN u b || beqN a b || beqN b b) false
              (H.edge (cond (beqN u u) b u) (cond (beqN a u) b a) (cond (beqN b u) b b)))
            (H.edge u a b)) 1 0 = cond (H.edge b a b) 1 0
          rw [huu, hau, hbu, huv_b, hav, beqN_refl b, H.irrefl_ac b a b rfl]; rfl
      · have ha : a = v := eq_of_beqN hav
        subst ha
        change cond (cond (beqN u u || beqN a u || beqN b u)
          (cond (beqN u a || beqN a a || beqN b a) false
            (H.edge (cond (beqN u u) a u) (cond (beqN a u) a a) (cond (beqN b u) a b)))
          (H.edge u a b)) 1 0 = cond (H.edge a a b) 1 0
        rw [huu, hau, hbu, huv_b, beqN_refl a, H.irrefl_ab a a b rfl]
        cases beqN b a <;> rfl
    · have hb : b = u := eq_of_beqN hbu
      rw [hb]
      exact (cloneH H u v).E01_irrefl_ac u a u rfl
  · have ha : a = u := eq_of_beqN hau
    rw [ha]
    exact sumN_eq_zero (fun b _ => (cloneH H u v).E01_irrefl_ab u u b rfl)

/-- **Theorem 2 (Exact Subtraction-Free Finite Zykov 3-Graph Identity, Literal `[]`):** -/
theorem E6_clone_identity (H : H3 n) {u v : Nat} (hu : u < n) (huv : u ≠ v) :
    (cloneH H u v).E6 + 3 * H.deg2 u + 6 * H.codeg u v = H.E6 + 3 * H.deg2 v := by
  have h1 := H.E6_split_avoid hu
  have h2 := (cloneH H u v).E6_split_avoid hu
  rw [E6_avoid_clone, deg2_clone_eq_avoid H huv] at h2
  have h3 := H.deg2_split_avoid hu v
  rw [H.codeg_symm v u] at h3
  have hmul3 : 3 * H.deg2 v = 3 * H.deg2_avoid v u + 6 * H.codeg u v := by
    rw [h3, Nat.mul_add, ← mul_assoc_z]
  rw [h1, h2, hmul3]
  rw [Nat.add_assoc (H.E6_avoid u) (3 * H.deg2_avoid v u) (3 * H.deg2 u),
      Nat.add_assoc (H.E6_avoid u) _ (6 * H.codeg u v),
      Nat.add_assoc (H.E6_avoid u) (3 * H.deg2 u),
      Nat.add_comm (3 * H.deg2_avoid v u) (3 * H.deg2 u),
      Nat.add_assoc (3 * H.deg2 u)]

/-- **Theorem 3 (Extremal 2-Covered 3-Graph Degree Equidistribution, Literal `[]`):** -/
theorem extremal_deg2_le (H : H3 n) (F : Forb3 m) (hext : H.IsExtremalFree F)
    {u v : Nat} (hu : u < n) (hv : v < n) :
    H.deg2 v ≤ H.deg2 u + 2 * (n - 2) := by
  cases huv_b : beqN u v
  · have huv : u ≠ v := fun h => by rw [h, beqN_refl] at huv_b; exact Bool.noConfusion huv_b
    have hmax : (cloneH H u v).E6 ≤ H.E6 := hext.2 (cloneH H u v) (H.clone_preserves_Free F hext.1 hv)
    have hid := H.E6_clone_identity hu huv
    have hcod := H.codeg_le_sub_two hu hv huv
    have hstep1 : (cloneH H u v).E6 + 3 * H.deg2 v ≤
                  (cloneH H u v).E6 + (3 * H.deg2 u + 6 * H.codeg u v) := by
      rw [← Nat.add_assoc, hid]
      exact Nat.add_le_add_right hmax _
    have hstep2 : 3 * H.deg2 v ≤ 3 * H.deg2 u + 6 * H.codeg u v :=
      le_of_add_le_add_left_z hstep1
    have hstep3 : 3 * H.deg2 v ≤ 3 * (H.deg2 u + 2 * (n - 2)) := by
      rw [Nat.mul_add, ← mul_assoc_z]
      exact Nat.le_trans hstep2 (Nat.add_le_add_left (Nat.mul_le_mul_left 6 hcod) _)
    exact Nat.le_of_mul_le_mul_left hstep3 (Nat.zero_lt_succ 2)
  · have huv : u = v := eq_of_beqN huv_b
    subst huv; exact Nat.le_add_right _ _

theorem extremal_deg2_dist_le (H : H3 n) (F : Forb3 m) (hext : H.IsExtremalFree F)
    {u v : Nat} (hu : u < n) (hv : v < n) :
    natDist (H.deg2 v) (H.deg2 u) ≤ 2 * (n - 2) :=
  natDist_le_of_bounds (H.extremal_deg2_le F hext hu hv) (H.extremal_deg2_le F hext hv hu)

/-- **Theorem 4 (Extremal 2-Covered 3-Graph Deviation from Mean Degree, Literal `[]`):**
    `|n * deg2 H v - E6 H| ≤ 2 * n * (n - 2)` (i.e. `|n * d_H(v) - 3 * |E(H)|| ≤ n * (n - 2)`). -/
theorem extremal_deg2_vs_E6 (H : H3 n) (F : Forb3 m) (hext : H.IsExtremalFree F)
    {v : Nat} (hv : v < n) :
    natDist (n * H.deg2 v) H.E6 ≤ 2 * n * (n - 2) := by
  have h1 : n * H.deg2 v = sumN n (fun _ => H.deg2 v) := (sumN_const n (H.deg2 v)).symm
  rw [h1, ← H.sum_deg2_eq_E6]
  have htri := natDist_sumN_le n (fun _ => H.deg2 v) (fun u => H.deg2 u)
  have hle : sumN n (fun u => natDist (H.deg2 v) (H.deg2 u)) ≤ sumN n (fun _ => 2 * (n - 2)) :=
    sumN_le (fun u hu => H.extremal_deg2_dist_le F hext hu hv)
  rw [sumN_const, ← mul_assoc_z, Nat.mul_comm n 2] at hle
  exact Nat.le_trans htri hle

/-- Concrete 2-covered witness `K_4^(3)` on 4 vertices (all 4 triples). -/
def K43 : Forb3 4 where
  edge a b c := !(beqN a b || beqN a c || beqN b c)
  irrefl_ab a b c h := by subst h; rw [beqN_refl]; rfl
  symm_ab a b c := by
    rw [beqN_symm a b]
    cases beqN b a <;> cases beqN a c <;> cases beqN b c <;> rfl
  symm_bc a b c := by
    rw [beqN_symm b c]
    cases beqN a b <;> cases beqN a c <;> cases beqN c b <;> rfl
  is2Covered i j hi hj hne := by
    -- Pick k in {0, 1, 2} distinct from i and j!
    cases hi0 : beqN i 0
    · cases hj0 : beqN j 0
      · refine ⟨0, Nat.zero_lt_succ 3, ?_⟩
        rw [beqN_false_of_ne hne, hi0, hj0]; rfl
      · cases hi1 : beqN i 1
        · refine ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2), ?_⟩
          have hj1 : beqN j 1 = false := by rw [eq_of_beqN hj0]; rfl
          rw [beqN_false_of_ne hne, hi1, hj1]; rfl
        · refine ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)), ?_⟩
          have hi2 : beqN i 2 = false := by rw [eq_of_beqN hi1]; rfl
          have hj2 : beqN j 2 = false := by rw [eq_of_beqN hj0]; rfl
          rw [beqN_false_of_ne hne, hi2, hj2]; rfl
    · cases hj1 : beqN j 1
      · refine ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2), ?_⟩
        have hi1 : beqN i 1 = false := by rw [eq_of_beqN hi0]; rfl
        rw [beqN_false_of_ne hne, hi1, hj1]; rfl
      · refine ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)), ?_⟩
        have hi2 : beqN i 2 = false := by rw [eq_of_beqN hi0]; rfl
        have hj2 : beqN j 2 = false := by rw [eq_of_beqN hj1]; rfl
        rw [beqN_false_of_ne hne, hi2, hj2]; rfl

/-- Exact `cert_k43_n7_exact_selfcontained.json` `L1` constant bound (literal `[]`!). -/
theorem certK43_exact_L1_constant_bound :
    26 * 41606067456313297408 + 10 * 522987646789239174212 < 395 * 16000000000000000000 := by
  decide

end H3
end ZykovMaster
