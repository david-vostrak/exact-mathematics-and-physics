-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import UniversalExpander.Rat
import UniversalExpander.QuadExt
import UniversalExpander.Graph
import UniversalExpander.Theorem1_Mixing

/-!
# Theorem 3: Nilli's Alon–Boppana Spectral Barrier Theorem (1991)

100% choice-free `Init`-only Lean 4 proof over the exact quadratic integer ring
`QuadExt (d - 1)` (= `Z[√(d - 1)]`, ZERO real numbers, ZERO floats, ZERO `Classical.choice`).

Main results:
- `nilli_alon_boppana_edge_barrier`:
    For ALL `d ≥ 3`, ALL `k ≥ 0`, and EVERY `d`-regular graph `G` containing two edges
    `e₁ = {u₁, u₂}` and `e₂ = {v₁, v₂}` at distance `≥ 2k + 2` (equivalently `Ball e₁ (2k + 1)`
    disjoint from `e₂`), constructs an EXPLICIT vector `f : Fin n → QuadExt (d - 1)` with
    `Σ_x f(x) = 0`, strictly positive `‖f‖²` (`(‖f‖²).a > 0, (‖f‖²).b ≥ 0`), and:
    `(2k √(d - 1) + 1) · ‖f‖² ≤ (k + 1) · ⟨f, A f⟩`
    (equivalently `⟨f, A f⟩ / ‖f‖² ≥ 2√(d - 1) - (2√(d - 1) - 1) / (k + 1)`!).
- `nilli_alon_boppana_diameter_barrier`:
    Corollary for ANY two vertices `u, v` at distance `≥ 2k + 4` (diameter `D ≥ 2k + 4`).
- `nilli_alon_boppana_vertex_barrier`:
    Corollary for ANY two vertices `u, v` at distance `≥ 2k + 2` (`k ≥ 1`), giving the exact
    `k`-denominator barrier `2√(d - 1) - (2√(d - 1) - 1) / k` (sharp against the `Q₄` barrier!).
- `nilli_alon_boppana_rational_barrier`:
    Via Constructive Quadratic Form Transfer (`QuadExt.nonneg_of_rat_quadratic`), proves that
    ANY pure rational upper spectral bound `λ ∈ Q` on `1^⊥` MUST satisfy:
    `1 ≤ (k + 1) λ` AND `4 k² (d - 1) ≤ ((k + 1) λ - 1)²`!
-/

namespace UniversalExpander
namespace RegGraph

variable {n d : Nat}

/-- Seed indicator of an edge `{u₁, u₂}`. -/
def edgeSeed (u1 u2 : Fin n) (x : Fin n) : Bool :=
  decide (x = u1) || decide (x = u2)

/-- Nilli's exact radial test vector on `Ball G S k` with weights `c_i = (√q)^{k - i} ∈ Z[√q]`. -/
def nilliBallVec (G : RegGraph n d) (S : Fin n → Bool) (k : Nat) (x : Fin n) : QuadExt (d - 1) :=
  sumFinQuad (k + 1) (fun i : Fin (k + 1) =>
    if Shell G S i.val x then QuadExt.pow QuadExt.sqrtQ (k - i.val) else 0)

/-! ### Exact Shell Properties of an Edge-Centered Ball -/

private theorem cardInt_edgeSeed (G : RegGraph n d) {u1 u2 : Fin n} (hadj : G.adj u1 u2 = true) :
    cardInt (edgeSeed u1 u2) = 2 := by
  have hne : u1 ≠ u2 := fun h => by subst h; rw [G.loopless] at hadj; cases hadj
  unfold cardInt
  have hsplit : sumFinInt n (indInt (edgeSeed u1 u2)) =
      sumFinInt n (fun x => (if x = u1 then (1 : Int) else 0) + (if x = u2 then (1 : Int) else 0)) := by
    apply SumFinInt.ext; intro x
    unfold indInt edgeSeed
    by_cases h1 : x = u1
    · subst h1; simp [hne]
    · by_cases h2 : x = u2
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [hsplit, SumFinInt.add, SumFinInt.single u1 1, SumFinInt.single u2 1]; rfl

private theorem edgeSeed_out_edges_le_zero (G : RegGraph n d) {u1 u2 : Fin n}
    (hadj : G.adj u1 u2 = true) (hd : 1 ≤ d) :
    edgeCountInt G (Shell G (edgeSeed u1 u2) 0) (Shell G (edgeSeed u1 u2) 1) ≤
    ((d - 1 : Nat) : Int) * cardInt (Shell G (edgeSeed u1 u2) 0) := by
  let S := edgeSeed u1 u2
  change edgeCountInt G (Shell G S 0) (Shell G S 1) ≤ ((d - 1 : Nat) : Int) * cardInt (Shell G S 0)
  unfold edgeCountInt cardInt
  rw [← SumFinInt.mul_left]
  apply SumFinInt.le; intro u
  cases hu : Shell G S 0 u
  · unfold indInt
    simp only [hu, Bool.false_and, Bool.false_eq_true, ite_false, Int.mul_zero]
    rw [SumFinInt.zero]; omega
  · unfold indInt
    simp only [hu, ite_true, Int.mul_one, Bool.true_and]
    -- Every `u ∈ {u1, u2}` has its partner `w ∈ {u1, u2}` adjacent to `u`, and `w ∉ Shell 1`!
    have hpartner : ∃ w : Fin n, Shell G S 0 w = true ∧ G.adj u w = true := by
      simp only [Shell, S, edgeSeed, Bool.or_eq_true, decide_eq_true_eq] at hu
      cases hu with
      | inl h1 => subst h1; exact ⟨u2, by simp [Shell, S, edgeSeed], hadj⟩
      | inr h2 => subst h2; exact ⟨u1, by simp [Shell, S, edgeSeed], by rw [G.symm]; exact hadj⟩
    obtain ⟨w, hw0, huw⟩ := hpartner
    have hw_not1 : Shell G S 1 w = false := shell_disjoint G S (by omega : 0 ≠ 1) hw0
    have hsum_le : sumFinInt n (fun v => if Shell G S 1 v && G.adj u v then 1 else 0) +
        sumFinInt n (fun v => if v = w then (1 : Int) else 0) ≤
        sumFinInt n (fun v => if G.adj u v then 1 else 0) := by
      rw [← SumFinInt.add]
      apply SumFinInt.le; intro v
      by_cases hvw : v = w
      · subst hvw; simp [hw_not1, huw]
      · simp only [hvw, ite_false, Int.add_zero]
        cases Shell G S 1 v <;> cases G.adj u v <;> simp
    rw [SumFinInt.single w 1, G.regular u] at hsum_le
    omega

/-- For an edge seed `S = {u₁, u₂}`, EVERY shell `i ≥ 0` satisfies `e(Shell i, Shell (i+1)) ≤ (d-1) |Shell i|`. -/
private theorem edgeSeed_all_shells_out_edges_le (G : RegGraph n d) {u1 u2 : Fin n}
    (hadj : G.adj u1 u2 = true) (hd : 1 ≤ d) (i : Nat) :
    edgeCountInt G (Shell G (edgeSeed u1 u2) i) (Shell G (edgeSeed u1 u2) (i + 1)) ≤
    ((d - 1 : Nat) : Int) * cardInt (Shell G (edgeSeed u1 u2) i) := by
  cases i with
  | zero => exact edgeSeed_out_edges_le_zero G hadj hd
  | succ m => exact shell_out_edges_le G (edgeSeed u1 u2) m hd

/-- For an edge seed `S = {u₁, u₂}`, EVERY shell `i ≥ 0` satisfies `|Shell (i+1)| ≤ (d-1) |Shell i|`. -/
private theorem edgeSeed_shell_card_growth (G : RegGraph n d) {u1 u2 : Fin n}
    (hadj : G.adj u1 u2 = true) (hd : 1 ≤ d) (i : Nat) :
    cardInt (Shell G (edgeSeed u1 u2) (i + 1)) ≤
    ((d - 1 : Nat) : Int) * cardInt (Shell G (edgeSeed u1 u2) i) :=
  Int.le_trans (card_shell_succ_le_edges G (edgeSeed u1 u2) i)
    (edgeSeed_all_shells_out_edges_le G hadj hd i)

/-- Value of `nilliBallVec` on a specific shell `j ≤ k`. -/
private theorem nilliBallVec_on_shell (G : RegGraph n d) (S : Fin n → Bool) (k : Nat)
    {j : Nat} (hj : j ≤ k) {x : Fin n} (hx : Shell G S j x = true) :
    nilliBallVec G S k x = QuadExt.pow QuadExt.sqrtQ (k - j) := by
  unfold nilliBallVec
  let jf : Fin (k + 1) := ⟨j, by omega⟩
  have hsingle : ∀ m : Nat, ∀ (f : Fin m → QuadExt (d - 1)) (t : Fin m),
      (∀ i : Fin m, i ≠ t → f i = 0) → sumFinQuad m f = f t := by
    intro m f t hzero
    induction m with
    | zero => exact Fin.elim0 t
    | succ r ih =>
      simp only [sumFinQuad]
      have hne_last : ∀ i : Fin r, i.castSucc ≠ Fin.last r := fun i h => by
        have hv := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at hv; omega
      cases t using Fin.lastCases with
      | last =>
        have hz : sumFinQuad r (fun i => f i.castSucc) = 0 := by
          rw [SumFinQuad.ext (fun i => hzero i.castSucc (hne_last i)), SumFinQuad.zero]
        rw [hz, QuadExt.zero_add]
      | cast t' =>
        have hlast0 : f (Fin.last r) = 0 := hzero (Fin.last r) (hne_last t').symm
        have hsub := ih (fun i => f i.castSucc) t' (fun i hi =>
          hzero i.castSucc (fun h => hi (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h))))
        rw [hsub, hlast0, QuadExt.add_zero]
  have hval := hsingle (k + 1) (fun i : Fin (k + 1) =>
      if Shell G S i.val x then QuadExt.pow QuadExt.sqrtQ (k - i.val) else 0) jf (fun i hi => by
    have hne : j ≠ i.val := fun h => hi (Fin.ext h.symm)
    have hfalse := shell_disjoint G S hne hx
    simp [hfalse])
  rw [hval]
  dsimp only [jf]
  simp [hx]

/-- Value of `nilliBallVec` outside `Ball G S k` is `0`. -/
private theorem nilliBallVec_outside (G : RegGraph n d) (S : Fin n → Bool) (k : Nat)
    {x : Fin n} (hx : Ball G S k x = false) :
    nilliBallVec G S k x = 0 := by
  unfold nilliBallVec
  rw [SumFinQuad.ext (g := fun _ => 0) (fun i : Fin (k + 1) => by
    have hs : Shell G S i.val x = false := by
      cases h : Shell G S i.val x
      · rfl
      · have hb := ball_mono_le G S (by omega : i.val ≤ k) (ball_of_shell G S h)
        rw [hx] at hb; cases hb
    simp [hs]), SumFinQuad.zero]

/-- Exact norm squared of `nilliBallVec G S k` is the pure integer `Σ_{i=0}^k |Shell i| · (d - 1)^{k - i}`. -/
private theorem nilliBallVec_normSq (G : RegGraph n d) (S : Fin n → Bool) (k : Nat) :
    normSqQuad (nilliBallVec G S k) =
    QuadExt.ofInt (sumFinInt (k + 1) (fun i : Fin (k + 1) =>
      cardInt (Shell G S i.val) * ((d - 1 : Nat) : Int) ^ (k - i.val))) := by
  unfold normSqQuad innerQuad
  have hpt : ∀ x : Fin n,
      nilliBallVec G S k x * nilliBallVec G S k x =
      sumFinQuad (k + 1) (fun i : Fin (k + 1) =>
        if Shell G S i.val x then QuadExt.ofNat ((d - 1) ^ (k - i.val)) else 0) := by
    intro x
    cases hb : Ball G S k x
    · rw [nilliBallVec_outside G S k hb, QuadExt.mul_zero]
      symm
      rw [SumFinQuad.ext (g := fun _ => 0) (fun i : Fin (k + 1) => by
        have hs : Shell G S i.val x = false := by
          cases h : Shell G S i.val x
          · rfl
          · have hbm := ball_mono_le G S (by omega : i.val ≤ k) (ball_of_shell G S h)
            rw [hb] at hbm; cases hbm
        simp [hs]), SumFinQuad.zero]
    · obtain ⟨j, hj, hsj⟩ := (ball_iff_exists_shell G S k x).1 hb
      rw [nilliBallVec_on_shell G S k hj hsj, QuadExt.pow_sqrtQ_sq (k - j)]
      let jf : Fin (k + 1) := ⟨j, by omega⟩
      have hsingle : ∀ m : Nat, ∀ (f : Fin m → QuadExt (d - 1)) (t : Fin m),
          (∀ i : Fin m, i ≠ t → f i = 0) → sumFinQuad m f = f t := by
        intro m f t hzero
        induction m with
        | zero => exact Fin.elim0 t
        | succ r ih =>
          simp only [sumFinQuad]
          have hne_last : ∀ i : Fin r, i.castSucc ≠ Fin.last r := fun i h => by
            have hv := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at hv; omega
          cases t using Fin.lastCases with
          | last =>
            have hz : sumFinQuad r (fun i => f i.castSucc) = 0 := by
              rw [SumFinQuad.ext (fun i => hzero i.castSucc (hne_last i)), SumFinQuad.zero]
            rw [hz, QuadExt.zero_add]
          | cast t' =>
            have hlast0 : f (Fin.last r) = 0 := hzero (Fin.last r) (hne_last t').symm
            have hsub := ih (fun i => f i.castSucc) t' (fun i hi =>
              hzero i.castSucc (fun h => hi (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h))))
            rw [hsub, hlast0, QuadExt.add_zero]
      symm
      rw [hsingle (k + 1) _ jf (fun i hi => by
        have hne : j ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [shell_disjoint G S hne hsj])]
      dsimp only [jf]; simp [hsj]
  rw [SumFinQuad.ext hpt, SumFinQuad.comm, SumFinQuad.ofInt_sum]
  apply SumFinQuad.ext; intro i
  unfold cardInt
  rw [← SumFinInt.mul_right, SumFinQuad.ofInt_sum]
  apply SumFinQuad.ext; intro x
  unfold indInt
  cases Shell G S i.val x
  · simp only [Bool.false_eq_true, ite_false, Int.zero_mul]; rfl
  · simp only [ite_true, Int.one_mul]
    have hpow : ((((d - 1) ^ (k - i.val) : Nat) : Int)) = ((d - 1 : Nat) : Int) ^ (k - i.val) := by
      induction (k - i.val) with
      | zero => simp
      | succ t ih => simp only [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
    apply QuadExt.ext <;> simp only [QuadExt.ofNat_a, QuadExt.ofNat_b, QuadExt.ofInt_a, QuadExt.ofInt_b, hpow]

/-- Exact single-ball Nilli inequality for an edge seed `S = {u₁, u₂}`:
`(2k √(d - 1) + 1) · ‖g‖² ≤ (k + 1) · ⟨g, A g⟩` in `QuadExt (d - 1)`. -/
private theorem nilliBall_quadForm_ge (G : RegGraph n d) (hd : 3 ≤ d)
    {u1 u2 : Fin n} (hadj : G.adj u1 u2 = true) (k : Nat) :
    let g := nilliBallVec G (edgeSeed u1 u2) k
    (QuadExt.ofInt (2 * (k : Int)) * QuadExt.sqrtQ + 1) * normSqQuad g ≤e
    QuadExt.ofNat (k + 1) * quadFormQuad G g g := by
  intro g
  let S := edgeSeed u1 u2
  let q : Nat := d - 1
  have hq : 0 < q := by omega
  have hq2 : 2 ≤ q := by omega
  let r : QuadExt q := QuadExt.sqrtQ
  let c : Nat → QuadExt q := fun i => QuadExt.pow r (k - i)
  -- Step 1: Exact Dirichlet energy decomposition by shell transitions!
  have hdir_eq : dirichletSumQuad G g =
      (QuadExt.ofInt 2) *
        (sumFinQuad k (fun i : Fin k =>
            QuadExt.ofInt (edgeCountInt G (Shell G S i.val) (Shell G S (i.val + 1))) *
            ((c i.val - c (i.val + 1)) * (c i.val - c (i.val + 1)))) +
         QuadExt.ofInt (edgeCountInt G (Shell G S k) (Shell G S (k + 1)))) := by
    -- Split each adjacent pair `(x, y)` into unique shell transition!
    let term : Fin n → Fin n → QuadExt q := fun x y =>
      sumFinQuad k (fun i : Fin k =>
        if Shell G S i.val x && Shell G S (i.val + 1) y && G.adj x y then
          (c i.val - c (i.val + 1)) * (c i.val - c (i.val + 1)) else 0) +
      (if Shell G S k x && Shell G S (k + 1) y && G.adj x y then (1 : QuadExt q) else 0)
    have hpair : ∀ x y : Fin n,
        (if G.adj x y then (g x - g y) * (g x - g y) else 0) = term x y + term y x := by
      intro x y
      have hsingle : ∀ m : Nat, ∀ (f : Fin m → QuadExt q) (t : Fin m),
          (∀ i : Fin m, i ≠ t → f i = 0) → sumFinQuad m f = f t := by
        intro m f t hzero
        induction m with
        | zero => exact Fin.elim0 t
        | succ r' ih =>
          simp only [sumFinQuad]
          have hne_last : ∀ i : Fin r', i.castSucc ≠ Fin.last r' := fun i h => by
            have hv := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at hv; omega
          cases t using Fin.lastCases with
          | last =>
            have hz : sumFinQuad r' (fun i => f i.castSucc) = 0 := by
              rw [SumFinQuad.ext (fun i => hzero i.castSucc (hne_last i)), SumFinQuad.zero]
            rw [hz, QuadExt.zero_add]
          | cast t' =>
            have hlast0 : f (Fin.last r') = 0 := hzero (Fin.last r') (hne_last t').symm
            have hsub := ih (fun i => f i.castSucc) t' (fun i hi =>
              hzero i.castSucc (fun h => hi (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h))))
            rw [hsub, hlast0, QuadExt.add_zero]
      cases hxy : G.adj x y
      · have hyx : G.adj y x = false := by rw [G.symm]; exact hxy
        have ht1 : term x y = 0 := by
          dsimp only [term]
          rw [SumFinQuad.ext (g := fun _ => 0) (fun i => by simp [hxy]), SumFinQuad.zero]
          simp [hxy, QuadExt.add_zero]
        have ht2 : term y x = 0 := by
          dsimp only [term]
          rw [SumFinQuad.ext (g := fun _ => 0) (fun i => by simp [hyx]), SumFinQuad.zero]
          simp [hyx, QuadExt.add_zero]
        simp [ht1, ht2, QuadExt.add_zero]
      · have hyx : G.adj y x = true := by rw [G.symm]; exact hxy
        simp only [ite_true]
        cases hbx : Ball G S k x <;> cases hby : Ball G S k y
        · -- Both outside Ball k → g x = g y = 0, and neither is in Shell i (i ≤ k)!
          dsimp only [g]
          rw [nilliBallVec_outside G S k hbx, nilliBallVec_outside G S k hby, QuadExt.sub_self, QuadExt.mul_zero]
          have hns_x : ∀ i, i ≤ k → Shell G S i x = false := fun i hi => by
            cases h : Shell G S i x
            · rfl
            · have := ball_mono_le G S hi (ball_of_shell G S h); rw [hbx] at this; cases this
          have hns_y : ∀ i, i ≤ k → Shell G S i y = false := fun i hi => by
            cases h : Shell G S i y
            · rfl
            · have := ball_mono_le G S hi (ball_of_shell G S h); rw [hby] at this; cases this
          have ht1 : term x y = 0 := by
            dsimp only [term]
            rw [SumFinQuad.ext (g := fun _ => 0) (fun i => by simp [hns_x i.val (by omega)]), SumFinQuad.zero]
            simp [hns_x k (Nat.le_refl k), QuadExt.add_zero]
          have ht2 : term y x = 0 := by
            dsimp only [term]
            rw [SumFinQuad.ext (g := fun _ => 0) (fun i => by simp [hns_y i.val (by omega)]), SumFinQuad.zero]
            simp [hns_y k (Nat.le_refl k), QuadExt.add_zero]
          rw [ht1, ht2, QuadExt.add_zero]
        · -- `x ∉ Ball k`, `y ∈ Ball k` → since `x ~ y`, `y` MUST be in `Shell k` and `x ∈ Shell (k + 1)`!
          obtain ⟨j, hj, hsj⟩ := (ball_iff_exists_shell G S k y).1 hby
          have hx_sk1 : Shell G S (k + 1) x = true := by
            simp only [Shell, Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨ball_step G S hby hyx, hbx⟩
          have hj_eq : j = k := by
            have ⟨h1, _⟩ := shell_adj_diff_le_one G S hx_sk1 hsj hxy
            omega
          rw [hj_eq] at hsj
          dsimp only [g]
          rw [nilliBallVec_outside G S k hbx, nilliBallVec_on_shell G S k (Nat.le_refl k) hsj]
          have hck : QuadExt.pow (QuadExt.sqrtQ (q := d - 1)) (k - k) = 1 := by
            rw [Nat.sub_self]; rfl
          rw [hck]
          have hlhs : (0 - (1 : QuadExt q)) * (0 - 1) = 1 := by
            apply QuadExt.ext <;> simp only [QuadExt.mul_a, QuadExt.mul_b, QuadExt.sub_a, QuadExt.sub_b,
                                             QuadExt.zero_a, QuadExt.zero_b, QuadExt.one_a, QuadExt.one_b] <;> omega
          have hns_x : ∀ i, i ≤ k → Shell G S i x = false := fun i hi =>
            shell_disjoint G S (by omega : k + 1 ≠ i) hx_sk1
          have ht1 : term x y = 0 := by
            dsimp only [term]
            rw [SumFinQuad.ext (g := fun _ => 0) (fun i => by simp [hns_x i.val (by omega)]), SumFinQuad.zero]
            simp [hns_x k (Nat.le_refl k), QuadExt.add_zero]
          have ht2 : term y x = 1 := by
            dsimp only [term]
            rw [SumFinQuad.ext (g := fun _ => 0) (fun i => by
              have hne : k ≠ i.val := by omega
              simp [shell_disjoint G S hne hsj]), SumFinQuad.zero]
            simp [hsj, hx_sk1, hyx, QuadExt.zero_add]
          rw [hlhs, ht1, ht2, QuadExt.zero_add]
        · -- `x ∈ Ball k`, `y ∉ Ball k`: symmetric!
          obtain ⟨i, hi, hsi⟩ := (ball_iff_exists_shell G S k x).1 hbx
          have hy_sk1 : Shell G S (k + 1) y = true := by
            simp only [Shell, Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨ball_step G S hbx hxy, hby⟩
          have hi_eq : i = k := by
            have ⟨h1, _⟩ := shell_adj_diff_le_one G S hy_sk1 hsi hyx
            omega
          rw [hi_eq] at hsi
          dsimp only [g]
          rw [nilliBallVec_outside G S k hby, nilliBallVec_on_shell G S k (Nat.le_refl k) hsi]
          have hck : QuadExt.pow (QuadExt.sqrtQ (q := d - 1)) (k - k) = 1 := by
            rw [Nat.sub_self]; rfl
          rw [hck]
          have hlhs : ((1 : QuadExt q) - 0) * (1 - 0) = 1 := by
            apply QuadExt.ext <;> simp only [QuadExt.mul_a, QuadExt.mul_b, QuadExt.sub_a, QuadExt.sub_b,
                                             QuadExt.zero_a, QuadExt.zero_b, QuadExt.one_a, QuadExt.one_b] <;> omega
          have hns_y : ∀ j, j ≤ k → Shell G S j y = false := fun j hj =>
            shell_disjoint G S (by omega : k + 1 ≠ j) hy_sk1
          have ht1 : term x y = 1 := by
            dsimp only [term]
            rw [SumFinQuad.ext (g := fun _ => 0) (fun i => by
              have hne : k ≠ i.val := by omega
              simp [shell_disjoint G S hne hsi]), SumFinQuad.zero]
            simp [hsi, hy_sk1, hxy, QuadExt.zero_add]
          have ht2 : term y x = 0 := by
            dsimp only [term]
            rw [SumFinQuad.ext (g := fun _ => 0) (fun i => by simp [hns_y i.val (by omega)]), SumFinQuad.zero]
            simp [hns_y k (Nat.le_refl k), QuadExt.add_zero]
          rw [hlhs, ht1, ht2, QuadExt.add_zero]
        · -- Both in `Ball k`: `x ∈ Shell i, y ∈ Shell j` with `|i - j| ≤ 1`!
          obtain ⟨i, hi, hsi⟩ := (ball_iff_exists_shell G S k x).1 hbx
          obtain ⟨j, hj, hsj⟩ := (ball_iff_exists_shell G S k y).1 hby
          have ⟨hdiff1, hdiff2⟩ := shell_adj_diff_le_one G S hsi hsj hxy
          dsimp only [g]
          rw [nilliBallVec_on_shell G S k hi hsi, nilliBallVec_on_shell G S k hj hsj]
          have hx_nk1 : Shell G S (k + 1) x = false := shell_disjoint G S (by omega : i ≠ k + 1) hsi
          have hy_nk1 : Shell G S (k + 1) y = false := shell_disjoint G S (by omega : j ≠ k + 1) hsj
          by_cases hij : i = j
          · subst hij
            rw [QuadExt.sub_self, QuadExt.mul_zero]
            have ht1 : term x y = 0 := by
              dsimp only [term]
              rw [SumFinQuad.ext (g := fun _ => 0) (fun t => by
                by_cases ht : t.val = i
                · have hne : i ≠ t.val + 1 := by omega
                  simp [shell_disjoint G S hne hsj]
                · have hne : i ≠ t.val := fun h => ht h.symm
                  simp [shell_disjoint G S hne hsi]), SumFinQuad.zero]
              simp [hy_nk1, QuadExt.add_zero]
            have ht2 : term y x = 0 := by
              dsimp only [term]
              rw [SumFinQuad.ext (g := fun _ => 0) (fun t => by
                by_cases ht : t.val = i
                · have hne : i ≠ t.val + 1 := by omega
                  simp [shell_disjoint G S hne hsi]
                · have hne : i ≠ t.val := fun h => ht h.symm
                  simp [shell_disjoint G S hne hsj]), SumFinQuad.zero]
              simp [hx_nk1, QuadExt.add_zero]
            rw [ht1, ht2, QuadExt.add_zero]
          · by_cases hlt : i + 1 = j
            · subst hlt
              have hik : i < k := by omega
              let tf : Fin k := ⟨i, hik⟩
              have ht1 : term x y = (c i - c (i + 1)) * (c i - c (i + 1)) := by
                dsimp only [term]
                rw [hsingle k _ tf (fun t ht => by
                  have hne : i ≠ t.val := fun h => ht (Fin.ext h.symm)
                  simp [shell_disjoint G S hne hsi])]
                dsimp only [tf]
                simp [hsi, hsj, hxy, hy_nk1, QuadExt.add_zero]
              have ht2 : term y x = 0 := by
                dsimp only [term]
                rw [SumFinQuad.ext (g := fun _ => 0) (fun t => by
                  by_cases ht : t.val = i + 1
                  · have hne : i ≠ t.val + 1 := by omega
                    simp [shell_disjoint G S hne hsi]
                  · have hne : i + 1 ≠ t.val := fun h => ht h.symm
                    simp [shell_disjoint G S hne hsj]), SumFinQuad.zero]
                simp [hx_nk1, QuadExt.add_zero]
              rw [ht1, ht2, QuadExt.add_zero]
            · have hgt : j + 1 = i := by omega
              subst hgt
              have hjk : j < k := by omega
              let tf : Fin k := ⟨j, hjk⟩
              have ht1 : term x y = 0 := by
                dsimp only [term]
                rw [SumFinQuad.ext (g := fun _ => 0) (fun t => by
                  by_cases ht : t.val = j + 1
                  · have hne : j ≠ t.val + 1 := by omega
                    simp [shell_disjoint G S hne hsj]
                  · have hne : j + 1 ≠ t.val := fun h => ht h.symm
                    simp [shell_disjoint G S hne hsi]), SumFinQuad.zero]
                simp [hy_nk1, QuadExt.add_zero]
              have ht2 : term y x = (c j - c (j + 1)) * (c j - c (j + 1)) := by
                dsimp only [term]
                rw [hsingle k _ tf (fun t ht => by
                  have hne : j ≠ t.val := fun h => ht (Fin.ext h.symm)
                  simp [shell_disjoint G S hne hsj])]
                dsimp only [tf]
                simp [hsi, hsj, hyx, hx_nk1, QuadExt.add_zero]
              have hsq_sym : (c (j + 1) - c j) * (c (j + 1) - c j) = (c j - c (j + 1)) * (c j - c (j + 1)) := by
                have hneg : c (j + 1) - c j = -(c j - c (j + 1)) := by
                  apply QuadExt.ext <;> simp only [QuadExt.sub_a, QuadExt.sub_b, QuadExt.neg_a, QuadExt.neg_b] <;> omega
                rw [hneg, QuadExt.neg_mul, QuadExt.mul_neg, QuadExt.neg_neg]
              rw [ht1, ht2, QuadExt.zero_add]; exact hsq_sym
    -- Sum `hpair` over all `(x, y)`!
    unfold dirichletSumQuad
    rw [SumFinQuad.ext (fun x => SumFinQuad.ext (fun y => hpair x y))]
    simp only [SumFinQuad.add]
    have hcomm : sumFinQuad n (fun x => sumFinQuad n (fun y => term y x)) =
        sumFinQuad n (fun x => sumFinQuad n (fun y => term x y)) := SumFinQuad.comm _
    rw [hcomm]
    have htwo : ∀ z : QuadExt q, z + z = QuadExt.ofInt 2 * z := fun z => by
      apply QuadExt.ext <;> simp only [QuadExt.add_a, QuadExt.add_b, QuadExt.mul_a, QuadExt.mul_b,
                                       QuadExt.ofInt_a, QuadExt.ofInt_b, Int.zero_mul, Int.add_zero] <;> omega
    rw [htwo]
    congr 1
    -- Evaluate `Σ_x Σ_y term x y`
    dsimp only [term]
    simp only [SumFinQuad.add]
    congr 1
    · -- Swap `Σ_i` outside `Σ_x Σ_y`
      rw [SumFinQuad.ext (fun x => SumFinQuad.comm _), SumFinQuad.comm]
      apply SumFinQuad.ext; intro i
      unfold edgeCountInt
      rw [SumFinQuad.ofInt_sum, ← SumFinQuad.mul_right]
      apply SumFinQuad.ext; intro x
      rw [SumFinQuad.ofInt_sum, ← SumFinQuad.mul_right]
      apply SumFinQuad.ext; intro y
      cases Shell G S i.val x && Shell G S (i.val + 1) y && G.adj x y
      · symm; exact QuadExt.zero_mul _
      · symm; exact QuadExt.one_mul _
    · unfold edgeCountInt
      rw [SumFinQuad.ofInt_sum]
      apply SumFinQuad.ext; intro x
      rw [SumFinQuad.ofInt_sum]
      apply SumFinQuad.ext; intro y
      cases Shell G S k x && Shell G S (k + 1) y && G.adj x y <;> rfl
  -- Step 2: Upper-bound each shell edge count by `q * |Shell i|`!
  have hdiff_id : ∀ i : Fin k,
      QuadExt.ofNat q * ((c i.val - c (i.val + 1)) * (c i.val - c (i.val + 1))) =
      ((r - 1) * (r - 1)) * QuadExt.ofNat (q ^ (k - i.val)) := by
    intro i
    have hpow_step : c i.val = c (i.val + 1) * r := by
      dsimp only [c]
      have heq : k - i.val = (k - (i.val + 1)) + 1 := by omega
      rw [heq]; rfl
    have hfac : c i.val - c (i.val + 1) = c (i.val + 1) * (r - 1) := by
      rw [hpow_step, QuadExt.left_distrib_sub, QuadExt.mul_one]
    rw [hfac]
    have hsq : (c (i.val + 1) * (r - 1)) * (c (i.val + 1) * (r - 1)) =
        (c (i.val + 1) * c (i.val + 1)) * ((r - 1) * (r - 1)) := by
      rw [QuadExt.mul_assoc, ← QuadExt.mul_assoc (r - 1) (c (i.val + 1)) (r - 1),
          QuadExt.mul_comm (r - 1) (c (i.val + 1)), QuadExt.mul_assoc (c (i.val + 1)) (r - 1) (r - 1),
          ← QuadExt.mul_assoc (c (i.val + 1)) (c (i.val + 1))]
    rw [hsq, QuadExt.pow_sqrtQ_sq (k - (i.val + 1))]
    have hqpow : QuadExt.ofNat (q := q) q * QuadExt.ofNat (q ^ (k - (i.val + 1))) =
        QuadExt.ofNat (q ^ (k - i.val)) := by
      have heq : k - i.val = (k - (i.val + 1)) + 1 := by omega
      rw [heq]
      apply QuadExt.ext <;> simp only [QuadExt.mul_a, QuadExt.mul_b, QuadExt.ofNat_a, QuadExt.ofNat_b,
                                       Nat.pow_succ, Int.natCast_mul, Int.mul_zero, Int.zero_mul, Int.add_zero]
      exact Int.mul_comm _ _
    calc QuadExt.ofNat q * (QuadExt.ofNat (q ^ (k - (i.val + 1))) * ((r - 1) * (r - 1)))
        = (QuadExt.ofNat q * QuadExt.ofNat (q ^ (k - (i.val + 1)))) * ((r - 1) * (r - 1)) :=
            (QuadExt.mul_assoc _ _ _).symm
      _ = QuadExt.ofNat (q ^ (k - i.val)) * ((r - 1) * (r - 1)) := by rw [hqpow]
      _ = ((r - 1) * (r - 1)) * QuadExt.ofNat (q ^ (k - i.val)) := QuadExt.mul_comm _ _
  have hsum_ub :
      sumFinQuad k (fun i : Fin k =>
        QuadExt.ofInt (edgeCountInt G (Shell G S i.val) (Shell G S (i.val + 1))) *
        ((c i.val - c (i.val + 1)) * (c i.val - c (i.val + 1)))) +
      QuadExt.ofInt (edgeCountInt G (Shell G S k) (Shell G S (k + 1))) ≤e
      ((r - 1) * (r - 1)) * normSqQuad g + (QuadExt.ofInt 2 * r - 1) * QuadExt.ofInt (cardInt (Shell G S k)) := by
    have hpart1 :
        sumFinQuad k (fun i : Fin k =>
          QuadExt.ofInt (edgeCountInt G (Shell G S i.val) (Shell G S (i.val + 1))) *
          ((c i.val - c (i.val + 1)) * (c i.val - c (i.val + 1)))) ≤e
        sumFinQuad k (fun i : Fin k =>
          ((r - 1) * (r - 1)) * (QuadExt.ofInt (cardInt (Shell G S i.val)) * QuadExt.ofNat (q ^ (k - i.val)))) := by
      apply SumFinQuad.le hq; intro i
      have hedge := edgeSeed_all_shells_out_edges_le G hadj (by omega) i.val
      have h1 := QuadExt.mul_le_mul_of_nonneg_right hq (QuadExt.ofInt_le_ofInt hedge)
        (QuadExt.sq_nonneg (c i.val - c (i.val + 1)))
      have h2 : QuadExt.ofInt ((q : Int) * cardInt (Shell G S i.val)) *
          ((c i.val - c (i.val + 1)) * (c i.val - c (i.val + 1))) =
          ((r - 1) * (r - 1)) * (QuadExt.ofInt (cardInt (Shell G S i.val)) * QuadExt.ofNat (q ^ (k - i.val))) := by
        rw [QuadExt.ofInt_mul, QuadExt.mul_comm (QuadExt.ofInt (q : Int)) _, QuadExt.mul_assoc]
        change QuadExt.ofInt (cardInt (Shell G S i.val)) * (QuadExt.ofNat q * ((c i.val - c (i.val + 1)) * (c i.val - c (i.val + 1)))) = _
        rw [hdiff_id i, ← QuadExt.mul_assoc, QuadExt.mul_comm (QuadExt.ofInt (cardInt (Shell G S i.val))) _,
            QuadExt.mul_assoc]
      rwa [h2] at h1
    have hpart2 : QuadExt.ofInt (edgeCountInt G (Shell G S k) (Shell G S (k + 1))) ≤e
        ((r - 1) * (r - 1)) * QuadExt.ofInt (cardInt (Shell G S k)) +
        (QuadExt.ofInt 2 * r - 1) * QuadExt.ofInt (cardInt (Shell G S k)) := by
      have hedge := edgeSeed_all_shells_out_edges_le G hadj (by omega) k
      have h1 := QuadExt.ofInt_le_ofInt (q := q) hedge
      have hsplit_q : QuadExt.ofInt (q := q) ((q : Int) * cardInt (Shell G S k)) =
          ((r - 1) * (r - 1)) * QuadExt.ofInt (cardInt (Shell G S k)) +
          (QuadExt.ofInt 2 * r - 1) * QuadExt.ofInt (cardInt (Shell G S k)) := by
        have hq_id : QuadExt.ofInt (q := q) (q : Int) = (r - 1) * (r - 1) + (QuadExt.ofInt 2 * r - 1) := by
          dsimp only [r]
          rw [QuadExt.sq_sqrtQ_sub_one]
          apply QuadExt.ext <;>
            simp only [QuadExt.ofInt_a, QuadExt.ofInt_b, QuadExt.add_a, QuadExt.add_b,
                       QuadExt.sub_a, QuadExt.sub_b, QuadExt.mul_a, QuadExt.mul_b,
                       QuadExt.sqrtQ_a, QuadExt.sqrtQ_b, QuadExt.one_a, QuadExt.one_b] <;> omega
        rw [QuadExt.ofInt_mul, hq_id, QuadExt.right_distrib]
      rwa [hsplit_q] at h1
    have hcomb := QuadExt.add_le_add hq hpart1 hpart2
    -- Combine the `k` terms of `hpart1` + the `k`-th term of `hpart2` into `((r - 1)²) * normSqQuad g`!
    have hnorm_split :
        sumFinQuad k (fun i : Fin k =>
          ((r - 1) * (r - 1)) * (QuadExt.ofInt (cardInt (Shell G S i.val)) * QuadExt.ofNat (q ^ (k - i.val)))) +
        (((r - 1) * (r - 1)) * QuadExt.ofInt (cardInt (Shell G S k)) +
         (QuadExt.ofInt 2 * r - 1) * QuadExt.ofInt (cardInt (Shell G S k))) =
        ((r - 1) * (r - 1)) * normSqQuad g +
        (QuadExt.ofInt 2 * r - 1) * QuadExt.ofInt (cardInt (Shell G S k)) := by
      rw [← QuadExt.add_assoc]
      congr 1
      rw [SumFinQuad.mul_left, ← QuadExt.left_distrib]
      congr 1
      rw [nilliBallVec_normSq G S k]
      simp only [sumFinInt, QuadExt.ofInt_add]
      have hlast : (Fin.last k).val = k := rfl
      rw [hlast, Nat.sub_self, Int.pow_zero, Int.mul_one]
      congr 1
      rw [SumFinQuad.ofInt_sum]
      apply SumFinQuad.ext; intro i
      rw [QuadExt.ofInt_mul]
      have hpow : ((((q ^ (k - i.val) : Nat) : Int))) = ((q : Int) ^ (k - i.val)) := by
        have hp : ∀ t : Nat, ((q ^ t : Nat) : Int) = (q : Int) ^ t := fun t => by
          induction t with
          | zero => simp
          | succ u ih => simp only [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
        exact hp (k - i.val)
      have h2 : QuadExt.ofNat (q := q) (q ^ (k - i.val)) = QuadExt.ofInt ((q : Int) ^ (k - i.val)) := by
        apply QuadExt.ext <;> simp only [QuadExt.ofNat_a, QuadExt.ofNat_b, QuadExt.ofInt_a, QuadExt.ofInt_b, hpow]
      rw [h2]; rfl
    rwa [hnorm_split] at hcomb
  -- Step 3: Monotonicity of `|Shell i| * q^(k - i)` gives `(k + 1) * |Shell k| ≤ normSqQuad g`!
  have hpow_q_nn : ∀ t : Nat, (0 : Int) ≤ (q : Int) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ u ihu => rw [Int.pow_succ]; exact Int.mul_nonneg ihu (by omega)
  have hshell_mono : ∀ i : Nat, i ≤ k →
      cardInt (Shell G S k) ≤ cardInt (Shell G S i) * ((q : Int) ^ (k - i)) := by
    intro i hi
    -- Induct on `m = k - i`
    have haux : ∀ m : Nat, ∀ j : Nat, j + m = k →
        cardInt (Shell G S k) ≤ cardInt (Shell G S j) * ((q : Int) ^ m) := by
      intro m
      induction m with
      | zero =>
        intro j hj
        have hjk : j = k := by omega
        rw [hjk, Int.pow_zero, Int.mul_one]
        exact Int.le_refl _
      | succ t ih =>
        intro j hj
        have hstep := edgeSeed_shell_card_growth G hadj (by omega) j
        have hrec := ih (j + 1) (by omega)
        have hmul := Int.mul_le_mul_of_nonneg_right hstep (hpow_q_nn t)
        have hpow_eq : ((q : Int) * cardInt (Shell G S j)) * (q : Int) ^ t =
            cardInt (Shell G S j) * (q : Int) ^ (t + 1) := by
          rw [Int.pow_succ]; ac_rfl
        dsimp only [S, q] at hrec hmul hpow_eq ⊢
        omega
    exact haux (k - i) i (by omega)
  have hbd_k : ((k + 1 : Nat) : Int) * cardInt (Shell G S k) ≤
      sumFinInt (k + 1) (fun i : Fin (k + 1) => cardInt (Shell G S i.val) * (q : Int) ^ (k - i.val)) := by
    have h1 : sumFinInt (k + 1) (fun _ : Fin (k + 1) => cardInt (Shell G S k)) ≤
        sumFinInt (k + 1) (fun i : Fin (k + 1) => cardInt (Shell G S i.val) * (q : Int) ^ (k - i.val)) :=
      SumFinInt.le (fun i => hshell_mono i.val (by omega))
    rwa [SumFinInt.const] at h1
  -- Step 4: Multiply `hsum_ub` by `(k + 1)` and apply `2r - 1 ≥ 0` + `hbd_k`!
  have h2r_sub_nn : QuadExt.nonneg (QuadExt.ofInt (q := q) 2 * r - 1) := by
    dsimp only [r]
    right
    refine ⟨by simp only [QuadExt.sub_a, QuadExt.mul_a, QuadExt.ofInt_a, QuadExt.ofInt_b,
                          QuadExt.sqrtQ_a, QuadExt.sqrtQ_b, QuadExt.one_a]; omega,
            by simp only [QuadExt.sub_b, QuadExt.mul_b, QuadExt.ofInt_a, QuadExt.ofInt_b,
                          QuadExt.sqrtQ_a, QuadExt.sqrtQ_b, QuadExt.one_b]; omega, ?_⟩
    simp only [QuadExt.sub_a, QuadExt.sub_b, QuadExt.mul_a, QuadExt.mul_b,
               QuadExt.ofInt_a, QuadExt.ofInt_b, QuadExt.sqrtQ_a, QuadExt.sqrtQ_b,
               QuadExt.one_a, QuadExt.one_b]
    omega
  -- Exact Laplacian identity: `2 * (d ‖g‖² - ⟨g, A g⟩) = dirichletSumQuad G g`
  -- Cancelling `2 > 0`: `d ‖g‖² - ⟨g, A g⟩ = sum_lhs ≤ (r - 1)² ‖g‖² + (2r - 1) |Shell k|`!
  have hlap_le : QuadExt.ofNat d * normSqQuad g - quadFormQuad G g g ≤e
      ((r - 1) * (r - 1)) * normSqQuad g + (QuadExt.ofInt 2 * r - 1) * QuadExt.ofInt (cardInt (Shell G S k)) := by
    have h2eq : QuadExt.ofInt (q := q) 2 * (QuadExt.ofNat d * normSqQuad g - quadFormQuad G g g) =
        QuadExt.ofInt 2 *
          (sumFinQuad k (fun i : Fin k =>
              QuadExt.ofInt (edgeCountInt G (Shell G S i.val) (Shell G S (i.val + 1))) *
              ((c i.val - c (i.val + 1)) * (c i.val - c (i.val + 1)))) +
           QuadExt.ofInt (edgeCountInt G (Shell G S k) (Shell G S (k + 1)))) := by
      rw [← dirichletSumQuad_eq G g, hdir_eq]
    have hsub_eq : QuadExt.ofNat d * normSqQuad g - quadFormQuad G g g =
        sumFinQuad k (fun i : Fin k =>
            QuadExt.ofInt (edgeCountInt G (Shell G S i.val) (Shell G S (i.val + 1))) *
            ((c i.val - c (i.val + 1)) * (c i.val - c (i.val + 1)))) +
        QuadExt.ofInt (edgeCountInt G (Shell G S k) (Shell G S (k + 1))) := by
      have ha := congrArg QuadExt.a h2eq
      have hb := congrArg QuadExt.b h2eq
      simp only [QuadExt.mul_a, QuadExt.mul_b, QuadExt.ofInt_a, QuadExt.ofInt_b, Int.zero_mul, Int.add_zero] at ha hb
      apply QuadExt.ext <;> omega
    rw [hsub_eq]; exact hsum_ub
  -- Multiply by `k + 1 > 0`!
  have hk1_mul := QuadExt.mul_le_mul_of_nonneg_left hq hlap_le (QuadExt.nonneg_ofNat (k + 1))
  have htail_le : QuadExt.ofNat (k + 1) * ((QuadExt.ofInt 2 * r - 1) * QuadExt.ofInt (cardInt (Shell G S k))) ≤e
      (QuadExt.ofInt 2 * r - 1) * normSqQuad g := by
    have h1 : QuadExt.ofNat (k + 1) * ((QuadExt.ofInt 2 * r - 1) * QuadExt.ofInt (cardInt (Shell G S k))) =
        (QuadExt.ofInt 2 * r - 1) * QuadExt.ofInt (((k + 1 : Nat) : Int) * cardInt (Shell G S k)) := by
      rw [QuadExt.ofInt_mul, ← QuadExt.mul_assoc, QuadExt.mul_comm (QuadExt.ofNat (k + 1)) _, QuadExt.mul_assoc]; rfl
    rw [h1, nilliBallVec_normSq G S k]
    exact QuadExt.mul_le_mul_of_nonneg_left hq (QuadExt.ofInt_le_ofInt hbd_k) h2r_sub_nn
  have hcomb2 : QuadExt.ofNat (k + 1) * (QuadExt.ofNat d * normSqQuad g - quadFormQuad G g g) ≤e
      (QuadExt.ofNat (k + 1) * ((r - 1) * (r - 1)) + (QuadExt.ofInt 2 * r - 1)) * normSqQuad g := by
    rw [QuadExt.left_distrib] at hk1_mul
    have hstep := QuadExt.add_le_add hq (QuadExt.le_refl (QuadExt.ofNat (k + 1) * (((r - 1) * (r - 1)) * normSqQuad g))) htail_le
    have hfin := QuadExt.le_trans hq hk1_mul hstep
    rw [← QuadExt.mul_assoc, ← QuadExt.right_distrib] at hfin
    exact hfin
  -- Algebraic rearrangement: `(k+1) d - ((k+1)(r - 1)² + (2r - 1)) = 2k r + 1`!
  have halg : QuadExt.ofNat (q := q) (k + 1) * QuadExt.ofNat d -
      (QuadExt.ofNat (k + 1) * ((r - 1) * (r - 1)) + (QuadExt.ofInt 2 * r - 1)) =
      QuadExt.ofInt (2 * (k : Int)) * r + 1 := by
    dsimp only [r]
    rw [QuadExt.sq_sqrtQ_sub_one]
    have hd_eq : (d : Int) = (q : Int) + 1 := by omega
    apply QuadExt.ext <;>
      simp only [QuadExt.sub_a, QuadExt.sub_b, QuadExt.add_a, QuadExt.add_b,
                 QuadExt.mul_a, QuadExt.mul_b, QuadExt.ofNat_a, QuadExt.ofNat_b,
                 QuadExt.ofInt_a, QuadExt.ofInt_b, QuadExt.sqrtQ_a, QuadExt.sqrtQ_b,
                 QuadExt.one_a, QuadExt.one_b, hd_eq, Int.mul_zero, Int.zero_mul,
                 Int.add_zero, Int.zero_add, Int.mul_one]
    · have hk_cast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk_cast, Int.add_mul]; omega
    · have hk_cast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk_cast, Int.add_mul]; omega
  unfold QuadExt.le at hcomb2 ⊢
  have heq_diff : QuadExt.ofNat (k + 1) * quadFormQuad G g g -
      (QuadExt.ofInt (2 * (k : Int)) * r + 1) * normSqQuad g =
      (QuadExt.ofNat (k + 1) * ((r - 1) * (r - 1)) + (QuadExt.ofInt 2 * r - 1)) * normSqQuad g -
      QuadExt.ofNat (k + 1) * (QuadExt.ofNat d * normSqQuad g - quadFormQuad G g g) := by
    rw [← halg, QuadExt.right_distrib_sub, QuadExt.mul_assoc (QuadExt.ofNat (k + 1)) (QuadExt.ofNat d),
        QuadExt.left_distrib_sub (QuadExt.ofNat (k + 1))]
    apply QuadExt.ext <;> simp only [QuadExt.sub_a, QuadExt.sub_b] <;> omega
  rw [heq_diff]; exact hcomb2

/-! ### Main Theorem 3: Nilli's Alon–Boppana Spectral Barrier (1991) -/

/-- **THEOREM 3 (Nilli's Alon–Boppana Spectral Barrier — Edge-Distance Form, 1991):**
For ALL `d ≥ 3`, ALL `k ≥ 0`, and EVERY `d`-regular graph `G` containing two edges
`e₁ = {u₁, u₂}` and `e₂ = {v₁, v₂}` at distance `≥ 2k + 2` (i.e. `Ball e₁ (2k + 1)` disjoint from `e₂`):
constructs an EXPLICIT test vector `f : Fin n → QuadExt (d - 1)` satisfying:
1. `sumFinQuad n f = 0` (`f ⊥ 1`),
2. `0 < (normSqQuad f).a ∧ 0 ≤ (normSqQuad f).b` (strictly positive squared norm),
3. `(2k √(d - 1) + 1) · ‖f‖² ≤ (k + 1) · ⟨f, A f⟩`
   (i.e. `⟨f, A f⟩ / ‖f‖² ≥ 2√(d - 1) - (2√(d - 1) - 1) / (k + 1)`!). -/
theorem nilli_alon_boppana_edge_barrier (G : RegGraph n d) (hd : 3 ≤ d) (k : Nat)
    {u1 u2 v1 v2 : Fin n} (he1 : G.adj u1 u2 = true) (he2 : G.adj v1 v2 = true)
    (hdist : ∀ x, Ball G (edgeSeed u1 u2) (2 * k + 1) x = true → edgeSeed v1 v2 x = false) :
    ∃ f : Fin n → QuadExt (d - 1),
      sumFinQuad n f = 0 ∧
      0 < (normSqQuad f).a ∧ 0 ≤ (normSqQuad f).b ∧
      (QuadExt.ofInt (2 * (k : Int)) * QuadExt.sqrtQ + 1) * normSqQuad f ≤e
      QuadExt.ofNat (k + 1) * quadFormQuad G f f := by
  let S1 := edgeSeed u1 u2
  let S2 := edgeSeed v1 v2
  let q : Nat := d - 1
  have hq : 0 < q := by omega
  let g : Fin n → QuadExt q := nilliBallVec G S1 k
  let h : Fin n → QuadExt q := nilliBallVec G S2 k
  let α : QuadExt q := sumFinQuad n h
  let β : QuadExt q := sumFinQuad n g
  let f : Fin n → QuadExt q := fun x => α * g x - β * h x
  -- Disjointness of `Ball S1 k` and `Ball S2 k`, and no edges between them!
  have hdisj_k : ∀ x, Ball G S1 k x = true → Ball G S2 k x = false :=
    ball_symm_disjoint G S1 S2 k k (fun x hx => hdist x (ball_mono_le G S1 (by omega : k + k ≤ 2 * k + 1) hx))
  have hdisj_adj : ∀ x y, Ball G S1 k x = true → G.adj x y = true → Ball G S2 k y = false := by
    intro x y hx hxy
    have hx1 : Ball G S1 (k + 1) y = true := ball_step G S1 hx hxy
    exact ball_symm_disjoint G S1 S2 (k + 1) k (fun z hz => hdist z (by
      have heq : (k + 1) + k = 2 * k + 1 := by omega
      rw [← heq]; exact hz)) y hx1
  -- Support vanishing: `g x * h x = 0` for all `x`, and `g x * h y = 0` whenever `G.adj x y`!
  have hgh_zero : ∀ x, g x * h x = 0 := by
    intro x
    dsimp only [g, h]
    cases hb1 : Ball G S1 k x
    · rw [nilliBallVec_outside G S1 k hb1, QuadExt.zero_mul]
    · rw [nilliBallVec_outside G S2 k (hdisj_k x hb1), QuadExt.mul_zero]
  have hgh_adj_zero : ∀ x y, G.adj x y = true → g x * h y = 0 := by
    intro x y hxy
    dsimp only [g, h]
    cases hb1 : Ball G S1 k x
    · rw [nilliBallVec_outside G S1 k hb1, QuadExt.zero_mul]
    · rw [nilliBallVec_outside G S2 k (hdisj_adj x y hb1 hxy), QuadExt.mul_zero]
  -- 1. Zero mean: `Σ f = α β - β α = 0`
  have hf_zm : sumFinQuad n f = 0 := by
    dsimp only [f]
    rw [SumFinQuad.sub, SumFinQuad.mul_left, SumFinQuad.mul_left, QuadExt.mul_comm β α, QuadExt.sub_self]
  -- 2. Norm decomposition: `‖f‖² = α² ‖g‖² + β² ‖h‖²`
  have hf_norm : normSqQuad f = (α * α) * normSqQuad g + (β * β) * normSqQuad h := by
    unfold normSqQuad innerQuad
    have hpt : ∀ x, f x * f x = (α * α) * (g x * g x) + (β * β) * (h x * h x) := by
      intro x
      dsimp only [f]
      rw [QuadExt.right_distrib_sub, QuadExt.left_distrib_sub, QuadExt.left_distrib_sub]
      have c1 : (α * g x) * (β * h x) = 0 := by
        calc (α * g x) * (β * h x)
            = (α * β) * (g x * h x) := by
                rw [QuadExt.mul_assoc, ← QuadExt.mul_assoc (g x) β (h x),
                    QuadExt.mul_comm (g x) β, QuadExt.mul_assoc β (g x) (h x),
                    ← QuadExt.mul_assoc α β]
          _ = 0 := by rw [hgh_zero x, QuadExt.mul_zero]
      have c2 : (β * h x) * (α * g x) = 0 := by rw [QuadExt.mul_comm, c1]
      have t1 : (α * g x) * (α * g x) = (α * α) * (g x * g x) := by
        rw [QuadExt.mul_assoc, ← QuadExt.mul_assoc (g x) α (g x),
            QuadExt.mul_comm (g x) α, QuadExt.mul_assoc α (g x) (g x),
            ← QuadExt.mul_assoc α α]
      have t2 : (β * h x) * (β * h x) = (β * β) * (h x * h x) := by
        rw [QuadExt.mul_assoc, ← QuadExt.mul_assoc (h x) β (h x),
            QuadExt.mul_comm (h x) β, QuadExt.mul_assoc β (h x) (h x),
            ← QuadExt.mul_assoc β β]
      rw [c1, c2, t1, t2]
      apply QuadExt.ext <;> simp only [QuadExt.sub_a, QuadExt.sub_b, QuadExt.add_a, QuadExt.add_b,
                                       QuadExt.zero_a, QuadExt.zero_b] <;> omega
    rw [SumFinQuad.ext hpt, SumFinQuad.add, SumFinQuad.mul_left, SumFinQuad.mul_left]
  -- 3. Quadratic form decomposition: `⟨f, A f⟩ = α² ⟨g, A g⟩ + β² ⟨h, A h⟩`
  have hf_quad : quadFormQuad G f f = (α * α) * quadFormQuad G g g + (β * β) * quadFormQuad G h h := by
    unfold quadFormQuad
    have hpt : ∀ x y, (if G.adj x y then f x * f y else 0) =
        (α * α) * (if G.adj x y then g x * g y else 0) +
        (β * β) * (if G.adj x y then h x * h y else 0) := by
      intro x y
      cases hxy : G.adj x y
      · simp [QuadExt.mul_zero, QuadExt.add_zero]
      · simp only [ite_true]
        dsimp only [f]
        rw [QuadExt.right_distrib_sub, QuadExt.left_distrib_sub, QuadExt.left_distrib_sub]
        have c1 : (α * g x) * (β * h y) = 0 := by
          calc (α * g x) * (β * h y)
              = (α * β) * (g x * h y) := by
                  rw [QuadExt.mul_assoc, ← QuadExt.mul_assoc (g x) β (h y),
                      QuadExt.mul_comm (g x) β, QuadExt.mul_assoc β (g x) (h y),
                      ← QuadExt.mul_assoc α β]
            _ = 0 := by rw [hgh_adj_zero x y hxy, QuadExt.mul_zero]
        have c2 : (β * h x) * (α * g y) = 0 := by
          have hyx : G.adj y x = true := by rw [G.symm]; exact hxy
          calc (β * h x) * (α * g y)
              = (β * α) * (g y * h x) := by
                  rw [QuadExt.mul_assoc, ← QuadExt.mul_assoc (h x) α (g y),
                      QuadExt.mul_comm (h x) α, QuadExt.mul_assoc α (h x) (g y),
                      ← QuadExt.mul_assoc β α, QuadExt.mul_comm (h x) (g y)]
            _ = 0 := by rw [hgh_adj_zero y x hyx, QuadExt.mul_zero]
        have t1 : (α * g x) * (α * g y) = (α * α) * (g x * g y) := by
          rw [QuadExt.mul_assoc, ← QuadExt.mul_assoc (g x) α (g y),
              QuadExt.mul_comm (g x) α, QuadExt.mul_assoc α (g x) (g y),
              ← QuadExt.mul_assoc α α]
        have t2 : (β * h x) * (β * h y) = (β * β) * (h x * h y) := by
          rw [QuadExt.mul_assoc, ← QuadExt.mul_assoc (h x) β (h y),
              QuadExt.mul_comm (h x) β, QuadExt.mul_assoc β (h x) (h y),
              ← QuadExt.mul_assoc β β]
        rw [c1, c2, t1, t2]
        apply QuadExt.ext <;> simp only [QuadExt.sub_a, QuadExt.sub_b, QuadExt.add_a, QuadExt.add_b,
                                         QuadExt.zero_a, QuadExt.zero_b] <;> omega
    rw [SumFinQuad.ext (fun x => SumFinQuad.ext (fun y => hpt x y))]
    simp only [SumFinQuad.add, SumFinQuad.mul_left]
  -- 4. Positivity of `‖f‖²` (`(‖f‖²).a > 0 ∧ (‖f‖²).b ≥ 0`)
  have hvec_coords_nn : ∀ (S : Fin n → Bool) (x : Fin n),
      0 ≤ (nilliBallVec G S k x).a ∧ 0 ≤ (nilliBallVec G S k x).b := by
    intro S x
    cases hb : Ball G S k x
    · rw [nilliBallVec_outside G S k hb]; simp
    · obtain ⟨j, hj, hsj⟩ := (ball_iff_exists_shell G S k x).1 hb
      rw [nilliBallVec_on_shell G S k hj hsj]
      exact QuadExt.pow_sqrtQ_coords_nonneg (k - j)
  have hsum_coords_pos : ∀ (S : Fin n → Bool) (w : Fin n), S w = true →
      0 ≤ (sumFinQuad n (nilliBallVec G S k)).a ∧
      0 ≤ (sumFinQuad n (nilliBallVec G S k)).b ∧
      0 < (sumFinQuad n (nilliBallVec G S k)).a + (sumFinQuad n (nilliBallVec G S k)).b := by
    intro S w hw
    rw [SumFinQuad.fst_eq, SumFinQuad.snd_eq]
    have ha_nn : 0 ≤ sumFinInt n (fun x => (nilliBallVec G S k x).a) :=
      SumFinInt.nonneg (fun x => (hvec_coords_nn S x).1)
    have hb_nn : 0 ≤ sumFinInt n (fun x => (nilliBallVec G S k x).b) :=
      SumFinInt.nonneg (fun x => (hvec_coords_nn S x).2)
    have hpow_pos : ∀ m : Nat, 0 < (QuadExt.pow (QuadExt.sqrtQ (q := q)) m).a +
        (QuadExt.pow (QuadExt.sqrtQ (q := q)) m).b := by
      intro m
      induction m with
      | zero => simp [QuadExt.pow, QuadExt.one]
      | succ t ih =>
        have h1 : QuadExt.pow (QuadExt.sqrtQ (q := q)) (t + 1) = QuadExt.pow QuadExt.sqrtQ t * QuadExt.sqrtQ := rfl
        rw [h1]
        simp only [QuadExt.mul_a, QuadExt.mul_b, QuadExt.sqrtQ_a, QuadExt.sqrtQ_b,
                   Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero]
        have ⟨hpa, hpb⟩ := QuadExt.pow_sqrtQ_coords_nonneg (q := q) t
        have hqb : (QuadExt.pow (QuadExt.sqrtQ (q := q)) t).b ≤
            (q : Int) * (QuadExt.pow (QuadExt.sqrtQ (q := q)) t).b := by
          have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ (q : Int)) hpb
          simpa using this
        omega
    have hw_val : nilliBallVec G S k w = QuadExt.pow QuadExt.sqrtQ k := by
      have h0 : Shell G S 0 w = true := hw
      have h1 := nilliBallVec_on_shell G S k (Nat.zero_le k) h0
      simpa using h1
    have hge_w : (nilliBallVec G S k w).a + (nilliBallVec G S k w).b ≤
        sumFinInt n (fun x => (nilliBallVec G S k x).a) + sumFinInt n (fun x => (nilliBallVec G S k x).b) := by
      rw [← SumFinInt.add]
      have hle : sumFinInt n (fun x => if x = w then (nilliBallVec G S k w).a + (nilliBallVec G S k w).b else 0) ≤
          sumFinInt n (fun x => (nilliBallVec G S k x).a + (nilliBallVec G S k x).b) := by
        apply SumFinInt.le; intro x
        by_cases hxw : x = w
        · subst hxw; simp
        · simp only [hxw, ite_false]
          have ⟨h1, h2⟩ := hvec_coords_nn S x; omega
      rwa [SumFinInt.single w _] at hle
    have hwp := hpow_pos k
    rw [← hw_val] at hwp
    exact ⟨ha_nn, hb_nn, by omega⟩
  have ⟨hαa, hαb, hαp⟩ := hsum_coords_pos S2 v1 (by simp [S2, edgeSeed])
  have ⟨hβa, hβb, hβp⟩ := hsum_coords_pos S1 u1 (by simp [S1, edgeSeed])
  have hsq_pos : ∀ z : QuadExt q, 0 ≤ z.a → 0 ≤ z.b → 0 < z.a + z.b →
      0 < (z * z).a ∧ 0 ≤ (z * z).b := by
    intro z hza hzb hzp
    simp only [QuadExt.mul_a, QuadExt.mul_b]
    refine ⟨?_, by have := Int.mul_nonneg hza hzb; rw [Int.mul_comm z.b z.a]; omega⟩
    by_cases ha0 : z.a = 0
    · have hbp : 0 < z.b := by omega
      have h1 : 0 < (q : Int) * (z.b * z.b) := Int.mul_pos (by omega) (Int.mul_pos hbp hbp)
      rw [ha0]; simp only [Int.zero_mul, Int.zero_add]; exact h1
    · have hap : 0 < z.a := by omega
      have h1 : 0 < z.a * z.a := Int.mul_pos hap hap
      have h2 : 0 ≤ (q : Int) * (z.b * z.b) := Int.mul_nonneg (by omega) (Q.int_sq_nonneg z.b)
      omega
  have ⟨hα2a, hα2b⟩ := hsq_pos α hαa hαb hαp
  have ⟨hβ2a, hβ2b⟩ := hsq_pos β hβa hβb hβp
  have hpow_q_pos : ∀ m : Nat, (0 : Int) < (q : Int) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ t ih => rw [Int.pow_succ]; exact Int.mul_pos ih (by omega)
  have hnorm_ball_pos : ∀ (S : Fin n → Bool) (w : Fin n), S w = true →
      0 < (normSqQuad (nilliBallVec G S k)).a ∧ (normSqQuad (nilliBallVec G S k)).b = 0 := by
    intro S w hw
    rw [nilliBallVec_normSq G S k]
    simp only [QuadExt.ofInt_a, QuadExt.ofInt_b, and_true]
    have hpow_pos : (0 : Int) < (q : Int) ^ k := hpow_q_pos k
    have hc0 : 1 ≤ cardInt (Shell G S 0) := by
      unfold cardInt
      have h1 : sumFinInt n (fun x => if x = w then (1 : Int) else 0) ≤ sumFinInt n (indInt (Shell G S 0)) := by
        apply SumFinInt.le; intro x
        by_cases hxw : x = w
        · subst hxw; unfold indInt Shell; simp [hw]
        · unfold indInt; simp only [hxw, ite_false]; cases Shell G S 0 x <;> simp
      rwa [SumFinInt.single w 1] at h1
    have h0_le : cardInt (Shell G S 0) * (q : Int) ^ k ≤
        sumFinInt (k + 1) (fun i : Fin (k + 1) => cardInt (Shell G S i.val) * (q : Int) ^ (k - i.val)) := by
      let z0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
      have hle : sumFinInt (k + 1) (fun i : Fin (k + 1) =>
          if i = z0 then cardInt (Shell G S 0) * (q : Int) ^ k else 0) ≤
          sumFinInt (k + 1) (fun i : Fin (k + 1) => cardInt (Shell G S i.val) * (q : Int) ^ (k - i.val)) := by
        apply SumFinInt.le; intro i
        by_cases hi : i = z0
        · subst hi; simp [z0]
        · simp only [hi, ite_false]
          exact Int.mul_nonneg (cardInt_nonneg _) (Int.le_of_lt (hpow_q_pos (k - i.val)))
      rwa [SumFinInt.single z0 _] at hle
    have hmul_pos : 0 < cardInt (Shell G S 0) * (q : Int) ^ k := Int.mul_pos (by omega) hpow_pos
    dsimp only [q] at h0_le hmul_pos
    omega
  have ⟨hga, hgb⟩ := hnorm_ball_pos S1 u1 (by simp [S1, edgeSeed])
  have ⟨hha, hhb⟩ := hnorm_ball_pos S2 v1 (by simp [S2, edgeSeed])
  have hf_norm_pos : 0 < (normSqQuad f).a ∧ 0 ≤ (normSqQuad f).b := by
    rw [hf_norm]
    dsimp only [g, h]
    constructor
    · rw [QuadExt.add_a, QuadExt.mul_a (α * α), QuadExt.mul_a (β * β), hgb, hhb]
      simp only [Int.mul_zero, Int.add_zero]
      exact Int.add_pos (Int.mul_pos hα2a hga) (Int.mul_pos hβ2a hha)
    · rw [QuadExt.add_b, QuadExt.mul_b (α * α), QuadExt.mul_b (β * β), hgb, hhb]
      simp only [Int.mul_zero, Int.zero_add]
      exact Int.add_nonneg (Int.mul_nonneg hα2b (by omega : (0 : Int) ≤ (normSqQuad (nilliBallVec G S1 k)).a))
                           (Int.mul_nonneg hβ2b (by omega : (0 : Int) ≤ (normSqQuad (nilliBallVec G S2 k)).a))
  -- 5. Combine the two single-ball Nilli inequalities!
  have hb1 := nilliBall_quadForm_ge G hd he1 k
  have hb2 := nilliBall_quadForm_ge G hd he2 k
  have hm1 := QuadExt.mul_le_mul_of_nonneg_left hq hb1 (QuadExt.sq_nonneg α)
  have hm2 := QuadExt.mul_le_mul_of_nonneg_left hq hb2 (QuadExt.sq_nonneg β)
  have hsum := QuadExt.add_le_add hq hm1 hm2
  have hl_rearr :
      (α * α) * ((QuadExt.ofInt (2 * (k : Int)) * QuadExt.sqrtQ + 1) * normSqQuad g) +
      (β * β) * ((QuadExt.ofInt (2 * (k : Int)) * QuadExt.sqrtQ + 1) * normSqQuad h) =
      (QuadExt.ofInt (2 * (k : Int)) * QuadExt.sqrtQ + 1) * normSqQuad f := by
    rw [hf_norm, QuadExt.left_distrib]
    congr 1
    · rw [← QuadExt.mul_assoc, QuadExt.mul_comm (α * α) _, QuadExt.mul_assoc]
    · rw [← QuadExt.mul_assoc, QuadExt.mul_comm (β * β) _, QuadExt.mul_assoc]
  have hr_rearr :
      (α * α) * (QuadExt.ofNat (k + 1) * quadFormQuad G g g) +
      (β * β) * (QuadExt.ofNat (k + 1) * quadFormQuad G h h) =
      QuadExt.ofNat (k + 1) * quadFormQuad G f f := by
    rw [hf_quad, QuadExt.left_distrib]
    congr 1
    · rw [← QuadExt.mul_assoc, QuadExt.mul_comm (α * α) _, QuadExt.mul_assoc]
    · rw [← QuadExt.mul_assoc, QuadExt.mul_comm (β * β) _, QuadExt.mul_assoc]
  rw [hl_rearr, hr_rearr] at hsum
  exact ⟨f, hf_zm, hf_norm_pos.1, hf_norm_pos.2, hsum⟩

/-- Helper: every vertex in a `d`-regular graph with `d ≥ 1` has a neighbor. -/
private theorem exists_neighbor_of_pos_deg (G : RegGraph n d) (hd : 1 ≤ d) (u : Fin n) :
    ∃ v : Fin n, G.adj u v = true := by
  by_cases hex : existsFin n (fun v => G.adj u v) = true
  · exact existsFin_eq_true.1 hex
  · exfalso
    have hf : existsFin n (fun v => G.adj u v) = false := by cases h : existsFin n (fun v => G.adj u v); rfl; exact False.elim (hex h)
    have hall := existsFin_eq_false.1 hf
    have hreg := G.regular u
    have hz : sumFinInt n (fun v => if G.adj u v then (1 : Int) else 0) = 0 := by
      have h1 : sumFinInt n (fun v => if G.adj u v then (1 : Int) else 0) = sumFinInt n (fun _ => (0 : Int)) :=
        SumFinInt.ext (fun v => by simp [hall v])
      rw [h1, SumFinInt.zero]
    omega

/-- **THEOREM 3 (Diameter / Vertex-Distance `2k + 4` Corollary):**
For ALL `d ≥ 3`, ALL `k ≥ 0`, and EVERY `d`-regular graph `G` with two vertices `u, v`
at distance `≥ 2k + 4` (`Ball {u} (2k + 3) v = false`), constructs `f ⊥ 1` with
`(2k √(d - 1) + 1) · ‖f‖² ≤ (k + 1) · ⟨f, A f⟩`. -/
theorem nilli_alon_boppana_diameter_barrier (G : RegGraph n d) (hd : 3 ≤ d) (k : Nat)
    {u v : Fin n} (hdist : Ball G (fun x => decide (x = u)) (2 * k + 3) v = false) :
    ∃ f : Fin n → QuadExt (d - 1),
      sumFinQuad n f = 0 ∧
      0 < (normSqQuad f).a ∧ 0 ≤ (normSqQuad f).b ∧
      (QuadExt.ofInt (2 * (k : Int)) * QuadExt.sqrtQ + 1) * normSqQuad f ≤e
      QuadExt.ofNat (k + 1) * quadFormQuad G f f := by
  obtain ⟨u', hu'⟩ := exists_neighbor_of_pos_deg G (by omega) u
  obtain ⟨v', hv'⟩ := exists_neighbor_of_pos_deg G (by omega) v
  -- Show `Ball {u, u'} (2k + 1)` is disjoint from `{v, v'}`!
  have hsub_u : ∀ r x, Ball G (edgeSeed u u') r x = true → Ball G (fun z => decide (z = u)) (r + 1) x = true := by
    intro r
    induction r with
    | zero =>
      intro x hx
      simp only [Ball, edgeSeed, Bool.or_eq_true, decide_eq_true_eq] at hx
      cases hx with
      | inl h1 => subst h1; exact ball_mono G _ (by simp [Ball])
      | inr h2 => subst h2; exact ball_step G _ (by simp [Ball]) hu'
    | succ m ih =>
      intro x hx
      simp only [Ball, Bool.or_eq_true] at hx
      cases hx with
      | inl hm => exact ball_mono G _ (ih x hm)
      | inr hex =>
        obtain ⟨y, hy⟩ := existsFin_eq_true.1 hex
        simp only [Bool.and_eq_true] at hy
        exact ball_step G _ (ih y hy.1) hy.2
  have hdisj : ∀ x, Ball G (edgeSeed u u') (2 * k + 1) x = true → edgeSeed v v' x = false := by
    intro x hx
    have hbu := hsub_u (2 * k + 1) x hx
    cases hvx : edgeSeed v v' x
    · rfl
    · exfalso
      simp only [edgeSeed, Bool.or_eq_true, decide_eq_true_eq] at hvx
      cases hvx with
      | inl h1 =>
        subst h1
        have hm := ball_mono G (fun z => decide (z = u)) hbu
        rw [hdist] at hm; cases hm
      | inr h2 =>
        subst h2
        have hm := ball_step G (fun z => decide (z = u)) hbu (by rw [G.symm]; exact hv')
        rw [hdist] at hm; cases hm
  exact nilli_alon_boppana_edge_barrier G hd k hu' hv' hdisj

/-- **THEOREM 3 (Vertex-Distance `2k + 2` Corollary for `k ≥ 1`):**
For ALL `d ≥ 3`, ALL `k ≥ 1`, and EVERY `d`-regular graph `G` with two vertices `u, v`
at distance `≥ 2k + 2` (`Ball {u} (2k + 1) v = false`), constructs `f ⊥ 1` with
`(2(k - 1) √(d - 1) + 1) · ‖f‖² ≤ k · ⟨f, A f⟩`
(equivalently `⟨f, A f⟩ / ‖f‖² ≥ 2√(d - 1) - (2√(d - 1) - 1) / k`, sharp on `Q₄`!). -/
theorem nilli_alon_boppana_vertex_barrier (G : RegGraph n d) (hd : 3 ≤ d) {k : Nat} (hk : 1 ≤ k)
    {u v : Fin n} (hdist : Ball G (fun x => decide (x = u)) (2 * k + 1) v = false) :
    ∃ f : Fin n → QuadExt (d - 1),
      sumFinQuad n f = 0 ∧
      0 < (normSqQuad f).a ∧ 0 ≤ (normSqQuad f).b ∧
      (QuadExt.ofInt (2 * ((k - 1 : Nat) : Int)) * QuadExt.sqrtQ + 1) * normSqQuad f ≤e
      QuadExt.ofNat k * quadFormQuad G f f := by
  have heq1 : 2 * (k - 1) + 3 = 2 * k + 1 := by omega
  have heq2 : (k - 1) + 1 = k := by omega
  rw [← heq1] at hdist
  have hres := nilli_alon_boppana_diameter_barrier G hd (k - 1) hdist
  rwa [heq2] at hres

/-! ### Constructive Quadratic Extension Spectral Transfer & Pure-Rational Alon–Boppana Barrier -/

/-- Constructive Quadratic Extension Spectral Transfer Theorem:
If `G` satisfies the pure rational bound `∀ h ⊥ 1, ⟨h, A h⟩ ≤ lam · ‖h‖²` (`lam = p / s`),
then for EVERY `f : Fin n → QuadExt q` with `Σ f = 0`:
`s · ⟨f, A f⟩ ≤ p · ‖f‖²` in `QuadExt q`! -/
theorem quadExt_upper_spectral_transfer (G : RegGraph n d) (q : Nat) {lam : Q}
    (hup : HasUpperSpectralBound G lam) (f : Fin n → QuadExt q) (hf_zm : sumFinQuad n f = 0) :
    QuadExt.ofInt lam.denI * quadFormQuad G f f ≤e QuadExt.ofInt lam.num * normSqQuad f := by
  let p : Fin n → Int := fun u => (f u).a
  let w : Fin n → Int := fun u => (f u).b
  have hp_zm : sumFinInt n p = 0 := by
    have h1 := congrArg QuadExt.a hf_zm
    rwa [SumFinQuad.fst_eq] at h1
  have hw_zm : sumFinInt n w = 0 := by
    have h1 := congrArg QuadExt.b hf_zm
    rwa [SumFinQuad.snd_eq] at h1
  -- Define integer quadratic form coefficients `a0, b0, c0`:
  let a0 : Int := lam.num * sumFinInt n (fun u => p u * p u) -
      lam.denI * sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then p u * p v else 0))
  let b0 : Int := lam.num * sumFinInt n (fun u => p u * w u) -
      lam.denI * sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then p u * w v else 0))
  let c0 : Int := lam.num * sumFinInt n (fun u => w u * w u) -
      lam.denI * sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then w u * w v else 0))
  -- Exact identity: `lam.num * ‖f‖² - lam.denI * ⟨f, Af⟩ = ⟨a0 + q * c0, 2 * b0⟩`!
  have hid : QuadExt.ofInt lam.num * normSqQuad f - QuadExt.ofInt lam.denI * quadFormQuad G f f =
      ⟨a0 + (q : Int) * c0, 2 * b0⟩ := by
    have hnorm_a : (normSqQuad f).a =
        sumFinInt n (fun u => p u * p u) + (q : Int) * sumFinInt n (fun u => w u * w u) := by
      unfold normSqQuad innerQuad
      rw [SumFinQuad.fst_eq]
      simp only [QuadExt.mul_a]
      rw [SumFinInt.add, SumFinInt.mul_left]
    have hnorm_b : (normSqQuad f).b = 2 * sumFinInt n (fun u => p u * w u) := by
      unfold normSqQuad innerQuad
      rw [SumFinQuad.snd_eq]
      simp only [QuadExt.mul_b]
      have h2 : sumFinInt n (fun u => p u * w u + w u * p u) = sumFinInt n (fun u => 2 * (p u * w u)) :=
        SumFinInt.ext (fun u => by rw [Int.mul_comm (w u) (p u)]; omega)
      rw [h2, SumFinInt.mul_left]
    have hq_a : (quadFormQuad G f f).a =
        sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then p u * p v else 0)) +
        (q : Int) * sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then w u * w v else 0)) := by
      unfold quadFormQuad
      rw [SumFinQuad.fst_eq]
      have h1 : sumFinInt n (fun u => (sumFinQuad n (fun v => if G.adj u v then f u * f v else 0)).a) =
          sumFinInt n (fun u =>
            sumFinInt n (fun v => if G.adj u v then p u * p v else 0) +
            (q : Int) * sumFinInt n (fun v => if G.adj u v then w u * w v else 0)) := by
        apply SumFinInt.ext; intro u
        rw [SumFinQuad.fst_eq, ← SumFinInt.mul_left, ← SumFinInt.add]
        apply SumFinInt.ext; intro v
        cases G.adj u v
        · simp [QuadExt.zero_a]
        · simp only [ite_true, QuadExt.mul_a]; rfl
      rw [h1, SumFinInt.add, SumFinInt.mul_left]
    have hq_b : (quadFormQuad G f f).b =
        2 * sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then p u * w v else 0)) := by
      unfold quadFormQuad
      rw [SumFinQuad.snd_eq]
      have h1 : sumFinInt n (fun u => (sumFinQuad n (fun v => if G.adj u v then f u * f v else 0)).b) =
          sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then p u * w v else 0)) +
          sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then w u * p v else 0)) := by
        rw [← SumFinInt.add]
        apply SumFinInt.ext; intro u
        rw [SumFinQuad.snd_eq, ← SumFinInt.add]
        apply SumFinInt.ext; intro v
        cases G.adj u v
        · simp [QuadExt.zero_b]
        · simp only [ite_true, QuadExt.mul_b]; rfl
      have hsym : sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then w u * p v else 0)) =
          sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then p u * w v else 0)) := by
        rw [SumFinInt.comm]
        apply SumFinInt.ext; intro v; apply SumFinInt.ext; intro u
        rw [G.symm u v]
        cases G.adj v u
        · rfl
        · exact Int.mul_comm (w u) (p v)
      rw [h1, hsym]; omega
    apply QuadExt.ext
    · simp only [QuadExt.sub_a, QuadExt.mul_a, QuadExt.ofInt_a, QuadExt.ofInt_b, Int.zero_mul]
      rw [hnorm_a, hq_a]
      dsimp only [a0, c0]
      rw [Int.mul_add, Int.mul_add, Int.mul_sub]
      have e1 : lam.num * ((q : Int) * sumFinInt n fun u => w u * w u) =
          (q : Int) * (lam.num * sumFinInt n fun u => w u * w u) := by ac_rfl
      have e2 : lam.denI * ((q : Int) * sumFinInt n fun u => sumFinInt n fun v => if G.adj u v = true then w u * w v else 0) =
          (q : Int) * (lam.denI * sumFinInt n fun u => sumFinInt n fun v => if G.adj u v = true then w u * w v else 0) := by ac_rfl
      rw [e1, e2]; omega
    · simp only [QuadExt.sub_b, QuadExt.mul_b, QuadExt.ofInt_a, QuadExt.ofInt_b, Int.zero_mul, Int.add_zero]
      rw [hnorm_b, hq_b]
      dsimp only [b0]
      rw [Int.mul_sub]
      have e1 : lam.num * (2 * sumFinInt n fun u => p u * w u) = 2 * (lam.num * sumFinInt n fun u => p u * w u) := by ac_rfl
      have e2 : lam.denI * (2 * sumFinInt n fun u => sumFinInt n fun v => if G.adj u v = true then p u * w v else 0) =
          2 * (lam.denI * sumFinInt n fun u => sumFinInt n fun v => if G.adj u v = true then p u * w v else 0) := by ac_rfl
      rw [e1, e2]
  -- Verify the rational quadratic form `a0 + 2 b0 t + c0 t² ≥ 0` for EVERY `t : Q`!
  have hquad : ∀ t : Q, (0 : Q) ≤q Q.ofInt a0 + (Q.ofInt 2) * Q.ofInt b0 * t + Q.ofInt c0 * (t * t) := by
    intro t
    let ht : Fin n → Q := fun u => Q.ofInt (p u) + t * Q.ofInt (w u)
    have ht_zm : ZeroMean ht := by
      unfold ZeroMean
      have hpQ : sumFinQ n (fun u => Q.ofInt (p u)) ≈ 0 :=
        Q.eq_trans (Q.eq_symm (SumFinQ.ofInt_sum p)) (by rw [hp_zm]; exact Q.eq_refl 0)
      have hwQ : sumFinQ n (fun u => Q.ofInt (w u)) ≈ 0 :=
        Q.eq_trans (Q.eq_symm (SumFinQ.ofInt_sum w)) (by rw [hw_zm]; exact Q.eq_refl 0)
      calc sumFinQ n ht
          ≈ sumFinQ n (fun u => Q.ofInt (p u)) + sumFinQ n (fun u => t * Q.ofInt (w u)) := SumFinQ.add _ _
        _ ≈ (0 : Q) + t * sumFinQ n (fun u => Q.ofInt (w u)) := Q.add_congr hpQ (SumFinQ.mul_left t _)
        _ ≈ (0 : Q) + t * 0 := Q.add_congr (Q.eq_refl _) (Q.mul_congr (Q.eq_refl t) hwQ)
        _ ≈ (0 : Q) + 0 := Q.add_congr (Q.eq_refl _) (Q.mul_zero t)
        _ ≈ (0 : Q) := Q.add_zero 0
    have hbound := hup ht ht_zm
    have hden_pos : (0 : Q) <q Q.ofInt lam.denI := by rw [Q.pos_iff]; simp only [Q.ofInt_num]; exact lam.denI_pos
    have hlam_eq : Q.ofInt lam.denI * lam ≈ Q.ofInt lam.num := by
      unfold Q.eq; simp only [Q.mul_num, Q.mul_denI, Q.ofInt_num, Q.ofInt_denI, Int.one_mul, Int.mul_one]
      exact Int.mul_comm _ _
    have hscaled : (0 : Q) ≤q Q.ofInt lam.num * normSqQ ht - Q.ofInt lam.denI * quadFormQ G ht ht := by
      have h1 := Q.mul_le_mul_of_nonneg_left hbound (Q.le_of_lt hden_pos)
      have hr : Q.ofInt lam.denI * (lam * normSqQ ht) ≈ Q.ofInt lam.num * normSqQ ht :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _)) (Q.mul_congr hlam_eq (Q.eq_refl _))
      exact Q.sub_nonneg_of_le (Q.le_congr (Q.eq_refl _) hr h1)
    -- Expand `Q.ofInt lam.num * normSqQ ht - Q.ofInt lam.denI * quadFormQ G ht ht` as `a0 + 2 b0 t + c0 t²`!
    let pQ : Fin n → Q := fun u => Q.ofInt (p u)
    let wQ : Fin n → Q := fun u => Q.ofInt (w u)
    have hnorm_ht : normSqQ ht ≈ innerQ pQ pQ + (Q.ofInt 2) * innerQ pQ wQ * t + innerQ wQ wQ * (t * t) := by
      have h1 := innerQ_add_left pQ (fun u => t * wQ u) ht
      have h2 := Q.add_congr (innerQ_add_right pQ pQ (fun u => t * wQ u))
                             (innerQ_add_right (fun u => t * wQ u) pQ (fun u => t * wQ u))
      have tpw : innerQ pQ (fun u => t * wQ u) ≈ innerQ pQ wQ * t :=
        Q.eq_trans (innerQ_smul_right pQ t wQ) (Q.mul_comm t _)
      have twp : innerQ (fun u => t * wQ u) pQ ≈ innerQ pQ wQ * t :=
        Q.eq_trans (innerQ_comm _ pQ) tpw
      have tww : innerQ (fun u => t * wQ u) (fun u => t * wQ u) ≈ innerQ wQ wQ * (t * t) :=
        Q.eq_trans (innerQ_smul_left t wQ _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl t) (innerQ_smul_right wQ t wQ))
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc t t _)) (Q.mul_comm (t * t) _)))
      have h3 := Q.add_congr (Q.add_congr (Q.eq_refl (innerQ pQ pQ)) tpw) (Q.add_congr twp tww)
      have h4 : (innerQ pQ pQ + innerQ pQ wQ * t) + (innerQ pQ wQ * t + innerQ wQ wQ * (t * t)) ≈
          (innerQ pQ pQ + (Q.ofInt 2) * innerQ pQ wQ * t) + innerQ wQ wQ * (t * t) :=
        Q.eq_trans (Q.add_assoc _ _ _)
          (Q.eq_trans (Q.add_congr (Q.eq_refl _)
            (Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _))
              (Q.add_congr (Q.eq_trans (Q.eq_symm (Q.two_mul _)) (Q.eq_symm (Q.mul_assoc (Q.ofInt 2) _ t))) (Q.eq_refl _))))
            (Q.eq_symm (Q.add_assoc _ _ _)))
      exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans h3 h4))
    have hquad_ht : quadFormQ G ht ht ≈
        quadFormQ G pQ pQ + (Q.ofInt 2) * quadFormQ G pQ wQ * t + quadFormQ G wQ wQ * (t * t) := by
      have h1 := quadFormQ_add_left G pQ (fun u => t * wQ u) ht
      have h2 := Q.add_congr (quadFormQ_add_right G pQ pQ (fun u => t * wQ u))
                             (quadFormQ_add_right G (fun u => t * wQ u) pQ (fun u => t * wQ u))
      have tpw : quadFormQ G pQ (fun u => t * wQ u) ≈ quadFormQ G pQ wQ * t :=
        Q.eq_trans (quadFormQ_smul_right G pQ t wQ) (Q.mul_comm t _)
      have twp : quadFormQ G (fun u => t * wQ u) pQ ≈ quadFormQ G pQ wQ * t :=
        Q.eq_trans (quadFormQ_symm G _ pQ) tpw
      have tww : quadFormQ G (fun u => t * wQ u) (fun u => t * wQ u) ≈ quadFormQ G wQ wQ * (t * t) :=
        Q.eq_trans (quadFormQ_smul_left G t wQ _)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl t) (quadFormQ_smul_right G wQ t wQ))
            (Q.eq_trans (Q.eq_symm (Q.mul_assoc t t _)) (Q.mul_comm (t * t) _)))
      have h3 := Q.add_congr (Q.add_congr (Q.eq_refl (quadFormQ G pQ pQ)) tpw) (Q.add_congr twp tww)
      have h4 : (quadFormQ G pQ pQ + quadFormQ G pQ wQ * t) + (quadFormQ G pQ wQ * t + quadFormQ G wQ wQ * (t * t)) ≈
          (quadFormQ G pQ pQ + (Q.ofInt 2) * quadFormQ G pQ wQ * t) + quadFormQ G wQ wQ * (t * t) :=
        Q.eq_trans (Q.add_assoc _ _ _)
          (Q.eq_trans (Q.add_congr (Q.eq_refl _)
            (Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _))
              (Q.add_congr (Q.eq_trans (Q.eq_symm (Q.two_mul _)) (Q.eq_symm (Q.mul_assoc (Q.ofInt 2) _ t))) (Q.eq_refl _))))
            (Q.eq_symm (Q.add_assoc _ _ _)))
      exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans h3 h4))
    -- Bridge `innerQ`/`quadFormQ` on `pQ, wQ` to `Q.ofInt` of integer sums
    have hinner_int : ∀ x y : Fin n → Int,
        innerQ (fun u => Q.ofInt (x u)) (fun u => Q.ofInt (y u)) ≈ Q.ofInt (sumFinInt n (fun u => x u * y u)) := fun x y =>
      Q.eq_trans (SumFinQ.congr (fun u => Q.eq_symm (Q.ofInt_mul (x u) (y u)))) (Q.eq_symm (SumFinQ.ofInt_sum _))
    have hquad_int : ∀ x y : Fin n → Int,
        quadFormQ G (fun u => Q.ofInt (x u)) (fun u => Q.ofInt (y u)) ≈
        Q.ofInt (sumFinInt n (fun u => sumFinInt n (fun v => if G.adj u v then x u * y v else 0))) := fun x y =>
      Q.eq_trans (quadFormQ_eq_double_sum G _ _)
        (Q.eq_trans (SumFinQ.congr (fun u =>
          Q.eq_trans (SumFinQ.congr (fun v => by
            cases G.adj u v
            · exact Q.eq_refl 0
            · exact Q.eq_symm (Q.ofInt_mul (x u) (y v))))
          (Q.eq_symm (SumFinQ.ofInt_sum _))))
          (Q.eq_symm (SumFinQ.ofInt_sum _)))
    have ha0_eq : Q.ofInt lam.num * innerQ pQ pQ - Q.ofInt lam.denI * quadFormQ G pQ pQ ≈ Q.ofInt a0 :=
      Q.eq_trans (Q.sub_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (hinner_int p p)) (Q.eq_symm (Q.ofInt_mul _ _)))
                              (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (hquad_int p p)) (Q.eq_symm (Q.ofInt_mul _ _))))
        (Q.eq_symm (Q.ofInt_sub _ _))
    have hb0_eq : Q.ofInt lam.num * innerQ pQ wQ - Q.ofInt lam.denI * quadFormQ G pQ wQ ≈ Q.ofInt b0 :=
      Q.eq_trans (Q.sub_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (hinner_int p w)) (Q.eq_symm (Q.ofInt_mul _ _)))
                              (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (hquad_int p w)) (Q.eq_symm (Q.ofInt_mul _ _))))
        (Q.eq_symm (Q.ofInt_sub _ _))
    have hc0_eq : Q.ofInt lam.num * innerQ wQ wQ - Q.ofInt lam.denI * quadFormQ G wQ wQ ≈ Q.ofInt c0 :=
      Q.eq_trans (Q.sub_congr (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (hinner_int w w)) (Q.eq_symm (Q.ofInt_mul _ _)))
                              (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (hquad_int w w)) (Q.eq_symm (Q.ofInt_mul _ _))))
        (Q.eq_symm (Q.ofInt_sub _ _))
    have hfull : Q.ofInt lam.num * normSqQ ht - Q.ofInt lam.denI * quadFormQ G ht ht ≈
        Q.ofInt a0 + (Q.ofInt 2) * Q.ofInt b0 * t + Q.ofInt c0 * (t * t) := by
      let L := Q.ofInt lam.num
      let D := Q.ofInt lam.denI
      have hL := Q.eq_trans (Q.mul_congr (Q.eq_refl L) hnorm_ht)
        (Q.eq_trans (Q.left_distrib L _ _) (Q.add_congr (Q.left_distrib L _ _) (Q.eq_refl _)))
      have hD := Q.eq_trans (Q.mul_congr (Q.eq_refl D) hquad_ht)
        (Q.eq_trans (Q.left_distrib D _ _) (Q.add_congr (Q.left_distrib D _ _) (Q.eq_refl _)))
      -- `(X1 + X2 + X3) - (Y1 + Y2 + Y3) ≈ (X1 - Y1) + (X2 - Y2) + (X3 - Y3)`
      have hsub3 : ∀ x1 x2 x3 y1 y2 y3 : Q,
          ((x1 + x2) + x3) - ((y1 + y2) + y3) ≈ ((x1 - y1) + (x2 - y2)) + (x3 - y3) := by
        intro x1 x2 x3 y1 y2 y3
        calc ((x1 + x2) + x3) + (-((y1 + y2) + y3))
            ≈ ((x1 + x2) + x3) + ((-(y1 + y2)) + (-y3)) := Q.add_congr (Q.eq_refl _) (Q.neg_add _ _)
          _ ≈ ((x1 + x2) + (-(y1 + y2))) + (x3 + (-y3)) := Q.add_add_add_comm _ _ _ _
          _ ≈ ((x1 + x2) + ((-y1) + (-y2))) + (x3 - y3) := Q.add_congr (Q.add_congr (Q.eq_refl _) (Q.neg_add _ _)) (Q.eq_refl _)
          _ ≈ ((x1 - y1) + (x2 - y2)) + (x3 - y3) := Q.add_congr (Q.add_add_add_comm _ _ _ _) (Q.eq_refl _)
      have h2t : L * ((Q.ofInt 2) * innerQ pQ wQ * t) - D * ((Q.ofInt 2) * quadFormQ G pQ wQ * t) ≈
          (Q.ofInt 2) * Q.ofInt b0 * t := by
        have p1 : L * ((Q.ofInt 2) * innerQ pQ wQ * t) ≈ (Q.ofInt 2) * (L * innerQ pQ wQ) * t := by
          calc L * ((Q.ofInt 2) * innerQ pQ wQ * t)
              ≈ (L * ((Q.ofInt 2) * innerQ pQ wQ)) * t := Q.eq_symm (Q.mul_assoc _ _ _)
            _ ≈ ((Q.ofInt 2) * (L * innerQ pQ wQ)) * t :=
                Q.mul_congr (Q.eq_trans (Q.eq_symm (Q.mul_assoc L (Q.ofInt 2) _))
                  (Q.eq_trans (Q.mul_congr (Q.mul_comm L (Q.ofInt 2)) (Q.eq_refl _)) (Q.mul_assoc (Q.ofInt 2) L _))) (Q.eq_refl _)
        have p2 : D * ((Q.ofInt 2) * quadFormQ G pQ wQ * t) ≈ (Q.ofInt 2) * (D * quadFormQ G pQ wQ) * t := by
          calc D * ((Q.ofInt 2) * quadFormQ G pQ wQ * t)
              ≈ (D * ((Q.ofInt 2) * quadFormQ G pQ wQ)) * t := Q.eq_symm (Q.mul_assoc _ _ _)
            _ ≈ ((Q.ofInt 2) * (D * quadFormQ G pQ wQ)) * t :=
                Q.mul_congr (Q.eq_trans (Q.eq_symm (Q.mul_assoc D (Q.ofInt 2) _))
                  (Q.eq_trans (Q.mul_congr (Q.mul_comm D (Q.ofInt 2)) (Q.eq_refl _)) (Q.mul_assoc (Q.ofInt 2) D _))) (Q.eq_refl _)
        exact Q.eq_trans (Q.sub_congr p1 p2)
          (Q.eq_trans (Q.eq_symm (Q.right_distrib_sub _ _ t))
            (Q.mul_congr (Q.eq_trans (Q.eq_symm (Q.left_distrib_sub (Q.ofInt 2) _ _))
              (Q.mul_congr (Q.eq_refl _) hb0_eq)) (Q.eq_refl t)))
      have h3t : L * (innerQ wQ wQ * (t * t)) - D * (quadFormQ G wQ wQ * (t * t)) ≈ Q.ofInt c0 * (t * t) :=
        Q.eq_trans (Q.sub_congr (Q.eq_symm (Q.mul_assoc L _ (t * t))) (Q.eq_symm (Q.mul_assoc D _ (t * t))))
          (Q.eq_trans (Q.eq_symm (Q.right_distrib_sub _ _ (t * t))) (Q.mul_congr hc0_eq (Q.eq_refl _)))
      exact Q.eq_trans (Q.sub_congr hL hD) (Q.eq_trans (hsub3 _ _ _ _ _ _) (Q.add_congr (Q.add_congr ha0_eq h2t) h3t))
    exact Q.le_congr (Q.eq_refl 0) hfull hscaled
  unfold QuadExt.le
  rw [hid]
  exact QuadExt.nonneg_of_rat_quadratic hquad

/-- **THEOREM 3 (Pure-Rational Alon–Boppana Spectral Barrier Corollary):**
For ALL `d ≥ 3`, ALL `k ≥ 0`, EVERY `d`-regular graph `G` with two edges at distance `≥ 2k + 2`,
and EVERY pure rational upper spectral bound `λ ∈ Q` on `1^⊥`:
1. `1 ≤ (k + 1) · λ`, AND
2. `4 k² (d - 1) ≤ ((k + 1) · λ - 1)²`
(100% pure rational form, ZERO square roots, equivalent to `λ ≥ 2√(d - 1) - (2√(d - 1) - 1)/(k + 1)`!). -/
theorem nilli_alon_boppana_rational_barrier (G : RegGraph n d) (hd : 3 ≤ d) (k : Nat)
    {u1 u2 v1 v2 : Fin n} (he1 : G.adj u1 u2 = true) (he2 : G.adj v1 v2 = true)
    (hdist : ∀ x, Ball G (edgeSeed u1 u2) (2 * k + 1) x = true → edgeSeed v1 v2 x = false)
    {lam : Q} (hup : HasUpperSpectralBound G lam) :
    (1 : Q) ≤q Q.ofNat (k + 1) * lam ∧
    Q.ofInt (4 * (k : Int) * (k : Int) * ((d - 1 : Nat) : Int)) ≤q
    (Q.ofNat (k + 1) * lam - 1) * (Q.ofNat (k + 1) * lam - 1) := by
  let q : Nat := d - 1
  have hq : 0 < q := by omega
  obtain ⟨f, hf_zm, hfa, hfb, hnilli⟩ := nilli_alon_boppana_edge_barrier G hd k he1 he2 hdist
  have htrans := quadExt_upper_spectral_transfer G q hup f hf_zm
  -- Chain: `lam.denI * (2k√q + 1) * ‖f‖² ≤ lam.denI * (k + 1) * ⟨f, Af⟩ ≤ (k + 1) * lam.num * ‖f‖²`!
  have hden_nn : QuadExt.nonneg (QuadExt.ofInt (q := q) lam.denI) :=
    QuadExt.nonneg_ofInt lam.denI_nonneg
  have h1 := QuadExt.mul_le_mul_of_nonneg_left hq hnilli hden_nn
  have h2 := QuadExt.mul_le_mul_of_nonneg_left hq htrans (QuadExt.nonneg_ofNat (k + 1))
  have hmid : QuadExt.ofInt lam.denI * (QuadExt.ofNat (k + 1) * quadFormQuad G f f) =
      QuadExt.ofNat (k + 1) * (QuadExt.ofInt lam.denI * quadFormQuad G f f) := by
    rw [← QuadExt.mul_assoc, QuadExt.mul_comm (QuadExt.ofInt lam.denI) _, QuadExt.mul_assoc]
  have hchain := QuadExt.le_trans hq h1 (by rw [hmid]; exact h2)
  -- Factor `normSqQuad f` (which has `a > 0, b ≥ 0`) on the left and cancel via `le_of_mul_le_mul_strict_pos`!
  have hfactor :
      normSqQuad f * (QuadExt.ofInt lam.denI * (QuadExt.ofInt (2 * (k : Int)) * QuadExt.sqrtQ + 1)) ≤e
      normSqQuad f * (QuadExt.ofNat (k + 1) * QuadExt.ofInt lam.num) := by
    have hl : normSqQuad f * (QuadExt.ofInt lam.denI * (QuadExt.ofInt (2 * (k : Int)) * QuadExt.sqrtQ + 1)) =
        QuadExt.ofInt lam.denI * ((QuadExt.ofInt (2 * (k : Int)) * QuadExt.sqrtQ + 1) * normSqQuad f) := by
      rw [QuadExt.mul_comm (normSqQuad f) _, QuadExt.mul_assoc]
    have hr : normSqQuad f * (QuadExt.ofNat (k + 1) * QuadExt.ofInt lam.num) =
        QuadExt.ofNat (k + 1) * (QuadExt.ofInt lam.num * normSqQuad f) := by
      rw [QuadExt.mul_comm (normSqQuad f) _, QuadExt.mul_assoc]
    rw [hl, hr]; exact hchain
  have hscalar := QuadExt.le_of_mul_le_mul_strict_pos hq hfa hfb hfactor
  -- Unpack `QuadExt.nonneg` of `⟨(k + 1) * lam.num - lam.denI, -(2 * k * lam.denI)⟩`!
  have hdiff_eq : QuadExt.ofNat (q := q) (k + 1) * QuadExt.ofInt lam.num -
      QuadExt.ofInt lam.denI * (QuadExt.ofInt (2 * (k : Int)) * QuadExt.sqrtQ + 1) =
      ⟨((k + 1 : Nat) : Int) * lam.num - lam.denI, -(2 * (k : Int) * lam.denI)⟩ := by
    apply QuadExt.ext <;>
      simp only [QuadExt.sub_a, QuadExt.sub_b, QuadExt.add_a, QuadExt.add_b,
                 QuadExt.mul_a, QuadExt.mul_b, QuadExt.ofNat_a, QuadExt.ofNat_b,
                 QuadExt.ofInt_a, QuadExt.ofInt_b, QuadExt.sqrtQ_a, QuadExt.sqrtQ_b,
                 QuadExt.one_a, QuadExt.one_b, Int.mul_zero, Int.zero_mul,
                 Int.add_zero, Int.zero_add, Int.mul_one]
    have hcomm : lam.denI * (2 * (k : Int)) = 2 * (k : Int) * lam.denI := by ac_rfl
    rw [hcomm]; omega
  unfold QuadExt.le at hscalar
  rw [hdiff_eq] at hscalar
  have hden_pos := lam.denI_pos
  have h2k_nn : (0 : Int) ≤ 2 * (k : Int) * lam.denI := Int.mul_nonneg (by omega) (by omega)
  -- Since the `b`-coordinate is `-(2 * k * lam.denI) ≤ 0`, `nonneg` FORCES `a ≥ 0` AND `q * b² ≤ a²`!
  have ha_ge : 0 ≤ ((k + 1 : Nat) : Int) * lam.num - lam.denI := by
    rcases hscalar with ⟨ha, _⟩ | ⟨ha_neg, hb_nn, hsq_le⟩
    · exact ha
    · dsimp only at ha_neg hb_nn hsq_le
      have hzero : -(2 * (k : Int) * lam.denI) = 0 := by omega
      rw [hzero] at hsq_le; simp only [Int.mul_zero] at hsq_le
      have hpos := Q.int_sq_pos_of_ne_zero (by omega : ((k + 1 : Nat) : Int) * lam.num - lam.denI ≠ 0)
      omega
  have hsq_ge : (q : Int) * ((2 * (k : Int) * lam.denI) * (2 * (k : Int) * lam.denI)) ≤
      (((k + 1 : Nat) : Int) * lam.num - lam.denI) * (((k + 1 : Nat) : Int) * lam.num - lam.denI) := by
    rcases hscalar with ⟨_, hb | hsq⟩ | ⟨ha_neg, _, _⟩
    · dsimp only at hb
      have hzero : 2 * (k : Int) * lam.denI = 0 := by omega
      rw [hzero]; simp only [Int.mul_zero]; exact Q.int_sq_nonneg _
    · dsimp only at hsq
      have hneg : (-(2 * (k : Int) * lam.denI)) * (-(2 * (k : Int) * lam.denI)) =
          (2 * (k : Int) * lam.denI) * (2 * (k : Int) * lam.denI) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rwa [hneg] at hsq
    · dsimp only at ha_neg; omega
  constructor
  · unfold Q.le
    simp only [Q.one_num, Q.one_denI, Q.mul_num, Q.mul_denI, Q.ofNat_num, Q.ofNat_denI, Int.one_mul, Int.mul_one]
    omega
  · unfold Q.le
    simp only [Q.mul_num, Q.mul_denI, Q.sub_num, Q.sub_denI, Q.ofInt_num, Q.ofInt_denI,
               Q.ofNat_num, Q.ofNat_denI, Q.one_num, Q.one_denI, Int.one_mul, Int.mul_one]
    have hl : 4 * (k : Int) * (k : Int) * (q : Int) * (lam.denI * lam.denI) =
        (q : Int) * ((2 * (k : Int) * lam.denI) * (2 * (k : Int) * lam.denI)) := by ac_rfl
    have hr : (((k + 1 : Nat) : Int) * lam.num + -1 * lam.denI) =
        ((k + 1 : Nat) : Int) * lam.num - lam.denI := by omega
    rw [hl, hr]; exact hsq_ge

end RegGraph
end UniversalExpander
