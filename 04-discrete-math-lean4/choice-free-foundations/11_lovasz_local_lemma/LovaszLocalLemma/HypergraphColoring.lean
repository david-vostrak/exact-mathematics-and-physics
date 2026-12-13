-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import LovaszLocalLemma.KSAT

/-!
# Theorem 4: Universal Hypergraph 2-Coloring (Property B) via LLL (ALL `k ≥ 2`)

Constructively proves that every `k`-uniform hypergraph `H : Fin m → Hyperedge v`
in which each edge has `k` distinct vertices and intersects at most `d` other edges
admits a proper 2-coloring (zero monochromatic edges) whenever:
- Sharp exact threshold (`lll_hypergraph_two_colorable`, `lll_hypergraph_two_colorable_witness`):
  `d = 0 ∨ (0 < d ∧ (d + 1)^(d + 1) ≤ 2^(k - 1) * d^d)` (equivalently `(d + 1) * ((d + 1) / d)^d ≤ 2^(k - 1)`),
- Euler-$e$ threshold (`lll_hypergraph_two_colorable_e`, ALL `k ≥ 2`):
  `2718281829 * (d + 1) ≤ 1000000000 * 2^(k - 1)`,
- Classic threshold (`lll_hypergraph_two_colorable_quarter`, ALL `k ≥ 3`):
  `d ≤ 2^(k - 3)` (in particular `d ≤ 2^(k - 3) - 1`).

Returns an explicit computable 2-coloring `{ σ : Fin v → Bool // ... }` with ZERO
`Classical.choice`.
-/

namespace LovaszLocalLemma

open Q Event ProbSpace

/-- A hyperedge over vertex set `Fin v`. -/
abbrev Hyperedge (v : Nat) := List (Fin v)

/-- Event that every vertex of hyperedge `e` receives color `c`. -/
def isAllColor {v : Nat} (c : Bool) (σ : Fin v → Bool) (e : Hyperedge v) : Bool :=
  e.all (fun x => σ x == c)

/-- Event that hyperedge `e` is monochromatic under 2-coloring `σ`. -/
def isMonochromatic {v : Nat} (σ : Fin v → Bool) (e : Hyperedge v) : Bool :=
  isAllColor false σ e || isAllColor true σ e

/-- Two hyperedges share at least one vertex. -/
def edgeIntersects {v : Nat} (e1 e2 : Hyperedge v) : Bool :=
  e1.any (fun x => e2.any (fun y => x == y))

/-- Edge-intersection dependency adjacency for a hypergraph `H : Fin m → Hyperedge v`. -/
def hypergraphAdj {v m : Nat} (H : Fin m → Hyperedge v) (i j : Fin m) : Bool :=
  (i != j) && edgeIntersects (H i) (H j)

private theorem bool_eq_of_true_iff_hg {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) (by decide)
  · exact absurd (h.mp rfl) (by decide)
  · rfl

/-- `isAllColor c · e` coincides pointwise with `agreeOn (listMask e) (fun _ => c)`. -/
theorem isAllColor_eq_agreeOn {v : Nat} (c : Bool) (e : Hyperedge v) (σ : Fin v → Bool) :
    isAllColor c σ e = agreeOn (listMask e) (fun _ => c) σ := by
  apply bool_eq_of_true_iff_hg
  constructor
  · intro hall
    unfold agreeOn
    rw [List.all_eq_true]
    intro x _
    cases hm : listMask e x with
    | false => rfl
    | true =>
      have ⟨y, hye, hyx⟩ := List.any_eq_true.mp hm
      have hy_eq : y = x := eq_of_beq hyx
      rw [hy_eq] at hye
      have hx := List.all_eq_true.mp hall x hye
      rw [hx]; rfl
  · intro hagree
    unfold isAllColor
    rw [List.all_eq_true]
    intro x hxe
    have hm : listMask e x = true := List.any_eq_true.mpr ⟨x, hxe, beq_self_cf x⟩
    have hx := List.all_eq_true.mp hagree x (List.mem_finRange x)
    rw [hm] at hx
    exact hx

/-- Exact monochromatic probability of a `k`-uniform hyperedge (`k ≥ 1`): `1 / 2^(k - 1)`. -/
theorem bitCube_prob_monochromatic {v k : Nat} (e : Hyperedge v)
    (hk : 1 ≤ k) (hnd : e.Nodup) (hlen : e.length = k) :
    (bitCube v).prob (fun σ => isMonochromatic σ e) ≈
      Q.unitFrac (2 ^ (k - 1)) (Nat.pow_pos (by decide)) := by
  have hdisj : ∀ σ ∈ (bitCube v).support,
      (!(isAllColor false σ e && isAllColor true σ e)) = true := by
    intro σ _
    cases e with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons x0 rest =>
      unfold isAllColor
      simp only [List.all_cons]
      cases σ x0 <;> cases rest.all (fun x => σ x == false) <;> cases rest.all (fun x => σ x == true) <;> rfl
  have hor := (bitCube v).prob_disjoint_or (A := fun σ => isAllColor false σ e)
    (B := fun σ => isAllColor true σ e) hdisj
  have hmono_eq : (bitCube v).prob (fun σ => isMonochromatic σ e) =
      (bitCube v).prob (orE (fun σ => isAllColor false σ e) (fun σ => isAllColor true σ e)) :=
    (bitCube v).prob_congr (fun _ _ => rfl)
  rw [hmono_eq]
  have hp_color : ∀ c : Bool,
      (bitCube v).prob (fun σ => isAllColor c σ e) ≈ Q.unitFrac (2 ^ k) (Nat.pow_pos (by decide)) := by
    intro c
    have hcongr : (bitCube v).prob (fun σ => isAllColor c σ e) =
                  (bitCube v).prob (agreeOn (listMask e) (fun _ => c)) :=
      (bitCube v).prob_congr (fun σ _ => isAllColor_eq_agreeOn c e σ)
    rw [hcongr]
    have hp := bitCube_prob_agree v (listMask e) (fun _ => c)
    rw [popcount_listMask e hnd, hlen] at hp
    exact hp
  have hsum := Q.eqv_trans hor (Q.add_eqv_add (hp_color false) (hp_color true))
  have hhalf : Q.unitFrac (2 ^ k) (Nat.pow_pos (by decide)) +
               Q.unitFrac (2 ^ k) (Nat.pow_pos (by decide)) ≈
               Q.unitFrac (2 ^ (k - 1)) (Nat.pow_pos (by decide)) := by
    change ((1 : Int) * ((2 ^ k : Nat) : Int) + (1 : Int) * ((2 ^ k : Nat) : Int)) *
            ((2 ^ (k - 1) : Nat) : Int) =
           (1 : Int) * (((2 ^ k * 2 ^ k : Nat) : Int))
    have hk_eq : k = (k - 1) + 1 := by omega
    have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
      conv => lhs; rw [hk_eq]
      exact Nat.pow_succ 2 (k - 1)
    rw [Int.one_mul, Int.one_mul]
    have hpow_int : ((2 ^ k : Nat) : Int) = ((2 ^ (k - 1) : Nat) : Int) * 2 := by
      rw [hpow, Int.natCast_mul]; rfl
    have h1 : ((2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) = ((2 ^ k : Nat) : Int) * 2 := by omega
    rw [h1, Int.mul_assoc, Int.mul_comm (2 : Int) ((2 ^ (k - 1) : Nat) : Int), ← hpow_int,
        ← Int.natCast_mul]
  exact Q.eqv_trans hsum hhalf

/-- Monochromaticity of `e` depends only on `listMask e`. -/
theorem dependsOnlyOn_monochromatic {v : Nat} (e : Hyperedge v) :
    DependsOnlyOn (fun σ => isMonochromatic σ e) (listMask e) := by
  intro σ τ hst
  have hall : ∀ c : Bool, isAllColor c σ e = isAllColor c τ e := by
    intro c
    induction e with
    | nil => rfl
    | cons x rest ih =>
      have hx : σ x = τ x := by
        apply hst x
        unfold listMask
        rw [List.any_cons, beq_self_cf, Bool.true_or]
      have hrest : isAllColor c σ rest = isAllColor c τ rest := by
        apply ih
        intro y hy
        apply hst y
        unfold listMask at hy ⊢
        rw [List.any_cons, hy, Bool.or_true]
      unfold isAllColor at hrest ⊢
      simp only [List.all_cons]
      rw [hx, hrest]
  dsimp only [isMonochromatic]
  rw [hall false, hall true]

/-- **THEOREM 4A — Universal Sharp Hypergraph 2-Coloring (Property B, Constructive Witness, ALL `k ≥ 2`):**
Every `k`-uniform hypergraph `H : Fin m → Hyperedge v` where each edge intersects at most `d`
other edges and `d = 0 ∨ (0 < d ∧ (d + 1)^(d + 1) ≤ 2^(k - 1) * d^d)` admits an explicit
computable proper 2-coloring `σ : Fin v → Bool` (zero monochromatic edges). -/
def lll_hypergraph_two_colorable_witness {v m k d : Nat}
    (H : Fin m → Hyperedge v)
    (hk : 2 ≤ k)
    (hnodup : ∀ i : Fin m, (H i).Nodup)
    (hunif : ∀ i : Fin m, (H i).length = k)
    (hdeg : ∀ i : Fin m, (neighbors (hypergraphAdj H) i).length ≤ d)
    (hcond : d = 0 ∨ (0 < d ∧ (d + 1) ^ (d + 1) ≤ 2 ^ (k - 1) * d ^ d)) :
    { σ : Fin v → Bool // ∀ i : Fin m, isMonochromatic σ (H i) = false } :=
  let bad : Fin m → Event (Fin v → Bool) := fun i σ => isMonochromatic σ (H i)
  have hindep : (bitCube v).MutuallyIndep bad (hypergraphAdj H) := by
    refine bitCube_mutuallyIndep bad (fun i => listMask (H i)) (hypergraphAdj H)
      (fun i => dependsOnlyOn_monochromatic (H i)) ?_
    intro i j hne hadj x hix
    have hni : edgeIntersects (H i) (H j) = false := by
      unfold hypergraphAdj at hadj
      have hne_b : (i != j) = true := bne_iff_ne.mpr (Ne.symm hne)
      rw [hne_b, Bool.true_and] at hadj
      exact hadj
    cases hjx : listMask (H j) x with
    | false => rfl
    | true =>
      have ⟨xi, hxi, hxi_eq⟩ := List.any_eq_true.mp hix
      have ⟨xj, hxj, hxj_eq⟩ := List.any_eq_true.mp hjx
      have hx1 : xi = x := eq_of_beq hxi_eq
      have hx2 : xj = x := eq_of_beq hxj_eq
      rw [hx1] at hxi; rw [hx2] at hxj
      have hint : edgeIntersects (H i) (H j) = true :=
        List.any_eq_true.mpr ⟨x, hxi, List.any_eq_true.mpr ⟨x, hxj, beq_self_cf x⟩⟩
      rw [hint] at hni
      cases hni
  have hM : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  have hprob : ∀ i : Fin m, (bitCube v).prob (bad i) ≤ Q.unitFrac (2 ^ (k - 1)) hM :=
    fun i => Q.le_of_eqv (bitCube_prob_monochromatic (H i) (by omega) (hnodup i) (hunif i))
  have h2k : 2 ≤ 2 ^ (k - 1) := by
    have hk1 : 1 ≤ k - 1 := by omega
    have hr : k - 1 = (k - 2) + 1 := by omega
    rw [hr, Nat.pow_succ]
    have hp : 1 ≤ 2 ^ (k - 2) := Nat.pow_pos (by decide)
    omega
  have hcond' : (d = 0 ∧ 2 ≤ 2 ^ (k - 1)) ∨ (0 < d ∧ (d + 1) ^ (d + 1) ≤ 2 ^ (k - 1) * d ^ d) := by
    rcases hcond with hd0 | ⟨hd, hnat⟩
    · exact Or.inl ⟨hd0, h2k⟩
    · exact Or.inr ⟨hd, hnat⟩
  let ⟨σ, _, hav⟩ := symmetric_lll_inv_nat_witness (bitCube v) bad (hypergraphAdj H) hM
    hindep hprob hdeg hcond'
  ⟨σ, hav⟩

/-- Propositional form of Theorem 4A (`lll_hypergraph_two_colorable`). -/
theorem lll_hypergraph_two_colorable {v m k d : Nat}
    (H : Fin m → Hyperedge v)
    (hk : 2 ≤ k)
    (hnodup : ∀ i : Fin m, (H i).Nodup)
    (hunif : ∀ i : Fin m, (H i).length = k)
    (hdeg : ∀ i : Fin m, (neighbors (hypergraphAdj H) i).length ≤ d)
    (hcond : d = 0 ∨ (0 < d ∧ (d + 1) ^ (d + 1) ≤ 2 ^ (k - 1) * d ^ d)) :
    ∃ σ : Fin v → Bool, ∀ i : Fin m, isMonochromatic σ (H i) = false :=
  let ⟨σ, hcol⟩ := lll_hypergraph_two_colorable_witness H hk hnodup hunif hdeg hcond
  ⟨σ, hcol⟩

/-- **THEOREM 4B — Universal Euler-$e$ Hypergraph 2-Coloring (`lll_hypergraph_two_colorable_e`, ALL `k ≥ 2`):**
If `2718281829 * (d + 1) ≤ 1000000000 * 2^(k - 1)`, then `H` is 2-colorable. -/
theorem lll_hypergraph_two_colorable_e {v m k d : Nat}
    (H : Fin m → Hyperedge v)
    (hk : 2 ≤ k)
    (hnodup : ∀ i : Fin m, (H i).Nodup)
    (hunif : ∀ i : Fin m, (H i).length = k)
    (hdeg : ∀ i : Fin m, (neighbors (hypergraphAdj H) i).length ≤ d)
    (he : 2718281829 * (d + 1) ≤ 1000000000 * 2 ^ (k - 1)) :
    ∃ σ : Fin v → Bool, ∀ i : Fin m, isMonochromatic σ (H i) = false := by
  apply lll_hypergraph_two_colorable H hk hnodup hunif hdeg
  by_cases hd0 : d = 0
  · exact Or.inl hd0
  · right
    have hd : 0 < d := Nat.pos_of_ne_zero hd0
    refine ⟨hd, ?_⟩
    have hbd := Q.nat_lll_e_bound d hd
    have hmul1 : 1000000000 * (d + 1) ^ (d + 1) ≤ 2718281829 * (d + 1) * d ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm ((d + 1) ^ d) (d + 1)]
      have h1 : (d + 1) * (1000000000 * (d + 1) ^ d) ≤ (d + 1) * (2718281829 * d ^ d) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hbd)
      calc
        1000000000 * ((d + 1) * (d + 1) ^ d)
          = (d + 1) * (1000000000 * (d + 1) ^ d) := by ac_rfl
        _ ≤ (d + 1) * (2718281829 * d ^ d) := h1
        _ = 2718281829 * (d + 1) * d ^ d := by ac_rfl
    have hmul2 : 2718281829 * (d + 1) * d ^ d ≤ 1000000000 * (2 ^ (k - 1) * d ^ d) := by
      calc
        2718281829 * (d + 1) * d ^ d
          ≤ (1000000000 * 2 ^ (k - 1)) * d ^ d := Nat.mul_le_mul_right _ he
        _ = 1000000000 * (2 ^ (k - 1) * d ^ d) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hmul1 hmul2) (by decide)

/-- **THEOREM 4C — Universal Classic $2^{k-3}$ Hypergraph 2-Coloring (`lll_hypergraph_two_colorable_quarter`, ALL `k ≥ 3`):**
For ALL `k ≥ 3`, if each edge intersects at most `d ≤ 2^(k - 3)` other edges (in particular
`d ≤ 2^(k - 3) - 1`), then `H` is 2-colorable. -/
theorem lll_hypergraph_two_colorable_quarter {v m k d : Nat}
    (H : Fin m → Hyperedge v)
    (hk : 3 ≤ k)
    (hnodup : ∀ i : Fin m, (H i).Nodup)
    (hunif : ∀ i : Fin m, (H i).length = k)
    (hdeg : ∀ i : Fin m, (neighbors (hypergraphAdj H) i).length ≤ d)
    (hd_le : d ≤ 2 ^ (k - 3)) :
    ∃ σ : Fin v → Bool, ∀ i : Fin m, isMonochromatic σ (H i) = false := by
  apply lll_hypergraph_two_colorable H (by omega) hnodup hunif hdeg
  by_cases hd0 : d = 0
  · exact Or.inl hd0
  · right
    have hd : 0 < d := Nat.pos_of_ne_zero hd0
    refine ⟨hd, ?_⟩
    have h4d : 4 * d ≤ 2 ^ (k - 1) := by
      have hk_eq : k - 1 = (k - 3) + 2 := by omega
      have hpow : 2 ^ (k - 1) = 4 * 2 ^ (k - 3) := by
        conv => lhs; rw [hk_eq]
        rw [Nat.pow_add]
        have h22 : 2 ^ 2 = 4 := rfl
        rw [h22, Nat.mul_comm]
      rw [hpow]
      exact Nat.mul_le_mul_left 4 hd_le
    exact Nat.le_trans (Q.nat_lll_quarter_bound d hd) (Nat.mul_le_mul_right (d ^ d) h4d)

end LovaszLocalLemma
