-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  Theory4/IncidenceGeometry.lean
  Universal Incidence-Geometry Obstruction Theorems:
  1. Theorem 3A (linear_space_no_reflection_cut):
     The bipartite point-line incidence graph of EVERY non-trivial linear space
     (including ALL projective planes PG(2,q) for q >= 2 and non-Desarguesian planes,
      ALL affine planes AG(2,q) for q >= 3, ALL PG(d,q)/AG(d,q), and ALL Steiner
      2-designs S(2,k,v) with k >= 3, v > k) admits ZERO Cauchy-Schwarz reflection cuts!
  2. Theorem 3B (gq_no_reflection_cut):
     The bipartite point-line incidence graph of EVERY generalized quadrangle GQ(s,t)
     with s >= 2, t >= 2 admits ZERO Cauchy-Schwarz reflection cuts!
  100% Choice-Free Lean 4 (zero Mathlib, zero Classical.choice, zero sorry).
-/
import Theory4.Basic

namespace Theory4

/-- The bipartite point-line incidence graph on `Sum P L`. -/
def IncGraph (P L : Type) (inc : P → L → Prop) : Graph (Sum P L) where
  adj
    | Sum.inl p, Sum.inr l => inc p l
    | Sum.inr l, Sum.inl p => inc p l
    | _, _ => False
  symm := by
    intro u v h
    cases u <;> cases v <;> exact h
  loopless := by
    intro v h
    cases v <;> exact h

/-- Bipartition coloring of an incidence graph: `false` for points, `true` for lines. -/
def incColor {P L : Type} : Sum P L → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

private theorem incGraph_bipartite {P L : Type} {inc : P → L → Prop}
    {u v : Sum P L} (h : (IncGraph P L inc).adj u v) :
    incColor u ≠ incColor v := by
  cases u <;> cases v <;> simp [IncGraph, incColor] at h ⊢

private theorem adjPL {P L : Type} {inc : P → L → Prop} {p : P} {l : L} (h : inc p l) :
    (IncGraph P L inc).adj (Sum.inl p) (Sum.inr l) := h

private theorem adjLP {P L : Type} {inc : P → L → Prop} {p : P} {l : L} (h : inc p l) :
    (IncGraph P L inc).adj (Sum.inr l) (Sum.inl p) := h

/-! ### Part 1: Universal Linear-Space Reflection-Cut Obstruction Theorem -/

/-- A non-trivial linear space with at least 3 points per line and at least 2 lines. -/
structure LinearSpace (P L : Type) where
  inc : P → L → Prop
  line_through : ∀ {p q : P}, p ≠ q → ∃ l : L, inc p l ∧ inc q l
  line_unique : ∀ {p q : P} {l1 l2 : L}, p ≠ q →
    inc p l1 → inc q l1 → inc p l2 → inc q l2 → l1 = l2
  line_ge_three : ∀ l : L, ∃ a b c : P,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ inc a l ∧ inc b l ∧ inc c l
  two_lines : ∃ l1 l2 : L, l1 ≠ l2

/-- The incidence graph of any non-trivial linear space is connected. -/
theorem linear_space_connected {P L : Type} [DecidableEq P] (S : LinearSpace P L)
    (u v : Sum P L) : Walk (IncGraph P L S.inc) u v := by
  have pt_walk : ∀ p q : P, Walk (IncGraph P L S.inc) (Sum.inl p) (Sum.inl q) := by
    intro p q
    by_cases h : p = q
    · subst h; exact Walk.nil _
    · obtain ⟨l, hpl, hql⟩ := S.line_through h
      exact Walk.cons (adjPL hpl) (Walk.cons (adjLP hql) (Walk.nil _))
  cases u with
  | inl p =>
    cases v with
    | inl q => exact pt_walk p q
    | inr l =>
      obtain ⟨a, _, _, _, _, _, hal, _, _⟩ := S.line_ge_three l
      exact Walk.trans (pt_walk p a) (Walk.cons (adjPL hal) (Walk.nil _))
  | inr l1 =>
    obtain ⟨a, _, _, _, _, _, ha1, _, _⟩ := S.line_ge_three l1
    cases v with
    | inl q => exact Walk.cons (adjLP ha1) (pt_walk a q)
    | inr l2 =>
      obtain ⟨b, _, _, _, _, _, hb2, _, _⟩ := S.line_ge_three l2
      exact Walk.cons (adjLP ha1) (Walk.trans (pt_walk a b) (Walk.cons (adjPL hb2) (Walk.nil _)))

/-- **THEOREM 3A (Universal Linear-Space Reflection-Cut Obstruction Theorem):**
    Every non-trivial linear space (including ALL projective planes `PG(2,q)` for `q ≥ 2`
    and non-Desarguesian projective planes, ALL affine planes `AG(2,q)` for `q ≥ 3`,
    ALL projective/affine spaces, and ALL Steiner 2-designs `S(2,k,v)` with `k ≥ 3, v > k`)
    admits **ZERO Cauchy-Schwarz reflection cuts**! -/
theorem linear_space_no_reflection_cut {P L : Type} [DecidableEq P] [DecidableEq L]
    (S : LinearSpace P L) (rc : ReflectionCut (IncGraph P L S.inc)) : False := by
  have hconn := linear_space_connected S
  obtain ⟨l0, _, _⟩ := S.two_lines
  have hdich := aut_bipartite_dichotomy incColor incGraph_bipartite hconn rc.tau (Sum.inr l0)
  cases hdich with
  | inr hswap =>
    exact bipartite_no_part_swap_reflection_cut incColor hconn rc hswap
  | inl hpres =>
    -- Extract induced point/line involutions from bipartition-preserving tau
    have hpt : ∀ p : P, ∃ p' : P, rc.tau.toFun (Sum.inl p) = Sum.inl p' := by
      intro p
      cases h : rc.tau.toFun (Sum.inl p) with
      | inl p' => exact ⟨p', rfl⟩
      | inr l' =>
        have hc := hpres (Sum.inl p)
        rw [h] at hc; simp [incColor] at hc
    have hln : ∀ l : L, ∃ l' : L, rc.tau.toFun (Sum.inr l) = Sum.inr l' := by
      intro l
      cases h : rc.tau.toFun (Sum.inr l) with
      | inr l' => exact ⟨l', rfl⟩
      | inl p' =>
        have hc := hpres (Sum.inr l)
        rw [h] at hc; simp [incColor] at hc
    -- Step 0: Find a non-fixed point x : P with tau(inl x) ≠ inl x
    have hex_pt : ∃ x tx : P, rc.tau.toFun (Sum.inl x) = Sum.inl tx ∧ tx ≠ x := by
      obtain ⟨v, hv⟩ := rc.tau_ne_id
      cases v with
      | inl p =>
        obtain ⟨tp, htp⟩ := hpt p
        refine ⟨p, tp, htp, ?_⟩
        intro heq; apply hv; rw [htp, heq]
      | inr l =>
        obtain ⟨tl, htl⟩ := hln l
        have htl_ne : tl ≠ l := fun heq => hv (by rw [htl, heq])
        obtain ⟨a, b, _, hab, _, _, hal, hbl, _⟩ := S.line_ge_three l
        obtain ⟨ta, hta⟩ := hpt a
        obtain ⟨tb, htb⟩ := hpt b
        by_cases ha : ta = a
        · by_cases hb : tb = b
          · -- Both a and b are fixed => l = tl, contradiction!
            have ha_tl : S.inc a tl := by
              have h1 := rc.tau.map_adj (u := Sum.inl a) (v := Sum.inr l) hal
              rw [hta, ha, htl] at h1; exact h1
            have hb_tl : S.inc b tl := by
              have h1 := rc.tau.map_adj (u := Sum.inl b) (v := Sum.inr l) hbl
              rw [htb, hb, htl] at h1; exact h1
            exact False.elim (htl_ne (S.line_unique hab hal hbl ha_tl hb_tl).symm)
          · exact ⟨b, tb, htb, hb⟩
        · exact ⟨a, ta, hta, ha⟩
    obtain ⟨x, tx, htx, htx_ne⟩ := hex_pt
    have httx : rc.tau.toFun (Sum.inl tx) = Sum.inl x := by
      rw [← htx, rc.tau_invol]
    -- Step 1: Unique fixed line m0 through x and tx
    obtain ⟨m0, hxm0, htxm0⟩ := S.line_through (Ne.symm htx_ne)
    -- Step 2: Constructively find a line l through x with l ≠ m0
    have hex_l : ∃ l : L, S.inc x l ∧ l ≠ m0 := by
      obtain ⟨l1, l2, hl12⟩ := S.two_lines
      -- Pick l' ∈ {l1, l2} distinct from m0
      have ⟨l', hl'_ne⟩ : ∃ l' : L, l' ≠ m0 := by
        by_cases h1 : l1 = m0
        · exact ⟨l2, fun h2 => hl12 (h1.trans h2.symm)⟩
        · exact ⟨l1, h1⟩
      obtain ⟨a, b, c, hab, hac, hbc, ha', hb', hc'⟩ := S.line_ge_three l'
      -- Pick two distinct points p1, p2 ∈ {a, b, c} both distinct from x
      have ⟨p1, p2, hp12, hp1x, hp2x, hp1', hp2'⟩ :
          ∃ p1 p2 : P, p1 ≠ p2 ∧ p1 ≠ x ∧ p2 ≠ x ∧ S.inc p1 l' ∧ S.inc p2 l' := by
        by_cases hax : a = x
        · exact ⟨b, c, hbc, fun h => hab (hax.trans h.symm), fun h => hac (hax.trans h.symm), hb', hc'⟩
        · by_cases hbx : b = x
          · exact ⟨a, c, hac, hax, fun h => hbc (hbx.trans h.symm), ha', hc'⟩
          · exact ⟨a, b, hab, hax, hbx, ha', hb'⟩
      obtain ⟨la, hxla, hp1la⟩ := S.line_through (Ne.symm hp1x)
      obtain ⟨lb, hxlb, hp2lb⟩ := S.line_through (Ne.symm hp2x)
      by_cases hla : la = m0
      · by_cases hlb : lb = m0
        · subst hla; subst hlb
          exact False.elim (hl'_ne (S.line_unique hp12 hp1' hp2' hp1la hp2lb))
        · exact ⟨lb, hxlb, hlb⟩
      · exact ⟨la, hxla, hla⟩
    obtain ⟨l, hxl, hl_ne⟩ := hex_l
    -- Show l is NOT fixed by tau
    have hl_nf : rc.tau.toFun (Sum.inr l) ≠ Sum.inr l := by
      intro hfix
      have htxl : S.inc tx l := by
        have h1 := rc.tau.map_adj (u := Sum.inl x) (v := Sum.inr l) hxl
        rw [htx, hfix] at h1; exact h1
      exact hl_ne (S.line_unique (Ne.symm htx_ne) hxl htxl hxm0 htxm0)
    -- Step 3: Find z ∈ l with z ≠ x and tau(z) ≠ z
    have hex_z : ∃ z : P, S.inc z l ∧ z ≠ x ∧ rc.tau.toFun (Sum.inl z) ≠ Sum.inl z := by
      obtain ⟨a, b, c, hab, hac, hbc, hal, hbl, hcl⟩ := S.line_ge_three l
      have ⟨u, v, huv, hux, hvx, hul, hvl⟩ :
          ∃ u v : P, u ≠ v ∧ u ≠ x ∧ v ≠ x ∧ S.inc u l ∧ S.inc v l := by
        by_cases hax : a = x
        · exact ⟨b, c, hbc, fun h => hab (hax.trans h.symm), fun h => hac (hax.trans h.symm), hbl, hcl⟩
        · by_cases hbx : b = x
          · exact ⟨a, c, hac, hax, fun h => hbc (hbx.trans h.symm), hal, hcl⟩
          · exact ⟨a, b, hab, hax, hbx, hal, hbl⟩
      obtain ⟨tu, htu⟩ := hpt u
      obtain ⟨tv, htv⟩ := hpt v
      obtain ⟨tl, htl⟩ := hln l
      by_cases hu : tu = u
      · by_cases hv : tv = v
        · have hu_tl : S.inc u tl := by
            have h1 := rc.tau.map_adj (u := Sum.inl u) (v := Sum.inr l) hul
            rw [htu, hu, htl] at h1; exact h1
          have hv_tl : S.inc v tl := by
            have h1 := rc.tau.map_adj (u := Sum.inl v) (v := Sum.inr l) hvl
            rw [htv, hv, htl] at h1; exact h1
          have hl_eq : l = tl := S.line_unique huv hul hvl hu_tl hv_tl
          exact False.elim (hl_nf (by rw [htl, ← hl_eq]))
        · exact ⟨v, hvl, hvx, fun heq => hv (Sum.inl.inj (htv.symm.trans heq))⟩
      · exact ⟨u, hul, hux, fun heq => hu (Sum.inl.inj (htu.symm.trans heq))⟩
    obtain ⟨z, hzl, hzx, hz_nf⟩ := hex_z
    -- Note z ≠ tx (else l passes through x and tx => l = m0)
    have hz_ne_tx : z ≠ tx := by
      intro heq; subst heq
      exact hl_ne (S.line_unique (Ne.symm htx_ne) hxl hzl hxm0 htxm0)
    -- Step 4: Let k be the unique line through z and tx; prove k is NOT fixed!
    obtain ⟨k, hzk, htxk⟩ := S.line_through hz_ne_tx
    have hk_nf : rc.tau.toFun (Sum.inr k) ≠ Sum.inr k := by
      intro hfix
      have hxk : S.inc x k := by
        have h1 := rc.tau.map_adj (u := Sum.inl tx) (v := Sum.inr k) htxk
        rw [httx, hfix] at h1; exact h1
      have hkm0 : k = m0 := S.line_unique (Ne.symm htx_ne) hxk htxk hxm0 htxm0
      subst hkm0
      exact hl_ne (S.line_unique (Ne.symm hzx) hxl hzl hxm0 hzk)
    -- Step 5: 4-edge walk in H - Fix(tau): x — l — z — k — tx = tau(x)!
    have hx_nf : rc.tau.toFun (Sum.inl x) ≠ Sum.inl x := by
      rw [htx]; intro h; exact htx_ne (Sum.inl.inj h)
    have htx_nf : rc.tau.toFun (Sum.inl tx) ≠ Sum.inl tx := by
      rw [httx]; intro h; exact htx_ne (Sum.inl.inj h).symm
    have w : WalkAvoid (IncGraph P L S.inc) (fun v => rc.tau.toFun v = v)
        (Sum.inl x) (rc.tau.toFun (Sum.inl x)) := by
      rw [htx]
      exact WalkAvoid.cons hx_nf (adjPL hxl)
        (WalkAvoid.cons hl_nf (adjLP hzl)
          (WalkAvoid.cons hz_nf (adjPL hzk)
            (WalkAvoid.cons hk_nf (adjLP htxk) (WalkAvoid.nil htx_nf))))
    exact no_reflection_cut_of_walk_to_image rc w

/-! ### Part 2: Universal Generalized-Quadrangle Reflection-Cut Obstruction Theorem -/

/-- A generalized quadrangle `GQ(s, t)` with `s ≥ 2` and `t ≥ 2`
    (every line has ≥ 3 points, every point lies on ≥ 3 lines). -/
structure GeneralizedQuadrangle (P L : Type) where
  inc : P → L → Prop
  inc_dec : DecidableRel inc
  p0 : P
  pt_pair_unique_line : ∀ {p q : P} {l1 l2 : L}, p ≠ q →
    inc p l1 → inc q l1 → inc p l2 → inc q l2 → l1 = l2
  gq_axiom : ∀ (p : P) (l : L), ¬ inc p l →
    ∃ q : P, ∃ m : L, inc q l ∧ inc p m ∧ inc q m ∧
      (∀ q' m', inc q' l → inc p m' → inc q' m' → q' = q ∧ m' = m)
  line_ge_three : ∀ l : L, ∃ a b c : P,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ inc a l ∧ inc b l ∧ inc c l
  pt_ge_three : ∀ p : P, ∃ l1 l2 l3 : L,
    l1 ≠ l2 ∧ l1 ≠ l3 ∧ l2 ≠ l3 ∧ inc p l1 ∧ inc p l2 ∧ inc p l3

/-- The incidence graph of any generalized quadrangle `GQ(s, t)` (`s, t ≥ 2`) is connected. -/
theorem gq_connected {P L : Type} (Q : GeneralizedQuadrangle P L)
    (u v : Sum P L) : Walk (IncGraph P L Q.inc) u v := by
  haveI := Q.inc_dec
  have pl_walk : ∀ (p : P) (l : L), Walk (IncGraph P L Q.inc) (Sum.inl p) (Sum.inr l) := by
    intro p l
    by_cases h : Q.inc p l
    · exact Walk.cons (adjPL h) (Walk.nil _)
    · obtain ⟨q, m, hql, hpm, hqm, _⟩ := Q.gq_axiom p l h
      exact Walk.cons (adjPL hpm) (Walk.cons (adjLP hqm) (Walk.cons (adjPL hql) (Walk.nil _)))
  have lp_walk : ∀ (l : L) (p : P), Walk (IncGraph P L Q.inc) (Sum.inr l) (Sum.inl p) :=
    fun l p => (pl_walk p l).symm
  cases u with
  | inl p =>
    cases v with
    | inr l => exact pl_walk p l
    | inl q =>
      obtain ⟨l, _, _, _, _, _, hql, _, _⟩ := Q.pt_ge_three q
      exact Walk.trans (pl_walk p l) (Walk.cons (adjLP hql) (Walk.nil _))
  | inr l =>
    cases v with
    | inl q => exact lp_walk l q
    | inr l2 =>
      obtain ⟨p, _, _, _, _, _, hpl, _, _⟩ := Q.line_ge_three l
      exact Walk.cons (adjLP hpl) (pl_walk p l2)

/-- **THEOREM 3B (Universal Generalized-Quadrangle Reflection-Cut Obstruction Theorem):**
    Every generalized quadrangle `GQ(s, t)` with `s ≥ 2` and `t ≥ 2` (including the
    Tutte-Coxeter graph `I(GQ(2,2))` and all higher thick generalized quadrangles)
    admits **ZERO Cauchy-Schwarz reflection cuts**! -/
theorem gq_no_reflection_cut {P L : Type} [DecidableEq P] [DecidableEq L]
    (Q : GeneralizedQuadrangle P L) (rc : ReflectionCut (IncGraph P L Q.inc)) : False := by
  haveI := Q.inc_dec
  have hconn := gq_connected Q
  have hdich := aut_bipartite_dichotomy incColor incGraph_bipartite hconn rc.tau (Sum.inl Q.p0)
  cases hdich with
  | inr hswap =>
    exact bipartite_no_part_swap_reflection_cut incColor hconn rc hswap
  | inl hpres =>
    have hpt : ∀ p : P, ∃ p' : P, rc.tau.toFun (Sum.inl p) = Sum.inl p' := by
      intro p
      cases h : rc.tau.toFun (Sum.inl p) with
      | inl p' => exact ⟨p', rfl⟩
      | inr l' =>
        have hc := hpres (Sum.inl p); rw [h] at hc; simp [incColor] at hc
    have hln : ∀ l : L, ∃ l' : L, rc.tau.toFun (Sum.inr l) = Sum.inr l' := by
      intro l
      cases h : rc.tau.toFun (Sum.inr l) with
      | inr l' => exact ⟨l', rfl⟩
      | inl p' =>
        have hc := hpres (Sum.inr l); rw [h] at hc; simp [incColor] at hc
    -- Helper: tau preserves incidence on extracted images
    have hmap_inc : ∀ {p tp : P} {l tl : L},
        rc.tau.toFun (Sum.inl p) = Sum.inl tp →
        rc.tau.toFun (Sum.inr l) = Sum.inr tl →
        Q.inc p l → Q.inc tp tl := by
      intro p tp l tl htp htl hinc
      have h1 := rc.tau.map_adj (u := Sum.inl p) (v := Sum.inr l) hinc
      rw [htp, htl] at h1; exact h1
    -- Find a non-fixed point x : P
    have hex_pt : ∃ x tx : P, rc.tau.toFun (Sum.inl x) = Sum.inl tx ∧ tx ≠ x := by
      obtain ⟨v, hv⟩ := rc.tau_ne_id
      cases v with
      | inl p =>
        obtain ⟨tp, htp⟩ := hpt p
        exact ⟨p, tp, htp, fun heq => hv (by rw [htp, heq])⟩
      | inr l =>
        obtain ⟨tl, htl⟩ := hln l
        have htl_ne : tl ≠ l := fun heq => hv (by rw [htl, heq])
        obtain ⟨a, b, _, hab, _, _, hal, hbl, _⟩ := Q.line_ge_three l
        obtain ⟨ta, hta⟩ := hpt a
        obtain ⟨tb, htb⟩ := hpt b
        by_cases ha : ta = a
        · by_cases hb : tb = b
          · have ha_tl := hmap_inc (ha ▸ hta) htl hal
            have hb_tl := hmap_inc (hb ▸ htb) htl hbl
            exact False.elim (htl_ne (Q.pt_pair_unique_line hab hal hbl ha_tl hb_tl).symm)
          · exact ⟨b, tb, htb, hb⟩
        · exact ⟨a, ta, hta, ha⟩
    obtain ⟨x, tx, htx, htx_ne⟩ := hex_pt
    have httx : rc.tau.toFun (Sum.inl tx) = Sum.inl x := by
      rw [← htx, rc.tau_invol]
    have hx_nf : rc.tau.toFun (Sum.inl x) ≠ Sum.inl x := by
      rw [htx]; intro h; exact htx_ne (Sum.inl.inj h)
    have htx_nf : rc.tau.toFun (Sum.inl tx) ≠ Sum.inl tx := by
      rw [httx]; intro h; exact htx_ne (Sum.inl.inj h).symm
    -- Constructively decide whether x and tx are collinear!
    have hcol_dec : (∃ m0 : L, Q.inc x m0 ∧ Q.inc tx m0) ∨ (∀ m : L, Q.inc x m → ¬ Q.inc tx m) := by
      obtain ⟨l0, _, _, _, _, _, hxl0, _, _⟩ := Q.pt_ge_three x
      by_cases htxl0 : Q.inc tx l0
      · exact Or.inl ⟨l0, hxl0, htxl0⟩
      · obtain ⟨y, k, hyl0, htxk, hyk, huniq⟩ := Q.gq_axiom tx l0 htxl0
        by_cases hyx : y = x
        · subst hyx; exact Or.inl ⟨k, hyk, htxk⟩
        · right
          intro m hxm htxm
          have ⟨hxy, _⟩ := huniq x m hxl0 htxm hxm
          exact hyx hxy.symm
    cases hcol_dec with
    | inl hcol =>
      -- SUBCASE 2a: x and tx are collinear on unique fixed line m0
      obtain ⟨m0, hxm0, htxm0⟩ := hcol
      -- Pick a line l through x with l ≠ m0
      obtain ⟨l1, l2, _, hl12, _, _, hxl1, hxl2, _⟩ := Q.pt_ge_three x
      have ⟨l, hxl, hl_ne⟩ : ∃ l : L, Q.inc x l ∧ l ≠ m0 := by
        by_cases h1 : l1 = m0
        · exact ⟨l2, hxl2, fun h2 => hl12 (h1.trans h2.symm)⟩
        · exact ⟨l1, hxl1, h1⟩
      obtain ⟨tl, htl⟩ := hln l
      have httl : rc.tau.toFun (Sum.inr tl) = Sum.inr l := by rw [← htl, rc.tau_invol]
      have htl_ne : tl ≠ l := by
        intro heq
        have htxl := hmap_inc htx (heq ▸ htl) hxl
        exact hl_ne (Q.pt_pair_unique_line (Ne.symm htx_ne) hxl htxl hxm0 htxm0)
      have hl_nf : rc.tau.toFun (Sum.inr l) ≠ Sum.inr l := by
        rw [htl]; intro h; exact htl_ne (Sum.inr.inj h)
      have htl_nf : rc.tau.toFun (Sum.inr tl) ≠ Sum.inr tl := by
        rw [httl]; intro h; exact htl_ne (Sum.inr.inj h).symm
      have htx_tl : Q.inc tx tl := hmap_inc htx htl hxl
      -- Key GQ lemma: NO point on l (and hence no point on tl) is fixed by tau!
      have h_no_fix_on_l : ∀ p : P, Q.inc p l → rc.tau.toFun (Sum.inl p) ≠ Sum.inl p := by
        intro p hpl hpfix
        have hp_tl : Q.inc p tl := hmap_inc hpfix htl hpl
        have hpx : p ≠ x := fun heq => hx_nf (heq ▸ hpfix)
        have htx_n_l : ¬ Q.inc tx l := fun h =>
          hl_ne (Q.pt_pair_unique_line (Ne.symm htx_ne) hxl h hxm0 htxm0)
        obtain ⟨_, _, _, _, _, huniq⟩ := Q.gq_axiom tx l htx_n_l
        have h1 := huniq x m0 hxl htxm0 hxm0
        have h2 := huniq p tl hpl htx_tl hp_tl
        exact hpx (h2.1.trans h1.1.symm)
      have h_no_fix_on_tl : ∀ q : P, Q.inc q tl → rc.tau.toFun (Sum.inl q) ≠ Sum.inl q := by
        intro q hqtl hqfix
        have hql : Q.inc q l := hmap_inc hqfix httl hqtl
        exact h_no_fix_on_l q hql hqfix
      -- Pick z ∈ l with z ≠ x
      obtain ⟨a, b, _, hab, _, _, hal, hbl, _⟩ := Q.line_ge_three l
      have ⟨z, hzl, hzx⟩ : ∃ z : P, Q.inc z l ∧ z ≠ x := by
        by_cases hax : a = x
        · exact ⟨b, hbl, fun hbx => hab (hax.trans hbx.symm)⟩
        · exact ⟨a, hal, hax⟩
      have hz_nf := h_no_fix_on_l z hzl
      obtain ⟨tz, htz⟩ := hpt z
      have htz_ne : tz ≠ z := fun heq => hz_nf (by rw [htz, heq])
      have htz_tl : Q.inc tz tl := hmap_inc htz htl hzl
      -- Show z ∉ tl
      have hz_n_tl : ¬ Q.inc z tl := by
        intro hztl
        have htz_l : Q.inc tz l := hmap_inc htz httl hztl
        exact htl_ne (Q.pt_pair_unique_line (Ne.symm htz_ne) hztl htz_tl hzl htz_l)
      -- Apply GQ axiom to (z, tl): unique (w, k) with w ∈ tl, z ∈ k, w ∈ k
      obtain ⟨w, k, hwtl, hzk, hwk, huniq_ztl⟩ := Q.gq_axiom z tl hz_n_tl
      have hw_nf := h_no_fix_on_tl w hwtl
      obtain ⟨tk, htk⟩ := hln k
      by_cases hkfix : tk = k
      · -- k IS fixed! Then w = tz, and pick a third line l' through z (≠ l, ≠ k)
        have htz_k : Q.inc tz k := hmap_inc htz (hkfix ▸ htk) hzk
        have hk_ne_tl : k ≠ tl := fun heq => hz_n_tl (heq ▸ hzk)
        have hw_eq_tz : w = tz := by
          have ⟨h1, _⟩ := huniq_ztl tz k htz_tl hzk htz_k
          exact h1.symm
        obtain ⟨j1, j2, j3, hj12, hj13, hj23, hzj1, hzj2, hzj3⟩ := Q.pt_ge_three z
        have ⟨l', hzl', hl'_ne_l, hl'_ne_k⟩ : ∃ l' : L, Q.inc z l' ∧ l' ≠ l ∧ l' ≠ k := by
          by_cases h1l : j1 = l
          · by_cases h2k : j2 = k
            · exact ⟨j3, hzj3, fun h => hj13 (h1l.trans h.symm), fun h => hj23 (h2k.trans h.symm)⟩
            · exact ⟨j2, hzj2, fun h => hj12 (h1l.trans h.symm), h2k⟩
          · by_cases h1k : j1 = k
            · by_cases h2l : j2 = l
              · exact ⟨j3, hzj3, fun h => hj23 (h2l.trans h.symm), fun h => hj13 (h1k.trans h.symm)⟩
              · exact ⟨j2, hzj2, h2l, fun h => hj12 (h1k.trans h.symm)⟩
            · exact ⟨j1, hzj1, h1l, h1k⟩
        -- l' is NOT fixed (else z, tz ∈ l' ∩ k => l' = k)
        have hl'_nf : rc.tau.toFun (Sum.inr l') ≠ Sum.inr l' := by
          intro hfix
          have htz_l' : Q.inc tz l' := hmap_inc htz hfix hzl'
          exact hl'_ne_k (Q.pt_pair_unique_line (Ne.symm htz_ne) hzl' htz_l' hzk htz_k)
        -- Find u ∈ l' with u ≠ z and u not fixed!
        have ⟨u, hul', huz, hu_nf⟩ :
            ∃ u : P, Q.inc u l' ∧ u ≠ z ∧ rc.tau.toFun (Sum.inl u) ≠ Sum.inl u := by
          obtain ⟨a', b', c', ha'b', ha'c', hb'c', ha'l, hb'l, hc'l⟩ := Q.line_ge_three l'
          have ⟨p1, p2, hp12, hp1z, hp2z, hp1l, hp2l⟩ :
              ∃ p1 p2 : P, p1 ≠ p2 ∧ p1 ≠ z ∧ p2 ≠ z ∧ Q.inc p1 l' ∧ Q.inc p2 l' := by
            by_cases ha'z : a' = z
            · exact ⟨b', c', hb'c', fun h => ha'b' (ha'z.trans h.symm), fun h => ha'c' (ha'z.trans h.symm), hb'l, hc'l⟩
            · by_cases hb'z : b' = z
              · exact ⟨a', c', ha'c', ha'z, fun h => hb'c' (hb'z.trans h.symm), ha'l, hc'l⟩
              · exact ⟨a', b', ha'b', ha'z, hb'z, ha'l, hb'l⟩
          obtain ⟨tp1, htp1⟩ := hpt p1
          obtain ⟨tp2, htp2⟩ := hpt p2
          obtain ⟨tl', htl'⟩ := hln l'
          by_cases h1 : tp1 = p1
          · by_cases h2 : tp2 = p2
            · have hp1_tl' := hmap_inc (h1 ▸ htp1) htl' hp1l
              have hp2_tl' := hmap_inc (h2 ▸ htp2) htl' hp2l
              have heq := Q.pt_pair_unique_line hp12 hp1l hp2l hp1_tl' hp2_tl'
              exact False.elim (hl'_nf (by rw [htl', ← heq]))
            · exact ⟨p2, hp2l, hp2z, fun heq => h2 (Sum.inl.inj (htp2.symm.trans heq))⟩
          · exact ⟨p1, hp1l, hp1z, fun heq => h1 (Sum.inl.inj (htp1.symm.trans heq))⟩
        -- u ∉ tl (else z has two paths to tl: via k and via l')
        have hu_n_tl : ¬ Q.inc u tl := by
          intro hutl
          have ⟨_, heq⟩ := huniq_ztl u l' hutl hzl' hul'
          exact hl'_ne_k heq
        -- Apply GQ axiom to (u, tl): unique (v, r) with v ∈ tl, u ∈ r, v ∈ r
        obtain ⟨v, r, hvtl, hur, hvr, _⟩ := Q.gq_axiom u tl hu_n_tl
        have hv_nf := h_no_fix_on_tl v hvtl
        -- Prove r is NOT fixed!
        have hr_nf : rc.tau.toFun (Sum.inr r) ≠ Sum.inr r := by
          intro hrfix
          obtain ⟨tv, htv⟩ := hpt v
          have htv_r : Q.inc tv r := hmap_inc htv hrfix hvr
          have htv_l : Q.inc tv l := hmap_inc htv httl hvtl
          have hu_n_l : ¬ Q.inc u l := fun hul =>
            hl'_ne_l (Q.pt_pair_unique_line huz hul' hzl' hul hzl)
          obtain ⟨_, _, _, _, _, huniq_ul⟩ := Q.gq_axiom u l hu_n_l
          have h1 := huniq_ul z l' hzl hul' hzl'
          have h2 := huniq_ul tv r htv_l hur htv_r
          have hl'_eq_r : l' = r := h1.2.trans h2.2.symm
          exact hl'_nf (hl'_eq_r ▸ hrfix)
        -- 8-step walk in H - Fix(tau): x — l — z — l' — u — r — v — tl — tx!
        have w8 : WalkAvoid (IncGraph P L Q.inc) (fun s => rc.tau.toFun s = s)
            (Sum.inl x) (rc.tau.toFun (Sum.inl x)) := by
          rw [htx]
          exact WalkAvoid.cons hx_nf (adjPL hxl)
            (WalkAvoid.cons hl_nf (adjLP hzl)
              (WalkAvoid.cons hz_nf (adjPL hzl')
                (WalkAvoid.cons hl'_nf (adjLP hul')
                  (WalkAvoid.cons hu_nf (adjPL hur)
                    (WalkAvoid.cons hr_nf (adjLP hvr)
                      (WalkAvoid.cons hv_nf (adjPL hvtl)
                        (WalkAvoid.cons htl_nf (adjLP htx_tl) (WalkAvoid.nil htx_nf))))))))
        exact no_reflection_cut_of_walk_to_image rc w8
      · -- k is NOT fixed! 6-step walk: x — l — z — k — w — tl — tx!
        have hk_nf : rc.tau.toFun (Sum.inr k) ≠ Sum.inr k := by
          rw [htk]; intro h; exact hkfix (Sum.inr.inj h)
        have w6 : WalkAvoid (IncGraph P L Q.inc) (fun s => rc.tau.toFun s = s)
            (Sum.inl x) (rc.tau.toFun (Sum.inl x)) := by
          rw [htx]
          exact WalkAvoid.cons hx_nf (adjPL hxl)
            (WalkAvoid.cons hl_nf (adjLP hzl)
              (WalkAvoid.cons hz_nf (adjPL hzk)
                (WalkAvoid.cons hk_nf (adjLP hwk)
                  (WalkAvoid.cons hw_nf (adjPL hwtl)
                    (WalkAvoid.cons htl_nf (adjLP htx_tl) (WalkAvoid.nil htx_nf))))))
        exact no_reflection_cut_of_walk_to_image rc w6
    | inr hnoncol =>
      -- SUBCASE 2b: x and tx are NOT collinear!
      -- Every line through x (and every line through tx) is NOT fixed!
      have h_no_fix_thru_x : ∀ l : L, Q.inc x l → rc.tau.toFun (Sum.inr l) ≠ Sum.inr l := by
        intro l hxl hfix
        exact hnoncol l hxl (hmap_inc htx hfix hxl)
      have h_no_fix_thru_tx : ∀ k : L, Q.inc tx k → rc.tau.toFun (Sum.inr k) ≠ Sum.inr k := by
        intro k htxk hfix
        exact hnoncol k (hmap_inc httx hfix htxk) htxk
      -- Pick any line l through x
      obtain ⟨l, _, _, _, _, _, hxl, _, _⟩ := Q.pt_ge_three x
      have hl_nf := h_no_fix_thru_x l hxl
      have htx_n_l : ¬ Q.inc tx l := hnoncol l hxl
      -- Apply GQ axiom to (tx, l): unique (y, k) with y ∈ l, tx ∈ k, y ∈ k
      obtain ⟨y, k, hyl, htxk, hyk, huniq_txl⟩ := Q.gq_axiom tx l htx_n_l
      have hk_nf := h_no_fix_thru_tx k htxk
      obtain ⟨ty, hty⟩ := hpt y
      by_cases hyfix : ty = y
      · -- y IS fixed!
        obtain ⟨tl, htl⟩ := hln l
        have httl : rc.tau.toFun (Sum.inr tl) = Sum.inr l := by rw [← htl, rc.tau_invol]
        have hy_tl : Q.inc y tl := hmap_inc (hyfix ▸ hty) htl hyl
        have htx_tl : Q.inc tx tl := hmap_inc htx htl hxl
        have hy_ne_x : y ≠ x := fun heq => hx_nf (heq ▸ (hyfix ▸ hty))
        -- Pick z ∈ l with z ≠ x and z ≠ y
        obtain ⟨a, b, c, hab, hac, hbc, hal, hbl, hcl⟩ := Q.line_ge_three l
        have ⟨z, hzl, hzx, hzy⟩ : ∃ z : P, Q.inc z l ∧ z ≠ x ∧ z ≠ y := by
          by_cases hax : a = x
          · by_cases hby : b = y
            · exact ⟨c, hcl, fun h => hac (hax.trans h.symm), fun h => hbc (hby.trans h.symm)⟩
            · exact ⟨b, hbl, fun h => hab (hax.trans h.symm), hby⟩
          · by_cases hay : a = y
            · by_cases hbx : b = x
              · exact ⟨c, hcl, fun h => hbc (hbx.trans h.symm), fun h => hac (hay.trans h.symm)⟩
              · exact ⟨b, hbl, hbx, fun h => hab (hay.trans h.symm)⟩
            · exact ⟨a, hal, hax, hay⟩
        -- z is NOT fixed (else y and z are two fixed points on l => l is fixed!)
        have hz_nf : rc.tau.toFun (Sum.inl z) ≠ Sum.inl z := by
          intro hzfix
          have hz_tl : Q.inc z tl := hmap_inc hzfix htl hzl
          have heq := Q.pt_pair_unique_line hzy hzl hyl hz_tl hy_tl
          exact hl_nf (by rw [htl, ← heq])
        -- Pick a line l' through z with l' ≠ l
        obtain ⟨j1, j2, _, hj12, _, _, hzj1, hzj2, _⟩ := Q.pt_ge_three z
        have ⟨l', hzl', hl'_ne_l⟩ : ∃ l' : L, Q.inc z l' ∧ l' ≠ l := by
          by_cases h1 : j1 = l
          · exact ⟨j2, hzj2, fun h2 => hj12 (h1.trans h2.symm)⟩
          · exact ⟨j1, hzj1, h1⟩
        -- l' is NOT fixed (else z has two paths to tl: via l and via l')
        have hl'_nf : rc.tau.toFun (Sum.inr l') ≠ Sum.inr l' := by
          intro hl'fix
          obtain ⟨tz, htz⟩ := hpt z
          have htz_l' : Q.inc tz l' := hmap_inc htz hl'fix hzl'
          have htz_tl : Q.inc tz tl := hmap_inc htz htl hzl
          have hz_n_tl : ¬ Q.inc z tl := by
            intro hztl
            have heq := Q.pt_pair_unique_line hzy hzl hyl hztl hy_tl
            exact hl_nf (by rw [htl, ← heq])
          obtain ⟨_, _, _, _, _, huniq_ztl⟩ := Q.gq_axiom z tl hz_n_tl
          have h1 := huniq_ztl y l hy_tl hzl hyl
          have h2 := huniq_ztl tz l' htz_tl hzl' htz_l'
          exact hl'_ne_l (h2.2.trans h1.2.symm)
        -- tx ∉ l' (else tx has two paths to l: via tl-y and via l'-z)
        have htx_n_l' : ¬ Q.inc tx l' := by
          intro htxl'
          have h1 := huniq_txl y tl hyl htx_tl hy_tl
          have h2 := huniq_txl z l' hzl htxl' hzl'
          exact hzy (h2.1.trans h1.1.symm)
        -- Apply GQ axiom to (tx, l'): unique (w, k') with w ∈ l', tx ∈ k', w ∈ k'
        obtain ⟨w, k', hwl', htxk', hwk', _⟩ := Q.gq_axiom tx l' htx_n_l'
        have hk'_nf := h_no_fix_thru_tx k' htxk'
        -- Prove w is NOT fixed!
        have hw_nf : rc.tau.toFun (Sum.inl w) ≠ Sum.inl w := by
          intro hwfix
          obtain ⟨tk', htk'⟩ := hln k'
          have hw_tk' : Q.inc w tk' := hmap_inc hwfix htk' hwk'
          have hx_tk' : Q.inc x tk' := hmap_inc httx htk' htxk'
          have hwz : w ≠ z := fun heq => hz_nf (heq ▸ hwfix)
          have hw_n_l : ¬ Q.inc w l := fun hwl =>
            hl'_ne_l (Q.pt_pair_unique_line hwz hwl' hzl' hwl hzl)
          obtain ⟨_, _, _, _, _, huniq_wl⟩ := Q.gq_axiom w l hw_n_l
          have h1 := huniq_wl z l' hzl hwl' hzl'
          have h2 := huniq_wl x tk' hxl hw_tk' hx_tk'
          exact hzx (h1.1.trans h2.1.symm)
        -- 6-step walk in H - Fix(tau): x — l — z — l' — w — k' — tx!
        have w6 : WalkAvoid (IncGraph P L Q.inc) (fun s => rc.tau.toFun s = s)
            (Sum.inl x) (rc.tau.toFun (Sum.inl x)) := by
          rw [htx]
          exact WalkAvoid.cons hx_nf (adjPL hxl)
            (WalkAvoid.cons hl_nf (adjLP hzl)
              (WalkAvoid.cons hz_nf (adjPL hzl')
                (WalkAvoid.cons hl'_nf (adjLP hwl')
                  (WalkAvoid.cons hw_nf (adjPL hwk')
                    (WalkAvoid.cons hk'_nf (adjLP htxk') (WalkAvoid.nil htx_nf))))))
        exact no_reflection_cut_of_walk_to_image rc w6
      · -- y is NOT fixed! 4-step walk: x — l — y — k — tx!
        have hy_nf : rc.tau.toFun (Sum.inl y) ≠ Sum.inl y := by
          rw [hty]; intro h; exact hyfix (Sum.inl.inj h)
        have w4 : WalkAvoid (IncGraph P L Q.inc) (fun s => rc.tau.toFun s = s)
            (Sum.inl x) (rc.tau.toFun (Sum.inl x)) := by
          rw [htx]
          exact WalkAvoid.cons hx_nf (adjPL hxl)
            (WalkAvoid.cons hl_nf (adjLP hyl)
              (WalkAvoid.cons hy_nf (adjPL hyk)
                (WalkAvoid.cons hk_nf (adjLP htxk) (WalkAvoid.nil htx_nf))))
        exact no_reflection_cut_of_walk_to_image rc w4

end Theory4
