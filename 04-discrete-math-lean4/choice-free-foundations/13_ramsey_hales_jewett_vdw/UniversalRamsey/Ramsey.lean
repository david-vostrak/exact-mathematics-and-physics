-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  UniversalRamsey.Ramsey
  Pillar 1: Choice-free Init-only proofs of:
    - Universal 2-color Graph Ramsey Theorem with exact Erdos-Szekeres bound
      R(s, t) <= binom (s + t - 2) (s - 1) for all s, t >= 1
    - Universal Multicolor Ramsey Theorem for all c >= 1 colors and all clique sizes k >= 1
    - General asymmetric multicolor Ramsey Theorem for arbitrary clique-size lists
-/
import UniversalRamsey.Combinatorics

namespace UniversalRamsey

/-- A strictly increasing list of vertices whose ordered edges all have color `b`. -/
def IsBoolClique (col : Nat → Nat → Bool) (b : Bool) (S : List Nat) : Prop :=
  List.Pairwise (· < ·) S ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → col u v = b

/-- A strictly increasing list of vertices whose ordered edges all have color `j`. -/
def IsMonoClique (col : Nat → Nat → Nat) (j : Nat) (S : List Nat) : Prop :=
  List.Pairwise (· < ·) S ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → col u v = j

/-- Helper: prepending a vertex `v` smaller than all of `S` with uniform color `b`
    extends a monochromatic clique. -/
theorem isBoolClique_cons {col : Nat → Nat → Bool} {b : Bool} {v : Nat} {S : List Nat}
    (hS : IsBoolClique col b S)
    (hlt : ∀ x ∈ S, v < x)
    (hcol : ∀ x ∈ S, col v x = b) :
    IsBoolClique col b (v :: S) := by
  refine ⟨List.pairwise_cons.mpr ⟨hlt, hS.1⟩, ?_⟩
  intro x hx y hy hxy
  rcases List.mem_cons.mp hx with rfl | hxS
  · rcases List.mem_cons.mp hy with rfl | hyS
    · exact absurd hxy (Nat.lt_irrefl _)
    · exact hcol y hyS
  · rcases List.mem_cons.mp hy with rfl | hyS
    · exact absurd (Nat.lt_trans (hlt x hxS) hxy) (Nat.lt_irrefl _)
    · exact hS.2 x hxS y hyS hxy

/-- Universal 2-Color Graph Ramsey Theorem on any strictly increasing vertex list `V`,
    with the exact binomial bound `binom (s + t - 2) (s - 1)`. -/
theorem ramsey_two_color_list :
    ∀ (s t : Nat) (hs : 1 ≤ s) (ht : 1 ≤ t)
      (col : Nat → Nat → Bool) (V : List Nat),
      List.Pairwise (· < ·) V →
      binom (s + t - 2) (s - 1) ≤ V.length →
      (∃ S : List Nat, (∀ x ∈ S, x ∈ V) ∧ S.length = s ∧ IsBoolClique col true S) ∨
      (∃ T : List Nat, (∀ x ∈ T, x ∈ V) ∧ T.length = t ∧ IsBoolClique col false T)
  | 0, _, hs, _, _, _, _, _ => absurd hs (by omega)
  | _, 0, _, ht, _, _, _, _ => absurd ht (by omega)
  | 1, t + 1, _, _, col, V, _, hlen => by
      have hpos : 1 ≤ V.length := by
        have hb : binom (1 + (t + 1) - 2) (1 - 1) = 1 := by
          simp only [Nat.sub_self, binom_zero_right]
        omega
      cases V with
      | nil => simp at hpos
      | cons v vs =>
          left
          refine ⟨[v], ?_, rfl, List.Pairwise.cons (by intro y hy; cases hy) List.Pairwise.nil, ?_⟩
          · intro x hx
            simp only [List.mem_singleton] at hx
            subst hx
            exact List.mem_cons_self
          · intro x hx y hy hxy
            simp only [List.mem_singleton] at hx hy
            subst hx; subst hy
            exact absurd hxy (Nat.lt_irrefl _)
  | s + 2, 1, _, _, col, V, _, hlen => by
      have hpos : 1 ≤ V.length := by
        have hb : binom (s + 2 + 1 - 2) (s + 2 - 1) = 1 := by
          have heq1 : s + 2 + 1 - 2 = s + 1 := by omega
          have heq2 : s + 2 - 1 = s + 1 := by omega
          rw [heq1, heq2, binom_self]
        omega
      cases V with
      | nil => simp at hpos
      | cons v vs =>
          right
          refine ⟨[v], ?_, rfl, List.Pairwise.cons (by intro y hy; cases hy) List.Pairwise.nil, ?_⟩
          · intro x hx
            simp only [List.mem_singleton] at hx
            subst hx
            exact List.mem_cons_self
          · intro x hx y hy hxy
            simp only [List.mem_singleton] at hx hy
            subst hx; subst hy
            exact absurd hxy (Nat.lt_irrefl _)
  | s + 2, t + 2, _, _, col, V, hpair, hlen => by
      have hA_eq : binom ((s + 1) + (t + 2) - 2) ((s + 1) - 1) = binom (s + t + 1) s := by
        have h1 : (s + 1) + (t + 2) - 2 = s + t + 1 := by omega
        have h2 : (s + 1) - 1 = s := by omega
        rw [h1, h2]
      have hB_eq : binom ((s + 2) + (t + 1) - 2) ((s + 2) - 1) = binom (s + t + 1) (s + 1) := by
        have h1 : (s + 2) + (t + 1) - 2 = s + t + 1 := by omega
        have h2 : (s + 2) - 1 = s + 1 := by omega
        rw [h1, h2]
      have hAB_eq : binom ((s + 2) + (t + 2) - 2) ((s + 2) - 1) =
          binom (s + t + 1) s + binom (s + t + 1) (s + 1) := by
        have h1 : (s + 2) + (t + 2) - 2 = (s + t + 1) + 1 := by omega
        have h2 : (s + 2) - 1 = s + 1 := by omega
        rw [h1, h2, binom_succ_succ]
      have hA_pos : 1 ≤ binom (s + t + 1) s := binom_pos (by omega)
      have hB_pos : 1 ≤ binom (s + t + 1) (s + 1) := binom_pos (by omega)
      cases V with
      | nil =>
          simp only [List.length] at hlen
          exfalso; omega
      | cons v rest =>
          rcases List.pairwise_cons.mp hpair with ⟨hv_lt, hrest_pair⟩
          simp only [List.length_cons] at hlen
          have hrest_len : binom (s + t + 1) s + binom (s + t + 1) (s + 1) - 1 ≤ rest.length := by
            omega
          let R := rest.filter (fun u => col v u)
          let B := rest.filter (fun u => !col v u)
          cases pigeonhole_filter_binary (fun u => col v u) rest
              (binom (s + t + 1) s) (binom (s + t + 1) (s + 1)) hA_pos hB_pos hrest_len with
          | inl hR =>
              have hR_pair : List.Pairwise (· < ·) R := pairwise_filter _ hrest_pair
              have hR_bound : binom ((s + 1) + (t + 2) - 2) ((s + 1) - 1) ≤ R.length := by
                rw [hA_eq]; exact hR
              cases ramsey_two_color_list (s + 1) (t + 2) (by omega) (by omega) col R hR_pair hR_bound with
              | inl hRed =>
                  rcases hRed with ⟨S, hSR, hSlen, hSclq⟩
                  left
                  refine ⟨v :: S, ?_, by simp [hSlen], ?_⟩
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | hxS
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem v (List.mem_filter.mp (hSR x hxS)).1
                  · refine isBoolClique_cons hSclq ?_ ?_
                    · intro x hx
                      exact hv_lt x (List.mem_filter.mp (hSR x hx)).1
                    · intro x hx
                      exact (List.mem_filter.mp (hSR x hx)).2
              | inr hBlue =>
                  rcases hBlue with ⟨T, hTR, hTlen, hTclq⟩
                  right
                  refine ⟨T, ?_, hTlen, hTclq⟩
                  intro x hx
                  exact List.mem_cons_of_mem v (List.mem_filter.mp (hTR x hx)).1
          | inr hB =>
              have hB_pair : List.Pairwise (· < ·) B := pairwise_filter _ hrest_pair
              have hB_bound : binom ((s + 2) + (t + 1) - 2) ((s + 2) - 1) ≤ B.length := by
                rw [hB_eq]; exact hB
              cases ramsey_two_color_list (s + 2) (t + 1) (by omega) (by omega) col B hB_pair hB_bound with
              | inl hRed =>
                  rcases hRed with ⟨S, hSB, hSlen, hSclq⟩
                  left
                  refine ⟨S, ?_, hSlen, hSclq⟩
                  intro x hx
                  exact List.mem_cons_of_mem v (List.mem_filter.mp (hSB x hx)).1
              | inr hBlue =>
                  rcases hBlue with ⟨T, hTB, hTlen, hTclq⟩
                  right
                  refine ⟨v :: T, ?_, by simp [hTlen], ?_⟩
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | hxT
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem v (List.mem_filter.mp (hTB x hxT)).1
                  · refine isBoolClique_cons hTclq ?_ ?_
                    · intro x hx
                      exact hv_lt x (List.mem_filter.mp (hTB x hx)).1
                    · intro x hx
                      have hnot : (!col v x) = true := (List.mem_filter.mp (hTB x hx)).2
                      cases hcvx : col v x with
                      | false => rfl
                      | true => simp [hcvx] at hnot
termination_by s t => s + t

/-- **THEOREM 1A — Universal Two-Color Graph Ramsey Theorem (`ramsey_two_color_binom`):**
    For all `s, t >= 1` and every `N >= binom (s + t - 2) (s - 1)`, every 2-coloring of
    the edges of `K_N` contains a monochromatic red `K_s` or a monochromatic blue `K_t`. -/
theorem ramsey_two_color_binom (s t N : Nat) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hN : binom (s + t - 2) (s - 1) ≤ N) (col : Nat → Nat → Bool) :
    (∃ S : List Nat, (∀ x ∈ S, x < N) ∧ S.length = s ∧ IsBoolClique col true S) ∨
    (∃ T : List Nat, (∀ x ∈ T, x < N) ∧ T.length = t ∧ IsBoolClique col false T) := by
  have hlen : binom (s + t - 2) (s - 1) ≤ (List.range N).length := by
    rw [List.length_range]; exact hN
  cases ramsey_two_color_list s t hs ht col (List.range N) (pairwise_lt_range N) hlen with
  | inl hRed =>
      rcases hRed with ⟨S, hSm, hSlen, hSclq⟩
      exact Or.inl ⟨S, fun x hx => List.mem_range.mp (hSm x hx), hSlen, hSclq⟩
  | inr hBlue =>
      rcases hBlue with ⟨T, hTm, hTlen, hTclq⟩
      exact Or.inr ⟨T, fun x hx => List.mem_range.mp (hTm x hx), hTlen, hTclq⟩

/-- Symmetric-coloring corollary: if `col u v = col v u`, then every pair of distinct
    vertices in the monochromatic clique has the same color regardless of order. -/
theorem ramsey_two_color_symm (s t N : Nat) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hN : binom (s + t - 2) (s - 1) ≤ N) (col : Nat → Nat → Bool)
    (hsymm : ∀ u v, col u v = col v u) :
    (∃ S : List Nat, (∀ x ∈ S, x < N) ∧ S.length = s ∧ List.Pairwise (· < ·) S ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → col u v = true) ∨
    (∃ T : List Nat, (∀ x ∈ T, x < N) ∧ T.length = t ∧ List.Pairwise (· < ·) T ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → col u v = false) := by
  cases ramsey_two_color_binom s t N hs ht hN col with
  | inl hRed =>
      rcases hRed with ⟨S, hSlt, hSlen, hSp, hSc⟩
      left
      refine ⟨S, hSlt, hSlen, hSp, ?_⟩
      intro u hu v hv hne
      cases Nat.lt_or_gt_of_ne hne with
      | inl hlt => exact hSc u hu v hv hlt
      | inr hgt => rw [hsymm]; exact hSc v hv u hu hgt
  | inr hBlue =>
      rcases hBlue with ⟨T, hTlt, hTlen, hTp, hTc⟩
      right
      refine ⟨T, hTlt, hTlen, hTp, ?_⟩
      intro u hu v hv hne
      cases Nat.lt_or_gt_of_ne hne with
      | inl hlt => exact hTc u hu v hv hlt
      | inr hgt => rw [hsymm]; exact hTc v hv u hu hgt

/-- Computable multicolor Ramsey bound `R_c(k)` defined recursively via binomial bounds. -/
def ramseyMulti : Nat → Nat → Nat
  | 0, _ => 1
  | 1, k => k
  | c + 2, k => binom (k + ramseyMulti (c + 1) k - 2) (k - 1)

theorem ramseyMulti_pos : ∀ (c k : Nat), 1 ≤ c → 1 ≤ k → 1 ≤ ramseyMulti c k
  | 0, _, hc, _ => absurd hc (by omega)
  | 1, k, _, hk => hk
  | c + 2, k, _, hk => by
      have ih : 1 ≤ ramseyMulti (c + 1) k := ramseyMulti_pos (c + 1) k (by omega) hk
      simp only [ramseyMulti]
      exact binom_pos (by omega)

/-- Helper: `List.take k V` preserves `List.Pairwise (· < ·)`. -/
theorem pairwise_take {α : Type u} {R : α → α → Prop} :
    ∀ (k : Nat) {L : List α}, List.Pairwise R L → List.Pairwise R (L.take k)
  | 0, _, _ => List.Pairwise.nil
  | _ + 1, [], _ => List.Pairwise.nil
  | k + 1, _ :: _, List.Pairwise.cons hx hxs =>
      List.Pairwise.cons (fun y hy => hx y (List.mem_of_mem_take hy)) (pairwise_take k hxs)

/-- Multicolor Graph Ramsey Theorem on any strictly increasing vertex list `V`. -/
theorem ramsey_multicolor_list :
    ∀ (c k : Nat), 1 ≤ c → 1 ≤ k →
      ∀ (col : Nat → Nat → Nat) (V : List Nat),
      List.Pairwise (· < ·) V →
      (∀ u ∈ V, ∀ v ∈ V, u < v → col u v < c) →
      ramseyMulti c k ≤ V.length →
      ∃ j : Nat, j < c ∧ ∃ S : List Nat,
        (∀ x ∈ S, x ∈ V) ∧ S.length = k ∧ IsMonoClique col j S
  | 0, _, hc, _, _, _, _, _, _ => absurd hc (by omega)
  | 1, k, _, _, col, V, hpair, hcol, hlen => by
      simp only [ramseyMulti] at hlen
      refine ⟨0, Nat.zero_lt_one, V.take k, ?_, ?_, pairwise_take k hpair, ?_⟩
      · intro x hx; exact List.mem_of_mem_take hx
      · rw [List.length_take]; omega
      · intro u hu v hv huv
        have hlt := hcol u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv) huv
        omega
  | c + 2, k, _, hk, col, V, hpair, hcol, hlen => by
      simp only [ramseyMulti] at hlen
      let t := ramseyMulti (c + 1) k
      have ht : 1 ≤ t := ramseyMulti_pos (c + 1) k (by omega) hk
      let col2 : Nat → Nat → Bool := fun u v => decide (col u v = 0)
      cases ramsey_two_color_list k t hk ht col2 V hpair hlen with
      | inl hRed =>
          rcases hRed with ⟨S, hSV, hSlen, hSp, hSc⟩
          refine ⟨0, Nat.zero_lt_succ _, S, hSV, hSlen, hSp, ?_⟩
          intro u hu v hv huv
          exact of_decide_eq_true (hSc u hu v hv huv)
      | inr hBlue =>
          rcases hBlue with ⟨T, hTV, hTlen, hTp, hTc⟩
          let col' : Nat → Nat → Nat := fun u v => col u v - 1
          have hcol' : ∀ u ∈ T, ∀ v ∈ T, u < v → col' u v < c + 1 := by
            intro u hu v hv huv
            have hlt : col u v < c + 2 := hcol u (hTV u hu) v (hTV v hv) huv
            have hne0 : col u v ≠ 0 := by
              have hf : decide (col u v = 0) = false := hTc u hu v hv huv
              exact of_decide_eq_false hf
            dsimp only [col']
            omega
          have hTbound : ramseyMulti (c + 1) k ≤ T.length := by rw [hTlen]; exact Nat.le_refl t
          rcases ramsey_multicolor_list (c + 1) k (by omega) hk col' T hTp hcol' hTbound with
            ⟨j', hj', S, hST, hSlen, hSp, hSc⟩
          refine ⟨j' + 1, by omega, S, fun x hx => hTV x (hST x hx), hSlen, hSp, ?_⟩
          intro u hu v hv huv
          have hsub : col u v - 1 = j' := hSc u hu v hv huv
          have hne0 : col u v ≠ 0 :=
            of_decide_eq_false (hTc u (hST u hu) v (hST v hv) huv)
          omega

/-- **THEOREM 1B — Universal Multicolor Ramsey Theorem (`ramsey_multicolor_all`):**
    For all `c >= 1`, `k >= 1`, and `N >= ramseyMulti c k`, every `c`-coloring of the edges
    of `K_N` contains a monochromatic `K_k`. -/
theorem ramsey_multicolor_all (c k N : Nat) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hN : ramseyMulti c k ≤ N) (col : Nat → Nat → Nat)
    (hcol : ∀ u v, u < v → v < N → col u v < c) :
    ∃ j : Nat, j < c ∧ ∃ S : List Nat,
      (∀ x ∈ S, x < N) ∧ S.length = k ∧ IsMonoClique col j S := by
  have hcolV : ∀ u ∈ List.range N, ∀ v ∈ List.range N, u < v → col u v < c := by
    intro u _ v hv huv
    exact hcol u v huv (List.mem_range.mp hv)
  have hlen : ramseyMulti c k ≤ (List.range N).length := by
    rw [List.length_range]; exact hN
  rcases ramsey_multicolor_list c k hc hk col (List.range N) (pairwise_lt_range N) hcolV hlen with
    ⟨j, hj, S, hSm, hSlen, hSclq⟩
  exact ⟨j, hj, S, fun x hx => List.mem_range.mp (hSm x hx), hSlen, hSclq⟩

/-- Asymmetric multicolor Ramsey bound `R(k_1, ..., k_c)` for arbitrary clique sizes. -/
def ramseyMultiAsym : List Nat → Nat
  | [] => 1
  | [k] => k
  | k :: k2 :: ks => binom (k + ramseyMultiAsym (k2 :: ks) - 2) (k - 1)

theorem ramseyMultiAsym_pos : ∀ (ks : List Nat), (∀ k ∈ ks, 1 ≤ k) → 1 ≤ ramseyMultiAsym ks
  | [], _ => Nat.le_refl 1
  | [k], hk => hk k List.mem_cons_self
  | k :: k2 :: ks, hk => by
      have hk1 : 1 ≤ k := hk k List.mem_cons_self
      have htail : 1 ≤ ramseyMultiAsym (k2 :: ks) :=
        ramseyMultiAsym_pos (k2 :: ks) (fun x hx => hk x (List.mem_cons_of_mem k hx))
      simp only [ramseyMultiAsym]
      exact binom_pos (by omega)

/-- Asymmetric Multicolor Ramsey Theorem on a strictly increasing vertex list `V`. -/
theorem ramsey_multicolor_asym_list :
    ∀ (ks : List Nat), ks ≠ [] → (∀ k ∈ ks, 1 ≤ k) →
      ∀ (col : Nat → Nat → Nat) (V : List Nat),
        List.Pairwise (· < ·) V →
        (∀ u ∈ V, ∀ v ∈ V, u < v → col u v < ks.length) →
        ramseyMultiAsym ks ≤ V.length →
        ∃ j : Fin ks.length, ∃ S : List Nat,
          (∀ x ∈ S, x ∈ V) ∧ S.length = ks[j.val] ∧ IsMonoClique col j.val S
  | [], hne, _, _, _, _, _, _ => absurd rfl hne
  | [k], _, _, col, V, hpair, hcol, hlen => by
      simp only [ramseyMultiAsym] at hlen
      refine ⟨⟨0, Nat.zero_lt_one⟩, V.take k, ?_, ?_, pairwise_take k hpair, ?_⟩
      · intro x hx; exact List.mem_of_mem_take hx
      · rw [List.length_take]; simp only [List.getElem_cons_zero]; omega
      · intro u hu v hv huv
        have hlt := hcol u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv) huv
        simp only [List.length_singleton] at hlt
        change col u v = 0
        omega
  | k :: k2 :: ks, _, hks, col, V, hpair, hcol, hlen => by
      simp only [ramseyMultiAsym] at hlen
      have hk : 1 ≤ k := hks k List.mem_cons_self
      have htail_pos : ∀ x ∈ k2 :: ks, 1 ≤ x := fun x hx => hks x (List.mem_cons_of_mem k hx)
      let t := ramseyMultiAsym (k2 :: ks)
      have ht : 1 ≤ t := ramseyMultiAsym_pos (k2 :: ks) htail_pos
      let col2 : Nat → Nat → Bool := fun u v => decide (col u v = 0)
      cases ramsey_two_color_list k t hk ht col2 V hpair hlen with
      | inl hRed =>
          rcases hRed with ⟨S, hSV, hSlen, hSp, hSc⟩
          refine ⟨⟨0, Nat.zero_lt_succ _⟩, S, hSV, by simp [hSlen], hSp, ?_⟩
          intro u hu v hv huv
          exact of_decide_eq_true (hSc u hu v hv huv)
      | inr hBlue =>
          rcases hBlue with ⟨T, hTV, hTlen, hTp, hTc⟩
          let col' : Nat → Nat → Nat := fun u v => col u v - 1
          have hcol' : ∀ u ∈ T, ∀ v ∈ T, u < v → col' u v < (k2 :: ks).length := by
            intro u hu v hv huv
            have hlt := hcol u (hTV u hu) v (hTV v hv) huv
            have hne0 : col u v ≠ 0 := of_decide_eq_false (hTc u hu v hv huv)
            simp only [List.length_cons] at hlt ⊢
            dsimp only [col']
            omega
          have hTbound : ramseyMultiAsym (k2 :: ks) ≤ T.length := by rw [hTlen]; exact Nat.le_refl t
          rcases ramsey_multicolor_asym_list (k2 :: ks) (by intro h; cases h) htail_pos
            col' T hTp hcol' hTbound with ⟨j', S, hST, hSlen, hSp, hSc⟩
          refine ⟨⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩, S,
            fun x hx => hTV x (hST x hx), by simp [hSlen], hSp, ?_⟩
          intro u hu v hv huv
          have hsub : col u v - 1 = j'.val := hSc u hu v hv huv
          have hne0 : col u v ≠ 0 := of_decide_eq_false (hTc u (hST u hu) v (hST v hv) huv)
          change col u v = j'.val + 1
          omega

/-- **THEOREM 1C — Asymmetric Multicolor Ramsey Theorem (`ramsey_multicolor_asym`):**
    For any non-empty list of target clique sizes `ks = [k_0, ..., k_{c-1}]` (`k_i >= 1`),
    every `c`-coloring of `K_N` (`N >= ramseyMultiAsym ks`) contains a color-`j` clique
    of size `k_j`. -/
theorem ramsey_multicolor_asym (ks : List Nat) (hne : ks ≠ []) (hks : ∀ k ∈ ks, 1 ≤ k)
    (N : Nat) (hN : ramseyMultiAsym ks ≤ N)
    (col : Nat → Nat → Nat) (hcol : ∀ u v, u < v → v < N → col u v < ks.length) :
    ∃ j : Fin ks.length, ∃ S : List Nat,
      (∀ x ∈ S, x < N) ∧ S.length = ks[j.val] ∧ IsMonoClique col j.val S := by
  have hcolV : ∀ u ∈ List.range N, ∀ v ∈ List.range N, u < v → col u v < ks.length :=
    fun u _ v hv huv => hcol u v huv (List.mem_range.mp hv)
  have hlen : ramseyMultiAsym ks ≤ (List.range N).length := by rw [List.length_range]; exact hN
  rcases ramsey_multicolor_asym_list ks hne hks col (List.range N) (pairwise_lt_range N) hcolV hlen with
    ⟨j, S, hSm, hSlen, hSclq⟩
  exact ⟨j, S, fun x hx => List.mem_range.mp (hSm x hx), hSlen, hSclq⟩

end UniversalRamsey
