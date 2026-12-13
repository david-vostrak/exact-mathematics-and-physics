-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-
  Pillar 3: Universal Constructive Mycielski Theorem for ALL k ≥ 2.
  Defines the Mycielskian operator `mycielski : SimpleGraph n → SimpleGraph (2 * n + 1)`
  and proves by induction for ALL k ≥ 2:
    - Triangle-freeness (`mycielski_triangle_free_all_k`, ω(M_k) = 2)
    - Chromatic lower bound (`mycielski_no_k_coloring`, `mycielski_chromatic_lower_bound_all_k`)
    - Chromatic upper bound (`mycielski_coloring_step`, `mycielski_chromatic_upper_bound_all_k`)
    - Exact chromatic number χ(M_k) = k and exact order |V(M_k)| = 3 * 2^(k-2) - 1.
  Pure Init-only constructive Lean 4; no external libraries or choice axioms.
-/
import GraphColoring.Graph

namespace GraphColoring

/-- Adjacency function of the Mycielskian `μ(G)` on `Fin (2 * n + 1)`:
    - `0 .. n-1`: original vertices `V`
    - `n .. 2*n-1`: shadow vertices `U`
    - `2*n`: apex vertex `w` adjacent to all of `U`. -/
def mycielskiAdj {n : Nat} (G : SimpleGraph n) (u v : Fin (2 * n + 1)) : Bool :=
  if hu : u.val < n then
    if hv : v.val < n then
      G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else if hv2 : v.val < 2 * n then
      G.adj ⟨u.val, hu⟩ ⟨v.val - n, by omega⟩
    else
      false
  else if hu2 : u.val < 2 * n then
    if hv : v.val < n then
      G.adj ⟨u.val - n, by omega⟩ ⟨v.val, hv⟩
    else if hv2 : v.val < 2 * n then
      false
    else
      true
  else
    if hv : v.val < n then
      false
    else if hv2 : v.val < 2 * n then
      true
    else
      false

/-- The Mycielskian graph `μ(G)` on `2 * n + 1` vertices. -/
def mycielski {n : Nat} (G : SimpleGraph n) : SimpleGraph (2 * n + 1) where
  adj := mycielskiAdj G
  loopless u := by
    unfold mycielskiAdj
    by_cases hu : u.val < n
    · simp [hu, G.loopless]
    · by_cases hu2 : u.val < 2 * n
      · simp [hu, hu2]
      · simp [hu, hu2]
  symm u v := by
    unfold mycielskiAdj
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp [hu, hv, G.symm]
    · by_cases hv2 : v.val < 2 * n
      · simp [hu, hv, hv2, G.symm]
      · simp [hu, hv, hv2]
    · by_cases hu2 : u.val < 2 * n
      · simp [hu, hu2, hv, G.symm]
      · simp [hu, hu2, hv]
    · by_cases hu2 : u.val < 2 * n <;> by_cases hv2 : v.val < 2 * n
      · simp [hu, hu2, hv, hv2]
      · simp [hu, hu2, hv, hv2]
      · simp [hu, hu2, hv, hv2]
      · simp [hu, hu2, hv, hv2]

/-- **Triangle-Freeness Preservation:** If `G` is triangle-free, then `μ(G)` is triangle-free. -/
theorem mycielski_triangle_free {n : Nat} {G : SimpleGraph n} (htf : TriangleFree G) :
    TriangleFree (mycielski G) := by
  intro u v w huv hvw
  change mycielskiAdj G u v = true at huv
  change mycielskiAdj G v w = true at hvw
  change mycielskiAdj G u w = false
  unfold mycielskiAdj at huv hvw ⊢
  by_cases hu : u.val < n
  · simp only [hu, dite_true] at huv ⊢
    by_cases hv : v.val < n
    · simp only [hv, dite_true] at huv hvw
      by_cases hw : w.val < n
      · simp only [hw, dite_true] at hvw ⊢
        exact htf ⟨u.val, hu⟩ ⟨v.val, hv⟩ ⟨w.val, hw⟩ huv hvw
      · simp only [hw, dite_false] at hvw ⊢
        by_cases hw2 : w.val < 2 * n
        · simp only [hw2, dite_true] at hvw ⊢
          exact htf ⟨u.val, hu⟩ ⟨v.val, hv⟩ ⟨w.val - n, by omega⟩ huv hvw
        · simp only [hw2, dite_false]
    · simp only [hv, dite_false] at huv hvw
      by_cases hv2 : v.val < 2 * n
      · simp only [hv2, dite_true] at huv hvw
        by_cases hw : w.val < n
        · simp only [hw, dite_true] at hvw ⊢
          exact htf ⟨u.val, hu⟩ ⟨v.val - n, by omega⟩ ⟨w.val, hw⟩ huv hvw
        · simp only [hw, dite_false] at hvw ⊢
          by_cases hw2 : w.val < 2 * n
          · simp only [hw2, dite_true] at hvw
            exact False.elim (Bool.false_ne_true hvw)
          · simp only [hw2, dite_false]
      · simp only [hv2, dite_false] at huv
        exact False.elim (Bool.false_ne_true huv)
  · simp only [hu, dite_false] at huv ⊢
    by_cases hu2 : u.val < 2 * n
    · simp only [hu2, dite_true] at huv ⊢
      by_cases hv : v.val < n
      · simp only [hv, dite_true] at huv hvw
        by_cases hw : w.val < n
        · simp only [hw, dite_true] at hvw ⊢
          exact htf ⟨u.val - n, by omega⟩ ⟨v.val, hv⟩ ⟨w.val, hw⟩ huv hvw
        · simp only [hw, dite_false] at hvw ⊢
          by_cases hw2 : w.val < 2 * n
          · simp only [hw2, dite_true]
          · simp only [hw2, dite_false] at hvw
            exact False.elim (Bool.false_ne_true hvw)
      · simp only [hv, dite_false] at huv hvw
        by_cases hv2 : v.val < 2 * n
        · simp only [hv2, dite_true] at huv
          exact False.elim (Bool.false_ne_true huv)
        · simp only [hv2, dite_false] at hvw
          by_cases hw : w.val < n
          · simp only [hw, dite_true] at hvw
            exact False.elim (Bool.false_ne_true hvw)
          · simp only [hw, dite_false] at hvw ⊢
            by_cases hw2 : w.val < 2 * n
            · simp only [hw2, dite_true]
            · simp only [hw2, dite_false] at hvw
              exact False.elim (Bool.false_ne_true hvw)
    · simp only [hu2, dite_false] at huv ⊢
      by_cases hv : v.val < n
      · simp only [hv, dite_true] at huv
        exact False.elim (Bool.false_ne_true huv)
      · simp only [hv, dite_false] at huv hvw
        by_cases hv2 : v.val < 2 * n
        · simp only [hv2, dite_true] at hvw
          by_cases hw : w.val < n
          · simp only [hw, dite_true]
          · simp only [hw, dite_false] at hvw ⊢
            by_cases hw2 : w.val < 2 * n
            · simp only [hw2, dite_true] at hvw
              exact False.elim (Bool.false_ne_true hvw)
            · simp only [hw2, dite_false]
        · simp only [hv2, dite_false] at huv
          exact False.elim (Bool.false_ne_true huv)

/-- `μ(G)` always contains an edge whenever `G` has at least one vertex (`u_0 ~ w`). -/
theorem mycielski_has_edge {n : Nat} (G : SimpleGraph n) (hn : 0 < n) :
    HasEdge (mycielski G) := by
  refine ⟨⟨n, by omega⟩, ⟨2 * n, by omega⟩, ?_⟩
  change mycielskiAdj G ⟨n, by omega⟩ ⟨2 * n, by omega⟩ = true
  unfold mycielskiAdj
  have h1 : ¬ (n < n) := by omega
  have h2 : n < 2 * n := by omega
  have h3 : ¬ (2 * n < n) := by omega
  have h4 : ¬ (2 * n < 2 * n) := by omega
  simp [h1, h2, h3, h4]

/-- **Chromatic Upper Bound Step:** Any proper `c`-coloring of `G` extends constructively
    to a proper `(c + 1)`-coloring of `μ(G)`. -/
def mycielskiExtendColoring {n c : Nat} {G : SimpleGraph n} (f : Fin n → Fin c)
    (hf : IsProperColoring G f) :
    { f' : Fin (2 * n + 1) → Fin (c + 1) // IsProperColoring (mycielski G) f' } :=
  let f' : Fin (2 * n + 1) → Fin (c + 1) := fun x =>
    if hx : x.val < n then ⟨(f ⟨x.val, hx⟩).val, by omega⟩
    else if hx2 : x.val < 2 * n then ⟨(f ⟨x.val - n, by omega⟩).val, by omega⟩
    else ⟨c, Nat.lt_succ_self c⟩
  ⟨f', by
    intro u v huv
    change mycielskiAdj G u v = true at huv
    unfold mycielskiAdj at huv
    simp only [f']
    by_cases hu : u.val < n
    · simp only [hu, dite_true] at huv ⊢
      by_cases hv : v.val < n
      · simp only [hv, dite_true] at huv ⊢
        intro heq
        have hval := congrArg Fin.val heq
        dsimp at hval
        exact hf ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv (Fin.ext hval)
      · simp only [hv, dite_false] at huv ⊢
        by_cases hv2 : v.val < 2 * n
        · simp only [hv2, dite_true] at huv ⊢
          intro heq
          have hval := congrArg Fin.val heq
          dsimp at hval
          exact hf ⟨u.val, hu⟩ ⟨v.val - n, by omega⟩ huv (Fin.ext hval)
        · simp only [hv2, dite_false] at huv
          exact False.elim (Bool.false_ne_true huv)
    · simp only [hu, dite_false] at huv ⊢
      by_cases hu2 : u.val < 2 * n
      · simp only [hu2, dite_true] at huv ⊢
        by_cases hv : v.val < n
        · simp only [hv, dite_true] at huv ⊢
          intro heq
          have hval := congrArg Fin.val heq
          dsimp at hval
          exact hf ⟨u.val - n, by omega⟩ ⟨v.val, hv⟩ huv (Fin.ext hval)
        · simp only [hv, dite_false] at huv ⊢
          by_cases hv2 : v.val < 2 * n
          · simp only [hv2, dite_true] at huv
            exact False.elim (Bool.false_ne_true huv)
          · simp only [hv2, dite_false]
            intro heq
            have hval := congrArg Fin.val heq
            dsimp at hval
            have hlt := (f ⟨u.val - n, by omega⟩).isLt
            omega
      · simp only [hu2, dite_false] at huv ⊢
        by_cases hv : v.val < n
        · simp only [hv, dite_true] at huv
          exact False.elim (Bool.false_ne_true huv)
        · simp only [hv, dite_false] at huv ⊢
          by_cases hv2 : v.val < 2 * n
          · simp only [hv2, dite_true]
            intro heq
            have hval := congrArg Fin.val heq
            dsimp at hval
            have hlt := (f ⟨v.val - n, by omega⟩).isLt
            omega
          · simp only [hv2, dite_false] at huv
            exact False.elim (Bool.false_ne_true huv)⟩

theorem mycielski_coloring_step {n c : Nat} {G : SimpleGraph n}
    (h : HasProperColoring G c) : HasProperColoring (mycielski G) (c + 1) := by
  obtain ⟨f, hf⟩ := h
  let ⟨f', hf'⟩ := mycielskiExtendColoring f hf
  exact ⟨f', hf'⟩

/-- Constructive injective projection `Fin (c + 1) \ {a} → Fin c`. -/
def dropColor {c : Nat} (a x : Fin (c + 1)) (hne : x ≠ a) : Fin c :=
  if h : x.val < a.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne_v : x.val ≠ a.val := fun hv => hne (Fin.ext hv)
      omega⟩

theorem dropColor_inj {c : Nat} {a x y : Fin (c + 1)} {hx : x ≠ a} {hy : y ≠ a}
    (heq : dropColor a x hx = dropColor a y hy) : x = y := by
  unfold dropColor at heq
  have hxne : x.val ≠ a.val := fun hv => hx (Fin.ext hv)
  have hyne : y.val ≠ a.val := fun hv => hy (Fin.ext hv)
  split at heq <;> split at heq <;>
    (have hv := congrArg Fin.val heq; dsimp at hv; apply Fin.ext; omega)

/-- **Chromatic Lower Bound Step (Choice-Free Recoloring):**
    If `μ(G)` admits a proper `(c + 1)`-coloring, then `G` admits a constructive
    proper `c`-coloring (replacing the apex color on `V` by shadow vertex colors). -/
def mycielskiProjectColoring {n c : Nat} {G : SimpleGraph n}
    (f : Fin (2 * n + 1) → Fin (c + 1)) (hf : IsProperColoring (mycielski G) f) :
    { g : Fin n → Fin c // IsProperColoring G g } :=
  let apex : Fin (2 * n + 1) := ⟨2 * n, by omega⟩
  let a : Fin (c + 1) := f apex
  let orig (i : Fin n) : Fin (2 * n + 1) := ⟨i.val, by omega⟩
  let shad (i : Fin n) : Fin (2 * n + 1) := ⟨n + i.val, by omega⟩
  have hshad_ne : ∀ i : Fin n, f (shad i) ≠ a := by
    intro i
    apply hf (shad i) apex
    change mycielskiAdj G (shad i) apex = true
    unfold mycielskiAdj
    have h1 : ¬ ((shad i).val < n) := by dsimp [shad]; omega
    have h2 : (shad i).val < 2 * n := by dsimp [shad]; omega
    have h3 : ¬ (apex.val < n) := by dsimp [apex]; omega
    have h4 : ¬ (apex.val < 2 * n) := by dsimp [apex]; omega
    simp [h1, h2, h3, h4]
  let gRaw (i : Fin n) : Fin (c + 1) :=
    if f (orig i) = a then f (shad i) else f (orig i)
  have hgRaw_ne : ∀ i : Fin n, gRaw i ≠ a := by
    intro i
    simp only [gRaw]
    split
    · exact hshad_ne i
    · rename_i hne; exact hne
  have horig_adj : ∀ i j : Fin n, G.adj i j = true → (mycielski G).adj (orig i) (orig j) = true := by
    intro i j hij
    change mycielskiAdj G (orig i) (orig j) = true
    unfold mycielskiAdj
    have hi : (orig i).val < n := i.isLt
    have hj : (orig j).val < n := j.isLt
    simp only [hi, hj, dite_true]
    exact hij
  have hshad_orig_adj : ∀ i j : Fin n, G.adj i j = true →
      (mycielski G).adj (shad i) (orig j) = true := by
    intro i j hij
    change mycielskiAdj G (shad i) (orig j) = true
    unfold mycielskiAdj
    have h1 : ¬ ((shad i).val < n) := by dsimp [shad]; omega
    have h2 : (shad i).val < 2 * n := by dsimp [shad]; omega
    have hj : (orig j).val < n := j.isLt
    simp only [h1, h2, hj, dite_false, dite_true]
    have hsub : (⟨(shad i).val - n, by omega⟩ : Fin n) = i := by
      apply Fin.ext; dsimp [shad]; omega
    rw [hsub]
    exact hij
  have hgRaw_proper : ∀ i j : Fin n, G.adj i j = true → gRaw i ≠ gRaw j := by
    intro i j hij
    simp only [gRaw]
    by_cases hi : f (orig i) = a <;> by_cases hj : f (orig j) = a
    · exfalso
      exact hf (orig i) (orig j) (horig_adj i j hij) (hi.trans hj.symm)
    · simp only [hi, hj, ite_true, ite_false]
      exact hf (shad i) (orig j) (hshad_orig_adj i j hij)
    · simp only [hi, hj, ite_true, ite_false]
      exact (hf (shad j) (orig i) (hshad_orig_adj j i (G.adj_symm hij))).symm
    · simp only [hi, hj, ite_false]
      exact hf (orig i) (orig j) (horig_adj i j hij)
  ⟨fun i => dropColor a (gRaw i) (hgRaw_ne i), by
    intro i j hij heq
    exact hgRaw_proper i j hij (dropColor_inj heq)⟩

/-- **Mycielski Chromatic Lower Bound Step:**
    If `G` has no proper `c`-coloring, then `μ(G)` has no proper `(c + 1)`-coloring. -/
theorem mycielski_no_k_coloring {n c : Nat} {G : SimpleGraph n}
    (hno : ¬ HasProperColoring G c) : ¬ HasProperColoring (mycielski G) (c + 1) := by
  rintro ⟨f, hf⟩
  let ⟨g, hg⟩ := mycielskiProjectColoring f hf
  exact hno ⟨g, hg⟩

/-! ### Universal Mycielski Family `M_k` for ALL `k ≥ 2` -/

/-- Vertex count of the `m`-th iterated Mycielskian starting from `K_2`:
    `m = 0 ↦ 2` (`K_2`), `m = 1 ↦ 5` (`C_5`), `m = 2 ↦ 11` (Grötzsch), `m = 3 ↦ 23`, ... -/
def mycielskiOrder : Nat → Nat
  | 0 => 2
  | m + 1 => 2 * mycielskiOrder m + 1

/-- Exact closed form `|V(μ^m(K_2))| = 3 * 2^m - 1` for all `m : Nat`. -/
theorem mycielski_vertex_count_all_m (m : Nat) :
    mycielskiOrder m = 3 * 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [mycielskiOrder, ih, Nat.pow_succ]
    have hpos : 1 ≤ 3 * 2 ^ m := by
      have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    omega

theorem mycielskiOrder_pos (m : Nat) : 0 < mycielskiOrder m := by
  induction m with
  | zero => decide
  | succ m _ => simp [mycielskiOrder]

/-- Iterated Mycielski graph `μ^m(K_2)` (chromatic number `m + 2`, clique number `2`). -/
def mycielskiIter : (m : Nat) → SimpleGraph (mycielskiOrder m)
  | 0 => CompleteGraph 2
  | m + 1 => mycielski (mycielskiIter m)

/-- Indexed Mycielski family `M_k := μ^{k-2}(K_2)` for all `k ≥ 2`. -/
def mycielskiK (k : Nat) : SimpleGraph (mycielskiOrder (k - 2)) :=
  mycielskiIter (k - 2)

theorem mycielskiIter_triangleFree (m : Nat) : TriangleFree (mycielskiIter m) := by
  induction m with
  | zero => exact completeGraph_two_triangleFree
  | succ m ih => exact mycielski_triangle_free ih

theorem mycielskiIter_hasEdge (m : Nat) : HasEdge (mycielskiIter m) := by
  induction m with
  | zero => exact completeGraph_two_hasEdge
  | succ m _ => exact mycielski_has_edge (mycielskiIter m) (mycielskiOrder_pos m)

theorem mycielskiIter_no_lower_coloring (m : Nat) :
    ¬ HasProperColoring (mycielskiIter m) (m + 1) := by
  induction m with
  | zero => exact completeGraph_two_no_one_coloring
  | succ m ih => exact mycielski_no_k_coloring ih

theorem mycielskiIter_proper_coloring (m : Nat) :
    HasProperColoring (mycielskiIter m) (m + 2) := by
  induction m with
  | zero => exact completeGraph_two_two_coloring
  | succ m ih => exact mycielski_coloring_step ih

/-- **THEOREM 3A (Universal Mycielski Triangle-Freeness, ALL `k ≥ 2`):** -/
theorem mycielski_triangle_free_all_k (k : Nat) (_hk : 2 ≤ k) :
    TriangleFree (mycielskiK k) :=
  mycielskiIter_triangleFree (k - 2)

/-- **THEOREM 3B (Universal Mycielski Chromatic Lower Bound, ALL `k ≥ 2`):**
    `M_k` admits no proper `(k - 1)`-coloring, so `χ(M_k) ≥ k`. -/
theorem mycielski_chromatic_lower_bound_all_k (k : Nat) (hk : 2 ≤ k) :
    ¬ HasProperColoring (mycielskiK k) (k - 1) := by
  have heq : (k - 2) + 1 = k - 1 := by omega
  rw [← heq]
  exact mycielskiIter_no_lower_coloring (k - 2)

/-- **THEOREM 3C (Universal Mycielski Chromatic Upper Bound, ALL `k ≥ 2`):**
    `M_k` admits an explicit proper `k`-coloring, so `χ(M_k) ≤ k`. -/
theorem mycielski_chromatic_upper_bound_all_k (k : Nat) (hk : 2 ≤ k) :
    HasProperColoring (mycielskiK k) k := by
  have heq : (k - 2) + 2 = k := by omega
  rw [← heq]
  exact mycielskiIter_proper_coloring (k - 2)

/-- **THEOREM 3D (Universal Mycielski Exact Theorem, ALL `k ≥ 2`):**
    For EVERY `k ≥ 2`, `M_k` is triangle-free with at least one edge (`ω(M_k) = 2`)
    and has exact chromatic number `χ(M_k) = k`! -/
theorem mycielski_exact_chromatic_all_k (k : Nat) (hk : 2 ≤ k) :
    TriangleFree (mycielskiK k) ∧
    HasEdge (mycielskiK k) ∧
    HasProperColoring (mycielskiK k) k ∧
    ¬ HasProperColoring (mycielskiK k) (k - 1) :=
  ⟨mycielski_triangle_free_all_k k hk,
   mycielskiIter_hasEdge (k - 2),
   mycielski_chromatic_upper_bound_all_k k hk,
   mycielski_chromatic_lower_bound_all_k k hk⟩

end GraphColoring
