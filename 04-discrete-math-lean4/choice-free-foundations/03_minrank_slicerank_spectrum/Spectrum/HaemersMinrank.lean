-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Spectrum.DiscreteField
import Spectrum.FinSumField
import Spectrum.LinearAlgebraField

/-!
# Choice-Free Universal Formalization of Haemers' Minrank Theorem & Strong Powers

Proves for ALL finite graphs `G`, `H`, ALL discrete fields `F`, and ALL `k : Nat`:
1. `haemers_alpha_le_minrank`: every independent set `S` satisfies `|S| ≤ minrk_F(G)`;
2. `haemers_disjoint_union_subadd`: `minrk_F(G ⊕ H) ≤ minrk_F(G) + minrk_F(H)`;
3. `haemers_strong_product_submult`: `minrk_F(G ⊠ H) ≤ minrk_F(G) · minrk_F(H)`;
4. `haemers_strong_pow_bound`: `minrk_F(G^{⊠ k}) ≤ minrk_F(G)^k`;
5. `haemers_shannon_power_bound`: `α(G^{⊠ k}) ≤ minrk_F(G)^k` for ALL `k : Nat`.
-/

namespace Spectrum

open DiscreteField

/-- A finite simple graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v : Fin n, adj u v → adj v u
  loopless : ∀ u : Fin n, ¬ adj u u

/-- An injective map `f : Fin s → Fin n` whose image is an independent set of `G`. -/
def IsIndepMap {n s : Nat} (G : FinGraph n) (f : Fin s → Fin n) : Prop :=
  (∀ a b : Fin s, f a = f b → a = b) ∧
  (∀ a b : Fin s, a ≠ b → ¬ G.adj (f a) (f b))

/-- `G` admits an independent set of size `s`. -/
def HasIndepSet {n : Nat} (G : FinGraph n) (s : Nat) : Prop :=
  ∃ f : Fin s → Fin n, IsIndepMap G f

/-- The empty (edgeless) graph on `s` vertices, representing the Strassen diagonal `⟨s⟩`. -/
def emptyGraph (s : Nat) : FinGraph s where
  adj _ _ := False
  symm _ _ h := h
  loopless _ h := h

/-- Explicit rank-`≤ r` factorization `M = U Vᵀ` over `F` fitting `G` in Haemers' sense:
    `M_{ii} ≠ 0` for all `i`, and `M_{ij} = 0` for all distinct non-adjacent `i, j`. -/
def HasMinrankLe {n : Nat} (G : FinGraph n) (F : Type) [DiscreteField F] (r : Nat) : Prop :=
  ∃ (U V : Fin n → Fin r → F),
    (∀ i : Fin n, dot (U i) (V i) ≠ zero) ∧
    (∀ i j : Fin n, i ≠ j → ¬ G.adj i j → dot (U i) (V j) = zero)

/-- **Haemers' Fundamental Independence Bound (`haemers_alpha_le_minrank`):**
    For EVERY finite graph `G`, EVERY discrete field `F`, and EVERY independent set
    of size `s`, if `HasMinrankLe G F r` then `s ≤ r` (100% choice-free). -/
theorem haemers_alpha_le_minrank
    {n r s : Nat} {F : Type} [DiscreteField F]
    (G : FinGraph n) (hmin : HasMinrankLe G F r) (hind : HasIndepSet G s) :
    s ≤ r := by
  cases (inferInstance : Decidable (s ≤ r)) with
  | isTrue hle => exact hle
  | isFalse hnotle =>
    exfalso
    have hlt : r < s := Nat.lt_of_not_le hnotle
    obtain ⟨U, V, hdiag, hnonedge⟩ := hmin
    obtain ⟨f, hinj, hnoedge⟩ := hind
    -- Build the `r × s` matrix `B t j := V (f j) t`.
    let B : Fin r → Fin s → F := fun t j => V (f j) t
    obtain ⟨w, hker, j0, hw0⟩ := exists_nonzero_ker_of_lt hlt B
    -- Compute `E := ∑_j dot (U (f j0)) (V (f j)) * w j` in two ways.
    have hLHS :
        finSum (fun j : Fin s => mul (dot (U (f j0)) (V (f j))) (w j)) =
        mul (dot (U (f j0)) (V (f j0))) (w j0) := by
      have hterm : ∀ j : Fin s,
          mul (dot (U (f j0)) (V (f j))) (w j) =
          if j = j0 then mul (dot (U (f j0)) (V (f j))) (w j) else zero := by
        intro j
        cases (inferInstance : Decidable (j = j0)) with
        | isTrue heq =>
          rw [ite_of_true heq]
        | isFalse hne =>
          rw [ite_of_false hne]
          have hfne : f j0 ≠ f j := fun heq => hne (hinj j0 j heq).symm
          have hnadj : ¬ G.adj (f j0) (f j) := hnoedge j0 j (fun heq => hne heq.symm)
          rw [hnonedge (f j0) (f j) hfne hnadj, zero_mul]
      rw [finSum_ext hterm]
      exact finSum_delta j0 (fun j : Fin s => mul (dot (U (f j0)) (V (f j))) (w j))
    have hRHS :
        finSum (fun j : Fin s => mul (dot (U (f j0)) (V (f j))) (w j)) = zero := by
      calc
        finSum (fun j : Fin s => mul (dot (U (f j0)) (V (f j))) (w j))
            = finSum (fun j : Fin s =>
                finSum (fun t : Fin r => mul (U (f j0) t) (mul (V (f j) t) (w j)))) := by
              apply finSum_ext
              intro j
              unfold dot
              rw [← finSum_mul_right]
              apply finSum_ext
              intro t
              rw [mul_assoc]
        _ = finSum (fun t : Fin r =>
              mul (U (f j0) t) (finSum (fun j : Fin s => mul (V (f j) t) (w j)))) := by
              rw [finSum_comm]
              apply finSum_ext
              intro t
              rw [finSum_mul_left]
        _ = zero := by
              rw [finSum_ext (g := fun _ => zero)]
              · exact finSum_zero
              · intro t
                have ht : finSum (fun j : Fin s => mul (V (f j) t) (w j)) = zero := hker t
                rw [ht, mul_zero]
    have hzero : mul (dot (U (f j0)) (V (f j0))) (w j0) = zero := hLHS.symm.trans hRHS
    exact mul_ne_zero (hdiag (f j0)) hw0 hzero

/-! ### Disjoint Union (`G ⊕ H`), Strong Product (`G ⊠ H`), and Strong Powers (`G^{⊠ k}`) -/

/-- Disjoint union `G ⊕ H` on `Fin (n1 + n2)`. -/
def graphSum {n1 n2 : Nat} (G : FinGraph n1) (H : FinGraph n2) : FinGraph (n1 + n2) where
  adj u v :=
    if hu : u.val < n1 then
      if hv : v.val < n1 then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else False
    else
      if hv : v.val < n1 then False
      else H.adj ⟨u.val - n1, by omega⟩ ⟨v.val - n1, by omega⟩
  symm u v huv := by
    cases (inferInstance : Decidable (u.val < n1)) with
    | isTrue hu =>
      cases (inferInstance : Decidable (v.val < n1)) with
      | isTrue hv =>
        simp only [dite_of_true hu, dite_of_true hv] at huv ⊢
        exact G.symm _ _ huv
      | isFalse hv =>
        simp only [dite_of_true hu, dite_of_false hv] at huv
    | isFalse hu =>
      cases (inferInstance : Decidable (v.val < n1)) with
      | isTrue hv =>
        simp only [dite_of_false hu, dite_of_true hv] at huv
      | isFalse hv =>
        simp only [dite_of_false hu, dite_of_false hv] at huv ⊢
        exact H.symm _ _ huv
  loopless u huu := by
    cases (inferInstance : Decidable (u.val < n1)) with
    | isTrue hu =>
      simp only [dite_of_true hu] at huu
      exact G.loopless _ huu
    | isFalse hu =>
      simp only [dite_of_false hu] at huu
      exact H.loopless _ huu

/-- **Disjoint Union Subadditivity (`haemers_disjoint_union_subadd`):**
    If `HasMinrankLe G F r1` and `HasMinrankLe H F r2`, then
    `HasMinrankLe (graphSum G H) F (r1 + r2)`. -/
theorem haemers_disjoint_union_subadd
    {n1 n2 r1 r2 : Nat} {F : Type} [DiscreteField F]
    (G : FinGraph n1) (H : FinGraph n2)
    (hG : HasMinrankLe G F r1) (hH : HasMinrankLe H F r2) :
    HasMinrankLe (graphSum G H) F (r1 + r2) := by
  obtain ⟨U1, V1, hd1, hne1⟩ := hG
  obtain ⟨U2, V2, hd2, hne2⟩ := hH
  let U : Fin (n1 + n2) → Fin (r1 + r2) → F := fun i t =>
    if hi : i.val < n1 then
      if ht : t.val < r1 then U1 ⟨i.val, hi⟩ ⟨t.val, ht⟩ else zero
    else
      if ht : t.val < r1 then zero else U2 ⟨i.val - n1, by omega⟩ ⟨t.val - r1, by omega⟩
  let V : Fin (n1 + n2) → Fin (r1 + r2) → F := fun j t =>
    if hj : j.val < n1 then
      if ht : t.val < r1 then V1 ⟨j.val, hj⟩ ⟨t.val, ht⟩ else zero
    else
      if ht : t.val < r1 then zero else V2 ⟨j.val - n1, by omega⟩ ⟨t.val - r1, by omega⟩
  have hdot_ll : ∀ (i j : Fin (n1 + n2)) (hi : i.val < n1) (hj : j.val < n1),
      dot (U i) (V j) = dot (U1 ⟨i.val, hi⟩) (V1 ⟨j.val, hj⟩) := by
    intro i j hi hj
    unfold dot
    rw [finSum_split_add (m := r1) (n := r2)]
    have h1 :
        finSum (fun t : Fin r1 => mul (U i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right r1 r2)⟩)
                                      (V j ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right r1 r2)⟩)) =
        finSum (fun t : Fin r1 => mul (U1 ⟨i.val, hi⟩ t) (V1 ⟨j.val, hj⟩ t)) := by
      apply finSum_ext; intro t
      simp only [U, V, dite_of_true hi, dite_of_true hj, dite_of_true t.isLt]
    have h2 :
        finSum (fun t : Fin r2 => mul (U i ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩)
                                      (V j ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩)) = zero := by
      rw [finSum_ext (g := fun _ => zero)]
      · exact finSum_zero
      · intro t
        have hnt : ¬ (r1 + t.val < r1) := by omega
        simp only [U, V, dite_of_true hi, dite_of_true hj, dite_of_false hnt, zero_mul]
    rw [h1, h2, add_zero]
  have hdot_rr : ∀ (i j : Fin (n1 + n2)) (hi : ¬ i.val < n1) (hj : ¬ j.val < n1),
      dot (U i) (V j) = dot (U2 ⟨i.val - n1, by omega⟩) (V2 ⟨j.val - n1, by omega⟩) := by
    intro i j hi hj
    unfold dot
    rw [finSum_split_add (m := r1) (n := r2)]
    have h1 :
        finSum (fun t : Fin r1 => mul (U i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right r1 r2)⟩)
                                      (V j ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right r1 r2)⟩)) = zero := by
      rw [finSum_ext (g := fun _ => zero)]
      · exact finSum_zero
      · intro t
        simp only [U, V, dite_of_false hi, dite_of_false hj, dite_of_true t.isLt, zero_mul]
    have h2 :
        finSum (fun t : Fin r2 => mul (U i ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩)
                                      (V j ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩)) =
        finSum (fun t : Fin r2 => mul (U2 ⟨i.val - n1, by omega⟩ t) (V2 ⟨j.val - n1, by omega⟩ t)) := by
      apply finSum_ext; intro t
      have hnt : ¬ (r1 + t.val < r1) := by omega
      simp only [U, V, dite_of_false hi, dite_of_false hj, dite_of_false hnt]
      have hsub : (⟨r1 + t.val - r1, by omega⟩ : Fin r2) = t := by
        apply Fin.ext; show r1 + t.val - r1 = t.val; omega
      rw [hsub]
    rw [h1, h2, zero_add]
  have hdot_lr : ∀ (i j : Fin (n1 + n2)) (hi : i.val < n1) (hj : ¬ j.val < n1),
      dot (U i) (V j) = zero := by
    intro i j hi hj
    unfold dot
    rw [finSum_ext (g := fun _ => zero)]
    · exact finSum_zero
    · intro t
      cases (inferInstance : Decidable (t.val < r1)) with
      | isTrue ht => simp only [U, V, dite_of_true hi, dite_of_false hj, dite_of_true ht, mul_zero]
      | isFalse ht => simp only [U, V, dite_of_true hi, dite_of_false hj, dite_of_false ht, zero_mul]
  have hdot_rl : ∀ (i j : Fin (n1 + n2)) (hi : ¬ i.val < n1) (hj : j.val < n1),
      dot (U i) (V j) = zero := by
    intro i j hi hj
    unfold dot
    rw [finSum_ext (g := fun _ => zero)]
    · exact finSum_zero
    · intro t
      cases (inferInstance : Decidable (t.val < r1)) with
      | isTrue ht => simp only [U, V, dite_of_false hi, dite_of_true hj, dite_of_true ht, zero_mul]
      | isFalse ht => simp only [U, V, dite_of_false hi, dite_of_true hj, dite_of_false ht, mul_zero]
  refine ⟨U, V, ?_, ?_⟩
  · intro i
    cases (inferInstance : Decidable (i.val < n1)) with
    | isTrue hi => rw [hdot_ll i i hi hi]; exact hd1 _
    | isFalse hi => rw [hdot_rr i i hi hi]; exact hd2 _
  · intro i j hne hnadj
    cases (inferInstance : Decidable (i.val < n1)) with
    | isTrue hi =>
      cases (inferInstance : Decidable (j.val < n1)) with
      | isTrue hj =>
        rw [hdot_ll i j hi hj]
        have hne' : (⟨i.val, hi⟩ : Fin n1) ≠ ⟨j.val, hj⟩ := by
          intro h; apply hne; apply Fin.ext; exact congrArg (fun x : Fin n1 => x.val) h
        have hnadj' : ¬ G.adj ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
          intro hadj; apply hnadj
          show (if hu : i.val < n1 then if hv : j.val < n1 then G.adj ⟨i.val, hu⟩ ⟨j.val, hv⟩ else False else _)
          simp only [dite_of_true hi, dite_of_true hj]
          exact hadj
        exact hne1 _ _ hne' hnadj'
      | isFalse hj => exact hdot_lr i j hi hj
    | isFalse hi =>
      cases (inferInstance : Decidable (j.val < n1)) with
      | isTrue hj => exact hdot_rl i j hi hj
      | isFalse hj =>
        rw [hdot_rr i j hi hj]
        have hne' : (⟨i.val - n1, by omega⟩ : Fin n2) ≠ ⟨j.val - n1, by omega⟩ := by
          intro h; apply hne; apply Fin.ext
          have hv : i.val - n1 = j.val - n1 := congrArg (fun x : Fin n2 => x.val) h
          omega
        have hnadj' : ¬ H.adj ⟨i.val - n1, by omega⟩ ⟨j.val - n1, by omega⟩ := by
          intro hadj; apply hnadj
          show (if hu : i.val < n1 then _ else if hv : j.val < n1 then False else H.adj _ _)
          simp only [dite_of_false hi, dite_of_false hj]
          exact hadj
        exact hne2 _ _ hne' hnadj'

/-- Strong product `G ⊠ H` on vertex set `Fin (n1 * n2)`. -/
def strongProd {n1 n2 : Nat} (G : FinGraph n1) (H : FinGraph n2) : FinGraph (n1 * n2) where
  adj u v :=
    u ≠ v ∧
    (finFst u = finFst v ∨ G.adj (finFst u) (finFst v)) ∧
    (finSnd u = finSnd v ∨ H.adj (finSnd u) (finSnd v))
  symm u v h := by
    refine ⟨fun heq => h.1 heq.symm, ?_, ?_⟩
    · cases h.2.1 with
      | inl heq => exact Or.inl heq.symm
      | inr hadj => exact Or.inr (G.symm _ _ hadj)
    · cases h.2.2 with
      | inl heq => exact Or.inl heq.symm
      | inr hadj => exact Or.inr (H.symm _ _ hadj)
  loopless u h := h.1 rfl

/-- **Kronecker Submultiplicativity (`haemers_strong_product_submult`):**
    If `HasMinrankLe G F r1` and `HasMinrankLe H F r2`, then
    `HasMinrankLe (strongProd G H) F (r1 * r2)` via the explicit Kronecker
    factorization `(U1 ⊗ U2)(V1 ⊗ V2)ᵀ` (100% choice-free). -/
theorem haemers_strong_product_submult
    {n1 n2 r1 r2 : Nat} {F : Type} [DiscreteField F]
    (G : FinGraph n1) (H : FinGraph n2)
    (hG : HasMinrankLe G F r1) (hH : HasMinrankLe H F r2) :
    HasMinrankLe (strongProd G H) F (r1 * r2) := by
  obtain ⟨U1, V1, hd1, hne1⟩ := hG
  obtain ⟨U2, V2, hd2, hne2⟩ := hH
  let U : Fin (n1 * n2) → Fin (r1 * r2) → F :=
    fun i t => mul (U1 (finFst i) (finFst t)) (U2 (finSnd i) (finSnd t))
  let V : Fin (n1 * n2) → Fin (r1 * r2) → F :=
    fun j t => mul (V1 (finFst j) (finFst t)) (V2 (finSnd j) (finSnd t))
  have hdot : ∀ i j : Fin (n1 * n2),
      dot (U i) (V j) = mul (dot (U1 (finFst i)) (V1 (finFst j)))
                            (dot (U2 (finSnd i)) (V2 (finSnd j))) := by
    intro i j
    unfold dot
    have hrearr :
        finSum (fun t : Fin (r1 * r2) => mul (U i t) (V j t)) =
        finSum (fun t : Fin (r1 * r2) =>
          mul (mul (U1 (finFst i) (finFst t)) (V1 (finFst j) (finFst t)))
              (mul (U2 (finSnd i) (finSnd t)) (V2 (finSnd j) (finSnd t)))) := by
      apply finSum_ext
      intro t
      show mul (mul (U1 (finFst i) (finFst t)) (U2 (finSnd i) (finSnd t)))
               (mul (V1 (finFst j) (finFst t)) (V2 (finSnd j) (finSnd t))) = _
      rw [mul_assoc, ← mul_assoc (U2 (finSnd i) (finSnd t)),
          mul_comm (U2 (finSnd i) (finSnd t)), mul_assoc (V1 (finFst j) (finFst t)),
          ← mul_assoc]
    rw [hrearr]
    exact finSum_prod (fun t1 : Fin r1 => mul (U1 (finFst i) t1) (V1 (finFst j) t1))
                      (fun t2 : Fin r2 => mul (U2 (finSnd i) t2) (V2 (finSnd j) t2))
  refine ⟨U, V, ?_, ?_⟩
  · intro i
    rw [hdot i i]
    exact mul_ne_zero (hd1 (finFst i)) (hd2 (finSnd i))
  · intro i j hne hnadj
    rw [hdot i j]
    -- Since `i ≠ j` and `¬ (strongProd G H).adj i j`, either `finFst i ≠ finFst j ∧ ¬ G.adj ...`
    -- or `finSnd i ≠ finSnd j ∧ ¬ H.adj ...`. Note we check decidable equality on `Fin`!
    cases (inferInstance : Decidable (finFst i = finFst j)) with
    | isTrue h1 =>
      have h2ne : finSnd i ≠ finSnd j := by
        intro h2
        apply hne
        rw [← finPair_finFst_finSnd i, ← finPair_finFst_finSnd j, h1, h2]
      have h2nadj : ¬ H.adj (finSnd i) (finSnd j) := by
        intro hadj2
        exact hnadj ⟨hne, Or.inl h1, Or.inr hadj2⟩
      rw [hne2 (finSnd i) (finSnd j) h2ne h2nadj, mul_zero]
    | isFalse h1ne =>
      cases (inferInstance : Decidable (finSnd i = finSnd j)) with
      | isTrue h2 =>
        have h1nadj : ¬ G.adj (finFst i) (finFst j) := by
          intro hadj1
          exact hnadj ⟨hne, Or.inr hadj1, Or.inl h2⟩
        rw [hne1 (finFst i) (finFst j) h1ne h1nadj, zero_mul]
      | isFalse h2ne =>
        -- Check whether `dot (U1 (finFst i)) (V1 (finFst j)) = zero` (decidable in `F`!)
        cases (inferInstance : Decidable (dot (U1 (finFst i)) (V1 (finFst j)) = zero)) with
        | isTrue hz1 => rw [hz1, zero_mul]
        | isFalse hnz1 =>
          -- Since `dot ≠ 0` and `finFst i ≠ finFst j`, we cannot have `¬ G.adj`...
          -- Note: without Classical.em on `G.adj`, check `dot (U2 ...) (V2 ...) = zero`!
          cases (inferInstance : Decidable (dot (U2 (finSnd i)) (V2 (finSnd j)) = zero)) with
          | isTrue hz2 => rw [hz2, mul_zero]
          | isFalse hnz2 =>
            -- Both inner products are nonzero, yielding double negations of `G.adj` and `H.adj`,
            -- which constructively contradict `hnadj` without `Classical.choice`.
            exfalso
            have hnn1 : ¬ ¬ G.adj (finFst i) (finFst j) :=
              fun hn1 => hnz1 (hne1 (finFst i) (finFst j) h1ne hn1)
            have hnn2 : ¬ ¬ H.adj (finSnd i) (finSnd j) :=
              fun hn2 => hnz2 (hne2 (finSnd i) (finSnd j) h2ne hn2)
            exact hnn1 (fun ha1 => hnn2 (fun ha2 => hnadj ⟨hne, Or.inr ha1, Or.inr ha2⟩))

/-- The 1-vertex graph `K_1` (multiplicative unit of `⊠`). -/
def unitGraph : FinGraph 1 := emptyGraph 1

theorem haemers_unit_minrank (F : Type) [DiscreteField F] :
    HasMinrankLe unitGraph F 1 := by
  refine ⟨fun _ _ => one, fun _ _ => one, ?_, ?_⟩
  · intro _
    show add (mul one one) zero ≠ zero
    rw [mul_one, add_zero]
    exact one_ne_zero
  · intro i j hne _
    exfalso
    apply hne
    apply Fin.ext
    omega

/-- Strong power `G^{⊠ k}` on `Fin (n ^ k)` defined recursively (`G^0 = K_1`, `G^{k+1} = G^k ⊠ G`). -/
def strongPow {n : Nat} (G : FinGraph n) : (k : Nat) → FinGraph (n ^ k)
  | 0 => unitGraph
  | k + 1 => strongProd (strongPow G k) G

/-- **Haemers Strong-Power Minrank Theorem (`haemers_strong_pow_bound`):**
    For ALL `G`, ALL discrete fields `F`, and ALL `k : Nat`,
    `HasMinrankLe G F r → HasMinrankLe (strongPow G k) F (r ^ k)`. -/
theorem haemers_strong_pow_bound
    {n r : Nat} {F : Type} [DiscreteField F]
    (G : FinGraph n) (hmin : HasMinrankLe G F r) :
    ∀ k : Nat, HasMinrankLe (strongPow G k) F (r ^ k)
  | 0 => haemers_unit_minrank F
  | k + 1 => haemers_strong_product_submult (strongPow G k) G (haemers_strong_pow_bound G hmin k) hmin

/-- **Haemers' Full Shannon Capacity Bound (`haemers_shannon_power_bound`):**
    For ALL finite graphs `G`, ALL discrete fields `F`, ALL `k : Nat`, and ALL
    independent sets `S` in `G^{⊠ k}`, if `HasMinrankLe G F r` then `|S| ≤ r^k`. -/
theorem haemers_shannon_power_bound
    {n r : Nat} {F : Type} [DiscreteField F]
    (G : FinGraph n) (hmin : HasMinrankLe G F r) :
    ∀ (k s : Nat), HasIndepSet (strongPow G k) s → s ≤ r ^ k := by
  intro k s hind
  exact haemers_alpha_le_minrank (strongPow G k) (haemers_strong_pow_bound G hmin k) hind

/-- Independent set product lower bound: `HasIndepSet G s1 → HasIndepSet H s2 → HasIndepSet (G ⊠ H) (s1 * s2)`. -/
theorem indepSet_strongProd
    {n1 n2 s1 s2 : Nat} (G : FinGraph n1) (H : FinGraph n2)
    (h1 : HasIndepSet G s1) (h2 : HasIndepSet H s2) :
    HasIndepSet (strongProd G H) (s1 * s2) := by
  obtain ⟨f1, hinj1, hne1⟩ := h1
  obtain ⟨f2, hinj2, hne2⟩ := h2
  refine ⟨fun p : Fin (s1 * s2) => finPair (f1 (finFst p)) (f2 (finSnd p)), ?_, ?_⟩
  · intro a b heq
    have ⟨hA, hB⟩ := finPair_inj heq
    rw [← finPair_finFst_finSnd a, ← finPair_finFst_finSnd b, hinj1 _ _ hA, hinj2 _ _ hB]
  · intro a b hab hadj
    obtain ⟨_, hfst, hsnd⟩ := hadj
    rw [finFst_finPair, finFst_finPair] at hfst
    rw [finSnd_finPair, finSnd_finPair] at hsnd
    cases (inferInstance : Decidable (finFst a = finFst b)) with
    | isTrue h1eq =>
      have h2ne : finSnd a ≠ finSnd b := by
        intro h2eq
        apply hab
        rw [← finPair_finFst_finSnd a, ← finPair_finFst_finSnd b, h1eq, h2eq]
      cases hsnd with
      | inl h2f => exact h2ne (hinj2 _ _ h2f)
      | inr h2a => exact hne2 _ _ h2ne h2a
    | isFalse h1ne =>
      cases hfst with
      | inl h1f => exact h1ne (hinj1 _ _ h1f)
      | inr h1a => exact hne1 _ _ h1ne h1a

/-- Independent set power lower bound: `HasIndepSet G s → ∀ k, HasIndepSet (G^{⊠ k}) (s^k)`. -/
theorem indepSet_strongPow
    {n s : Nat} (G : FinGraph n) (h : HasIndepSet G s) :
    ∀ k : Nat, HasIndepSet (strongPow G k) (s ^ k)
  | 0 => by
    refine ⟨fun _ => ⟨0, Nat.zero_lt_succ 0⟩, ?_, ?_⟩
    · intro a b _
      apply Fin.ext
      have ha := a.isLt; have hb := b.isLt
      simp only [Nat.pow_zero] at ha hb
      omega
    · intro a b hab _
      apply hab
      apply Fin.ext
      have ha := a.isLt; have hb := b.isLt
      simp only [Nat.pow_zero] at ha hb
      omega
  | k + 1 => indepSet_strongProd (strongPow G k) G (indepSet_strongPow G h k) h

end Spectrum
