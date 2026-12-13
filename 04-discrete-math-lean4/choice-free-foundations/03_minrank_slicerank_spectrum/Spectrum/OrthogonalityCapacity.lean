-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Spectrum.DiscreteField
import Spectrum.FinSumField
import Spectrum.HaemersMinrank

/-!
# Universal Non-Isotropic Orthogonality Graph Capacity Over Arbitrary Discrete Fields

For EVERY `[DiscreteField F]`, EVERY dimension `d : Nat`, and EVERY finite family
`vecs : Fin n → Fin d → F` of non-isotropic vectors (`dot (vecs i) (vecs i) ≠ 0`):
1. `orth_graph_minrank_le_d`: `HasMinrankLe (orthGraph vecs) F d`;
2. `orth_graph_shannon_power_bound`: `∀ k s, HasIndepSet (strongPow (orthGraph vecs) k) s → s ≤ d^k`;
3. `orth_graph_exact_power_alpha`: whenever `vecs` contains a pairwise orthogonal `d`-frame
   (e.g., the standard basis `stdBasis d`), for EVERY `k : Nat`,
   `(orthGraph vecs)^{⊠ k}` admits an independent set of size `d^k` AND no independent
   set of size `> d^k` (proving exact Shannon capacity `Θ = α = minrk_F = d` universally!).
-/

namespace Spectrum

open DiscreteField

variable {F : Type} [DiscreteField F]

/-- The non-isotropic orthogonality graph `O_F(vecs)`:
    two distinct vertices `i ≠ j` are adjacent iff `dot (vecs i) (vecs j) ≠ 0`
    (so independent sets are pairwise orthogonal sets of vectors). -/
def orthGraph {n d : Nat} (vecs : Fin n → Fin d → F) : FinGraph n where
  adj i j := i ≠ j ∧ dot (vecs i) (vecs j) ≠ zero
  symm i j h := by
    refine ⟨fun heq => h.1 heq.symm, ?_⟩
    have hcomm : dot (vecs j) (vecs i) = dot (vecs i) (vecs j) := by
      unfold dot
      apply finSum_ext
      intro t
      exact mul_comm (vecs j t) (vecs i t)
    rw [hcomm]
    exact h.2
  loopless i h := h.1 rfl

/-- **Universal Orthogonality Graph Minrank Theorem (`orth_graph_minrank_le_d`):**
    For EVERY discrete field `F`, EVERY dimension `d`, and EVERY family of non-isotropic
    vectors `vecs : Fin n → Fin d → F`, `HasMinrankLe (orthGraph vecs) F d`. -/
theorem orth_graph_minrank_le_d
    {n d : Nat} (vecs : Fin n → Fin d → F)
    (hnoniso : ∀ i : Fin n, dot (vecs i) (vecs i) ≠ zero) :
    HasMinrankLe (orthGraph vecs) F d := by
  refine ⟨vecs, vecs, hnoniso, ?_⟩
  intro i j hne hnadj
  cases (inferInstance : Decidable (dot (vecs i) (vecs j) = zero)) with
  | isTrue hz => exact hz
  | isFalse hnz => exact False.elim (hnadj ⟨hne, hnz⟩)

/-- **Universal Orthogonality Graph Strong-Power Upper Bound (`orth_graph_shannon_power_bound`):**
    For EVERY field `F`, EVERY dimension `d`, EVERY non-isotropic family `vecs`, and
    EVERY strong power `k : Nat`, every independent set in `(orthGraph vecs)^{⊠ k}`
    has cardinality at most `d ^ k`. -/
theorem orth_graph_shannon_power_bound
    {n d : Nat} (vecs : Fin n → Fin d → F)
    (hnoniso : ∀ i : Fin n, dot (vecs i) (vecs i) ≠ zero) :
    ∀ (k s : Nat), HasIndepSet (strongPow (orthGraph vecs) k) s → s ≤ d ^ k :=
  haemers_shannon_power_bound (orthGraph vecs) (orth_graph_minrank_le_d vecs hnoniso)

/-- Standard basis vectors `e_a : Fin d → F` (`e_a(t) = 1` iff `t = a`, else `0`). -/
def stdBasis (F : Type) [DiscreteField F] (d : Nat) (a : Fin d) (t : Fin d) : F :=
  if t = a then one else zero

theorem dot_stdBasis_self (d : Nat) (a : Fin d) :
    dot (stdBasis F d a) (stdBasis F d a) = one := by
  unfold dot stdBasis
  have h :
      finSum (fun t : Fin d => mul (if t = a then (one : F) else zero)
                                   (if t = a then one else zero)) =
      finSum (fun t : Fin d => if t = a then (one : F) else zero) := by
    apply finSum_ext
    intro t
    cases (inferInstance : Decidable (t = a)) with
    | isTrue heq => rw [ite_of_true heq, mul_one]
    | isFalse hne => rw [ite_of_false hne, zero_mul]
  rw [h]
  exact finSum_delta a (fun _ => (one : F))

theorem dot_stdBasis_ne (d : Nat) {a b : Fin d} (hab : a ≠ b) :
    dot (stdBasis F d a) (stdBasis F d b) = zero := by
  unfold dot stdBasis
  rw [finSum_ext (g := fun _ => zero)]
  · exact finSum_zero
  · intro t
    cases (inferInstance : Decidable (t = a)) with
    | isTrue hta =>
      have htb : t ≠ b := fun h => hab (hta.symm.trans h)
      rw [ite_of_true hta, ite_of_false htb, mul_zero]
    | isFalse hta =>
      rw [ite_of_false hta, zero_mul]

/-- If `vecs` contains a pairwise orthogonal `d`-frame (injective `emb : Fin d → Fin n`
    with `dot (vecs (emb a)) (vecs (emb b)) = 0` for `a ≠ b`), then `orthGraph vecs`
    has an independent set of size `d`. -/
theorem orth_graph_indep_of_frame
    {n d : Nat} (vecs : Fin n → Fin d → F)
    (emb : Fin d → Fin n)
    (hinj : ∀ a b : Fin d, emb a = emb b → a = b)
    (horth : ∀ a b : Fin d, a ≠ b → dot (vecs (emb a)) (vecs (emb b)) = zero) :
    HasIndepSet (orthGraph vecs) d := by
  refine ⟨emb, hinj, ?_⟩
  intro a b hab hadj
  exact hadj.2 (horth a b hab)

/-- If `vecs` contains the standard basis `stdBasis F d`, it automatically forms
    an injective pairwise orthogonal `d`-frame (since `dot e_a e_a = 1 ≠ 0` and
    `dot e_a e_b = 0` for `a ≠ b`). -/
theorem orth_graph_indep_of_stdBasis
    {n d : Nat} (vecs : Fin n → Fin d → F)
    (emb : Fin d → Fin n)
    (hstd : ∀ a : Fin d, vecs (emb a) = stdBasis F d a) :
    HasIndepSet (orthGraph vecs) d := by
  apply orth_graph_indep_of_frame vecs emb
  · intro a b heq
    cases (inferInstance : Decidable (a = b)) with
    | isTrue hab => exact hab
    | isFalse hab =>
      exfalso
      have h1 : dot (vecs (emb a)) (vecs (emb b)) = one := by
        rw [heq, hstd b, dot_stdBasis_self]
      have h0 : dot (vecs (emb a)) (vecs (emb b)) = zero := by
        rw [hstd a, hstd b, dot_stdBasis_ne d hab]
      exact one_ne_zero (h1.symm.trans h0)
  · intro a b hab
    rw [hstd a, hstd b]
    exact dot_stdBasis_ne d hab

/-- **Universal Exact Strong-Power Capacity Theorem (`orth_graph_exact_power_alpha`):**
    For EVERY discrete field `F`, EVERY dimension `d`, EVERY non-isotropic family
    `vecs : Fin n → Fin d → F` containing the standard basis `e_1, ..., e_d`, and
    EVERY strong power `k : Nat`:
      `α((orthGraph vecs)^{⊠ k}) = d^k`
    (both `HasIndepSet ... (d^k)` AND `∀ s, HasIndepSet ... s → s ≤ d^k`),
    certifying exact Shannon capacity `Θ(O_F(d)) = d` across all fields and dimensions. -/
theorem orth_graph_exact_power_alpha
    {n d : Nat} (vecs : Fin n → Fin d → F)
    (hnoniso : ∀ i : Fin n, dot (vecs i) (vecs i) ≠ zero)
    (emb : Fin d → Fin n)
    (hstd : ∀ a : Fin d, vecs (emb a) = stdBasis F d a)
    (k : Nat) :
    HasIndepSet (strongPow (orthGraph vecs) k) (d ^ k) ∧
    (∀ s : Nat, HasIndepSet (strongPow (orthGraph vecs) k) s → s ≤ d ^ k) :=
  ⟨indepSet_strongPow (orthGraph vecs) (orth_graph_indep_of_stdBasis vecs emb hstd) k,
   orth_graph_shannon_power_bound vecs hnoniso k⟩

end Spectrum
