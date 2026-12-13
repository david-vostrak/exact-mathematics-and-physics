-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import PolyExt.MvPoly

/-!
# Theorem 1: Universal Chevalley–Warning Theorem (Init-Only, Choice-Free)

Complete constructive proofs over ALL primes `p`, ALL dimensions `n : Nat`,
and ALL polynomial systems `f : Fin r → MvPoly (ZMod p) n`:
1. `zmod_pow_pred_eq_one` — Fermat's Little Theorem (`a ^ (p - 1) = 1` for `a ≠ 0`).
2. `zmod_sum_pow_eq_zero` — Prime-field power-sum vanishing (`∑_{x ∈ F_p} x^k = 0` for `k < p - 1`),
   proved constructively via polynomial root counting on `X^k - 1` (zero primitive-root assumptions).
3. `zmod_sum_poly_eq_zero_of_deg_lt` — Sum of any polynomial of degree `< n (p - 1)` over `F_p^n` vanishes.
4. `chevalley_warning_zero_count_mod_p` — `p ∣ |Z(f_1, ..., f_r)|` whenever `∑ deg(f_j) < n`.
5. `chevalley_warning_nontrivial_zero` — If `f_j(0) = 0` for all `j` and `∑ deg(f_j) < n`,
   there constructively exists a nonzero common root `x ∈ F_p^n`.
-/

namespace PolyExt

section PrimeFieldPowerSums

/-- Nonzero elements of `ZMod p`. -/
def zmodNonzeroElems (p : Nat) [NeZero p] : List (ZMod p) :=
  (ZMod.allElems p).filter (fun x => decide (x ≠ 0))

theorem zmodNonzeroElems_nodup (p : Nat) [NeZero p] : (zmodNonzeroElems p).Nodup :=
  (ZMod.allElems_nodup p).filter _

theorem mem_zmodNonzeroElems {p : Nat} [NeZero p] (x : ZMod p) :
    x ∈ zmodNonzeroElems p ↔ x ≠ 0 := by
  simp only [zmodNonzeroElems, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun hx => ⟨ZMod.mem_allElems x, hx⟩⟩

theorem zmodNonzeroElems_length (p : Nat) [NeZero p] :
    (zmodNonzeroElems p).length = p - 1 := by
  have h1 := length_filter_not_mem_of_nodup (L := ZMod.allElems p) (B := [(0 : ZMod p)])
    (ZMod.allElems_nodup p) (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
    (fun x _ => ZMod.mem_allElems x)
  have hcongr : (ZMod.allElems p).filter (fun x => decide (x ∉ ([(0 : ZMod p)]))) =
                zmodNonzeroElems p := by
    unfold zmodNonzeroElems
    induction (ZMod.allElems p) with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons, List.mem_singleton]
  rw [hcongr, ZMod.allElems_length] at h1
  simp only [List.length_singleton] at h1
  omega

/-- **Fermat's Little Theorem (constructive, all primes `p`):**
For every prime `p` and every nonzero `a ∈ ZMod p`, `a ^ (p - 1) = 1`. -/
theorem zmod_pow_pred_eq_one {p : Nat} [NeZero p] (hp : IsPrime p) (a : ZMod p) (ha : a ≠ 0) :
    a ^ (p - 1) = 1 := by
  letI : Field (ZMod p) := ZMod.mkField hp
  let nz := zmodNonzeroElems p
  have hnz_nd : nz.Nodup := zmodNonzeroElems_nodup p
  have hmap_nd : (nz.map (fun x => a * x)).Nodup := by
    apply hnz_nd.map (fun x => a * x)
    intro x y hne hmul
    exact hne (field_mul_left_cancel ha hmul)
  have hmem : ∀ y : ZMod p, y ∈ nz.map (fun x => a * x) ↔ y ∈ nz := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hx0 : x ≠ 0 := (mem_zmodNonzeroElems x).mp hx
      exact (mem_zmodNonzeroElems (a * x)).mpr (field_mul_ne_zero ha hx0)
    · intro hy
      have hy0 : y ≠ 0 := (mem_zmodNonzeroElems y).mp hy
      have hinv_ne : Field.inv a ≠ 0 := by
        intro h
        have h1 := Field.mul_inv_cancel a ha
        rw [h, CommRing.mul_zero] at h1
        exact Field.zero_ne_one h1
      have hxy : Field.inv a * y ∈ nz :=
        (mem_zmodNonzeroElems _).mpr (field_mul_ne_zero hinv_ne hy0)
      have heq : a * (Field.inv a * y) = y := by
        rw [← CommRing.mul_assoc, Field.mul_inv_cancel a ha, CommRing.one_mul]
      exact List.mem_map.mpr ⟨Field.inv a * y, hxy, heq⟩
  have hperm : (nz.map (fun x => a * x)).Perm nz :=
    perm_of_nodup_iff hmap_nd hnz_nd hmem
  have hprod_eq : listProd (nz.map (fun x => a * x)) = listProd nz :=
    listProd_perm hperm
  have hfactor : listProd (nz.map (fun x => a * x)) = a ^ nz.length * listProd nz := by
    have := listProd_map_const_mul (l := nz) a (fun x => x)
    simpa [List.map_id] using this
  have hprod_ne : listProd nz ≠ 0 :=
    listProd_ne_zero_of_all_ne_zero (fun x hx => (mem_zmodNonzeroElems x).mp hx)
  have heq_mul : a ^ nz.length * listProd nz = 1 * listProd nz := by
    rw [← hfactor, hprod_eq, CommRing.one_mul]
  have hres : a ^ nz.length = 1 := field_mul_right_cancel hprod_ne heq_mul
  rw [zmodNonzeroElems_length] at hres
  exact hres

theorem zmod_pow_p_eq_self {p : Nat} [NeZero p] (hp : IsPrime p) (a : ZMod p) :
    a ^ p = a := by
  have hp2 := hp.1
  if ha : a = 0 then
    rw [ha, CommRing.zero_npow (by omega)]
  else
    have hflt : a ^ (p - 1) = 1 := zmod_pow_pred_eq_one hp a ha
    have hpow : a ^ ((p - 1) + 1) = a := by
      rw [CommRing.npow_succ, hflt, CommRing.one_mul]
    have hpeq : (p - 1) + 1 = p := by omega
    rw [hpeq] at hpow
    exact hpow

theorem zmod_pow_pred_eq_ite {p : Nat} [NeZero p] (hp : IsPrime p) (a : ZMod p) :
    a ^ (p - 1) = if a = 0 then 0 else 1 := by
  if ha : a = 0 then
    have hne : p - 1 ≠ 0 := by have := hp.1; omega
    simp [ha, CommRing.zero_npow hne]
  else
    simp only [ha, ↓reduceIte]
    exact zmod_pow_pred_eq_one hp a ha

/-- **Prime-Field Power-Sum Vanishing Lemma (all primes `p`, all `k < p - 1`):**
For every prime `p` and every `0 ≤ k < p - 1`, `∑_{x ∈ ZMod p} x^k = 0` in `ZMod p`. -/
theorem zmod_sum_pow_eq_zero {p : Nat} [NeZero p] (hp : IsPrime p) {k : Nat} (hk : k < p - 1) :
    listSum ((ZMod.allElems p).map (fun x => x ^ k)) = 0 := by
  letI : Field (ZMod p) := ZMod.mkField hp
  cases k with
  | zero =>
    have hcongr : (ZMod.allElems p).map (fun x : ZMod p => x ^ 0) =
                  (ZMod.allElems p).map (fun _ => (1 : ZMod p)) := by
      apply List.map_congr_left; intro _ _; rfl
    rw [hcongr, listSum_map_one, ZMod.allElems_length, ZMod.natCast_self]
  | succ k =>
    let deg := k + 1
    let P : Poly (ZMod p) := Poly.X ^ deg - 1
    have hP_len : P.coeffs.length ≤ deg + 1 := by
      apply Poly.length_le_of_coeff_zero
      intro i hi
      rw [Poly.coeff_sub, Poly.coeff_X_pow, Poly.coeff_one]
      have hi1 : i ≠ deg := by omega
      have hi0 : i ≠ 0 := by omega
      simp [hi1, hi0, CommRing.sub_self]
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun q => Poly.coeff q deg) h0
      rw [Poly.coeff_sub, Poly.coeff_X_pow, Poly.coeff_one, Poly.coeff_zero] at hc
      have hne0 : deg ≠ 0 := Nat.succ_ne_zero k
      simp only [↓reduceIte, hne0, CommRing.sub_zero] at hc
      exact Field.zero_ne_one hc.symm
    let nz := zmodNonzeroElems p
    have hnot_all : ¬ ∀ g ∈ nz, g ^ deg = 1 := by
      intro hall
      have hvan : ∀ g ∈ nz, Poly.eval g P = 0 := by
        intro g hg
        rw [Poly.eval_sub, Poly.eval_pow, Poly.eval_X, Poly.eval_one, hall g hg, CommRing.sub_self]
      have hlen : P.coeffs.length ≤ nz.length := by
        rw [zmodNonzeroElems_length]; omega
      exact hP_ne (Poly.eq_zero_of_vanishes_on_nodup (zmodNonzeroElems_nodup p) hlen hvan)
    obtain ⟨g, hg_mem, hg_pow_ne⟩ := exists_of_not_forall_mem hnot_all
    have hg_ne : g ≠ 0 := (mem_zmodNonzeroElems g).mp hg_mem
    have hmap_nd : ((ZMod.allElems p).map (fun x => g * x)).Nodup := by
      apply (ZMod.allElems_nodup p).map (fun x => g * x)
      intro x y hne hmul
      exact hne (field_mul_left_cancel hg_ne hmul)
    have hmap_mem : ∀ y : ZMod p, y ∈ (ZMod.allElems p).map (fun x => g * x) ↔ y ∈ ZMod.allElems p := by
      intro y
      constructor
      · intro _; exact ZMod.mem_allElems y
      · intro _
        refine List.mem_map.mpr ⟨Field.inv g * y, ZMod.mem_allElems _, ?_⟩
        rw [← CommRing.mul_assoc, Field.mul_inv_cancel g hg_ne, CommRing.one_mul]
    have hperm : ((ZMod.allElems p).map (fun x => g * x)).Perm (ZMod.allElems p) :=
      perm_of_nodup_iff hmap_nd (ZMod.allElems_nodup p) hmap_mem
    let S : ZMod p := listSum ((ZMod.allElems p).map (fun x => x ^ deg))
    have hshift : g ^ deg * S = S := by
      calc g ^ deg * S
          = listSum ((ZMod.allElems p).map (fun x => g ^ deg * x ^ deg)) :=
              (listSum_map_mul_left (g ^ deg) _).symm
        _ = listSum ((ZMod.allElems p).map (fun x => (g * x) ^ deg)) := by
              apply listSum_map_congr; intro x _; exact (CommRing.mul_npow g x deg).symm
        _ = listSum (((ZMod.allElems p).map (fun x => g * x)).map (fun y => y ^ deg)) := by
              rw [List.map_map]; rfl
        _ = S := listSum_perm (hperm.map (fun y => y ^ deg))
    have hsub0 : (g ^ deg - 1) * S = 0 := by
      rw [CommRing.sub_mul, CommRing.one_mul, hshift, CommRing.sub_self]
    have hne_factor : g ^ deg - 1 ≠ 0 := by
      intro h; exact hg_pow_ne (CommRing.sub_eq_zero.mp h)
    rcases field_mul_eq_zero hsub0 with h1 | h2
    · exact absurd h1 hne_factor
    · exact h2

/-- Multivariate monomial sum vanishes over `F_p^n` whenever `∑ α_i < n * (p - 1)`. -/
theorem zmod_sum_monomial_eq_zero {p n : Nat} [NeZero p] (hp : IsPrime p)
    (α : Fin n → Nat) (hα : sumFinNat α < n * (p - 1)) :
    listSum ((MvPoly.cubeFin n (ZMod.allElems p)).map
      (fun x => prodFin (fun i => (x i) ^ (α i)))) = 0 := by
  rw [MvPoly.listSum_cubeFin_prodFin n (ZMod.allElems p) (fun i a => a ^ (α i))]
  have hnot_all : ¬ ∀ i ∈ finList n, p - 1 ≤ α i := by
    intro hall
    have hge : sumFinNat (fun _ : Fin n => p - 1) ≤ sumFinNat α :=
      sumFinNat_le_sumFinNat (fun i => hall i (mem_finList i))
    rw [sumFinNat_const] at hge
    omega
  obtain ⟨i, _, hi⟩ := exists_of_not_forall_mem hnot_all
  have hlt : α i < p - 1 := by omega
  exact prodFin_eq_zero_of_exists i (zmod_sum_pow_eq_zero hp hlt)

/-- **Polynomial Sum Vanishing Theorem:**
For every prime `p`, every `n : Nat`, and every polynomial `P ∈ F_p[x_1, ..., x_n]`
with `TotalDegLe d P` and `d < n * (p - 1)`, the sum of `P(x)` over all `x ∈ F_p^n` is `0`. -/
theorem zmod_sum_poly_eq_zero_of_deg_lt {p n d : Nat} [NeZero p] (hp : IsPrime p)
    (P : MvPoly (ZMod p) n) (hdeg : MvPoly.TotalDegLe d P) (hd : d < n * (p - 1)) :
    listSum ((MvPoly.cubeFin n (ZMod.allElems p)).map (fun x => MvPoly.evalMv x P)) = 0 := by
  have hexp := MvPoly.eq_sum_monomials P hdeg
  conv => lhs; rw [hexp]
  have hcongr : (MvPoly.cubeFin n (ZMod.allElems p)).map
      (fun x => MvPoly.evalMv x (listSum ((MvPoly.multiIndices n d).map
        (fun α => MvPoly.monomialMv α (MvPoly.coeffMv P α))))) =
      (MvPoly.cubeFin n (ZMod.allElems p)).map
        (fun x => listSum ((MvPoly.multiIndices n d).map
          (fun α => MvPoly.coeffMv P α * prodFin (fun i => (x i) ^ (α i))))) := by
    apply List.map_congr_left
    intro x _
    rw [MvPoly.evalMv_listSum]
    apply listSum_map_congr
    intro α _
    exact MvPoly.evalMv_monomialMv x α (MvPoly.coeffMv P α)
  rw [hcongr, listSum_map_swap]
  apply listSum_zero_of_all
  intro α hα
  rw [listSum_map_mul_left]
  have hα_le : sumFinNat α ≤ d := (MvPoly.mem_multiIndices α).mp hα
  have hα_lt : sumFinNat α < n * (p - 1) := Nat.lt_of_le_of_lt hα_le hd
  rw [zmod_sum_monomial_eq_zero hp α hα_lt, CommRing.mul_zero]

end PrimeFieldPowerSums

/-! ## Universal Chevalley–Warning Theorem -/

section ChevalleyWarning

/-- Constructive decidability of `∀ j : Fin r, P j` via `finList r`. -/
def decForallFin {r : Nat} (P : Fin r → Prop) [DecidablePred P] : Decidable (∀ j : Fin r, P j) :=
  if h : ∀ j ∈ finList r, P j then
    isTrue (fun j => h j (mem_finList j))
  else
    isFalse (fun hall => h (fun j _ => hall j))

/-- The exact list of common zeros `Z(f_1, ..., f_r) ⊆ F_p^n`. -/
def commonZeros {p n r : Nat} [NeZero p] (f : Fin r → MvPoly (ZMod p) n) :
    List (Fin n → ZMod p) :=
  letI : DecidablePred (fun x : Fin n → ZMod p => ∀ j : Fin r, MvPoly.evalMv x (f j) = 0) :=
    fun x => decForallFin (fun j => MvPoly.evalMv x (f j) = 0)
  (MvPoly.cubeFin n (ZMod.allElems p)).filter
    (fun x => decide (∀ j : Fin r, MvPoly.evalMv x (f j) = 0))

theorem commonZeros_nodup {p n r : Nat} [NeZero p] (f : Fin r → MvPoly (ZMod p) n) :
    (commonZeros f).Nodup :=
  (MvPoly.cubeFin_nodup n (ZMod.allElems_nodup p)).filter _

theorem mem_commonZeros {p n r : Nat} [NeZero p] (f : Fin r → MvPoly (ZMod p) n)
    (x : Fin n → ZMod p) :
    x ∈ commonZeros f ↔ ∀ j : Fin r, MvPoly.evalMv x (f j) = 0 := by
  unfold commonZeros
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨(MvPoly.mem_cubeFin x).mpr (fun _ => ZMod.mem_allElems _), h⟩⟩

/-- **THEOREM 1A — Universal Chevalley–Warning Theorem (ALL primes `p`, ALL `n`, ALL systems `f`):**
If `f_1, ..., f_r ∈ F_p[x_1, ..., x_n]` have `TotalDegLe (d j) (f j)` with `∑ d_j < n`,
then the number of common zeros in `F_p^n` is divisible by `p`:
`p ∣ (commonZeros f).length`. -/
theorem chevalley_warning_zero_count_mod_p {p n r : Nat} [NeZero p] (hp : IsPrime p)
    (f : Fin r → MvPoly (ZMod p) n) (d : Fin r → Nat)
    (hdeg : ∀ j, MvPoly.TotalDegLe (d j) (f j))
    (hsum_lt : sumFinNat d < n) :
    p ∣ (commonZeros f).length := by
  let P : MvPoly (ZMod p) n := prodFin (fun j : Fin r => 1 - (f j) ^ (p - 1))
  have hP_deg : MvPoly.TotalDegLe ((p - 1) * sumFinNat d) P := by
    rw [← sumFinNat_mul_left]
    apply MvPoly.totalDegLe_prodFin (fun j => (p - 1) * d j)
    intro j
    exact MvPoly.totalDegLe_sub (MvPoly.totalDegLe_one _) (MvPoly.totalDegLe_pow (hdeg j) (p - 1))
  have hp1_pos : 0 < p - 1 := by have := hp.1; omega
  have hdeg_lt : (p - 1) * sumFinNat d < n * (p - 1) := by
    rw [Nat.mul_comm n (p - 1)]
    exact Nat.mul_lt_mul_of_pos_left hsum_lt hp1_pos
  have hsum_zero : listSum ((MvPoly.cubeFin n (ZMod.allElems p)).map
      (fun x => MvPoly.evalMv x P)) = 0 :=
    zmod_sum_poly_eq_zero_of_deg_lt hp P hP_deg hdeg_lt
  have heval_ind : ∀ x : Fin n → ZMod p,
      MvPoly.evalMv x P =
      if (letI := decForallFin (fun j : Fin r => MvPoly.evalMv x (f j) = 0);
          ∀ j : Fin r, MvPoly.evalMv x (f j) = 0) then 1 else 0 := by
    intro x
    letI : Decidable (∀ j : Fin r, MvPoly.evalMv x (f j) = 0) :=
      decForallFin (fun j => MvPoly.evalMv x (f j) = 0)
    rw [MvPoly.evalMv_prodFin]
    if hall : ∀ j : Fin r, MvPoly.evalMv x (f j) = 0 then
      have h1 : (fun j : Fin r => MvPoly.evalMv x (1 - (f j) ^ (p - 1))) = fun _ => (1 : ZMod p) := by
        funext j
        rw [MvPoly.evalMv_sub, MvPoly.evalMv_one, MvPoly.evalMv_pow, hall j,
            CommRing.zero_npow (by omega), CommRing.sub_zero]
      rw [h1, prodFin_one]
      simp [hall]
    else
      simp only [hall, ↓reduceIte]
      have hnotL : ¬ ∀ j ∈ finList r, MvPoly.evalMv x (f j) = 0 :=
        fun h => hall (fun j => h j (mem_finList j))
      obtain ⟨j0, _, hj0⟩ := exists_of_not_forall_mem hnotL
      apply prodFin_eq_zero_of_exists j0
      rw [MvPoly.evalMv_sub, MvPoly.evalMv_one, MvPoly.evalMv_pow,
          zmod_pow_pred_eq_one hp _ hj0, CommRing.sub_self]
  let pred : (Fin n → ZMod p) → Bool := fun x =>
    letI := decForallFin (fun j : Fin r => MvPoly.evalMv x (f j) = 0)
    decide (∀ j : Fin r, MvPoly.evalMv x (f j) = 0)
  have hsplit := listSum_filter_add_not (MvPoly.cubeFin n (ZMod.allElems p)) pred
    (fun x => MvPoly.evalMv x P)
  have hpart1 : listSum (((MvPoly.cubeFin n (ZMod.allElems p)).filter pred).map
      (fun x => MvPoly.evalMv x P)) = natCast (commonZeros f).length := by
    have hcongr : (((MvPoly.cubeFin n (ZMod.allElems p)).filter pred).map
        (fun x => MvPoly.evalMv x P)) =
        ((MvPoly.cubeFin n (ZMod.allElems p)).filter pred).map (fun _ => (1 : ZMod p)) := by
      apply List.map_congr_left
      intro x hx
      have hpx : pred x = true := (List.mem_filter.mp hx).2
      rw [heval_ind x]
      have hall : ∀ j : Fin r, MvPoly.evalMv x (f j) = 0 := by
        simp only [pred, decide_eq_true_eq] at hpx; exact hpx
      simp [hall]
    rw [hcongr, listSum_map_one]
    rfl
  have hpart2 : listSum (((MvPoly.cubeFin n (ZMod.allElems p)).filter (fun x => !pred x)).map
      (fun x => MvPoly.evalMv x P)) = 0 := by
    apply listSum_zero_of_all
    intro x hx
    have hpx : pred x = false := by
      have h := (List.mem_filter.mp hx).2
      cases hpv : pred x with
      | true => simp [hpv] at h
      | false => rfl
    rw [heval_ind x]
    have hnot : ¬ ∀ j : Fin r, MvPoly.evalMv x (f j) = 0 := by
      simp only [pred, decide_eq_false_iff_not] at hpx; exact hpx
    simp [hnot]
  rw [hpart1, hpart2, CommRing.add_zero, hsum_zero] at hsplit
  exact (ZMod.natCast_eq_zero_iff (commonZeros f).length).mp hsplit

/-- **THEOREM 1B — Nonzero Common Root Corollary (Chevalley–Warning):**
If `f_1, ..., f_r ∈ F_p[x_1, ..., x_n]` satisfy `f_j(0) = 0` for all `j` and `∑ d_j < n`,
then there constructively exists a NONZERO common root `x ∈ F_p^n`. -/
theorem chevalley_warning_nontrivial_zero {p n r : Nat} [NeZero p] (hp : IsPrime p)
    (f : Fin r → MvPoly (ZMod p) n) (d : Fin r → Nat)
    (hdeg : ∀ j, MvPoly.TotalDegLe (d j) (f j))
    (hsum_lt : sumFinNat d < n)
    (hzero : ∀ j, MvPoly.evalMv (fun _ => 0) (f j) = 0) :
    ∃ x : Fin n → ZMod p, (∃ i : Fin n, x i ≠ 0) ∧ (∀ j : Fin r, MvPoly.evalMv x (f j) = 0) := by
  have hdvd : p ∣ (commonZeros f).length := chevalley_warning_zero_count_mod_p hp f d hdeg hsum_lt
  have h0_mem : (fun _ : Fin n => (0 : ZMod p)) ∈ commonZeros f :=
    (mem_commonZeros f _).mpr hzero
  have hlen_pos : 0 < (commonZeros f).length := List.length_pos_of_mem h0_mem
  have hlen_ge : 2 ≤ (commonZeros f).length := by
    have hple : p ≤ (commonZeros f).length := Nat.le_of_dvd hlen_pos hdvd
    have := hp.1
    omega
  have hnot_all_zero : ¬ ∀ x ∈ commonZeros f, x = (fun _ => 0) := by
    intro hall
    cases hz : commonZeros f with
    | nil => rw [hz] at hlen_ge; simp at hlen_ge
    | cons x1 xs =>
      cases xs with
      | nil => rw [hz] at hlen_ge; simp at hlen_ge
      | cons x2 xs' =>
        have hnd := commonZeros_nodup f
        rw [hz] at hnd
        have hx1_notin : x1 ∉ x2 :: xs' := (List.nodup_cons.mp hnd).1
        have heq1 : x1 = (fun _ => 0) := hall x1 (by rw [hz]; exact List.Mem.head _)
        have heq2 : x2 = (fun _ => 0) := hall x2 (by rw [hz]; exact List.Mem.tail _ (List.Mem.head _))
        rw [heq1, ← heq2] at hx1_notin
        exact hx1_notin (List.Mem.head _)
  obtain ⟨x, hx_mem, hx_ne⟩ := exists_of_not_forall_mem hnot_all_zero
  have hcoord_ne : ∃ i : Fin n, x i ≠ 0 := by
    have hnot_all_i : ¬ ∀ i ∈ finList n, x i = 0 := by
      intro hall
      exact hx_ne (funext (fun i => hall i (mem_finList i)))
    obtain ⟨i, _, hi⟩ := exists_of_not_forall_mem hnot_all_i
    exact ⟨i, hi⟩
  exact ⟨x, hcoord_ne, (mem_commonZeros f x).mp hx_mem⟩

/-- Convenient 2-polynomial specialization of `chevalley_warning_nontrivial_zero`. -/
theorem chevalley_warning_two_polys {p n d1 d2 : Nat} [NeZero p] (hp : IsPrime p)
    (f1 f2 : MvPoly (ZMod p) n)
    (hdeg1 : MvPoly.TotalDegLe d1 f1)
    (hdeg2 : MvPoly.TotalDegLe d2 f2)
    (hsum_lt : d1 + d2 < n)
    (hzero1 : MvPoly.evalMv (fun _ => 0) f1 = 0)
    (hzero2 : MvPoly.evalMv (fun _ => 0) f2 = 0) :
    ∃ x : Fin n → ZMod p, (∃ i : Fin n, x i ≠ 0) ∧
      MvPoly.evalMv x f1 = 0 ∧ MvPoly.evalMv x f2 = 0 := by
  let f : Fin 2 → MvPoly (ZMod p) n := fun j => if j.val = 0 then f1 else f2
  let d : Fin 2 → Nat := fun j => if j.val = 0 then d1 else d2
  have hdeg : ∀ j : Fin 2, MvPoly.TotalDegLe (d j) (f j) := by
    intro j
    show MvPoly.TotalDegLe (if j.val = 0 then d1 else d2) (if j.val = 0 then f1 else f2)
    if hj : j.val = 0 then
      simp only [hj, ↓reduceIte]; exact hdeg1
    else
      simp only [hj, ↓reduceIte]; exact hdeg2
  have hsum : sumFinNat d < n := by
    show d ⟨0, by omega⟩ + (d ⟨1, by omega⟩ + 0) < n
    simp only [d, ↓reduceIte, Nat.add_zero]
    exact hsum_lt
  have hzero : ∀ j : Fin 2, MvPoly.evalMv (fun _ => 0) (f j) = 0 := by
    intro j
    show MvPoly.evalMv (fun _ => 0) (if j.val = 0 then f1 else f2) = 0
    if hj : j.val = 0 then
      simp only [hj, ↓reduceIte]; exact hzero1
    else
      simp only [hj, ↓reduceIte]; exact hzero2
  obtain ⟨x, hx_ne, hx_zero⟩ := chevalley_warning_nontrivial_zero hp f d hdeg hsum hzero
  exact ⟨x, hx_ne, hx_zero ⟨0, by omega⟩, hx_zero ⟨1, by omega⟩⟩

end ChevalleyWarning

end PolyExt
