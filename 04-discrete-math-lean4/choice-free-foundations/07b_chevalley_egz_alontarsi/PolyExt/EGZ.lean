-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import PolyExt.ChevalleyWarning

/-!
# Theorem 2: Universal Erdős–Ginzburg–Ziv (EGZ) Theorem for ALL `n ≥ 1` (Init-Only, Choice-Free)

Complete constructive proof for EVERY positive integer `n ≥ 1` (both primes AND all composites):
1. `egz_one` — Base case `n = 1`.
2. `egz_prime_fin` & `egz_prime` — Prime case `n = p` via Chevalley–Warning on
   `f₁(x) = ∑ a_i x_i^{p-1}` and `f₂(x) = ∑ x_i^{p-1}` (total degree `2p - 2 < 2p - 1`).
3. `egz_mul` — Constructive multiplicative lifting `HasEGZ m → HasEGZ k → HasEGZ (m * k)`
   by extracting `2k - 1` pairwise disjoint `m`-blocks summing to `0 (mod m)` and applying
   `HasEGZ k` to their exact integer quotients.
4. `erdos_ginzburg_ziv_all_n` — Full universal EGZ theorem for ALL `n ≥ 1` over `Int`,
   and `erdos_ginzburg_ziv_all_n_nat` over `Nat`.
-/

namespace PolyExt

/-- Universal list-indexed EGZ property for modulus `n`. -/
def HasEGZ (n : Nat) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (L : List ι) (a : ι → Int),
    L.Nodup → L.length = 2 * n - 1 →
    ∃ I : List ι, I.Nodup ∧ (∀ x ∈ I, x ∈ L) ∧ I.length = n ∧
      (n : Int) ∣ intListSum (I.map a)

/-- Base case `n = 1`. -/
theorem egz_one : HasEGZ 1 := by
  intro ι _ L a hnd hlen
  refine ⟨L, hnd, fun _ hx => hx, by omega, ?_⟩
  exact Int.one_dvd _

/-- **EGZ Prime Case (Fin-indexed):**
For every prime `p` and every `a : Fin (2 * p - 1) → Int`, there exists a duplicate-free list
`I : List (Fin (2 * p - 1))` of length `p` whose values sum to a multiple of `p`. -/
theorem egz_prime_fin {p : Nat} (hp : IsPrime p) (a : Fin (2 * p - 1) → Int) :
    ∃ I : List (Fin (2 * p - 1)), I.Nodup ∧ I.length = p ∧
      (p : Int) ∣ intListSum (I.map a) := by
  have hp2 := hp.1
  letI : NeZero p := ⟨by omega⟩
  let N := 2 * p - 1
  let f1 : MvPoly (ZMod p) N :=
    sumFin (fun i : Fin N => MvPoly.constMv (ZMod.ofInt p (a i)) * (MvPoly.varMv i) ^ (p - 1))
  let f2 : MvPoly (ZMod p) N :=
    sumFin (fun i : Fin N => (MvPoly.varMv i) ^ (p - 1))
  have hdeg1 : MvPoly.TotalDegLe (p - 1) f1 := by
    apply MvPoly.totalDegLe_sumFin
    intro i
    have hvar : MvPoly.TotalDegLe ((p - 1) * 1) ((MvPoly.varMv (R := ZMod p) i) ^ (p - 1)) :=
      MvPoly.totalDegLe_pow (MvPoly.totalDegLe_varMv i) (p - 1)
    rw [Nat.mul_one] at hvar
    have hmul := MvPoly.totalDegLe_mul (MvPoly.totalDegLe_constMv 0 (ZMod.ofInt p (a i))) hvar
    simpa only [Nat.zero_add] using hmul
  have hdeg2 : MvPoly.TotalDegLe (p - 1) f2 := by
    apply MvPoly.totalDegLe_sumFin
    intro i
    have hvar : MvPoly.TotalDegLe ((p - 1) * 1) ((MvPoly.varMv (R := ZMod p) i) ^ (p - 1)) :=
      MvPoly.totalDegLe_pow (MvPoly.totalDegLe_varMv i) (p - 1)
    simpa only [Nat.mul_one] using hvar
  have hsum_lt : (p - 1) + (p - 1) < N := by omega
  have hzero1 : MvPoly.evalMv (fun _ => 0) f1 = 0 := by
    rw [MvPoly.evalMv_sumFin]
    apply sumFin_eq_zero
    intro i
    rw [MvPoly.evalMv_mul, MvPoly.evalMv_constMv, MvPoly.evalMv_pow, MvPoly.evalMv_varMv,
        CommRing.zero_npow (by omega), CommRing.mul_zero]
  have hzero2 : MvPoly.evalMv (fun _ => 0) f2 = 0 := by
    rw [MvPoly.evalMv_sumFin]
    apply sumFin_eq_zero
    intro i
    rw [MvPoly.evalMv_pow, MvPoly.evalMv_varMv, CommRing.zero_npow (by omega)]
  obtain ⟨x, ⟨i0, hi0⟩, hf1_zero, hf2_zero⟩ :=
    chevalley_warning_two_polys hp f1 f2 hdeg1 hdeg2 hsum_lt hzero1 hzero2
  let pred : Fin N → Bool := fun i => decide (x i ≠ 0)
  let I : List (Fin N) := (finList N).filter pred
  have hI_nd : I.Nodup := (finList_nodup N).filter _
  have hi0_mem : i0 ∈ I := by
    simp only [I, List.mem_filter, pred, decide_eq_true_eq]
    exact ⟨mem_finList i0, hi0⟩
  have hI_pos : 0 < I.length := List.length_pos_of_mem hi0_mem
  have hI_le : I.length ≤ N := by
    have hsub := List.length_filter_le pred (finList N)
    rw [finList_length] at hsub
    exact hsub
  -- Evaluate `f2` at `x`: equals `natCast I.length` in `ZMod p`.
  have hf2_eval : MvPoly.evalMv x f2 = natCast I.length := by
    rw [MvPoly.evalMv_sumFin, sumFin_eq_listSum]
    have hsplit := listSum_filter_add_not (finList N) pred
      (fun i => MvPoly.evalMv x ((MvPoly.varMv i) ^ (p - 1)))
    rw [← hsplit]
    have h1 : listSum (I.map (fun i => MvPoly.evalMv x ((MvPoly.varMv i) ^ (p - 1)))) =
              natCast I.length := by
      have hcongr : I.map (fun i => MvPoly.evalMv x ((MvPoly.varMv i) ^ (p - 1))) =
                    I.map (fun _ => (1 : ZMod p)) := by
        apply List.map_congr_left
        intro i hi
        have hxi : x i ≠ 0 := by
          simp only [I, List.mem_filter, pred, decide_eq_true_eq] at hi; exact hi.2
        rw [MvPoly.evalMv_pow, MvPoly.evalMv_varMv, zmod_pow_pred_eq_one hp (x i) hxi]
      rw [hcongr, listSum_map_one]
    have h2 : listSum (((finList N).filter (fun i => !pred i)).map
                (fun i => MvPoly.evalMv x ((MvPoly.varMv i) ^ (p - 1)))) = 0 := by
      apply listSum_zero_of_all
      intro i hi
      have hxi : x i = 0 := by
        have h := (List.mem_filter.mp hi).2
        simp only [pred] at h
        cases hdec : decide (x i ≠ 0) with
        | true => simp [hdec] at h
        | false =>
          have hnot : ¬ (x i ≠ 0) := of_decide_eq_false hdec
          if h0 : x i = 0 then exact h0 else exact absurd h0 hnot
      rw [MvPoly.evalMv_pow, MvPoly.evalMv_varMv, hxi, CommRing.zero_npow (by omega)]
    rw [h1, h2, CommRing.add_zero]
  have hdvd_len : p ∣ I.length := by
    rw [hf2_eval] at hf2_zero
    exact (ZMod.natCast_eq_zero_iff I.length).mp hf2_zero
  have hI_len : I.length = p := by
    have hI_le' : I.length ≤ 2 * p - 1 := hI_le
    obtain ⟨k, hk⟩ := hdvd_len
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ k =>
      cases k with
      | zero => rw [Nat.mul_one] at hk; exact hk
      | succ k =>
        have hk' : I.length = p * (k + 2) := hk
        have hge : p * (k + 2) ≥ 2 * p := by
          have : k + 2 ≥ 2 := by omega
          calc p * (k + 2) ≥ p * 2 := Nat.mul_le_mul_left p this
            _ = 2 * p := Nat.mul_comm p 2
        omega
  -- Evaluate `f1` at `x`: equals `ZMod.ofInt p (intListSum (I.map a))`.
  have hf1_eval : MvPoly.evalMv x f1 = ZMod.ofInt p (intListSum (I.map a)) := by
    rw [MvPoly.evalMv_sumFin, sumFin_eq_listSum, ofInt_intListSum]
    have hsplit := listSum_filter_add_not (finList N) pred
      (fun i => MvPoly.evalMv x (MvPoly.constMv (ZMod.ofInt p (a i)) * (MvPoly.varMv i) ^ (p - 1)))
    rw [← hsplit]
    have h1 : listSum (I.map (fun i =>
                MvPoly.evalMv x (MvPoly.constMv (ZMod.ofInt p (a i)) * (MvPoly.varMv i) ^ (p - 1)))) =
              listSum (I.map (fun i => ZMod.ofInt p (a i))) := by
      apply listSum_map_congr
      intro i hi
      have hxi : x i ≠ 0 := by
        simp only [I, List.mem_filter, pred, decide_eq_true_eq] at hi; exact hi.2
      rw [MvPoly.evalMv_mul, MvPoly.evalMv_constMv, MvPoly.evalMv_pow, MvPoly.evalMv_varMv,
          zmod_pow_pred_eq_one hp (x i) hxi, CommRing.mul_one]
    have h2 : listSum (((finList N).filter (fun i => !pred i)).map (fun i =>
                MvPoly.evalMv x (MvPoly.constMv (ZMod.ofInt p (a i)) * (MvPoly.varMv i) ^ (p - 1)))) = 0 := by
      apply listSum_zero_of_all
      intro i hi
      have hxi : x i = 0 := by
        have h := (List.mem_filter.mp hi).2
        simp only [pred] at h
        cases hdec : decide (x i ≠ 0) with
        | true => simp [hdec] at h
        | false =>
          have hnot : ¬ (x i ≠ 0) := of_decide_eq_false hdec
          if h0 : x i = 0 then exact h0 else exact absurd h0 hnot
      rw [MvPoly.evalMv_mul, MvPoly.evalMv_constMv, MvPoly.evalMv_pow, MvPoly.evalMv_varMv,
          hxi, CommRing.zero_npow (by omega), CommRing.mul_zero]
    rw [h1, h2, CommRing.add_zero]
  have hdvd_sum : (p : Int) ∣ intListSum (I.map a) := by
    rw [hf1_eval] at hf1_zero
    exact (ZMod.ofInt_eq_zero_iff (intListSum (I.map a))).mp hf1_zero
  exact ⟨I, hI_nd, hI_len, hdvd_sum⟩

/-- Prime case lifted to arbitrary duplicate-free lists (`HasEGZ p`). -/
theorem egz_prime {p : Nat} (hp : IsPrime p) : HasEGZ p := by
  intro ι _ L a hnd hlen
  let getL : Fin (2 * p - 1) → ι := fun i => L[i.val]'(by omega)
  let aFin : Fin (2 * p - 1) → Int := fun i => a (getL i)
  obtain ⟨J, hJ_nd, hJ_len, hJ_dvd⟩ := egz_prime_fin hp aFin
  let I : List ι := J.map getL
  have hget_inj : ∀ i j : Fin (2 * p - 1), getL i = getL j → i = j := by
    intro i j heq
    apply Fin.ext
    if hlt : i.val < j.val then
      exact absurd heq (List.pairwise_iff_getElem.mp hnd i.val j.val (by omega) (by omega) hlt)
    else if hgt : j.val < i.val then
      exact absurd heq.symm (List.pairwise_iff_getElem.mp hnd j.val i.val (by omega) (by omega) hgt)
    else omega
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · exact hJ_nd.map getL (fun i j hne heq => hne (hget_inj i j heq))
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact List.getElem_mem (by omega)
  · simp [I, hJ_len]
  · have hmap : I.map a = J.map aFin := by
      simp only [I, List.map_map]
      rfl
    rw [hmap]
    exact hJ_dvd

/-- Helper: extract `t` pairwise disjoint `m`-element zero-sum blocks from any duplicate-free
list `L` of length `≥ t * m + (m - 1)`. -/
theorem extract_disjoint_blocks {ι : Type} [DecidableEq ι] {m : Nat} (hm1 : 1 ≤ m)
    (hm : HasEGZ m) (a : ι → Int) :
    ∀ (t : Nat) (L : List ι), L.Nodup → t * m + (m - 1) ≤ L.length →
      ∃ blocks : List (List ι),
        blocks.length = t ∧
        (∀ B ∈ blocks, B.Nodup ∧ (∀ x ∈ B, x ∈ L) ∧ B.length = m ∧
          (m : Int) ∣ intListSum (B.map a)) ∧
        blocks.Pairwise (fun B1 B2 => ∀ x ∈ B1, x ∉ B2) := by
  intro t
  induction t with
  | zero =>
    intro L _ _
    exact ⟨[], rfl, (fun _ h => by cases h), List.Pairwise.nil⟩
  | succ t ih =>
    intro L hL_nd hL_len
    have htake_ge : 2 * m - 1 ≤ L.length := by
      have : (t + 1) * m = t * m + m := by rw [Nat.add_mul, Nat.one_mul]
      omega
    let Lhead := L.take (2 * m - 1)
    have hhead_nd : Lhead.Nodup := hL_nd.sublist (List.take_sublist _ _)
    have hhead_len : Lhead.length = 2 * m - 1 := by
      rw [List.length_take]; omega
    obtain ⟨B, hB_nd, hB_sub_head, hB_len, hB_dvd⟩ := hm Lhead a hhead_nd hhead_len
    have hB_sub : ∀ x ∈ B, x ∈ L := fun x hx =>
      List.mem_of_mem_take (hB_sub_head x hx)
    let Lrem := L.filter (fun x => decide (x ∉ B))
    have hrem_nd : Lrem.Nodup := hL_nd.filter _
    have hrem_len_eq := length_filter_not_mem_of_nodup hL_nd hB_nd hB_sub
    have hrem_len : t * m + (m - 1) ≤ Lrem.length := by
      have : (t + 1) * m = t * m + m := by rw [Nat.add_mul, Nat.one_mul]
      change Lrem.length + B.length = L.length at hrem_len_eq
      omega
    obtain ⟨rest, hrest_len, hrest_props, hrest_pw⟩ := ih Lrem hrem_nd hrem_len
    refine ⟨B :: rest, ?_, ?_, ?_⟩
    · simp [hrest_len]
    · intro C hC
      cases hC with
      | head => exact ⟨hB_nd, hB_sub, hB_len, hB_dvd⟩
      | tail _ hmem =>
        have ⟨h1, h2, h3, h4⟩ := hrest_props C hmem
        refine ⟨h1, fun x hx => (List.mem_filter.mp (h2 x hx)).1, h3, h4⟩
    · refine List.Pairwise.cons ?_ hrest_pw
      intro C hC x hxB hxC
      have hx_rem : x ∈ Lrem := (hrest_props C hC).2.1 x hxC
      have hx_notB : x ∉ B := by
        have h := (List.mem_filter.mp hx_rem).2
        simp only [decide_eq_true_eq] at h
        exact h
      exact hx_notB hxB

/-- Pairwise disjointness at distinct `Fin` indices of a `Pairwise`-disjoint list. -/
theorem pairwise_getElem_disjoint {α : Type} {blocks : List (List α)}
    (hpw : blocks.Pairwise (fun B1 B2 => ∀ x ∈ B1, x ∉ B2))
    {i j : Nat} (hi : i < blocks.length) (hj : j < blocks.length) (hne : i ≠ j) :
    ∀ x ∈ blocks[i]'hi, x ∉ blocks[j]'hj := by
  have hlt_or : i < j ∨ j < i := by omega
  rcases hlt_or with hij | hji
  · exact List.pairwise_iff_getElem.mp hpw i j hi hj hij
  · intro x hxi hxj
    exact List.pairwise_iff_getElem.mp hpw j i hj hi hji x hxj hxi

/-- **Multiplicative Lifting Theorem (`egz_mul`):**
If EGZ holds for `m ≥ 1` and for `k ≥ 1`, then EGZ holds constructively for `m * k`. -/
theorem egz_mul {m k : Nat} (hm1 : 1 ≤ m) (hk1 : 1 ≤ k)
    (hm : HasEGZ m) (hk : HasEGZ k) : HasEGZ (m * k) := by
  intro ι _ L a hL_nd hL_len
  have hbound : (2 * k - 1) * m + (m - 1) ≤ L.length := by
    have hmul : (2 * k - 1) * m + m = 2 * (m * k) := by
      have hk2 : (2 * k - 1) + 1 = 2 * k := by omega
      calc (2 * k - 1) * m + m = ((2 * k - 1) + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
        _ = (2 * k) * m := by rw [hk2]
        _ = 2 * (m * k) := by ac_rfl
    omega
  obtain ⟨blocks, hbl_len, hbl_props, hbl_pw⟩ :=
    extract_disjoint_blocks hm1 hm a (2 * k - 1) L hL_nd hbound
  let getB : Fin (2 * k - 1) → List ι := fun j => blocks[j.val]'(by omega)
  let bVal : Fin (2 * k - 1) → Int := fun j => intListSum ((getB j).map a) / (m : Int)
  obtain ⟨J, hJ_nd, _, hJ_len, hJ_dvd⟩ :=
    hk (finList (2 * k - 1)) bVal (finList_nodup _) (finList_length _)
  let I : List ι := J.flatMap getB
  have hB_props_fin : ∀ j : Fin (2 * k - 1),
      (getB j).Nodup ∧ (∀ x ∈ getB j, x ∈ L) ∧ (getB j).length = m ∧
      (m : Int) ∣ intListSum ((getB j).map a) := by
    intro j
    exact hbl_props (getB j) (List.getElem_mem (by omega))
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · -- `I.Nodup`
    apply MvPoly.list_nodup_flatMap hJ_nd
    · intro j _; exact (hB_props_fin j).1
    · intro j1 _ j2 _ hne
      have hval_ne : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
      exact pairwise_getElem_disjoint hbl_pw (by omega) (by omega) hval_ne
  · -- `∀ x ∈ I, x ∈ L`
    intro x hx
    obtain ⟨j, _, hxj⟩ := List.mem_flatMap.mp hx
    exact (hB_props_fin j).2.1 x hxj
  · -- `I.length = m * k`
    rw [List.length_flatMap]
    have hmap_len : J.map (fun j => (getB j).length) = J.map (fun _ => m) := by
      apply List.map_congr_left
      intro j _
      exact (hB_props_fin j).2.2.1
    rw [hmap_len]
    have hsum_const : ∀ (l : List (Fin (2 * k - 1))), (l.map (fun _ => m)).sum = m * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons _ xs ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_succ]; omega
    rw [hsum_const, hJ_len]
  · -- `((m * k : Nat) : Int) ∣ intListSum (I.map a)`
    rw [intListSum_flatMap]
    have hblock_eq : ∀ j ∈ J, intListSum ((getB j).map a) = (m : Int) * bVal j := by
      intro j _
      have hdvd : (m : Int) ∣ intListSum ((getB j).map a) := (hB_props_fin j).2.2.2
      exact (Int.mul_ediv_cancel' hdvd).symm
    rw [intListSum_map_congr hblock_eq, intListSum_map_mul_left]
    obtain ⟨q, hq⟩ := hJ_dvd
    refine ⟨q, ?_⟩
    rw [hq, Int.natCast_mul]
    exact (Int.mul_assoc (m : Int) (k : Int) q).symm

/-- Universal `HasEGZ n` for EVERY positive integer `n ≥ 1` by strong induction on `n`. -/
theorem hasEGZ_all_pos_aux : ∀ (B m : Nat), m ≤ B → 1 ≤ m → HasEGZ m
  | 0, m, hm, h1 => by exfalso; omega
  | B + 1, m, hm, h1 => by
    if hm1 : m = 1 then
      subst hm1; exact egz_one
    else
      have hm2 : 2 ≤ m := by omega
      obtain ⟨p, hp, hpm⟩ := exists_prime_dvd_of_two_le m hm2
      obtain ⟨k, hk⟩ := hpm
      have hp2 := hp.1
      have hk1 : 1 ≤ k := by
        cases k with
        | zero => rw [Nat.mul_zero] at hk; omega
        | succ _ => exact Nat.succ_pos _
      have hk_lt : k < m := by
        have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp2
        omega
      have hEGZ_p : HasEGZ p := egz_prime hp
      have hEGZ_k : HasEGZ k := hasEGZ_all_pos_aux B k (by omega) hk1
      rw [hk]
      exact egz_mul (by omega) hk1 hEGZ_p hEGZ_k

theorem hasEGZ_all_pos (n : Nat) (hn : 1 ≤ n) : HasEGZ n :=
  hasEGZ_all_pos_aux n n (Nat.le_refl n) hn

/-- **THEOREM 2A — Universal Erdős–Ginzburg–Ziv (EGZ) Theorem (ALL `n ≥ 1`, over `Int`):**
For EVERY positive integer `n ≥ 1` (prime or composite) and ANY sequence of `2n - 1` integers
`a : Fin (2 * n - 1) → Int`, there constructively exists a duplicate-free list `I` of `n`
indices such that `n` divides `∑_{i ∈ I} a(i)`. -/
theorem erdos_ginzburg_ziv_all_n (n : Nat) (hn : 1 ≤ n) (a : Fin (2 * n - 1) → Int) :
    ∃ I : List (Fin (2 * n - 1)), I.Nodup ∧ I.length = n ∧
      (n : Int) ∣ intListSum (I.map a) := by
  obtain ⟨I, hnd, _, hlen, hdvd⟩ :=
    hasEGZ_all_pos n hn (finList (2 * n - 1)) a (finList_nodup _) (finList_length _)
  exact ⟨I, hnd, hlen, hdvd⟩

/-- **THEOREM 2B — Universal Erdős–Ginzburg–Ziv (EGZ) Theorem (ALL `n ≥ 1`, over `Nat`):**
For EVERY positive integer `n ≥ 1` and ANY sequence `a : Fin (2 * n - 1) → Nat`,
there constructively exists a duplicate-free list `I` of `n` indices such that
`n ∣ (I.map a).sum`. -/
theorem erdos_ginzburg_ziv_all_n_nat (n : Nat) (hn : 1 ≤ n) (a : Fin (2 * n - 1) → Nat) :
    ∃ I : List (Fin (2 * n - 1)), I.Nodup ∧ I.length = n ∧ n ∣ (I.map a).sum := by
  obtain ⟨I, hnd, hlen, hdvd⟩ := erdos_ginzburg_ziv_all_n n hn (fun i => (a i : Int))
  refine ⟨I, hnd, hlen, ?_⟩
  have hcast : intListSum (I.map (fun i => (a i : Int))) = (((I.map a).sum : Nat) : Int) := by
    clear hnd hlen hdvd
    induction I with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, intListSum_cons, List.sum_cons, Int.natCast_add, ih]
  rw [hcast] at hdvd
  exact Int.ofNat_dvd.mp hdvd

end PolyExt
