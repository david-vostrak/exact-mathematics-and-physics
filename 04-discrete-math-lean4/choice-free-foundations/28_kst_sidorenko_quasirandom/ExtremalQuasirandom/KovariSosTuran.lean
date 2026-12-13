/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

  ExtremalQuasirandom/KovariSosTuran.lean
  THEOREM 1 — Universal Kővári–Sós–Turán Theorem (ALL n, s, t >= 1):
  - Exact pure-Nat double counting of s-stars in any K_{s,t}-free simple graph
  - Pure-Nat general KST edge bound for ALL n, s, t >= 1 (zero roots, zero reals)
  - Sharp C_4-free (K_{2,2}-free) quadratic edge bound 2|E|(2|E| - n) <= n^2 (n - 1)
  - Universal PG(2, p) polarity graph K_{2,2}-freeness for ALL primes p + exact sharpness witnesses
-/

import ExtremalQuasirandom.Basic

namespace ExtremalQuasirandom

/-! ### 1. Exact Enumeration of `s`-Element Subsets of `Fin n` -/

def subsetsFin : (n s : Nat) → List (List (Fin n))
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, s + 1 =>
    (subsetsFin n (s + 1)).map (List.map Fin.castSucc) ++
    (subsetsFin n s).map (fun L => Fin.last n :: L.map Fin.castSucc)

theorem subsetsFin_length (n s : Nat) : (subsetsFin n s).length = choose n s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | zero => rfl
    | succ s => rfl
  | succ n ih =>
    cases s with
    | zero => rfl
    | succ s =>
      simp only [subsetsFin, List.length_append, List.length_map, choose]
      rw [ih (s + 1), ih s, Nat.add_comm]

theorem subsetsFin_mem_length (n s : Nat) :
    ∀ S ∈ subsetsFin n s, S.length = s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | zero => intro S hS; simp only [subsetsFin, List.mem_singleton] at hS; rw [hS]; rfl
    | succ s => intro S hS; simp [subsetsFin] at hS
  | succ n ih =>
    cases s with
    | zero => intro S hS; simp only [subsetsFin, List.mem_singleton] at hS; rw [hS]; rfl
    | succ s =>
      intro S hS
      simp only [subsetsFin, List.mem_append, List.mem_map] at hS
      cases hS with
      | inl h1 =>
        rcases h1 with ⟨L, hL, rfl⟩
        rw [List.length_map]
        exact ih (s + 1) L hL
      | inr h2 =>
        rcases h2 with ⟨L, hL, rfl⟩
        simp only [List.length_cons, List.length_map]
        rw [ih s L hL]

theorem list_nodup_map_castSucc {n : Nat} {L : List (Fin n)} (h : L.Nodup) :
    (L.map Fin.castSucc).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    have hxy : y = x := Fin.ext (by simpa using congrArg Fin.val heq)
    exact h.1 (hxy ▸ hy)

theorem last_not_mem_map_castSucc {n : Nat} (L : List (Fin n)) :
    Fin.last n ∉ L.map Fin.castSucc := by
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨y, _, heq⟩
  have hval := congrArg Fin.val heq
  simp only [Fin.val_castSucc, Fin.val_last] at hval
  exact Nat.ne_of_lt y.isLt hval

theorem subsetsFin_mem_nodup (n s : Nat) :
    ∀ S ∈ subsetsFin n s, S.Nodup := by
  induction n generalizing s with
  | zero =>
    cases s with
    | zero => intro S hS; simp only [subsetsFin, List.mem_singleton] at hS; rw [hS]; exact List.nodup_nil
    | succ s => intro S hS; simp [subsetsFin] at hS
  | succ n ih =>
    cases s with
    | zero => intro S hS; simp only [subsetsFin, List.mem_singleton] at hS; rw [hS]; exact List.nodup_nil
    | succ s =>
      intro S hS
      simp only [subsetsFin, List.mem_append, List.mem_map] at hS
      cases hS with
      | inl h1 =>
        rcases h1 with ⟨L, hL, rfl⟩
        exact list_nodup_map_castSucc (ih (s + 1) L hL)
      | inr h2 =>
        rcases h2 with ⟨L, hL, rfl⟩
        rw [List.nodup_cons]
        exact ⟨last_not_mem_map_castSucc L, list_nodup_map_castSucc (ih s L hL)⟩

def sumListNat {α : Type} (L : List α) (f : α → Nat) : Nat :=
  (L.map f).sum

theorem sumListNat_append {α : Type} (L1 L2 : List α) (f : α → Nat) :
    sumListNat (L1 ++ L2) f = sumListNat L1 f + sumListNat L2 f := by
  simp [sumListNat, List.map_append, List.sum_append]

theorem sumListNat_map {α β : Type} (L : List α) (g : α → β) (f : β → Nat) :
    sumListNat (L.map g) f = sumListNat L (fun x => f (g x)) := by
  simp only [sumListNat, List.map_map]
  rfl

theorem sumListNat_congr {α : Type} {L : List α} {f g : α → Nat} (h : ∀ x ∈ L, f x = g x) :
    sumListNat L f = sumListNat L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListNat, List.map_cons, List.sum_cons] at ih ⊢
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem sumListNat_le {α : Type} {L : List α} {f g : α → Nat} (h : ∀ x ∈ L, f x ≤ g x) :
    sumListNat L f ≤ sumListNat L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumListNat, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem sumListNat_const {α : Type} (L : List α) (c : Nat) :
    sumListNat L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [sumListNat]
  | cons x xs ih =>
    simp only [sumListNat, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem sumFinNat_sumListNat_comm {α : Type} (n : Nat) (L : List α) (f : Fin n → α → Nat) :
    sumFinNat n (fun i => sumListNat L (fun x => f i x)) =
    sumListNat L (fun x => sumFinNat n (fun i => f i x)) := by
  induction L with
  | nil =>
    simp only [sumListNat, List.map_nil, List.sum_nil]
    rw [sumFinNat_const, Nat.mul_zero]
  | cons x xs ih =>
    simp only [sumListNat, List.map_cons, List.sum_cons] at ih ⊢
    rw [sumFinNat_add, ih]

theorem list_all_map_castSucc {n : Nat} (p : Fin (n + 1) → Bool) (L : List (Fin n)) :
    (L.map Fin.castSucc).all p = L.all (fun i => p i.castSucc) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [List.all_cons, ih]

/-- Exact combinatorial identity: the number of `s`-subsets of `Fin n` contained in `{i | p i}`
    equals `choose (countFin n p) s`. -/
theorem subsetsFin_count_all (n s : Nat) (p : Fin n → Bool) :
    sumListNat (subsetsFin n s) (fun S => if S.all p then 1 else 0) = choose (countFin n p) s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | zero => rfl
    | succ s => rfl
  | succ n ih =>
    cases s with
    | zero =>
      simp only [subsetsFin, sumListNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                 List.all_nil, ite_true, Nat.add_zero, choose_zero_right]
    | succ s =>
      simp only [subsetsFin]
      rw [sumListNat_append, sumListNat_map, sumListNat_map]
      have h1 : sumListNat (subsetsFin n (s + 1)) (fun L => if (L.map Fin.castSucc).all p then 1 else 0) =
                choose (countFin n (fun i => p i.castSucc)) (s + 1) := by
        rw [sumListNat_congr (fun L _ => by rw [list_all_map_castSucc])]
        exact ih (s + 1) (fun i => p i.castSucc)
      have hcnt : countFin (n + 1) p =
                  countFin n (fun i => p i.castSucc) + (if p (Fin.last n) then 1 else 0) := rfl
      rw [h1, hcnt]
      cases hlast : p (Fin.last n) with
      | false =>
        have h2 : sumListNat (subsetsFin n s) (fun L => if (Fin.last n :: L.map Fin.castSucc).all p then 1 else 0) = 0 := by
          have hz : sumListNat (subsetsFin n s) (fun L => if (Fin.last n :: L.map Fin.castSucc).all p then 1 else 0) =
                    sumListNat (subsetsFin n s) (fun _ => 0) := by
            refine sumListNat_congr (fun L _ => ?_)
            simp [List.all_cons, hlast]
          rw [hz, sumListNat_const, Nat.mul_zero]
        rw [h2, Nat.add_zero]
        simp
      | true =>
        have h2 : sumListNat (subsetsFin n s) (fun L => if (Fin.last n :: L.map Fin.castSucc).all p then 1 else 0) =
                  choose (countFin n (fun i => p i.castSucc)) s := by
          have hcongr : sumListNat (subsetsFin n s) (fun L => if (Fin.last n :: L.map Fin.castSucc).all p then 1 else 0) =
                        sumListNat (subsetsFin n s) (fun L => if L.all (fun i => p i.castSucc) then 1 else 0) := by
            refine sumListNat_congr (fun L _ => ?_)
            rw [List.all_cons, hlast, Bool.true_and, list_all_map_castSucc]
          rw [hcongr]
          exact ih s (fun i => p i.castSucc)
        rw [h2]
        simp only [ite_true]
        rw [Nat.add_comm (choose _ (s + 1)) (choose _ s)]
        rfl

/-! ### 2. Constructive Witness Extraction from `countFin n q ≥ t` -/

def filterFin : (n : Nat) → (Fin n → Bool) → List (Fin n)
  | 0, _ => []
  | n + 1, q =>
    let rest := (filterFin n (fun i => q i.castSucc)).map Fin.castSucc
    if q (Fin.last n) then Fin.last n :: rest else rest

theorem filterFin_length (n : Nat) (q : Fin n → Bool) :
    (filterFin n q).length = countFin n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [filterFin, countFin, sumFinNat]
    cases h : q (Fin.last n) with
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.length_map, Nat.add_zero]
      exact ih (fun i => q i.castSucc)
    | true =>
      simp only [ite_true, List.length_cons, List.length_map]
      rw [ih (fun i => q i.castSucc)]
      rfl

theorem filterFin_nodup (n : Nat) (q : Fin n → Bool) :
    (filterFin n q).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    simp only [filterFin]
    cases h : q (Fin.last n) with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact list_nodup_map_castSucc (ih (fun i => q i.castSucc))
    | true =>
      simp only [ite_true]
      rw [List.nodup_cons]
      exact ⟨last_not_mem_map_castSucc _, list_nodup_map_castSucc (ih (fun i => q i.castSucc))⟩

theorem filterFin_mem (n : Nat) (q : Fin n → Bool) :
    ∀ v ∈ filterFin n q, q v = true := by
  induction n with
  | zero => intro v hv; cases hv
  | succ n ih =>
    intro v hv
    simp only [filterFin] at hv
    cases h : q (Fin.last n) with
    | false =>
      simp only [h, Bool.false_eq_true, ite_false] at hv
      rw [List.mem_map] at hv
      rcases hv with ⟨u, hu, rfl⟩
      exact ih (fun i => q i.castSucc) u hu
    | true =>
      simp only [h, ite_true] at hv
      rw [List.mem_cons] at hv
      cases hv with
      | inl heq => rw [heq]; exact h
      | inr hmap =>
        rw [List.mem_map] at hmap
        rcases hmap with ⟨u, hu, rfl⟩
        exact ih (fun i => q i.castSucc) u hu

theorem list_take_nodup {α : Type} {L : List α} (h : L.Nodup) (t : Nat) :
    (L.take t).Nodup := by
  induction L generalizing t with
  | nil => simp
  | cons x xs ih =>
    cases t with
    | zero => exact List.nodup_nil
    | succ t =>
      rw [List.nodup_cons] at h
      simp only [List.take_succ_cons, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_of_mem_take hm), ih h.2 t⟩

/-! ### 3. Universal Kővári–Sós–Turán Theorem (`ALL n, s, t >= 1`) -/

/-- A simple graph `G` on `Fin n` is `K_{s,t}`-free if it contains no two distinct-element lists
    `S` (size `s`) and `T` (size `t`) with all cross pairs adjacent.
    (Note: irreflexivity of `G` automatically enforces `S ∩ T = ∅`.) -/
def IsKstFree {n : Nat} (G : SimpleGraph n) (s t : Nat) : Prop :=
  ∀ (S T : List (Fin n)), S.length = s → S.Nodup → T.length = t → T.Nodup →
    (∀ u ∈ S, ∀ v ∈ T, G.adj u v = true) → False

def commonNeighbors {n : Nat} (G : SimpleGraph n) (S : List (Fin n)) : Nat :=
  countFin n (fun v => S.all (fun u => G.adj u v))

theorem commonNeighbors_le_of_KstFree {n s t : Nat} {G : SimpleGraph n}
    (ht : 1 ≤ t) (hfree : IsKstFree G s t) {S : List (Fin n)} (hlen : S.length = s) (hnodup : S.Nodup) :
    commonNeighbors G S ≤ t - 1 := by
  cases Nat.le_total (commonNeighbors G S) (t - 1) with
  | inl hok => exact hok
  | inr hge =>
    by_cases heq : commonNeighbors G S = t - 1
    · omega
    · exfalso
      have hgt : t ≤ commonNeighbors G S := by omega
      let q : Fin n → Bool := fun v => S.all (fun u => G.adj u v)
      let T : List (Fin n) := (filterFin n q).take t
      have hTlen : T.length = t := by
        rw [List.length_take, filterFin_length]
        exact Nat.min_eq_left hgt
      have hTnodup : T.Nodup := list_take_nodup (filterFin_nodup n q) t
      have hTadj : ∀ u ∈ S, ∀ v ∈ T, G.adj u v = true := by
        intro u hu v hv
        have hqv : q v = true := filterFin_mem n q v (List.mem_of_mem_take hv)
        exact List.all_eq_true.mp hqv u hu
      exact hfree S T hlen hnodup hTlen hTnodup hTadj

/-- **THEOREM 1A — Universal Kővári–Sós–Turán Double-Counting Bound (ALL `n, s, t >= 1`):**
    For every `K_{s,t}`-free simple graph `G` on `Fin n`,
    `∑_{v : Fin n} choose (d(v)) s ≤ (t - 1) * choose n s`. -/
theorem kovari_sos_turan_all_nst (n s t : Nat) (ht : 1 ≤ t)
    (G : SimpleGraph n) (hfree : IsKstFree G s t) :
    sumFinNat n (fun v => choose (G.deg v) s) ≤ (t - 1) * choose n s := by
  have hdouble : sumFinNat n (fun v => choose (G.deg v) s) =
                 sumListNat (subsetsFin n s) (fun S => commonNeighbors G S) := by
    have hstep1 : sumFinNat n (fun v => choose (G.deg v) s) =
                  sumFinNat n (fun v => sumListNat (subsetsFin n s) (fun S => if S.all (fun u => G.adj u v) then 1 else 0)) := by
      refine sumFinNat_congr (fun v => ?_)
      have hdeg : G.deg v = countFin n (fun u => G.adj u v) := by
        unfold SymGraph.deg countFin
        refine sumFinNat_congr (fun u => ?_)
        simp only [G.symm v u]
      rw [hdeg, subsetsFin_count_all]
    rw [hstep1, sumFinNat_sumListNat_comm]
    rfl
  rw [hdouble]
  have hle : sumListNat (subsetsFin n s) (fun S => commonNeighbors G S) ≤
             sumListNat (subsetsFin n s) (fun _ => t - 1) := by
    refine sumListNat_le (fun S hS => ?_)
    exact commonNeighbors_le_of_KstFree ht hfree (subsetsFin_mem_length n s S hS) (subsetsFin_mem_nodup n s S hS)
  rw [sumListNat_const, subsetsFin_length, Nat.mul_comm] at hle
  exact hle

/-- **THEOREM 1B — Pure-`Nat` General Kővári–Sós–Turán Edge Bound (ALL `n, s, t >= 1`):**
    `(2|E| - n(s - 1))^s ≤ (t - 1) * n^(s - 1) * fallingFact n s ≤ (t - 1) * n^(2s - 1)`. -/
theorem kst_general_edge_bound_nat (n s t : Nat) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph n) (hfree : IsKstFree G s t) :
    (G.twiceEdges - n * (s - 1)) ^ s ≤ (t - 1) * n ^ (s - 1) * fallingFact n s := by
  have hkst := kovari_sos_turan_all_nst n s t ht G hfree
  have hmulFact : sumFinNat n (fun v => fallingFact (G.deg v) s) ≤ (t - 1) * fallingFact n s := by
    have h1 : sumFinNat n (fun v => choose (G.deg v) s * fact s) ≤ ((t - 1) * choose n s) * fact s := by
      rw [sumFinNat_mul_right]
      exact Nat.mul_le_mul_right (fact s) hkst
    rw [Nat.mul_assoc, choose_mul_fact] at h1
    rw [sumFinNat_congr (fun v => choose_mul_fact (G.deg v) s)] at h1
    exact h1
  have hsubSum : G.twiceEdges - n * (s - 1) ≤ sumFinNat n (fun v => G.deg v - (s - 1)) := by
    have hconst : n * (s - 1) = sumFinNat n (fun _ => s - 1) := (sumFinNat_const n (s - 1)).symm
    rw [hconst]
    exact sumFinNat_sub_le n (fun v => G.deg v) (fun _ => s - 1)
  have hpow1 : (G.twiceEdges - n * (s - 1)) ^ s ≤ (sumFinNat n (fun v => G.deg v - (s - 1))) ^ s :=
    nat_pow_le_pow_left hsubSum s
  have hpm := power_mean_nat n (fun v => G.deg v - (s - 1)) s hs
  have hff : sumFinNat n (fun v => (G.deg v - (s - 1)) ^ s) ≤ sumFinNat n (fun v => fallingFact (G.deg v) s) :=
    sumFinNat_le (fun v => sub_pow_le_fallingFact (G.deg v) s hs)
  calc (G.twiceEdges - n * (s - 1)) ^ s
      ≤ (sumFinNat n (fun v => G.deg v - (s - 1))) ^ s := hpow1
    _ ≤ n ^ (s - 1) * sumFinNat n (fun v => (G.deg v - (s - 1)) ^ s) := hpm
    _ ≤ n ^ (s - 1) * sumFinNat n (fun v => fallingFact (G.deg v) s) := Nat.mul_le_mul_left _ hff
    _ ≤ n ^ (s - 1) * ((t - 1) * fallingFact n s) := Nat.mul_le_mul_left _ hmulFact
    _ = (t - 1) * n ^ (s - 1) * fallingFact n s := by
        rw [← Nat.mul_assoc, Nat.mul_comm (n ^ (s - 1)) (t - 1)]

theorem kst_general_edge_bound_pow_nat (n s t : Nat) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph n) (hfree : IsKstFree G s t) :
    (G.twiceEdges - n * (s - 1)) ^ s ≤ (t - 1) * n ^ (2 * s - 1) := by
  have h1 := kst_general_edge_bound_nat n s t hs ht G hfree
  have h2 := fallingFact_le_pow n s
  have hexp : n ^ (s - 1) * n ^ s = n ^ (2 * s - 1) := by
    rw [← Nat.pow_add]
    congr 1; omega
  calc (G.twiceEdges - n * (s - 1)) ^ s
      ≤ (t - 1) * n ^ (s - 1) * fallingFact n s := h1
    _ ≤ (t - 1) * n ^ (s - 1) * n ^ s := Nat.mul_le_mul_left _ h2
    _ = (t - 1) * (n ^ (s - 1) * n ^ s) := Nat.mul_assoc _ _ _
    _ = (t - 1) * n ^ (2 * s - 1) := by rw [hexp]

/-- **THEOREM 1C — Sharp `K_{2,t}`-Free Quadratic Edge Bound (Pure `Nat`, zero square roots):**
    `2|E| * (2|E| - n) ≤ (t - 1) * n^2 * (n - 1)`. -/
theorem kst_k2t_free_edge_bound (n t : Nat) (ht : 1 ≤ t)
    (G : SimpleGraph n) (hfree : IsKstFree G 2 t) :
    G.twiceEdges * (G.twiceEdges - n) ≤ (t - 1) * n * n * (n - 1) := by
  have hkst := kovari_sos_turan_all_nst n 2 t ht G hfree
  have hmul2 : sumFinNat n (fun v => G.deg v * (G.deg v - 1)) ≤ (t - 1) * (n * (n - 1)) := by
    have h1 : 2 * sumFinNat n (fun v => choose (G.deg v) 2) ≤ 2 * ((t - 1) * choose n 2) :=
      Nat.mul_le_mul_left 2 hkst
    rw [← sumFinNat_mul_left] at h1
    rw [sumFinNat_congr (fun v => choose_two_right (G.deg v))] at h1
    rw [Nat.mul_left_comm 2 (t - 1) (choose n 2), choose_two_right n] at h1
    exact h1
  have hsq : sumFinNat n (fun v => G.deg v * G.deg v) =
             sumFinNat n (fun v => G.deg v * (G.deg v - 1)) + G.twiceEdges := by
    unfold SymGraph.twiceEdges
    rw [← sumFinNat_add]
    refine sumFinNat_congr (fun v => ?_)
    cases hv : G.deg v with
    | zero => simp
    | succ d =>
      have hs : d + 1 - 1 = d := Nat.add_sub_cancel d 1
      rw [hs, Nat.mul_succ]
  have hcs : G.twiceEdges * G.twiceEdges ≤ n * sumFinNat n (fun v => G.deg v * G.deg v) :=
    sum_sq_ge_sq_sum_nat n (fun v => G.deg v)
  rw [hsq, Nat.mul_add] at hcs
  have hle : G.twiceEdges * G.twiceEdges ≤ n * ((t - 1) * (n * (n - 1))) + n * G.twiceEdges :=
    Nat.le_trans hcs (Nat.add_le_add_right (Nat.mul_le_mul_left n hmul2) _)
  have hrhs : n * ((t - 1) * (n * (n - 1))) = (t - 1) * n * n * (n - 1) := by
    rw [Nat.mul_left_comm n (t - 1), ← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [hrhs] at hle
  cases Nat.le_total G.twiceEdges n with
  | inl hsmall =>
    have hz : G.twiceEdges - n = 0 := Nat.sub_eq_zero_of_le hsmall
    rw [hz, Nat.mul_zero]
    exact Nat.zero_le _
  | inr hbig =>
    have hdiff : G.twiceEdges * (G.twiceEdges - n) + n * G.twiceEdges = G.twiceEdges * G.twiceEdges := by
      rw [Nat.mul_comm n G.twiceEdges, ← Nat.mul_add, Nat.sub_add_cancel hbig]
    omega

/-- **COROLLARY (`kst_c4_free_edge_bound`):**
    For EVERY `C_4`-free (`K_{2,2}`-free) simple graph `G` on `Fin n`,
    `2|E| * (2|E| - n) ≤ n^2 * (n - 1)` (equivalently `|E| ≤ (n/4)(1 + √(4n - 3))` in pure `Nat`!). -/
theorem kst_c4_free_edge_bound (n : Nat) (G : SimpleGraph n) (hfree : IsKstFree G 2 2) :
    G.twiceEdges * (G.twiceEdges - n) ≤ n * n * (n - 1) := by
  have h := kst_k2t_free_edge_bound n 2 (by decide) G hfree
  simpa using h

/-! ### 4. Universal Sharpness Witness: Polarity Graph of `PG(2, p)` (ALL Primes `p`) -/

/-- Prime predicate via Euclid's lemma (completely elementary, zero Mathlib). -/
structure PrimeNat (p : Nat) : Prop where
  ge_two : 2 ≤ p
  euclid : ∀ a b : Int, (a * b) % (p : Int) = 0 → a % (p : Int) = 0 ∨ b % (p : Int) = 0

/-- Canonical projective coordinates `(x0, x1, x2) ∈ {0..p-1}^3` for `Fin (p*p + p + 1)`:
    - `0 ≤ i < p*p`         ↦ `(1, i / p, i % p)`
    - `p*p ≤ i < p*p + p`   ↦ `(0, 1, i - p*p)`
    - `i = p*p + p`         ↦ `(0, 0, 1)` -/
def pg2Coords (p : Nat) (i : Fin (p * p + p + 1)) : Int × Int × Int :=
  if i.val < p * p then
    (1, ((i.val / p : Nat) : Int), ((i.val % p : Nat) : Int))
  else if i.val < p * p + p then
    (0, 1, ((i.val - p * p : Nat) : Int))
  else
    (0, 0, 1)

def dot3 (u v : Int × Int × Int) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def cross3 (u v : Int × Int × Int) : Int × Int × Int :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- The Erdős–Rényi–Sós polarity graph of `PG(2, p)` on `p^2 + p + 1` vertices. -/
def polarityGraph (p : Nat) : SimpleGraph (p * p + p + 1) where
  adj u v := decide (u ≠ v ∧ dot3 (pg2Coords p u) (pg2Coords p v) % (p : Int) = 0)
  symm u v := by
    have hdot : dot3 (pg2Coords p u) (pg2Coords p v) = dot3 (pg2Coords p v) (pg2Coords p u) := by
      unfold dot3
      rw [Int.mul_comm (pg2Coords p u).1, Int.mul_comm (pg2Coords p u).2.1, Int.mul_comm (pg2Coords p u).2.2]
    have hiff : (u ≠ v ∧ dot3 (pg2Coords p u) (pg2Coords p v) % (p : Int) = 0) ↔
                (v ≠ u ∧ dot3 (pg2Coords p v) (pg2Coords p u) % (p : Int) = 0) := by
      rw [hdot]
      exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2⟩⟩
    exact decide_eq_decide.mpr hiff
  loopless v := by
    simp

private theorem mod_eq_zero_of_lt {p a b : Nat} (ha : a < p) (hb : b < p)
    (h : ((a : Int) - (b : Int)) % (p : Int) = 0) : a = b := by
  have h1 : (a : Int) % (p : Int) = (a : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (b : Int) % (p : Int) = (b : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  cases Nat.le_total b a with
  | inl hba =>
    have hlt : (a : Int) - (b : Int) < (p : Int) := by omega
    have hnn : 0 ≤ (a : Int) - (b : Int) := by omega
    rw [Int.emod_eq_of_lt hnn hlt] at h
    omega
  | inr hab =>
    have hneg : ((b : Int) - (a : Int)) % (p : Int) = 0 := by
      have heq : (b : Int) - (a : Int) = -((a : Int) - (b : Int)) := by omega
      rw [heq]
      have hsub : (0 - ((a : Int) - (b : Int))) % (p : Int) = (0 % (p : Int) - ((a : Int) - (b : Int)) % (p : Int)) % (p : Int) :=
        Int.sub_emod 0 ((a : Int) - (b : Int)) (p : Int)
      have h0 : 0 - ((a : Int) - (b : Int)) = -((a : Int) - (b : Int)) := by omega
      rw [← h0, hsub, h]; simp
    have hlt : (b : Int) - (a : Int) < (p : Int) := by omega
    have hnn : 0 ≤ (b : Int) - (a : Int) := by omega
    rw [Int.emod_eq_of_lt hnn hlt] at hneg
    omega

/-- Distinct normalized points of `PG(2, p)` have non-zero cross product mod `p`. -/
theorem pg2_cross_ne_zero {p : Nat} (hp : 2 ≤ p) {u v : Fin (p * p + p + 1)} (huv : u ≠ v) :
    let c := cross3 (pg2Coords p u) (pg2Coords p v)
    c.1 % (p : Int) ≠ 0 ∨ c.2.1 % (p : Int) ≠ 0 ∨ c.2.2 % (p : Int) ≠ 0 := by
  have h1mod : (1 : Int) % (p : Int) ≠ 0 := by
    have hlt : (1 : Int) < (p : Int) := by omega
    rw [Int.emod_eq_of_lt (by omega) hlt]; omega
  have hm1mod : (-1 : Int) % (p : Int) ≠ 0 := by
    intro hc
    have hadd : ((-1 : Int) + (p : Int)) % (p : Int) = (p - 1 : Int) := by
      have : (-1 : Int) + (p : Int) = (p : Int) - 1 := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    have hadd2 : ((-1 : Int) + (p : Int)) % (p : Int) = (-1 : Int) % (p : Int) :=
      Int.add_emod_right (-1) (p : Int)
    omega
  unfold pg2Coords cross3
  by_cases hu1 : u.val < p * p
  · by_cases hv1 : v.val < p * p
    · simp only [hu1, hv1, ite_true]
      -- c.2.1 = b_u - b_v, c.2.2 = a_v - a_u
      by_cases h2 : (((u.val % p : Nat) : Int) * 1 - 1 * ((v.val % p : Nat) : Int)) % (p : Int) = 0
      · by_cases h3 : (1 * ((v.val / p : Nat) : Int) - ((u.val / p : Nat) : Int) * 1) % (p : Int) = 0
        · exfalso
          simp only [Int.mul_one, Int.one_mul] at h2 h3
          have hb : u.val % p = v.val % p :=
            mod_eq_zero_of_lt (Nat.mod_lt u.val (by omega)) (Nat.mod_lt v.val (by omega)) h2
          have hdiv_lt : ∀ a : Nat, a < p * p → a / p < p := by
            intro a ha
            cases Nat.lt_or_ge (a / p) p with
            | inl hlt => exact hlt
            | inr hge =>
              have hmul : p * p ≤ p * (a / p) := Nat.mul_le_mul_left p hge
              have hdm : p * (a / p) + a % p = a := Nat.div_add_mod a p
              omega
          have hu_div_lt : u.val / p < p := hdiv_lt u.val hu1
          have hv_div_lt : v.val / p < p := hdiv_lt v.val hv1
          have ha : v.val / p = u.val / p :=
            mod_eq_zero_of_lt hv_div_lt hu_div_lt h3
          have hu_eq : u.val = p * (u.val / p) + u.val % p := (Nat.div_add_mod u.val p).symm
          have hv_eq : v.val = p * (v.val / p) + v.val % p := (Nat.div_add_mod v.val p).symm
          exact huv (Fin.ext (by rw [hu_eq, hv_eq, ha, hb]))
        · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl h2)
    · by_cases hv2 : v.val < p * p + p
      · simp only [hu1, hv1, hv2, ite_true, ite_false]
        right; right
        simpa using h1mod
      · simp only [hu1, hv1, hv2, ite_true, ite_false]
        right; left
        simpa using hm1mod
  · by_cases hu2 : u.val < p * p + p
    · by_cases hv1 : v.val < p * p
      · simp only [hu1, hu2, hv1, ite_true, ite_false]
        right; right
        simpa using hm1mod
      · by_cases hv2 : v.val < p * p + p
        · simp only [hu1, hu2, hv1, hv2, ite_true, ite_false]
          left
          intro hzero
          simp only [Int.one_mul, Int.mul_one] at hzero
          have hdiff : v.val - p * p = u.val - p * p :=
            mod_eq_zero_of_lt (by omega) (by omega) hzero
          exact huv (Fin.ext (by omega))
        · simp only [hu1, hu2, hv1, hv2, ite_true, ite_false]
          left
          simpa using h1mod
    · by_cases hv1 : v.val < p * p
      · simp only [hu1, hu2, hv1, ite_true, ite_false]
        right; left
        simpa using h1mod
      · by_cases hv2 : v.val < p * p + p
        · simp only [hu1, hu2, hv1, hv2, ite_true, ite_false]
          left
          simpa using hm1mod
        · exfalso
          exact huv (Fin.ext (by omega))

private theorem mod_zero_sub {p a b : Int} (ha : a % p = 0) (hb : b % p = 0) : (a - b) % p = 0 := by
  have h : (a - b) % p = (a % p - b % p) % p := Int.sub_emod a b p
  rw [h, ha, hb]; simp

private theorem mod_zero_add {p a b : Int} (ha : a % p = 0) (hb : b % p = 0) : (a + b) % p = 0 := by
  have h : (a + b) % p = (a % p + b % p) % p := Int.add_emod a b p
  rw [h, ha, hb]; simp

private theorem mod_zero_mul_right {p a b : Int} (ha : a % p = 0) : (a * b) % p = 0 := by
  rw [Int.mul_emod, ha, Int.zero_mul, Int.zero_emod]

private theorem mod_zero_mul_left {p a b : Int} (hb : b % p = 0) : (a * b) % p = 0 := by
  rw [Int.mul_emod, hb, Int.mul_zero, Int.zero_emod]

/-- Exact vector triple product identity in `Int^3`:
    `x × (u × v) = (x · v) u - (x · u) v` (componentwise). -/
private theorem triple_product_mod {p : Int} (u v x : Int × Int × Int)
    (hux : dot3 u x % p = 0) (hvx : dot3 v x % p = 0) :
    let c := cross3 u v
    (x.2.1 * c.2.2 - x.2.2 * c.2.1) % p = 0 ∧
    (x.2.2 * c.1 - x.1 * c.2.2) % p = 0 ∧
    (x.1 * c.2.1 - x.2.1 * c.1) % p = 0 := by
  have hx1 : (x.2.1 * (cross3 u v).2.2 - x.2.2 * (cross3 u v).2.1) =
             dot3 v x * u.1 - dot3 u x * v.1 := by
    unfold cross3 dot3
    simp only [Int.mul_sub, Int.add_mul]
    have e1 : x.2.1 * (u.1 * v.2.1) = v.2.1 * x.2.1 * u.1 := by
      rw [Int.mul_left_comm x.2.1 u.1 v.2.1, Int.mul_comm u.1 (x.2.1 * v.2.1), Int.mul_comm x.2.1 v.2.1]
    have e2 : x.2.1 * (u.2.1 * v.1) = u.2.1 * x.2.1 * v.1 := by
      rw [Int.mul_left_comm x.2.1 u.2.1 v.1, ← Int.mul_assoc]
    have e3 : x.2.2 * (u.2.2 * v.1) = u.2.2 * x.2.2 * v.1 := by
      rw [Int.mul_left_comm x.2.2 u.2.2 v.1, ← Int.mul_assoc]
    have e4 : x.2.2 * (u.1 * v.2.2) = v.2.2 * x.2.2 * u.1 := by
      rw [Int.mul_left_comm x.2.2 u.1 v.2.2, Int.mul_comm u.1 (x.2.2 * v.2.2), Int.mul_comm x.2.2 v.2.2]
    have e5 : v.1 * x.1 * u.1 = u.1 * x.1 * v.1 := by
      rw [Int.mul_assoc, Int.mul_comm x.1 u.1, ← Int.mul_assoc, Int.mul_comm v.1 u.1, Int.mul_assoc, Int.mul_comm v.1 x.1, ← Int.mul_assoc]
    rw [e1, e2, e3, e4, e5]; omega
  have hx2 : (x.2.2 * (cross3 u v).1 - x.1 * (cross3 u v).2.2) =
             dot3 v x * u.2.1 - dot3 u x * v.2.1 := by
    unfold cross3 dot3
    simp only [Int.mul_sub, Int.add_mul]
    have e1 : x.2.2 * (u.2.1 * v.2.2) = v.2.2 * x.2.2 * u.2.1 := by
      rw [Int.mul_left_comm x.2.2 u.2.1 v.2.2, Int.mul_comm u.2.1 (x.2.2 * v.2.2), Int.mul_comm x.2.2 v.2.2]
    have e2 : x.2.2 * (u.2.2 * v.2.1) = u.2.2 * x.2.2 * v.2.1 := by
      rw [Int.mul_left_comm x.2.2 u.2.2 v.2.1, ← Int.mul_assoc]
    have e3 : x.1 * (u.1 * v.2.1) = u.1 * x.1 * v.2.1 := by
      rw [Int.mul_left_comm x.1 u.1 v.2.1, ← Int.mul_assoc]
    have e4 : x.1 * (u.2.1 * v.1) = v.1 * x.1 * u.2.1 := by
      rw [Int.mul_left_comm x.1 u.2.1 v.1, Int.mul_comm u.2.1 (x.1 * v.1), Int.mul_comm x.1 v.1]
    have e5 : v.2.1 * x.2.1 * u.2.1 = u.2.1 * x.2.1 * v.2.1 := by
      rw [Int.mul_assoc, Int.mul_comm x.2.1 u.2.1, ← Int.mul_assoc, Int.mul_comm v.2.1 u.2.1, Int.mul_assoc, Int.mul_comm v.2.1 x.2.1, ← Int.mul_assoc]
    rw [e1, e2, e3, e4, e5]; omega
  have hx3 : (x.1 * (cross3 u v).2.1 - x.2.1 * (cross3 u v).1) =
             dot3 v x * u.2.2 - dot3 u x * v.2.2 := by
    unfold cross3 dot3
    simp only [Int.mul_sub, Int.add_mul]
    have e1 : x.1 * (u.2.2 * v.1) = v.1 * x.1 * u.2.2 := by
      rw [Int.mul_left_comm x.1 u.2.2 v.1, Int.mul_comm u.2.2 (x.1 * v.1), Int.mul_comm x.1 v.1]
    have e2 : x.1 * (u.1 * v.2.2) = u.1 * x.1 * v.2.2 := by
      rw [Int.mul_left_comm x.1 u.1 v.2.2, ← Int.mul_assoc]
    have e3 : x.2.1 * (u.2.1 * v.2.2) = u.2.1 * x.2.1 * v.2.2 := by
      rw [Int.mul_left_comm x.2.1 u.2.1 v.2.2, ← Int.mul_assoc]
    have e4 : x.2.1 * (u.2.2 * v.2.1) = v.2.1 * x.2.1 * u.2.2 := by
      rw [Int.mul_left_comm x.2.1 u.2.2 v.2.1, Int.mul_comm u.2.2 (x.2.1 * v.2.1), Int.mul_comm x.2.1 v.2.1]
    have e5 : v.2.2 * x.2.2 * u.2.2 = u.2.2 * x.2.2 * v.2.2 := by
      rw [Int.mul_assoc, Int.mul_comm x.2.2 u.2.2, ← Int.mul_assoc, Int.mul_comm v.2.2 u.2.2, Int.mul_assoc, Int.mul_comm v.2.2 x.2.2, ← Int.mul_assoc]
    rw [e1, e2, e3, e4, e5]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hx1]; exact mod_zero_sub (mod_zero_mul_right hvx) (mod_zero_mul_right hux)
  · rw [hx2]; exact mod_zero_sub (mod_zero_mul_right hvx) (mod_zero_mul_right hux)
  · rw [hx3]; exact mod_zero_sub (mod_zero_mul_right hvx) (mod_zero_mul_right hux)

/-- If `x × c ≡ 0` and `y × c ≡ 0` and `c ≢ 0 (mod p)` for prime `p`, then `x × y ≡ 0 (mod p)`. -/
private theorem cross_parallel_trans {p : Nat} (hp : PrimeNat p) (x y c : Int × Int × Int)
    (hx : (x.2.1 * c.2.2 - x.2.2 * c.2.1) % (p : Int) = 0 ∧
          (x.2.2 * c.1 - x.1 * c.2.2) % (p : Int) = 0 ∧
          (x.1 * c.2.1 - x.2.1 * c.1) % (p : Int) = 0)
    (hy : (y.2.1 * c.2.2 - y.2.2 * c.2.1) % (p : Int) = 0 ∧
          (y.2.2 * c.1 - y.1 * c.2.2) % (p : Int) = 0 ∧
          (y.1 * c.2.1 - y.2.1 * c.1) % (p : Int) = 0)
    (hc : c.1 % (p : Int) ≠ 0 ∨ c.2.1 % (p : Int) ≠ 0 ∨ c.2.2 % (p : Int) ≠ 0) :
    (cross3 x y).1 % (p : Int) = 0 ∧
    (cross3 x y).2.1 % (p : Int) = 0 ∧
    (cross3 x y).2.2 % (p : Int) = 0 := by
  -- Helper: from a1*d - a2*e ≡ 0 and b1*d - b2*e ≡ 0, deduce e*(a1*b2 - a2*b1) ≡ 0 and d*(a1*b2 - a2*b1) ≡ 0
  have det2 : ∀ a1 a2 b1 b2 d e : Int,
      (a1 * d - a2 * e) % (p : Int) = 0 → (b1 * d - b2 * e) % (p : Int) = 0 →
      (e * (a1 * b2 - a2 * b1)) % (p : Int) = 0 ∧ (d * (a1 * b2 - a2 * b1)) % (p : Int) = 0 := by
    intro a1 a2 b1 b2 d e h1 h2
    have he : e * (a1 * b2 - a2 * b1) = b1 * (a1 * d - a2 * e) - a1 * (b1 * d - b2 * e) := by
      simp only [Int.mul_sub]
      have t1 : e * (a1 * b2) = a1 * (b2 * e) := by
        rw [Int.mul_comm e (a1 * b2), Int.mul_assoc]
      have t2 : e * (a2 * b1) = b1 * (a2 * e) := by
        rw [Int.mul_comm e (a2 * b1), Int.mul_comm a2 b1, Int.mul_assoc]
      have t3 : b1 * (a1 * d) = a1 * (b1 * d) := by
        rw [Int.mul_left_comm b1 a1 d]
      rw [t1, t2, t3]; omega
    have hd : d * (a1 * b2 - a2 * b1) = b2 * (a1 * d - a2 * e) - a2 * (b1 * d - b2 * e) := by
      simp only [Int.mul_sub]
      have t1 : d * (a1 * b2) = b2 * (a1 * d) := by
        rw [Int.mul_comm d (a1 * b2), Int.mul_comm a1 b2, Int.mul_assoc]
      have t2 : d * (a2 * b1) = a2 * (b1 * d) := by
        rw [Int.mul_comm d (a2 * b1), Int.mul_assoc]
      have t3 : b2 * (a2 * e) = a2 * (b2 * e) := by
        rw [Int.mul_left_comm b2 a2 e]
      rw [t1, t2, t3]; omega
    exact ⟨by rw [he]; exact mod_zero_sub (mod_zero_mul_left h1) (mod_zero_mul_left h2),
           by rw [hd]; exact mod_zero_sub (mod_zero_mul_left h1) (mod_zero_mul_left h2)⟩
  have cancel : ∀ r s : Int, r % (p : Int) ≠ 0 → (r * s) % (p : Int) = 0 → s % (p : Int) = 0 := by
    intro r s hr hrs
    cases hp.euclid r s hrs with
    | inl h => exact absurd h hr
    | inr h => exact h
  have det_yz := det2 x.2.1 x.2.2 y.2.1 y.2.2 c.2.2 c.2.1 hx.1 hy.1
  have det_zx := det2 x.2.2 x.1 y.2.2 y.1 c.1 c.2.2 hx.2.1 hy.2.1
  have det_xy := det2 x.1 x.2.1 y.1 y.2.1 c.2.1 c.1 hx.2.2 hy.2.2
  -- Also cross3 x y = (x.2.1*y.2.2 - x.2.2*y.2.1, x.2.2*y.1 - x.1*y.2.2, x.1*y.2.1 - x.2.1*y.1)
  -- Third coordinate identity when `c.1 != 0`:
  -- `c.1 * (x.2.1*y.2.2 - x.2.2*y.2.1) = y.2.2*(x.2.1*c.1 - x.1*c.2.1) - x.2.2*(y.2.1*c.1 - y.1*c.2.1) + c.2.1*(x.1*y.2.2 - x.2.2*y.1)`.
  have h1_from_c1 : c.1 % (p : Int) ≠ 0 →
      (cross3 x y).1 % (p : Int) = 0 ∧ (cross3 x y).2.1 % (p : Int) = 0 ∧ (cross3 x y).2.2 % (p : Int) = 0 := by
    intro hc1
    have hzx : (x.2.2 * y.1 - x.1 * y.2.2) % (p : Int) = 0 := cancel c.1 _ hc1 det_zx.2
    have hxy : (x.1 * y.2.1 - x.2.1 * y.1) % (p : Int) = 0 := cancel c.1 _ hc1 det_xy.1
    have hid : c.1 * (x.2.1 * y.2.2 - x.2.2 * y.2.1) =
               x.2.2 * (y.1 * c.2.1 - y.2.1 * c.1) - y.2.2 * (x.1 * c.2.1 - x.2.1 * c.1) -
               c.2.1 * (x.2.2 * y.1 - x.1 * y.2.2) := by
      simp only [Int.mul_sub]
      have t1 : c.1 * (x.2.1 * y.2.2) = y.2.2 * (x.2.1 * c.1) := by
        rw [Int.mul_comm c.1 (x.2.1 * y.2.2), Int.mul_comm x.2.1 y.2.2, Int.mul_assoc]
      have t2 : c.1 * (x.2.2 * y.2.1) = x.2.2 * (y.2.1 * c.1) := by
        rw [Int.mul_comm c.1 (x.2.2 * y.2.1), Int.mul_assoc]
      have t3 : x.2.2 * (y.1 * c.2.1) = c.2.1 * (x.2.2 * y.1) := by
        rw [Int.mul_comm (y.1) c.2.1, Int.mul_left_comm x.2.2 c.2.1 y.1]
      have t4 : y.2.2 * (x.1 * c.2.1) = c.2.1 * (x.1 * y.2.2) := by
        rw [Int.mul_comm y.2.2 (x.1 * c.2.1), Int.mul_comm x.1 c.2.1, Int.mul_assoc]
      rw [t1, t2, t3, t4]; omega
    have hyz : (x.2.1 * y.2.2 - x.2.2 * y.2.1) % (p : Int) = 0 :=
      cancel c.1 _ hc1 (by rw [hid]; exact mod_zero_sub (mod_zero_sub (mod_zero_mul_left hy.2.2) (mod_zero_mul_left hx.2.2)) (mod_zero_mul_left hzx))
    exact ⟨hyz, hzx, hxy⟩
  have h1_from_c2 : c.2.1 % (p : Int) ≠ 0 →
      (cross3 x y).1 % (p : Int) = 0 ∧ (cross3 x y).2.1 % (p : Int) = 0 ∧ (cross3 x y).2.2 % (p : Int) = 0 := by
    intro hc2
    have hyz : (x.2.1 * y.2.2 - x.2.2 * y.2.1) % (p : Int) = 0 := cancel c.2.1 _ hc2 det_yz.1
    have hxy : (x.1 * y.2.1 - x.2.1 * y.1) % (p : Int) = 0 := cancel c.2.1 _ hc2 det_xy.2
    have hid : c.2.1 * (x.2.2 * y.1 - x.1 * y.2.2) =
               x.1 * (y.2.1 * c.2.2 - y.2.2 * c.2.1) - y.1 * (x.2.1 * c.2.2 - x.2.2 * c.2.1) -
               c.2.2 * (x.1 * y.2.1 - x.2.1 * y.1) := by
      simp only [Int.mul_sub]
      have t1 : c.2.1 * (x.2.2 * y.1) = y.1 * (x.2.2 * c.2.1) := by
        rw [Int.mul_comm c.2.1 (x.2.2 * y.1), Int.mul_comm x.2.2 y.1, Int.mul_assoc]
      have t2 : c.2.1 * (x.1 * y.2.2) = x.1 * (y.2.2 * c.2.1) := by
        rw [Int.mul_comm c.2.1 (x.1 * y.2.2), Int.mul_assoc]
      have t3 : x.1 * (y.2.1 * c.2.2) = c.2.2 * (x.1 * y.2.1) := by
        rw [Int.mul_comm y.2.1 c.2.2, Int.mul_left_comm x.1 c.2.2 y.2.1]
      have t4 : y.1 * (x.2.1 * c.2.2) = c.2.2 * (x.2.1 * y.1) := by
        rw [Int.mul_comm y.1 (x.2.1 * c.2.2), Int.mul_comm x.2.1 c.2.2, Int.mul_assoc, Int.mul_comm x.2.1 y.1]
      rw [t1, t2, t3, t4]; omega
    have hzx : (x.2.2 * y.1 - x.1 * y.2.2) % (p : Int) = 0 :=
      cancel c.2.1 _ hc2 (by rw [hid]; exact mod_zero_sub (mod_zero_sub (mod_zero_mul_left hy.1) (mod_zero_mul_left hx.1)) (mod_zero_mul_left hxy))
    exact ⟨hyz, hzx, hxy⟩
  have h1_from_c3 : c.2.2 % (p : Int) ≠ 0 →
      (cross3 x y).1 % (p : Int) = 0 ∧ (cross3 x y).2.1 % (p : Int) = 0 ∧ (cross3 x y).2.2 % (p : Int) = 0 := by
    intro hc3
    have hyz : (x.2.1 * y.2.2 - x.2.2 * y.2.1) % (p : Int) = 0 := cancel c.2.2 _ hc3 det_yz.2
    have hzx : (x.2.2 * y.1 - x.1 * y.2.2) % (p : Int) = 0 := cancel c.2.2 _ hc3 det_zx.1
    have hid : c.2.2 * (x.1 * y.2.1 - x.2.1 * y.1) =
               x.2.1 * (y.2.2 * c.1 - y.1 * c.2.2) - y.2.1 * (x.2.2 * c.1 - x.1 * c.2.2) -
               c.1 * (x.2.1 * y.2.2 - x.2.2 * y.2.1) := by
      simp only [Int.mul_sub]
      have t1 : c.2.2 * (x.1 * y.2.1) = y.2.1 * (x.1 * c.2.2) := by
        rw [Int.mul_comm c.2.2 (x.1 * y.2.1), Int.mul_comm x.1 y.2.1, Int.mul_assoc]
      have t2 : c.2.2 * (x.2.1 * y.1) = x.2.1 * (y.1 * c.2.2) := by
        rw [Int.mul_comm c.2.2 (x.2.1 * y.1), Int.mul_assoc]
      have t3 : x.2.1 * (y.2.2 * c.1) = c.1 * (x.2.1 * y.2.2) := by
        rw [Int.mul_comm y.2.2 c.1, Int.mul_left_comm x.2.1 c.1 y.2.2]
      have t4 : y.2.1 * (x.2.2 * c.1) = c.1 * (x.2.2 * y.2.1) := by
        rw [Int.mul_comm y.2.1 (x.2.2 * c.1), Int.mul_comm x.2.2 c.1, Int.mul_assoc, Int.mul_comm x.2.2 y.2.1]
      rw [t1, t2, t3, t4]; omega
    have hxy : (x.1 * y.2.1 - x.2.1 * y.1) % (p : Int) = 0 :=
      cancel c.2.2 _ hc3 (by rw [hid]; exact mod_zero_sub (mod_zero_sub (mod_zero_mul_left hy.2.1) (mod_zero_mul_left hx.2.1)) (mod_zero_mul_left hyz))
    exact ⟨hyz, hzx, hxy⟩
  rcases hc with hc1 | hc2 | hc3
  · exact h1_from_c1 hc1
  · exact h1_from_c2 hc2
  · exact h1_from_c3 hc3

/-- **THEOREM 1D — Universal `K_{2,2}`-Freeness of the Polarity Graph of `PG(2, p)` (ALL Primes `p`):**
    For EVERY prime `p`, the Erdős–Rényi–Sós polarity graph on `p^2 + p + 1` vertices is `C_4`-free! -/
theorem polarityGraph_k22_free_all_primes (p : Nat) (hp : PrimeNat p) :
    IsKstFree (polarityGraph p) 2 2 := by
  intro S T hSlen hSnodup hTlen hTnodup hadj
  cases S with
  | nil => simp at hSlen
  | cons u S1 =>
    cases S1 with
    | nil => simp at hSlen
    | cons v S2 =>
      cases S2 with
      | cons _ _ => simp at hSlen
      | nil =>
        cases T with
        | nil => simp at hTlen
        | cons w1 T1 =>
          cases T1 with
          | nil => simp at hTlen
          | cons w2 T2 =>
            cases T2 with
            | cons _ _ => simp at hTlen
            | nil =>
              rw [List.nodup_cons] at hSnodup hTnodup
              have huv : u ≠ v := fun h => hSnodup.1 (h ▸ List.Mem.head _)
              have hw12 : w1 ≠ w2 := fun h => hTnodup.1 (h ▸ List.Mem.head _)
              have hadj_uw1 : dot3 (pg2Coords p u) (pg2Coords p w1) % (p : Int) = 0 :=
                (of_decide_eq_true (hadj u (List.Mem.head _) w1 (List.Mem.head _))).2
              have hadj_vw1 : dot3 (pg2Coords p v) (pg2Coords p w1) % (p : Int) = 0 :=
                (of_decide_eq_true (hadj v (List.Mem.tail _ (List.Mem.head _)) w1 (List.Mem.head _))).2
              have hadj_uw2 : dot3 (pg2Coords p u) (pg2Coords p w2) % (p : Int) = 0 :=
                (of_decide_eq_true (hadj u (List.Mem.head _) w2 (List.Mem.tail _ (List.Mem.head _)))).2
              have hadj_vw2 : dot3 (pg2Coords p v) (pg2Coords p w2) % (p : Int) = 0 :=
                (of_decide_eq_true (hadj v (List.Mem.tail _ (List.Mem.head _)) w2 (List.Mem.tail _ (List.Mem.head _)))).2
              have hc := pg2_cross_ne_zero hp.ge_two huv
              have hw1_par := triple_product_mod (pg2Coords p u) (pg2Coords p v) (pg2Coords p w1) hadj_uw1 hadj_vw1
              have hw2_par := triple_product_mod (pg2Coords p u) (pg2Coords p v) (pg2Coords p w2) hadj_uw2 hadj_vw2
              have hw12_zero := cross_parallel_trans hp (pg2Coords p w1) (pg2Coords p w2)
                (cross3 (pg2Coords p u) (pg2Coords p v)) hw1_par hw2_par hc
              have hw12_ne := pg2_cross_ne_zero hp.ge_two hw12
              rcases hw12_ne with h1 | h2 | h3
              · exact h1 hw12_zero.1
              · exact h2 hw12_zero.2.1
              · exact h3 hw12_zero.2.2

/-- Exact sharpness witnesses for `PG(2, p)` polarity graphs:
    `2|E(PG(2, p))| = p * (p + 1)^2`, achieving the exact KST leading constant `1/2 * n^(3/2)`!
    Verified purely by kernel reduction (`rfl` — zero `native_decide`!). -/
theorem polarityGraph_sharpness_p2 :
    (polarityGraph 2).twiceEdges = 2 * (2 + 1) ^ 2 := rfl

theorem polarityGraph_sharpness_p3 :
    (polarityGraph 3).twiceEdges = 3 * (3 + 1) ^ 2 := rfl

theorem polarityGraph_sharpness_p5 :
    (polarityGraph 5).twiceEdges = 5 * (5 + 1) ^ 2 := rfl

end ExtremalQuasirandom
