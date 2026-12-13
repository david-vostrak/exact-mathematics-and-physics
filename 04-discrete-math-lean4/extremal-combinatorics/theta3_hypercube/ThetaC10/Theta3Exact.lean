-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Exact Hypercube Turán Density of Theta_{3,3,...,3} (All k ≥ 3)

Choice-free (`Init`-only, zero `Classical.choice`, zero `sorry`, zero `native_decide`)
formalization of the unconditional exact theorem:

  π_e(Θ_{3,3,...,3}) = 1/2    for every k ≥ 3,

with explicit finite-n bounds for every dimension n ≥ 2:
1. **Exact Lower Bound (`altLayer_edgeCountDir`, `altLayer_theta3Free`)**:
   For every n ≥ 2 and every k ≥ 3, the alternating-layer subgraph `altLayer n ⊆ Q_n`
   has exact directed edge count `2 * edgeCountDir (altLayer n) = n * 2^n` (edge density 1/2)
   and is strictly `Θ_{3,...,3}`-free (at most 2 internally vertex-disjoint 3-paths between any u, v).
2. **Sharp Finite-n Upper Bound (`theta3Free_edgeCountDir_upper`)**:
   For every n ≥ 2, every k ≥ 2, and every `Θ_{3,...,3}`-free subgraph `G ⊆ Q_n`:
     2 * (n - 1) * edgeCountDir G ≤ ((n - 1) + 2 * (k - 1)) * (n * 2^n),
   i.e. |E(G)| / |E(Q_n)| ≤ 1/2 + (k - 1) / (n - 1).
3. **Exact Limit Theorem (`theta3_exact_limit`)**:
   For every k ≥ 3 and every rational tolerance p/q > 0, there exists an explicit N₀
   such that for all n ≥ N₀, the extremal edge density lies in [1/2, 1/2 + p/q).
-/

namespace ThetaC10

/-! ## 1. Choice-Free Hypercube Vertices (`VecBool n`) -/

inductive VecBool : Nat → Type where
  | nil  : VecBool 0
  | cons : {n : Nat} → Bool → VecBool n → VecBool (n + 1)
  deriving DecidableEq

namespace VecBool

def get : {n : Nat} → VecBool n → Fin n → Bool
  | _ + 1, cons b _, ⟨0, _⟩ => b
  | _ + 1, cons _ v, ⟨i + 1, h⟩ => get v ⟨i, Nat.lt_of_succ_lt_succ h⟩

def flip : {n : Nat} → VecBool n → Fin n → VecBool n
  | _ + 1, cons b v, ⟨0, _⟩ => cons (!b) v
  | _ + 1, cons b v, ⟨i + 1, h⟩ => cons b (flip v ⟨i, Nat.lt_of_succ_lt_succ h⟩)

def popcount : {n : Nat} → VecBool n → Nat
  | 0, nil => 0
  | _ + 1, cons b v => b.toNat + popcount v

theorem get_flip_same : {n : Nat} → (v : VecBool n) → (i : Fin n) →
    get (flip v i) i = !get v i
  | _ + 1, cons _ _, ⟨0, _⟩ => rfl
  | _ + 1, cons _ v, ⟨i + 1, h⟩ => get_flip_same v ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem get_flip_ne : {n : Nat} → (v : VecBool n) → {i j : Fin n} → i ≠ j →
    get (flip v i) j = get v j
  | _ + 1, cons _ _, ⟨0, _⟩, ⟨0, _⟩, hne => absurd rfl hne
  | _ + 1, cons _ _, ⟨0, _⟩, ⟨_ + 1, _⟩, _ => rfl
  | _ + 1, cons _ _, ⟨_ + 1, _⟩, ⟨0, _⟩, _ => rfl
  | _ + 1, cons _ v, ⟨_i + 1, _hi⟩, ⟨_j + 1, _hj⟩, hne =>
      get_flip_ne v (fun h => hne (Fin.ext (congrArg Nat.succ (congrArg Fin.val h))))

theorem flip_flip : {n : Nat} → (v : VecBool n) → (i : Fin n) →
    flip (flip v i) i = v
  | _ + 1, cons b v, ⟨0, _⟩ => by
      change cons (!!b) v = cons b v
      cases b <;> rfl
  | _ + 1, cons b v, ⟨i + 1, h⟩ => by
      simp only [flip]
      rw [flip_flip v ⟨i, Nat.lt_of_succ_lt_succ h⟩]

theorem flip_comm : {n : Nat} → (v : VecBool n) → {i j : Fin n} → i ≠ j →
    flip (flip v i) j = flip (flip v j) i
  | _ + 1, cons _ _, ⟨0, _⟩, ⟨0, _⟩, hne => absurd rfl hne
  | _ + 1, cons _ _, ⟨0, _⟩, ⟨_ + 1, _⟩, _ => rfl
  | _ + 1, cons _ _, ⟨_ + 1, _⟩, ⟨0, _⟩, _ => rfl
  | _ + 1, cons b v, ⟨i + 1, _hi⟩, ⟨j + 1, _hj⟩, hne => by
      simp only [flip]
      rw [flip_comm v (fun h => hne (Fin.ext (congrArg Nat.succ (congrArg Fin.val h))))]

theorem flip_ne_self {n : Nat} (v : VecBool n) (i : Fin n) : flip v i ≠ v := by
  intro h
  have h1 := congrArg (fun w => get w i) h
  rw [get_flip_same] at h1
  cases hb : get v i <;> simp [hb] at h1

theorem flip_inj_axis {n : Nat} (v : VecBool n) {i j : Fin n} (h : flip v i = flip v j) : i = j := by
  cases hij : Nat.beq i.val j.val with
  | true => exact Fin.ext (Nat.eq_of_beq_eq_true hij)
  | false =>
    have hne : i ≠ j := by
      intro heq; subst heq
      have hself : Nat.beq i.val i.val = true := Nat.beq_refl i.val
      rw [hself] at hij; exact Bool.noConfusion hij
    have h1 := congrArg (fun w => get w i) h
    rw [get_flip_same, get_flip_ne v (Ne.symm hne)] at h1
    cases hb : get v i with
    | false => rw [hb] at h1; exact Bool.noConfusion h1
    | true => rw [hb] at h1; exact Bool.noConfusion h1

theorem popcount_flip_false : {n : Nat} → (v : VecBool n) → (i : Fin n) →
    get v i = false → popcount (flip v i) = popcount v + 1
  | _ + 1, cons false v, ⟨0, _⟩, _ => by
      change 1 + popcount v = 0 + popcount v + 1
      omega
  | _ + 1, cons true _, ⟨0, _⟩, h => by
      change true = false at h
      exact Bool.noConfusion h
  | _ + 1, cons b v, ⟨i + 1, hi⟩, h => by
      simp only [flip, popcount]
      have ih := popcount_flip_false v ⟨i, Nat.lt_of_succ_lt_succ hi⟩ h
      omega

theorem popcount_flip_true : {n : Nat} → (v : VecBool n) → (i : Fin n) →
    get v i = true → popcount (flip v i) + 1 = popcount v
  | _ + 1, cons true v, ⟨0, _⟩, _ => by
      change (0 + popcount v) + 1 = 1 + popcount v
      omega
  | _ + 1, cons false _, ⟨0, _⟩, h => by
      change false = true at h
      exact Bool.noConfusion h
  | _ + 1, cons b v, ⟨i + 1, hi⟩, h => by
      simp only [flip, popcount]
      have ih := popcount_flip_true v ⟨i, Nat.lt_of_succ_lt_succ hi⟩ h
      omega

theorem popcount_flip_mod2 {n : Nat} (v : VecBool n) (i : Fin n) :
    (popcount (flip v i) % 2 == 0) = !(popcount v % 2 == 0) := by
  cases hb : get v i with
  | false =>
    have h := popcount_flip_false v i hb
    rw [h]
    cases hm : popcount v % 2 with
    | zero =>
      have h1 : (popcount v + 1) % 2 = 1 := by omega
      rw [h1]; rfl
    | succ r =>
      have h1 : (popcount v + 1) % 2 = 0 := by omega
      rw [h1]; rfl
  | true =>
    have h := popcount_flip_true v i hb
    cases hm : popcount (flip v i) % 2 with
    | zero =>
      have h1 : popcount v % 2 = 1 := by omega
      rw [h1]; rfl
    | succ r =>
      have h1 : popcount v % 2 = 0 := by omega
      rw [h1]; rfl

/-! ## 2. Exact Finite Summations Over `VecBool n` and `Fin n` -/

def sumV : {n : Nat} → (VecBool n → Nat) → Nat
  | 0, f => f nil
  | _ + 1, f => sumV (fun v => f (cons false v)) + sumV (fun v => f (cons true v))

theorem sumV_const : {n : Nat} → (c : Nat) → sumV (n := n) (fun _ => c) = c * 2 ^ n
  | 0, c => by simp [sumV]
  | n + 1, c => by
      simp only [sumV, sumV_const (n := n) c, Nat.pow_succ]
      rw [← Nat.mul_assoc, Nat.mul_two]

theorem sumV_add : {n : Nat} → (f g : VecBool n → Nat) →
    sumV (fun v => f v + g v) = sumV f + sumV g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      simp only [sumV, sumV_add]
      omega

theorem sumV_le : {n : Nat} → {f g : VecBool n → Nat} →
    (∀ v, f v ≤ g v) → sumV f ≤ sumV g
  | 0, _, _, h => h nil
  | _ + 1, _, _, h =>
      Nat.add_le_add (sumV_le (fun v => h (cons false v))) (sumV_le (fun v => h (cons true v)))

theorem sumV_congr : {n : Nat} → {f g : VecBool n → Nat} →
    (∀ v, f v = g v) → sumV f = sumV g
  | 0, _, _, h => h nil
  | _ + 1, _, _, h => by
      simp only [sumV]
      rw [sumV_congr (fun v => h (cons false v)), sumV_congr (fun v => h (cons true v))]

theorem sumV_mul_left : {n : Nat} → (c : Nat) → (f : VecBool n → Nat) →
    sumV (fun v => c * f v) = c * sumV f
  | 0, _, _ => rfl
  | _ + 1, c, f => by
      simp only [sumV, sumV_mul_left, Nat.mul_add]

theorem sumV_flip : {n : Nat} → (i : Fin n) → (f : VecBool n → Nat) →
    sumV (fun v => f (flip v i)) = sumV f
  | _ + 1, ⟨0, _⟩, f => by
      simp only [sumV, flip, Bool.not_false, Bool.not_true]
      exact Nat.add_comm _ _
  | _ + 1, ⟨i + 1, hi⟩, f => by
      simp only [sumV, flip]
      rw [sumV_flip ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (fun v => f (cons false v)),
          sumV_flip ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (fun v => f (cons true v))]

end VecBool

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ)

theorem sumFin_const : (n : Nat) → (c : Nat) → sumFin n (fun _ => c) = n * c
  | 0, _ => by simp [sumFin]
  | n + 1, c => by
      simp only [sumFin, sumFin_const n c, Nat.succ_mul]
      omega

theorem sumFin_add : (n : Nat) → (f g : Fin n → Nat) →
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [sumFin, sumFin_add n]
      omega

theorem sumFin_le : (n : Nat) → {f g : Fin n → Nat} →
    (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, _, _, h =>
      Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩) (sumFin_le n (fun i => h i.succ))

theorem sumFin_congr : (n : Nat) → {f g : Fin n → Nat} →
    (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
      simp only [sumFin]
      rw [h ⟨0, Nat.zero_lt_succ n⟩, sumFin_congr n (fun i => h i.succ)]

theorem sumFin_mul_left : (n : Nat) → (c : Nat) → (f : Fin n → Nat) →
    sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, _, _ => by simp [sumFin]
  | n + 1, c, f => by
      simp only [sumFin, sumFin_mul_left n c, Nat.mul_add]

theorem sumFin_sumV_comm : {m : Nat} → (n : Nat) → (f : VecBool m → Fin n → Nat) →
    VecBool.sumV (fun v => sumFin n (fun i => f v i)) =
    sumFin n (fun i => VecBool.sumV (fun v => f v i))
  | _, 0, _ => by
      simp only [sumFin]
      rw [VecBool.sumV_const 0, Nat.zero_mul]
  | m, n + 1, f => by
      simp only [sumFin]
      rw [VecBool.sumV_add, sumFin_sumV_comm (m := m) n (fun v i => f v i.succ)]

theorem sumFin_comm : (m n : Nat) → (f : Fin m → Fin n → Nat) →
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j))
  | 0, n, _ => by
      simp only [sumFin]
      rw [sumFin_const n 0, Nat.mul_zero]
  | m + 1, n, f => by
      simp only [sumFin]
      rw [sumFin_add n, sumFin_comm m n (fun i j => f i.succ j)]

private theorem fin_beq_self {n : Nat} (a : Fin n) : (a == a) = true := by
  unfold BEq.beq; exact decide_eq_true rfl

private theorem fin_eq_of_beq {n : Nat} {a b : Fin n} (h : (a == b) = true) : a = b := by
  unfold BEq.beq at h; exact of_decide_eq_true h

theorem sumFin_ne_const : (n : Nat) → (a : Fin n) → (c : Nat) →
    sumFin n (fun b => if b == a then 0 else c) = (n - 1) * c
  | 0, a, _ => Fin.elim0 a
  | n + 1, ⟨0, _⟩, c => by
      simp only [sumFin]
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ == (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))) = true := rfl
      rw [h0]
      simp only [ite_true, Nat.zero_add, Nat.add_sub_cancel]
      have hrest : sumFin n (fun i : Fin n => if i.succ == (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) then 0 else c)
                 = sumFin n (fun _ => c) := by
        apply sumFin_congr n
        intro i
        have hne : (i.succ == (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))) = false := by
          simp [BEq.beq, Fin.succ]
        rw [hne]
        rfl
      rw [hrest, sumFin_const n c]
  | n + 1, ⟨a + 1, ha⟩, c => by
      simp only [sumFin]
      have h0 : ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == ⟨a + 1, ha⟩) = false := by
        simp [BEq.beq]
      rw [h0]
      simp only [Bool.false_eq_true, ite_false]
      have hrest : sumFin n (fun i : Fin n => if i.succ == (⟨a + 1, ha⟩ : Fin (n + 1)) then 0 else c)
                 = sumFin n (fun i : Fin n => if i == (⟨a, Nat.lt_of_succ_lt_succ ha⟩ : Fin n) then 0 else c) := by
        apply sumFin_congr n
        intro i
        have heq : (i.succ == (⟨a + 1, ha⟩ : Fin (n + 1))) = (i == (⟨a, Nat.lt_of_succ_lt_succ ha⟩ : Fin n)) := by
          simp [BEq.beq, Fin.succ, Fin.ext_iff]
        rw [heq]
      rw [hrest, sumFin_ne_const n ⟨a, Nat.lt_of_succ_lt_succ ha⟩ c]
      have hn : 1 ≤ n := by omega
      have hmul : c + (n - 1) * c = n * c := by
        cases n with
        | zero => omega
        | succ m => simp [Nat.succ_mul]; omega
      simpa [Nat.add_sub_cancel] using hmul

/-! ## 3. Constructive Pigeonhole / Counting Lemma on `Fin n` (Choice-Free) -/

def filterFin : (n : Nat) → (Fin n → Bool) → List (Fin n)
  | 0, _ => []
  | n + 1, P =>
      let rest := (filterFin n (fun i => P i.succ)).map Fin.succ
      if P ⟨0, Nat.zero_lt_succ n⟩ then ⟨0, Nat.zero_lt_succ n⟩ :: rest else rest

theorem filterFin_length : (n : Nat) → (P : Fin n → Bool) →
    (filterFin n P).length = sumFin n (fun i => (P i).toNat)
  | 0, _ => rfl
  | n + 1, P => by
      simp only [filterFin, sumFin]
      cases h0 : P ⟨0, Nat.zero_lt_succ n⟩ <;>
        simp [List.length_map, filterFin_length n (fun i => P i.succ)] <;> omega

theorem filterFin_mem_true : (n : Nat) → (P : Fin n → Bool) → ∀ x ∈ filterFin n P, P x = true
  | 0, _, _, hx => nomatch hx
  | n + 1, P, x, hx => by
      simp only [filterFin] at hx
      cases h0 : P ⟨0, Nat.zero_lt_succ n⟩ with
      | false =>
        rw [h0] at hx
        simp only [Bool.false_eq_true, ite_false, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        exact filterFin_mem_true n (fun i => P i.succ) y hy
      | true =>
        rw [h0] at hx
        simp only [ite_true, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨y, hy, rfl⟩
        · exact h0
        · exact filterFin_mem_true n (fun i => P i.succ) y hy

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    {L : List α} → L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
      have ⟨hnot, hndt⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, nodup_map_inj hinj hndt⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hfy⟩
      rw [hinj y a hfy] at hy
      exact hnot hy

theorem filterFin_nodup : (n : Nat) → (P : Fin n → Bool) → (filterFin n P).Nodup
  | 0, _ => List.nodup_nil
  | n + 1, P => by
      simp only [filterFin]
      have hmap : ((filterFin n (fun i => P i.succ)).map Fin.succ).Nodup :=
        nodup_map_inj (fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))) (filterFin_nodup n (fun i => P i.succ))
      cases h0 : P ⟨0, Nat.zero_lt_succ n⟩ with
      | false =>
        simpa [h0] using hmap
      | true =>
        simp only [ite_true]
        refine List.nodup_cons.mpr ⟨?_, hmap⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨y, _, hy⟩
        have hv := congrArg Fin.val hy
        simp [Fin.succ] at hv

theorem nodup_getElem_ne {α : Type} : {L : List α} → L.Nodup →
    ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length), i ≠ j → L[i] ≠ L[j]
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: t, hnd, 0, 0, _, _, hne => absurd rfl hne
  | a :: t, hnd, 0, j + 1, _, hj, _ => by
      have ⟨hnotmem, _⟩ := List.nodup_cons.mp hnd
      intro heq
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      apply hnotmem
      rw [heq]
      exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
  | a :: t, hnd, i + 1, 0, hi, _, _ => by
      have ⟨hnotmem, _⟩ := List.nodup_cons.mp hnd
      intro heq
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      apply hnotmem
      rw [← heq]
      exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
  | a :: t, hnd, i + 1, j + 1, hi, hj, hne => by
      have ⟨_, hnd_t⟩ := List.nodup_cons.mp hnd
      exact nodup_getElem_ne hnd_t (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h))

theorem sumFin_le_pred_of_no_k (n k : Nat) (P : Fin n → Bool)
    (hno : ¬ ∃ f : Fin k → Fin n, (∀ i j : Fin k, i ≠ j → f i ≠ f j) ∧ ∀ i : Fin k, P (f i) = true) :
    sumFin n (fun i => (P i).toNat) ≤ k - 1 := by
  have hlt : sumFin n (fun i => (P i).toNat) < k := by
    cases Nat.lt_or_ge (sumFin n (fun i => (P i).toNat)) k with
    | inl h => exact h
    | inr hge =>
      exfalso
      apply hno
      let L := filterFin n P
      have hlen : k ≤ L.length := by
        rw [filterFin_length n P]
        exact hge
      refine ⟨fun i => L[i.val]'(Nat.lt_of_lt_of_le i.isLt hlen), ?_, ?_⟩
      · intro i j hij
        exact nodup_getElem_ne (filterFin_nodup n P) _ _ (fun h => hij (Fin.ext h))
      · intro i
        exact filterFin_mem_true n P _ (List.getElem_mem _)
  omega

/-! ## 4. Hypercube Subgraphs and `Θ_{3,...,3}`-Freeness -/

structure CubeGraph (n : Nat) where
  adj  : VecBool n → Fin n → Bool
  symm : ∀ v i, adj (VecBool.flip v i) i = adj v i

def edgeCountDir {n : Nat} (G : CubeGraph n) : Nat :=
  VecBool.sumV (fun v => sumFin n (fun i => (G.adj v i).toNat))

/-- A simple 3-edge path `u — w1 — w2 — v` inside `G ⊆ Q_n`. -/
structure P3 {n : Nat} (G : CubeGraph n) (u v : VecBool n) where
  a : Fin n
  b : Fin n
  c : Fin n
  w1 : VecBool n
  w2 : VecBool n
  hw1 : w1 = VecBool.flip u a
  hw2 : w2 = VecBool.flip w1 b
  hv  : v  = VecBool.flip w2 c
  he1 : G.adj u a = true
  he2 : G.adj w1 b = true
  he3 : G.adj w2 c = true
  h_w2_ne_u  : w2 ≠ u
  h_v_ne_w1  : v ≠ w1
  h_v_ne_u   : v ≠ u

def InternallyDisjoint {n : Nat} {G : CubeGraph n} {u v : VecBool n}
    (p q : P3 G u v) : Prop :=
  p.w1 ≠ q.w1 ∧ p.w1 ≠ q.w2 ∧ p.w2 ≠ q.w1 ∧ p.w2 ≠ q.w2

/-- `G ⊆ Q_n` is `Θ_{3,...,3}`-free (k paths of length 3) iff no two vertices are joined
    by `k` pairwise internally vertex-disjoint simple 3-paths. -/
def Theta3Free {n : Nat} (G : CubeGraph n) (k : Nat) : Prop :=
  ∀ (u v : VecBool n) (f : Fin k → P3 G u v),
    ¬ (∀ i j : Fin k, i ≠ j → InternallyDisjoint (f i) (f j))

/-! ## 5. Lower Bound: Alternating-Layer Graph `altLayer n` -/

def altLayer (n : Nat) : CubeGraph n where
  adj v i := (VecBool.popcount v % 2 == 0) == !(VecBool.get v i)
  symm v i := by
    rw [VecBool.popcount_flip_mod2 v i, VecBool.get_flip_same v i]
    cases (VecBool.popcount v % 2 == 0) <;> cases (VecBool.get v i) <;> rfl

/-- Exact density 1/2 for every `n ≥ 2` via the 1-line coordinate-shift involution
    `v ↦ flip v ((i + 1) % n)`. -/
theorem altLayer_edgeCountDir (n : Nat) (hn : 2 ≤ n) :
    2 * edgeCountDir (altLayer n) = n * 2 ^ n := by
  unfold edgeCountDir
  rw [sumFin_sumV_comm]
  have hper : ∀ i : Fin n, 2 * VecBool.sumV (fun v => ((altLayer n).adj v i).toNat) = 2 ^ n := by
    intro i
    let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hij : j ≠ i := by
      intro h
      have hv : (i.val + 1) % n = i.val := congrArg Fin.val h
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : i.val + 1 = n := by omega
        rw [heq, Nat.mod_self] at hv; omega
    have hflip_sum : VecBool.sumV (fun v => ((altLayer n).adj (VecBool.flip v j) i).toNat)
                   = VecBool.sumV (fun v => ((altLayer n).adj v i).toNat) :=
      VecBool.sumV_flip j (fun v => ((altLayer n).adj v i).toNat)
    have hcomp : ∀ v : VecBool n,
        ((altLayer n).adj v i).toNat + ((altLayer n).adj (VecBool.flip v j) i).toNat = 1 := by
      intro v
      simp only [altLayer]
      rw [VecBool.popcount_flip_mod2 v j, VecBool.get_flip_ne v hij]
      cases (VecBool.popcount v % 2 == 0) <;> cases (VecBool.get v i) <;> rfl
    have htot := VecBool.sumV_add
      (fun v => ((altLayer n).adj v i).toNat)
      (fun v => ((altLayer n).adj (VecBool.flip v j) i).toNat)
    have hones : VecBool.sumV (fun v => ((altLayer n).adj v i).toNat + ((altLayer n).adj (VecBool.flip v j) i).toNat)
               = 2 ^ n := by
      rw [VecBool.sumV_congr hcomp, VecBool.sumV_const 1, Nat.one_mul]
    rw [hflip_sum] at htot
    omega
  rw [← sumFin_mul_left n 2, sumFin_congr n hper, sumFin_const n (2 ^ n)]

/-- Reversing a 3-path preserves simplicity and internal disjointness. -/
def P3.rev {n : Nat} {G : CubeGraph n} {u v : VecBool n} (p : P3 G u v) : P3 G v u where
  a := p.c
  b := p.b
  c := p.a
  w1 := p.w2
  w2 := p.w1
  hw1 := by
    have h := congrArg (fun w => VecBool.flip w p.c) p.hv
    rw [VecBool.flip_flip] at h
    exact h.symm
  hw2 := by
    have h := congrArg (fun w => VecBool.flip w p.b) p.hw2
    rw [VecBool.flip_flip] at h
    exact h.symm
  hv  := by
    have h := congrArg (fun w => VecBool.flip w p.a) p.hw1
    rw [VecBool.flip_flip] at h
    exact h.symm
  he1 := by
    have h := congrArg (fun w => G.adj w p.c) p.hv
    rw [G.symm] at h
    rw [h]; exact p.he3
  he2 := by
    have h := congrArg (fun w => G.adj w p.b) p.hw2
    rw [G.symm] at h
    rw [h]; exact p.he2
  he3 := by
    have h := congrArg (fun w => G.adj w p.a) p.hw1
    rw [G.symm] at h
    rw [h]; exact p.he1
  h_w2_ne_u := p.h_v_ne_w1.symm
  h_v_ne_w1 := p.h_w2_ne_u.symm
  h_v_ne_u  := p.h_v_ne_u.symm

theorem P3.rev_disjoint {n : Nat} {G : CubeGraph n} {u v : VecBool n} {p q : P3 G u v}
    (h : InternallyDisjoint p q) : InternallyDisjoint p.rev q.rev :=
  ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩

private theorem altLayer_adj_even {n : Nat} {v : VecBool n} {i : Fin n}
    (heven : VecBool.popcount v % 2 = 0) (hadj : (altLayer n).adj v i = true) :
    VecBool.get v i = false := by
  simp only [altLayer] at hadj
  have h0 : (VecBool.popcount v % 2 == 0) = true := by rw [heven]; rfl
  rw [h0] at hadj
  cases hb : VecBool.get v i with
  | false => rfl
  | true => rw [hb] at hadj; exact Bool.noConfusion hadj

private theorem altLayer_adj_odd {n : Nat} {v : VecBool n} {i : Fin n}
    (hodd : VecBool.popcount v % 2 = 1) (hadj : (altLayer n).adj v i = true) :
    VecBool.get v i = true := by
  simp only [altLayer] at hadj
  have h0 : (VecBool.popcount v % 2 == 0) = false := by rw [hodd]; rfl
  rw [h0] at hadj
  cases hb : VecBool.get v i with
  | false => rw [hb] at hadj; exact Bool.noConfusion hadj
  | true => rfl

/-- Characterization of the 3 flipped coordinates of any 3-path in `altLayer n` starting at an even-weight vertex:
    `a, b, c` are pairwise distinct, `u_a = false ∧ v_a = true`, `u_c = false ∧ v_c = true`,
    `u_b = true ∧ v_b = false`, and for every `x ∉ {a, b, c}`, `u_x = v_x`. -/
private theorem altLayer_p3_even_char {n : Nat} {u v : VecBool n}
    (heven : VecBool.popcount u % 2 = 0) (p : P3 (altLayer n) u v) :
    (VecBool.get u p.a = false ∧ VecBool.get v p.a = true) ∧
    (∀ x : Fin n, VecBool.get u x = false → VecBool.get v x = true → x = p.a ∨ x = p.c) := by
  have hua : VecBool.get u p.a = false := altLayer_adj_even heven p.he1
  have hw1_pop : VecBool.popcount p.w1 = VecBool.popcount u + 1 := by
    rw [p.hw1]; exact VecBool.popcount_flip_false u p.a hua
  have hw1_odd : VecBool.popcount p.w1 % 2 = 1 := by omega
  have hw1b : VecBool.get p.w1 p.b = true := altLayer_adj_odd hw1_odd p.he2
  have hba : p.b ≠ p.a := by
    intro h
    apply p.h_w2_ne_u
    rw [p.hw2, p.hw1, h, VecBool.flip_flip]
  have hub : VecBool.get u p.b = true := by
    rw [p.hw1, VecBool.get_flip_ne u (Ne.symm hba)] at hw1b
    exact hw1b
  have hw2_pop : VecBool.popcount p.w2 + 1 = VecBool.popcount p.w1 := by
    rw [p.hw2]; exact VecBool.popcount_flip_true p.w1 p.b hw1b
  have hw2_even : VecBool.popcount p.w2 % 2 = 0 := by omega
  have hw2c : VecBool.get p.w2 p.c = false := altLayer_adj_even hw2_even p.he3
  have hcb : p.c ≠ p.b := by
    intro h
    apply p.h_v_ne_w1
    calc v = VecBool.flip p.w2 p.c := p.hv
      _ = VecBool.flip (VecBool.flip p.w1 p.b) p.b := by rw [p.hw2, h]
      _ = p.w1 := VecBool.flip_flip p.w1 p.b
  have hw2a : VecBool.get p.w2 p.a = true := by
    rw [p.hw2, VecBool.get_flip_ne p.w1 hba, p.hw1, VecBool.get_flip_same, hua]
    rfl
  have hca : p.c ≠ p.a := by
    intro h
    rw [h] at hw2c
    rw [hw2a] at hw2c
    exact Bool.noConfusion hw2c
  have hva : VecBool.get v p.a = true := by
    have h1 := congrArg (fun w => VecBool.get w p.a) p.hv
    rw [h1, VecBool.get_flip_ne p.w2 hca, hw2a]
  refine ⟨⟨hua, hva⟩, ?_⟩
  intro x hux hvx
  cases h1a : Nat.beq x.val p.a.val with
  | true => exact Or.inl (Fin.ext (Nat.eq_of_beq_eq_true h1a))
  | false =>
    have hxa : x ≠ p.a := by
      intro h; subst h; rw [Nat.beq_refl] at h1a; exact Bool.noConfusion h1a
    cases h1c : Nat.beq x.val p.c.val with
    | true => exact Or.inr (Fin.ext (Nat.eq_of_beq_eq_true h1c))
    | false =>
      have hxc : x ≠ p.c := by
        intro h; subst h; rw [Nat.beq_refl] at h1c; exact Bool.noConfusion h1c
      have hxb : x ≠ p.b := by
        intro h; rw [h] at hux; rw [hub] at hux; exact Bool.noConfusion hux
      have hsame : VecBool.get v x = VecBool.get u x := by
        have h1 := congrArg (fun w => VecBool.get w x) p.hv
        rw [h1, VecBool.get_flip_ne p.w2 (Ne.symm hxc),
            p.hw2, VecBool.get_flip_ne p.w1 (Ne.symm hxb),
            p.hw1, VecBool.get_flip_ne u (Ne.symm hxa)]
      rw [hux, hvx] at hsame
      exact Bool.noConfusion hsame

private theorem altLayer_no_three_even {n : Nat} {u v : VecBool n}
    (heven : VecBool.popcount u % 2 = 0)
    (p0 p1 p2 : P3 (altLayer n) u v)
    (h01 : InternallyDisjoint p0 p1)
    (h02 : InternallyDisjoint p0 p2)
    (h12 : InternallyDisjoint p1 p2) : False := by
  have ⟨_, hchar0⟩ := altLayer_p3_even_char heven p0
  have ⟨⟨hu1, hv1⟩, _⟩ := altLayer_p3_even_char heven p1
  have ⟨⟨hu2, hv2⟩, _⟩ := altLayer_p3_even_char heven p2
  have ha1 := hchar0 p1.a hu1 hv1
  have ha2 := hchar0 p2.a hu2 hv2
  rcases ha1 with h10 | h1c
  · apply h01.1; rw [p0.hw1, p1.hw1, h10]
  · rcases ha2 with h20 | h2c
    · apply h02.1; rw [p0.hw1, p2.hw1, h20]
    · apply h12.1; rw [p1.hw1, p2.hw1, h1c, h2c]

/-- **Lower Bound Theorem**: For every `n` and every `k ≥ 3`, `altLayer n` is strictly `Θ_{3,...,3}`-free. -/
theorem altLayer_theta3Free (n k : Nat) (hk : 3 ≤ k) : Theta3Free (altLayer n) k := by
  intro u v f hdisj
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have h01 : InternallyDisjoint (f i0) (f i1) := hdisj i0 i1 (by intro h; have hv := congrArg Fin.val h; simp [i0, i1] at hv)
  have h02 : InternallyDisjoint (f i0) (f i2) := hdisj i0 i2 (by intro h; have hv := congrArg Fin.val h; simp [i0, i2] at hv)
  have h12 : InternallyDisjoint (f i1) (f i2) := hdisj i1 i2 (by intro h; have hv := congrArg Fin.val h; simp [i1, i2] at hv)
  cases hm : VecBool.popcount u % 2 with
  | zero =>
    exact altLayer_no_three_even hm (f i0) (f i1) (f i2) h01 h02 h12
  | succ r =>
    have hodd : VecBool.popcount u % 2 = 1 := by omega
    -- Along `f i0`, popcount parity flips 3 times, so `popcount v % 2 = 0`!
    let p := f i0
    have hu_t : VecBool.get u p.a = true := altLayer_adj_odd hodd p.he1
    have hw1_p : VecBool.popcount p.w1 + 1 = VecBool.popcount u := by
      rw [p.hw1]; exact VecBool.popcount_flip_true u p.a hu_t
    have hw1_e : VecBool.popcount p.w1 % 2 = 0 := by omega
    have hw1_f : VecBool.get p.w1 p.b = false := altLayer_adj_even hw1_e p.he2
    have hw2_p : VecBool.popcount p.w2 = VecBool.popcount p.w1 + 1 := by
      rw [p.hw2]; exact VecBool.popcount_flip_false p.w1 p.b hw1_f
    have hw2_o : VecBool.popcount p.w2 % 2 = 1 := by omega
    have hw2_t : VecBool.get p.w2 p.c = true := altLayer_adj_odd hw2_o p.he3
    have hv_p : VecBool.popcount v + 1 = VecBool.popcount p.w2 := by
      have h1 := congrArg VecBool.popcount p.hv
      rw [h1]; exact VecBool.popcount_flip_true p.w2 p.c hw2_t
    have hv_e : VecBool.popcount v % 2 = 0 := by omega
    exact altLayer_no_three_even hv_e (f i0).rev (f i1).rev (f i2).rev
      (P3.rev_disjoint h01) (P3.rev_disjoint h02) (P3.rev_disjoint h12)

/-! ## 6. Sharp Finite-n Upper Bound for All `Θ_{3,...,3}`-Free Subgraphs of `Q_n` -/

/-- Indicator that the 3-path `u — flip u b — flip (flip u b) a — flip u a` exists in `G` (a `C_4^-` across edge `(u, a)` along direction `b ≠ a`). -/
def hasC4MinusAlong {n : Nat} (G : CubeGraph n) (u : VecBool n) (a b : Fin n) : Bool :=
  !(b == a) && G.adj u b && G.adj (VecBool.flip u b) a && G.adj (VecBool.flip (VecBool.flip u b) a) b

/-- Sunflower lemma: for any directed edge `(u, a)` in a `Θ_{3,...,3}`-free graph `G`,
    at most `k - 1` fresh axes `b ≠ a` carry a `C_4^-` across `(u, a)`. -/
theorem c4Minus_count_le {n k : Nat} (G : CubeGraph n) (hfree : Theta3Free G k)
    (u : VecBool n) (a : Fin n) :
    sumFin n (fun b => (hasC4MinusAlong G u a b).toNat) ≤ k - 1 := by
  apply sumFin_le_pred_of_no_k n k (fun b => hasC4MinusAlong G u a b)
  rintro ⟨g, hginj, hgt⟩
  -- Construct k pairwise internally disjoint 3-paths from u to flip u a
  let mkP3 : (i : Fin k) → P3 G u (VecBool.flip u a) := fun i =>
    let b := g i
    have htrue : hasC4MinusAlong G u a b = true := hgt i
    have hsplit : ((!(b == a)) = true) ∧ (G.adj u b = true) ∧
                  (G.adj (VecBool.flip u b) a = true) ∧
                  (G.adj (VecBool.flip (VecBool.flip u b) a) b = true) := by
      unfold hasC4MinusAlong at htrue
      simp only [Bool.and_eq_true] at htrue
      exact ⟨htrue.1.1.1, htrue.1.1.2, htrue.1.2, htrue.2⟩
    have hba : b ≠ a := by
      intro heq
      have h1 := hsplit.1
      subst heq
      rw [fin_beq_self] at h1
      exact Bool.noConfusion h1
    { a := b
      b := a
      c := b
      w1 := VecBool.flip u b
      w2 := VecBool.flip (VecBool.flip u b) a
      hw1 := rfl
      hw2 := rfl
      hv := by
        rw [VecBool.flip_comm u hba, VecBool.flip_flip]
      he1 := hsplit.2.1
      he2 := hsplit.2.2.1
      he3 := hsplit.2.2.2
      h_w2_ne_u := by
        intro h
        have hget := congrArg (fun w => VecBool.get w a) h
        rw [VecBool.get_flip_same, VecBool.get_flip_ne u hba] at hget
        cases hx : VecBool.get u a with
        | false => rw [hx] at hget; exact Bool.noConfusion hget
        | true => rw [hx] at hget; exact Bool.noConfusion hget
      h_v_ne_w1 := by
        intro h
        exact hba (VecBool.flip_inj_axis u h).symm
      h_v_ne_u := VecBool.flip_ne_self u a }
  apply hfree u (VecBool.flip u a) mkP3
  intro i j hij
  have hgb : g i ≠ g j := hginj i j hij
  have hi_ne_a : g i ≠ a := by
    have h1 := hgt i
    unfold hasC4MinusAlong at h1
    simp only [Bool.and_eq_true] at h1
    intro heq
    have h2 := h1.1.1.1
    subst heq
    rw [fin_beq_self] at h2
    exact Bool.noConfusion h2
  have hj_ne_a : g j ≠ a := by
    have h1 := hgt j
    unfold hasC4MinusAlong at h1
    simp only [Bool.and_eq_true] at h1
    intro heq
    have h2 := h1.1.1.1
    subst heq
    rw [fin_beq_self] at h2
    exact Bool.noConfusion h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- flip u (g i) ≠ flip u (g j)
    intro h; exact hgb (VecBool.flip_inj_axis u h)
  · -- flip u (g i) ≠ flip (flip u (g j)) a
    intro h
    have hg := congrArg (fun w => VecBool.get w (g i)) h
    rw [VecBool.get_flip_same,
        VecBool.get_flip_ne _ (Ne.symm hi_ne_a),
        VecBool.get_flip_ne _ hgb.symm] at hg
    cases hx : VecBool.get u (g i) with
    | false => rw [hx] at hg; exact Bool.noConfusion hg
    | true => rw [hx] at hg; exact Bool.noConfusion hg
  · -- flip (flip u (g i)) a ≠ flip u (g j)
    intro h
    have hg := congrArg (fun w => VecBool.get w (g j)) h
    rw [VecBool.get_flip_same,
        VecBool.get_flip_ne _ (Ne.symm hj_ne_a),
        VecBool.get_flip_ne _ hgb] at hg
    cases hx : VecBool.get u (g j) with
    | false => rw [hx] at hg; exact Bool.noConfusion hg
    | true => rw [hx] at hg; exact Bool.noConfusion hg
  · -- flip (flip u (g i)) a ≠ flip (flip u (g j)) a
    intro h
    have hg := congrArg (fun w => VecBool.get w (g i)) h
    rw [VecBool.get_flip_ne _ (Ne.symm hi_ne_a), VecBool.get_flip_same,
        VecBool.get_flip_ne _ (Ne.symm hi_ne_a), VecBool.get_flip_ne _ hgb.symm] at hg
    cases hx : VecBool.get u (g i) with
    | false => rw [hx] at hg; exact Bool.noConfusion hg
    | true => rw [hx] at hg; exact Bool.noConfusion hg

/-- Pointwise 4-Boolean inequality for a `Q_2`-square:
    number of edges ≤ 2 + number of `C_4^-` 3-paths across its 4 edges. -/
private theorem q2_bool_ineq (e0 e1 e2 e3 : Bool) :
    e0.toNat + e1.toNat + e2.toNat + e3.toNat ≤
    2 + (e1 && e2 && e3).toNat + (e0 && e2 && e3).toNat
      + (e0 && e1 && e3).toNat + (e0 && e1 && e2).toNat := by
  cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;> decide

/-- **Sharp Finite-n Upper Bound Theorem**:
    For every `n ≥ 2`, `k ≥ 2`, and every `Θ_{3,...,3}`-free subgraph `G ⊆ Q_n`:
      2 * (n - 1) * edgeCountDir G ≤ ((n - 1) + 2 * (k - 1)) * (n * 2^n),
    i.e. |E(G)| / |E(Q_n)| ≤ 1/2 + (k - 1) / (n - 1). -/
theorem theta3Free_edgeCountDir_upper (n k : Nat) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (G : CubeGraph n) (hfree : Theta3Free G k) :
    2 * (n - 1) * edgeCountDir G ≤ ((n - 1) + 2 * (k - 1)) * (n * 2 ^ n) := by
  -- For each (v, a, b) with b ≠ a, define the 4 edges of the Q_2-square S(v, a, b):
  --   e0 = (v, a), e1 = (v, b), e2 = (flip v b, a), e3 = (flip v a, b).
  let e0 (v : VecBool n) (a _b : Fin n) : Bool := G.adj v a
  let e1 (v : VecBool n) (_a b : Fin n) : Bool := G.adj v b
  let e2 (v : VecBool n) (a b : Fin n) : Bool := G.adj (VecBool.flip v b) a
  let e3 (v : VecBool n) (a b : Fin n) : Bool := G.adj (VecBool.flip v a) b

  -- Pointwise bound summed over all (v, a, b) with b ≠ a:
  have hpt : ∀ (v : VecBool n) (a b : Fin n),
      (if b == a then 0 else (e0 v a b).toNat) +
      (if b == a then 0 else (e1 v a b).toNat) +
      (if b == a then 0 else (e2 v a b).toNat) +
      (if b == a then 0 else (e3 v a b).toNat) ≤
      (if b == a then 0 else 2) +
      (hasC4MinusAlong G v a b).toNat +
      (hasC4MinusAlong G v b a).toNat +
      (hasC4MinusAlong G (VecBool.flip v b) a b).toNat +
      (hasC4MinusAlong G (VecBool.flip v a) b a).toNat := by
    intro v a b
    cases hba : (b == a) with
    | true =>
      have hab : (a == b) = true := by
        have h : b = a := fin_eq_of_beq hba
        subst h; exact fin_beq_self b
      simp [hasC4MinusAlong, hba, hab]
    | false =>
      have hne : b ≠ a := by
        intro h; subst h; rw [fin_beq_self] at hba; exact Bool.noConfusion hba
      have hab : (a == b) = false := by
        cases h : (a == b) with
        | false => rfl
        | true => exact absurd (fin_eq_of_beq h).symm hne
      have hcomm : VecBool.flip (VecBool.flip v b) a = VecBool.flip (VecBool.flip v a) b :=
        VecBool.flip_comm v hne
      -- Match each of the 4 hasC4MinusAlong terms with the 4 3-fold conjunctions.
      have hc0 : hasC4MinusAlong G v a b = (e1 v a b && e2 v a b && e3 v a b) := by
        unfold hasC4MinusAlong
        simp only [hba, Bool.not_false, Bool.true_and, e1, e2, e3]
        rw [hcomm, G.symm (VecBool.flip v a) b]
      have hc1 : hasC4MinusAlong G v b a = (e0 v a b && e3 v a b && e2 v a b) := by
        unfold hasC4MinusAlong
        simp only [hab, Bool.not_false, Bool.true_and, e0, e2, e3]
        rw [← hcomm, G.symm (VecBool.flip v b) a]
      have hc2 : hasC4MinusAlong G (VecBool.flip v b) a b = (e1 v a b && e0 v a b && e3 v a b) := by
        unfold hasC4MinusAlong
        simp only [hba, Bool.not_false, Bool.true_and, e0, e1, e3]
        rw [VecBool.flip_flip, G.symm v b]
      have hc3 : hasC4MinusAlong G (VecBool.flip v a) b a = (e0 v a b && e1 v a b && e2 v a b) := by
        unfold hasC4MinusAlong
        simp only [hab, Bool.not_false, Bool.true_and, e0, e1, e2]
        rw [VecBool.flip_flip, G.symm v a]
      simp only [ite_false, Bool.false_eq_true]
      rw [hc0, hc1, hc2, hc3]
      have hineq := q2_bool_ineq (e0 v a b) (e1 v a b) (e2 v a b) (e3 v a b)
      -- Reorder conjunctions via cases on the 4 booleans
      cases (e0 v a b) <;> cases (e1 v a b) <;> cases (e2 v a b) <;> cases (e3 v a b) <;> decide

  -- Helper: triple sum over v, a, b
  let S (f : VecBool n → Fin n → Fin n → Nat) : Nat :=
    VecBool.sumV (fun v => sumFin n (fun a => sumFin n (fun b => f v a b)))

  have hS_le : ∀ f g, (∀ v a b, f v a b ≤ g v a b) → S f ≤ S g := fun _ _ h =>
    VecBool.sumV_le (fun v => sumFin_le n (fun a => sumFin_le n (fun b => h v a b)))

  have hS_add : ∀ f g, S (fun v a b => f v a b + g v a b) = S f + S g := by
    intro f g
    simp only [S]
    rw [← VecBool.sumV_add]
    apply VecBool.sumV_congr; intro v
    rw [← sumFin_add]
    apply sumFin_congr; intro a
    exact sumFin_add n _ _

  -- Evaluate each of the 4 LHS edge-sum terms: each equals `(n - 1) * edgeCountDir G`!
  have hL0 : S (fun v a b => if b == a then 0 else (e0 v a b).toNat) = (n - 1) * edgeCountDir G := by
    simp only [S, e0, edgeCountDir]
    rw [← VecBool.sumV_mul_left]
    apply VecBool.sumV_congr; intro v
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro a
    exact sumFin_ne_const n a (G.adj v a).toNat

  have hL1 : S (fun v a b => if b == a then 0 else (e1 v a b).toNat) = (n - 1) * edgeCountDir G := by
    simp only [S, e1]
    have hsw : VecBool.sumV (fun v => sumFin n (fun a => sumFin n (fun b => if b == a then 0 else (G.adj v b).toNat)))
             = VecBool.sumV (fun v => sumFin n (fun b => sumFin n (fun a => if a == b then 0 else (G.adj v b).toNat))) := by
      apply VecBool.sumV_congr; intro v
      rw [sumFin_comm n n]
      apply sumFin_congr; intro b
      apply sumFin_congr; intro a
      cases h1 : (b == a) with
      | true =>
        have h : b = a := fin_eq_of_beq h1
        subst h; rw [fin_beq_self]
      | false =>
        have h2 : (a == b) = false := by
          cases h : (a == b) with
          | false => rfl
          | true => have := (fin_eq_of_beq h).symm; subst this; rw [fin_beq_self] at h1; exact Bool.noConfusion h1
        rw [h2]
    rw [hsw]
    exact hL0

  have hL2 : S (fun v a b => if b == a then 0 else (e2 v a b).toNat) = (n - 1) * edgeCountDir G := by
    simp only [S, e2]
    rw [sumFin_sumV_comm]
    have hstep : ∀ a : Fin n,
        VecBool.sumV (fun v => sumFin n (fun b => if b == a then 0 else (G.adj (VecBool.flip v b) a).toNat))
      = VecBool.sumV (fun v => sumFin n (fun b => if b == a then 0 else (G.adj v a).toNat)) := by
      intro a
      rw [sumFin_sumV_comm, sumFin_sumV_comm]
      apply sumFin_congr; intro b
      cases hba : (b == a) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact VecBool.sumV_flip b (fun v => (G.adj v a).toNat)
    rw [sumFin_congr n hstep, ← sumFin_sumV_comm]
    exact hL0

  have hL3 : S (fun v a b => if b == a then 0 else (e3 v a b).toNat) = (n - 1) * edgeCountDir G := by
    simp only [S, e3]
    rw [sumFin_sumV_comm]
    have hstep : ∀ a : Fin n,
        VecBool.sumV (fun v => sumFin n (fun b => if b == a then 0 else (G.adj (VecBool.flip v a) b).toNat))
      = VecBool.sumV (fun v => sumFin n (fun b => if b == a then 0 else (G.adj v b).toNat)) := by
      intro a
      exact VecBool.sumV_flip a (fun v => sumFin n (fun b => if b == a then 0 else (G.adj v b).toNat))
    rw [sumFin_congr n hstep, ← sumFin_sumV_comm]
    exact hL1

  -- Evaluate the constant term `S (if b == a then 0 else 2)` = `2 * (n - 1) * (n * 2^n)`!
  have hR_const : S (fun _ a b => if b == a then 0 else 2) = 2 * (n - 1) * (n * 2 ^ n) := by
    simp only [S]
    have h1 : ∀ (_v : VecBool n) (a : Fin n), sumFin n (fun b => if b == a then 0 else 2) = (n - 1) * 2 :=
      fun _ a => sumFin_ne_const n a 2
    have h2 : VecBool.sumV (n := n) (fun _v => sumFin n (fun a => sumFin n (fun b => if b == a then 0 else 2)))
            = ((n * ((n - 1) * 2)) * 2 ^ n) := by
      rw [VecBool.sumV_congr (fun v => by rw [sumFin_congr n (h1 v), sumFin_const n]),
          VecBool.sumV_const]
    rw [h2]
    have hm1 : n * ((n - 1) * 2) * 2 ^ n = (2 * (n - 1)) * (n * 2 ^ n) := by ac_rfl
    exact hm1

  -- Bound each of the 4 `hasC4MinusAlong` sums by `(k - 1) * (n * 2^n)`!
  have hC0 : S (fun v a b => (hasC4MinusAlong G v a b).toNat) ≤ (k - 1) * (n * 2 ^ n) := by
    simp only [S]
    have hle : VecBool.sumV (fun v => sumFin n (fun a => sumFin n (fun b => (hasC4MinusAlong G v a b).toNat)))
             ≤ VecBool.sumV (fun _ => sumFin n (fun _ => k - 1)) :=
      VecBool.sumV_le (fun v => sumFin_le n (fun a => c4Minus_count_le G hfree v a))
    rw [sumFin_const n (k - 1), VecBool.sumV_const] at hle
    have hre : n * (k - 1) * 2 ^ n = (k - 1) * (n * 2 ^ n) := by
      rw [Nat.mul_comm n (k - 1), Nat.mul_assoc]
    omega

  have hC1 : S (fun v a b => (hasC4MinusAlong G v b a).toNat) ≤ (k - 1) * (n * 2 ^ n) := by
    have heq : S (fun v a b => (hasC4MinusAlong G v b a).toNat)
             = S (fun v a b => (hasC4MinusAlong G v a b).toNat) := by
      simp only [S]
      apply VecBool.sumV_congr; intro v
      exact sumFin_comm n n (fun a b => (hasC4MinusAlong G v b a).toNat)
    rw [heq]; exact hC0

  have hC2 : S (fun v a b => (hasC4MinusAlong G (VecBool.flip v b) a b).toNat) ≤ (k - 1) * (n * 2 ^ n) := by
    have heq : S (fun v a b => (hasC4MinusAlong G (VecBool.flip v b) a b).toNat)
             = S (fun v a b => (hasC4MinusAlong G v a b).toNat) := by
      simp only [S]
      rw [sumFin_sumV_comm, sumFin_sumV_comm]
      apply sumFin_congr; intro a
      rw [sumFin_sumV_comm, sumFin_sumV_comm]
      apply sumFin_congr; intro b
      exact VecBool.sumV_flip b (fun v => (hasC4MinusAlong G v a b).toNat)
    rw [heq]; exact hC0

  have hC3 : S (fun v a b => (hasC4MinusAlong G (VecBool.flip v a) b a).toNat) ≤ (k - 1) * (n * 2 ^ n) := by
    have heq : S (fun v a b => (hasC4MinusAlong G (VecBool.flip v a) b a).toNat)
             = S (fun v a b => (hasC4MinusAlong G v b a).toNat) := by
      simp only [S]
      rw [sumFin_sumV_comm, sumFin_sumV_comm]
      apply sumFin_congr; intro a
      exact VecBool.sumV_flip a (fun v => sumFin n (fun b => (hasC4MinusAlong G v b a).toNat))
    rw [heq]; exact hC1

  -- Assemble total inequality and divide by 2!
  have htot := hS_le _ _ hpt
  simp only [hS_add] at htot
  rw [hL0, hL1, hL2, hL3, hR_const] at htot
  have _ := hn; have _ := hk
  have hsum : 4 * ((n - 1) * edgeCountDir G) ≤
      2 * (n - 1) * (n * 2 ^ n) + 4 * ((k - 1) * (n * 2 ^ n)) := by
    omega
  have hrhs : 2 * (n - 1) * (n * 2 ^ n) + 4 * ((k - 1) * (n * 2 ^ n))
            = 2 * (((n - 1) + 2 * (k - 1)) * (n * 2 ^ n)) := by
    rw [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc 2 (n - 1), ← Nat.mul_assoc 2 (2 * (k - 1)), ← Nat.mul_assoc 2 2 (k - 1)]
    rw [Nat.mul_assoc 4 (k - 1)]
  have hlhs : 4 * ((n - 1) * edgeCountDir G) = 2 * (2 * (n - 1) * edgeCountDir G) := by
    rw [← Nat.mul_assoc 4 (n - 1), ← Nat.mul_assoc 2 (2 * (n - 1)), ← Nat.mul_assoc 2 2 (n - 1)]
  omega

/-! ## 7. Unconditional Exact Limit Corollary: `π_e(Θ_{3,...,3}) = 1/2` (All `k ≥ 3`) -/

/-- For every `k ≥ 3` and every positive rational tolerance `p / q > 0` (`p ≥ 1, q ≥ 1`),
    taking `N₀ = 2 + (k - 1) * q`, for EVERY `n ≥ N₀`:
    (1) `altLayer n` is `Θ_{3,...,3}`-free with exact edge density `1/2`, AND
    (2) every `Θ_{3,...,3}`-free subgraph `G ⊆ Q_n` satisfies
        `edgeCountDir G / (n * 2^n) < 1/2 + p/q` (exact cross-multiplied `Nat` form). -/
theorem theta3_exact_limit (k p q : Nat) (hk : 3 ≤ k) (hp : 1 ≤ p) (_hq : 1 ≤ q) :
    ∃ N0 : Nat, 2 ≤ N0 ∧
      ∀ n : Nat, N0 ≤ n →
        (Theta3Free (altLayer n) k ∧ 2 * edgeCountDir (altLayer n) = n * 2 ^ n) ∧
        (∀ G : CubeGraph n, Theta3Free G k →
          2 * q * edgeCountDir G < (q + 2 * p) * (n * 2 ^ n)) := by
  refine ⟨2 + (k - 1) * q, by omega, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  refine ⟨⟨altLayer_theta3Free n k hk, altLayer_edgeCountDir n hn2⟩, ?_⟩
  intro G hfree
  have hub := theta3Free_edgeCountDir_upper n k hn2 (by omega) G hfree
  have hpos_e : 0 < n * 2 ^ n := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  -- Multiply hub by q:
  have hq_mul : q * (2 * (n - 1) * edgeCountDir G) ≤ q * (((n - 1) + 2 * (k - 1)) * (n * 2 ^ n)) :=
    Nat.mul_le_mul_left q hub
  -- Notice: (k - 1) * q < (n - 1) * p since (k - 1) * q ≤ n - 2 < n - 1 ≤ (n - 1) * p!
  have hstrict : (k - 1) * q < (n - 1) * p := by
    have h1 : (k - 1) * q < n - 1 := by omega
    have h2 : n - 1 ≤ (n - 1) * p := by
      calc n - 1 = (n - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (n - 1) * p := Nat.mul_le_mul_left (n - 1) hp
    omega
  -- Compare RHS: q * ((n - 1) + 2 * (k - 1)) < (n - 1) * (q + 2 * p)!
  have hcoeff : q * ((n - 1) + 2 * (k - 1)) < (n - 1) * (q + 2 * p) := by
    have h1 : q * ((n - 1) + 2 * (k - 1)) = (n - 1) * q + 2 * ((k - 1) * q) := by
      rw [Nat.mul_add, Nat.mul_comm q (n - 1), ← Nat.mul_assoc, Nat.mul_comm q 2,
          Nat.mul_assoc, Nat.mul_comm q (k - 1)]
    have h2 : (n - 1) * (q + 2 * p) = (n - 1) * q + 2 * ((n - 1) * p) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (n - 1) 2, Nat.mul_assoc]
    omega
  have hmul_strict : q * (((n - 1) + 2 * (k - 1)) * (n * 2 ^ n)) <
                     ((n - 1) * (q + 2 * p)) * (n * 2 ^ n) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hcoeff hpos_e
  have hcomb : (n - 1) * (2 * q * edgeCountDir G) < (n - 1) * ((q + 2 * p) * (n * 2 ^ n)) := by
    have hl : (n - 1) * (2 * q * edgeCountDir G) = q * (2 * (n - 1) * edgeCountDir G) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
      have : (n - 1) * 2 * q = q * 2 * (n - 1) := by
        rw [Nat.mul_comm (n - 1) 2, Nat.mul_assoc, Nat.mul_comm (n - 1) q, ← Nat.mul_assoc, Nat.mul_comm 2 q]
      rw [this]
    have hr : (n - 1) * ((q + 2 * p) * (n * 2 ^ n)) = ((n - 1) * (q + 2 * p)) * (n * 2 ^ n) := by
      rw [Nat.mul_assoc]
    rw [hl, hr]
    exact Nat.lt_of_le_of_lt hq_mul hmul_strict
  cases Nat.lt_or_ge (2 * q * edgeCountDir G) ((q + 2 * p) * (n * 2 ^ n)) with
  | inl h => exact h
  | inr hge => exact absurd hcomb (Nat.not_lt_of_ge (Nat.mul_le_mul_left (n - 1) hge))

end ThetaC10
