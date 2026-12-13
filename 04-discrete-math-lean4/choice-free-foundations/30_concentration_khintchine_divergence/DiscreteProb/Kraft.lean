/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  DiscreteProb/Kraft.lean
  Pillar 5: Universal Kraft-McMillan Prefix-Code Theorem over choice-free Q and Nat.
  Proves:
    (1) General D-ary Kraft Inequality for arbitrary alphabet size D ≥ 1,
    (2) Binary Kraft Inequality (kraft_inequality_prefix_codes) for ALL finite binary
        prefix-free codes over Q: ∑_{i=0}^{m-1} 2^{-ℓ_i} ≤ 1,
    (3) Constructive Converse Kraft Theorem (kraft_converse_exists_prefix_code):
        every monotone length tuple satisfying ∑ 2^{-ℓ_i} ≤ 1 yields an explicit
        binary prefix-free code achieving those exact codeword lengths.
-/
import DiscreteProb.Q

namespace DiscreteProb
open Q

/-- List prefix relation: u is a prefix of v iff ∃ s, u ++ s = v. -/
def IsPrefix {α : Type} (u v : List α) : Prop :=
  ∃ s : List α, u ++ s = v

theorem isPrefix_nil {α : Type} (v : List α) : IsPrefix [] v := ⟨v, rfl⟩

theorem isPrefix_cons_iff {α : Type} (a b : α) (u v : List α) :
    IsPrefix (a :: u) (b :: v) ↔ a = b ∧ IsPrefix u v := by
  constructor
  · rintro ⟨s, hs⟩
    injection hs with hhead htail
    exact ⟨hhead, s, htail⟩
  · rintro ⟨rfl, s, hs⟩
    exact ⟨s, congrArg (a :: ·) hs⟩

theorem isPrefix_length_le {α : Type} {u v : List α} (h : IsPrefix u v) :
    u.length ≤ v.length := by
  rcases h with ⟨s, rfl⟩
  rw [List.length_append]
  exact Nat.le_add_right _ _

/-- A list of codewords is pairwise prefix-free. -/
def ListPrefixFree {α : Type} : List (List α) → Prop
  | [] => True
  | w :: rest => (∀ v ∈ rest, ¬ IsPrefix w v ∧ ¬ IsPrefix v w) ∧ ListPrefixFree rest

/-- A Fin m-indexed code is prefix-free. -/
def PrefixFree {α : Type} {m : Nat} (code : Fin m → List α) : Prop :=
  ∀ i j : Fin m, i ≠ j → ¬ IsPrefix (code i) (code j)

/-! ### General D-ary Kraft Inequality by Constructive Tree-Depth Induction -/

/-- Scaled D-ary Kraft sum in Nat: ∑_{w ∈ C} D^(L - |w|). -/
def kraftNatSum {α : Type} (D L : Nat) : List (List α) → Nat
  | [] => 0
  | w :: rest => D ^ (L - w.length) + kraftNatSum D L rest

/-- Filter codewords starting with symbol a and strip their leading symbol. -/
def filterBranch {D : Nat} (a : Fin D) : List (List (Fin D)) → List (List (Fin D))
  | [] => []
  | [] :: rest => filterBranch a rest
  | (b :: t) :: rest =>
      if b = a then t :: filterBranch a rest else filterBranch a rest

theorem mem_filterBranch {D : Nat} (a : Fin D) {t : List (Fin D)} :
    (C : List (List (Fin D))) → t ∈ filterBranch a C → (a :: t) ∈ C
  | [], h => nomatch h
  | [] :: rest, h => List.mem_cons_of_mem [] (mem_filterBranch a rest h)
  | (b :: u) :: rest, h => by
      unfold filterBranch at h
      by_cases hba : b = a
      · subst hba
        simp only [ite_true] at h
        cases h with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.mem_cons_of_mem _ (mem_filterBranch b rest ht)
      · simp only [hba, ite_false] at h
        exact List.mem_cons_of_mem _ (mem_filterBranch a rest h)

theorem listPrefixFree_filterBranch {D : Nat} (a : Fin D) :
    (C : List (List (Fin D))) → ListPrefixFree C → ListPrefixFree (filterBranch a C)
  | [], _ => trivial
  | [] :: rest, ⟨_, hrest⟩ => listPrefixFree_filterBranch a rest hrest
  | (b :: u) :: rest, ⟨hhead, hrest⟩ => by
      unfold filterBranch
      by_cases hba : b = a
      · subst hba
        simp only [ite_true]
        refine ⟨?_, listPrefixFree_filterBranch b rest hrest⟩
        intro t ht
        have hmem : (b :: t) ∈ rest := mem_filterBranch b rest ht
        have ⟨h1, h2⟩ := hhead (b :: t) hmem
        exact ⟨fun hp => h1 ((isPrefix_cons_iff b b u t).mpr ⟨rfl, hp⟩),
               fun hp => h2 ((isPrefix_cons_iff b b t u).mpr ⟨rfl, hp⟩)⟩
      · simp only [hba, ite_false]
        exact listPrefixFree_filterBranch a rest hrest

theorem filterBranch_len_le {D L : Nat} (a : Fin D) :
    (C : List (List (Fin D))) → (∀ w ∈ C, w.length ≤ L + 1) →
      ∀ t ∈ filterBranch a C, t.length ≤ L
  | [], _, _, h => nomatch h
  | [] :: rest, hlen, t, h =>
      filterBranch_len_le a rest (fun w hw => hlen w (List.mem_cons_of_mem _ hw)) t h
  | (b :: u) :: rest, hlen, t, h => by
      unfold filterBranch at h
      by_cases hba : b = a
      · simp only [hba, ite_true] at h
        cases h with
        | head =>
            have hu : (b :: u).length ≤ L + 1 := hlen (b :: u) (List.Mem.head _)
            exact Nat.le_of_succ_le_succ hu
        | tail _ ht =>
            exact filterBranch_len_le a rest (fun w hw => hlen w (List.mem_cons_of_mem _ hw)) t ht
      · simp only [hba, ite_false] at h
        exact filterBranch_len_le a rest (fun w hw => hlen w (List.mem_cons_of_mem _ hw)) t h

/-- Helper: sum over Fin D in Nat. -/
def finNatSum : {D : Nat} → (Fin D → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + finNatSum (fun i => f i.succ)

theorem finNatSum_add {D : Nat} (f g : Fin D → Nat) :
    finNatSum (fun a => f a + g a) = finNatSum f + finNatSum g := by
  induction D with
  | zero => rfl
  | succ k ih =>
      unfold finNatSum
      rw [ih (fun a => f a.succ) (fun a => g a.succ)]
      rw [Nat.add_assoc, ← Nat.add_assoc (g 0), Nat.add_comm (g 0),
          Nat.add_assoc, ← Nat.add_assoc]

theorem finNatSum_le {D : Nat} {f g : Fin D → Nat} (h : ∀ a, f a ≤ g a) :
    finNatSum f ≤ finNatSum g := by
  induction D with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      unfold finNatSum
      exact Nat.add_le_add (h 0) (ih (fun a => h a.succ))

theorem finNatSum_const (D c : Nat) : finNatSum (fun (_ : Fin D) => c) = D * c := by
  induction D with
  | zero => exact (Nat.zero_mul c).symm
  | succ k ih =>
      unfold finNatSum
      rw [ih, Nat.succ_mul, Nat.add_comm]

theorem finNatSum_indicator {D : Nat} (b : Fin D) (v : Nat) :
    finNatSum (fun a : Fin D => if b = a then v else 0) = v := by
  induction D with
  | zero => exact Fin.elim0 b
  | succ k ih =>
      unfold finNatSum
      refine Fin.cases ?_ ?_ b
      · simp only [ite_true]
        have hzero : finNatSum (fun a : Fin k => if (0 : Fin (k + 1)) = a.succ then v else 0) = 0 := by
          have h0 : ∀ a : Fin k, (if (0 : Fin (k + 1)) = a.succ then v else 0) = 0 := by
            intro a
            have hne : (0 : Fin (k + 1)) ≠ a.succ := fun h => by
              have := congrArg Fin.val h
              exact Nat.succ_ne_zero a.val this.symm
            simp [hne]
          calc
            finNatSum (fun a : Fin k => if (0 : Fin (k + 1)) = a.succ then v else 0)
                = finNatSum (fun _ : Fin k => 0) := by
                    have : (fun a : Fin k => if (0 : Fin (k + 1)) = a.succ then v else 0) = (fun _ => 0) :=
                      funext h0
                    rw [this]
            _ = k * 0 := finNatSum_const k 0
            _ = 0 := Nat.mul_zero k
        rw [hzero, Nat.add_zero]
      · intro j
        have hne0 : j.succ ≠ (0 : Fin (k + 1)) := fun h => by
          have := congrArg Fin.val h
          exact Nat.succ_ne_zero j.val this
        simp only [hne0, ite_false, Nat.zero_add]
        have hstep : (fun a : Fin k => if j.succ = a.succ then v else 0) =
            (fun a : Fin k => if j = a then v else 0) := by
          funext a
          by_cases hja : j = a
          · subst hja; simp
          · have hne : j.succ ≠ a.succ := fun h => hja (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
            simp [hja, hne]
        rw [hstep]
        exact ih j

/-- Exact branching decomposition of kraftNatSum when [] ∉ C. -/
theorem kraftNatSum_split {D L : Nat} :
    (C : List (List (Fin D))) → ([] ∉ C) →
      kraftNatSum D (L + 1) C = finNatSum (fun a : Fin D => kraftNatSum D L (filterBranch a C))
  | [], _ => by
      change 0 = finNatSum (fun _ : Fin D => 0)
      rw [finNatSum_const, Nat.mul_zero]
  | [] :: _, hne => absurd (List.Mem.head _) hne
  | (b :: u) :: rest, hne => by
      have hne_rest : [] ∉ rest := fun h => hne (List.mem_cons_of_mem _ h)
      have hlen : (L + 1) - (b :: u).length = L - u.length := Nat.succ_sub_succ L u.length
      have hbranch : ∀ a : Fin D,
          kraftNatSum D L (filterBranch a ((b :: u) :: rest)) =
          (if b = a then D ^ (L - u.length) else 0) + kraftNatSum D L (filterBranch a rest) := by
        intro a
        change kraftNatSum D L (if b = a then u :: filterBranch a rest else filterBranch a rest) = _
        by_cases hba : b = a
        · simp [hba, kraftNatSum]
        · simp [hba]
      have hfun : (fun a : Fin D => kraftNatSum D L (filterBranch a ((b :: u) :: rest))) =
          (fun a : Fin D => (if b = a then D ^ (L - u.length) else 0) + kraftNatSum D L (filterBranch a rest)) :=
        funext hbranch
      calc
        kraftNatSum D (L + 1) ((b :: u) :: rest)
            = D ^ ((L + 1) - (b :: u).length) + kraftNatSum D (L + 1) rest := rfl
        _ = D ^ (L - u.length) + finNatSum (fun a : Fin D => kraftNatSum D L (filterBranch a rest)) := by
            rw [hlen, kraftNatSum_split rest hne_rest]
        _ = finNatSum (fun a : Fin D => if b = a then D ^ (L - u.length) else 0) +
              finNatSum (fun a : Fin D => kraftNatSum D L (filterBranch a rest)) := by
            rw [finNatSum_indicator b (D ^ (L - u.length))]
        _ = finNatSum (fun a : Fin D => (if b = a then D ^ (L - u.length) else 0) +
              kraftNatSum D L (filterBranch a rest)) := (finNatSum_add _ _).symm
        _ = finNatSum (fun a : Fin D => kraftNatSum D L (filterBranch a ((b :: u) :: rest))) := by
            rw [← hfun]

/-- If [] ∈ C and C is prefix-free, then C = [[]]. -/
theorem listPrefixFree_mem_nil {α : Type} :
    (C : List (List α)) → ListPrefixFree C → [] ∈ C → C = [[]]
  | [], _, hmem => nomatch hmem
  | w :: rest, ⟨hhead, hrest⟩, hmem => by
      cases hmem with
      | head =>
          cases rest with
          | nil => rfl
          | cons v _ =>
              have ⟨h1, _⟩ := hhead v (List.Mem.head _)
              exact absurd (isPrefix_nil v) h1
      | tail _ hmem_rest =>
          have ⟨_, h2⟩ := hhead [] hmem_rest
          exact absurd (isPrefix_nil w) h2

/-- THEOREM 5a (Universal D-ary Kraft Inequality in Nat):
    For ALL alphabet sizes D, ALL max lengths L, and ALL prefix-free codes C
    with max codeword length ≤ L, ∑_{w ∈ C} D^(L - |w|) ≤ D^L. -/
theorem kraft_inequality_dary_nat (D L : Nat) :
    ∀ (C : List (List (Fin D))),
      ListPrefixFree C → (∀ w ∈ C, w.length ≤ L) →
      kraftNatSum D L C ≤ D ^ L := by
  induction L with
  | zero =>
      intro C hpf hlen
      cases C with
      | nil => exact Nat.zero_le _
      | cons w rest =>
          have hw0 : w.length = 0 := Nat.eq_zero_of_le_zero (hlen w (List.Mem.head _))
          cases w with
          | nil =>
              have hC : ([] :: rest) = [[]] := listPrefixFree_mem_nil ([] :: rest) hpf (List.Mem.head _)
              rw [hC]
              simp [kraftNatSum]
          | cons _ _ => exact absurd hw0 (Nat.succ_ne_zero _)
  | succ L' ih =>
      intro C hpf hlen
      by_cases hnil : [] ∈ C
      · have hC : C = [[]] := listPrefixFree_mem_nil C hpf hnil
        rw [hC]
        simp [kraftNatSum]
      · rw [kraftNatSum_split C hnil]
        calc
          finNatSum (fun a : Fin D => kraftNatSum D L' (filterBranch a C))
              ≤ finNatSum (fun _ : Fin D => D ^ L') := by
                  apply finNatSum_le; intro a
                  exact ih (filterBranch a C)
                    (listPrefixFree_filterBranch a C hpf)
                    (filterBranch_len_le a C hlen)
          _ = D * D ^ L' := finNatSum_const D (D ^ L')
          _ = D ^ (L' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-! ### Bridge from Fin m → List α to List (List α) and Rational Kraft Inequality -/

/-- Convert Fin m → α to List α. -/
def finToList : {m : Nat} → (Fin m → α) → List α
  | 0, _ => []
  | _ + 1, f => f 0 :: finToList (fun i => f i.succ)

theorem mem_finToList {α : Type} : {m : Nat} → {f : Fin m → α} → {x : α} →
    x ∈ finToList f → ∃ i : Fin m, f i = x
  | 0, _, _, h => nomatch h
  | _ + 1, f, x, h => by
      cases h with
      | head => exact ⟨0, rfl⟩
      | tail _ ht =>
          rcases mem_finToList ht with ⟨j, hj⟩
          exact ⟨j.succ, hj⟩

theorem listPrefixFree_finToList {α : Type} :
    {m : Nat} → {code : Fin m → List α} → PrefixFree code → ListPrefixFree (finToList code)
  | 0, _, _ => trivial
  | _ + 1, code, hpf => by
      unfold finToList ListPrefixFree
      refine ⟨?_, listPrefixFree_finToList (fun i j hij => hpf i.succ j.succ (fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))))⟩
      intro v hv
      rcases mem_finToList hv with ⟨j, rfl⟩
      have hne : (0 : Fin (_ + 1)) ≠ j.succ := fun h => Nat.succ_ne_zero j.val (congrArg Fin.val h).symm
      exact ⟨hpf 0 j.succ hne, hpf j.succ 0 hne.symm⟩

/-- Maximum codeword length of a Fin m code. -/
def maxCodeLen {α : Type} : {m : Nat} → (Fin m → List α) → Nat
  | 0, _ => 0
  | _ + 1, code => Nat.max (code 0).length (maxCodeLen (fun i => code i.succ))

theorem codeLen_le_maxCodeLen {α : Type} :
    {m : Nat} → (code : Fin m → List α) → ∀ i : Fin m, (code i).length ≤ maxCodeLen code
  | 0, _, i => Fin.elim0 i
  | _ + 1, code, i => by
      unfold maxCodeLen
      refine Fin.cases ?_ ?_ i
      · exact Nat.le_max_left _ _
      · intro j
        exact Nat.le_trans (codeLen_le_maxCodeLen (fun k => code k.succ) j) (Nat.le_max_right _ _)

/-- Exact rational D-ary Kraft sum: ∑_{i=0}^{m-1} D^{-ℓ_i}. -/
def kraftSumD {α : Type} {m : Nat} (D : Nat) (code : Fin m → List α) : Q :=
  finSum (fun i : Fin m => (1 : Q) / (ofNat D) ^ (code i).length)

/-- Binary Kraft sum: ∑_{i=0}^{m-1} 2^{-ℓ_i}. -/
def kraftSum {m : Nat} (code : Fin m → List Bool) : Q :=
  finSum (fun i : Fin m => (1 : Q) / (2 : Q) ^ (code i).length)

theorem kraftNatSum_eq_scaled_kraftSumD {α : Type} {m : Nat} {D L : Nat} (hD : 0 < D)
    (code : Fin m → List α) (hlen : ∀ i, (code i).length ≤ L) :
    ofNat (kraftNatSum D L (finToList code)) =
      ofNat (D ^ L) * kraftSumD D code := by
  induction m with
  | zero =>
      unfold finToList kraftNatSum kraftSumD
      rw [finSum_zero_len, mul_zero]; rfl
  | succ k ih =>
      unfold finToList kraftNatSum kraftSumD
      rw [ofNat_add, finSum_succ, left_distrib]
      congr 1
      · have hsub : (code 0).length + (L - (code 0).length) = L :=
          Nat.add_sub_of_le (hlen 0)
        have hpow : ofNat (D ^ L) = ofNat (D ^ (code 0).length) * ofNat (D ^ (L - (code 0).length)) := by
          rw [← ofNat_mul, ← Nat.pow_add, hsub]
        have hne : (ofNat D) ^ (code 0).length ≠ 0 :=
          ne_of_gt (pow_pos (ofNat_pos hD) _)
        rw [hpow, ofNat_pow, ofNat_pow, mul_div_assoc, mul_one, mul_div_cancel_left₀ _ hne]
      · exact ih (fun i => code i.succ) (fun i => hlen i.succ)

/-- THEOREM 5b (Universal D-ary Rational Kraft Inequality):
    For ALL alphabet sizes D ≥ 1 and ALL finite D-ary prefix-free codes,
    ∑_{i=0}^{m-1} D^{-ℓ_i} ≤ 1. -/
theorem kraft_inequality_dary {m D : Nat} (hD : 0 < D) (code : Fin m → List (Fin D))
    (hpf : PrefixFree code) :
    kraftSumD D code ≤ 1 := by
  let L := maxCodeLen code
  have hlen : ∀ i, (code i).length ≤ L := codeLen_le_maxCodeLen code
  have hlen_list : ∀ w ∈ finToList code, w.length ≤ L := by
    intro w hw
    rcases mem_finToList hw with ⟨i, rfl⟩
    exact hlen i
  have hnat := kraft_inequality_dary_nat D L (finToList code) (listPrefixFree_finToList hpf) hlen_list
  have hQ : ofNat (kraftNatSum D L (finToList code)) ≤ ofNat (D ^ L) := ofNat_le_ofNat.mpr hnat
  rw [kraftNatSum_eq_scaled_kraftSumD hD code hlen] at hQ
  have hDL_pos : (0 : Q) < ofNat (D ^ L) := ofNat_pos (Nat.pow_pos hD)
  have h1 : ofNat (D ^ L) * kraftSumD D code ≤ ofNat (D ^ L) * 1 := by rwa [mul_one]
  exact le_of_mul_le_mul_left h1 hDL_pos

/-- Encoding Bool → Fin 2 to specialize D-ary Kraft to binary prefix-free codes. -/
def boolToFin2 (b : Bool) : Fin 2 := if b then Fin.succ 0 else 0

theorem boolToFin2_inj {a b : Bool} (h : boolToFin2 a = boolToFin2 b) : a = b := by
  cases a <;> cases b <;> simp [boolToFin2] at h ⊢

theorem isPrefix_map_boolToFin2 {u v : List Bool}
    (h : IsPrefix (u.map boolToFin2) (v.map boolToFin2)) : IsPrefix u v := by
  induction u generalizing v with
  | nil => exact isPrefix_nil v
  | cons a ut ih =>
      cases v with
      | nil =>
          rcases h with ⟨s, hs⟩
          simp at hs
      | cons b vt =>
          simp only [List.map_cons] at h
          have ⟨hab, htail⟩ := (isPrefix_cons_iff _ _ _ _).mp h
          have rfl_ab : a = b := boolToFin2_inj hab
          subst rfl_ab
          exact (isPrefix_cons_iff a a ut vt).mpr ⟨rfl, ih htail⟩

/-- THEOREM 5c (Universal Binary Kraft-McMillan Prefix-Code Inequality over Q):
    For EVERY finite binary prefix-free code code : Fin m → List Bool,
    ∑_{i=0}^{m-1} 2^{-ℓ_i} ≤ 1. -/
theorem kraft_inequality_prefix_codes {m : Nat} (code : Fin m → List Bool)
    (hpf : PrefixFree code) :
    kraftSum code ≤ 1 := by
  let code2 : Fin m → List (Fin 2) := fun i => (code i).map boolToFin2
  have hpf2 : PrefixFree code2 := fun i j hij hp => hpf i j hij (isPrefix_map_boolToFin2 hp)
  have h := kraft_inequality_dary (D := 2) (by decide) code2 hpf2
  have heq : kraftSum code = kraftSumD 2 code2 := by
    unfold kraftSum kraftSumD
    apply finSum_congr; intro i
    simp [code2, List.length_map]
    rfl
  rwa [heq]

/-! ### Constructive Converse Kraft Theorem (Dyadic Interval Prefix-Code Construction) -/

/-- Big-endian k-bit binary representation of (x mod 2^k). -/
def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, x => bitsOf k (x / 2) ++ [decide (x % 2 = 1)]

theorem bitsOf_length (k x : Nat) : (bitsOf k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ j ih => simp [bitsOf, ih]

theorem bitsOf_take (a b x : Nat) (hab : a ≤ b) :
    (bitsOf b x).take a = bitsOf a (x / 2 ^ (b - a)) := by
  induction b generalizing x with
  | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0; rfl
  | succ j ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · rw [Nat.sub_self, Nat.pow_zero, Nat.div_one]
        exact List.take_of_length_le (Nat.le_of_eq (bitsOf_length (j + 1) x))
      · have haj : a ≤ j := Nat.le_of_lt_succ hlt
        change (bitsOf j (x / 2) ++ [decide (x % 2 = 1)]).take a = bitsOf a (x / 2 ^ (j + 1 - a))
        have htake : (bitsOf j (x / 2) ++ [decide (x % 2 = 1)]).take a =
            (bitsOf j (x / 2)).take a := by
          rw [List.take_append_of_le_length (by rw [bitsOf_length]; exact haj)]
        rw [htake, ih (x / 2) haj]
        have hsub : j + 1 - a = (j - a) + 1 := Nat.succ_sub haj
        rw [hsub, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]

theorem bitsOf_inj {k x y : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : bitsOf k x = bitsOf k y) : x = y := by
  induction k generalizing x y with
  | zero =>
      have hx0 : x = 0 := Nat.lt_one_iff.mp hx
      have hy0 : y = 0 := Nat.lt_one_iff.mp hy
      rw [hx0, hy0]
  | succ j ih =>
      unfold bitsOf at h
      have hlen : (bitsOf j (x / 2)).length = (bitsOf j (y / 2)).length := by
        rw [bitsOf_length, bitsOf_length]
      have hpair := List.append_inj h hlen
      have hdiv_eq : x / 2 = y / 2 := by
        apply ih
        · exact nat_div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hx)
        · exact nat_div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hy)
        · exact hpair.1
      have hbit_eq : decide (x % 2 = 1) = decide (y % 2 = 1) := by
        have := hpair.2
        injection this
      have hmod_eq : x % 2 = y % 2 := by
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
        simp [hx, hy] at hbit_eq ⊢
      have hx_rec : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
      have hy_rec : 2 * (y / 2) + y % 2 = y := Nat.div_add_mod y 2
      rw [← hx_rec, ← hy_rec, hdiv_eq, hmod_eq]

/-- Prefix sum of scaled dyadic weights ∑_{j < i} 2^(L - ℓ_j). -/
def dyadicOffset {m : Nat} (L : Nat) (lens : Fin m → Nat) (i : Fin m) : Nat :=
  finNatSum (fun j : Fin m => if j.val < i.val then 2 ^ (L - lens j) else 0)

theorem dyadicOffset_step {m : Nat} (L : Nat) (lens : Fin m → Nat)
    {i j : Fin m} (hij : i.val < j.val) :
    dyadicOffset L lens i + 2 ^ (L - lens i) ≤ dyadicOffset L lens j := by
  unfold dyadicOffset
  rw [← finNatSum_indicator i (2 ^ (L - lens i)), ← finNatSum_add]
  apply finNatSum_le; intro k
  by_cases hki : k.val < i.val
  · have hkj : k.val < j.val := Nat.lt_trans hki hij
    have hne : i ≠ k := fun h => Nat.lt_irrefl i.val (h ▸ hki)
    simp [hki, hkj, hne]
  · by_cases hik : i = k
    · subst hik
      simp [hij, Nat.lt_irrefl]
    · simp [hki, hik]

theorem dyadicOffset_add_weight_le_total {m : Nat} (L : Nat) (lens : Fin m → Nat) (i : Fin m) :
    dyadicOffset L lens i + 2 ^ (L - lens i) ≤ finNatSum (fun k : Fin m => 2 ^ (L - lens k)) := by
  unfold dyadicOffset
  rw [← finNatSum_indicator i (2 ^ (L - lens i)), ← finNatSum_add]
  apply finNatSum_le; intro k
  by_cases hki : k.val < i.val
  · have hne : i ≠ k := fun h => Nat.lt_irrefl i.val (h ▸ hki)
    simp [hki, hne]
  · by_cases hik : i = k
    · subst hik
      simp [Nat.lt_irrefl]
    · simp [hki, hik]

/-- THEOREM 5d (Constructive Converse Kraft Theorem):
    Given ANY monotone length sequence ℓ : Fin m → Nat with ℓ_i ≤ L and
    ∑_{i=0}^{m-1} 2^(L - ℓ_i) ≤ 2^L, there exists an explicit binary prefix-free code
    code : Fin m → List Bool with (code i).length = ℓ_i for all i. -/
theorem kraft_converse_exists_prefix_code {m L : Nat} (lens : Fin m → Nat)
    (hmono : ∀ i j : Fin m, i.val < j.val → lens i ≤ lens j)
    (hleL : ∀ i : Fin m, lens i ≤ L)
    (hkraft : finNatSum (fun i : Fin m => 2 ^ (L - lens i)) ≤ 2 ^ L) :
    ∃ code : Fin m → List Bool, PrefixFree code ∧ ∀ i : Fin m, (code i).length = lens i := by
  let code : Fin m → List Bool := fun i =>
    bitsOf (lens i) (dyadicOffset L lens i / 2 ^ (L - lens i))
  refine ⟨code, ?_, fun i => bitsOf_length _ _⟩
  intro i j hij hpre
  -- Helper: bound offset_k / 2^(L - lens k) < 2^(lens k)
  have hlt_pow : ∀ k : Fin m, dyadicOffset L lens k / 2 ^ (L - lens k) < 2 ^ (lens k) := by
    intro k
    have hlt_2L : dyadicOffset L lens k < 2 ^ L := by
      have h1 := dyadicOffset_add_weight_le_total L lens k
      have hpos : 0 < 2 ^ (L - lens k) := Nat.pow_pos (by decide)
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) (Nat.le_trans h1 hkraft)
    have hmul : 2 ^ (L - lens k) * 2 ^ (lens k) = 2 ^ L := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (hleL k)]
    exact nat_div_lt_of_lt_mul (hmul.symm ▸ hlt_2L)
  -- Helper: if a < b and lens a ≤ lens b, then code a cannot be a prefix of code b
  have hnot_pre : ∀ a b : Fin m, a.val < b.val → ¬ IsPrefix (code a) (code b) := by
    intro a b hab hp
    have hlen_ab : lens a ≤ lens b := hmono a b hab
    rcases hp with ⟨s, hs⟩
    have htake : code a = (code b).take (lens a) := by
      rw [← hs, List.take_left' (bitsOf_length _ _)]
    have htake_b : (code b).take (lens a) = bitsOf (lens a) (dyadicOffset L lens b / 2 ^ (L - lens a)) := by
      dsimp [code]
      rw [bitsOf_take (lens a) (lens b) _ hlen_ab]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      have hsub_add : (L - lens b) + (lens b - lens a) = L - lens a := by
        have h1 : (L - lens b) + lens b = L := Nat.sub_add_cancel (hleL b)
        have h2 : (L - lens b) + (lens b - lens a) + lens a = L := by
          rw [Nat.add_assoc, Nat.sub_add_cancel hlen_ab, h1]
        exact Nat.sub_eq_of_eq_add h2.symm |>.symm
      rw [hsub_add]
    rw [htake_b] at htake
    have hdiv_b_lt : dyadicOffset L lens b / 2 ^ (L - lens a) < 2 ^ (lens a) := by
      have hlt_2L : dyadicOffset L lens b < 2 ^ L := by
        have h1 := dyadicOffset_add_weight_le_total L lens b
        have hpos : 0 < 2 ^ (L - lens b) := Nat.pow_pos (by decide)
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) (Nat.le_trans h1 hkraft)
      have hmul : 2 ^ (L - lens a) * 2 ^ (lens a) = 2 ^ L := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (hleL a)]
      exact nat_div_lt_of_lt_mul (hmul.symm ▸ hlt_2L)
    have heq_div : dyadicOffset L lens a / 2 ^ (L - lens a) =
        dyadicOffset L lens b / 2 ^ (L - lens a) :=
      bitsOf_inj (hlt_pow a) hdiv_b_lt htake
    have hstep := dyadicOffset_step L lens hab
    have hpos : 0 < 2 ^ (L - lens a) := Nat.pow_pos (by decide)
    have hge : dyadicOffset L lens a / 2 ^ (L - lens a) + 1 ≤
        dyadicOffset L lens b / 2 ^ (L - lens a) := by
      have h1 := Nat.div_le_div_right (c := 2 ^ (L - lens a)) hstep
      rwa [Nat.add_div_right _ hpos] at h1
    rw [heq_div] at hge
    exact Nat.not_succ_le_self _ hge
  rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
  · exact hnot_pre i j hlt hpre
  · have hlen_ji : lens j ≤ lens i := hmono j i hgt
    have hlen_ij : lens i ≤ lens j := by
      have := isPrefix_length_le hpre
      rwa [bitsOf_length, bitsOf_length] at this
    have heq_len : lens i = lens j := Nat.le_antisymm hlen_ij hlen_ji
    rcases hpre with ⟨s, hs⟩
    have hs_nil : s = [] := by
      have hlen_app := congrArg List.length hs
      rw [List.length_append, bitsOf_length, bitsOf_length, heq_len] at hlen_app
      have hs0 : s.length = 0 := by
        have h1 : lens j + s.length = lens j + 0 := by rw [Nat.add_zero]; exact hlen_app
        exact Nat.add_left_cancel h1
      exact List.eq_nil_of_length_eq_zero hs0
    rw [hs_nil, List.append_nil] at hs
    exact hnot_pre j i hgt ⟨[], by rw [List.append_nil, hs]⟩

end DiscreteProb
