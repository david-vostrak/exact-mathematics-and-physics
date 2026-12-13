-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AdditiveCombinatorics/RuzsaPetridis.lean

  Choice-free, Init-only formalization for ALL finite abelian groups G:
    1. Ruzsa's Triangle Inequality (`ruzsa_triangle_inequality`, `ruzsa_triangle_sumset`)
    2. Petridis's Lemma (2012) (`petridis_lemma`, `petridis_iterated`)
    3. Full Plünnecke–Ruzsa Inequality for all k, l : Nat
       (`plunnecke_ruzsa_iterated_subset`, `plunnecke_ruzsa_k_B`,
        `plunnecke_ruzsa_k_B_sub_l_B`)

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide.
-/
import AdditiveCombinatorics.AbelianGroup

namespace AddComb

section RuzsaAndPetridis

variable {G : Type u} [AbelianGroup G]

open AbelianGroup FSet

/-! ### Part 1: Ruzsa's Triangle Inequality (Constructive, Zero Choice) -/

/-- Constructively pick the first `(b, c) ∈ B × C` with `b - c = d`. -/
def findDiffWitness (B C : FSet G) (d : G) : G × G :=
  match (FSet.product B C).elems.find? (fun p => decide (sub p.1 p.2 = d)) with
  | some p => p
  | none => (zero, zero)

theorem findDiffWitness_spec {B C : FSet G} {d : G} (hd : d ∈ diffset B C) :
    let p := findDiffWitness B C d
    p.1 ∈ B ∧ p.2 ∈ C ∧ sub p.1 p.2 = d := by
  unfold findDiffWitness
  cases hfind : (FSet.product B C).elems.find? (fun p => decide (sub p.1 p.2 = d)) with
  | some p =>
    have hmem : p ∈ (FSet.product B C).elems := List.mem_of_find?_eq_some hfind
    have hpred : (fun q : G × G => decide (sub q.1 q.2 = d)) p = true :=
      List.find?_some (p := fun q : G × G => decide (sub q.1 q.2 = d)) hfind
    have hpair := mem_product.mp hmem
    exact ⟨hpair.1, hpair.2, of_decide_eq_true hpred⟩
  | none =>
    rcases mem_diffset.mp hd with ⟨b, hb, c, hc, hbc⟩
    have hp : (b, c) ∈ (FSet.product B C).elems := mem_product.mpr ⟨hb, hc⟩
    have hnone := List.find?_eq_none.mp hfind (b, c) hp
    simp [hbc] at hnone

/-- **Ruzsa's Triangle Inequality** (universal for ALL abelian groups `G`, choice-free):
    `|A| * |B - C| ≤ |A - B| * |A - C|`. -/
theorem ruzsa_triangle_inequality (A B C : FSet G) :
    A.card * (diffset B C).card ≤ (diffset A B).card * (diffset A C).card := by
  let phi : G × G → G × G := fun p =>
    let w := findDiffWitness B C p.2
    (sub p.1 w.1, sub p.1 w.2)
  have hcard : (FSet.product A (diffset B C)).card ≤ (FSet.product (diffset A B) (diffset A C)).card := by
    refine card_le_card_of_inj phi ?_ ?_
    · intro p hp
      rcases mem_product.mp hp with ⟨ha, hd⟩
      rcases findDiffWitness_spec hd with ⟨hb, hc, _⟩
      exact mem_product.mpr ⟨mem_diffset.mpr ⟨p.1, ha, _, hb, rfl⟩,
                             mem_diffset.mpr ⟨p.1, ha, _, hc, rfl⟩⟩
    · intro p1 hp1 p2 hp2 heq
      rcases p1 with ⟨a1, d1⟩
      rcases p2 with ⟨a2, d2⟩
      rcases mem_product.mp hp1 with ⟨_, hd1⟩
      rcases mem_product.mp hp2 with ⟨_, hd2⟩
      have hw1 := findDiffWitness_spec hd1
      have hw2 := findDiffWitness_spec hd2
      dsimp only at hw1 hw2
      simp only [phi, Prod.mk.injEq] at heq
      rcases heq with ⟨heq1, heq2⟩
      have hd_neg : sub (findDiffWitness B C d1).2 (findDiffWitness B C d1).1 =
                    sub (findDiffWitness B C d2).2 (findDiffWitness B C d2).1 := by
        rw [← sub_sub_sub_eq a1 (findDiffWitness B C d1).1 (findDiffWitness B C d1).2,
            ← sub_sub_sub_eq a2 (findDiffWitness B C d2).1 (findDiffWitness B C d2).2,
            heq1, heq2]
      have hd_eq : d1 = d2 := by
        have h1 : neg d1 = neg d2 := by
          rw [← hw1.2.2, ← hw2.2.2, neg_sub, neg_sub]
          exact hd_neg
        exact neg_inj h1
      subst hd_eq
      have ha_eq : a1 = a2 := by
        simp only [sub] at heq1
        exact add_right_cancel heq1
      subst ha_eq
      rfl
  rw [card_product, card_product] at hcard
  exact hcard

/-- Sumset form of Ruzsa's Triangle Inequality:
    `|A| * |B - C| ≤ |A + B| * |A + C|`. -/
theorem ruzsa_triangle_sumset (A B C : FSet G) :
    A.card * (diffset B C).card ≤ (sumset A B).card * (sumset A C).card := by
  have h := ruzsa_triangle_inequality (negset A) B C
  rw [card_negset, card_diffset_negset_left, card_diffset_negset_left] at h
  exact h

/-! ### Part 2: Petridis's Lemma (2012) -/

/-- **Petridis's Lemma (2012)** (universal for ALL abelian groups `G`, choice-free):
    If `X` minimizes `|Y + B| / |Y|` among all nonempty `Y ⊆ X`, then for EVERY finite `C`,
    `|X + B + C| * |X| ≤ |X + B| * |X + C|`. -/
theorem petridis_lemma (X B C : FSet G)
    (hmin : ∀ Y : FSet G, Y ⊆ X → Y.card > 0 →
      (sumset X B).card * Y.card ≤ (sumset Y B).card * X.card) :
    (sumset (sumset X B) C).card * X.card ≤ (sumset X B).card * (sumset X C).card := by
  have hmain : ∀ (l : List G) (hnd : l.Nodup),
      let C' : FSet G := ⟨l, hnd⟩
      (sumset (sumset X B) C').card * X.card ≤ (sumset X B).card * (sumset X C').card := by
    intro l
    induction l with
    | nil =>
      intro hnd
      have hC0 : (⟨[], hnd⟩ : FSet G) = FSet.empty := rfl
      simp only [hC0, sumset_empty_right, Nat.zero_mul, Nat.mul_zero, Nat.le_refl]
    | cons c cs ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨_, hnd_cs⟩
      let C0 : FSet G := ⟨cs, hnd_cs⟩
      let C1 : FSet G := ⟨c :: cs, hnd⟩
      have hIH : (sumset (sumset X B) C0).card * X.card ≤
                 (sumset X B).card * (sumset X C0).card := ih hnd_cs
      have hC1_eq : ∀ u, u ∈ C1 ↔ u ∈ FSet.insert c C0 := by
        intro u
        rw [mem_insert]
        simp only [C1, C0, mem_iff, List.mem_cons]
      -- Define Z = {x ∈ X | x + c ∈ X + C0}
      let Z : FSet G := X.filter (fun x => decide (add x c ∈ sumset X C0))
      -- (1) |X + C1| + |Z| = |X + C0| + |X|
      have hXC1_card : (sumset X C1).card + Z.card = (sumset X C0).card + X.card := by
        have hEq1 : (sumset X C1).card = (FSet.union (sumset X C0) (translate c X)).card := by
          apply card_eq_card_of_equiv
          intro u
          have h1 : u ∈ sumset X C1 ↔ u ∈ sumset X (FSet.insert c C0) := by
            simp only [mem_sumset, hC1_eq]
          rw [h1]
          exact sumset_insert_equiv X C0 c u
        rw [hEq1, card_union_eq_add_sdiff]
        have hBij : (FSet.sdiff (translate c X) (sumset X C0)).card = (FSet.sdiff X Z).card := by
          refine card_eq_of_bij (fun u => sub u c) (fun x => add x c) ?_ ?_ ?_ ?_
          · intro u hu
            rcases mem_sdiff.mp hu with ⟨htr, hnot⟩
            rcases mem_translate.mp htr with ⟨x, hx, rfl⟩
            rw [add_sub_cancel]
            exact mem_sdiff.mpr ⟨hx, fun hz => hnot (of_decide_eq_true (mem_filter.mp hz).2)⟩
          · intro x hx
            rcases mem_sdiff.mp hx with ⟨hxX, hxnotZ⟩
            refine mem_sdiff.mpr ⟨mem_translate.mpr ⟨x, hxX, rfl⟩, ?_⟩
            intro hmem
            exact hxnotZ (mem_filter.mpr ⟨hxX, decide_eq_true hmem⟩)
          · intro u _; exact sub_add_cancel u c
          · intro x _; exact add_sub_cancel x c
        rw [hBij]
        have hXZ : (FSet.sdiff X Z).card + Z.card = X.card :=
          card_sdiff_add_card_of_subset (filter_subset (fun x => decide (add x c ∈ sumset X C0)) X)
        omega
      -- (2) |(X + B) + C1| + |Z + B| ≤ |(X + B) + C0| + |X + B|
      have hXBC1_card :
          (sumset (sumset X B) C1).card + (sumset Z B).card ≤
          (sumset (sumset X B) C0).card + (sumset X B).card := by
        have hEq1 : (sumset (sumset X B) C1).card =
            (FSet.union (sumset (sumset X B) C0) (translate c (sumset X B))).card := by
          apply card_eq_card_of_equiv
          intro u
          have h1 : u ∈ sumset (sumset X B) C1 ↔ u ∈ sumset (sumset X B) (FSet.insert c C0) := by
            simp only [mem_sumset, hC1_eq]
          rw [h1]
          exact sumset_insert_equiv (sumset X B) C0 c u
        rw [hEq1, card_union_eq_add_sdiff]
        have hSub : translate c (sumset Z B) ⊆
            FSet.inter (translate c (sumset X B)) (sumset (sumset X B) C0) := by
          intro u hu
          rcases mem_translate.mp hu with ⟨zb, hzb, rfl⟩
          rcases mem_sumset.mp hzb with ⟨z, hz, b, hb, rfl⟩
          rcases mem_filter.mp hz with ⟨hzX, hzc_dec⟩
          have hzc : add z c ∈ sumset X C0 := of_decide_eq_true hzc_dec
          rcases mem_sumset.mp hzc with ⟨x0, hx0, c0, hc0, hxc⟩
          refine mem_inter.mpr ⟨?_, ?_⟩
          · exact mem_translate.mpr ⟨add z b, mem_sumset.mpr ⟨z, hzX, b, hb, rfl⟩, rfl⟩
          · refine mem_sumset.mpr ⟨add x0 b, mem_sumset.mpr ⟨x0, hx0, b, hb, rfl⟩, c0, hc0, ?_⟩
            calc add (add x0 b) c0
                = add (add x0 c0) b := add_right_comm x0 b c0
              _ = add (add z c) b := by rw [hxc]
              _ = add (add z b) c := add_right_comm z c b
        have hLe : (sumset Z B).card ≤
            (FSet.inter (translate c (sumset X B)) (sumset (sumset X B) C0)).card := by
          rw [← card_translate c (sumset Z B)]
          exact card_le_card_of_subset hSub
        have hSplit := card_inter_add_card_sdiff (translate c (sumset X B)) (sumset (sumset X B) C0)
        rw [card_translate] at hSplit
        omega
      -- (3) |X + B| * |Z| ≤ |Z + B| * |X| (holds whether Z is empty or nonempty!)
      have hZmin : (sumset X B).card * Z.card ≤ (sumset Z B).card * X.card := by
        by_cases hZpos : Z.card > 0
        · exact hmin Z (filter_subset _ X) hZpos
        · have hZ0 : Z.card = 0 := by omega
          rw [hZ0, Nat.mul_zero]
          exact Nat.zero_le _
      -- (4) Combine (1), (2), (3) + hIH without any Nat subtraction!
      have hStep1 :
          (sumset (sumset X B) C1).card * X.card + (sumset Z B).card * X.card ≤
          (sumset (sumset X B) C0).card * X.card + (sumset X B).card * X.card := by
        rw [← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right X.card hXBC1_card
      have hStep2 :
          (sumset (sumset X B) C0).card * X.card + (sumset X B).card * X.card ≤
          (sumset X B).card * (sumset X C0).card + (sumset X B).card * X.card :=
        Nat.add_le_add_right hIH _
      have hStep3 :
          (sumset X B).card * (sumset X C0).card + (sumset X B).card * X.card =
          (sumset X B).card * (sumset X C1).card + (sumset X B).card * Z.card := by
        rw [← Nat.mul_add, ← Nat.mul_add, hXC1_card]
      have hStep4 :
          (sumset X B).card * (sumset X C1).card + (sumset X B).card * Z.card ≤
          (sumset X B).card * (sumset X C1).card + (sumset Z B).card * X.card :=
        Nat.add_le_add_left hZmin _
      change (sumset (sumset X B) C1).card * X.card ≤ (sumset X B).card * (sumset X C1).card
      omega
  exact hmain C.elems C.nodup

/-- Iterated Petridis bound for all `k : Nat`:
    `|X + kB| * |X|^k ≤ |X + B|^k * |X|`. -/
theorem petridis_iterated (X B : FSet G)
    (hmin : ∀ Y : FSet G, Y ⊆ X → Y.card > 0 →
      (sumset X B).card * Y.card ≤ (sumset Y B).card * X.card) :
    ∀ k : Nat, (sumset X (iterSumset k B)).card * X.card ^ k ≤
               (sumset X B).card ^ k * X.card
  | 0 => by
    simp only [iterSumset, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    rw [card_sumset_singleton_zero_right]
    exact Nat.le_refl _
  | k + 1 => by
    have ih := petridis_iterated X B hmin k
    have hpet := petridis_lemma X B (iterSumset k B) hmin
    have hEq : (sumset X (iterSumset (k + 1) B)).card =
               (sumset (sumset X B) (iterSumset k B)).card := by
      simp only [iterSumset]
      calc (sumset X (sumset (iterSumset k B) B)).card
          = (sumset X (sumset B (iterSumset k B))).card := by
              rw [card_sumset_comm X, card_sumset_congr_left (sumset_comm_equiv _ _),
                  card_sumset_comm _ X]
        _ = (sumset (sumset X B) (iterSumset k B)).card := (card_sumset_assoc X B _).symm
    rw [hEq, Nat.pow_succ, Nat.pow_succ]
    calc (sumset (sumset X B) (iterSumset k B)).card * (X.card ^ k * X.card)
        = ((sumset (sumset X B) (iterSumset k B)).card * X.card) * X.card ^ k := by ac_rfl
      _ ≤ ((sumset X B).card * (sumset X (iterSumset k B)).card) * X.card ^ k :=
            Nat.mul_le_mul_right (X.card ^ k) hpet
      _ = (sumset X B).card * ((sumset X (iterSumset k B)).card * X.card ^ k) := by ac_rfl
      _ ≤ (sumset X B).card * ((sumset X B).card ^ k * X.card) :=
            Nat.mul_le_mul_left _ ih
      _ = (sumset X B).card ^ k * (sumset X B).card * X.card := by ac_rfl

/-! ### Part 3: Full Plünnecke–Ruzsa Inequality (Universal for ALL `k, l : Nat`) -/

/-- **Plünnecke–Ruzsa Subset Form** (universal, choice-free):
    If `A` is nonempty and `|A + B| ≤ K * |A|`, there exists a nonempty subset `X ⊆ A`
    such that for ALL `k : Nat`, `|X + kB| ≤ K^k * |X|`. -/
theorem plunnecke_ruzsa_iterated_subset (A B : FSet G) (hA : A.card > 0) (K : Nat)
    (hK : (sumset A B).card ≤ K * A.card) :
    ∃ X : FSet G, X ⊆ A ∧ X.card > 0 ∧
      ∀ k : Nat, (sumset X (iterSumset k B)).card ≤ K ^ k * X.card := by
  have hw_ext : ∀ Y1 Y2 : FSet G, (∀ x, x ∈ Y1 ↔ x ∈ Y2) →
      (sumset Y1 B).card = (sumset Y2 B).card :=
    fun _ _ h => card_sumset_congr_left h
  rcases exists_min_ratio_nonempty_subset A hA (fun Y => (sumset Y B).card) hw_ext with
    ⟨X, hXsub, hXpos, hXmin⟩
  have hXB_le : (sumset X B).card ≤ K * X.card := by
    have h1 := hXmin A (subset_refl A) hA
    have h2 : (sumset X B).card * A.card ≤ (K * X.card) * A.card := by
      calc (sumset X B).card * A.card
          ≤ (sumset A B).card * X.card := h1
        _ ≤ (K * A.card) * X.card := Nat.mul_le_mul_right X.card hK
        _ = (K * X.card) * A.card := by ac_rfl
    exact Nat.le_of_mul_le_mul_right h2 hA
  refine ⟨X, hXsub, hXpos, ?_⟩
  intro k
  have hminX : ∀ Y : FSet G, Y ⊆ X → Y.card > 0 →
      (sumset X B).card * Y.card ≤ (sumset Y B).card * X.card :=
    fun Y hYX hYpos => hXmin Y (subset_trans hYX hXsub) hYpos
  have hpet := petridis_iterated X B hminX k
  have hpow_le : (sumset X B).card ^ k ≤ (K * X.card) ^ k :=
    Nat.pow_le_pow_left hXB_le k
  have hpow_mul : (K * X.card) ^ k = K ^ k * X.card ^ k := Nat.mul_pow K X.card k
  have hmul : (sumset X (iterSumset k B)).card * X.card ^ k ≤ (K ^ k * X.card) * X.card ^ k := by
    calc (sumset X (iterSumset k B)).card * X.card ^ k
        ≤ (sumset X B).card ^ k * X.card := hpet
      _ ≤ (K * X.card) ^ k * X.card := Nat.mul_le_mul_right X.card hpow_le
      _ = (K ^ k * X.card ^ k) * X.card := by rw [hpow_mul]
      _ = (K ^ k * X.card) * X.card ^ k := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hXpos)

/-- **Plünnecke–Ruzsa Inequality for Iterated Sumsets `kB`**:
    `|A + B| ≤ K * |A|` implies `|kB| ≤ K^k * |A|` for ALL `k : Nat`. -/
theorem plunnecke_ruzsa_k_B (A B : FSet G) (hA : A.card > 0) (K : Nat)
    (hK : (sumset A B).card ≤ K * A.card) (k : Nat) :
    (iterSumset k B).card ≤ K ^ k * A.card := by
  rcases plunnecke_ruzsa_iterated_subset A B hA K hK with ⟨X, hXsub, hXpos, hXk⟩
  calc (iterSumset k B).card
      ≤ (sumset X (iterSumset k B)).card := card_le_sumset_of_nonempty hXpos
    _ ≤ K ^ k * X.card := hXk k
    _ ≤ K ^ k * A.card := Nat.mul_le_mul_left (K ^ k) (card_le_card_of_subset hXsub)

/-- **Full Plünnecke–Ruzsa Inequality for Difference-Sumsets `kB - lB`**:
    `|A + B| ≤ K * |A|` implies `|kB - lB| ≤ K^(k + l) * |A|` for ALL `k, l : Nat`. -/
theorem plunnecke_ruzsa_k_B_sub_l_B (A B : FSet G) (hA : A.card > 0) (K : Nat)
    (hK : (sumset A B).card ≤ K * A.card) (k l : Nat) :
    (diffset (iterSumset k B) (iterSumset l B)).card ≤ K ^ (k + l) * A.card := by
  rcases plunnecke_ruzsa_iterated_subset A B hA K hK with ⟨X, hXsub, hXpos, hXk⟩
  have hruz := ruzsa_triangle_sumset X (iterSumset k B) (iterSumset l B)
  have hmul : (diffset (iterSumset k B) (iterSumset l B)).card * X.card ≤
              (K ^ (k + l) * X.card) * X.card := by
    calc (diffset (iterSumset k B) (iterSumset l B)).card * X.card
        = X.card * (diffset (iterSumset k B) (iterSumset l B)).card := Nat.mul_comm ..
      _ ≤ (sumset X (iterSumset k B)).card * (sumset X (iterSumset l B)).card := hruz
      _ ≤ (K ^ k * X.card) * (K ^ l * X.card) := Nat.mul_le_mul (hXk k) (hXk l)
      _ = ((K ^ k * K ^ l) * X.card) * X.card := by ac_rfl
      _ = (K ^ (k + l) * X.card) * X.card := by rw [← Nat.pow_add]
  have hleX : (diffset (iterSumset k B) (iterSumset l B)).card ≤ K ^ (k + l) * X.card :=
    Nat.le_of_mul_le_mul_right hmul hXpos
  exact Nat.le_trans hleX (Nat.mul_le_mul_left _ (card_le_card_of_subset hXsub))

end RuzsaAndPetridis

end AddComb
