-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  ExtremalSetTheory/LymSperner.lean
  Pillar 1: Universal LYM Inequality (Lubell 1966 / Yamamoto 1954 / Meshalkin 1963)
  Pillar 2: Universal Sperner's Theorem (1928) + Exact Sharpness Witness
  100% Choice-free Init-only pure-Nat proofs for all n : Nat.
-/

import ExtremalSetTheory.Permutations

namespace ExtremalSetTheory

/-- An antichain in B_n: no two distinct members are comparable by subset inclusion. -/
def IsAntichain (n : Nat) (F : List Nat) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, subsetOf n A B → A = B

/-- Pure-Nat LYM weight sum: sum_{A in F} |A|! * (n - |A|)!. -/
def lymSum (n : Nat) (F : List Nat) : Nat :=
  listSum F (fun A => fact (card n A) * fact (n - card n A))

/-- Double-counting identity: lymSum equals the sum over all n! maximal chains
    of the number of family members lying on each chain. -/
theorem lymSum_eq_chain_count_sum (n : Nat) (F : List Nat) :
    lymSum n F = listSum (perms (List.range n)) (fun π => F.countP (fun A => onChain n A π)) := by
  unfold lymSum
  calc
    listSum F (fun A => fact (card n A) * fact (n - card n A))
        = listSum F (fun A => (perms (List.range n)).countP (onChain n A)) := by
          apply listSum_congr
          intro A _
          exact (count_perms_onChain n A).symm
    _ = listSum F (fun A => listSum (perms (List.range n)) (fun π => if onChain n A π then 1 else 0)) := by
          apply listSum_congr
          intro A _
          exact (listSum_indicator (perms (List.range n)) (onChain n A)).symm
    _ = listSum (perms (List.range n)) (fun π => listSum F (fun A => if onChain n A π then 1 else 0)) :=
          listSum_swap F (perms (List.range n)) (fun A π => if onChain n A π then 1 else 0)
    _ = listSum (perms (List.range n)) (fun π => F.countP (fun A => onChain n A π)) := by
          apply listSum_congr
          intro π _
          exact listSum_indicator F (fun A => onChain n A π)

/-- A Nodup list in which any two elements are equal has length at most 1. -/
theorem length_le_one_of_nodup_all_eq {α : Type} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a = b) → l.length ≤ 1
  | [], _, _ => Nat.zero_le 1
  | [_], _, _ => Nat.le_refl 1
  | a :: b :: t, hnd, heq => by
    have ⟨ha, _⟩ := List.nodup_cons.mp hnd
    have hab : a = b := heq a (List.mem_cons_self ..) b (List.mem_cons_of_mem a (List.mem_cons_self ..))
    exact absurd (hab ▸ List.mem_cons_self ..) ha

/-- Every maximal chain meets an antichain in at most one set. -/
theorem antichain_chain_count_le_one {n : Nat} {F : List Nat} {π : List Nat}
    (hnd : F.Nodup) (hanti : IsAntichain n F) (hπ : π ∈ perms (List.range n)) :
    F.countP (fun A => onChain n A π) ≤ 1 := by
  rw [List.countP_eq_length_filter]
  apply length_le_one_of_nodup_all_eq (hnd.filter _)
  intro A hA B hB
  have ⟨hAF, hAon⟩ := List.mem_filter.mp hA
  have ⟨hBF, hBon⟩ := List.mem_filter.mp hB
  rcases onChain_comparable hπ hAon hBon with hAB | hBA
  · exact hanti A hAF B hBF hAB
  · exact (hanti B hBF A hAF hBA).symm

/-- PILLAR 1 — Universal LYM Inequality (Lubell 1966 / Yamamoto 1954 / Meshalkin 1963):
    For every n : Nat and every antichain F in B_n,
      sum_{A in F} |A|! * (n - |A|)! <= n!
    (the exact denominator-cleared form of sum_{A in F} 1 / C(n, |A|) <= 1). -/
theorem lym_inequality_all_n (n : Nat) (F : List Nat)
    (hnd : F.Nodup) (hanti : IsAntichain n F) :
    lymSum n F ≤ fact n := by
  rw [lymSum_eq_chain_count_sum]
  calc
    listSum (perms (List.range n)) (fun π => F.countP (fun A => onChain n A π))
        ≤ listSum (perms (List.range n)) (fun _ => 1) := by
          apply listSum_le_listSum
          intro π hπ
          exact antichain_chain_count_le_one hnd hanti hπ
    _ = (perms (List.range n)).length * 1 := listSum_const _ 1
    _ = fact n := by rw [perms_range_length, Nat.mul_one]

/-- PILLAR 2 — Universal Sperner's Theorem (1928):
    For every n : Nat and every antichain F in B_n, |F| <= C(n, floor(n/2)). -/
theorem sperner_theorem_all_n (n : Nat) (F : List Nat)
    (hnd : F.Nodup) (hanti : IsAntichain n F) :
    F.length ≤ choose n (n / 2) := by
  have hlym := lym_inequality_all_n n F hnd hanti
  have hlow : F.length * (fact (n / 2) * fact (n - n / 2)) ≤ lymSum n F := by
    rw [← listSum_const]
    unfold lymSum
    apply listSum_le_listSum
    intro A _
    exact middle_fact_le (card_le_n n A)
  have hmul : F.length * (fact (n / 2) * fact (n - n / 2)) ≤
              choose n (n / 2) * (fact (n / 2) * fact (n - n / 2)) := by
    calc
      F.length * (fact (n / 2) * fact (n - n / 2))
          ≤ lymSum n F := hlow
      _ ≤ fact n := hlym
      _ = choose n (n / 2) * (fact (n / 2) * fact (n - n / 2)) :=
            (choose_mul_fact n (n / 2) (Nat.div_le_self n 2)).symm
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (fact_pos _) (fact_pos _))

/-- Every uniform k-layer of B_n is an antichain. -/
theorem layer_isAntichain (n k : Nat) : IsAntichain n (layer n k) := by
  intro A hA B hB hAB
  have ⟨hAlt, hAc⟩ := mem_layer.mp hA
  have ⟨hBlt, hBc⟩ := mem_layer.mp hB
  exact eq_of_subsetOf_of_card_eq hAlt hBlt hAB (hAc.trans hBc.symm)

/-- Exact LYM equality on every uniform layer k <= n: lymSum n (layer n k) = n!. -/
theorem lym_equality_on_layer {n k : Nat} (hk : k ≤ n) :
    lymSum n (layer n k) = fact n := by
  unfold lymSum
  have hcongr : listSum (layer n k) (fun A => fact (card n A) * fact (n - card n A)) =
      listSum (layer n k) (fun _ => fact k * fact (n - k)) := by
    apply listSum_congr
    intro A hA
    rw [(mem_layer.mp hA).2]
  rw [hcongr, listSum_const, layer_length, choose_mul_fact n k hk]

/-- Exact Sharpness Witness for Sperner's Theorem:
    The middle layer layer n (n/2) is a Nodup antichain of subsets of [n]
    achieving exact cardinality C(n, floor(n/2)). -/
theorem sperner_sharp_witness (n : Nat) :
    (layer n (n / 2)).Nodup ∧
    (∀ A ∈ layer n (n / 2), A < 2 ^ n) ∧
    IsAntichain n (layer n (n / 2)) ∧
    (layer n (n / 2)).length = choose n (n / 2) :=
  ⟨layer_nodup n (n / 2),
   fun _ hA => (mem_layer.mp hA).1,
   layer_isAntichain n (n / 2),
   layer_length n (n / 2)⟩

end ExtremalSetTheory
