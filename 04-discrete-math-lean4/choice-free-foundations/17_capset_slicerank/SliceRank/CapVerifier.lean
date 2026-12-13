-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import SliceRank.ZMod3
import SliceRank.FinSum
import SliceRank.EllenbergGijswijt

namespace SliceRank

/-- Constructive length-indexed vector over `F3` for fast kernel verification. -/
inductive Vec3 : Nat → Type
  | nil : Vec3 0
  | cons {n : Nat} : F3 → Vec3 n → Vec3 (n + 1)
  deriving DecidableEq

namespace Vec3

def toFn : {n : Nat} → Vec3 n → Fin n → F3
  | 0, .nil, i => Fin.elim0 i
  | _ + 1, .cons d _, ⟨0, _⟩ => d
  | _ + 1, .cons _ r, ⟨k + 1, hk⟩ => toFn r ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem eq_of_toFn_eq : ∀ {n : Nat} {a b : Vec3 n}, toFn a = toFn b → a = b
  | 0, .nil, .nil, _ => rfl
  | n + 1, .cons d1 r1, .cons d2 r2, h => by
    have hd : d1 = d2 := congrFun h ⟨0, Nat.zero_lt_succ n⟩
    have hr : toFn r1 = toFn r2 := funext (fun i => congrFun h i.succ)
    rw [hd, eq_of_toFn_eq hr]

/-- Fast direct third-point digit `-(a + b)` in `F_3` (avoids typeclass unfolding in kernel reduction). -/
def thirdDigit : F3 → F3 → F3
  | F3.z0, F3.z0 => F3.z0
  | F3.z0, F3.z1 => F3.z2
  | F3.z0, F3.z2 => F3.z1
  | F3.z1, F3.z0 => F3.z2
  | F3.z1, F3.z1 => F3.z1
  | F3.z1, F3.z2 => F3.z0
  | F3.z2, F3.z0 => F3.z1
  | F3.z2, F3.z1 => F3.z0
  | F3.z2, F3.z2 => F3.z2

theorem thirdDigit_eq_neg_add (a b : F3) : thirdDigit a b = -(a + b) := by
  cases a <;> cases b <;> rfl

/-- Coordinate-wise third point on a line in `F_3^n`: `third a b = -(a + b)`. -/
def third : {n : Nat} → Vec3 n → Vec3 n → Vec3 n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a ra, .cons b rb => .cons (thirdDigit a b) (third ra rb)

theorem eq_third_of_sum_zero :
    ∀ {n : Nat} {a b c : Vec3 n},
      (∀ l : Fin n, a.toFn l + b.toFn l + c.toFn l = F3.z0) →
      c = third a b
  | 0, .nil, .nil, .nil, _ => rfl
  | n + 1, .cons a0 ra, .cons b0 rb, .cons c0 rc, h => by
    have h0 : a0 + b0 + c0 = F3.z0 := h ⟨0, Nat.zero_lt_succ n⟩
    have hc0 : c0 = thirdDigit a0 b0 := by
      cases a0 <;> cases b0 <;> cases c0 <;> cases h0 <;> rfl
    have hrest : ∀ l : Fin n, ra.toFn l + rb.toFn l + rc.toFn l = F3.z0 :=
      fun l => h l.succ
    rw [hc0, eq_third_of_sum_zero hrest]
    rfl

end Vec3

/-- Depth-`n` ternary trie representing a subset of `F_3^n` with `O(n)` kernel lookup. -/
inductive TriTrie : Nat → Type
  | empty {n : Nat} : TriTrie n
  | leaf : TriTrie 0
  | node {n : Nat} : TriTrie n → TriTrie n → TriTrie n → TriTrie (n + 1)

namespace TriTrie

def contains : {n : Nat} → TriTrie n → Vec3 n → Bool
  | _, .empty, _ => false
  | 0, .leaf, .nil => true
  | _ + 1, .node c0 c1 c2, .cons d r =>
      match d with
      | F3.z0 => contains c0 r
      | F3.z1 => contains c1 r
      | F3.z2 => contains c2 r

def insert : {n : Nat} → TriTrie n → Vec3 n → TriTrie n
  | 0, _, .nil => .leaf
  | _ + 1, .empty, .cons d r =>
      match d with
      | F3.z0 => .node (insert .empty r) .empty .empty
      | F3.z1 => .node .empty (insert .empty r) .empty
      | F3.z2 => .node .empty .empty (insert .empty r)
  | _ + 1, .node c0 c1 c2, .cons d r =>
      match d with
      | F3.z0 => .node (insert c0 r) c1 c2
      | F3.z1 => .node c0 (insert c1 r) c2
      | F3.z2 => .node c0 c1 (insert c2 r)

theorem contains_empty : ∀ {n : Nat} (v : Vec3 n), contains .empty v = false := by
  intro n v; rfl

theorem contains_insert_self :
    ∀ {n : Nat} (t : TriTrie n) (v : Vec3 n), contains (insert t v) v = true
  | 0, _, .nil => rfl
  | _ + 1, .empty, .cons d r => by
    cases d <;> exact contains_insert_self .empty r
  | _ + 1, .node c0 c1 c2, .cons d r => by
    cases d
    · exact contains_insert_self c0 r
    · exact contains_insert_self c1 r
    · exact contains_insert_self c2 r

theorem contains_insert_mono :
    ∀ {n : Nat} (t : TriTrie n) (v w : Vec3 n),
      contains t w = true → contains (insert t v) w = true
  | 0, _, .nil, .nil, _ => rfl
  | _ + 1, .empty, _, _, h => by cases h
  | _ + 1, .node c0 c1 c2, .cons dv rv, .cons dw rw, h => by
    cases dv <;> cases dw
    · exact contains_insert_mono c0 rv rw h
    · exact h
    · exact h
    · exact h
    · exact contains_insert_mono c1 rv rw h
    · exact h
    · exact h
    · exact h
    · exact contains_insert_mono c2 rv rw h

theorem contains_insert_eq :
    ∀ {n : Nat} (t : TriTrie n) (v w : Vec3 n),
      contains (insert t v) w = true → w = v ∨ contains t w = true
  | 0, _, .nil, .nil, _ => Or.inl rfl
  | _ + 1, .empty, .cons dv rv, .cons dw rw, h => by
    cases dv <;> cases dw
    · rcases contains_insert_eq .empty rv rw h with rfl | hc
      · exact Or.inl rfl
      · cases hc
    · cases h
    · cases h
    · cases h
    · rcases contains_insert_eq .empty rv rw h with rfl | hc
      · exact Or.inl rfl
      · cases hc
    · cases h
    · cases h
    · cases h
    · rcases contains_insert_eq .empty rv rw h with rfl | hc
      · exact Or.inl rfl
      · cases hc
  | _ + 1, .node c0 c1 c2, .cons dv rv, .cons dw rw, h => by
    cases dv <;> cases dw
    · rcases contains_insert_eq c0 rv rw h with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr hc
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inr h
    · rcases contains_insert_eq c1 rv rw h with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr hc
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inr h
    · rcases contains_insert_eq c2 rv rw h with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr hc

end TriTrie

/-- Insert all vectors into a trie, returning `none` if any duplicate occurs. -/
def buildTrieUnique {n : Nat} : TriTrie n → List (Vec3 n) → Option (TriTrie n)
  | t, [] => some t
  | t, v :: vs =>
      if t.contains v then none
      else buildTrieUnique (t.insert v) vs

theorem buildTrieUnique_spec {n : Nat} :
    ∀ (t t' : TriTrie n) (vs : List (Vec3 n)),
      buildTrieUnique t vs = some t' →
      (∀ w, t.contains w = true → t'.contains w = true) ∧
      (∀ v, v ∈ vs → t.contains v = false ∧ t'.contains v = true) ∧
      NoDup vs
  | t, t', [], h => by
    cases h
    refine ⟨fun _ hw => hw, (fun _ hv => by cases hv), NoDup.nil⟩
  | t, t', v :: vs, h => by
    unfold buildTrieUnique at h
    cases hc : t.contains v with
    | true => rw [hc] at h; cases h
    | false =>
      rw [hc] at h
      obtain ⟨hmono, hmem, hnd⟩ := buildTrieUnique_spec (t.insert v) t' vs h
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        exact hmono w (TriTrie.contains_insert_mono t v w hw)
      · intro u hu
        cases hu with
        | head =>
          exact ⟨hc, hmono v (TriTrie.contains_insert_self t v)⟩
        | tail _ htail =>
          obtain ⟨hnot_ins, hin_t'⟩ := hmem u htail
          have hnot_t : t.contains u = false := by
            cases htu : t.contains u with
            | false => rfl
            | true =>
              have h1 := TriTrie.contains_insert_mono t v u htu
              rw [h1] at hnot_ins; cases hnot_ins
          exact ⟨hnot_t, hin_t'⟩
      · apply NoDup.cons _ hnd
        intro hv_in
        have hnot_ins := (hmem v hv_in).1
        have hself := TriTrie.contains_insert_self t v
        rw [hself] at hnot_ins; cases hnot_ins

/-- Check that no pair `(a, b)` in `vs` has `Vec3.third a b` present in trie `t`. -/
def checkRow {n : Nat} (t : TriTrie n) (a : Vec3 n) : List (Vec3 n) → Bool
  | [] => true
  | b :: rest =>
      match t.contains (Vec3.third a b) with
      | true => false
      | false => checkRow t a rest

def checkPairs {n : Nat} (t : TriTrie n) : List (Vec3 n) → Bool
  | [] => true
  | a :: rest =>
      match checkRow t a rest with
      | false => false
      | true => checkPairs t rest

theorem checkRow_sound {n : Nat} (t : TriTrie n) (a : Vec3 n) :
    ∀ {rest : List (Vec3 n)},
      checkRow t a rest = true →
      ∀ b, b ∈ rest → t.contains (Vec3.third a b) = false
  | [], _, _, hb => by cases hb
  | b0 :: bs, h, b, hb => by
    unfold checkRow at h
    cases hc : t.contains (Vec3.third a b0) with
    | true => rw [hc] at h; cases h
    | false =>
      rw [hc] at h
      cases hb with
      | head => exact hc
      | tail _ htail => exact checkRow_sound t a h b htail

theorem checkPairs_sound {n : Nat} (t : TriTrie n) :
    ∀ (vs : List (Vec3 n)),
      checkPairs t vs = true →
      ∀ (i j : Fin vs.length), i.val < j.val →
        t.contains (Vec3.third vs[i] vs[j]) = false
  | [], _, i, _, _ => Fin.elim0 i
  | a :: rest, h, ⟨0, _⟩, ⟨j + 1, hj⟩, _ => by
    unfold checkPairs at h
    cases hr : checkRow t a rest with
    | false => rw [hr] at h; cases h
    | true =>
      have hmem : rest[j]'(Nat.lt_of_succ_lt_succ hj) ∈ rest := List.getElem_mem _
      exact checkRow_sound t a hr _ hmem
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, hlt => by simp at hlt
  | _ :: _, _, ⟨_ + 1, _⟩, ⟨0, _⟩, hlt => by simp at hlt
  | a :: rest, h, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hlt => by
    unfold checkPairs at h
    cases hr : checkRow t a rest with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h
      exact checkPairs_sound t rest h
        ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hlt)

theorem nodup_inj {α : Type} :
    ∀ {xs : List α}, NoDup xs → ∀ (i j : Fin xs.length), xs[i] = xs[j] → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | x :: xs, .cons hnot _, ⟨0, _⟩, ⟨j + 1, hj⟩, heq => by
    have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
    have hx : x = xs[j]'(Nat.lt_of_succ_lt_succ hj) := heq
    exact False.elim (hnot (hx ▸ hmem))
  | x :: xs, .cons hnot _, ⟨i + 1, hi⟩, ⟨0, _⟩, heq => by
    have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
    have hx : xs[i]'(Nat.lt_of_succ_lt_succ hi) = x := heq
    exact False.elim (hnot (hx ▸ hmem))
  | _ :: xs, .cons _ hnd, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, heq => by
    have hsub := nodup_inj hnd ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ heq
    apply Fin.ext
    exact congrArg Nat.succ (congrArg Fin.val hsub)

/-- Fast `O(n * m^2)` executable cap-set verifier via depth-`n` ternary trie. -/
def checkCapTrie {n : Nat} (vs : List (Vec3 n)) : Bool :=
  match buildTrieUnique TriTrie.empty vs with
  | none => false
  | some t => checkPairs t vs

/-- **Soundness Theorem (100% choice-free):**
    If `checkCapTrie vs = true`, then `vs` defines a valid cap set `IsCapSet n vs.length`. -/
theorem isCapSet_of_checkCapTrie {n : Nat} (vs : List (Vec3 n))
    (h : checkCapTrie vs = true) :
    IsCapSet n vs.length (fun i => vs[i].toFn) := by
  unfold checkCapTrie at h
  cases hb : buildTrieUnique TriTrie.empty vs with
  | none => rw [hb] at h; cases h
  | some t =>
    rw [hb] at h
    obtain ⟨_, hmem, hnd⟩ := buildTrieUnique_spec TriTrie.empty t vs hb
    apply isCapSet_of_no_distinct_line
    · intro i j heq
      exact nodup_inj hnd i j (Vec3.eq_of_toFn_eq heq)
    · intro i j k hij _ _ hsum
      have hthird : vs[k] = Vec3.third vs[i] vs[j] := Vec3.eq_third_of_sum_zero hsum
      have hin_k : t.contains vs[k] = true := (hmem vs[k] (List.getElem_mem _)).2
      by_cases hlt : i.val < j.val
      · have hno := checkPairs_sound t vs h i j hlt
        rw [← hthird, hin_k] at hno
        cases hno
      · have hgt : j.val < i.val := by
          have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
          omega
        have hsum_comm : ∀ l : Fin n, vs[j].toFn l + vs[i].toFn l + vs[k].toFn l = F3.z0 := by
          intro l; rw [F3.add_comm (vs[j].toFn l)]; exact hsum l
        have hthird_ji : vs[k] = Vec3.third vs[j] vs[i] := Vec3.eq_third_of_sum_zero hsum_comm
        have hno := checkPairs_sound t vs h j i hgt
        rw [← hthird_ji, hin_k] at hno
        cases hno

/-- Direct soundness theorem taking a pre-materialized `TriTrie` to avoid re-evaluating
    `buildTrieUnique` during kernel reduction of `checkPairs`. -/
theorem isCapSet_of_trie_eq {n : Nat} (vs : List (Vec3 n)) (t : TriTrie n)
    (hb : buildTrieUnique TriTrie.empty vs = some t)
    (hp : checkPairs t vs = true) :
    IsCapSet n vs.length (fun i => vs[i].toFn) := by
  apply isCapSet_of_checkCapTrie
  unfold checkCapTrie
  rw [hb]
  exact hp

/-- Split `checkPairs` into a prefix of length `k` and the remaining tail for modular kernel checks. -/
def checkPairsPrefix {n : Nat} (t : TriTrie n) : Nat → List (Vec3 n) → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, a :: rest =>
      match checkRow t a rest with
      | false => false
      | true => checkPairsPrefix t k rest

theorem checkPairs_of_prefix_drop {n : Nat} (t : TriTrie n) :
    ∀ (k : Nat) (vs : List (Vec3 n)),
      checkPairsPrefix t k vs = true →
      checkPairs t (vs.drop k) = true →
      checkPairs t vs = true
  | 0, _, _, hd => hd
  | _ + 1, [], _, _ => rfl
  | k + 1, a :: rest, hp, hd => by
    unfold checkPairsPrefix at hp
    cases hr : checkRow t a rest with
    | false => rw [hr] at hp; cases hp
    | true =>
      rw [hr] at hp
      unfold checkPairs
      rw [hr]
      exact checkPairs_of_prefix_drop t k rest hp hd

end SliceRank
