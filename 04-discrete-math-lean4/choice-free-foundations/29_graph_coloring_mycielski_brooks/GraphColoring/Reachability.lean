-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-
  Constructive walks, cycle-shortening to simple paths, bounded boolean
  reachability stabilization at `n` steps, and BFS distance layers on `Fin n`.
  Pure Init-only constructive Lean 4; no external libraries or choice axioms.
-/
import GraphColoring.Graph

namespace GraphColoring

/-- A constructive directed walk in relation `rel` from `u` to `v` of edge-length `len`. -/
inductive Walk {n : Nat} (rel : Fin n → Fin n → Bool) : Fin n → Fin n → Nat → Type where
  | nil (u : Fin n) : Walk rel u u 0
  | cons {u v w : Fin n} {len : Nat} (h : rel u v = true) (rest : Walk rel v w len) :
      Walk rel u w (len + 1)

namespace Walk

variable {n : Nat} {rel : Fin n → Fin n → Bool}

/-- Concatenate two walks. -/
def append {u v w : Fin n} {l1 l2 : Nat} :
    Walk rel u v l1 → Walk rel v w l2 → Walk rel u w (l1 + l2)
  | .nil _, q => by simpa using q
  | .cons h rest, q => by
    have r := append rest q
    simpa [Nat.succ_add] using Walk.cons h r

/-- Convert a walk to its list of visited vertices (length `len + 1`). -/
def toList {u v : Fin n} {len : Nat} : Walk rel u v len → List (Fin n)
  | .nil x => [x]
  | .cons _ rest => u :: rest.toList

theorem length_toList {u v : Fin n} {len : Nat} (w : Walk rel u v len) :
    w.toList.length = len + 1 := by
  induction w with
  | nil _ => rfl
  | cons _ _ ih => simp [toList, ih]

theorem head_mem_toList {u v : Fin n} {len : Nat} (w : Walk rel u v len) :
    u ∈ w.toList := by
  cases w with
  | nil _ => exact List.Mem.head _
  | cons _ _ => exact List.Mem.head _

theorem end_mem_toList {u v : Fin n} {len : Nat} (w : Walk rel u v len) :
    v ∈ w.toList := by
  induction w with
  | nil _ => exact List.Mem.head _
  | cons _ _ ih => exact List.Mem.tail _ ih

/-- Reverse a walk when `rel` is symmetric. -/
def reverse (hsym : ∀ a b, rel a b = rel b a) {u v : Fin n} {len : Nat} :
    Walk rel u v len → Walk rel v u len
  | .nil x => .nil x
  | .cons h rest =>
    have h' : rel _ _ = true := by rw [hsym]; exact h
    (rest.reverse hsym).append (.cons h' (.nil _))

/-- Map a walk along a relation implication. -/
def mapRel {rel2 : Fin n → Fin n → Bool}
    (himp : ∀ a b, rel a b = true → rel2 a b = true)
    {u v : Fin n} {len : Nat} : Walk rel u v len → Walk rel2 u v len
  | .nil x => .nil x
  | .cons h rest => .cons (himp _ _ h) (rest.mapRel himp)

/-- Given a duplicate-free walk `w` from `u` to `v` and `x ∈ w.toList`, constructively split
    out the duplicate-free suffix walk starting at `x` to `v` of length `≤ len`. -/
def suffixFromNodup {u v : Fin n} {len : Nat} (w : Walk rel u v len) (x : Fin n)
    (hx : x ∈ w.toList) (hnd : w.toList.Nodup) :
    Σ l' : Nat, { p : Walk rel x v l' // p.toList.Nodup ∧ l' ≤ len } :=
  match w with
  | .nil y => by
    have hxy : x = y := by simpa [toList] using hx
    subst hxy
    exact ⟨0, ⟨.nil x, by simp [toList], Nat.le_refl 0⟩⟩
  | .cons h rest =>
    if hux : x = u then by
      subst hux
      exact ⟨_, ⟨Walk.cons h rest, hnd, Nat.le_refl _⟩⟩
    else
      have hpair := List.nodup_cons.mp hnd
      have hx' : x ∈ rest.toList := by
        cases hx with
        | head => exact False.elim (hux rfl)
        | tail _ hmem => exact hmem
      let ⟨l', ⟨p, hnd', hle⟩⟩ := rest.suffixFromNodup x hx' hpair.2
      ⟨l', ⟨p, hnd', Nat.le_succ_of_le hle⟩⟩

/-- Constructively shorten any walk to a simple (duplicate-free) walk of length `≤ len`. -/
def shortenSimple {u v : Fin n} : ∀ {len : Nat}, Walk rel u v len →
    Σ l' : Nat, { p : Walk rel u v l' // p.toList.Nodup ∧ l' ≤ len }
  | 0, .nil x => ⟨0, ⟨.nil x, by simp [toList], Nat.le_refl 0⟩⟩
  | _ + 1, .cons h rest =>
    let ⟨l1, ⟨p1, hnd1, hle1⟩⟩ := shortenSimple rest
    if hmem : u ∈ p1.toList then
      let ⟨l2, ⟨p2, hnd2, hle2⟩⟩ := p1.suffixFromNodup u hmem hnd1
      ⟨l2, ⟨p2, hnd2, Nat.le_trans hle2 (Nat.le_succ_of_le hle1)⟩⟩
    else
      ⟨l1 + 1, ⟨.cons h p1, List.nodup_cons.mpr ⟨hmem, hnd1⟩, Nat.succ_le_succ hle1⟩⟩

/-- Any simple (duplicate-free) walk on `Fin n` has edge-length `< n`. -/
theorem length_lt_of_nodup {u v : Fin n} {len : Nat} (w : Walk rel u v len)
    (hnd : w.toList.Nodup) : len < n := by
  have hle : w.toList.length ≤ (List.finRange n).length :=
    nodup_length_le_of_subset hnd (fun x _ => List.mem_finRange x)
  rw [w.length_toList, List.length_finRange] at hle
  omega

/-- Every walk between `u` and `v` can be shortened to one of length `< n`. -/
theorem exists_short_walk {u v : Fin n} {len : Nat} (w : Walk rel u v len) :
    ∃ l' < n, Nonempty (Walk rel u v l') := by
  let ⟨l', ⟨p, hnd, _⟩⟩ := w.shortenSimple
  exact ⟨l', p.length_lt_of_nodup hnd, ⟨p⟩⟩

end Walk

/-! ### Bounded Boolean Reachability and BFS Distance -/

/-- `reachStep rel k s v = true` iff `v` is reachable from `s` in `≤ k` steps of `rel`. -/
def reachStep {n : Nat} (rel : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Bool
  | 0, s, v => decide (s = v)
  | k + 1, s, v =>
    reachStep rel k s v ||
      (List.finRange n).any (fun u => reachStep rel k s u && rel u v)

/-- `reach rel s v` checks reachability in `n` steps (complete for all walks on `Fin n`). -/
def reach {n : Nat} (rel : Fin n → Fin n → Bool) (s v : Fin n) : Bool :=
  reachStep rel n s v

theorem reachStep_mono {n : Nat} {rel : Fin n → Fin n → Bool} {k : Nat} {s v : Fin n}
    (h : reachStep rel k s v = true) : reachStep rel (k + 1) s v = true := by
  simp [reachStep, h]

theorem reachStep_mono_le {n : Nat} {rel : Fin n → Fin n → Bool} {k1 k2 : Nat} {s v : Fin n}
    (hle : k1 ≤ k2) (h : reachStep rel k1 s v = true) : reachStep rel k2 s v = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact reachStep_mono ih

theorem reachStep_refl {n : Nat} (rel : Fin n → Fin n → Bool) (k : Nat) (s : Fin n) :
    reachStep rel k s s = true :=
  reachStep_mono_le (Nat.zero_le k) (by simp [reachStep])

theorem reachStep_step {n : Nat} {rel : Fin n → Fin n → Bool} {k : Nat} {s u v : Fin n}
    (hu : reachStep rel k s u = true) (huv : rel u v = true) :
    reachStep rel (k + 1) s v = true := by
  simp only [reachStep, Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  exact ⟨u, List.mem_finRange u, by simp [hu, huv]⟩

/-- Constructive walk extraction from `reachStep rel k s v = true`. -/
def extractWalk {n : Nat} (rel : Fin n → Fin n → Bool) :
    ∀ (k : Nat) (s v : Fin n), reachStep rel k s v = true →
      Σ l : Nat, { _w : Walk rel s v l // l ≤ k }
  | 0, s, v, h =>
    have hsv : s = v := by simpa [reachStep] using h
    ⟨0, ⟨hsv ▸ Walk.nil s, Nat.le_refl 0⟩⟩
  | k + 1, s, v, h =>
    if hk : reachStep rel k s v = true then
      let ⟨l, ⟨w, hle⟩⟩ := extractWalk rel k s v hk
      ⟨l, ⟨w, Nat.le_succ_of_le hle⟩⟩
    else
      match hpred : (List.finRange n).find? (fun u => reachStep rel k s u && rel u v) with
      | some u =>
        have hcond : (reachStep rel k s u && rel u v) = true :=
          @List.find?_some _ (fun x => reachStep rel k s x && rel x v) _ _ hpred
        have hsu : reachStep rel k s u = true := (Bool.and_eq_true _ _).mp hcond |>.1
        have huv : rel u v = true := (Bool.and_eq_true _ _).mp hcond |>.2
        let ⟨l, ⟨w, hle⟩⟩ := extractWalk rel k s u hsu
        ⟨l + 1, ⟨w.append (Walk.cons huv (Walk.nil v)), Nat.succ_le_succ hle⟩⟩
      | none =>
        False.elim (by
          have h' : (List.finRange n).any (fun u => reachStep rel k s u && rel u v) = true := by
            simp only [reachStep, Bool.or_eq_true] at h
            cases h with
            | inl h1 => exact False.elim (hk h1)
            | inr h2 => exact h2
          rw [List.any_eq_true] at h'
          obtain ⟨u, hmem, hcond⟩ := h'
          have hfalse := List.find?_eq_none.mp hpred u hmem
          rw [hcond] at hfalse
          exact hfalse rfl)

/-- Completeness of `reachStep`: any walk of length `l ≤ k` implies `reachStep rel k s v = true`. -/
theorem reachStep_of_walk {n : Nat} {rel : Fin n → Fin n → Bool} {s v : Fin n} {l : Nat}
    (w : Walk rel s v l) : reachStep rel l s v = true := by
  -- Prove by induction on l using walk reversal / appending from the front:
  -- Actually prove: ∀ t k, reachStep rel k t s = true → reachStep rel (k + l) t v = true
  suffices h : ∀ (t : Fin n) (k : Nat), reachStep rel k t s = true →
      reachStep rel (k + l) t v = true by
    have := h s 0 (by simp [reachStep])
    simpa using this
  induction w with
  | nil x =>
    intro t k hk
    simpa using hk
  | @cons a b c m hab rest ih =>
    intro t k hk
    have hstep : reachStep rel (k + 1) t b = true := reachStep_step hk hab
    have := ih t (k + 1) hstep
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using this

theorem reach_of_walk {n : Nat} {rel : Fin n → Fin n → Bool} {s v : Fin n} {l : Nat}
    (w : Walk rel s v l) : reach rel s v = true := by
  obtain ⟨l', hlt, ⟨w'⟩⟩ := w.exists_short_walk
  exact reachStep_mono_le (Nat.le_of_lt hlt) (reachStep_of_walk w')

theorem reach_iff_walk {n : Nat} {rel : Fin n → Fin n → Bool} {s v : Fin n} :
    reach rel s v = true ↔ ∃ l : Nat, Nonempty (Walk rel s v l) := by
  constructor
  · intro h
    let ⟨l, ⟨w, _⟩⟩ := extractWalk rel n s v h
    exact ⟨l, ⟨w⟩⟩
  · rintro ⟨l, ⟨w⟩⟩
    exact reach_of_walk w

theorem reach_refl {n : Nat} (rel : Fin n → Fin n → Bool) (s : Fin n) :
    reach rel s s = true :=
  reachStep_refl rel n s

theorem reach_step {n : Nat} {rel : Fin n → Fin n → Bool} {s u v : Fin n}
    (hsu : reach rel s u = true) (huv : rel u v = true) :
    reach rel s v = true := by
  let ⟨l, ⟨w, _⟩⟩ := extractWalk rel n s u hsu
  exact reach_of_walk (w.append (Walk.cons huv (Walk.nil v)))

theorem reach_trans {n : Nat} {rel : Fin n → Fin n → Bool} {s u v : Fin n}
    (hsu : reach rel s u = true) (huv : reach rel u v = true) :
    reach rel s v = true := by
  let ⟨_, ⟨w1, _⟩⟩ := extractWalk rel n s u hsu
  let ⟨_, ⟨w2, _⟩⟩ := extractWalk rel n u v huv
  exact reach_of_walk (w1.append w2)

theorem reach_symm {n : Nat} {rel : Fin n → Fin n → Bool}
    (hsym : ∀ a b, rel a b = rel b a) {s v : Fin n}
    (h : reach rel s v = true) : reach rel v s = true := by
  let ⟨_, ⟨w, _⟩⟩ := extractWalk rel n s v h
  exact reach_of_walk (w.reverse hsym)

theorem reach_mono_rel {n : Nat} {rel1 rel2 : Fin n → Fin n → Bool}
    (himp : ∀ a b, rel1 a b = true → rel2 a b = true) {s v : Fin n}
    (h : reach rel1 s v = true) : reach rel2 s v = true := by
  let ⟨_, ⟨w, _⟩⟩ := extractWalk rel1 n s v h
  exact reach_of_walk (w.mapRel himp)

/-! ### Exact Constructive BFS Distance -/

/-- Find the smallest `k ≤ limit` with `reachStep rel k s v = true`. -/
def findMinDistAux {n : Nat} (rel : Fin n → Fin n → Bool) (s v : Fin n) :
    Nat → Nat → Option Nat
  | 0, k => if reachStep rel k s v then some k else none
  | fuel + 1, k => if reachStep rel k s v then some k else findMinDistAux rel s v fuel (k + 1)

/-- BFS distance from `s` to `v` (bounded by `n`). -/
def bfsDist {n : Nat} (rel : Fin n → Fin n → Bool) (s v : Fin n) : Option Nat :=
  findMinDistAux rel s v n 0

theorem findMinDistAux_spec {n : Nat} {rel : Fin n → Fin n → Bool} {s v : Fin n} :
    ∀ (fuel k d : Nat), findMinDistAux rel s v fuel k = some d →
      k ≤ d ∧ d ≤ k + fuel ∧ reachStep rel d s v = true ∧
      ∀ j, k ≤ j → j < d → reachStep rel j s v = false
  | 0, k, d, h => by
    simp only [findMinDistAux] at h
    split at h
    · rename_i hr
      injection h with hkd
      subst hkd
      refine ⟨Nat.le_refl _, Nat.le_refl _, hr, ?_⟩
      intro j h1 h2; omega
    · cases h
  | fuel + 1, k, d, h => by
    simp only [findMinDistAux] at h
    split at h
    · rename_i hr
      injection h with hkd
      subst hkd
      refine ⟨Nat.le_refl _, by omega, hr, ?_⟩
      intro j h1 h2; omega
    · rename_i hnr
      have hfalse : reachStep rel k s v = false := Bool.eq_false_iff.mpr hnr
      obtain ⟨h1, h2, hr, hmin⟩ := findMinDistAux_spec fuel (k + 1) d h
      refine ⟨by omega, by omega, hr, ?_⟩
      intro j hkj hjd
      by_cases hjk : j = k
      · subst hjk; exact hfalse
      · exact hmin j (by omega) hjd

theorem findMinDistAux_none {n : Nat} {rel : Fin n → Fin n → Bool} {s v : Fin n} :
    ∀ (fuel k : Nat), findMinDistAux rel s v fuel k = none →
      reachStep rel (k + fuel) s v = false
  | 0, k, h => by
    simp only [findMinDistAux] at h
    split at h
    · cases h
    · rename_i hnr; exact Bool.eq_false_iff.mpr hnr
  | fuel + 1, k, h => by
    simp only [findMinDistAux] at h
    split at h
    · cases h
    · have ih := findMinDistAux_none fuel (k + 1) h
      simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using ih

theorem bfsDist_some_of_reach {n : Nat} {rel : Fin n → Fin n → Bool} {s v : Fin n}
    (hr : reach rel s v = true) :
    ∃ d, bfsDist rel s v = some d ∧ d ≤ n ∧ reachStep rel d s v = true ∧
      ∀ j < d, reachStep rel j s v = false := by
  cases h : bfsDist rel s v with
  | none =>
    have hf := findMinDistAux_none n 0 h
    simp only [Nat.zero_add] at hf
    unfold reach at hr
    rw [hf] at hr
    exact False.elim (Bool.false_ne_true hr)
  | some d =>
    obtain ⟨_, hle, hrd, hmin⟩ := findMinDistAux_spec n 0 d h
    exact ⟨d, rfl, by simpa using hle, hrd, fun j hj => hmin j (Nat.zero_le j) hj⟩

theorem bfsDist_eq_zero_iff {n : Nat} {rel : Fin n → Fin n → Bool} {s v : Fin n} :
    bfsDist rel s v = some 0 ↔ s = v := by
  constructor
  · intro h
    obtain ⟨_, _, hr, _⟩ := findMinDistAux_spec n 0 0 h
    simpa [reachStep] using hr
  · intro hsv
    subst hsv
    cases n with
    | zero => simp [bfsDist, findMinDistAux, reachStep]
    | succ m => simp [bfsDist, findMinDistAux, reachStep]

/-- Every reachable vertex `v ≠ s` has a predecessor `u` at strictly smaller BFS distance. -/
theorem bfsDist_pred_exists {n : Nat} {rel : Fin n → Fin n → Bool} {s v : Fin n} {d : Nat}
    (hd : bfsDist rel s v = some d) (hpos : 0 < d) :
    ∃ u : Fin n, rel u v = true ∧ ∃ du, bfsDist rel s u = some du ∧ du < d := by
  obtain ⟨_, hdn, hrd, hmin⟩ := findMinDistAux_spec n 0 d hd
  have hprev : reachStep rel (d - 1) s v = false := hmin (d - 1) (Nat.zero_le _) (by omega)
  have hd_eq : d = (d - 1) + 1 := by omega
  rw [hd_eq] at hrd
  simp only [reachStep, hprev, Bool.false_or, List.any_eq_true] at hrd
  obtain ⟨u, _, hcond⟩ := hrd
  have hsu : reachStep rel (d - 1) s u = true := (Bool.and_eq_true _ _).mp hcond |>.1
  have huv : rel u v = true := (Bool.and_eq_true _ _).mp hcond |>.2
  have hreach_u : reach rel s u = true :=
    reachStep_mono_le (by omega) hsu
  obtain ⟨du, hdu_eq, _, _, hmin_u⟩ := bfsDist_some_of_reach hreach_u
  have hdu_le : du ≤ d - 1 := by
    by_cases hlt : d - 1 < du
    · have hf := hmin_u (d - 1) hlt
      rw [hf] at hsu
      exact False.elim (Bool.false_ne_true hsu)
    · omega
  exact ⟨u, huv, du, hdu_eq, by omega⟩

/-- Numeric BFS distance (defaults to `n + 1` if unreachable). -/
def bfsDistNat {n : Nat} (rel : Fin n → Fin n → Bool) (s v : Fin n) : Nat :=
  match bfsDist rel s v with
  | some d => d
  | none => n + 1

theorem bfsDistNat_lt_of_reach_ne {n : Nat} {rel : Fin n → Fin n → Bool} {s v : Fin n}
    (hr : reach rel s v = true) (hne : v ≠ s) :
    ∃ u : Fin n, rel u v = true ∧ bfsDistNat rel s u < bfsDistNat rel s v := by
  obtain ⟨d, hd, _, _, _⟩ := bfsDist_some_of_reach hr
  have hpos : 0 < d := by
    by_cases h0 : d = 0
    · subst h0
      have hsv := bfsDist_eq_zero_iff.mp hd
      exact False.elim (hne hsv.symm)
    · omega
  obtain ⟨u, huv, du, hdu, hlt⟩ := bfsDist_pred_exists hd hpos
  exact ⟨u, huv, by simp [bfsDistNat, hd, hdu, hlt]⟩

theorem bfsDistNat_root {n : Nat} (rel : Fin n → Fin n → Bool) (s : Fin n) :
    bfsDistNat rel s s = 0 := by
  have h0 : bfsDist rel s s = some 0 := bfsDist_eq_zero_iff.mpr rfl
  simp [bfsDistNat, h0]

end GraphColoring
