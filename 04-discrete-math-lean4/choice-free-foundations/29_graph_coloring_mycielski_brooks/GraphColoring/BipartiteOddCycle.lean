-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-
  Pillar 5: Universal Bipartite Characterization & Constructive Odd-Cycle Dichotomy
  for ALL finite graphs via the bipartite double cover `G × K_2` and strong-induction
  odd-closed-walk to simple-odd-cycle extraction.
  Pure Init-only constructive Lean 4; no external libraries or choice axioms.
-/
import GraphColoring.Reachability

namespace GraphColoring

/-- A simple odd cycle of length `l` starting at `s`: `l ≥ 3`, `l` odd, and a closed
    walk `w : Walk G.adj s s l` whose `l` cycle vertices (`w.toList.dropLast`) are distinct. -/
def IsOddCycle {n : Nat} (G : SimpleGraph n) (s : Fin n) (l : Nat) : Prop :=
  3 ≤ l ∧ l % 2 = 1 ∧ ∃ w : Walk G.adj s s l, w.toList.dropLast.Nodup

/-! ### Constructive Odd-Closed-Walk to Simple Odd Cycle Extraction -/

theorem toList_dropLast_cons {n : Nat} {rel : Fin n → Fin n → Bool}
    {a b c : Fin n} {m : Nat} (h : rel a b = true) (rest : Walk rel b c m) :
    (Walk.cons h rest).toList.dropLast = a :: rest.toList.dropLast := by
  cases rest with
  | nil _ => rfl
  | cons _ _ => rfl

/-- Split a walk `w : Walk rel a b l` at an element `x ∈ w.toList.dropLast` into
    `p1 : Walk rel a x l1` and `p2 : Walk rel x b l2` with `0 < l2` and `l1 + l2 = l`. -/
def splitAtDropLast {n : Nat} {rel : Fin n → Fin n → Bool} :
    ∀ {a b : Fin n} {l : Nat} (w : Walk rel a b l) (x : Fin n),
      x ∈ w.toList.dropLast →
      Σ l1 l2 : Nat, { _p : Walk rel a x l1 × Walk rel x b l2 // 0 < l2 ∧ l1 + l2 = l }
  | _, _, 0, .nil _, _, hx => by simp [Walk.toList] at hx
  | a, b, m + 1, .cons h rest, x, hx =>
    if hxa : x = a then by
      subst hxa
      exact ⟨0, m + 1, ⟨(.nil x, .cons h rest), Nat.succ_pos m, Nat.zero_add _⟩⟩
    else
      have hx' : x ∈ rest.toList.dropLast := by
        rw [toList_dropLast_cons] at hx
        cases hx with
        | head => exact False.elim (hxa rfl)
        | tail _ hmem => exact hmem
      let ⟨l1, l2, ⟨⟨p1, p2⟩, hpos, hsum⟩⟩ := splitAtDropLast rest x hx'
      ⟨l1 + 1, l2, ⟨(.cons h p1, p2), hpos, by omega⟩⟩

/-- If `w.toList.dropLast` is NOT duplicate-free, constructively decompose `w` into
    `p1 : a ⇝ x`, a positive-length closed loop `loop : x ⇝ x` of length `< l`,
    and `p3 : x ⇝ b`, with `l1 + l2 + l3 = l`. -/
def findDupSplit {n : Nat} {rel : Fin n → Fin n → Bool} :
    ∀ {a b : Fin n} {l : Nat} (w : Walk rel a b l),
      ¬ w.toList.dropLast.Nodup →
      Σ (x : Fin n) (l1 l2 l3 : Nat),
        { _t : Walk rel a x l1 × Walk rel x x l2 × Walk rel x b l3 //
          0 < l2 ∧ l2 < l ∧ l1 + l2 + l3 = l }
  | _, _, 0, .nil _, hnot => False.elim (hnot (by simp [Walk.toList]))
  | a, b, m + 1, .cons h rest, hnot =>
    if hmem : a ∈ rest.toList.dropLast then
      let ⟨k1, k2, ⟨⟨q1, q2⟩, hk2pos, hsum⟩⟩ := splitAtDropLast rest a hmem
      ⟨a, 0, k1 + 1, k2, ⟨(.nil a, .cons h q1, q2),
        Nat.succ_pos k1, by omega, by omega⟩⟩
    else
      have hnot_rest : ¬ rest.toList.dropLast.Nodup := by
        intro hnd
        apply hnot
        rw [toList_dropLast_cons, List.nodup_cons]
        exact ⟨hmem, hnd⟩
      let ⟨x, l1, l2, l3, ⟨⟨p1, loop, p3⟩, hpos, hlt, hsum⟩⟩ := findDupSplit rest hnot_rest
      ⟨x, l1 + 1, l2, l3, ⟨(.cons h p1, loop, p3), hpos, by omega, by omega⟩⟩

/-- Constructive strong-induction extraction of a simple odd cycle from any odd closed walk. -/
def extractOddCycleFuel {n : Nat} (G : SimpleGraph n) :
    ∀ (fuel l : Nat) (s : Fin n), l ≤ fuel → l % 2 = 1 → Walk G.adj s s l →
      Σ (x : Fin n) (l' : Nat), { _w : Walk G.adj x x l' // 3 ≤ l' ∧ l' % 2 = 1 ∧ _w.toList.dropLast.Nodup }
  | 0, l, _, hle, hodd, _ => False.elim (by omega)
  | fuel + 1, l, s, hle, hodd, w =>
    if hnd : w.toList.dropLast.Nodup then
      have hl3 : 3 ≤ l := by
        cases l with
        | zero => omega
        | succ m =>
          cases m with
          | zero =>
            cases w with
            | cons h rest =>
              cases rest with
              | nil _ =>
                rw [G.loopless] at h
                exact False.elim (Bool.false_ne_true h)
          | succ m2 => omega
      ⟨s, l, ⟨w, hl3, hodd, hnd⟩⟩
    else
      let ⟨x, l1, l2, l3, ⟨⟨p1, loop, p3⟩, hl2pos, hl2lt, hsum⟩⟩ := findDupSplit w hnd
      if hl2odd : l2 % 2 = 1 then
        extractOddCycleFuel G fuel l2 x (by omega) hl2odd loop
      else
        have hrem_odd : (l1 + l3) % 2 = 1 := by omega
        extractOddCycleFuel G fuel (l1 + l3) s (by omega) hrem_odd (p1.append p3)

/-- Any odd closed walk in `G` yields a constructive simple odd cycle. -/
theorem odd_cycle_of_odd_closed_walk {n : Nat} {G : SimpleGraph n} {s : Fin n} {l : Nat}
    (hodd : l % 2 = 1) (w : Walk G.adj s s l) :
    ∃ x l', IsOddCycle G x l' := by
  let ⟨x, l', ⟨cyc, hl3, hodd', hnd'⟩⟩ := extractOddCycleFuel G l l s (Nat.le_refl l) hodd w
  exact ⟨x, l', hl3, hodd', cyc, hnd'⟩

/-! ### Bipartite Double Cover `G × K_2` -/

/-- Even copy `(v, 0)` of vertex `v` in `Fin (2 * n)`. -/
def evenV {n : Nat} (v : Fin n) : Fin (2 * n) := ⟨v.val, by omega⟩

/-- Odd copy `(v, 1)` of vertex `v` in `Fin (2 * n)`. -/
def oddV {n : Nat} (v : Fin n) : Fin (2 * n) := ⟨n + v.val, by omega⟩

/-- Project a vertex of the double cover back to `Fin n`. -/
def projV {n : Nat} (x : Fin (2 * n)) : Fin n :=
  if h : x.val < n then ⟨x.val, h⟩ else ⟨x.val - n, by omega⟩

/-- Parity bit (`false` for even half `< n`, `true` for odd half `≥ n`). -/
def halfBit {n : Nat} (x : Fin (2 * n)) : Bool :=
  decide (n ≤ x.val)

/-- Edge relation of the bipartite double cover `G × K_2` on `Fin (2 * n)`. -/
def doubleAdj {n : Nat} (G : SimpleGraph n) (x y : Fin (2 * n)) : Bool :=
  (halfBit x != halfBit y) && G.adj (projV x) (projV y)

theorem doubleAdj_symm {n : Nat} (G : SimpleGraph n) (x y : Fin (2 * n)) :
    doubleAdj G x y = doubleAdj G y x := by
  unfold doubleAdj
  rw [G.symm (projV x) (projV y)]
  cases halfBit x <;> cases halfBit y <;> rfl

theorem projV_evenV {n : Nat} (v : Fin n) : projV (evenV v) = v := by
  unfold projV evenV
  simp [v.isLt]

theorem projV_oddV {n : Nat} (v : Fin n) : projV (oddV v) = v := by
  unfold projV oddV
  have h : ¬ (n + v.val < n) := by omega
  simp only [h, dite_false]
  apply Fin.ext
  dsimp
  omega

theorem halfBit_evenV {n : Nat} (v : Fin n) : halfBit (evenV v) = false := by
  unfold halfBit evenV
  have h : ¬ (n ≤ v.val) := by omega
  simp [h]

theorem halfBit_oddV {n : Nat} (v : Fin n) : halfBit (oddV v) = true := by
  unfold halfBit oddV
  have h : n ≤ n + v.val := by omega
  simp [h]

theorem doubleAdj_even_odd {n : Nat} (G : SimpleGraph n) {u v : Fin n}
    (huv : G.adj u v = true) : doubleAdj G (evenV u) (oddV v) = true := by
  simp [doubleAdj, halfBit_evenV, halfBit_oddV, projV_evenV, projV_oddV, huv]

theorem doubleAdj_odd_even {n : Nat} (G : SimpleGraph n) {u v : Fin n}
    (huv : G.adj u v = true) : doubleAdj G (oddV u) (evenV v) = true := by
  simp [doubleAdj, halfBit_evenV, halfBit_oddV, projV_evenV, projV_oddV, huv]

/-- Project a walk in `G × K_2` to a walk of equal length in `G`, tracking parity. -/
def projectDoubleWalk {n : Nat} {G : SimpleGraph n} :
    ∀ {x y : Fin (2 * n)} {l : Nat}, Walk (doubleAdj G) x y l →
      { _w : Walk G.adj (projV x) (projV y) l //
        halfBit y = (if l % 2 = 0 then halfBit x else !halfBit x) }
  | x, _, 0, .nil _ => ⟨.nil (projV x), by simp⟩
  | x, z, m + 1, @Walk.cons _ _ _ y _ _ h rest =>
    have hpair := (Bool.and_eq_true _ _).mp h
    have hflip : halfBit y = !halfBit x := by
      have hne := hpair.1
      cases hx : halfBit x <;> cases hy : halfBit y <;> simp_all
    let ⟨w', hpar⟩ := projectDoubleWalk rest
    ⟨.cons hpair.2 w', by
      rw [hpar, hflip]
      by_cases hm : m % 2 = 0
      · have h1 : (m + 1) % 2 ≠ 0 := by omega
        simp [hm, h1]
      · have h1 : (m + 1) % 2 = 0 := by omega
        simp [hm, h1]⟩

/-- Lift a walk in `G` to a walk in `G × K_2` starting at `(u, false)`. -/
theorem reach_double_of_walk {n : Nat} {G : SimpleGraph n} {u v : Fin n} {l : Nat}
    (w : Walk G.adj u v l) :
    reach (doubleAdj G) (evenV u) (evenV v) = true ∨
    reach (doubleAdj G) (evenV u) (oddV v) = true := by
  induction w with
  | nil x => left; exact reach_refl (doubleAdj G) (evenV x)
  | @cons a b c m hab rest ih =>
    -- Flip parity across the first step a -> b:
    -- Lift any reachability from (evenV b) to (evenV c / oddV c) by symmetry / step!
    -- Even simpler: prove by induction on w that for ANY starting bit, we reach one of the two halves!
    have hflip : ∀ x y : Fin (2 * n),
        doubleAdj G x y = true →
        doubleAdj G (if halfBit x then evenV (projV x) else oddV (projV x))
                    (if halfBit y then evenV (projV y) else oddV (projV y)) = true := by
      intro x y hxy
      unfold doubleAdj at hxy ⊢
      have hp := (Bool.and_eq_true _ _).mp hxy
      cases hx : halfBit x <;> cases hy : halfBit y <;>
        simp [hx, hy, halfBit_evenV, halfBit_oddV, projV_evenV, projV_oddV, hp.2] at hp ⊢
    -- Directly: use a helper shifting reachability between even/odd halves!
    let flipV (x : Fin (2 * n)) : Fin (2 * n) :=
      if halfBit x then evenV (projV x) else oddV (projV x)
    have hreach_flip : ∀ x y : Fin (2 * n),
        reach (doubleAdj G) x y = true →
        reach (doubleAdj G) (flipV x) (flipV y) = true := by
      intro x y hxy
      let ⟨_, ⟨p, _⟩⟩ := extractWalk (doubleAdj G) (2 * n) x y hxy
      have hwalk : ∀ {p1 p2 : Fin (2 * n)} {k : Nat}, Walk (doubleAdj G) p1 p2 k →
          Walk (doubleAdj G) (flipV p1) (flipV p2) k := by
        intro p1 p2 k q
        induction q with
        | nil z => exact Walk.nil (flipV z)
        | cons h1 _ ihq => exact Walk.cons (hflip _ _ h1) ihq
      exact reach_of_walk (hwalk p)
    have hstep1 : reach (doubleAdj G) (evenV a) (oddV b) = true :=
      reach_of_walk (Walk.cons (doubleAdj_even_odd G hab) (Walk.nil (oddV b)))
    rcases ih with heven | hodd
    · right
      have hf := hreach_flip (evenV b) (evenV c) heven
      simp only [flipV, halfBit_evenV, projV_evenV, Bool.false_eq_true, ite_false] at hf
      exact reach_trans hstep1 hf
    · left
      have hf := hreach_flip (evenV b) (oddV c) hodd
      simp only [flipV, halfBit_evenV, halfBit_oddV, projV_evenV, projV_oddV,
        Bool.false_eq_true, ite_false, ite_true] at hf
      exact reach_trans hstep1 hf

/-- Canonical component representative: smallest vertex in `v`'s connected component. -/
def compRep {n : Nat} (G : SimpleGraph n) (v : Fin n) : Fin n :=
  match (List.finRange n).find? (fun s => reach G.adj s v) with
  | some s => s
  | none => v

theorem compRep_reach {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    reach G.adj (compRep G v) v = true := by
  unfold compRep
  match h : (List.finRange n).find? (fun s => reach G.adj s v) with
  | some s => exact @List.find?_some _ (fun s => reach G.adj s v) _ _ h
  | none => exact reach_refl G.adj v

theorem compRep_eq_of_adj {n : Nat} (G : SimpleGraph n) {u v : Fin n}
    (huv : G.adj u v = true) : compRep G u = compRep G v := by
  unfold compRep
  have hfun : (fun s => reach G.adj s u) = (fun s => reach G.adj s v) := by
    funext s
    cases hu : reach G.adj s u with
    | true =>
      have hv : reach G.adj s v = true := reach_step hu huv
      rw [hv]
    | false =>
      cases hv : reach G.adj s v with
      | false => rfl
      | true =>
        have hu' : reach G.adj s u = true := reach_step hv (G.adj_symm huv)
        rw [hu] at hu'
        exact False.elim (Bool.false_ne_true hu')
  rw [hfun]
  cases hfind : (List.finRange n).find? (fun s => reach G.adj s v) with
  | some s => rfl
  | none =>
    exfalso
    have hf := List.find?_eq_none.mp hfind v (List.mem_finRange v)
    rw [reach_refl G.adj v] at hf
    exact hf rfl

/-- **THEOREM 5A (Constructive Bipartite vs. Odd-Cycle Dichotomy, ALL Finite Graphs):**
    Every finite graph `G` constructively yields EITHER an explicit proper 2-coloring
    OR an explicit simple odd cycle witness! -/
def bipartite_or_odd_cycle_constructive {n : Nat} (G : SimpleGraph n) :
    { c : Fin n → Fin 2 // IsProperColoring G c } ⊕
    { p : Fin n × Nat // IsOddCycle G p.1 p.2 } :=
  match hfind : (List.finRange n).find? (fun s => reach (doubleAdj G) (evenV s) (oddV s)) with
  | some s =>
    have hreach : reach (doubleAdj G) (evenV s) (oddV s) = true :=
      @List.find?_some _ (fun x => reach (doubleAdj G) (evenV x) (oddV x)) _ _ hfind
    let ⟨l, ⟨w, _⟩⟩ := extractWalk (doubleAdj G) (2 * n) (evenV s) (oddV s) hreach
    let ⟨wG, hpar⟩ := projectDoubleWalk w
    have hlodd : l % 2 = 1 := by
      rw [halfBit_oddV, halfBit_evenV] at hpar
      by_cases h0 : l % 2 = 0
      · simp [h0] at hpar
      · omega
    have wClosed : Walk G.adj s s l := by
      simpa [projV_evenV, projV_oddV] using wG
    let ⟨x, l', ⟨cyc, hl3, hodd', hnd'⟩⟩ := extractOddCycleFuel G l l s (Nat.le_refl l) hlodd wClosed
    Sum.inr ⟨(x, l'), hl3, hodd', cyc, hnd'⟩
  | none =>
    have hno_odd : ∀ s : Fin n, reach (doubleAdj G) (evenV s) (oddV s) = false := by
      intro s
      have hfalse := List.find?_eq_none.mp hfind s (List.mem_finRange s)
      exact Bool.eq_false_iff.mpr hfalse
    let col : Fin n → Fin 2 := fun v =>
      if reach (doubleAdj G) (evenV (compRep G v)) (evenV v) then
        ⟨0, by decide⟩
      else
        ⟨1, by decide⟩
    Sum.inl ⟨col, by
      intro u v huv heq
      have hrep : compRep G u = compRep G v := compRep_eq_of_adj G huv
      let s := compRep G u
      have hsu : reach G.adj s u = true := compRep_reach G u
      have hsv : reach G.adj s v = true := by
        dsimp only [s]; rw [hrep]; exact compRep_reach G v
      have hcol_u : col u = if reach (doubleAdj G) (evenV s) (evenV u) then ⟨0, by decide⟩ else ⟨1, by decide⟩ := rfl
      have hcol_v : col v = if reach (doubleAdj G) (evenV s) (evenV v) then ⟨0, by decide⟩ else ⟨1, by decide⟩ := by
        simp [col, s, hrep]
      rw [hcol_u, hcol_v] at heq
      cases hru : reach (doubleAdj G) (evenV s) (evenV u) <;>
        cases hrv : reach (doubleAdj G) (evenV s) (evenV v)
      · -- Both unreachable on even half -> both reachable on odd half!
        let ⟨_, ⟨wu, _⟩⟩ := extractWalk G.adj n s u hsu
        let ⟨_, ⟨wv, _⟩⟩ := extractWalk G.adj n s v hsv
        have hodd_u : reach (doubleAdj G) (evenV s) (oddV u) = true := by
          rcases reach_double_of_walk wu with h1 | h2
          · rw [hru] at h1; exact False.elim (Bool.false_ne_true h1)
          · exact h2
        have hodd_v : reach (doubleAdj G) (evenV s) (oddV v) = true := by
          rcases reach_double_of_walk wv with h1 | h2
          · rw [hrv] at h1; exact False.elim (Bool.false_ne_true h1)
          · exact h2
        -- (evenV s) ⇝ (oddV u) -> (evenV v), and flip (evenV s) ⇝ (oddV v) to (oddV s) ⇝ (evenV v)!
        have hstep : reach (doubleAdj G) (evenV s) (evenV v) = true :=
          reach_step hodd_u (doubleAdj_odd_even G huv)
        rw [hrv] at hstep
        exact Bool.false_ne_true hstep
      · simp [hru, hrv] at heq
      · simp [hru, hrv] at heq
      · -- Both reachable on the even half: reversing `hrv` and composing with `hru` and the edge `(u, v)`
        -- gives a path `(evenV v) -> (oddV v)`, contradicting `hno_odd v`.
        have hvs : reach (doubleAdj G) (evenV v) (evenV s) = true :=
          reach_symm (doubleAdj_symm G) hrv
        have hvu : reach (doubleAdj G) (evenV v) (evenV u) = true :=
          reach_trans hvs hru
        have hvv : reach (doubleAdj G) (evenV v) (oddV v) = true :=
          reach_step hvu (doubleAdj_even_odd G huv)
        rw [hno_odd v] at hvv
        exact Bool.false_ne_true hvv⟩

/-- Along any walk in a properly 2-colored graph, endpoint colors agree on even length
    and differ on odd length. -/
theorem two_coloring_walk_parity {n : Nat} {G : SimpleGraph n} {c : Fin n → Fin 2}
    (hc : IsProperColoring G c) {u v : Fin n} {l : Nat} (w : Walk G.adj u v l) :
    (l % 2 = 0 → c u = c v) ∧ (l % 2 = 1 → c u ≠ c v) := by
  induction w with
  | nil x =>
    exact ⟨fun _ => rfl, fun h => False.elim (by omega)⟩
  | @cons a b d m hab rest ih =>
    have hne : c a ≠ c b := hc a b hab
    have hfin2 : ∀ x y z : Fin 2, x ≠ y → (y = z → x ≠ z) ∧ (y ≠ z → x = z) := by
      intro x y z hxy
      cases x with | mk xv hx =>
      cases y with | mk yv hy =>
      cases z with | mk zv hz =>
      have hxy' : xv ≠ yv := fun h => hxy (Fin.ext h)
      constructor
      · intro hyz hxz
        have hyz' := congrArg Fin.val hyz
        have hxz' := congrArg Fin.val hxz
        dsimp at hyz' hxz'
        omega
      · intro hyz
        have hyz' : yv ≠ zv := fun h => hyz (Fin.ext h)
        apply Fin.ext
        dsimp
        omega
    have h2 := hfin2 (c a) (c b) (c d) hne
    constructor
    · intro h0
      exact h2.2 (ih.2 (by omega))
    · intro h1
      exact h2.1 (ih.1 (by omega))

/-- **THEOREM 5B (Universal Bipartite Characterization, ALL Finite Graphs):**
    A finite graph `G` admits a proper 2-coloring if and only if it contains no simple odd cycle. -/
theorem bipartite_iff_no_odd_cycle_all_graphs {n : Nat} (G : SimpleGraph n) :
    HasProperColoring G 2 ↔ ¬ (∃ s l, IsOddCycle G s l) := by
  constructor
  · rintro ⟨c, hc⟩ ⟨s, l, _, hodd, w, _⟩
    exact (two_coloring_walk_parity hc w).2 hodd rfl
  · intro hno
    cases h : bipartite_or_odd_cycle_constructive G with
    | inl hcol => exact ⟨hcol.val, hcol.property⟩
    | inr hcyc => exact False.elim (hno ⟨hcyc.val.1, hcyc.val.2, hcyc.property⟩)

end GraphColoring
