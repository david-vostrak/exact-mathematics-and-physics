-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import GibbsW10
import EntropyW10
import H21ConcreteW10
import LimitOrderW11

namespace CopyLemmaW11

open FlogW10 GibbsW10 EntropyW10 H21ConcreteW10 LimitOrderW11

theorem countEq_as_sumNat {α β : Type} [DecidableEq β] (xs : List α) (f : α → β) (b : β) :
    countEq xs f b = sumNat (xs.map (fun a => if f a = b then 1 else 0)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [countEq_cons, List.map_cons, sumNat_cons, ih]

theorem countEq_condJoin_swap {α κ β : Type} [DecidableEq κ] [DecidableEq β]
    (L : Law α) (k : α → κ) (F : α × α → β) (b : β) :
    countEq (condJoin L k).pts (fun p => F (p.2, p.1)) b = countEq (condJoin L k).pts F b := by
  rw [countEq_as_sumNat, countEq_as_sumNat]
  exact sumNat_condJoin_swap L k (fun p => if F p = b then 1 else 0)

theorem S_condJoin_swap {α κ β : Type} [DecidableEq κ] [DecidableEq β]
    (M : Nat) (L : Law α) (k : α → κ) (F : α × α → β) :
    S M (condJoin L k) (fun p => F (p.2, p.1)) = S M (condJoin L k) F := by
  unfold S
  have h := sumInt_condJoin_swap L k
    (fun q => flog M (condJoin L k).pts.length (countEq (condJoin L k).pts F (F q)))
  rw [← h]
  apply sumInt_map_congr
  intro p _
  show flog M _ (countEq (condJoin L k).pts (fun p : α × α => F (p.2, p.1)) (F (p.2, p.1))) =
    flog M _ (countEq (condJoin L k).pts F (F (p.2, p.1)))
  rw [countEq_condJoin_swap]

theorem condJoin_key {α κ : Type} [DecidableEq κ] (L : Law α) (k : α → κ) {p : α × α}
    (hp : p ∈ (condJoin L k).pts) : k p.1 = k p.2 :=
  (condJoin_mem_props L k hp).2.2

theorem ci_band {α κ β γ : Type} [DecidableEq κ] [DecidableEq β] [DecidableEq γ]
    (M : Nat) (L : Law α) (k : α → κ) (F : α → β) (G : α → γ) (hM : 0 < M) :
    S M (condJoin L k) (fun p => (G p.2, k p.1)) + S M (condJoin L k) (fun p => (F p.1, k p.1)) ≤
      S M (condJoin L k) (fun p => ((F p.1, k p.1), G p.2)) + S M (condJoin L k) (fun p => k p.1) +
        ((condJoin L k).pts.length : Int) := by
  let D := prodNat L.pts (fun x => countEq L.pts k (k x))
  have hW : 0 < (condJoin L k).pts.length := (condJoin L k).hpos
  have hWc : ((condJoin L k).pts.length : Int) = sumInt ((condJoin L k).pts.map (fun _ => (1 : Int))) := by
    rw [sumInt_map_const, Int.mul_one]
  unfold S
  rw [hWc, ← sumInt_map_add, ← sumInt_map_add, ← sumInt_map_add]
  apply sumInt_map_le
  intro p hp
  have hkey := condJoin_key L k hp
  have hp1 : p.1 ∈ L.pts := (condJoin_mem_props L k hp).1
  have hp2 : p.2 ∈ L.pts := (condJoin_mem_props L k hp).2.1
  have c1e : countEq (condJoin L k).pts (fun p => (G p.2, k p.1)) (G p.2, k p.1) =
      countEq L.pts (fun y => (G y, k y)) (G p.2, k p.2) * D := by
    have hiff : countEq (condJoin L k).pts (fun p => (G p.2, k p.1)) (G p.2, k p.1) =
        countEq (condJoin L k).pts (fun q => (fun y => (G y, k y)) q.2) (G p.2, k p.2) := by
      apply countEq_eq_of_iff
      intro r hr
      have hrk := condJoin_key L k hr
      constructor
      · intro h
        show (G r.2, k r.2) = (G p.2, k p.2)
        rw [← hrk, ← hkey]; exact h
      · intro h
        show (G r.2, k r.1) = (G p.2, k p.1)
        rw [hrk, hkey]; exact h
    rw [hiff]
    exact countEq_condJoin_snd L k (fun y => (G y, k y)) (G p.2, k p.2)
  have c2e : countEq (condJoin L k).pts (fun p => (F p.1, k p.1)) (F p.1, k p.1) =
      countEq L.pts (fun y => (F y, k y)) (F p.1, k p.1) * D :=
    countEq_condJoin_fst L k (fun y => (F y, k y)) (F p.1, k p.1)
  have c3e : countEq (condJoin L k).pts (fun p => ((F p.1, k p.1), G p.2)) ((F p.1, k p.1), G p.2) =
      countEq L.pts (fun x => (F x, k x)) (F p.1, k p.1) *
        ((D / countEq L.pts k (k p.1)) * countEq L.pts (fun y => (G y, k y)) (G p.2, k p.1)) :=
    countEq_condJoin_pair_key L k F G (F p.1) (k p.1) (G p.2)
  have c4e : countEq (condJoin L k).pts (fun p => k p.1) (k p.1) = countEq L.pts k (k p.1) * D :=
    countEq_condJoin_fst L k k (k p.1)
  have hdvd : countEq L.pts k (k p.1) ∣ D := dvd_prodNat_of_mem hp1
  have hck : 0 < countEq L.pts k (k p.1) := countEq_pos_of_mem hp1
  have hD : 0 < D := prodNat_pos L.pts _ (fun x hx => countEq_pos_of_mem hx)
  have hg : 0 < countEq L.pts (fun y => (G y, k y)) (G p.2, k p.2) := countEq_pos_of_mem hp2
  have hf : 0 < countEq L.pts (fun y => (F y, k y)) (F p.1, k p.1) := countEq_pos_of_mem hp1
  generalize hc1 : countEq (condJoin L k).pts (fun p => (G p.2, k p.1)) (G p.2, k p.1) = c1 at c1e
  generalize hc2 : countEq (condJoin L k).pts (fun p => (F p.1, k p.1)) (F p.1, k p.1) = c2 at c2e
  generalize hc3 : countEq (condJoin L k).pts (fun p => ((F p.1, k p.1), G p.2)) ((F p.1, k p.1), G p.2) = c3 at c3e
  generalize hc4 : countEq (condJoin L k).pts (fun p => k p.1) (k p.1) = c4 at c4e
  rw [← hkey] at c1e hg
  generalize hgL : countEq L.pts (fun y => (G y, k y)) (G p.2, k p.1) = gL at c1e c3e hg
  generalize hfL : countEq L.pts (fun y => (F y, k y)) (F p.1, k p.1) = fL at c2e c3e hf
  generalize hkL : countEq L.pts k (k p.1) = kL at c3e c4e hdvd hck
  obtain ⟨e, he⟩ := hdvd
  have hDe : D / kL = e := by rw [he, Nat.mul_div_cancel_left e hck]
  rw [hDe] at c3e
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, Nat.mul_zero] at he; omega
    · exact h0
  have hprod : c1 * c2 = c3 * c4 := by
    rw [c1e, c2e, c3e, c4e, he]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have p1 : 0 < c1 := by rw [c1e]; exact Nat.mul_pos hg hD
  have p2 : 0 < c2 := by rw [c2e]; exact Nat.mul_pos hf hD
  have p3 : 0 < c3 := by rw [c3e]; exact Nat.mul_pos hf (Nat.mul_pos he0 hg)
  have p4 : 0 < c4 := by rw [c4e]; exact Nat.mul_pos hck hD
  have hge := flog_mul_ge M (condJoin L k).pts.length c1 (condJoin L k).pts.length c2 hM hW p1 hW p2
  have hle := flog_mul_le M (condJoin L k).pts.length c3 (condJoin L k).pts.length c4 hM hW p3 hW p4
  rw [hprod] at hge
  show flog M (condJoin L k).pts.length c1 + flog M (condJoin L k).pts.length c2 ≤
    flog M (condJoin L k).pts.length c3 + flog M (condJoin L k).pts.length c4 + 1
  omega

end CopyLemmaW11
