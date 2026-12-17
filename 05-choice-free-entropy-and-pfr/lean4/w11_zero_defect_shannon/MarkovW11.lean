-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import LimitOrderW11
import ShannonLimitW11
import DecisionW11

namespace MarkovW11

open FlogW10 GibbsW10 EntropyW10 LimitOrderW11 ShannonLimitW11 DecisionW11

theorem limit_markov_data_processing {α β γ δ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (L : Law α) (x : α → β) (y : α → γ) (z : α → δ)
    (hCI : LimNonpos (fun M => S M L (fun a => (x a, y a)) + S M L (fun a => (y a, z a)) -
      S M L (fun a => (x a, y a, z a)) - S M L y) L.pts.length) :
    LimLe (fun M => S M L x + S M L z - S M L (fun a => (x a, z a)))
      (fun M => S M L x + S M L y - S M L (fun a => (x a, y a))) L.pts.length := by
  have hsub := limit_submodularity L x z y
  have hperm : ∀ M, S M L (fun a => (x a, z a, y a)) = S M L (fun a => (x a, y a, z a)) := fun M =>
    S_eq_of_iff M L _ _ (fun _ _ _ _ =>
      ⟨fun h => Prod.ext (Prod.mk.inj h).1
          (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2 (Prod.mk.inj (Prod.mk.inj h).2).1),
       fun h => Prod.ext (Prod.mk.inj h).1
          (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2 (Prod.mk.inj (Prod.mk.inj h).2).1)⟩)
  have hzy : ∀ M, S M L (fun a => (z a, y a)) = S M L (fun a => (y a, z a)) := fun M => S_pair_comm M L z y
  refine limNonpos_mono _ _ L.pts.length (fun M => ?_) (limNonpos_add _ _ L.pts.length hCI hsub)
  show S M L x + S M L z - S M L (fun a => (x a, z a)) - (S M L x + S M L y - S M L (fun a => (x a, y a))) ≤
    (S M L (fun a => (x a, y a)) + S M L (fun a => (y a, z a)) - S M L (fun a => (x a, y a, z a)) - S M L y) +
    (S M L (fun a => (x a, z a, y a)) + S M L z - (S M L (fun a => (x a, z a)) + S M L (fun a => (z a, y a))))
  rw [hperm M, hzy M]
  omega

def markovLaw : Law (Nat × Nat × Nat) :=
  ⟨[(0, 0, 0), (1, 0, 0), (1, 1, 1)], by decide⟩

theorem markov_law_ci :
    LimNonpos (fun M => S M markovLaw (fun a => (a.1, a.2.1)) + S M markovLaw (fun a => (a.2.1, a.2.2)) -
      S M markovLaw (fun a => (a.1, a.2.1, a.2.2)) - S M markovLaw (fun a => a.2.1)) markovLaw.pts.length := by
  have h := (limLe_sums_iff
    [⟨Nat × Nat, inferInstance, fun a => (a.1, a.2.1)⟩, ⟨Nat × Nat, inferInstance, fun a => (a.2.1, a.2.2)⟩]
    [⟨Nat × Nat × Nat, inferInstance, fun a => (a.1, a.2.1, a.2.2)⟩, ⟨Nat, inferInstance, fun a => a.2.1⟩]
    markovLaw).mpr (by decide)
  exact limNonpos_mono _ _ _ (fun M => by
    show S M markovLaw (fun a => (a.1, a.2.1)) + S M markovLaw (fun a => (a.2.1, a.2.2)) -
        S M markovLaw (fun a => (a.1, a.2.1, a.2.2)) - S M markovLaw (fun a => a.2.1) ≤
      (S M markovLaw (fun a => (a.1, a.2.1)) + (S M markovLaw (fun a => (a.2.1, a.2.2)) + 0)) -
        (S M markovLaw (fun a => (a.1, a.2.1, a.2.2)) + (S M markovLaw (fun a => a.2.1) + 0))
    omega) h

theorem markov_law_dpi :
    LimLe (fun M => S M markovLaw (fun a => a.1) + S M markovLaw (fun a => a.2.2) -
        S M markovLaw (fun a => (a.1, a.2.2)))
      (fun M => S M markovLaw (fun a => a.1) + S M markovLaw (fun a => a.2.1) -
        S M markovLaw (fun a => (a.1, a.2.1))) markovLaw.pts.length :=
  limit_markov_data_processing markovLaw (fun a => a.1) (fun a => a.2.1) (fun a => a.2.2) markov_law_ci

end MarkovW11
