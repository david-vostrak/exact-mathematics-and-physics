-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import AllLayerDk.Rat
import AllLayerDk.Combinatorics
import AllLayerDk.SOS4
import AllLayerDk.MainTheorems

/-!
# AllLayerDk: Unrestricted All-Layer `D₅`-Free and `D₆`-Free Bounds in the Boolean Lattice

Choice-free (`Init`-only, zero Mathlib) Lean 4 formalization establishing two new
all-layer cardinality upper bounds in the Boolean lattice `2^[n]` that improve
the Griggs-Li-Lu (2012) constants:

- `AllLayerDk.alllayer_d5_free_card_bound`:
  `|F| ≤ (13 / 4 + 28 / n) * choose n (n / 2)` for every weak `D₅`-free family `F ⊆ 2^[n]`
  and all `n ≥ 1` (improving `10 / 3` by `-1 / 12`, strictly better for all `n ≥ 337`).
- `AllLayerDk.alllayer_d6_free_card_bound`:
  `|F| ≤ (113 / 32 + 24 / n) * choose n (n / 2)` for every weak `D₆`-free family `F ⊆ 2^[n]`
  and all `n ≥ 1` (improving `11 / 3` by `-13 / 96`, strictly better for all `n ≥ 178`).
-/
