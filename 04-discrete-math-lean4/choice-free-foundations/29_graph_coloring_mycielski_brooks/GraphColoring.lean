-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-
  Root module for constructive finite graph coloring in Init-only Lean 4.
  Re-exports core graph/reachability foundations and all six coloring pillars:
    1. Greedy & Degeneracy Coloring (`GraphColoring.GreedyDegeneracy`)
    2. Gallai-Roy-Hasse-Vitaver Theorem (`GraphColoring.GallaiRoy`)
    3. Mycielski Triangle-Free High-Chromatic Graphs (`GraphColoring.Mycielski`)
    4. Kempe-Chain Swap & Inductive 5-Coloring (`GraphColoring.KempeFiveColor`)
    5. Constructive Bipartite / Odd-Cycle Dichotomy (`GraphColoring.BipartiteOddCycle`)
    6. Universal Constructive Brooks's Theorem (`GraphColoring.Brooks`)
-/
import GraphColoring.Graph
import GraphColoring.Reachability
import GraphColoring.GreedyDegeneracy
import GraphColoring.GallaiRoy
import GraphColoring.Mycielski
import GraphColoring.KempeFiveColor
import GraphColoring.BipartiteOddCycle
import GraphColoring.Brooks
