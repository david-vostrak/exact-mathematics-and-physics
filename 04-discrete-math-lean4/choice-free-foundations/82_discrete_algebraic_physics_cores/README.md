<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Nine Discrete Algebraic Identities of Mathematical Physics

Standalone Lean 4 certificate (core Init + Lean macro normalizer, zero Mathlib) verifying nine discrete algebraic cores: truncated BCH, Heisenberg jet algebra, Wick contraction, Rota–Baxter, discrete Maxwell Bianchi identity, Dirac/Majorana Clifford algebra, Lax isospectral trace conservation, discrete master-equation conservation, and Witten SUSY partner Hamiltonian intertwining.

## Verification

- **Toolchain:** `leanprover/lean4:v4.34.1`
- **Dependencies:** Core Lean 4 only (no Mathlib); also imports the core `Lean` metaprogramming library for the `int_ring` normalisation tactic (the 8 `MetaM` tactic definitions are not theorems and no theorem depends on them; every theorem's axiom footprint is ⊆ `{propext, Quot.sound}`)
- **Source lines:** 1785
- **Probed public theorems:** 111

```bash
lake build
lake env lean VerifyAxioms.lean
```
