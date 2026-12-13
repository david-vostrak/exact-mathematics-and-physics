<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Nilpotent Integer Jet Rings and Discrete Variational Euler–Lagrange / Noether Conservation

Standalone Lean 4 certificate (zero Mathlib) verifying integer nilpotent jet rings Z[eps]/(eps^2) and Z[eps]/(eps^3), discrete first variation via Jet1 evaluation, stationary-action equivalence with discrete Euler–Lagrange equations, and exact integer Noether momentum conservation.

## Verification

- **Toolchain:** `leanprover/lean4:v4.34.1`
- **Dependencies:** Core Lean 4 only (no Mathlib); also imports the core `Lean` metaprogramming library for the `int_ring` normalisation tactic (the 8 `MetaM` tactic definitions are not theorems and no theorem depends on them; every theorem's axiom footprint is ⊆ `{propext, Quot.sound}`)
- **Source lines:** 748
- **Probed public theorems:** 71

```bash
lake build
lake env lean VerifyAxioms.lean
```
