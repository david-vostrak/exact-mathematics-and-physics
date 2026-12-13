<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# D_4 Cartan Diagram Automorphisms (S_3) and Dimension-8 Half-Spinor Coincidence

Standalone zero-import Lean 4 certificate verifying the order-6 S_3 automorphism group of the D_4 Dynkin/Cartan matrix, the order-3 triality automorphism, and the unique solution k = 4 to 2^(k-1) = 2k.

## Verification

- **Toolchain:** `leanprover/lean4:v4.34.1`
- **Dependencies:** Zero Mathlib, core `Init` only
- **Source lines:** 114
- **Probed public theorems:** 12

```bash
lake build
lake env lean VerifyAxioms.lean
```
