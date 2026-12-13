# Integral Freudenthal–Tits $E_6$ Cubic Norm and $E_7$ Quartic Invariant Over $\mathbb{Z}$ Without Mathlib

Standalone zero-Mathlib, choice-free Lean 4 formalization of the integral Cayley–Dickson octonions $\mathbb{O}_{\mathbb{Z}}$, Coxeter's integral octonion order $\mathbb{O}_{\mathrm{Cox}}$ (with unimodular $E_8$ Gram matrix), the 27-dimensional integral Albert Jordan algebras $H_3(\mathbb{O}_{\mathbb{Z}})$ and $H_3(\mathbb{O}_{\mathrm{Cox}})$, abstract cubic norm systems and dual pairs (`IsCubicDualPair`), explicit $E_6(\mathbb{Z})$ cubic-norm-preserving generators and Steinberg/Chevalley shear relations, and the 56-dimensional integral Freudenthal triple system (`FTS`) with its symplectic form $\omega$, $E_7(\mathbb{Z})$ quartic invariant $q$ ($I_4$), cubic adjoint $K$, and quartic polarization identity.

## License

Apache License 2.0 — see `LICENSE`.

## Verification

- **Toolchain:** `leanprover/lean4:v4.34.1`
- **Dependencies:** Zero Mathlib (core toolchain `Init`, plus the `Lean` tactic/command elaborator in `IntRingMeta.lean` and `AlbertTransportMeta.lean`)
- **Library modules:** 20 modules under `DiscreteMath/ExceptionalAlgebra/` (+ root `DiscreteMath.lean`)
- **Library source lines:** 5,151 (232,472 bytes)
- **Probed public theorems:** 509 top-level public theorems (`434` explicit `theorem` declarations + `75` `*_poly_identity` elaborated theorems; `179` axiom-free, `330` strictly `⊆ {propext, Quot.sound}`, `0` unprobed)
- **Axioms:** strictly `⊆ {propext, Quot.sound}` (`0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`)

```bash
lake build
lake env lean VerifyAxioms.lean
```
