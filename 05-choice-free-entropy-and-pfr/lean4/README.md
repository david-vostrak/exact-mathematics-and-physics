<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0. -->

# Choice-Free `Init`-Only Lean 4.34.1 Formalization Suite

All seven Lean 4 packages in this directory compile against **Lean 4.34.1 `Init` only**:
- **0** Mathlib or external dependencies
- **0** `Classical.choice`
- **0** `sorry` / `admit` / `native_decide` / custom `axiom` declarations
- Every public theorem depends only on `[]`, `{propext}`, or `{propext, Quot.sound}`

## Package Overview

1. `w8_abelian_tower/` — Ordered abelian group tower, $F_2$-space Farkas verifier (`Sub5FarkasSlot`, `F2SpaceV8`), exponent-4 extension bounds (`Z4AndStep2ExtensionBridge`), and the infinite $k$-copy Shannon tower & non-abelian $r_1 \le 2$ deficit identity (`AbelianTowerCore`).
2. `w10_entropy_bridge/` — Pure-`Nat` dyadic floor-logarithm `flog M n d` (`FlogW10`), integer arithmetic–geometric mean (AM-GM) inequality (`AmGmW10`), exact finite Gibbs inequality (`GibbsW10`), finite Shannon entropy `S M L f` (`EntropyW10`), universal finite-law Farkas transfer (`FarkasTransferW10`), concrete quotient-fiber contraction (`H21ConcreteW10`), and curved-tube / Veronese / accounting arithmetic (`Top8Top9ColAW10`, `TheoremDAccountingW10`).
3. `w11_zero_defect_shannon/` — Decidable Bishop limit order `LimLe` (`LimitOrderW11`), zero-defect Shannon & Ruzsa calculus (`ShannonLimitW11`, `RuzsaCalculusW11`), Kaimanovich–Vershik (`KaimanovichVershikW11`), Marton pair-decrement core & auxiliary rows (`PairDecrementCoreW11`, `PairDecrementAuxW11`: `(C+)`, `(COND)`, `(conv+)`), Zhang–Yeung, three Dougherty–Freiling–Zeger (DFZ) two-copy inequalities, and two mutually independent infinite non-Shannon families: Matúš's family $E_s$ and the DFZ Rule-[2] family $G_s$ (`ZeroDefectShannonW11`, `58` modules, `517` theorems).
4. `matus_nonpolyhedral/` — Complete end-to-end `Init`-only non-polyhedrality & Bishop real-facet kernel for $\overline{\Gamma}_4^*$, including `MatusBishopRealW7`, `MatusW11SlackBridgeW7`, and `MatusBishopGlueW7` (`MatusNonPolyhedralW7`, `17` modules, `247` theorems).
5. `pair_decrement_certs/` — Zero-axiom `decide`-verified Farkas certificates for minimizer-free Marton pair-decrement ($\eta \in \{1/9, 2/17, 4033/32768, 63/512\}$), prime-torsion collapse (`PCollapseWitness`), $\mathbb{F}_3^n$ base case (`F3NegBaseCaseB1000`), and diagonal-return counterexample (`DiagonalReturnWitness`), plus negative test cases in `tampers/` (`8` modules, `42` theorems, all `[]`).
6. `kl_split_certs/` — Zero-axiom `decide`-verified Kullback–Leibler (KL)-split Farkas certificates (`KlSplit*`), plus a negative test case in `tampers/` (`7` modules, `6` theorems, all `[]`).
7. `nonabelian_farkas/` — Zero-axiom Farkas core for non-abelian central-quotient entropy inequalities (`NonAbelianCentralFarkas`, `1` module, `3` theorems).

Total audited public theorems across all seven packages: **`1,169`** (`205` `[]`, `328` `{propext}`, `636` `{propext, Quot.sound}`, `0` `Classical.choice`, `0` `sorry`, `8/8` negative tests rejected).

## Quick Verification

```bash
python3 verify_all_lean4.py --clean
```
