<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Integer Second Law of Thermodynamics

Standalone Lean 4 bundle (core `Init` only, no Mathlib, no external dependencies) that
states and proves finite, exact-arithmetic forms of equilibrium and non-equilibrium
thermodynamic inequalities over `Nat`, `Int` and cleared-denominator rationals. It
accompanies Paper 10 (v2.0).

## What is proved

The first nine modules (`DiscreteMath.Thermo.GibbsBoltzmann` to `DiscreteMath.Thermo.ThirdLawTwoLevel`) are the core that Section 4 of Paper 10 cites. The remaining twelve modules are supplementary: they extend the finite formulations (rational scaling, order-theoretic entropy and temperature, binomial and multiplicative Sanov bounds, finite Lee–Yang zeros, constructive bisection, finite-dimensional quantum majorization, stabilizer strong subadditivity, Peierls contours) and are listed in Paper 10 only as a supplementary group of Table 7.2.

| Module | Content |
|---|---|
| `DiscreteMath.Thermo.GibbsBoltzmann` | Integer AM–GM; Gibbs inequality in multiplicative form; maximum entropy; canonical equilibrium with a rational Boltzmann factor; Helmholtz–KL identity; Jaynes principle at fixed mean energy; subadditivity and mutual information for finite tables |
| `DiscreteMath.Thermo.LogSumDpiHTheorem` | Integer log-sum inequality; data processing inequality for integer-scaled stochastic channels; Markov-chain H-theorem; entropy increase under doubly stochastic maps, T-transforms and Robin-Hood transfers |
| `DiscreteMath.Thermo.CarnotClausiusAdiabaticOrder` | Carnot ceiling, Kelvin–Planck and Clausius over exact rationals; four-way equivalence (Kelvin–Planck, two-reservoir Clausius, Carnot ceiling, multi-reservoir Clausius inequality) for the admissible cycles of a Carnot-closed theory; thermal contact; finite-grid analogue of Lieb–Yngvason |
| `DiscreteMath.Thermo.BoltzmannSanovFluctuation` | Multinomial microstate counts; two-sided type-class bounds of the method of types for every finite `N`; a finite Sanov upper bound for a decidable set of types; macrostate dominance; Crooks ⇒ Jarzynski (finite identity) and the resulting `⟨W⟩ ≥ ΔF` |
| `DiscreteMath.Thermo.LandauerSzilard` | Landauer erasure in counting form; multiplicative entropy–heat trade-off including correlated final states; discrete Szilard cycle with a derived phase-space bound for the expansion step, and a no-go statement for globally injective cycles |
| `DiscreteMath.Thermo.LawsZeroOneThree` | Zeroth law as an equivalence relation, first law over cycles, path-dependent heat, third-law unattainability by finitely many rational factors, non-degenerate ground state |
| `DiscreteMath.Thermo.Bridges` | `2^n` additivity, 1D ring transfer-matrix partition function, Kolmogorov three-cycle condition |
| `DiscreteMath.Thermo.MultiplicativeAdiabaticOrder` | Multiplicative state count inducing an accessibility preorder; composition, power invariance, ideal-gas count, `2^p` vs `3^q`, multiplicative Carnot inequality |
| `DiscreteMath.Thermo.ThirdLawTwoLevel` | Finite cooling protocols on a two-level system never reach the pure ground state; concrete eight-step protocol |
| `DiscreteMath.Thermo.RationalScalingUniqueness` | Divisible hull of the positive rationals for fractional scaling, uniqueness of the multiplicative state count up to a power on rational grids, and grid stability with explicit witnesses |
| `DiscreteMath.Thermo.AdiabaticAccessibilityCut` | Order-theoretic uniqueness of the multiplicative entropy, a temperature defined as a cut over rational comparisons, and the boundary fact `2^p ≠ 3^q` |
| `DiscreteMath.Thermo.EntropyRepresentation` | Representation and additivity of the multiplicative entropy for finite Lieb–Yngvason systems with rational lever witnesses, including composite systems and a rational temperature cut |
| `DiscreteMath.Statistical.SanovBinomial` | Binomial form of the finite Sanov bounds: two-sided type-class estimates, maximal term and type dominance, all over `Nat` |
| `DiscreteMath.Statistical.MultiplicativeSanov` | Multiplicative rate identity `E(m·n) = E(n)^m`, upper and lower finite Sanov bounds with an explicit modulus, and uniqueness of the multiplicative rate |
| `DiscreteMath.Statistical.LeeYangFinite` | Lee–Yang circle theorem for small ferromagnetic graphs and finite graphs via Asano contraction over scaled Gaussian rationals, plus a counting H-theorem with approach to equilibrium for the Broadwell model |
| `DiscreteMath.Statistical.LeeYangExactZeros` | Exact palindromic reduction and root isolation of Ising partition polynomials for K2, P3, K3, C4, P4, K4, K5, C6, K33, P6, and, for C4, P4, K4, K5, K33 and P6, proofs that the reduced polynomial has no rational root |
| `DiscreteMath.Analysis.ConstructiveIVT` | Constructive bisection over dyadic rationals with Lipschitz bounds, used to bracket the irrational Lee–Yang roots, and irreducibility of the reduced cubics |
| `DiscreteMath.Quantum.QubitMajorization` | Qubit Schur–Horn over `ℤ[i]`, purity identities, qubit majorization decided by purity, Gaussian-rational unitaries preserving norms, symplectic invariance mod `p`, and dephasing monotonicity of the multiplicative von Neumann entropy for qubits |
| `DiscreteMath.Quantum.DephasingMajorization` | Multiplicative log-sum inequality; dephasing never lowers the multiplicative von Neumann entropy in any dimension at rational spectra; threshold majorization; multiplicative Karamata inequality; general 3×3 case from exact `ℤ[i]` matrix algebra; classical strong subadditivity; finite Lee–Yang certificates for C4 and K4 |
| `DiscreteMath.Quantum.StabilizerSSA` | Double-counting bound `|U|·|W| ≤ |U∩W|·|V|` for subgroups of `F_2^m`, strong subadditivity of stabilizer states in counting form for every `n`, and exact entropy checks for GHZ₃ and the 4-qubit cluster state |
| `DiscreteMath.Statistical.PeierlsContours` | Peierls argument in exact finite form: an abstract contour-sum bound uniform in the box, a contour counting lemma, the axis-crossing count for every box size, and checked instances on 2×2 and 3×3 boxes |

## Honest limits

- The quantum modules treat finite dimensions with rational spectra (or certified integer
  eigenvalues). The von Neumann entropy appears only in multiplicative form; its value at
  irrational spectra and general quantum strong subadditivity are outside the statements.
- The Lee–Yang modules prove exact certificates for the listed graphs and Gaussian-rational
  zeros; the transfer to all complex zeros uses the algebraic numbers and is not formalised.
- Every statement is finite and exact. Logarithms, exponentials, real numbers and limits
  are not formalised; logarithmic readings (for example `D_KL ≥ 0`) appear only in
  docstrings as the interpretation of a multiplicative inequality.
- Temperatures and Boltzmann factors are rational. Irrational values such as `β = ln 2` or
  the entropy ratio `log_2 3` are outside the statements; the bundle proves `2^p ≠ 3^q`
  to mark exactly this boundary.
- The Lieb–Yngvason part is a finite-grid analogue over positive rationals. It does not
  reconstruct the real-valued entropy function of the original theory.
- Sanov appears only in finite form (type-class bounds and an upper bound for a decidable
  set of types, for each finite `N`), with no large-deviation limit.
- Crooks and Jarzynski are finite identities for a protocol whose microscopic
  reversibility relation is a hypothesis.
- The H-theorem is the Markov-chain H-theorem for finite chains, not Boltzmann's kinetic
  equation.
- In the Szilard cycle, the link between extracted work and bath states is a stated
  work-accounting hypothesis, not derived from a dynamical model.
- `Bridges.onsager_symmetric_flux` and `Bridges.walk_detailed_balance` restate their
  hypotheses; they fix an interface and carry no further content.

## Verification

- **Toolchain:** `leanprover/lean4:v4.34.1`
- **Dependencies:** none (core `Init` only)
- **Source lines:** 21850 in 21 modules (12216 in the nine core modules, 9634 in the twelve
  supplementary modules)
- **Probed public theorems:** 1458 (`VerifyAxioms.lean`, every hand-written public theorem;
  617 in the core, 841 supplementary); 887 depend on `[propext, Quot.sound]`, 380 on
  `[propext]`, 1 on `[Quot.sound]`, 190 on no axiom
- **Axiom footprint:** every probed theorem depends on a subset of `{propext, Quot.sound}`; the bundle declares no axioms

```bash
lake build
lake env lean VerifyAxioms.lean
```
