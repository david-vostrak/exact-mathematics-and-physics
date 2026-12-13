/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ConvexGeom.lean
  Root module re-exporting the constructive rational convex geometry library:
  exact ordered rational field Q, finite-dimensional linear algebra over Q^d,
  convexity, Radon's theorem, Caratheodory's theorem, Helly's theorem,
  discrete centerpoint criterion, Kirchberger's theorem, Farkas' lemma,
  universal rational LP strong duality, and finite convex-hull separation.
  Init-only Lean 4.34.1: zero Mathlib, zero Real, zero Classical.choice, zero sorry.
-/
import ConvexGeom.QField
import ConvexGeom.LinAlg
import ConvexGeom.Convexity
import ConvexGeom.Radon
import ConvexGeom.Caratheodory
import ConvexGeom.Helly
import ConvexGeom.CenterpointKirchberger
import ConvexGeom.FarkasLPDuality
