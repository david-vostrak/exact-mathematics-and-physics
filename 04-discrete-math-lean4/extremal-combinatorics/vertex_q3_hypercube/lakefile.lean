-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Lake
open Lake DSL

package op2_hypercube_turan where
  leanOptions := #[]

@[default_target]
lean_lib Op2HypercubeTuran where
  roots := #[
    `Op2HypercubeTuran.Defs,
    `Op2HypercubeTuran.CertVQ3Q4,
    `Op2HypercubeTuran.VQ3Coverage,
    `Op2HypercubeTuran.VQ3LocalBound,
    `Op2HypercubeTuran.VQ3AllNTheorem,
    `Op2HypercubeTuran.NonVacuity
  ]
