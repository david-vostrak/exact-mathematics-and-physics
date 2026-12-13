-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Lake
open Lake DSL

package pretzel_p7772 where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

lean_lib Defs where
  roots := #[`Defs]

lean_lib SylvesterSEquiv where
  roots := #[`SylvesterSEquiv]

lean_lib GoeritzCore where
  roots := #[`GoeritzCore]

lean_lib GoeritzCrossingChangeBridge where
  roots := #[`GoeritzCrossingChangeBridge]

lean_lib GoeritzMoves where
  roots := #[`GoeritzMoves]

lean_lib GoeritzFinalWeld where
  roots := #[`GoeritzFinalWeld]

lean_lib GoeritzR2Transport where
  roots := #[`GoeritzR2Transport]

lean_lib GoeritzR3Planar where
  roots := #[`GoeritzR3Planar]

@[default_target]
lean_lib OddPretzelSignature where
  roots := #[`OddPretzelSignature]
