-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Lake
open Lake DSL

package UnifiedKissing where
  version := v!"1.0.0"
  moreLeanArgs := #["-DwarningAsError=true"]

lean_lib OrderedFieldCore where
  roots := #[`OrderedFieldCore]

lean_lib UniversalGegenbauer where
  roots := #[`UniversalGegenbauer]

lean_lib CapData where
  roots := #[`CapData]

lean_lib Cap4D where
  roots := #[`Cap4D]

lean_lib LowDimAnd4D where
  roots := #[`LowDimAnd4D]

lean_lib Kissing8E8 where
  roots := #[`Kissing8E8]

lean_lib Kissing24Leech where
  roots := #[`Kissing24Leech]

@[default_target]
lean_lib SphericalDesignRigidity where
  roots := #[`SphericalDesignRigidity]
