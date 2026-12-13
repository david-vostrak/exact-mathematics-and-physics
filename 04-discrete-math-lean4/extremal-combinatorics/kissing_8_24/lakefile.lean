-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Lake
open Lake DSL

package Kissing8And24OrderedField where
  version := v!"0.1.0"

lean_lib OrderedFieldCore where
  roots := #[`OrderedFieldCore]

lean_lib UniversalGegenbauer where
  roots := #[`UniversalGegenbauer]

lean_lib Kissing8E8 where
  roots := #[`Kissing8E8]

@[default_target]
lean_lib Kissing24Leech where
  roots := #[`Kissing24Leech]
