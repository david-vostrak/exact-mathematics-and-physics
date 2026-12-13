-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Lake
open Lake DSL

package integral_e6_e7_freudenthal_tits where

@[default_target]
lean_lib DiscreteMath where
  roots := #[`DiscreteMath]
