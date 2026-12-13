-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Lake
open Lake DSL

package d6_poset_bound where

@[default_target]
lean_lib D6PosetBound where
  roots := #[`D6PosetBound]
