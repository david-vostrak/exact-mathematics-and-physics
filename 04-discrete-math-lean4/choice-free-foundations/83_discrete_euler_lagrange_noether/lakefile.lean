-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Lake
open Lake DSL
package discrete_euler_lagrange_noether where
@[default_target]
lean_lib DiscreteMath where
  roots := #[`DiscreteMath]
