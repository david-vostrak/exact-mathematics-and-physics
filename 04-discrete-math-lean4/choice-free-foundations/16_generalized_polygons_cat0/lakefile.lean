-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Lake
open Lake DSL

package universal_generalized_polygons_cat0 where

@[default_target]
lean_lib UniversalGP where
  roots := #[`UniversalGP]
