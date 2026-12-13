-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Lake
open Lake DSL

package fano_3graph_turan_sdp where

@[default_target]
lean_lib DiscreteMath where
  roots := #[`DiscreteMath]
