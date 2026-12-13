-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import SliceRank.ZMod3
import SliceRank.EllenbergGijswijt
import SliceRank.CapVerifier

namespace SliceRank

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Machine-verified exact cap sets in F_3^3 (9), F_3^4 (20), F_3^5 (45), and F_3^6 (112).
    Verified purely by kernel reduction via pre-materialized TriTrie
    (0 Classical.choice, 0 sorry, 0 Lean.ofReduceBool). -/

def capList3 : List (Vec3 3) := [
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))
]

def capTrie3 : TriTrie 3 :=
  (TriTrie.node (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf) TriTrie.empty))

theorem capList3_len : capList3.length = 9 := rfl
theorem capTrie3_eq : buildTrieUnique TriTrie.empty capList3 = some capTrie3 := rfl
theorem capList3_pairs : checkPairs capTrie3 capList3 = true := rfl
theorem capList3_isCapSet : IsCapSet 3 9 (fun i => capList3[i].toFn) :=
  isCapSet_of_trie_eq capList3 capTrie3 capTrie3_eq capList3_pairs

def capList4 : List (Vec3 4) := [
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil)))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil)))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil)))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil)))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil))))
]

def capTrie4 : TriTrie 4 :=
  (TriTrie.node (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) TriTrie.empty) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty))) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf)) (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) TriTrie.empty) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf))) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf)) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf))))

theorem capList4_len : capList4.length = 20 := rfl
theorem capTrie4_eq : buildTrieUnique TriTrie.empty capList4 = some capTrie4 := rfl
theorem capList4_pairs : checkPairs capTrie4 capList4 = true := rfl
theorem capList4_isCapSet : IsCapSet 4 20 (fun i => capList4[i].toFn) :=
  isCapSet_of_trie_eq capList4 capTrie4 capTrie4_eq capList4_pairs

def capList5 : List (Vec3 5) := [
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))
]

def capTrie5 : TriTrie 5 :=
  (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty)) TriTrie.empty) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.leaf TriTrie.empty) TriTrie.empty TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf) TriTrie.empty (TriTrie.node TriTrie.leaf TriTrie.leaf TriTrie.empty)) TriTrie.empty) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)))) (TriTrie.node (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.leaf TriTrie.empty) TriTrie.empty TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.leaf TriTrie.empty) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf)) TriTrie.empty) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf)) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) TriTrie.empty TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf)) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty TriTrie.empty))) (TriTrie.node (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf)) (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf))) (TriTrie.node (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf)) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.leaf)))))

theorem capList5_len : capList5.length = 45 := rfl
theorem capTrie5_eq : buildTrieUnique TriTrie.empty capList5 = some capTrie5 := rfl
private theorem capList5_chunk0 : checkPairsPrefix capTrie5 15 (capList5.drop 0) = true := rfl
private theorem capList5_chunk1 : checkPairsPrefix capTrie5 15 (capList5.drop 15) = true := rfl
private theorem capList5_chunk2 : checkPairs capTrie5 (capList5.drop 30) = true := rfl
theorem capList5_pairs : checkPairs capTrie5 capList5 = true := by
  have h1 : checkPairs capTrie5 (capList5.drop 15) = true :=
    checkPairs_of_prefix_drop capTrie5 15 (capList5.drop 15) capList5_chunk1 capList5_chunk2
  have h0 : checkPairs capTrie5 (capList5.drop 0) = true :=
    checkPairs_of_prefix_drop capTrie5 15 (capList5.drop 0) capList5_chunk0 h1
  exact h0
theorem capList5_isCapSet : IsCapSet 5 45 (fun i => capList5[i].toFn) :=
  isCapSet_of_trie_eq capList5 capTrie5 capTrie5_eq capList5_pairs

def capList6 : List (Vec3 6) := [
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z1 (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z0 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil)))))),
  (Vec3.cons F3.z1 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 (Vec3.cons F3.z2 Vec3.nil))))))
]

def capTrie6 : TriTrie 6 :=
  (TriTrie.node (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf) TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf))) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.leaf TriTrie.empty) TriTrie.empty TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf) TriTrie.empty (TriTrie.node TriTrie.leaf TriTrie.leaf TriTrie.empty)) TriTrie.empty) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.leaf) TriTrie.empty TriTrie.empty) TriTrie.empty (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.leaf) TriTrie.empty))) (TriTrie.node (TriTrie.node TriTrie.empty (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf))) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf)) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) TriTrie.empty TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty))) (TriTrie.node (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf)) (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf))) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) TriTrie.empty TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty))))) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty))) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty)) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)))) (TriTrie.node (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf)) (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf))) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty) TriTrie.empty (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf)) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty TriTrie.empty))) (TriTrie.node (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.leaf) TriTrie.empty TriTrie.empty) TriTrie.empty (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf) TriTrie.empty)) TriTrie.empty (TriTrie.node (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf)) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.leaf))))) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty)) TriTrie.empty) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty TriTrie.empty)) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.leaf TriTrie.empty TriTrie.empty)))) (TriTrie.node (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.leaf TriTrie.empty) TriTrie.empty TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.leaf TriTrie.leaf TriTrie.empty) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf)) TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.leaf)) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.leaf TriTrie.leaf TriTrie.empty) TriTrie.empty) TriTrie.empty) TriTrie.empty) (TriTrie.node (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty)) (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty)) (TriTrie.node (TriTrie.node TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty) (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.leaf TriTrie.empty) TriTrie.empty TriTrie.empty) (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf))) (TriTrie.node (TriTrie.node (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf) TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf)) (TriTrie.node TriTrie.empty TriTrie.empty (TriTrie.node TriTrie.empty TriTrie.empty TriTrie.leaf)) TriTrie.empty))))

theorem capList6_len : capList6.length = 112 := rfl
theorem capTrie6_eq : buildTrieUnique TriTrie.empty capList6 = some capTrie6 := rfl
private theorem capList6_chunk0 : checkPairsPrefix capTrie6 16 (capList6.drop 0) = true := rfl
private theorem capList6_chunk1 : checkPairsPrefix capTrie6 16 (capList6.drop 16) = true := rfl
private theorem capList6_chunk2 : checkPairsPrefix capTrie6 16 (capList6.drop 32) = true := rfl
private theorem capList6_chunk3 : checkPairsPrefix capTrie6 16 (capList6.drop 48) = true := rfl
private theorem capList6_chunk4 : checkPairsPrefix capTrie6 16 (capList6.drop 64) = true := rfl
private theorem capList6_chunk5 : checkPairsPrefix capTrie6 16 (capList6.drop 80) = true := rfl
private theorem capList6_chunk6 : checkPairs capTrie6 (capList6.drop 96) = true := rfl
theorem capList6_pairs : checkPairs capTrie6 capList6 = true := by
  have h5 : checkPairs capTrie6 (capList6.drop 80) = true :=
    checkPairs_of_prefix_drop capTrie6 16 (capList6.drop 80) capList6_chunk5 capList6_chunk6
  have h4 : checkPairs capTrie6 (capList6.drop 64) = true :=
    checkPairs_of_prefix_drop capTrie6 16 (capList6.drop 64) capList6_chunk4 h5
  have h3 : checkPairs capTrie6 (capList6.drop 48) = true :=
    checkPairs_of_prefix_drop capTrie6 16 (capList6.drop 48) capList6_chunk3 h4
  have h2 : checkPairs capTrie6 (capList6.drop 32) = true :=
    checkPairs_of_prefix_drop capTrie6 16 (capList6.drop 32) capList6_chunk2 h3
  have h1 : checkPairs capTrie6 (capList6.drop 16) = true :=
    checkPairs_of_prefix_drop capTrie6 16 (capList6.drop 16) capList6_chunk1 h2
  have h0 : checkPairs capTrie6 (capList6.drop 0) = true :=
    checkPairs_of_prefix_drop capTrie6 16 (capList6.drop 0) capList6_chunk0 h1
  exact h0
theorem capList6_isCapSet : IsCapSet 6 112 (fun i => capList6[i].toFn) :=
  isCapSet_of_trie_eq capList6 capTrie6 capTrie6_eq capList6_pairs

end SliceRank
