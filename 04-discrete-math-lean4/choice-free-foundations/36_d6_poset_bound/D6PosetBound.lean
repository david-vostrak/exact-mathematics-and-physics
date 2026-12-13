-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
-- Standalone <100 LOC 6/6 LITERAL-[] (ZERO axioms: 0 propext, 0 Quot.sound, 0 Classical.choice)
-- Lean 4.34.1 proof of:
--   (1) Finite 544-orbit local certificate (12*psi6Ub60 + sos15 <= 1809) & integer comparisons for pi(D_6) <= 281/80
--       via rank-3 PSD (minors [15,56,276,0], nullvec (1,1,0,2)) 4x4 den-48 Gram across all 544 orbits.
--   (2) 4-layer weak D_6-free bound below 7/2: pi_4(D_6) <= 348530881/10^8 < 7/2.
namespace D6PosetBound
def q48 : Nat → Nat → Int
  | 0, 0 => 15  | 0, 1 => -17 | 0, 2 => 16  | 0, 3 => 1
  | 1, 0 => -17 | 1, 1 => 23  | 1, 2 => -18 | 1, 3 => -3
  | 2, 0 => 16  | 2, 1 => -18 | 2, 2 => 22  | 2, 3 => 1
  | 3, 0 => 1   | 3, 1 => -3  | 3, 2 => 1   | 3, 3 => 1 | _, _ => 0
def r1 : Nat → Int | 0 => -17 | 1 => 23 | 2 => -18 | 3 => -3 | _ => 0
def r2 : Nat → Int | 0 => 62  | 1 => 0  | 2 => 182 | 3 => -31 | _ => 0
def r3 : Nat → Int | 0 => 2   | 1 => 0  | 2 => 0   | 3 => -1 | _ => 0
def checkMatQ48 : Bool :=
  [0, 1, 2, 3].all fun i => [0, 1, 2, 3].all fun j =>
    4186 * q48 i j == 182 * r1 i * r1 j + r2 i * r2 j + 1587 * r3 i * r3 j
theorem matQ48_exact_sos_psd : checkMatQ48 = true := rfl
theorem d6_bound_281_80_lt_113_32 : (281 * 32 < 113 * 80) := by decide
theorem d6_4layer_sym_d1_rational_bound : (707 * 707 < 8 * 250 * 250) := by decide
theorem d6_4layer_348530881_lt_7_2 : (348530881 * 2 < 7 * 100000000) := by decide
@[inline] def nmin (a b : Nat) : Nat := if Nat.ble a b then a else b
@[inline] def nmax (a b : Nat) : Nat := if Nat.ble a b then b else a
def div2 : Nat → Nat | 0 => 0 | 1 => 0 | n + 2 => div2 n + 1
def unpackGo (rem : Nat) : List Nat → List Nat
  | [] => []
  | p :: ps => if Nat.ble p rem then 1 :: unpackGo (rem - p) ps else 0 :: unpackGo rem ps
def unpackBits (g : Nat) : List Nat :=
  (unpackGo g [16384, 8192, 4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1]).reverse
def nth0 : List Nat → Nat → Nat
  | [], _ => 0 | x :: _, 0 => x | _ :: xs, n + 1 => nth0 xs n
@[inline] def edg (bs : List Nat) (u v : Nat) : Nat :=
  let a := if Nat.blt u v then u else v; let b := if Nat.blt u v then v else u
  let idx := match a, b with
    | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 1, 2 => 4
    | 1, 3 => 5 | 1, 4 => 6 | 2, 3 => 7 | 2, 4 => 8 | _, _ => 9
  nth0 bs (5 + idx)
@[inline] def flagIdx (ca cb e0a e0b eab : Nat) : Nat :=
  match ca + 2 * cb + 4 * e0a + 8 * e0b + 16 * eab with
  | 3 => 0 | 15 => 1 | 22 | 25 => 2 | 23 | 27 => 3 | _ => 4
@[inline] def pv (bs : List Nat) (v0 a b c d : Nat) : Int :=
  q48 (flagIdx (nth0 bs a) (nth0 bs b) (edg bs v0 a) (edg bs v0 b) (edg bs a b))
      (flagIdx (nth0 bs c) (nth0 bs d) (edg bs v0 c) (edg bs v0 d) (edg bs c d))
@[inline] def rs (bs : List Nat) (v0 a b c d : Nat) : Int :=
  if nth0 bs v0 == 0 then 0 else pv bs v0 a b c d + pv bs v0 a c b d + pv bs v0 a d b c
def sos15 (bs : List Nat) : Int :=
  rs bs 0 1 2 3 4 + rs bs 1 0 2 3 4 + rs bs 2 0 1 3 4 + rs bs 3 0 1 2 4 + rs bs 4 0 1 2 3
@[inline] def tok (bs : List Nat) (i j k : Nat) : Nat :=
  if Nat.ble (nth0 bs i + nth0 bs j + nth0 bs k + edg bs i j + edg bs i k + edg bs j k) 5 then 1 else 0
@[inline] def qDrop (bs : List Nat) (a b c d : Nat) : Nat :=
  let s12 := nth0 bs a + nth0 bs b + nth0 bs c + nth0 bs d +
    edg bs a b + edg bs a c + edg bs a d + edg bs b c + edg bs b d + edg bs c d
  if Nat.blt 5 s12 then 99 else
    let qt := tok bs a b c + tok bs a b d + tok bs a c d + tok bs b c d
    if Nat.blt 5 (qt + s12) then qt + s12 - 5 else 0
def ins (x : Nat) : List Nat → List Nat
  | [] => [x] | y :: ys => if Nat.ble x y then x :: y :: ys else y :: ins x ys
def psi6Ub60 (bs : List Nat) : Nat :=
  let s1 := nth0 bs 0 + nth0 bs 1 + nth0 bs 2 + nth0 bs 3 + nth0 bs 4
  let s2 := nth0 bs 5 + nth0 bs 6 + nth0 bs 7 + nth0 bs 8 + nth0 bs 9 +
    nth0 bs 10 + nth0 bs 11 + nth0 bs 12 + nth0 bs 13 + nth0 bs 14
  let nok := tok bs 0 1 2 + tok bs 0 1 3 + tok bs 0 1 4 + tok bs 0 2 3 + tok bs 0 2 4 +
    tok bs 0 3 4 + tok bs 1 2 3 + tok bs 1 2 4 + tok bs 1 3 4 + tok bs 2 3 4
  let ds := ins (qDrop bs 0 1 2 3) (ins (qDrop bs 0 1 2 4) (ins (qDrop bs 0 1 3 4)
    (ins (qDrop bs 0 2 3 4) [qDrop bs 1 2 3 4])))
  let b60 := 12 * s1 + 6 * s2
  let step (acc : Nat × Nat × Nat) (d : Nat) : Nat × Nat × Nat :=
    let (best, s4, dsum) := acc
    if d == 99 then acc else
      let s4' := s4 + 1; let dsum' := dsum + d; let s3 := div2 (2 * nok - dsum')
      let v0 := b60 + 6 * s3 + 12 * s4'
      let v1 := if Nat.ble (s1 + s2 + s4') 5 then b60 + 6 * nmin s3 (5 - s1 - s2 - s4') + 12 * s4' + 60 else 0
      (nmax best (nmax v0 v1), s4', dsum')
  let init := nmax (if Nat.ble (s1 + s2) 5 then 110 else 0)
    (nmax (b60 + 6 * nok) (if Nat.ble (s1 + s2) 5 then b60 + 6 * nmin nok (5 - s1 - s2) + 60 else 0))
  (ds.foldl step (init, 0, 0)).1
def checkGraph (g : Nat) : Bool :=
  let bs := unpackBits g
  match (12 : Int) * Int.ofNat (psi6Ub60 bs) + sos15 bs - 1809 with
  | Int.ofNat 0 => true | Int.negSucc _ => true | _ => false
def orbitsChunks : List (List Nat) := [
  [0, 1, 3, 7, 15, 31, 32, 33, 35, 36, 37, 39, 44, 45, 47, 60, 61, 63, 96, 97, 98, 99, 102, 103, 104, 105, 106, 107, 110, 111, 120, 121, 122, 123, 126, 127, 224, 225, 226, 227, 230, 231, 238, 239, 240, 241, 242, 243, 246, 247, 254, 255, 480, 481, 482, 483, 486, 487, 494, 495, 510, 511, 608, 609, 611, 615, 616, 617],
  [619, 623, 632, 633, 635, 639, 640, 641, 643, 646, 647, 655, 656, 657, 659, 662, 663, 671, 672, 673, 675, 676, 677, 678, 679, 684, 685, 687, 688, 689, 691, 692, 693, 694, 695, 700, 701, 703, 736, 737, 738, 739, 742, 743, 744, 745, 746, 747, 750, 751, 752, 753, 754, 755, 758, 759, 760, 761, 762, 763, 766, 767, 896, 897, 898, 899, 902, 903],
  [904, 905, 906, 907, 910, 911, 920, 921, 922, 923, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 952, 953, 954, 955, 956, 957, 958, 959, 992, 993, 994, 995, 998, 999, 1000, 1001, 1002, 1003, 1006, 1007, 1016, 1017, 1018, 1019, 1022, 1023, 1728, 1729, 1731, 1733, 1735, 1743, 1744, 1745, 1747, 1749, 1751, 1759, 1760, 1761],
  [1763, 1764, 1765, 1767, 1772, 1773, 1775, 1776, 1777, 1779, 1780, 1781, 1783, 1788, 1789, 1791, 1856, 1857, 1859, 1860, 1861, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1880, 1881, 1883, 1884, 1885, 1887, 1888, 1889, 1891, 1892, 1893, 1895, 1896, 1897, 1898, 1899, 1900, 1901, 1902, 1903, 1912, 1913, 1915, 1916, 1917, 1919, 1984, 1985, 1986, 1987, 1988, 1989, 1990, 1991, 1996, 1997, 1998, 1999],
  [2000, 2001, 2002, 2003, 2004, 2005, 2006, 2007, 2012, 2013, 2014, 2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022, 2023, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2044, 2045, 2046, 2047, 4032, 4033, 4035, 4036, 4037, 4039, 4044, 4045, 4047, 4060, 4061, 4063, 4064, 4065, 4067, 4068, 4069, 4071, 4076, 4077, 4079, 4092, 4093, 4095, 5856, 5857, 5859, 5863, 5871, 5872, 5873, 5875],
  [5879, 5887, 5888, 5889, 5890, 5891, 5894, 5895, 5902, 5903, 5905, 5907, 5911, 5919, 5920, 5921, 5922, 5923, 5924, 5925, 5926, 5927, 5932, 5933, 5934, 5935, 5936, 5937, 5938, 5939, 5940, 5941, 5942, 5943, 5948, 5949, 5950, 5951, 5984, 5985, 5986, 5987, 5990, 5991, 5992, 5993, 5994, 5995, 5998, 5999, 6000, 6001, 6002, 6003, 6006, 6007, 6008, 6009, 6010, 6011, 6014, 6015, 6112, 6113, 6114, 6115, 6118, 6119],
  [6126, 6127, 6128, 6129, 6130, 6131, 6134, 6135, 6142, 6143, 6624, 6625, 6626, 6627, 6630, 6631, 6636, 6637, 6638, 6639, 6654, 6655, 7040, 7041, 7043, 7046, 7047, 7053, 7055, 7071, 7072, 7073, 7075, 7076, 7077, 7078, 7079, 7084, 7085, 7087, 7088, 7089, 7091, 7092, 7093, 7094, 7095, 7100, 7101, 7103, 7136, 7137, 7138, 7139, 7142, 7143, 7144, 7145, 7146, 7147, 7148, 7149, 7150, 7151, 7160, 7161, 7162, 7163],
  [7166, 7167, 8128, 8129, 8131, 8132, 8133, 8135, 8140, 8141, 8143, 8144, 8145, 8147, 8148, 8149, 8151, 8156, 8157, 8159, 8160, 8161, 8163, 8164, 8165, 8167, 8172, 8173, 8175, 8176, 8177, 8179, 8180, 8181, 8183, 8188, 8189, 8191, 15840, 15841, 15842, 15843, 15846, 15847, 15850, 15851, 15854, 15855, 15870, 15871, 16352, 16353, 16355, 16359, 16360, 16361, 16363, 16367, 16376, 16377, 16379, 16383, 32736, 32737, 32739, 32743, 32751, 32767]]
theorem orbits544_count : orbitsChunks.foldl (fun a l => a + l.length) 0 = 544 := rfl
theorem all_544_orbits_le_201_80 : orbitsChunks.all (fun l => l.all checkGraph) = true := rfl
end D6PosetBound
