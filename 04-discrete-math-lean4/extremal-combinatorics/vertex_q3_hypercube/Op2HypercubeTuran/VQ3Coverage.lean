-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Op2HypercubeTuran.Defs
import Op2HypercubeTuran.CertVQ3Q4

/-!
# Complete `B_4` Group Algebra & 65,536-Mask Orbit Coverage for `Q_4` Vertex-`Q_3`

Proves inside the Lean 4 kernel (`by decide +kernel`, zero `Mathlib`, zero
`Classical.choice`, zero `native_decide`) that:
1. `b4Comp` / `b4Inv` form a genuine group action of `B_4` (`|B_4| = 384`) on `Q_4` masks.
2. `popcount16` and `fsum 384 (fun h => F (b4ActMask h m))` are `B_4`-invariant.
3. Every `Q_3`-free 16-bit mask `m < 65536` (`63,775` masks) lies in the `B_4`-orbit
   of one of the 380 canonical representatives in `CertVQ3Q4.q4VQ3OrbitReps`.
-/

namespace Op2HypercubeTuran.VQ3Coverage

open Op2HypercubeTuran
open Op2HypercubeTuran.CertVQ3Q4

/-! ## Section 1: Exact `B_4` Group Operations & Homomorphism -/

def s4CompPacked (p2 : Nat) : Nat :=
  match p2 with
  | 0 => 0xbdab49ca307b9ac5a928398a418820
  | 1 => 0xb5e9594e1173d8d52d0931c8510c01
  | 2 => 0xacef2b51ed8b20e49d665206128082
  | 3 => 0xa4ad3bd5cc8362f419475a440204a3
  | 4 => 0x9d657a59af645d03a4cb4282301444
  | 5 => 0x95276add8e6c1f1320ea4ac0209065
  | 6 => 0x8c16a292f64a062ad1ee082726b0e6
  | 7 => 0x8454b216d742443a55cf00653634c7
  | 8 => 0x7b527186b3598a0bca2c20ad483948
  | 9 => 0x731061029251c81b4e0d28ef58bd69
  | 10 => 0x6bce908e7532c0595d91112967410a
  | 11 => 0x638c800a543a8249d9b0196b77c52b
  | 12 => 0x5962482923b8ac8786a0a39a799a4c
  | 13 => 0x512058ad02b0ee970281abd8691e6d
  | 14 => 0x48de169d65a8266892e29320ab228e
  | 15 => 0x409c061944a0647816c39b62bba6af
  | 16 => 0x385a37a4c0996ab60a44bc5c8a2ad0
  | 17 => 0x30182720e19128a68e65b41e9aaef1
  | 18 => 0x2ac915406915d160bc15750ed34d92
  | 19 => 0x228b05c4481d937038347d4cc3c9b3
  | 20 => 0x1a42f3b4ab054d32445764950459d4
  | 21 => 0x1200e3308a0d0f22c0766cd714ddf5
  | 22 => 0x9c6d4bc062cd75130928dd0e55216
  | _ => 0x184c43827249541b4b38592f5d637

def s4Comp (p2 p1 : Nat) : Nat := (s4CompPacked p2 >>> (5 * p1)) &&& 31
def s4Inv (p : Nat) : Nat := (0xbc6af5a6d0a39489b64c398a320820 >>> (5 * p)) &&& 31

def b4Comp (g2 g1 : Nat) : Nat :=
  let fl1 := g1 / 24
  let p1 := g1 % 24
  let fl2 := g2 / 24
  let p2 := g2 % 24
  let (q0, q1, q2, q3) := s4Perm p2
  let f0 := ((fl1 >>> q0) &&& 1) ^^^ ((fl2 >>> 0) &&& 1)
  let f1 := ((fl1 >>> q1) &&& 1) ^^^ ((fl2 >>> 1) &&& 1)
  let f2 := ((fl1 >>> q2) &&& 1) ^^^ ((fl2 >>> 2) &&& 1)
  let f3 := ((fl1 >>> q3) &&& 1) ^^^ ((fl2 >>> 3) &&& 1)
  let fl := f0 ||| (f1 <<< 1) ||| (f2 <<< 2) ||| (f3 <<< 3)
  fl * 24 + s4Comp p2 p1

def b4Inv (g : Nat) : Nat :=
  let fl := g / 24
  let pInv := s4Inv (g % 24)
  let (q0, q1, q2, q3) := s4Perm pInv
  let flInv := ((fl >>> q0) &&& 1) ||| (((fl >>> q1) &&& 1) <<< 1) |||
               (((fl >>> q2) &&& 1) <<< 2) ||| (((fl >>> q3) &&& 1) <<< 3)
  flInv * 24 + pInv

private theorem and_one_lt2 (x : Nat) : (x &&& 1) < 2 := by
  rw [Nat.and_one_is_mod]; exact Nat.mod_lt x (by decide)

private theorem xor_bit_lt2 {a b : Nat} (ha : a < 2) (hb : b < 2) : (a ^^^ b) < 2 := by
  have h : ∀ x y : Fin 2, (x.val ^^^ y.val) < 2 := by decide +kernel
  exact h ⟨a, ha⟩ ⟨b, hb⟩

private theorem pack4_lt16 {a b c d : Nat} (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2) :
    (a ||| (b <<< 1) ||| (c <<< 2) ||| (d <<< 3)) < 16 := by
  have h : ∀ x0 x1 x2 x3 : Fin 2, (x0.val ||| (x1.val <<< 1) ||| (x2.val <<< 2) ||| (x3.val <<< 3)) < 16 := by decide +kernel
  exact h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩

private theorem s4Comp_lt24 (p2 p1 : Nat) (h2 : p2 < 24) (h1 : p1 < 24) : s4Comp p2 p1 < 24 := by
  have h : ∀ x y : Fin 24, s4Comp x.val y.val < 24 := by decide +kernel
  exact h ⟨p2, h2⟩ ⟨p1, h1⟩

private theorem s4Inv_lt24 (p : Nat) (hp : p < 24) : s4Inv p < 24 := by
  have h : ∀ x : Fin 24, s4Inv x.val < 24 := by decide +kernel
  exact h ⟨p, hp⟩

theorem b4Comp_lt (g2 g1 : Nat) (_h1 : g1 < 384) (_h2 : g2 < 384) : b4Comp g2 g1 < 384 := by
  unfold b4Comp
  have hmul : ∀ a b : Nat, a < 16 → b < 24 → a * 24 + b < 384 := by omega
  exact hmul _ _
    (pack4_lt16 (xor_bit_lt2 (and_one_lt2 _) (and_one_lt2 _))
      (xor_bit_lt2 (and_one_lt2 _) (and_one_lt2 _))
      (xor_bit_lt2 (and_one_lt2 _) (and_one_lt2 _))
      (xor_bit_lt2 (and_one_lt2 _) (and_one_lt2 _)))
    (s4Comp_lt24 _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))

theorem b4Inv_lt (g : Nat) (_hg : g < 384) : b4Inv g < 384 := by
  unfold b4Inv
  have hmul : ∀ a b : Nat, a < 16 → b < 24 → a * 24 + b < 384 := by omega
  exact hmul _ _
    (pack4_lt16 (and_one_lt2 _) (and_one_lt2 _) (and_one_lt2 _) (and_one_lt2 _))
    (s4Inv_lt24 _ (Nat.mod_lt _ (by decide)))

private theorem nat_lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  unfold Nat.blt at h
  exact Nat.le_of_ble_eq_true h

theorem b4ActVert_lt16 (g v : Nat) (hg : g < 384) (hv : v < 16) : b4ActVert g v < 16 := by
  have h : ∀ g' : Fin 384, ∀ v' : Fin 16, b4ActVert g'.val v'.val < 16 := by decide +kernel
  exact h ⟨g, hg⟩ ⟨v, hv⟩

theorem b4ActVert_left_inv (g v : Nat) (hg : g < 384) (hv : v < 16) :
    b4ActVert (b4Inv g) (b4ActVert g v) = v := by
  have h : ∀ g' : Fin 384, ∀ v' : Fin 16, b4ActVert (b4Inv g'.val) (b4ActVert g'.val v'.val) = v'.val := by
    decide +kernel
  exact h ⟨g, hg⟩ ⟨v, hv⟩

theorem b4ActVert_right_inv (g v : Nat) (hg : g < 384) (hv : v < 16) :
    b4ActVert g (b4ActVert (b4Inv g) v) = v := by
  have h : ∀ g' : Fin 384, ∀ v' : Fin 16, b4ActVert g'.val (b4ActVert (b4Inv g'.val) v'.val) = v'.val := by
    decide +kernel
  exact h ⟨g, hg⟩ ⟨v, hv⟩

theorem b4ActVert_inj (g : Nat) (hg : g < 384) (u v : Nat) (hu : u < 16) (hv : v < 16)
    (heq : b4ActVert g u = b4ActVert g v) : u = v := by
  have h1 := b4ActVert_left_inv g u hg hu
  have h2 := b4ActVert_left_inv g v hg hv
  rw [← h1, ← h2, heq]

theorem b4ActVert_comp (g2 g1 v : Nat) (h2 : g2 < 384) (h1 : g1 < 384) (hv : v < 16) :
    b4ActVert (b4Comp g2 g1) v = b4ActVert g2 (b4ActVert g1 v) := by
  have hs4 : ∀ (q2 q1 : Fin 24),
      let (a0, a1, a2, a3) := s4Perm q2.val
      let (b0, b1, b2, b3) := s4Perm q1.val
      let pick (k : Nat) := match k with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
      s4Perm (s4Comp q2.val q1.val) = (pick a0, pick a1, pick a2, pick a3) := by decide +kernel
  have hpick : ∀ (q1 : Fin 24) (a : Fin 4) (f1 w : Fin 16),
      let (b0, b1, b2, b3) := s4Perm q1.val
      let pick (k : Nat) := match k with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
      ((b4ActVert (f1.val * 24 + q1.val) w.val >>> a.val) &&& 1) =
      (((w.val >>> pick a.val) &&& 1) ^^^ ((f1.val >>> a.val) &&& 1)) := by decide +kernel
  have ha0 : ∀ q : Fin 24, (s4Perm q.val).1 < 4 := by decide +kernel
  have ha1 : ∀ q : Fin 24, (s4Perm q.val).2.1 < 4 := by decide +kernel
  have ha2 : ∀ q : Fin 24, (s4Perm q.val).2.2.1 < 4 := by decide +kernel
  have ha3 : ∀ q : Fin 24, (s4Perm q.val).2.2.2 < 4 := by decide +kernel
  have hxor : ∀ x y z : Fin 2, (x.val ^^^ y.val) ^^^ z.val = x.val ^^^ (y.val ^^^ z.val) := by decide +kernel
  have hbits4 : ∀ (x0 x1 x2 x3 : Fin 2),
      let w := x0.val ||| (x1.val <<< 1) ||| (x2.val <<< 2) ||| (x3.val <<< 3)
      ((w >>> 0) &&& 1) = x0.val ∧ ((w >>> 1) &&& 1) = x1.val ∧
      ((w >>> 2) &&& 1) = x2.val ∧ ((w >>> 3) &&& 1) = x3.val := by decide +kernel
  let p1 : Fin 24 := ⟨g1 % 24, Nat.mod_lt _ (by decide)⟩
  let p2 : Fin 24 := ⟨g2 % 24, Nat.mod_lt _ (by decide)⟩
  let fl1 : Fin 16 := ⟨g1 / 24, by omega⟩
  let fl2 : Fin 16 := ⟨g2 / 24, by omega⟩
  have eg1 : g1 = fl1.val * 24 + p1.val := by dsimp [fl1, p1]; omega
  have eg2 : g2 = fl2.val * 24 + p2.val := by dsimp [fl2, p2]; omega
  have hlt24 : s4Comp p2.val p1.val < 24 := s4Comp_lt24 p2.val p1.val p2.isLt p1.isLt
  have hcdm1 : ∀ f : Nat, (f * 24 + s4Comp p2.val p1.val) / 24 = f := fun f => by omega
  have hcdm2 : ∀ f : Nat, (f * 24 + s4Comp p2.val p1.val) % 24 = s4Comp p2.val p1.val := fun f => by omega
  have hp0 := hpick p1 ⟨_, ha0 p2⟩ fl1 ⟨v, hv⟩
  have hp1 := hpick p1 ⟨_, ha1 p2⟩ fl1 ⟨v, hv⟩
  have hp2 := hpick p1 ⟨_, ha2 p2⟩ fl1 ⟨v, hv⟩
  have hp3 := hpick p1 ⟨_, ha3 p2⟩ fl1 ⟨v, hv⟩
  rw [← eg1] at hp0 hp1 hp2 hp3
  have hsp := hs4 p2 p1
  unfold b4Comp b4ActVert
  change
    let fl := (((fl1.val >>> (s4Perm p2.val).1) &&& 1) ^^^ ((fl2.val >>> 0) &&& 1)) |||
      ((((fl1.val >>> (s4Perm p2.val).2.1) &&& 1) ^^^ ((fl2.val >>> 1) &&& 1)) <<< 1) |||
      ((((fl1.val >>> (s4Perm p2.val).2.2.1) &&& 1) ^^^ ((fl2.val >>> 2) &&& 1)) <<< 2) |||
      ((((fl1.val >>> (s4Perm p2.val).2.2.2) &&& 1) ^^^ ((fl2.val >>> 3) &&& 1)) <<< 3)
    let c := fl * 24 + s4Comp p2.val p1.val
    let (r0, r1, r2, r3) := s4Perm (c % 24)
    (((v >>> r0) &&& 1) ^^^ (((c / 24) >>> 0) &&& 1)) |||
    ((((v >>> r1) &&& 1) ^^^ (((c / 24) >>> 1) &&& 1)) <<< 1) |||
    ((((v >>> r2) &&& 1) ^^^ (((c / 24) >>> 2) &&& 1)) <<< 2) |||
    ((((v >>> r3) &&& 1) ^^^ (((c / 24) >>> 3) &&& 1)) <<< 3) =
    (((b4ActVert g1 v >>> (s4Perm p2.val).1) &&& 1) ^^^ ((fl2.val >>> 0) &&& 1)) |||
    ((((b4ActVert g1 v >>> (s4Perm p2.val).2.1) &&& 1) ^^^ ((fl2.val >>> 1) &&& 1)) <<< 1) |||
    ((((b4ActVert g1 v >>> (s4Perm p2.val).2.2.1) &&& 1) ^^^ ((fl2.val >>> 2) &&& 1)) <<< 2) |||
    ((((b4ActVert g1 v >>> (s4Perm p2.val).2.2.2) &&& 1) ^^^ ((fl2.val >>> 3) &&& 1)) <<< 3)
  dsimp only
  rw [hcdm1, hcdm2, hsp]
  have hbe := hbits4
    ⟨((fl1.val >>> (s4Perm p2.val).1) &&& 1) ^^^ ((fl2.val >>> 0) &&& 1), xor_bit_lt2 (and_one_lt2 _) (and_one_lt2 _)⟩
    ⟨((fl1.val >>> (s4Perm p2.val).2.1) &&& 1) ^^^ ((fl2.val >>> 1) &&& 1), xor_bit_lt2 (and_one_lt2 _) (and_one_lt2 _)⟩
    ⟨((fl1.val >>> (s4Perm p2.val).2.2.1) &&& 1) ^^^ ((fl2.val >>> 2) &&& 1), xor_bit_lt2 (and_one_lt2 _) (and_one_lt2 _)⟩
    ⟨((fl1.val >>> (s4Perm p2.val).2.2.2) &&& 1) ^^^ ((fl2.val >>> 3) &&& 1), xor_bit_lt2 (and_one_lt2 _) (and_one_lt2 _)⟩
  simp only [hbe.1, hbe.2.1, hbe.2.2.1, hbe.2.2.2]
  simp only [hp0, hp1, hp2, hp3]
  have hxa : ∀ a b c : Nat, a < 2 → b < 2 → c < 2 → a ^^^ (b ^^^ c) = (a ^^^ b) ^^^ c := by
    intro a b c ha hb hc; exact (hxor ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).symm
  rw [hxa _ _ _ (and_one_lt2 _) (and_one_lt2 _) (and_one_lt2 _),
      hxa _ _ _ (and_one_lt2 _) (and_one_lt2 _) (and_one_lt2 _),
      hxa _ _ _ (and_one_lt2 _) (and_one_lt2 _) (and_one_lt2 _),
      hxa _ _ _ (and_one_lt2 _) (and_one_lt2 _) (and_one_lt2 _)]
  rfl

/-- Injectivity of `g ↦ b4ActVert g` on `0..383` (fast algebraic proof via `v = 0,1,2,4,8`). -/
theorem b4_eq_of_actVert_eq (g1 g2 : Nat) (h1 : g1 < 384) (h2 : g2 < 384)
    (hact : ∀ v < 16, b4ActVert g1 v = b4ActVert g2 v) : g1 = g2 := by
  have hfl : g1 / 24 = g2 / 24 := by
    have h0 : b4ActVert g1 0 = b4ActVert g2 0 := hact 0 (by decide)
    have hf : ∀ g : Fin 384, b4ActVert g.val 0 = g.val / 24 := by decide +kernel
    rw [hf ⟨g1, h1⟩, hf ⟨g2, h2⟩] at h0; exact h0
  have hp : g1 % 24 = g2 % 24 := by
    have hdec : ∀ (p1 p2 : Fin 24) (fl : Fin 16),
        b4ActVert (fl.val * 24 + p1.val) 1 = b4ActVert (fl.val * 24 + p2.val) 1 →
        b4ActVert (fl.val * 24 + p1.val) 2 = b4ActVert (fl.val * 24 + p2.val) 2 →
        b4ActVert (fl.val * 24 + p1.val) 4 = b4ActVert (fl.val * 24 + p2.val) 4 →
        b4ActVert (fl.val * 24 + p1.val) 8 = b4ActVert (fl.val * 24 + p2.val) 8 →
        p1 = p2 := by decide +kernel
    have e1 : g1 = (g1 / 24) * 24 + g1 % 24 := by omega
    have e2 : g2 = (g1 / 24) * 24 + g2 % 24 := by omega
    have hv1 := hact 1 (by decide); rw [e1, e2] at hv1
    have hv2 := hact 2 (by decide); rw [e1, e2] at hv2
    have hv4 := hact 4 (by decide); rw [e1, e2] at hv4
    have hv8 := hact 8 (by decide); rw [e1, e2] at hv8
    exact congrArg Fin.val (hdec ⟨g1 % 24, Nat.mod_lt _ (by decide)⟩ ⟨g2 % 24, Nat.mod_lt _ (by decide)⟩ ⟨g1 / 24, by omega⟩ hv1 hv2 hv4 hv8)
  omega

theorem b4Comp_right_inv (h g : Nat) (hh : h < 384) (hg : g < 384) :
    b4Comp (b4Comp h g) (b4Inv g) = h := by
  apply b4_eq_of_actVert_eq _ _ (b4Comp_lt _ _ (b4Inv_lt g hg) (b4Comp_lt h g hg hh)) hh
  intro v hv
  rw [b4ActVert_comp _ _ v (b4Comp_lt h g hg hh) (b4Inv_lt g hg) hv,
      b4ActVert_comp h g _ hh hg (b4ActVert_lt16 _ v (b4Inv_lt g hg) hv),
      b4ActVert_right_inv g v hg hv]

theorem b4Comp_left_inv (h g : Nat) (hh : h < 384) (hg : g < 384) :
    b4Comp (b4Comp h (b4Inv g)) g = h := by
  apply b4_eq_of_actVert_eq _ _ (b4Comp_lt _ _ hg (b4Comp_lt h (b4Inv g) (b4Inv_lt g hg) hh)) hh
  intro v hv
  rw [b4ActVert_comp _ _ v (b4Comp_lt h (b4Inv g) (b4Inv_lt g hg) hh) hg hv,
      b4ActVert_comp h (b4Inv g) _ hh (b4Inv_lt g hg) (b4ActVert_lt16 g v hg hv),
      b4ActVert_left_inv g v hg hv]

theorem b4ActMask_eq_vloop (g m : Nat) :
    b4ActMask g m =
    ((if ((m >>> 0) &&& 1) == 1 then 1 <<< b4ActVert g 0 else 0) |||
     (if ((m >>> 1) &&& 1) == 1 then 1 <<< b4ActVert g 1 else 0) |||
     (if ((m >>> 2) &&& 1) == 1 then 1 <<< b4ActVert g 2 else 0) |||
     (if ((m >>> 3) &&& 1) == 1 then 1 <<< b4ActVert g 3 else 0) |||
     (if ((m >>> 4) &&& 1) == 1 then 1 <<< b4ActVert g 4 else 0) |||
     (if ((m >>> 5) &&& 1) == 1 then 1 <<< b4ActVert g 5 else 0) |||
     (if ((m >>> 6) &&& 1) == 1 then 1 <<< b4ActVert g 6 else 0) |||
     (if ((m >>> 7) &&& 1) == 1 then 1 <<< b4ActVert g 7 else 0) |||
     (if ((m >>> 8) &&& 1) == 1 then 1 <<< b4ActVert g 8 else 0) |||
     (if ((m >>> 9) &&& 1) == 1 then 1 <<< b4ActVert g 9 else 0) |||
     (if ((m >>> 10) &&& 1) == 1 then 1 <<< b4ActVert g 10 else 0) |||
     (if ((m >>> 11) &&& 1) == 1 then 1 <<< b4ActVert g 11 else 0) |||
     (if ((m >>> 12) &&& 1) == 1 then 1 <<< b4ActVert g 12 else 0) |||
     (if ((m >>> 13) &&& 1) == 1 then 1 <<< b4ActVert g 13 else 0) |||
     (if ((m >>> 14) &&& 1) == 1 then 1 <<< b4ActVert g 14 else 0) |||
     (if ((m >>> 15) &&& 1) == 1 then 1 <<< b4ActVert g 15 else 0)) := rfl

private theorem bit_eq_if_testBit (n k : Nat) :
    ((n >>> k) &&& 1) = if n.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (n / 2 ^ k) % 2 with
  | zero => simp
  | succ j =>
    cases j with
    | zero => simp
    | succ _ => omega

theorem bit_b4ActMask (g m : Nat) (hg : g < 384) (u : Nat) (hu : u < 16) :
    ((b4ActMask g m >>> b4ActVert g u) &&& 1) = ((m >>> u) &&& 1) := by
  have hbit_shift : ∀ (a b : Nat), (((1 <<< a) >>> b) &&& 1) = if a = b then 1 else 0 := by
    intro a b
    rw [bit_eq_if_testBit, Nat.testBit_shiftLeft]
    by_cases hab : a = b
    · subst hab; simp [Nat.testBit]
    · by_cases hle : a ≤ b
      · cases hd : b - a with
        | zero => omega
        | succ k =>
          simp only [hab, ↓reduceIte, hle, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ≤ 2 ^ (k + 1) := by
            have : 1 ≤ k + 1 := by omega
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) this
          have hdiv : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
          rw [hdiv]; rfl
      · simp [hab, hle]
  have hor : ∀ (x y k : Nat), (((x ||| y) >>> k) &&& 1) = (((x >>> k) &&& 1) ||| ((y >>> k) &&& 1)) := by
    intro x y k
    rw [bit_eq_if_testBit, bit_eq_if_testBit, bit_eq_if_testBit, Nat.testBit_or]
    cases x.testBit k <;> cases y.testBit k <;> rfl
  have hterm : ∀ (v : Nat), v < 16 →
      (((if ((m >>> v) &&& 1) == 1 then 1 <<< b4ActVert g v else 0) >>> b4ActVert g u) &&& 1) =
      if v = u then ((m >>> u) &&& 1) else 0 := by
    intro v hv
    by_cases hvu : v = u
    · subst hvu; simp only [↓reduceIte]
      have hlt := and_one_lt2 (m >>> v)
      cases hb : ((m >>> v) &&& 1) with
      | zero =>
        change ((0 >>> b4ActVert g v) &&& 1) = 0
        simp only [Nat.zero_shiftRight, Nat.zero_and]
      | succ k =>
        cases k with
        | zero =>
          change (((1 <<< b4ActVert g v) >>> b4ActVert g v) &&& 1) = 1
          rw [hbit_shift]; simp only [↓reduceIte]
        | succ _ => exact False.elim (by omega)
    · have hne : b4ActVert g v ≠ b4ActVert g u := fun he => hvu (b4ActVert_inj g hg v u hv hu he)
      simp only [hvu, ↓reduceIte]
      cases ((m >>> v) &&& 1) == 1 with
      | false =>
        change ((0 >>> b4ActVert g u) &&& 1) = 0
        simp only [Nat.zero_shiftRight, Nat.zero_and]
      | true =>
        change (((1 <<< b4ActVert g v) >>> b4ActVert g u) &&& 1) = 0
        rw [hbit_shift]; simp only [hne, ↓reduceIte]
  rw [b4ActMask_eq_vloop]; simp only [hor]
  rw [hterm 0 (by decide), hterm 1 (by decide), hterm 2 (by decide), hterm 3 (by decide),
      hterm 4 (by decide), hterm 5 (by decide), hterm 6 (by decide), hterm 7 (by decide),
      hterm 8 (by decide), hterm 9 (by decide), hterm 10 (by decide), hterm 11 (by decide),
      hterm 12 (by decide), hterm 13 (by decide), hterm 14 (by decide), hterm 15 (by decide)]
  match u with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp
  | _ + 16 => exact False.elim (by omega)

theorem b4ActMask_lt (g x : Nat) (hg : g < 384) : b4ActMask g x < 65536 := by
  have hpow : ∀ u : Fin 16, 2 ^ u.val < 2 ^ 16 := by decide +kernel
  have hs_lt : ∀ v : Nat, v < 16 → (if ((x >>> v) &&& 1) == 1 then 1 <<< b4ActVert g v else 0) < 2 ^ 16 := by
    intro v hv; split
    · have hlv := b4ActVert_lt16 g v hg hv
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact hpow ⟨b4ActVert g v, hlv⟩
    · decide
  change b4ActMask g x < 2 ^ 16
  rw [b4ActMask_eq_vloop]
  repeat first | apply Nat.or_lt_two_pow | exact hs_lt _ (by decide)

theorem eq_of_bits16 (x y : Nat) (hx : x < 65536) (hy : y < 65536)
    (hb : ∀ k < 16, ((x >>> k) &&& 1) = ((y >>> k) &&& 1)) : x = y := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 16
  · have h1 := bit_eq_if_testBit x k
    have h2 := bit_eq_if_testBit y k
    have h3 := hb k hk
    rw [h1, h2] at h3
    cases hx' : x.testBit k <;> cases hy' : y.testBit k <;> simp [hx', hy'] at h3 ⊢
  · have hp : 65536 ≤ 2 ^ k := by
      change 2 ^ 16 ≤ 2 ^ k
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hx0 : x >>> k = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hp)
    have hy0 : y >>> k = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hy hp)
    simp [Nat.testBit, hx0, hy0]

theorem b4ActMask_comp (g2 g1 m : Nat) (h2 : g2 < 384) (h1 : g1 < 384) :
    b4ActMask (b4Comp g2 g1) m = b4ActMask g2 (b4ActMask g1 m) := by
  apply eq_of_bits16 _ _ (b4ActMask_lt _ _ (b4Comp_lt g2 g1 h1 h2)) (b4ActMask_lt _ _ h2)
  intro k hk
  let u := b4ActVert (b4Inv g1) (b4ActVert (b4Inv g2) k)
  have hu2 : b4ActVert (b4Inv g2) k < 16 := b4ActVert_lt16 _ _ (b4Inv_lt g2 h2) hk
  have hu : u < 16 := b4ActVert_lt16 _ _ (b4Inv_lt g1 h1) hu2
  have hk1 : b4ActVert g1 u = b4ActVert (b4Inv g2) k := b4ActVert_right_inv g1 _ h1 hu2
  have hk2 : b4ActVert g2 (b4ActVert g1 u) = k := by rw [hk1]; exact b4ActVert_right_inv g2 k h2 hk
  have hk_comp : b4ActVert (b4Comp g2 g1) u = k := by rw [b4ActVert_comp g2 g1 u h2 h1 hu, hk2]
  rw [← hk_comp, bit_b4ActMask (b4Comp g2 g1) m (b4Comp_lt g2 g1 h1 h2) u hu]
  rw [hk_comp, ← hk2, bit_b4ActMask g2 (b4ActMask g1 m) h2 (b4ActVert g1 u) (b4ActVert_lt16 g1 u h1 hu)]
  rw [bit_b4ActMask g1 m h1 u hu]

/-! ## Section 2: `fsum` Bijection Invariance, `popcount16` & `B_4`-Average Invariance -/

theorem fsum_single (n j : Nat) (hj : j < n) (v : Int) :
    fsum n (fun i => if i = j then v else 0) = v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [fsum]
    by_cases hjk : k = j
    · subst hjk
      have hz : fsum k (fun i => if i = k then v else 0) = 0 := by
        have h0 : fsum k (fun i => if i = k then v else 0) = fsum k (fun _ => 0) := by
          apply fsum_congr; intro i hi
          have hne : i ≠ k := by omega
          simp [hne]
        rw [h0]
        clear h0
        induction k with
        | zero => rfl
        | succ m ihm => simp [fsum, ihm]
      rw [hz]; simp
    · have hlt : j < k := by omega
      rw [ih hlt]; simp [hjk]

theorem fsum_bij (n : Nat) (σ τ : Nat → Nat)
    (hσ_lt : ∀ i < n, σ i < n) (hτ_lt : ∀ j < n, τ j < n)
    (hτσ : ∀ i < n, τ (σ i) = i) (hστ : ∀ j < n, σ (τ j) = j)
    (f : Nat → Int) :
    fsum n (fun i => f (σ i)) = fsum n f := by
  have h1 : fsum n (fun i => f (σ i)) = fsum n (fun i => fsum n (fun j => if j = σ i then f j else 0)) := by
    apply fsum_congr; intro i hi
    have hcongr : fsum n (fun j => if j = σ i then f j else 0) = fsum n (fun j => if j = σ i then f (σ i) else 0) := by
      apply fsum_congr; intro j _
      by_cases hj : j = σ i
      · subst hj; rfl
      · simp [hj]
    rw [hcongr, fsum_single n (σ i) (hσ_lt i hi) (f (σ i))]
  rw [h1, fsum_swap]
  apply fsum_congr; intro j hj
  have h2 : fsum n (fun i => if j = σ i then f j else 0) = fsum n (fun i => if i = τ j then f j else 0) := by
    apply fsum_congr; intro i hi
    by_cases hij : i = τ j
    · subst hij; rw [hστ j hj]; simp
    · have hne : j ≠ σ i := by
        intro heq; apply hij; rw [heq, hτσ i hi]
      simp [hij, hne]
  rw [h2, fsum_single n (τ j) (hτ_lt j hj)]

theorem b4Avg_invariant (F : Nat → Int) (g m : Nat) (hg : g < 384) :
    fsum 384 (fun h => F (b4ActMask h (b4ActMask g m))) = fsum 384 (fun h => F (b4ActMask h m)) := by
  have hc : fsum 384 (fun h => F (b4ActMask h (b4ActMask g m))) =
      fsum 384 (fun h => F (b4ActMask (b4Comp h g) m)) := by
    apply fsum_congr; intro h hh
    rw [b4ActMask_comp h g m hh hg]
  rw [hc]
  exact fsum_bij 384 (fun h => b4Comp h g) (fun h => b4Comp h (b4Inv g))
    (fun h hh => b4Comp_lt h g hg hh)
    (fun h hh => b4Comp_lt h (b4Inv g) (b4Inv_lt g hg) hh)
    (fun h hh => b4Comp_right_inv h g hh hg)
    (fun h hh => b4Comp_left_inv h g hh hg)
    (fun h => F (b4ActMask h m))

theorem popcount16_eq_fsum (m : Nat) :
    (popcount16 m : Int) = fsum 16 (fun v => (((m >>> v) &&& 1 : Nat) : Int)) := by
  unfold popcount16
  simp only [fsum, Int.natCast_add]
  omega

theorem popcount16_b4ActMask (g m : Nat) (hg : g < 384) :
    popcount16 (b4ActMask g m) = popcount16 m := by
  suffices h : (popcount16 (b4ActMask g m) : Int) = (popcount16 m : Int) by omega
  rw [popcount16_eq_fsum, popcount16_eq_fsum]
  have hbij := fsum_bij 16 (b4ActVert g) (b4ActVert (b4Inv g))
    (fun v hv => b4ActVert_lt16 g v hg hv)
    (fun v hv => b4ActVert_lt16 (b4Inv g) v (b4Inv_lt g hg) hv)
    (fun v hv => b4ActVert_left_inv g v hg hv)
    (fun v hv => b4ActVert_right_inv g v hg hv)
    (fun w => (((b4ActMask g m >>> w) &&& 1 : Nat) : Int))
  rw [← hbij]
  apply fsum_congr; intro u hu
  rw [bit_b4ActMask g m hg u hu]

/-! ## Section 3: `B_4` Preserves `isQ3FreeQ4` -/

theorem bit_and_eq_self_of_bits (m f : Nat) (hf : f < 65536)
    (h : ∀ v < 16, ((f >>> v) &&& 1) = 1 → ((m >>> v) &&& 1) = 1) : (m &&& f) = f := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 16
  · cases hfk : f.testBit k with
    | false => simp
    | true =>
      have hfv : ((f >>> k) &&& 1) = 1 := by rw [bit_eq_if_testBit, hfk]; rfl
      have hmv := h k hk hfv
      have hmt : m.testBit k = true := by
        have hb := bit_eq_if_testBit m k; rw [hmv] at hb
        cases ht : m.testBit k with | true => rfl | false => rw [ht] at hb; simp at hb
      simp [hmt]
  · have hp : 65536 ≤ 2 ^ k := by
      change 2 ^ 16 ≤ 2 ^ k
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hf0 : f >>> k = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hf hp)
    simp [Nat.testBit, hf0]

theorem facet_contained_imp_bit (m f v : Nat) (h : (m &&& f) = f) (hfv : ((f >>> v) &&& 1) = 1) :
    ((m >>> v) &&& 1) = 1 := by
  have ht : (m &&& f).testBit v = f.testBit v := by rw [h]
  rw [Nat.testBit_and] at ht
  have hft : f.testBit v = true := by
    have hb := bit_eq_if_testBit f v; rw [hfv] at hb
    cases htf : f.testBit v with | true => rfl | false => rw [htf] at hb; simp at hb
  rw [hft, Bool.and_true] at ht
  rw [bit_eq_if_testBit, ht]; rfl

private def q3FacetAt (fi : Nat) : Nat :=
  match fi with
  | 0 => 0x5555 | 1 => 0xAAAA | 2 => 0x3333 | 3 => 0xCCCC
  | 4 => 0x0F0F | 5 => 0xF0F0 | 6 => 0x00FF | _ => 0xFF00

theorem b4ActMask_preserves_q3Free (g m : Nat) (hg : g < 384) (hfree : isQ3FreeQ4 m = true) :
    isQ3FreeQ4 (b4ActMask g m) = true := by
  have hfac : ∀ (g' : Fin 384) (fi : Fin 8),
      let f' := b4ActMask (b4Inv g'.val) (q3FacetAt fi.val)
      f' = 0x5555 ∨ f' = 0xAAAA ∨ f' = 0x3333 ∨ f' = 0xCCCC ∨
      f' = 0x0F0F ∨ f' = 0xF0F0 ∨ f' = 0x00FF ∨ f' = 0xFF00 := by decide +kernel
  have hno : ∀ (fi : Fin 8), (b4ActMask g m &&& q3FacetAt fi.val) ≠ q3FacetAt fi.val := by
    intro fi heq
    let f := q3FacetAt fi.val
    let f' := b4ActMask (b4Inv g) f
    have hsub : (m &&& f') = f' := by
      apply bit_and_eq_self_of_bits m f' (b4ActMask_lt _ _ (b4Inv_lt g hg))
      intro u hu hfu
      have hgu : b4ActVert g u < 16 := b4ActVert_lt16 g u hg hu
      have hbit_f : ((f >>> b4ActVert g u) &&& 1) = 1 := by
        have h1 := bit_b4ActMask (b4Inv g) f (b4Inv_lt g hg) (b4ActVert g u) hgu
        rw [b4ActVert_left_inv g u hg hu] at h1
        rw [← h1]; exact hfu
      have hbit_gm := facet_contained_imp_bit (b4ActMask g m) f (b4ActVert g u) heq hbit_f
      rw [bit_b4ActMask g m hg u hu] at hbit_gm
      exact hbit_gm
    simp only [isQ3FreeQ4, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfree
    have hf := hfac ⟨g, hg⟩ fi
    change f' = 0x5555 ∨ f' = 0xAAAA ∨ f' = 0x3333 ∨ f' = 0xCCCC ∨
           f' = 0x0F0F ∨ f' = 0xF0F0 ∨ f' = 0x00FF ∨ f' = 0xFF00 at hf
    rcases hf with h | h | h | h | h | h | h | h <;> rw [h] at hsub
    · exact hfree.1.1.1.1.1.1.1 hsub
    · exact hfree.1.1.1.1.1.1.2 hsub
    · exact hfree.1.1.1.1.1.2 hsub
    · exact hfree.1.1.1.1.2 hsub
    · exact hfree.1.1.1.2 hsub
    · exact hfree.1.1.2 hsub
    · exact hfree.1.2 hsub
    · exact hfree.2 hsub
  simp only [isQ3FreeQ4, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨by simpa [q3FacetAt] using hno ⟨0, by decide⟩,
               by simpa [q3FacetAt] using hno ⟨1, by decide⟩⟩,
              by simpa [q3FacetAt] using hno ⟨2, by decide⟩⟩,
             by simpa [q3FacetAt] using hno ⟨3, by decide⟩⟩,
            by simpa [q3FacetAt] using hno ⟨4, by decide⟩⟩,
           by simpa [q3FacetAt] using hno ⟨5, by decide⟩⟩,
          by simpa [q3FacetAt] using hno ⟨6, by decide⟩⟩,
         by simpa [q3FacetAt] using hno ⟨7, by decide⟩⟩

/-! ## Section 4: Lower-Facet `B_3` Reduction (`255 → 21`) & `21 × 256` Coverage -/

def repAt (i : Nat) : Nat :=
  match i with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 6 | 4 => 7 | 5 => 15 | 6 => 22 | 7 => 23 | 8 => 24 | 9 => 25
  | 10 => 27 | 11 => 30 | 12 => 31 | 13 => 60 | 14 => 61 | 15 => 63 | 16 => 105 | 17 => 107 | 18 => 111 | 19 => 126
  | 20 => 127 | 21 => 278 | 22 => 279 | 23 => 280 | 24 => 281 | 25 => 282 | 26 => 283 | 27 => 286 | 28 => 287 | 29 => 300
  | 30 => 301 | 31 => 303 | 32 => 316 | 33 => 317 | 34 => 318 | 35 => 319 | 36 => 360 | 37 => 361 | 38 => 362 | 39 => 363
  | 40 => 366 | 41 => 367 | 42 => 382 | 43 => 383 | 44 => 384 | 45 => 385 | 46 => 386 | 47 => 387 | 48 => 390 | 49 => 391
  | 50 => 393 | 51 => 395 | 52 => 399 | 53 => 406 | 54 => 407 | 55 => 408 | 56 => 409 | 57 => 410 | 58 => 411 | 59 => 414
  | 60 => 415 | 61 => 424 | 62 => 425 | 63 => 426 | 64 => 427 | 65 => 428 | 66 => 429 | 67 => 430 | 68 => 431 | 69 => 444
  | 70 => 445 | 71 => 446 | 72 => 447 | 73 => 488 | 74 => 489 | 75 => 490 | 76 => 491 | 77 => 494 | 78 => 495 | 79 => 510
  | 80 => 828 | 81 => 829 | 82 => 831 | 83 => 854 | 84 => 855 | 85 => 856 | 86 => 857 | 87 => 858 | 88 => 859 | 89 => 862
  | 90 => 863 | 91 => 872 | 92 => 873 | 93 => 874 | 94 => 875 | 95 => 876 | 96 => 877 | 97 => 878 | 98 => 879 | 99 => 892
  | 100 => 893 | 101 => 894 | 102 => 895 | 103 => 960 | 104 => 961 | 105 => 963 | 106 => 965 | 107 => 966 | 108 => 967 | 109 => 975
  | 110 => 980 | 111 => 981 | 112 => 982 | 113 => 983 | 114 => 984 | 115 => 985 | 116 => 987 | 117 => 988 | 118 => 989 | 119 => 990
  | 120 => 991 | 121 => 1020 | 122 => 1021 | 123 => 1632 | 124 => 1633 | 125 => 1634 | 126 => 1635 | 127 => 1638 | 128 => 1639 | 129 => 1641
  | 130 => 1643 | 131 => 1647 | 132 => 1650 | 133 => 1651 | 134 => 1654 | 135 => 1655 | 136 => 1656 | 137 => 1657 | 138 => 1658 | 139 => 1659
  | 140 => 1662 | 141 => 1663 | 142 => 1680 | 143 => 1681 | 144 => 1683 | 145 => 1686 | 146 => 1687 | 147 => 1695 | 148 => 1712 | 149 => 1713
  | 150 => 1714 | 151 => 1715 | 152 => 1716 | 153 => 1717 | 154 => 1718 | 155 => 1719 | 156 => 1721 | 157 => 1723 | 158 => 1725 | 159 => 1727
  | 160 => 1776 | 161 => 1777 | 162 => 1778 | 163 => 1779 | 164 => 1782 | 165 => 1783 | 166 => 1785 | 167 => 1787 | 168 => 1910 | 169 => 1911
  | 170 => 1912 | 171 => 1913 | 172 => 1914 | 173 => 1915 | 174 => 1918 | 175 => 1919 | 176 => 1968 | 177 => 1969 | 178 => 1971 | 179 => 1972
  | 180 => 1973 | 181 => 1974 | 182 => 1975 | 183 => 1980 | 184 => 1981 | 185 => 1983 | 186 => 2016 | 187 => 2017 | 188 => 2018 | 189 => 2019
  | 190 => 2022 | 191 => 2023 | 192 => 2025 | 193 => 2027 | 194 => 2031 | 195 => 2032 | 196 => 2033 | 197 => 2034 | 198 => 2035 | 199 => 2038
  | 200 => 2039 | 201 => 2040 | 202 => 2041 | 203 => 2042 | 204 => 2043 | 205 => 2046 | 206 => 4080 | 207 => 4081 | 208 => 4083 | 209 => 4086
  | 210 => 4087 | 211 => 5736 | 212 => 5737 | 213 => 5738 | 214 => 5739 | 215 => 5742 | 216 => 5743 | 217 => 5758 | 218 => 5759 | 219 => 5761
  | 220 => 5763 | 221 => 5766 | 222 => 5767 | 223 => 5769 | 224 => 5771 | 225 => 5774 | 226 => 5775 | 227 => 5782 | 228 => 5783 | 229 => 5784
  | 230 => 5785 | 231 => 5786 | 232 => 5787 | 233 => 5790 | 234 => 5791 | 235 => 5801 | 236 => 5803 | 237 => 5804 | 238 => 5805 | 239 => 5806
  | 240 => 5807 | 241 => 5820 | 242 => 5821 | 243 => 5822 | 244 => 5823 | 245 => 5865 | 246 => 5866 | 247 => 5867 | 248 => 5870 | 249 => 5871
  | 250 => 5886 | 251 => 6014 | 252 => 6015 | 253 => 6017 | 254 => 6019 | 255 => 6023 | 256 => 6025 | 257 => 6027 | 258 => 6030 | 259 => 6031
  | 260 => 6038 | 261 => 6039 | 262 => 6040 | 263 => 6041 | 264 => 6042 | 265 => 6043 | 266 => 6046 | 267 => 6047 | 268 => 6057 | 269 => 6059
  | 270 => 6060 | 271 => 6061 | 272 => 6062 | 273 => 6063 | 274 => 6076 | 275 => 6077 | 276 => 6078 | 277 => 6079 | 278 => 6120 | 279 => 6121
  | 280 => 6122 | 281 => 6123 | 282 => 6126 | 283 => 6127 | 284 => 6142 | 285 => 6375 | 286 => 6383 | 287 => 6625 | 288 => 6627 | 289 => 6630
  | 290 => 6631 | 291 => 6633 | 292 => 6634 | 293 => 6635 | 294 => 6638 | 295 => 6639 | 296 => 6641 | 297 => 6643 | 298 => 6646 | 299 => 6647
  | 300 => 6648 | 301 => 6649 | 302 => 6650 | 303 => 6651 | 304 => 6654 | 305 => 7126 | 306 => 7127 | 307 => 7128 | 308 => 7129 | 309 => 7131
  | 310 => 7134 | 311 => 7135 | 312 => 7140 | 313 => 7141 | 314 => 7143 | 315 => 7148 | 316 => 7149 | 317 => 7150 | 318 => 7151 | 319 => 7164
  | 320 => 7165 | 321 => 7905 | 322 => 7907 | 323 => 7910 | 324 => 7911 | 325 => 7913 | 326 => 7915 | 327 => 7918 | 328 => 7919 | 329 => 7921
  | 330 => 7923 | 331 => 7926 | 332 => 7927 | 333 => 7929 | 334 => 7930 | 335 => 7931 | 336 => 7934 | 337 => 8177 | 338 => 8178 | 339 => 8179
  | 340 => 8182 | 341 => 8183 | 342 => 8184 | 343 => 8185 | 344 => 8186 | 345 => 8187 | 346 => 8190 | 347 => 15555 | 348 => 15559 | 349 => 15567
  | 350 => 15575 | 351 => 15579 | 352 => 15583 | 353 => 15830 | 354 => 15831 | 355 => 15834 | 356 => 15835 | 357 => 15838 | 358 => 15839 | 359 => 15853
  | 360 => 15855 | 361 => 15869 | 362 => 15870 | 363 => 16380 | 364 => 16381 | 365 => 27030 | 366 => 27031 | 367 => 27039 | 368 => 27071 | 369 => 27581
  | 370 => 27583 | 371 => 27606 | 372 => 27607 | 373 => 27615 | 374 => 27645 | 375 => 28662 | 376 => 28663 | 377 => 28665 | 378 => 28667 | 379 => 32766
  | _ => 0

def q3RepAt (i : Nat) : Nat :=
  match i with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 6 | 4 => 7 | 5 => 15 | 6 => 22
  | 7 => 23 | 8 => 24 | 9 => 25 | 10 => 27 | 11 => 30 | 12 => 31 | 13 => 60
  | 14 => 61 | 15 => 63 | 16 => 105 | 17 => 107 | 18 => 111 | 19 => 126 | 20 => 127
  | _ => 0

def listEqAt : Nat → List Nat → Bool
  | _, [] => true
  | i, x :: xs => Nat.beq (repAt i) x && listEqAt (i + 1) xs

theorem listEqAt_sound : ∀ (xs : List Nat) (i0 : Nat), listEqAt i0 xs = true →
    ∀ k, i0 ≤ k → k < i0 + xs.length → repAt k ∈ xs
  | [], _, _, _, hlo, hhi => by simp at hhi; omega
  | x :: xs, i0, h, k, hlo, hhi => by
    simp only [listEqAt, Bool.and_eq_true] at h
    by_cases hk : k = i0
    · subst hk; rw [Nat.eq_of_beq_eq_true h.1]; exact List.Mem.head xs
    · simp only [List.length_cons] at hhi
      exact List.Mem.tail x (listEqAt_sound xs (i0 + 1) h.2 k (by omega) (by omega))

theorem repAt_eq_list : listEqAt 0 q4VQ3OrbitReps = true := by decide +kernel

theorem repAt_mem (k : Nat) (hk : k < 380) : repAt k ∈ q4VQ3OrbitReps := by
  apply listEqAt_sound q4VQ3OrbitReps 0 repAt_eq_list k (Nat.zero_le k)
  rw [q4VQ3OrbitReps_length]; omega

def isB3InB4 (g : Nat) : Bool :=
  Nat.blt g 384 && Nat.blt (g / 24) 8 && Nat.beq (s4Perm (g % 24)).2.2.2 3

theorem b3_fixes_low_byte (g m : Nat) (hb3 : isB3InB4 g = true) :
    (b4ActMask g m) &&& 255 = b4ActMask g (m &&& 255) := by
  have hlt : g < 384 := by simp only [isB3InB4, Bool.and_eq_true] at hb3; exact nat_lt_of_blt hb3.1.1
  have hfix : ∀ (g' : Fin 384), isB3InB4 g'.val = true →
      (∀ v : Fin 8, b4ActVert g'.val v.val < 8) ∧
      (∀ v : Fin 8, 8 ≤ b4ActVert g'.val (v.val + 8)) := by decide +kernel
  have hinv_b3 : isB3InB4 (b4Inv g) = true := by
    have hi : ∀ g' : Fin 384, isB3InB4 g'.val = true → isB3InB4 (b4Inv g'.val) = true := by decide +kernel
    exact hi ⟨g, hlt⟩ hb3
  have hfi := hfix ⟨b4Inv g, b4Inv_lt g hlt⟩ hinv_b3
  have hlt1 : ((b4ActMask g m) &&& 255) < 65536 := by
    have : ((b4ActMask g m) &&& 255) ≤ 255 := Nat.and_le_right; omega
  apply eq_of_bits16 _ _ hlt1 (b4ActMask_lt g (m &&& 255) hlt)
  intro k hk
  let u := b4ActVert (b4Inv g) k
  have hu : u < 16 := b4ActVert_lt16 _ _ (b4Inv_lt g hlt) hk
  have hku : b4ActVert g u = k := b4ActVert_right_inv g k hlt hk
  by_cases hk8 : k < 8
  · have hu8 : u < 8 := hfi.1 ⟨k, hk8⟩
    have h255 : ∀ j : Fin 8, (255 : Nat).testBit j.val = true := by decide +kernel
    have hand1 : (((b4ActMask g m &&& 255) >>> k) &&& 1) = ((b4ActMask g m >>> k) &&& 1) := by
      rw [bit_eq_if_testBit, bit_eq_if_testBit, Nat.testBit_and, h255 ⟨k, hk8⟩, Bool.and_true]
    have hand2 : (((m &&& 255) >>> u) &&& 1) = ((m >>> u) &&& 1) := by
      rw [bit_eq_if_testBit, bit_eq_if_testBit, Nat.testBit_and, h255 ⟨u, hu8⟩, Bool.and_true]
    rw [hand1, ← hku, bit_b4ActMask g m hlt u hu, bit_b4ActMask g (m &&& 255) hlt u hu, hand2]
  · have hu8 : 8 ≤ u := by
      have h8 := hfi.2 ⟨k - 8, by omega⟩
      have he : (k - 8) + 8 = k := by omega
      rw [he] at h8; exact h8
    have h0a : (((b4ActMask g m &&& 255) >>> k) &&& 1) = 0 := by
      have hle : (b4ActMask g m &&& 255) ≤ 255 := Nat.and_le_right
      have hdiv : (b4ActMask g m &&& 255) >>> k = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))))
      simp [hdiv]
    have h0b : (((m &&& 255) >>> u) &&& 1) = 0 := by
      have hle : (m &&& 255) ≤ 255 := Nat.and_le_right
      have hdiv : (m &&& 255) >>> u = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))))
      simp [hdiv]
    rw [h0a, ← hku, bit_b4ActMask g (m &&& 255) hlt u hu, h0b]

def loWitWord : Nat := 0x28a8a241e90a1e1e9691e18a8a182460799989079818786180a60a121e9c91e98aa92018b08a70ea89921cb471f949071e149659808a8a0c246279b189298c1cae7211492908226c6140e907181678519889078c187a6188a62712149c59888aa70c167a51b089268c12b04940490a0624689861ca878f18987151498906a23c71996906128e78518087878d9880713949e61a0a6859a08b070d968068d92aa51b88984928496906223671b169270f169868f12a888620185940c905928c7849806786120e48518887a51a0880492049c5920c48498867a49a068041a02a8a0026009021c909009c9688316a87831c2460e143860c943239808609001c9c88196aa88016b08000ca87031a0c58e129058c927831806607819c1e608143e7019a06588129260216082820850503923220e046660c143038c086258c127a30c06625021230208046c482100818802907801c187001a00606943c586929860096025031238280884a20c8460606143658612803860868306066850092184809002206843c186827860016005019220500121a48010003800c00202060820086021030260280084820c0430206043618602482000600101823010002180800000

def chkLo255 (lo : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, w =>
    let g := w &&& 511
    let ri := (w >>> 9) &&& 31
    isB3InB4 g && Nat.blt ri 21 && Nat.beq (b4ActMask g lo) (q3RepAt ri) &&
    chkLo255 (lo + 1) k (w >>> 14)

theorem chkLo255_sound : ∀ (cnt lo w : Nat), chkLo255 lo cnt w = true →
    ∀ x, lo ≤ x → x < lo + cnt → ∃ g ri, isB3InB4 g = true ∧ ri < 21 ∧ b4ActMask g x = q3RepAt ri
  | 0, _, _, _, _, hlo, hhi => False.elim (by omega)
  | k + 1, lo, w, h, x, hlo, hhi => by
    simp only [chkLo255, Bool.and_eq_true] at h
    by_cases hx : x = lo
    · subst hx
      exact ⟨w &&& 511, (w >>> 9) &&& 31, h.1.1.1, nat_lt_of_blt h.1.1.2, Nat.eq_of_beq_eq_true h.1.2⟩
    · exact chkLo255_sound k (lo + 1) (w >>> 14) h.2 x (by omega) (by omega)

theorem chkLo255_ok : chkLo255 0 255 loWitWord = true := by decide +kernel

def chkHi256 (loRep hi : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, w =>
    let m := loRep + 256 * hi
    let g := w &&& 511
    let idx := (w >>> 9) &&& 511
    (if isQ3FreeQ4 m then Nat.blt g 384 && Nat.blt idx 380 && Nat.beq (b4ActMask g m) (repAt idx) else true) &&
    chkHi256 loRep (hi + 1) k (w >>> 18)

theorem chkHi256_sound : ∀ (cnt loRep hi w : Nat), chkHi256 loRep hi cnt w = true →
    ∀ h, hi ≤ h → h < hi + cnt → isQ3FreeQ4 (loRep + 256 * h) = true →
      ∃ g, g < 384 ∧ b4ActMask g (loRep + 256 * h) ∈ q4VQ3OrbitReps
  | 0, _, _, _, _, _, hlo, hhi, _ => False.elim (by omega)
  | k + 1, loRep, hi, w, hc, h, hlo, hhi, hfree => by
    simp only [chkHi256, Bool.and_eq_true] at hc
    by_cases hh : h = hi
    · subst hh; have h1 := hc.1; simp only [hfree, ↓reduceIte, Bool.and_eq_true] at h1
      refine ⟨w &&& 511, nat_lt_of_blt h1.1.1, ?_⟩
      rw [Nat.eq_of_beq_eq_true h1.2]
      exact repAt_mem _ (nat_lt_of_blt h1.1.2)
    · exact chkHi256_sound k loRep (hi + 1) (w >>> 18) hc.2 h (by omega) (by omega) hfree

def witQ3_0 : Nat := 0x29680a5401f500a4e01f56094e019680a480252007c98195007c801938064800b200a4201f5c094e8196a09500197008d700f6809c201d74074f81550074e0155605c8009680a3c0252207cb0195209bc01d6e07510155209380232c064400f5007480173805498095007bc0193a064880b2207420155c05c88096a073c0173a054b0095206bc0137004c4005500a360252809b601d6807bf019580745015580936822fc074981750064280f3805480093807bd8194007438155e064a00b2805ca00970073d8174006bd8136a054b8095804c2805560936022f6074b01752073f0175806bf0136808b6020d805c400d5005c280d3804c800738064200f0805488093a054a0094004c20055c05c200d0804c88073a04ca00740044a003680a30026c0093201d50093081d5608b30176807b301ce4063e014f8063c814f203c800920093001d5c08b18176a08b001770083000d68073301acc05be0135005bc8133803480072007b181cde0638014fe073181ac605b8013520632016c802b2009100533812f2023e00526063c014f003bc0092205bc0133a033c007220532012f002380052c04b2010c801b80035007b001cd8073001ac00636814fc05b6813580630816c20533012f802b08090a023c805200636014f605b60134003b6009280336007280530812d804b0810c20236804fc01b6803380630016c00531812e00530012da04b0010c003b000cc00232006c80230806c201330032002b000908023c004f00236004f601b6003080230006c00131802f00130002d800b000000
def witQ3_1 : Nat := 0x9ec0273209ac8273089ac22633096cc243308ecc2233886ce2233086cc203307ed2273009ac02631896c62630096c02530092c0233308acc2133882ce2133082cc1f3307ad2243188ec62232086c8233188ac62132082c81e32076c81a32062b11d33872ce19b385eb12231886c6203187ed32131882c61f3187ad31d32072c819b205eb71c3206ec8193205ab1243008ec0233008ac02230886c22130882c21e30876c21d33072cc1a30862ab19b305eab2230086c02130082c0203007ed51f3007ad51d30872c21c3086ec219b085eb5193085aab1e30076c01d31872c61d30072c01c3006ec01b3006ac018b2060c818b0860c217b305cd21a30062a919b185ea919b005eaf193005aa918b0060c017b185cd317b005cd516b0058c915b0054c014b2050c814b0850c213b304ccc11b3044cc0fb383c870fb303c850d160305814b0050c013b184cc613b004cc012b0048c010b3040cc0f3383ace0f3303acc0c9602e5811b1844c60fb203c8110b1840c60f3203ac80e32036c8061a416690d33832ce051bc12590fb183c7f0d14830520f3183ac60c9482e520d32032c8051a412530c3202ec8049a4107111b0044c010b0040c00fb083c7b0f3083ac20e30836c20d33032cc0618c1663051b412580fb003c790f3003ac00d130304c0c9302e4c0d30832c20c3082ec20518c124d0498c10700e30036c00d31832c60d30032c00c3002ec00b3002ac0039a40c690398c0c630210006280618416610519c125205184124c04984106a039840c61020e80622020d0061c010480200
def witQ3_2 : Nat := 0xf4d83d300f2c03c368ecda3bb68eada3c308eec23b308eac236b08d8ab3624cd2933c360ecd83bb60ead838b60ded838360dcd83a308e6d839b08e4c236368d4da35b68d0ab3c300eec03b300eac03a300e6da39b00e4c038b00e0c037b00dcc036308d6c235308d09336b00d8a936244d29136360d4d835b60d0a936300d6c035300d09134b00d0d834300cec333360c8d832b60c6d82d368b09d2cb68ae9d31368c0da30b68beda222d474b8212d470b82d360b0972cb60ae972a36080d529b607cd52c360acd82bb60aad8202d466d71f2d464d131360c0d830b60bed82c368acda2bb68aada2f360b8d82eb60b6d821ad472b820ad46eb8222bc74b2212bc70b2202bc66d51f2bc64cb21abc72b220abc6eb21fabc5ed51eabc5ac933300cac032300c6c031308c2c230308bec22d308b2c22c1b4ae6d2221484851d160705831300c2c030300bec02f300bac02e300b6c02c308aec22b308aac221a1482851c9606e582d300b2c02c19cae672c300aec02b300aac02a300a6c0200547c15202147c851985c6411221fc847f1d1487052219fc827f1c9486e52201fc7c7f19854640b1f9fc7a7f178545a0929300a2d828b00a0c0119ec427b111ec407b1198c44631098c40630798c1c7b0718c1a33119e44279111e440790e130345a0d930325a0f8d43c4c0f0d43a350613414760593412701198444611098440610f8d03c4d0f0d03a340e0d036340d0a8322a060d41635050581210079841c79071841a3106130147405930126a060d0163405050120a02810081c020100400
def witQ3_3 : Nat := 0x14b0853b19470853b01470e53301430852b0148c051b1944c651b0144c050b0140c146c210f0845c210b0845c390b0e44c20fd60464210d0845421090845439090e44420fb664fb1937084eb192f084f31933084e3192b084db1934c64bb192cc64cb1930c64ab1928c7312a4b0ac2f2a48703302a4acac2e2a4733630aa4aeac2eaa483032faa4aaac2daa46f304fb01370e4f301330e4eb012f0e4e3012b0e4db0134c04cb0130c04bb012cc04ab0128c1312bcb0b2302bcacb22f2bc87052e2bc733730abcaeb22fabcaab22eabc83052dabc6f3149b012508492452091491e52097489e51f084930122c0483191e91483011e7947b011cc114aa442ba13aa43cba13abc3cbc12aa43336142a440ba132a43b03132bc3b05122a42f3046b0118c045b1914c645b0114c044b0110c043b010cc042b1908c642b0108c03f100fa4641b01010841318fd0841300fd0e40b00f90840300fec03f318fac63f300fac03e300f6603119cc2672f19cba673019cbe672e19cb6672c0e8ae3a2185482152b0e8aa3a1c85c6e111e24474911b24462941da4472911aa4460dd1d1fc7091189485e8a1c9fc6e911802c5c0931184c26130184be612f184ba612e184b6612c0d0ae342b0d0aa342184c82131c8586e101e1e474971d9e472971b1e4629a1a9e460e31d1e470791c9e46e79189305e5a180145c031498450611399c4c67139844c61129844861108a8402a0f0b03a150f0a83a130c8582e10091841cba089c8167c089081682080640c49070a81a12058281231058101219030040600
def witQ3_4 : Nat := 0x19ac06631996c66630196c06530192c0643018ec0633198ac6633018ac06230186c1613017ea960b197aa960b017aaf6030176a95fb017cc05eb1978c65eb0178c05db0174c15cb19707f5b1fd687f5c3196ec65a9fd667f5b3196ac659319627f5a31966c658b1960c73c244e89138a44d8943ba44e6ac38244d6dd3b244e69137a44d4c53aa44e49137244d0c35cb0170795c3016ec05b1e568795a9e566795b3016ac05a30166c059301627958b0160c13c25ce8973ba5ce6b238a5cd89a3825cd6e33b25ce6973aa5ce49737a5cd4cb3725cd0c94f9e53c794d9fd327f4d9e532794d1e530794e9e538794b9fd2a7f4b9e52a794b1e52878272a48cba262a484ba262bc84bc252a47cba26aa48aba25aa482ba25abc82bc24aa47ab457b015cc056b1958c656b0158c055b0154c054b0150c0439050c41439010c4040100fe284698518614599d1467459851461449851061439850c614299d08674298508613f0b8fa283319cca67310e8c23a3219cc667300e8be3a2d0e8b23a2205484152c0b4ae2d1d05c7011241fc8c7f1e148745c239fc8a7f1d948725c2214884521a02c660b2194882521882c5e0933184ca6132184c661310d0c234300d0be342d0d0b2342c0acae2b2204c84131d0587010241e48c79239e48a791e130745a1d930725a22130844c21930824c1a0146605188145e03159845461148e8503a148d05034138a84c2a118a8442a0f8543c150f84c3c130d05830100a1842649090881c31090701c37088641649078481c1206028140a060101404038040800
def witQ3_5 : Nat := 0x1a508693c1a0f069361a0f668b619f0869301a2c0683199ef0683019ed867b019c600000190a9662a58ca9662bd8caf652a588a966aa58ea965aa58aa965abd8aaf64aa586a8000019891642458c9166a45969163a458a91661fd9491631fd8891659fd9291629fd869000000f0ac3c250dac53d2a4ecac3ba50d8dd3d244eeac3b250d8c53ca44eaac3aa50d2c3000019897669e59697641e58c97639e58a97661e59479659e59279631e58879629e5867800000f0b23d2bcecb23c268dacb3ba68d8e33d25ceeb23ca5ceab23b268d8cb3aa68d2c9000014e9752a454691529e54697521e54497539e54c79519fd4291519e54279511e540780000090ba272b088ba272c888bc262e880ba27aa48eba26ab086ba26ac886bc25ae87eb4000019a616619d9667661859661651859261641858e616319d8a67631858a61621858660000014aa95399d46a95398546af5318542a95298548615199d446751985446150985406000000f47f3c148ec523d19cf2673b948ea523c0e8ee3a3682cd8233b0e8ea3a3602cd209000009c9424228888a27a449a9423a28868a27148988a22170808a26948968a219707e8400000f4793d184f2613c130ec4c3b930ea4c3c0d0ee343b0d0ea3436814d81d36014d203000009c9a279e49a9a24168888c23968868c27130985a26930965a22168805a219687e54000009e61270e89a3a270d09a34260a8962a240a88e2a220b0862c220a8862a200a87e240000028490a0c41e310a0641e370906418490a00424010781c1831078041819060040a00
def witQ3_6 : Nat := 0x1f4c07cb21f0c87cb09f0c27bb31ed627a331e6cc78339dece78331decc7634942c17cb01f0c07bb19ed637bb01ed657ab01ab6279331e2cc77339db3d77331db4375b4911097a319e6c678321dec879319e2c677321db3c75321d2c871321c2c874339cece703512ac778319dec67634d42c377319db4975b4d110b74321cec8703592acd73321cb116fb40b6a87a301e6c079301e2c078309dec277309db4275309d2c274331cecc71309c2c2703492ac178301dec077301db487635542c975b55111174309cec273309cb0b7035d2acf6fb44b6ae75301d2c074319cec674301cec073301cb0972301c6c06f321ba506f309ba4a6e3491ec171301c2c07034d2ac3703552ac96fb2cb6b46f301ba486e34d1ec36e3551ec96db2448a86d301b2c06c321aec86c309aec26b331aacc56901584045905144145901144041118fc466c301aec06b319aac66b301aac06a301a6a8559015440449051041449011040408a0f860568e9583a458ed143b558e9543a448ed103b320b4c62d238548a15300bcbe2f1d8447211458e9143a41110fc44448e9103a40888f862300b4be2d1d82c720b2e0b4b62d1a8246009568d15834558d15434458d51435448d51035320acc62b300b8be2e2384c8a131d8407210458d11434448d1103441108fc4240870f81c300acbe2b2e0acb62b1d81472051a80c6003320a8c62a300b0be2c300a8be2a2e0a8b62a288a8a0121105440151104c40130d8403210238488a121d828720a1d81072041a80460011104840120d828320a0d81032040a8000c00
def witQ3_7 : Nat := 0x238c08db2234c88db0a34c28cb3230cc8ab3228cc88b3a20ce88b3220cc86b4988c18db0234c08cb1a30c68cb0230c08bb022ca889b3224cc87b3a1cce87b321ccc8634976c18ab1a28c688b2220c889b1a24c687b221cc885b2214c881b22045084b3a10ce80b5162c788b1a20c686b4d88c387b1a1cc68634d76c384b2210c880b5962cd83b220cc880340dc908ab0228c089b0224c088b0a20c287b0a1cc285b0a14c284b3210cc81b0a044a80b4962c188b0220c087b021cc086b5588c98635576c984b0a10c283b0a0cc280b5d62cf80344dc9685b0214c084b1a10c684b0210c083b020cc082b0208c07fb21c2507fb09c24a7f3492c7881b02044880b4d62c380b5562c98032cdc9c7fb01c2487f34d2c7a7f3552c807eb2492a87e301f6c06d1a5b2696d18db2636c101ae40579015c40469051841469011840418a100286d185b2616c0e9ae3a6c0d1ae346b0a9aa2a568b9582e458bd142f458b9142e410a0fc28578e95c3a468ed183b568b1582c458b5142d330b4ca2d240548c15310bcc22f1e0447411468e9183a418890022458b1142c41088fc22310b4c22d1e02c740b2f0b4ba2d1b0246209578d15c34568a9582a468d51835458ad142b330acca2b310b8c22e2404c8c131e0407410468d11834458a9142a41871001c41070fc1c310acc22b2f0acba2b1e01474051b00c6203330a8ca2a310b0c22c310a8c22a2f0a8ba2a29048a2121185442151184c42130e0403410240488c121e028740a1e01074041b00462011184842120e028340a0e01034040b0000e00
def witQ3_8 : Nat := 0x2076981d4d655581d65655b80d64df7a8f369c5697fd4d2f6c7fd652f727f56497628f301ff697154d2f55715652f5b70564bb628eb01bd696f54d21556f565215b6e5644d6281a06029f59284df4b81205637258c60d54b71205c09f4ba84bb3370a052b724b29c833c7fa05fc9f4bc60973370d652d654ac6083256f205b89f482844d336ea051f7247c603b25819ee029d811ed636c59280df4d58c64d54d711edc09d709ed2b6c4ba80bb354b29883427f9edfc9d70d4d2d634bc6497354ac64832b6f1edb89d6e9ed1f6c482804d3547c643b2b809ee007b58a84dd4b58a80dd4d58280d17a701edbe7b4aa84b7334aa80b7354a2986f097f1edfa484b35892f34b35c92f94a35c7af96e1edb64847a8448f347a8048f9473442ea88198604618099d635580985635b80184dd7a7f985c3697f19d2d327f1852d347e980930971185c2617019d2b55701852b5b6f984b7626f185ba616e19d1f556e1851f5b6d9804909590e9625337974d48f588e9603a37174d14b4b94d2a532591482714b0552815248847a3f4b8e92c442e91482e84a8e928442d9146ef3480e91e53131143a71478e91c0b120842e92590d1624d588d160343796cd48e3716cd14d4b9352a4d4b04d28132590c82702486c7a3d4b8d12c424a8d128422e90c82e92d90c6ef9480d11e4d478d11c051310c3a701206c2e98378a8dc2a350b0d05d350a8d05b340a8ce122e848b6122088c6e21208746e1b1e86c5a60258489201208287a07208107a011b8045a481304848010e8282e200e8102e1a0b8001000
def witQ3_9 : Nat := 0x260c097b1a5cc697b025cc096b02590995b0254c094b19df0494b01df029430544d993b024cc092b1a493392b02493591b020ca89130242c090319cf3290301cf348fb0530f788a061e81632857aa1882061c8162a85790678205dc8151a8514a777a05db025129d08df8494e0e535a23cead08414e0c5359a3ce4d07414dcc534ca3cbee87394dcb2a4c224aa92889ee1e7b881ee1c7b632817aa062a817907781eddc7b779eddb0451a8114a65129908d9849360e4d841360c4d5a238ead159a38e4d174135cc4d73935cb244ca38bee94c220aa98869ee187b6228576a16228176a061a8174e9761edd67b50a85108950a81108850220fa7880936004858a3cdccd58a38dccf5835cd09c70135be484aa3cb6e54aa38b6e74a2206ea88598614618499e1067849861061839860c618298608617f8e9c2e27f8d1c2dc7f0912cd975185d2617419dce6774185ce6173185caa872185c6616f0e9bae26f0d1badc6e0911e605b0e96a3a3b174e65d5a0e9663a3a974e4774e85538152688c8a3f4b8552a1525884823f4d8e9344430914ae774c8e930442f914aad0490e922221408c403f480551e0b130843a3f5b0d16a345a0d166343b16ce65b3a96ce4764e84d38134b84d2a13268748a3d2586c823d4d8d134424c8d130423090cae762f90caa76490d1221c4804d1e0514074403d1306c3a3d388a8e02a360b0d645360a8d64334848d0122f048b8122188c722121874721b1f86c5e24260489401210287c07210107c011c0046401138484a010f02832200f010321a0c0001200
def witQ3_10 : Nat := 0x280daa03027ec09bb6a6a9d9b36a68b89f36a78da9eb6a76da97ae2210296ae18ad99f3027ac09e30276c09936a5d3598b6a1cb09d30272da9cb02709092ae2113491ae166f79bb026cc09a99e68529ab0268da9a30266d09930262c0971de1c56972e21d02961c578d99794a5a528834d8ac39714a592b8734d78c39294a46528435966cd9214a0d2a83340e4928a9ee267b8a1ee247b642817ea063a817ce97a1ede47b799ede27b52a811888522210c8885936125b85136105b5b238ecd15aa38e6d175135d05b74935ce5b4da38c2e94d220aee7889361e4d881361c4d632397a8e62a3978e978135dc4d77935da5651a39148851221087881936024e81315627a5935cdecf58b5cd4cf71135c04e709352a7a4ba38bae74b22082b08a9862861899862461888d22034878d21c34858d21434848aa102a818d204dc8089162607a185e66179185e261780d1de34770d1dab0750d1d234740a9ce2a710d1c234700912a60640e98e3a5f8e97c23630b18a2c5e8b178235b0b16a2c3b02ce60b59055621537824d409528e94822460890c22518b144224508908624d8b134223088cae214b8b12c222e88482565c8d1704d5c0d16e343c16ce8763b96ce6764f84d3c134d84d3213270748c3d2606c843d4f90936424f10932423110cb0763010cac7649815241c49015200514874423d1386c3c3d3c0a8ee2a3a050e61436848d84336048d41231048c0122c050ac1422074741b2006c661b2701098012301c84072201080011d0046601148104e011081c3c070f810341a0d0001400
def witQ3_11 : Nat := 0x2a0c0a7b1a9d63a7b029d65a6b023162a630296c0a531a773ca53027742a4b059309a43028f48a3319f148a3301f149a2b01af48a23028748a1319e30ba1301e311a098154a89f19e7a679914a5ce59e19e76679894a1d3c9d19e7252929de10849c99e70f7919c566909594a52db7834d46c395149df497734d15159114a40db7435932cd90949cf1773340beaa9f1867a619e1867661991325ce7989321d429d186724c9c98670f1929da1086919c166969593252e195131df487835546c97735515179113240e190931cf157435d32cf73344beb0939864c619299e48e59298648e7919860d09911864261901ddce84901d9ce868f9c130968f1a9fe48713152ec37132d2ec97032cbab48e9a9bc486f31520c36f32d20c96e3244cb48d98634618c99e30678c98630618b9862d09898aa242a878b21c2c878aa1c2a8609176607c985f0617b99ded157b985ed177a985aab4790a9e22a770b1db0b770a9db117589110a8660e9963a609157a45650e9923a6008d76235c0b16e153b82ce6215a855661538024d609539114644459110ac353089422244888fc624f08932223008cac3e4e0892a222e0847284660d19634650d192346090d7a4360075761d5c0a96e135a84d66133b814e61b3800cd60353909464253071421c459090a4244870fc684f071321c4e0712a1c30074ac1b2e06c72863d0a8f2123b850ea143b848ea1238048dc1232848c6122c850ae0b2c814ae052980c7c24278049a012381c86072380486011d80462481500450011101c3c1e110043c180d8001600
def witQ3_12 : Nat := 0x2b4c0acb1ab0c6acb02b0c0abb02aca8aab02a8c0a9b1aa47ea9b02a478a89819e6000002a061a799e9d15a79869d17a698630b4a61869661a519e76aaa518676b0a498192a80000280529b94a6a77a019e7e679b14a68d09f14a7852979de20569e94a7652969c58a7e000025e5c88b4d8cc39814a5c5c87b4d7ac39394a4a5c84b5968cd9314a48b683b40ea9200002804ca01867e619b9326a769b13268769f132784c9e932764c979da2054969c18a78000025e5a981325c5a88b558cc987b557ac9939324a5a9313248b484b5d68cf83b44ea980000260619799e5c67979865c619698658a8959865461949ddde56949d9de54941c1447800002064881b1564c381b2d64c980b2cde9c8f125c4487fb152e7a7fb2d2e807f32496b40000238618d8ea343a8d8d234348c8aa302a8a8aa282a888b2202c888aa202a86891886000001f4617c8e9f03a7c8d1f0347b8a9ecb47a0a9e62a780b1de2c780a9de2a760914260000019a3a6108d7e23660b1962c6088d7a235c85570153c02ce80b5b055681538824d809000014a22468890e22538894622458890a624f88936223108cb0214e8892e222f0848656000019a34660a9962a610757e1d608757a1d5c84d70135b04d68133c014e8053880cd803000014a1c53871461c468710e1c458710a1c4f871361c4e8712e1c31074b01b2f06c865400000f4123c050ec143c048ec1238848de1233048c8122d050b00b2d014b0052a00c8024000009c012401c88072400488011e00468011580452011181c3e07118043e010e0001800
def witQ3_13 : Nat := 0x2a76ca9d51a154b036a7b64a55519762b030a956c9ec119732aeb124d4293388f2f1b03627b66a55559763af361e765a15515962afb0a737b9cd296f24ae371d34390b88c709b0302956d9ec199733afb02737a9cd2d6f25af302856c79a955932ae312434274a0cc6f1ae9924d48933a0f2f3ae1f1d34990ba0c70bae192434874a24c6f3ad8c1c71171944a090a9932a24ca91319f6c9e9da5af99d9d98b62a5136924d9dc119324931c20e98921c0eb099e9d25ae19d9d18b6379b5548c978b550d119c96a46e19c1d1673d74b4534cf73b44aeaea5132924c9dc1993259c96e46f99c1d9673ca1132824c78a955524909c1cc9873a0cbef1931aa0e80921a8eb0b74b2d34c973b2caeb4909a9cc8073a24bef371b2522c96eb2440a8a98d2a434a88d19f54a50d67764a48d5933c9e85a7616968e58b32930424810838e0eaf1a50d27766a48d1933da10d1e365a08d1553c9c8ae7016918e5672490841cf43730e0bf099e8527614968858b339c8aa701491885672579855e215520250c5174845ce114d03cae7e9302a480a83880eaf390829cf4973080bf0b7482dce0b4d024ae8471825ba09488244090680d19e4c678d19c046590d8a4364875861d6584d92056284d86053c80cea1b3a80cd260659098a4264871861c561090cc955070fe685b815661c5981560053186cae3c2f86c70986584992046284986045b811661d59811600456049540443024fe083180cbe032b83070383c804ea193a804d23031864ae362f864708031804be012b8187020280004018100001a00
def witQ3_14 : Nat := 0x2d4c0b4b02b132b430acf2bb3b0a7f24b330acac2a820e34e2b019694d99eb8996dfb4302cf31b3b027f25b21329711b1cca24a8b230ac6b4a5a0e24f1af99672969cb1d6ef1b3302cac0a822634e8b2302c6aea5a2624f3b1302c2c07d145b251af0ce847879945587eb019294db9eba196e5af992729c9cb356ef3af0c6847a7995d5884ae0c242b074944c690ac932ae4cac132ad24a016e6c769f9da6898a79369a4da720e30df981c21e54971c17a78a016a6c749f9d2689e8a3558ec9893557cc99e16a62749d96a1cf1853456acf84344e698a79329a4ca722630e59e16e62769d96e1cf3a31328a4c7c145ae50951c1dc5477945147e981aa1e4e971a97a7a8532d6ac98432ce69e951a9dc4e7795d1484823253880709448aa8aa8d2a834a98aaa532a60d69635a50ae77099f05a78169789e20e2938424a10848996866a60d29634a50aa770ba20d286b0a10a9e2a89d05a72169289e10df9104240107409932669f05278149788620e89d05272149288610e57a055e41552825185175045d0114d83cc2509382a4a0a84881686c9102a400a74081326c7502dd00b4d824c25672025bc09490245050690d1a21c680499e04668758e1d658758a1d6604d94056304d88053d00cee1b3b00cd832668718e1c658718a1c57071501c560710c685c0156a1c5a01562053286cb21b3086c84546604994046304988045c0116a1d5a01162045684956044382500083200cc0032c03074263d004ee193b004d83032864b21930864844e32004c0012c0187420288004418108001c00
def witQ3_15 : Nat := 0x2d8d8b6302d69000002d2f9b51eeb0ae00002d463b48e6b07e00002a678a9981a06000002d2ffb51e6b0b4b3132a111b293234b0b40d6ceffb38e67e90b012e7ab0a518196ae00002d461b48feb084b40d2cef9b38fe7e92b30d2ca34a81463450b00ce94789e941967e00002a67aa9989a062b01267ab6a518996b4b00c6947a9e9599684ae8c24cb093140f29000002b25aad132b05a000026e76a01da6ad1000029e5ba81369c7e000022254979c18c78000026e74a01d26acb8ab5590c989b557ec99f16a64749e96a5cb485b456ccf84b44ec98000029e5aa81329c849f16e64769e96e5caea41328c5aa3941f050959c1e054949c1467800002224e979a98c7a85b2d6cc984b2cec9e959a9e04e949a9467a82b253a807fb249ab000002b434ac8aab02a00002a035a78ae9cae0000280169b85a6a11000025e10888918c6000002a034a78aa9cb4a40d28eb0a30a9f0b09f0ae7a2b9905a5c7e9584252107809146600000280149b8526a0b9f0aa7a2a990525c848a8562615640257e098584612115b03cec38000025e0a888798c629582a520a7807946628582e120b5b024ec3e82825fe094e8809a5000001a41c69011a00400001901d660758c1d000019805640158c0500000f01b3c00cda0300001901c660718c1c57871521c568710e685c8156c1c5b01564053306cb41b3106c8854000019804640118c045c8116c1d5b0116404578115a04548110e083300cc4032d00c882400000f0193c004da0133064b41931064884e33004c4012d004881e290004618118001e00
def witQ3_16 : Nat := 0x2e15cb152a8d32b146a8d34af46a5509b8332df38a3411ef32a3409ef02953054cd9b12ea8d36af46e550baf4765511ae53a08a8b0aea8b30a1411dd24a1409dd2a90b0538f7b831adf3aa3419ef33b0c6a8b2aa1419dd25b7b22dd507ba95ad32a2b71ead97720d12f1a3289ef039530d4cdba1289dd3090b0d38fda29f1eadb7722512f3a09f1d6fd73144b890b8302df40b0d2a8b24a3299ef35a1299dd2bb7b0add38a2b89eaf17ba8dad02771f512d9a3291ef05a1291dd31953254ce190b2538ffa2a09eae1a0a09d6ff7722112f97312cb896b7b02dd08a2ba1eaf3a2a21eaf9a0a21d6f9b7302da187a945a8907a92da8787592d02787ba89aca2771f112db7720912e173124b89c7a925a84875925027a7593d02806f9246aa8b10aac22aaf0b68532af0ae8534ae0ba4309a305a8a10950e5dce2950cddcdc8218138d9af0aa8536ae0b2430bae0aa4311ad849c6a8a105a8210908e5ccf1908cdccd9719812260a30528a0a95085dce8a1052820a90885ccf37b855ea0953025125177045d60f4e03cb87e950c5dcdd820c138db908c5ccdb718c122627702dd6094e024b88473025be09488804a90a304a8a04a104a82049506ddce99086dccf97b84dea0377041d60d5300d124b4e034b87895065dce390865cce18206138e171861226877015d6037300dbe034e00cb854488684a787b849ea0177029d60777011d60173005be016b049a8004482502084480d02022e0306a605300512494e01cb8484e004b84e488604a484480502002e0186a302e0006a18128002000
def witQ3_17 : Nat := 0x2eb40bb302cb3cb32fa9f35b22fa792abab0ae8abb2b2a9af1a7a8e33029e37194d9b32f29f37b22f27930b04766111afcde14b0b2af29b31b1b2a62aaa528e1f2a9cb716aaebab02e8a9b2b429af3b2afa9b2bb1b4262a8ba302e6c3a69462e90a69f62ed998b0580d9a7a8a33039e37594dba528a1f309cb756ab4a69f22edb98b0d80dba49f218fd91940e0a8b910ae0d5b890ac2a8a4221f2e9a2221e4f9b810ede70b099a8a907ca21b0887912d5678a4209f2e3a2209e4ff95b254ee1913253cffa3209eee1a1209dcff7822116e774154c098b810ade6ab09b28a92a3221eee7a1221dcf9b7872dc18a2941ea907b955ac547712d12787ca09b08279125567a7820916e17413cc09e7b93dac4e77125127a7613d04807013c76b0b30aaca2ab20aac73cb00ae9535af85a732aa785a9a109e0466238980ce1edc850c96a60b00aa9537af8527330ae84a4d11ae049d2b0a505a92109c8464690930ce0ed9748c93460a78529a0a9e02e623ea5052920a9c82e46928c8562e0965025800987846180f5a898e066980c61edd850c16a62930c60edb748c134628782e18095a880e06c8382600094d0809490a40128c04a201284049586de0e99106dd0e77c815ee0379035dc0d5380d16554f034c04a95865e0e391065d0e1828613ae172061246878015d8037400dc0034e80cbc54490684e547c811ee017901ddc0778011d80174005c0016c011ac005582112084580d040230030763253805164f4f01cc0484e804bc4e490604e4e4580504003001876302f0006c18138002200
def witQ3_18 : Nat := 0x2f108bd31ad50bbd302d511bc9e2a8a8bc302ee60b50e6ae90b50ceae78aa181a26000002b336b440e8130b44168131b24da28b4b52eaaf30b3c0e6caab3c166cb0a59818ea800002eac5b33429ee5bb1cacab0b23427892ba912e8c3a795e3284b28ca9a789e14194900000236dd9f37598dba61f226fd9d30d70fda79f232db9930d82dba51f21efd92958eeaa00002ea74bb10acaaab31c29ee7b21c27898ba876e81bb28e29a90a795632549e12994780000236e3a620a26ff9f38d98e19d32570ffa7a0a32e1a520a1eff991b982e192950eeb000002e037b11b28c84b10f28c86af0f254a8b8066de18a3159ee84a3151ee54951814c7800001b4497a1255a7a7a13d5a8075124c89c7c925b04878125167a7813d1680711248eb400002d42ab4056ce15b404ece13b205a96a8ac85aae10a00466c38a00426c328a0918e6000002a736b00527b15b004a7b17af049e6b4a985aa2109e89e5a909e8965a78798914860000029e0a9f02e643ea602a940a9d02e4a848d82e32096602582098983e1e0f5c03cee380000222dd858c16c62938c612db750c136628882e1a095b080e26c8482602094d8809884000029e04a601294049f016641b9d0164a868d8163203898361e0d6600d82035c034ee320000222e39386612e1858616c68750613668888161a038480e02035b068e23c4d868985400001f2017a01de0077a005e00175005c4016d005b000568211608568091602320308e24000011a494f81cc4484f804c44e498045248468050600310187830310007818148002400
def witQ3_19 : Nat := 0x2d97abd4cab53cbd4d2b542bb3de3909bd11ad562b41ae80f1b419680f7a63059b09bd4dab548bb3f6390bbb3fe3911b8a71f6a8bccc2a948b21fa290bb21e22911a21815ca8bd112d563b41c680f3bc88aa942b22122909bb086cb62a61462690b20ca78f79d1997090b419280fda630d9b0bb21ea2917a21895caab20c278fd9d1b17092af8c2151191140caa8bd10ad565bc872a93cb41c280f9b221a290fbb06ecb64b20e278f1a612e26969d1817096b41aa80ffb22022915a63259b11a21a15cb0b20da78ffaf8da150b9d1b9709891128caaebb066cb66b20fa78f3b20f278f9af8f21509b8862c362a2141e490a2129e496911813c96a6126269c9d189709c9d1a1709e91120cab4a2121e49c911893c9c911a13c9e8e9a054a8b60aad612b5056b13cb504eb142b285a3509ad042b010a009e6a38a00966a32898917e60b504ab148b2852350bb284a3511b0849b2a8aa042a4109e09e210b9e09621117909118a8ad02ab00aa00866a3eaa02aa40a9e08621098e0263409668257e508a03e200f5c098e838a007e6a30898797e629e07e21177907918aa8a02620095c080e83e8502604094f0808c90ad012b004aa012a404a006e6a3c9e06e210f8e00e34038a036200d6680d7e4a5c090e832a00666a369e0662115898617e687906118b08a00e20038500e04035c068e83c4f0688c968e00634018a01e20078a00620018500604017d801b200570211808570091802328308c24668057e485c078e8305c060e8364f0608c9c570011800328188c1e328008c18150002600
def witQ3_20 : Nat := 0x2f6a800002d89000002d896bd1e2b4a800002f06000002b27e00002b278aa981a46000002d89cbd1eab4aabd202b4b0bb27238a8bd0a2d4b4b40e68090b40ce8096a61819aa800002f06200002b284bd08ad4aeb40fe809200002ea3e000023650b30ca9e789f141987e00002b27aaa989a462b40c6809ca61899aaab30c29e7a9f1599884b00c260b093940f49000002f01cbd072d4a800002b286b40f6809800002ea1bb30e29e7e00002364a9f129987800002b280b40de809eaa9a1a468a61a19ab0b30da9e80b00da60aa9f151988693928f49600002ea19b30fa9e84b30f29e86b00f260a8b9062e018a4141f250a4129f24a959814e780000236489f121987a9f139988093920f49ca4121f248959894e7a959a14e808f1209ea800002d81200002d21500002d213b305aa0a800002b210000026e38000026e328a891906000002d212b3052a0aab304aa0b0b1049f4a8aa842a6109f09e5e7e9f0965e787a0914a6000002b20a000026e3eaa82aa60a9f0865e840000236090000184098a83e220f5c83cf038000026e308a87990629f07e5e7a7a0794a628a82622095c824f03e8582606094f8809c5000002b204aa812a604000026e1b9f06e5e860000236038a836220d0000184035c834f032000026e199f0665e808a86190687a0614a688a80e22038580e06035c80cf03c4f8689c4a0000236018a81e22078a80622018580606017e001b400578211a08578091a023303090240000184015c81cf0305c804f0364f8609c48578011a0033018901e330009018158002800

theorem chkQ3_0_ok : chkHi256 (q3RepAt 0) 0 256 witQ3_0 = true := by decide +kernel
theorem chkQ3_1_ok : chkHi256 (q3RepAt 1) 0 256 witQ3_1 = true := by decide +kernel
theorem chkQ3_2_ok : chkHi256 (q3RepAt 2) 0 256 witQ3_2 = true := by decide +kernel
theorem chkQ3_3_ok : chkHi256 (q3RepAt 3) 0 256 witQ3_3 = true := by decide +kernel
theorem chkQ3_4_ok : chkHi256 (q3RepAt 4) 0 256 witQ3_4 = true := by decide +kernel
theorem chkQ3_5_ok : chkHi256 (q3RepAt 5) 0 256 witQ3_5 = true := by decide +kernel
theorem chkQ3_6_ok : chkHi256 (q3RepAt 6) 0 256 witQ3_6 = true := by decide +kernel
theorem chkQ3_7_ok : chkHi256 (q3RepAt 7) 0 256 witQ3_7 = true := by decide +kernel
theorem chkQ3_8_ok : chkHi256 (q3RepAt 8) 0 256 witQ3_8 = true := by decide +kernel
theorem chkQ3_9_ok : chkHi256 (q3RepAt 9) 0 256 witQ3_9 = true := by decide +kernel
theorem chkQ3_10_ok : chkHi256 (q3RepAt 10) 0 256 witQ3_10 = true := by decide +kernel
theorem chkQ3_11_ok : chkHi256 (q3RepAt 11) 0 256 witQ3_11 = true := by decide +kernel
theorem chkQ3_12_ok : chkHi256 (q3RepAt 12) 0 256 witQ3_12 = true := by decide +kernel
theorem chkQ3_13_ok : chkHi256 (q3RepAt 13) 0 256 witQ3_13 = true := by decide +kernel
theorem chkQ3_14_ok : chkHi256 (q3RepAt 14) 0 256 witQ3_14 = true := by decide +kernel
theorem chkQ3_15_ok : chkHi256 (q3RepAt 15) 0 256 witQ3_15 = true := by decide +kernel
theorem chkQ3_16_ok : chkHi256 (q3RepAt 16) 0 256 witQ3_16 = true := by decide +kernel
theorem chkQ3_17_ok : chkHi256 (q3RepAt 17) 0 256 witQ3_17 = true := by decide +kernel
theorem chkQ3_18_ok : chkHi256 (q3RepAt 18) 0 256 witQ3_18 = true := by decide +kernel
theorem chkQ3_19_ok : chkHi256 (q3RepAt 19) 0 256 witQ3_19 = true := by decide +kernel
theorem chkQ3_20_ok : chkHi256 (q3RepAt 20) 0 256 witQ3_20 = true := by decide +kernel

theorem q3_reduced_covered (ri hi : Nat) (hri : ri < 21) (hhi : hi < 256)
    (hfree : isQ3FreeQ4 (q3RepAt ri + 256 * hi) = true) :
    ∃ g, g < 384 ∧ b4ActMask g (q3RepAt ri + 256 * hi) ∈ q4VQ3OrbitReps := by
  match ri with
  | 0 => exact chkHi256_sound 256 (q3RepAt 0) 0 witQ3_0 chkQ3_0_ok hi (Nat.zero_le hi) hhi hfree
  | 1 => exact chkHi256_sound 256 (q3RepAt 1) 0 witQ3_1 chkQ3_1_ok hi (Nat.zero_le hi) hhi hfree
  | 2 => exact chkHi256_sound 256 (q3RepAt 2) 0 witQ3_2 chkQ3_2_ok hi (Nat.zero_le hi) hhi hfree
  | 3 => exact chkHi256_sound 256 (q3RepAt 3) 0 witQ3_3 chkQ3_3_ok hi (Nat.zero_le hi) hhi hfree
  | 4 => exact chkHi256_sound 256 (q3RepAt 4) 0 witQ3_4 chkQ3_4_ok hi (Nat.zero_le hi) hhi hfree
  | 5 => exact chkHi256_sound 256 (q3RepAt 5) 0 witQ3_5 chkQ3_5_ok hi (Nat.zero_le hi) hhi hfree
  | 6 => exact chkHi256_sound 256 (q3RepAt 6) 0 witQ3_6 chkQ3_6_ok hi (Nat.zero_le hi) hhi hfree
  | 7 => exact chkHi256_sound 256 (q3RepAt 7) 0 witQ3_7 chkQ3_7_ok hi (Nat.zero_le hi) hhi hfree
  | 8 => exact chkHi256_sound 256 (q3RepAt 8) 0 witQ3_8 chkQ3_8_ok hi (Nat.zero_le hi) hhi hfree
  | 9 => exact chkHi256_sound 256 (q3RepAt 9) 0 witQ3_9 chkQ3_9_ok hi (Nat.zero_le hi) hhi hfree
  | 10 => exact chkHi256_sound 256 (q3RepAt 10) 0 witQ3_10 chkQ3_10_ok hi (Nat.zero_le hi) hhi hfree
  | 11 => exact chkHi256_sound 256 (q3RepAt 11) 0 witQ3_11 chkQ3_11_ok hi (Nat.zero_le hi) hhi hfree
  | 12 => exact chkHi256_sound 256 (q3RepAt 12) 0 witQ3_12 chkQ3_12_ok hi (Nat.zero_le hi) hhi hfree
  | 13 => exact chkHi256_sound 256 (q3RepAt 13) 0 witQ3_13 chkQ3_13_ok hi (Nat.zero_le hi) hhi hfree
  | 14 => exact chkHi256_sound 256 (q3RepAt 14) 0 witQ3_14 chkQ3_14_ok hi (Nat.zero_le hi) hhi hfree
  | 15 => exact chkHi256_sound 256 (q3RepAt 15) 0 witQ3_15 chkQ3_15_ok hi (Nat.zero_le hi) hhi hfree
  | 16 => exact chkHi256_sound 256 (q3RepAt 16) 0 witQ3_16 chkQ3_16_ok hi (Nat.zero_le hi) hhi hfree
  | 17 => exact chkHi256_sound 256 (q3RepAt 17) 0 witQ3_17 chkQ3_17_ok hi (Nat.zero_le hi) hhi hfree
  | 18 => exact chkHi256_sound 256 (q3RepAt 18) 0 witQ3_18 chkQ3_18_ok hi (Nat.zero_le hi) hhi hfree
  | 19 => exact chkHi256_sound 256 (q3RepAt 19) 0 witQ3_19 chkQ3_19_ok hi (Nat.zero_le hi) hhi hfree
  | 20 => exact chkHi256_sound 256 (q3RepAt 20) 0 witQ3_20 chkQ3_20_ok hi (Nat.zero_le hi) hhi hfree
  | _ + 21 => exact False.elim (by omega)

private theorem and_255_eq_mod_256 (x : Nat) : (x &&& 255) = x % 256 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hmod : (x % 256).testBit k = (decide (k < 8) && x.testBit k) := by
    change (x % 2 ^ 8).testBit k = (decide (k < 8) && x.testBit k)
    exact Nat.testBit_mod_two_pow x 8 k
  rw [Nat.testBit_and, hmod]
  by_cases hk : k < 8
  · have h255 : ∀ j : Fin 8, (255 : Nat).testBit j.val = true := by decide +kernel
    rw [h255 ⟨k, hk⟩]; simp [hk]
  · have hp : 256 ≤ 2 ^ k := by
      change 2 ^ 8 ≤ 2 ^ k
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv : (255 : Nat) >>> k = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 255 < 256) hp)
    have htb : (255 : Nat).testBit k = false := by simp [Nat.testBit, hdiv]
    rw [htb]; simp [hk]

/-- Complete `B_4`-orbit coverage: every `Q_3`-free vertex subset of `Q_4` (`63,775` masks)
    lies in the `B_4`-orbit of one of the 380 canonical representatives in `q4VQ3OrbitReps`. -/
theorem q4VQ3_orbit_coverage (m : Nat) (_hm : m < 65536)
    (hfree : isQ3FreeQ4 m = true) : ∃ g, g < 384 ∧ b4ActMask g m ∈ q4VQ3OrbitReps := by
  have hlo_ne : (m &&& 255) ≠ 255 := by
    simp only [isQ3FreeQ4, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfree
    exact hfree.1.2
  have hlo_le : (m &&& 255) ≤ 255 := Nat.and_le_right
  have hlo_lt : (m &&& 255) < 255 := by omega
  rcases chkLo255_sound 255 0 loWitWord chkLo255_ok (m &&& 255) (Nat.zero_le _) hlo_lt with ⟨g1, ri, hb3, hri, hlo_eq⟩
  have hg1 : g1 < 384 := by simp only [isB3InB4, Bool.and_eq_true] at hb3; exact nat_lt_of_blt hb3.1.1
  let m1 := b4ActMask g1 m
  have hm1_lt : m1 < 65536 := b4ActMask_lt g1 m hg1
  have hm1_free : isQ3FreeQ4 m1 = true := b4ActMask_preserves_q3Free g1 m hg1 hfree
  have hm1_lo : (m1 &&& 255) = q3RepAt ri := by
    change (b4ActMask g1 m &&& 255) = q3RepAt ri
    rw [b3_fixes_low_byte g1 m hb3, hlo_eq]
  have hm1_split : m1 = (m1 &&& 255) + 256 * (m1 / 256) := by
    rw [and_255_eq_mod_256 m1]; omega
  rw [hm1_lo] at hm1_split
  have hhi_lt : m1 / 256 < 256 := by omega
  rw [hm1_split] at hm1_free
  rcases q3_reduced_covered ri (m1 / 256) hri hhi_lt hm1_free with ⟨g2, hg2, hmem⟩
  refine ⟨b4Comp g2 g1, b4Comp_lt g2 g1 hg1 hg2, ?_⟩
  rw [b4ActMask_comp g2 g1 m hg2 hg1]
  change b4ActMask g2 m1 ∈ q4VQ3OrbitReps
  rw [hm1_split]; exact hmem

end Op2HypercubeTuran.VQ3Coverage
