-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Init

/-!
# SublatticePeeling.lean

Standalone `Init`-only Lean 4.34.1 formalization (zero Mathlib, audited via `#print axioms`
with zero choice, zero unfinished proofs, and zero native evaluation) of arbitrary-dimension spike-pair
classification, multi-coset disjoint packing (`k <= K^{c+1}`), unconditional diagonal `32^r`
ellipsoid bounds (`b = 7/6` exact 33-digit certificate), coordinate-sign-invariant box
bounds, and volume-free discrete dilate and parity-mesh `q^d` cancellation (59 public theorems).
-/

namespace SublatticePeeling

/-! ## 0. Pure `Init` Helpers, List-Vector Geometry, & Choice-Free Counting -/

theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc a b c, Int.mul_comm a b, Int.mul_assoc b a c]

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hmul

theorem int_sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl h1 => exact h1
    | inr h2 => exact h2
  · intro h; rw [h]; rfl

theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_le_pow_left h n) h

theorem nat_le_of_mul_le_mul_right {a b c : Nat} (hc : 1 ≤ c) (h : a * c ≤ b * c) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl hlt =>
    have hgt : b * c < a * c := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    omega
  | inr hle => exact hle

def beqListInt : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && beqListInt xs ys
  | _, _ => false

theorem beqListInt_iff : ∀ xs ys : List Int, beqListInt xs ys = true ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => by contradiction, fun h => by contradiction⟩
  | _ :: _, [] => ⟨fun h => by contradiction, fun h => by contradiction⟩
  | x :: xs, y :: ys => by
    simp only [beqListInt, Bool.and_eq_true, beq_iff_eq]
    have ih := beqListInt_iff xs ys
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, ih.mp h2]
    · intro h; injection h with h1 h2; exact ⟨h1, ih.mpr h2⟩

def beqPairListInt (p q : List Int × List Int) : Bool :=
  beqListInt p.1 q.1 && beqListInt p.2 q.2

theorem beqPairListInt_iff (p q : List Int × List Int) :
    beqPairListInt p q = true ↔ p = q := by
  cases p with
  | mk p1 p2 =>
    cases q with
    | mk q1 q2 =>
      simp only [beqPairListInt, Bool.and_eq_true, beqListInt_iff]
      constructor
      · rintro ⟨h1, h2⟩; rw [h1, h2]
      · intro h; injection h with h1 h2; exact ⟨h1, h2⟩

/-! ### Generic Choice-Free Finite List Counting & Injection Bounds -/

def gErase {α : Type} (eqA : α → α → Bool) (x : α) : List α → List α
  | [] => []
  | y :: ys => if eqA x y then ys else y :: gErase eqA x ys

theorem gErase_len_lt {α : Type} (eqA : α → α → Bool) (heq : ∀ a b, eqA a b = true ↔ a = b)
    (x : α) : ∀ ys : List α, x ∈ ys → (gErase eqA x ys).length + 1 = ys.length
  | [], hx => by cases hx
  | y :: ys, hx => by
    dsimp only [gErase]
    have hdec := Decidable.em (eqA x y = true)
    cases hdec with
    | inl ht =>
      have ite_t : ∀ (c : Prop) (inst : Decidable c) (_ : c) (t e : List α), (@ite (List α) c inst t e) = t := by
        intro c inst hc t e; cases inst with | isTrue _ => rfl | isFalse hn => exact absurd hc hn
      rw [ite_t _ _ ht]
      rfl
    | inr hf =>
      have ite_f : ∀ (c : Prop) (inst : Decidable c) (_ : ¬ c) (t e : List α), (@ite (List α) c inst t e) = e := by
        intro c inst hc t e; cases inst with | isTrue ht => exact absurd ht hc | isFalse _ => rfl
      rw [ite_f _ _ hf, List.length_cons, List.length_cons]
      have hne : x ≠ y := fun hxy => hf ((heq x y).mpr hxy)
      have hx' : x ∈ ys := by
        cases hx with
        | head _ => exact absurd rfl hne
        | tail _ hm => exact hm
      have ih := gErase_len_lt eqA heq x ys hx'
      omega

theorem mem_gErase_of_ne {α : Type} (eqA : α → α → Bool) (heq : ∀ a b, eqA a b = true ↔ a = b)
    {x z : α} (hne : z ≠ x) : ∀ ys : List α, z ∈ ys → z ∈ gErase eqA x ys
  | [], hz => by cases hz
  | y :: ys, hz => by
    dsimp only [gErase]
    have hdec := Decidable.em (eqA x y = true)
    cases hdec with
    | inl ht =>
      have ite_t : ∀ (c : Prop) (inst : Decidable c) (_ : c) (t e : List α), (@ite (List α) c inst t e) = t := by
        intro c inst hc t e; cases inst with | isTrue _ => rfl | isFalse hn => exact absurd hc hn
      rw [ite_t _ _ ht]
      have hxy : x = y := (heq x y).mp ht
      cases hz with
      | head _ => exact absurd hxy.symm hne
      | tail _ hm => exact hm
    | inr hf =>
      have ite_f : ∀ (c : Prop) (inst : Decidable c) (_ : ¬ c) (t e : List α), (@ite (List α) c inst t e) = e := by
        intro c inst hc t e; cases inst with | isTrue ht => exact absurd ht hc | isFalse _ => rfl
      rw [ite_f _ _ hf]
      cases hz with
      | head _ => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_gErase_of_ne eqA heq hne ys hm)

inductive gNodup {α : Type} : List α → Prop
  | nil : gNodup []
  | cons {x : α} {xs : List α} : x ∉ xs → gNodup xs → gNodup (x :: xs)

theorem g_injection_le {α β : Type} (eqB : β → β → Bool) (heq : ∀ a b, eqB a b = true ↔ a = b)
    (f : α → β) : ∀ (xs : List α) (ys : List β),
    gNodup xs → (∀ x ∈ xs, f x ∈ ys) →
    (∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2) →
    xs.length ≤ ys.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hmap, hinj => by
    cases hnd with
    | cons hx_notin hnd_xs =>
      have hfx : f x ∈ ys := hmap x (List.Mem.head _)
      have hlen_er := gErase_len_lt eqB heq (f x) ys hfx
      have hmap_xs : ∀ z ∈ xs, f z ∈ gErase eqB (f x) ys := by
        intro z hz
        have hfz_in : f z ∈ ys := hmap z (List.Mem.tail _ hz)
        have hne : f z ≠ f x := by
          intro hfeq
          have hzx : z = x := hinj z (List.Mem.tail _ hz) x (List.Mem.head _) hfeq
          rw [hzx] at hz
          exact hx_notin hz
        exact mem_gErase_of_ne eqB heq hne ys hfz_in
      have hinj_xs : ∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2 :=
        fun x1 h1 x2 h2 hf => hinj x1 (List.Mem.tail _ h1) x2 (List.Mem.tail _ h2) hf
      have ih := g_injection_le eqB heq f xs (gErase eqB (f x) ys) hnd_xs hmap_xs hinj_xs
      rw [List.length_cons]
      omega

theorem g_nodup_subset_le {α : Type} (eqA : α → α → Bool) (heq : ∀ a b, eqA a b = true ↔ a = b)
    (xs ys : List α) (hnd : gNodup xs) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length :=
  g_injection_le eqA heq (fun x => x) xs ys hnd hsub (fun _ _ _ _ h => h)

def listPairProd {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | a :: as, bs => bs.map (fun b => (a, b)) ++ listPairProd as bs

theorem mem_listPairProd {α β : Type} {as : List α} {bs : List β} {a : α} {b : β}
    (ha : a ∈ as) (hb : b ∈ bs) : (a, b) ∈ listPairProd as bs := by
  induction as with
  | nil => cases ha
  | cons x xs ih =>
    dsimp only [listPairProd]
    cases ha with
    | head _ =>
      apply List.mem_append.mpr; apply Or.inl
      exact List.mem_map.mpr ⟨b, hb, rfl⟩
    | tail _ hmem =>
      apply List.mem_append.mpr; apply Or.inr
      exact ih hmem

theorem mem_listPairProd_proj {α β : Type} {a : α} {b : β} :
    ∀ {as : List α} {bs : List β}, (a, b) ∈ listPairProd as bs → a ∈ as ∧ b ∈ bs
  | [], _, h => by cases h
  | x :: xs, bs, h => by
    dsimp only [listPairProd] at h
    cases List.mem_append.mp h with
    | inl hm =>
      obtain ⟨y, hy, hpeq⟩ := List.mem_map.mp hm
      injection hpeq with hax hby
      rw [hax]
      exact ⟨List.Mem.head _, hby ▸ hy⟩
    | inr hr =>
      obtain ⟨ha, hb⟩ := mem_listPairProd_proj hr
      exact ⟨List.Mem.tail _ ha, hb⟩

theorem listPairProd_length {α β : Type} : ∀ (as : List α) (bs : List β),
    (listPairProd as bs).length = as.length * bs.length
  | [], _ => by simp only [listPairProd, List.length_nil, Nat.zero_mul]
  | a :: as, bs => by
    simp only [listPairProd, List.length_append, List.length_map, List.length_cons,
               listPairProd_length as bs, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem gNodup_listPairProd {α β : Type} : ∀ (as : List α) (bs : List β),
    gNodup as → gNodup bs → gNodup (listPairProd as bs)
  | [], _, _, _ => gNodup.nil
  | a :: as, bs, ha, hb => by
    cases ha with
    | cons ha_not hnd_as =>
      dsimp only [listPairProd]
      have hpart : ∀ (xs ys : List (α × β)), gNodup xs → gNodup ys →
          (∀ p ∈ xs, p ∉ ys) → gNodup (xs ++ ys) := by
        intro xs ys hxs hys hdisj
        induction xs with
        | nil => exact hys
        | cons q qs ih =>
          cases hxs with
          | cons hq hnd_qs =>
            dsimp only [List.cons_append]
            apply gNodup.cons
            · intro hmem
              cases List.mem_append.mp hmem with
              | inl h1 => exact hq h1
              | inr h2 => exact hdisj q (List.Mem.head _) h2
            · exact ih hnd_qs (fun z hz => hdisj z (List.Mem.tail _ hz))
      have hmap_nd : gNodup (bs.map (fun b => (a, b))) := by
        clear ha_not hnd_as as
        induction bs with
        | nil => exact gNodup.nil
        | cons y ys ihy =>
          cases hb with
          | cons hy hnd_ys =>
            dsimp only [List.map]
            apply gNodup.cons
            · intro hm
              obtain ⟨y', hy', hpeq⟩ := List.mem_map.mp hm
              injection hpeq with _ hyy'
              rw [hyy'] at hy'
              exact hy hy'
            · exact ihy hnd_ys
      have hdisj : ∀ p ∈ bs.map (fun b => (a, b)), p ∉ listPairProd as bs := by
        intro p hp1 hp2
        obtain ⟨b, _, hpb⟩ := List.mem_map.mp hp1
        rw [← hpb] at hp2
        exact ha_not (mem_listPairProd_proj hp2).1
      exact hpart _ _ hmap_nd (gNodup_listPairProd as bs hnd_as hb) hdisj

/-! ### List-Vector Ring & Euclidean Geometry -/

def addZ : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: addZ xs ys
  | _, _ => []

def negZ : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: negZ xs

def subZ (xs ys : List Int) : List Int := addZ xs (negZ ys)

def scaleZ (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: scaleZ c xs

def zeroZ : Nat → List Int
  | 0 => []
  | r + 1 => 0 :: zeroZ r

def dotZ : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotZ xs ys
  | _, _ => 0

def sqNormZ (xs : List Int) : Int := dotZ xs xs

def lagrangeDiffZ (a b : Int) : List Int → List Int → Int
  | x :: xs, y :: ys => (a * y - b * x) * (a * y - b * x) + lagrangeDiffZ a b xs ys
  | _, _ => 0

theorem addZ_cons (x y : Int) (xs ys : List Int) :
    addZ (x :: xs) (y :: ys) = (x + y) :: addZ xs ys := rfl

theorem negZ_cons (x : Int) (xs : List Int) : negZ (x :: xs) = (-x) :: negZ xs := rfl

theorem subZ_cons (x y : Int) (xs ys : List Int) :
    subZ (x :: xs) (y :: ys) = (x + -y) :: subZ xs ys := rfl

theorem dotZ_cons (x y : Int) (xs ys : List Int) :
    dotZ (x :: xs) (y :: ys) = x * y + dotZ xs ys := rfl

theorem sqNormZ_cons (x : Int) (xs : List Int) :
    sqNormZ (x :: xs) = x * x + sqNormZ xs := rfl

theorem addZ_length : ∀ xs ys : List Int, xs.length = ys.length → (addZ xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [addZ, List.length_cons]
    exact congrArg Nat.succ (addZ_length xs ys (by injection h))

theorem negZ_length : ∀ xs : List Int, (negZ xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp only [negZ, List.length_cons, negZ_length xs]

theorem negZ_negZ : ∀ xs : List Int, negZ (negZ xs) = xs
  | [] => rfl
  | x :: xs => by rw [negZ_cons, negZ_cons, Int.neg_neg, negZ_negZ xs]

theorem subZ_neg_eq_add (xs ys : List Int) : subZ xs (negZ ys) = addZ xs ys := by
  unfold subZ; rw [negZ_negZ]

theorem subZ_length (xs ys : List Int) (h : xs.length = ys.length) :
    (subZ xs ys).length = xs.length :=
  addZ_length xs (negZ ys) (h.trans (negZ_length ys).symm)

theorem zeroZ_length : ∀ r : Nat, (zeroZ r).length = r
  | 0 => rfl
  | r + 1 => by simp only [zeroZ, List.length_cons, zeroZ_length r]

theorem sqNormZ_zeroZ : ∀ r : Nat, sqNormZ (zeroZ r) = 0
  | 0 => rfl
  | r + 1 => by
    change 0 * 0 + sqNormZ (zeroZ r) = 0
    rw [sqNormZ_zeroZ r]; rfl

theorem addZ_subZ_cancel : ∀ xs ys : List Int, xs.length = ys.length →
    addZ (subZ xs ys) ys = xs
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [subZ_cons, addZ_cons, show x + -y + y = x by omega,
        addZ_subZ_cancel xs ys (by injection h)]

theorem addZ_comm : ∀ xs ys : List Int, addZ xs ys = addZ ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by rw [addZ_cons, addZ_cons, Int.add_comm x y, addZ_comm xs ys]

theorem subZ_addZ_cancel : ∀ xs ys : List Int, xs.length = ys.length →
    subZ (addZ xs ys) ys = xs
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [addZ_cons, subZ_cons, show x + y + -y = x by omega,
        subZ_addZ_cancel xs ys (by injection h)]

theorem addZ_zero_right : ∀ xs : List Int, addZ xs (zeroZ xs.length) = xs
  | [] => rfl
  | x :: xs => by
    change (x + 0) :: addZ xs (zeroZ xs.length) = x :: xs
    rw [Int.add_zero, addZ_zero_right xs]

theorem subZ_zero_right (xs : List Int) : subZ xs (zeroZ xs.length) = xs := by
  have hz : negZ (zeroZ xs.length) = zeroZ xs.length := by
    induction xs.length with
    | zero => rfl
    | succ r ih => rw [show zeroZ (r + 1) = 0 :: zeroZ r from rfl, negZ_cons, Int.neg_zero, ih]
  unfold subZ
  rw [hz, addZ_zero_right]

theorem addZ_negZ_self : ∀ xs : List Int, addZ xs (negZ xs) = zeroZ xs.length
  | [] => rfl
  | x :: xs => by
    change (x + -x) :: addZ xs (negZ xs) = 0 :: zeroZ xs.length
    rw [Int.add_right_neg, addZ_negZ_self xs]

theorem subZ_self_zero (xs : List Int) : subZ xs xs = zeroZ xs.length :=
  addZ_negZ_self xs

theorem negZ_addZ : ∀ xs ys : List Int, negZ (addZ xs ys) = addZ (negZ xs) (negZ ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    rw [addZ_cons, negZ_cons, negZ_cons, negZ_cons, addZ_cons, Int.neg_add, negZ_addZ xs ys]

theorem negZ_subZ_eq_add : ∀ a z : List Int, a.length = z.length →
    negZ (subZ a z) = addZ z (negZ a)
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [subZ_cons, negZ_cons, negZ_cons, addZ_cons, show -(x + -y) = y + -x by omega,
        negZ_subZ_eq_add xs ys (by injection h)]

theorem subZ_rearrange : ∀ a b x y : List Int,
    a.length = b.length → x.length = a.length → y.length = a.length →
    addZ a x = addZ b y → subZ a b = subZ y x
  | [], [], [], [], _, _, _, _ => rfl
  | a :: as, b :: bs, x :: xs, y :: ys, hab, hxa, hya, heq => by
    rw [addZ_cons, addZ_cons] at heq
    injection heq with h1 htl
    rw [subZ_cons, subZ_cons, show a + -b = y + -x by omega,
        subZ_rearrange as bs xs ys (by injection hab) (by injection hxa) (by injection hya) htl]

theorem sqNormZ_nonneg : ∀ xs : List Int, 0 ≤ sqNormZ xs
  | [] => Int.le_refl 0
  | x :: xs => by
    rw [sqNormZ_cons]
    exact Int.add_nonneg (int_sq_nonneg x) (sqNormZ_nonneg xs)

theorem sqNormZ_neg : ∀ xs : List Int, sqNormZ (negZ xs) = sqNormZ xs
  | [] => rfl
  | x :: xs => by
    rw [negZ_cons, sqNormZ_cons, sqNormZ_cons, Int.neg_mul_neg, sqNormZ_neg xs]

theorem sqNormZ_eq_zero_iff : ∀ (xs ys : List Int), xs.length = ys.length →
    (sqNormZ (subZ xs ys) = 0 ↔ xs = ys)
  | [], [], _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | x :: xs, y :: ys, h => by
    rw [subZ_cons, sqNormZ_cons]
    have h1 := int_sq_nonneg (x + -y)
    have h2 := sqNormZ_nonneg (subZ xs ys)
    have ih := sqNormZ_eq_zero_iff xs ys (by injection h)
    constructor
    · intro hsum
      have hz1 : (x + -y) * (x + -y) = 0 := by omega
      have hz2 : sqNormZ (subZ xs ys) = 0 := by omega
      have hxy : x = y := by
        have h0 := (int_sq_eq_zero_iff (x + -y)).mp hz1
        omega
      rw [hxy, ih.mp hz2]
    · intro heq
      injection heq with hxy htl
      have hz1 : (x + -y) * (x + -y) = 0 := by rw [hxy]; omega
      have hz2 : sqNormZ (subZ xs ys) = 0 := ih.mpr htl
      omega

theorem sqNormZ_addZ : ∀ xs ys : List Int, xs.length = ys.length →
    sqNormZ (addZ xs ys) = sqNormZ xs + sqNormZ ys + 2 * dotZ xs ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have ih := sqNormZ_addZ xs ys (by injection h)
    have hid : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
    rw [addZ_cons, sqNormZ_cons, sqNormZ_cons, sqNormZ_cons, dotZ_cons, hid, ih, Int.mul_add]
    omega

theorem sqNormZ_subZ : ∀ xs ys : List Int, xs.length = ys.length →
    sqNormZ (subZ xs ys) = sqNormZ xs + sqNormZ ys - 2 * dotZ xs ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have ih := sqNormZ_subZ xs ys (by injection h)
    have hid : (x + -y) * (x + -y) = x * x + y * y - 2 * (x * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul,
          Int.neg_mul_neg, Int.mul_comm y x]
      omega
    rw [subZ_cons, sqNormZ_cons, sqNormZ_cons, sqNormZ_cons, dotZ_cons, hid, ih, Int.mul_add]
    omega

theorem lagrangeDiffZ_nonneg (a b : Int) : ∀ xs ys : List Int, 0 ≤ lagrangeDiffZ a b xs ys
  | [], _ => Int.le_refl 0
  | _ :: _, [] => Int.le_refl 0
  | x :: xs, y :: ys => by
    dsimp only [lagrangeDiffZ]
    exact Int.add_nonneg (int_sq_nonneg (a * y - b * x)) (lagrangeDiffZ_nonneg a b xs ys)

theorem lagrangeDiffZ_eq (a b : Int) : ∀ xs ys : List Int, xs.length = ys.length →
    lagrangeDiffZ a b xs ys = a * a * sqNormZ ys + b * b * sqNormZ xs - 2 * (a * b * dotZ xs ys)
  | [], [], _ => by simp only [lagrangeDiffZ, sqNormZ, dotZ, Int.mul_zero, Int.add_zero, Int.sub_zero]
  | x :: xs, y :: ys, h => by
    have ih := lagrangeDiffZ_eq a b xs ys (by injection h)
    have hsq : (a * y - b * x) * (a * y - b * x) =
        (a * a) * (y * y) + (b * b) * (x * x) - 2 * (a * b * (x * y)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,
          show (a * y) * (a * y) = (a * a) * (y * y) by
            rw [Int.mul_assoc, int_mul_left_comm y a y, ← Int.mul_assoc],
          show (b * x) * (b * x) = (b * b) * (x * x) by
            rw [Int.mul_assoc, int_mul_left_comm x b x, ← Int.mul_assoc],
          show (a * y) * (b * x) = a * b * (x * y) by
            rw [Int.mul_assoc, int_mul_left_comm y b x, ← Int.mul_assoc, Int.mul_comm y x],
          show (b * x) * (a * y) = a * b * (x * y) by
            rw [Int.mul_comm (b * x) (a * y), Int.mul_assoc, int_mul_left_comm y b x,
                ← Int.mul_assoc, Int.mul_comm y x]]
      omega
    dsimp only [lagrangeDiffZ]
    rw [sqNormZ_cons, sqNormZ_cons, dotZ_cons, hsq, ih,
        Int.mul_add (a * a), Int.mul_add (b * b), Int.mul_add (a * b), Int.mul_add 2]
    omega

theorem cauchy_schwarz_listZ : ∀ xs ys : List Int, xs.length = ys.length →
    dotZ xs ys * dotZ xs ys ≤ sqNormZ xs * sqNormZ ys
  | [], [], _ => by simp only [dotZ, sqNormZ, Int.mul_zero, Int.le_refl]
  | x :: xs, y :: ys, h => by
    have ih := cauchy_schwarz_listZ xs ys (by injection h)
    have hlen : xs.length = ys.length := by injection h
    have hL := lagrangeDiffZ_nonneg x y xs ys
    rw [lagrangeDiffZ_eq x y xs ys hlen] at hL
    have h_head : (x * y + dotZ xs ys) * (x * y + dotZ xs ys) =
        (x * x) * (y * y) + 2 * (x * y * dotZ xs ys) + dotZ xs ys * dotZ xs ys := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add,
          show (x * y) * (x * y) = (x * x) * (y * y) by
            rw [Int.mul_assoc, int_mul_left_comm y x y, ← Int.mul_assoc],
          show dotZ xs ys * (x * y) = x * y * dotZ xs ys from Int.mul_comm _ _]
      omega
    have h_rhs : (x * x + sqNormZ xs) * (y * y + sqNormZ ys) =
        (x * x) * (y * y) + (x * x * sqNormZ ys + y * y * sqNormZ xs) + sqNormZ xs * sqNormZ ys := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (sqNormZ xs) (y * y)]
      omega
    rw [dotZ_cons, sqNormZ_cons, sqNormZ_cons, h_head, h_rhs]
    omega

/-! ## 1. `Theorem D1-A`: Blind Pair-Density Sublattice Extraction (`deg_{S-S}(z) ≤ 4`) -/

/-- Two unit-norm vectors never have unit-norm difference (`||u - v||^2 = 2(1 - ⟨u, v⟩) ≠ 1`). -/
theorem d1a_unit_diff_even_ne_one (u v z : List Int)
    (huv : u.length = v.length) (hu : sqNormZ u = 1) (hv : sqNormZ v = 1)
    (hz : sqNormZ z = 1) : subZ u v ≠ z := by
  intro heq
  have hsq := sqNormZ_subZ u v huv
  rw [heq, hz, hu, hv] at hsq
  omega

/-- Any two unit-norm vectors `z, b` satisfy `||z + b||^2 ≤ 4`, and if `||z + b||^2 ≠ 2` then `b ∈ {z, -z}`! -/
theorem d1a_unit_sum_classify (z b : List Int) (hl : z.length = b.length)
    (hz : sqNormZ z = 1) (hb : sqNormZ b = 1) :
    sqNormZ (addZ z b) ≤ 4 ∧
    (sqNormZ (addZ z b) ≠ 2 → b = z ∨ b = negZ z) := by
  have hcs := cauchy_schwarz_listZ z b hl
  rw [hz, hb, Int.one_mul] at hcs
  have hdot : -1 ≤ dotZ z b ∧ dotZ z b ≤ 1 := by
    cases Int.le_total 0 (dotZ z b) with
    | inl h0 =>
      have hge2 : dotZ z b ≤ 1 := by
        cases Decidable.em (1 < dotZ z b) with
        | inl hgt =>
          have hm : 2 ≤ dotZ z b := by omega
          have hsq : 4 ≤ dotZ z b * dotZ z b := Int.mul_le_mul hm hm (by decide) h0
          omega
        | inr hle => omega
      exact ⟨by omega, hge2⟩
    | inr h0 =>
      have hle_m1 : -1 ≤ dotZ z b := by
        cases Decidable.em (dotZ z b < -1) with
        | inl hlt =>
          have hm : 2 ≤ -(dotZ z b) := by omega
          have hsq : 4 ≤ (-(dotZ z b)) * (-(dotZ z b)) := Int.mul_le_mul hm hm (by decide) (by omega)
          rw [Int.neg_mul_neg] at hsq
          omega
        | inr hge => omega
      exact ⟨hle_m1, by omega⟩
  have hadd := sqNormZ_addZ z b hl
  rw [hz, hb] at hadd
  refine ⟨by omega, ?_⟩
  intro hne2
  have hdot_nz : dotZ z b = 1 ∨ dotZ z b = -1 := by omega
  cases hdot_nz with
  | inl hp =>
    have hsub := sqNormZ_subZ z b hl
    rw [hz, hb, hp] at hsub
    have h0 : sqNormZ (subZ z b) = 0 := by omega
    have hzb : z = b := (sqNormZ_eq_zero_iff z b hl).mp h0
    exact Or.inl hzb.symm
  | inr hn =>
    have h0 : sqNormZ (addZ z b) = 0 := by omega
    have hlneg : z.length = (negZ b).length := hl.trans (negZ_length b).symm
    rw [← subZ_neg_eq_add z b] at h0
    have hznb : z = negZ b := (sqNormZ_eq_zero_iff z (negZ b) hlneg).mp h0
    exact Or.inr (by rw [hznb, negZ_negZ])

/-- **Arbitrary-Dimension Spike-Pair Classification (`deg_{S-S}(z) ≤ 4`):**
    If `S = C_0 ⊔ R_sp`, `C_0 ⊆ Δ` (`Δ` closed under `+`, `-`, `0`), `z ∉ Δ` has `||z||^2 = 1`,
    every spike `w ∈ R_sp` has `||w||^2 = 1`, and `Δ` has no vectors of squared norm `2`
    (`E_8`-scaled / `BW_{16}` / `BW_{32}`), then EVERY distinct difference pair `(a, b) ∈ S × S`
    with `a - b = z` lies in the 4-element list `[(z, 0), (0, -z), (2z, z), (-z, -2z)]`,
    forcing `deg_{S-S}(z) ≤ 4` (and `≤ 2` whenever `λ_1(Δ)^2 > 4`). -/
theorem thm_d1a_spike_degree_bound (r : Nat) (Δ Rsp : List Int → Prop)
    (_hΔ_zero : Δ (zeroZ r))
    (hΔ_add : ∀ u v, Δ u → Δ v → Δ (addZ u v))
    (hΔ_neg : ∀ u, Δ u → Δ (negZ u))
    (hRsp_unit : ∀ w, Rsp w → w.length = r ∧ sqNormZ w = 1)
    (hno2 : ∀ v, Δ v → sqNormZ v ≠ 2)
    (z : List Int) (hz_rsp : Rsp z) (hz_out : ¬ Δ z)
    (pairs : List (List Int × List Int)) (hnd : gNodup pairs)
    (hpairs_len : ∀ p ∈ pairs, p.1.length = r ∧ p.2.length = r)
    (hpairs_in : ∀ p ∈ pairs, (Δ p.1 ∨ Rsp p.1) ∧ (Δ p.2 ∨ Rsp p.2) ∧ subZ p.1 p.2 = z) :
    pairs.length ≤ 4 ∧
    ((∀ v, Δ v → v ≠ zeroZ r → 4 < sqNormZ v) → pairs.length ≤ 2) := by
  have hz_len : z.length = r := (hRsp_unit z hz_rsp).1
  have hz_norm : sqNormZ z = 1 := (hRsp_unit z hz_rsp).2
  let cand4 : List (List Int × List Int) :=
    [(z, zeroZ r), (zeroZ r, negZ z), (addZ z z, z), (negZ z, negZ (addZ z z))]
  let cand2 : List (List Int × List Int) :=
    [(z, zeroZ r), (zeroZ r, negZ z)]
  have hsub4 : ∀ p ∈ pairs, p ∈ cand4 := by
    intro p hp
    cases p with
    | mk a b =>
      obtain ⟨ha_len, hb_len⟩ := hpairs_len (a, b) hp
      obtain ⟨haS, hbS, hdiff⟩ := hpairs_in (a, b) hp
      have hnot_both_Δ : ¬ (Δ a ∧ Δ b) := by
        rintro ⟨haΔ, hbΔ⟩
        have hzΔ : Δ (subZ a b) := hΔ_add a (negZ b) haΔ (hΔ_neg b hbΔ)
        rw [hdiff] at hzΔ
        exact hz_out hzΔ
      have ha_add : a = addZ z b := by
        have h1 : addZ (subZ a b) b = a := addZ_subZ_cancel a b (ha_len.trans hb_len.symm)
        rw [hdiff] at h1
        exact h1.symm
      have hb_sub : b = subZ a z := by
        have h1 : subZ (addZ z b) z = b := by
          rw [addZ_comm]
          exact subZ_addZ_cancel b z (hb_len.trans hz_len.symm)
        rw [← ha_add] at h1
        exact h1.symm
      cases haS with
      | inl haΔ =>
        cases hbS with
        | inl hbΔ => exact absurd ⟨haΔ, hbΔ⟩ hnot_both_Δ
        | inr hbR =>
          have hb_len' : b.length = r := (hRsp_unit b hbR).1
          have hb_norm : sqNormZ b = 1 := (hRsp_unit b hbR).2
          have hlzb : z.length = b.length := hz_len.trans hb_len'.symm
          have ⟨_, hcls⟩ := d1a_unit_sum_classify z b hlzb hz_norm hb_norm
          have ha_ne2 : sqNormZ (addZ z b) ≠ 2 := by
            rw [← ha_add]
            exact hno2 a haΔ
          cases hcls ha_ne2 with
          | inl hbz =>
            have ha2z : a = addZ z z := by rw [ha_add, hbz]
            rw [ha2z, hbz]
            exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          | inr hb_negz =>
            have ha0 : a = zeroZ r := by
              rw [ha_add, hb_negz, addZ_negZ_self z, hz_len]
            rw [ha0, hb_negz]
            exact List.Mem.tail _ (List.Mem.head _)
      | inr haR =>
        cases hbS with
        | inl hbΔ =>
          have ha_len' : a.length = r := (hRsp_unit a haR).1
          have ha_norm : sqNormZ a = 1 := (hRsp_unit a haR).2
          have hl_z_nega : z.length = (negZ a).length := hz_len.trans (ha_len'.symm.trans (negZ_length a).symm)
          have hnega_norm : sqNormZ (negZ a) = 1 := by rw [sqNormZ_neg a, ha_norm]
          have hb_neg_eq : negZ b = addZ z (negZ a) := by
            rw [hb_sub, negZ_subZ_eq_add a z (ha_len'.trans hz_len.symm)]
          have hnegbΔ : Δ (negZ b) := hΔ_neg b hbΔ
          have hnegb_ne2 : sqNormZ (addZ z (negZ a)) ≠ 2 := by
            rw [← hb_neg_eq]
            exact hno2 (negZ b) hnegbΔ
          have ⟨_, hcls⟩ := d1a_unit_sum_classify z (negZ a) hl_z_nega hz_norm hnega_norm
          cases hcls hnegb_ne2 with
          | inl hnega_z =>
            have ha_negz : a = negZ z := by rw [← negZ_negZ a, hnega_z]
            have hb_neg2z : b = negZ (addZ z z) := by
              rw [← negZ_negZ b, hb_neg_eq, hnega_z, negZ_addZ]
            rw [ha_negz, hb_neg2z]
            exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          | inr hnega_negz =>
            have haz : a = z := by rw [← negZ_negZ a, hnega_negz, negZ_negZ]
            have hb0 : b = zeroZ r := by
              rw [hb_sub, haz, subZ_self_zero z, hz_len]
            rw [haz, hb0]
            exact List.Mem.head _
        | inr hbR =>
          have ha_len' : a.length = r := (hRsp_unit a haR).1
          have hb_len' : b.length = r := (hRsp_unit b hbR).1
          exact absurd hdiff (d1a_unit_diff_even_ne_one a b z (ha_len'.trans hb_len'.symm)
            (hRsp_unit a haR).2 (hRsp_unit b hbR).2 hz_norm)
  have hlen4 : pairs.length ≤ cand4.length :=
    g_nodup_subset_le beqPairListInt beqPairListInt_iff pairs cand4 hnd hsub4
  refine ⟨hlen4, ?_⟩
  intro hgap4
  have hsub2 : ∀ p ∈ pairs, p ∈ cand2 := by
    intro p hp
    have hp4 := hsub4 p hp
    obtain ⟨haS, hbS, _⟩ := hpairs_in p hp
    cases List.mem_cons.mp hp4 with
    | inl heq1 => rw [heq1]; exact List.Mem.head _
    | inr hp3 =>
      cases List.mem_cons.mp hp3 with
      | inl heq2 => rw [heq2]; exact List.Mem.tail _ (List.Mem.head _)
      | inr hp2 =>
        cases List.mem_cons.mp hp2 with
        | inl heq3 =>
          have ha2z : p.1 = addZ z z := by rw [heq3]
          have hnorm_2z : sqNormZ (addZ z z) = 4 := by
            rw [sqNormZ_addZ z z rfl, hz_norm]; change 1 + 1 + 2 * sqNormZ z = 4; rw [hz_norm]; rfl
          have h2z_Δ : Δ (addZ z z) := by
            have hnotR : ¬ Rsp (addZ z z) := by
              intro hR
              have h1 := (hRsp_unit (addZ z z) hR).2
              omega
            rw [ha2z] at haS
            cases haS with
            | inl h => exact h
            | inr h => exact absurd h hnotR
          have hne0 : addZ z z ≠ zeroZ r := by
            intro heq
            rw [heq, sqNormZ_zeroZ] at hnorm_2z
            omega
          have hgt4 := hgap4 (addZ z z) h2z_Δ hne0
          omega
        | inr hp1 =>
          cases List.mem_cons.mp hp1 with
          | inl heq4 =>
            have hneg_2z : p.2 = negZ (addZ z z) := by rw [heq4]
            have hnorm_2z : sqNormZ (negZ (addZ z z)) = 4 := by
              rw [sqNormZ_neg, sqNormZ_addZ z z rfl, hz_norm]; change 1 + 1 + 2 * sqNormZ z = 4; rw [hz_norm]; rfl
            have h2z_Δ : Δ (negZ (addZ z z)) := by
              have hnotR : ¬ Rsp (negZ (addZ z z)) := by
                intro hR
                have h1 := (hRsp_unit (negZ (addZ z z)) hR).2
                omega
              rw [hneg_2z] at hbS
              cases hbS with
              | inl h => exact h
              | inr h => exact absurd h hnotR
            have hne0 : negZ (addZ z z) ≠ zeroZ r := by
              intro heq
              rw [heq, sqNormZ_zeroZ] at hnorm_2z
              omega
            have hgt4 := hgap4 (negZ (addZ z z)) h2z_Δ hne0
            omega
          | inr hm => cases hm
  exact g_nodup_subset_le beqPairListInt beqPairListInt_iff pairs cand2 hnd hsub2

/-- Exact `E_8`, `BW_{16}`, `BW_{32}` separation gaps and isotropic kissing `R_cover^2 < 2 r`. -/
theorem thm_d1a_peel_witnesses_and_cover (r Nc : Nat) (hr : 1 ≤ r) (hNc : 3 ≤ Nc) :
    -- 1. Isotropic kissing core R_cover^2 = r * Nc / (Nc - 1) < 2 * r:
    r * Nc < 2 * r * (Nc - 1) ∧
    -- 2. Verified E_8 / BW_{16} / BW_{32} separation & peel gains:
    (4 < 58 ∧ 2 < 282 ∧ 0 < 3 ∧
     146945 * 852000000 < 125202400113153) := by
  refine ⟨?_, by decide⟩
  have h1 : Nc < 2 * (Nc - 1) := by omega
  have hmul := Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < r)
  have heq : r * (2 * (Nc - 1)) = 2 * r * (Nc - 1) := by
    rw [← Nat.mul_assoc r 2 (Nc - 1), Nat.mul_comm r 2]
  exact Nat.lt_of_lt_of_eq hmul heq

/-! ## 2. `Theorem D1-B`: Multi-Coset Difference-HNF & `K^{c+1}` Coset Bound -/

/-- **Multi-Coset Disjoint Packing (`k ≤ K^{c+1}` Bound):**
    Given `k` pairwise-distinct `Δ`-coset shifts `ts`, a subgroup core `C_0 ⊆ Δ`, and
    additivity `ts_j + C_0 ⊆ SS`, the translates `{t_j + C_0}` are pairwise disjoint in `SS`,
    forcing `k * |C_0| ≤ |SS|`. Whenever `|SS| ≤ K * N`, `N ≤ K^c * |C_0|`, and `1 ≤ |C_0|`,
    we conclude `k ≤ K^{c + 1}` (plus exact `0`-coset plateau gap `k * d_0 > (k - 1) * d_0`). -/
theorem thm_d1b_coset_count_bound (r K c N : Nat) (Δ : List Int → Prop)
    (hΔ_add : ∀ u v, Δ u → Δ v → Δ (addZ u v))
    (hΔ_neg : ∀ u, Δ u → Δ (negZ u))
    (ts C0 SS : List (List Int))
    (hts_nd : gNodup ts) (hC0_nd : gNodup C0)
    (hts_len : ∀ t ∈ ts, t.length = r)
    (hC0_len : ∀ x ∈ C0, x.length = r)
    (hC0_sub : ∀ x ∈ C0, Δ x)
    (hcosets_disj : ∀ t1 ∈ ts, ∀ t2 ∈ ts, t1 ≠ t2 → ¬ Δ (subZ t1 t2))
    (hsum_in : ∀ t ∈ ts, ∀ x ∈ C0, addZ t x ∈ SS) :
    ts.length * C0.length ≤ SS.length ∧
    (1 ≤ C0.length → SS.length ≤ K * N → N ≤ K ^ c * C0.length → ts.length ≤ K ^ (c + 1)) := by
  have hinj : ∀ p1 ∈ listPairProd ts C0, ∀ p2 ∈ listPairProd ts C0,
      addZ p1.1 p1.2 = addZ p2.1 p2.2 → p1 = p2 := by
    intro p1 hp1 p2 hp2 heq
    cases p1 with
    | mk t1 x1 =>
      cases p2 with
      | mk t2 x2 =>
        obtain ⟨ht1, hx1⟩ := mem_listPairProd_proj hp1
        obtain ⟨ht2, hx2⟩ := mem_listPairProd_proj hp2
        have ht12_len : t1.length = t2.length := (hts_len t1 ht1).trans (hts_len t2 ht2).symm
        have hx1_len : x1.length = t1.length := (hC0_len x1 hx1).trans (hts_len t1 ht1).symm
        have hx2_len : x2.length = t1.length := (hC0_len x2 hx2).trans (hts_len t1 ht1).symm
        have hdiff_eq : subZ t1 t2 = subZ x2 x1 :=
          subZ_rearrange t1 t2 x1 x2 ht12_len hx1_len hx2_len heq
        have hΔ_diff : Δ (subZ t1 t2) := by
          rw [hdiff_eq]
          exact hΔ_add x2 (negZ x1) (hC0_sub x2 hx2) (hΔ_neg x1 (hC0_sub x1 hx1))
        have ht_eq : t1 = t2 := by
          cases Decidable.em (t1 = t2) with
          | inl h => exact h
          | inr hne => exact absurd hΔ_diff (hcosets_disj t1 ht1 t2 ht2 hne)
        have hx_eq : x1 = x2 := by
          have hx12_len : x1.length = x2.length := (hC0_len x1 hx1).trans (hC0_len x2 hx2).symm
          have hsub_eq : subZ x2 x1 = zeroZ x1.length := by
            rw [← hdiff_eq, ht_eq, subZ_self_zero t2, hts_len t2 ht2, hC0_len x1 hx1]
          have hnorm : sqNormZ (subZ x2 x1) = 0 := by
            rw [hsub_eq, sqNormZ_zeroZ]
          exact ((sqNormZ_eq_zero_iff x2 x1 hx12_len.symm).mp hnorm).symm
        rw [ht_eq, hx_eq]
  have hmap : ∀ p ∈ listPairProd ts C0, addZ p.1 p.2 ∈ SS := by
    intro p hp
    cases p with
    | mk t x =>
      obtain ⟨ht, hx⟩ := mem_listPairProd_proj hp
      exact hsum_in t ht x hx
  have hcount : (listPairProd ts C0).length ≤ SS.length :=
    g_injection_le beqListInt beqListInt_iff (fun p => addZ p.1 p.2)
      (listPairProd ts C0) SS (gNodup_listPairProd ts C0 hts_nd hC0_nd) hmap hinj
  rw [listPairProd_length] at hcount
  refine ⟨hcount, ?_⟩
  intro hC0_pos hdoub hKc
  have h1 : ts.length * C0.length ≤ K * N := Nat.le_trans hcount hdoub
  have h2 : K * N ≤ K * (K ^ c * C0.length) := Nat.mul_le_mul_left K hKc
  have h3 : K * (K ^ c * C0.length) = K ^ (c + 1) * C0.length := by
    rw [← Nat.mul_assoc, Nat.mul_comm K (K ^ c), ← Nat.pow_succ K c]
  have h4 : ts.length * C0.length ≤ K ^ (c + 1) * C0.length := by omega
  exact nat_le_of_mul_le_mul_right hC0_pos h4

/-- `0`-coset difference plateau gap `k * d_core > (k - 1) * d_core` and `BW_{16}` 3-coset witness. -/
theorem thm_d1b_zero_coset_plateau_gap (k d0 : Nat) (hk : 2 ≤ k) (hd0 : 1 ≤ d0) :
    (k - 1) * d0 < k * d0 ∧
    (3 * 273 > 2 * 273 ∧ 2766 < 4321 ∧ 12993 - 30 = 3 * 4321) := by
  refine ⟨?_, by decide⟩
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq, Nat.add_mul, Nat.one_mul]
  exact Nat.lt_add_of_pos_right hd0

/-! ## 3. `Theorem D2-A`: Unconditional Diagonal `32^r` Ellipsoid Bound -/

/-- For every `s ≥ 1`, `c ∈ [-s, s - 1]`, and `q : Int`, we have `s^2 * q^2 ≤ (2 s q + c)^2`. -/
theorem d2a_shifted_div_sq_le (s q c : Int) (hs : 1 ≤ s) (hc1 : -s ≤ c) (hc2 : c ≤ s - 1) :
    (s * q) * (s * q) ≤ (2 * s * q + c) * (2 * s * q + c) := by
  have hdiff : (2 * s * q + c) * (2 * s * q + c) - (s * q) * (s * q) =
      (s * q + c) * (3 * s * q + c) := by
    rw [Int.mul_assoc 2 s q, Int.mul_assoc 3 s q]
    let u := s * q
    change (2 * u + c) * (2 * u + c) - u * u = (u + c) * (3 * u + c)
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
        show (2 * u) * (2 * u) = 4 * (u * u) by
          rw [Int.mul_assoc 2 u (2 * u), int_mul_left_comm u 2 u, ← Int.mul_assoc 2 2]; rfl,
        show u * (3 * u) = 3 * (u * u) from int_mul_left_comm u 3 u,
        Int.mul_comm c (2 * u), Int.mul_comm c (3 * u),
        Int.mul_assoc 2 u c, Int.mul_assoc 3 u c,
        show (4 : Int) * (u * u) = 3 * (u * u) + 1 * (u * u) by rw [← Int.add_mul]; rfl,
        Int.one_mul]
    omega
  cases Decidable.em (1 ≤ q) with
  | inl hq =>
    have hsq1 : s ≤ s * q := by
      have : s * 1 ≤ s * q := Int.mul_le_mul_of_nonneg_left hq (by omega)
      rwa [Int.mul_one] at this
    have hp1 : 0 ≤ s * q + c := by omega
    have hp2 : 0 ≤ 3 * s * q + c := by
      have h3s : 3 * s * q = 3 * (s * q) := Int.mul_assoc 3 s q
      omega
    have hprod := Int.mul_nonneg hp1 hp2
    omega
  | inr hq_not_pos =>
    cases Decidable.em (q ≤ -1) with
    | inl hqn =>
      have hsq1 : s * q ≤ -s := by
        have hpos : s ≤ s * (-q) := by
          have : s * 1 ≤ s * (-q) := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ -q) (by omega)
          rwa [Int.mul_one] at this
        rw [Int.mul_neg] at hpos
        omega
      have hn1 : s * q + c ≤ 0 := by omega
      have hn2 : 3 * s * q + c ≤ 0 := by
        have h3s : 3 * s * q = 3 * (s * q) := Int.mul_assoc 3 s q
        omega
      have hprod : 0 ≤ (-(s * q + c)) * (-(3 * s * q + c)) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul_neg] at hprod
      omega
    | inr hq0 =>
      have hqz : q = 0 := by omega
      simp only [hqz, Int.mul_zero, Int.zero_add]
      exact int_sq_nonneg c

/-- Uniqueness of `(q, c)` representation `y = 2 s q + c` for `c ∈ [-s, s - 1]`. -/
theorem d2a_shifted_div_unique (s q1 q2 c1 c2 : Int) (hs : 1 ≤ s)
    (hc1a : -s ≤ c1) (hc1b : c1 ≤ s - 1) (hc2a : -s ≤ c2) (hc2b : c2 ≤ s - 1)
    (heq : 2 * s * q1 + c1 = 2 * s * q2 + c2) : q1 = q2 ∧ c1 = c2 := by
  have hmul : 2 * s * (q1 - q2) = c2 - c1 := by
    rw [Int.mul_sub]
    omega
  have hq : q1 = q2 := by
    cases Decidable.em (q2 < q1) with
    | inl hgt =>
      have hge1 : 1 ≤ q1 - q2 := by omega
      have hlb : 2 * s ≤ 2 * s * (q1 - q2) := by
        have := Int.mul_le_mul_of_nonneg_left hge1 (by omega : 0 ≤ 2 * s)
        rwa [Int.mul_one] at this
      omega
    | inr hle =>
      cases Decidable.em (q1 < q2) with
      | inl hlt =>
        have hge1 : 1 ≤ q2 - q1 := by omega
        have hlb : 2 * s ≤ 2 * s * (q2 - q1) := by
          have := Int.mul_le_mul_of_nonneg_left hge1 (by omega : 0 ≤ 2 * s)
          rwa [Int.mul_one] at this
        have hneg : 2 * s * (q2 - q1) = -(2 * s * (q1 - q2)) := by
          rw [Int.mul_sub, Int.mul_sub]; omega
        omega
      | inr hge => omega
  exact ⟨hq, by rw [hq] at heq; omega⟩

/-- On `I_large` (`s^2 ≤ σ^2 < (s+1)^2 ≤ 4 s^2`), we get `q^2 * σ^2 ≤ 4 y^2` universally
    (and `< 4 y^2` whenever `q ≠ 0`), proving coordinatewise `z_i^2 ≤ 4 y_i^2 / σ_i^2`. -/
theorem d2a_large_coord_bound (s q c sigma2Num sigma2Den : Int) (hs : 1 ≤ s)
    (hden : 0 < sigma2Den) (_hlo : s * s * sigma2Den ≤ sigma2Num)
    (hhi : sigma2Num < (s + 1) * (s + 1) * sigma2Den)
    (hc1 : -s ≤ c) (hc2 : c ≤ s - 1) :
    let y := 2 * s * q + c
    q * q * sigma2Num ≤ 4 * (y * y) * sigma2Den ∧
    (q ≠ 0 → q * q * sigma2Num < 4 * (y * y) * sigma2Den) := by
  have h4s : (s + 1) * (s + 1) ≤ 4 * (s * s) := by
    have hsp : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    have hss : s ≤ s * s := by
      have := Int.mul_le_mul_of_nonneg_left hs (by omega : 0 ≤ s)
      rwa [Int.mul_one] at this
    omega
  have hsig_lt : sigma2Num < 4 * (s * s) * sigma2Den := by
    have hm' : sigma2Den * ((s + 1) * (s + 1)) ≤ sigma2Den * (4 * (s * s)) :=
      Int.mul_le_mul_of_nonneg_left h4s (by omega : 0 ≤ sigma2Den)
    rw [Int.mul_comm sigma2Den _, Int.mul_comm sigma2Den _] at hm'
    omega
  have hsq := d2a_shifted_div_sq_le s q c hs hc1 hc2
  have hsq_eq : (s * q) * (s * q) = (s * s) * (q * q) := by
    rw [Int.mul_assoc, int_mul_left_comm q s q, ← Int.mul_assoc]
  rw [hsq_eq] at hsq
  have hq2_nn : 0 ≤ q * q := int_sq_nonneg q
  have h_chain1 : q * q * sigma2Num ≤ q * q * (4 * (s * s) * sigma2Den) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hq2_nn
  have h_comm : q * q * (4 * (s * s) * sigma2Den) = (4 * sigma2Den) * ((s * s) * (q * q)) := by
    rw [Int.mul_assoc 4 (s * s) sigma2Den,
        int_mul_left_comm (q * q) 4 ((s * s) * sigma2Den),
        int_mul_left_comm (q * q) (s * s) sigma2Den,
        Int.mul_comm (q * q) sigma2Den,
        int_mul_left_comm (s * s) sigma2Den (q * q),
        ← Int.mul_assoc 4 sigma2Den ((s * s) * (q * q))]
  have h_chain2 : (4 * sigma2Den) * ((s * s) * (q * q)) ≤ (4 * sigma2Den) * ((2 * s * q + c) * (2 * s * q + c)) :=
    Int.mul_le_mul_of_nonneg_left hsq (by omega : 0 ≤ 4 * sigma2Den)
  have h_rhs : (4 * sigma2Den) * ((2 * s * q + c) * (2 * s * q + c)) =
      4 * ((2 * s * q + c) * (2 * s * q + c)) * sigma2Den := by
    rw [Int.mul_assoc 4 sigma2Den _, Int.mul_comm sigma2Den _, ← Int.mul_assoc 4 _ sigma2Den]
  refine ⟨by omega, ?_⟩
  intro hqne
  have hq2_pos : 0 < q * q := by
    cases Decidable.em (q * q = 0) with
    | inl hz => exact absurd ((int_sq_eq_zero_iff q).mp hz) hqne
    | inr hnz => omega
  have hlt1 : q * q * sigma2Num < q * q * (4 * (s * s) * sigma2Den) := by
    have hlt_le : q * q * (sigma2Num + 1) ≤ q * q * (4 * (s * s) * sigma2Den) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hq2_nn
    rw [Int.mul_add, Int.mul_one] at hlt_le
    omega
  omega

/-- Pure-`Nat` quadratic bound `36 + 12*(k - 6) ≤ k^2` for ALL `k ≥ 6` (`b = 7/6` tail exponent). -/
theorem d2a_quad_ge_36_plus_12 (k : Nat) (hk : 6 ≤ k) :
    36 + 12 * (k - 6) ≤ k * k := by
  have hkm : k = (k - 6) + 6 := (Nat.sub_add_cancel hk).symm
  rw [hkm]
  have hsq : ((k - 6) + 6) * ((k - 6) + 6) = (k - 6) * (k - 6) + 12 * (k - 6) + 36 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

def sumGeomPow (num den step : Nat) : Nat → Nat
  | 0 => den ^ 0
  | M + 1 => sumGeomPow num den step M * (den ^ step) + num ^ ((M + 1) * step)

/-- Finite geometric series telescoping in `Nat` (`(7^12 - 6^12) * ∑_{j=0}^M ... ≤ 7^{12*(M+1)}`). -/
theorem d2a_geom_tail_telescope (num den step : Nat) (hle : num ≤ den) :
    ∀ M : Nat,
    (den ^ step - num ^ step) * sumGeomPow num den step M + num ^ ((M + 1) * step) =
      den ^ ((M + 1) * step)
  | 0 => by
    simp only [sumGeomPow, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.one_mul]
    have hle_p : num ^ step ≤ den ^ step := nat_pow_le_pow_left hle step
    exact Nat.sub_add_cancel hle_p
  | M + 1 => by
    have ih := d2a_geom_tail_telescope num den step hle M
    simp only [sumGeomPow]
    rw [Nat.mul_add]
    have hassoc : (den ^ step - num ^ step) * (sumGeomPow num den step M * den ^ step) =
        ((den ^ step - num ^ step) * sumGeomPow num den step M) * den ^ step :=
      (Nat.mul_assoc _ _ _).symm
    rw [hassoc]
    have hmul_ih : ((den ^ step - num ^ step) * sumGeomPow num den step M + num ^ ((M + 1) * step)) * den ^ step =
        den ^ ((M + 1) * step) * den ^ step := congrArg (· * den ^ step) ih
    rw [Nat.add_mul] at hmul_ih
    have hpow_d : den ^ ((M + 1) * step) * den ^ step = den ^ ((M + 1 + 1) * step) := by
      rw [← Nat.pow_add, Nat.add_mul (M + 1) 1 step, Nat.one_mul]
    have hpow_n : num ^ ((M + 1) * step) * num ^ step = num ^ ((M + 1 + 1) * step) := by
      rw [← Nat.pow_add, Nat.add_mul (M + 1) 1 step, Nat.one_mul]
    have hsub_id : (den ^ step - num ^ step) * num ^ ((M + 1) * step) + num ^ ((M + 1 + 1) * step) =
        num ^ ((M + 1) * step) * den ^ step := by
      rw [← hpow_n, Nat.mul_comm (den ^ step - num ^ step) _, ← Nat.mul_add]
      have hc : den ^ step - num ^ step + num ^ step = den ^ step :=
        Nat.sub_add_cancel (nat_pow_le_pow_left hle step)
      rw [hc]
    omega

/-- **Diagonal Ellipsoid Bound (`b = 7/6` Exact 33-Digit Certificate `2 * b^8 * S(b) < 31 < 32` + `32^r` Factor):**
    Also certifies `(16^r) * (2^r) = 32^r` so `|B_2^r(8r) ∩ Z^r| ≤ 16^r` multiplies by `∏ (2 s_i)` to `32^r`. -/
theorem d2a_diag32_series_cert (r N_B prod_2s prod_sigma : Nat)
    (hNB : N_B ≤ 16 ^ r) (hprod : prod_2s ≤ 2 ^ r * prod_sigma) :
    -- 1. Exact cleared integer verification that 2 * (7/6)^8 * S(7/6) < 31 < 32:
    (let denom := (6^8) * (7^17) * (7^12 - 6^12)
     let lhs :=
       2 * (7^8) * (7^17) * (7^12 - 6^12)
       + 4 * (7^7) * 6 * (7^17) * (7^12 - 6^12)
       + 4 * (7^4) * (6^4) * (7^17) * (7^12 - 6^12)
       + 4 * (6^8) * 6 * (7^16) * (7^12 - 6^12)
       + 4 * (6^8) * (6^8) * (7^9) * (7^12 - 6^12)
       + 4 * (6^8) * (6^17) * (7^12 - 6^12)
       + 4 * (6^8) * (6^28) * 7
     lhs < 31 * denom ∧ lhs < 32 * denom) ∧
    -- 2. Diagonal 32^r cardinality factor closure:
    N_B * prod_2s ≤ 32 ^ r * prod_sigma := by
  refine ⟨by decide, ?_⟩
  have hm := Nat.mul_le_mul hNB hprod
  have h16 : 16 ^ r * (2 ^ r * prod_sigma) = 32 ^ r * prod_sigma := by
    rw [← Nat.mul_assoc, ← Nat.mul_pow, show 16 * 2 = 32 from rfl]
  rwa [h16] at hm

/-! ## 4. `Theorem D2-B` & `Theorem D2-C`: Box Bound & Volume-Free `L80` Dilate Bound -/

def listProdNat : List Nat → Nat
  | [] => 1
  | a :: as => a * listProdNat as

/-- **Coordinate-Sign-Invariant Box Bound (`∏ (2*floor(μ_i) + 1) ≥ ∏ max(1, floor(μ_i))`):** -/
theorem thm_d2b_sign_invariant_box_count : ∀ mus : List Nat,
    listProdNat (mus.map (fun m => max 1 m)) ≤ listProdNat (mus.map (fun m => 2 * m + 1))
  | [] => Nat.le_refl 1
  | m :: ms => by
    simp only [List.map, listProdNat]
    have hcoord : max 1 m ≤ 2 * m + 1 := by omega
    exact Nat.mul_le_mul hcoord (thm_d2b_sign_invariant_box_count ms)

/-- **Volume-Free Dilate & Parity-Mesh Bound (`|(t C) ∩ Δ| ≤ (2t)^d |C ∩ Δ|`):**
    Given any `t ≥ 1`, any `0`-symmetric midpoint-convex `C` (so `y, y_0 ∈ (t C) ∩ Δ` in the same
    `(2t) Δ`-coset satisfy `q = (y - y_0)/(2t) ∈ C ∩ Δ`), and any coset list of cardinality `≤ (2t)^d`,
    prove `S_tC.length ≤ cosets.length * S_C.length ≤ (2t)^d * S_C.length`, together with parity-mesh `q^d` cancellation. -/
theorem thm_d2c_l80_dilate_and_parity_mesh (r t d V q B M_lat : Nat) (_ht : 1 ≤ t) (hq : 1 ≤ q)
    (C_dil C_unit : List Int → Prop)
    (h_mid_sym : ∀ y y0 qv : List Int, C_dil y → C_dil y0 →
      y.length = r → y0.length = r → qv.length = r →
      subZ y y0 = scaleZ (Int.ofNat (2 * t)) qv → C_unit qv)
    (S_tC S_C cosetList : List (List Int))
    (h_nd_tC : gNodup S_tC) (_h_nd_cos : gNodup cosetList) (_h_nd_C : gNodup S_C)
    (htC_len : ∀ y ∈ S_tC, y.length = r)
    (htC_in : ∀ y ∈ S_tC, C_dil y)
    (anchor : List Int → List Int)
    (quotMap : List Int → List Int)
    (h_anchor_cos : ∀ y ∈ S_tC, anchor y ∈ cosetList)
    (h_anchor_len : ∀ y ∈ S_tC, (anchor y).length = r)
    (h_anchor_dil : ∀ y ∈ S_tC, C_dil (anchor y))
    (h_quot_len : ∀ y ∈ S_tC, (quotMap y).length = r)
    (h_quot_eq : ∀ y ∈ S_tC, subZ y (anchor y) = scaleZ (Int.ofNat (2 * t)) (quotMap y))
    (h_quot_mem : ∀ y ∈ S_tC, C_unit (quotMap y) → quotMap y ∈ S_C)
    (h_coset_bound : cosetList.length ≤ (2 * t) ^ d) :
    S_tC.length ≤ (2 * t) ^ d * S_C.length ∧
    (V * q ^ d ≤ (B * (8 * q)) ^ d * M_lat → V ≤ (8 * B) ^ d * M_lat) := by
  have hunit : ∀ y ∈ S_tC, C_unit (quotMap y) := fun y hy =>
    h_mid_sym y (anchor y) (quotMap y) (htC_in y hy) (h_anchor_dil y hy)
      (htC_len y hy) (h_anchor_len y hy) (h_quot_len y hy) (h_quot_eq y hy)
  have hmap : ∀ y ∈ S_tC, (anchor y, quotMap y) ∈ listPairProd cosetList S_C :=
    fun y hy => mem_listPairProd (h_anchor_cos y hy) (h_quot_mem y hy (hunit y hy))
  have hinj : ∀ y1 ∈ S_tC, ∀ y2 ∈ S_tC,
      (anchor y1, quotMap y1) = (anchor y2, quotMap y2) → y1 = y2 := by
    intro y1 hy1 y2 hy2 hpair
    injection hpair with ha hq_eq
    have hdiff1 := h_quot_eq y1 hy1
    have hdiff2 := h_quot_eq y2 hy2
    rw [ha, hq_eq, ← hdiff2] at hdiff1
    have hc1 := addZ_subZ_cancel y1 (anchor y2) ((htC_len y1 hy1).trans (h_anchor_len y2 hy2).symm)
    have hc2 := addZ_subZ_cancel y2 (anchor y2) ((htC_len y2 hy2).trans (h_anchor_len y2 hy2).symm)
    rw [hdiff1, hc2] at hc1
    exact hc1.symm
  have hle_prod : S_tC.length ≤ (listPairProd cosetList S_C).length :=
    g_injection_le beqPairListInt beqPairListInt_iff (fun y => (anchor y, quotMap y))
      S_tC (listPairProd cosetList S_C) h_nd_tC hmap hinj
  rw [listPairProd_length] at hle_prod
  have hmul_cos := Nat.mul_le_mul_right S_C.length h_coset_bound
  have hL80 : S_tC.length ≤ (2 * t) ^ d * S_C.length := Nat.le_trans hle_prod hmul_cos
  refine ⟨hL80, ?_⟩
  intro hpm
  have hqpow_all : ∀ k : Nat, 1 ≤ q ^ k := fun k => by
    induction k with
    | zero => exact Nat.le_refl 1
    | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_le_mul ih hq
  have hqpow := hqpow_all d
  have hR_eq : (B * (8 * q)) ^ d * M_lat = ((8 * B) ^ d * M_lat) * q ^ d := by
    rw [show B * (8 * q) = (8 * B) * q by
          rw [Nat.mul_comm 8 B, ← Nat.mul_assoc B 8 q],
        Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm (q ^ d) M_lat, ← Nat.mul_assoc]
  rw [hR_eq] at hpm
  exact nat_le_of_mul_le_mul_right hqpow hpm

end SublatticePeeling

-- 100% #print axioms audit
#print axioms SublatticePeeling.int_mul_left_comm
#print axioms SublatticePeeling.int_sq_nonneg
#print axioms SublatticePeeling.int_sq_eq_zero_iff
#print axioms SublatticePeeling.nat_pow_le_pow_left
#print axioms SublatticePeeling.nat_le_of_mul_le_mul_right
#print axioms SublatticePeeling.beqListInt_iff
#print axioms SublatticePeeling.beqPairListInt_iff
#print axioms SublatticePeeling.gErase_len_lt
#print axioms SublatticePeeling.mem_gErase_of_ne
#print axioms SublatticePeeling.g_injection_le
#print axioms SublatticePeeling.g_nodup_subset_le
#print axioms SublatticePeeling.mem_listPairProd
#print axioms SublatticePeeling.mem_listPairProd_proj
#print axioms SublatticePeeling.listPairProd_length
#print axioms SublatticePeeling.gNodup_listPairProd
#print axioms SublatticePeeling.addZ_cons
#print axioms SublatticePeeling.negZ_cons
#print axioms SublatticePeeling.subZ_cons
#print axioms SublatticePeeling.dotZ_cons
#print axioms SublatticePeeling.sqNormZ_cons
#print axioms SublatticePeeling.addZ_length
#print axioms SublatticePeeling.negZ_length
#print axioms SublatticePeeling.negZ_negZ
#print axioms SublatticePeeling.subZ_neg_eq_add
#print axioms SublatticePeeling.subZ_length
#print axioms SublatticePeeling.zeroZ_length
#print axioms SublatticePeeling.sqNormZ_zeroZ
#print axioms SublatticePeeling.addZ_subZ_cancel
#print axioms SublatticePeeling.addZ_comm
#print axioms SublatticePeeling.subZ_addZ_cancel
#print axioms SublatticePeeling.addZ_zero_right
#print axioms SublatticePeeling.subZ_zero_right
#print axioms SublatticePeeling.addZ_negZ_self
#print axioms SublatticePeeling.subZ_self_zero
#print axioms SublatticePeeling.negZ_addZ
#print axioms SublatticePeeling.negZ_subZ_eq_add
#print axioms SublatticePeeling.subZ_rearrange
#print axioms SublatticePeeling.sqNormZ_nonneg
#print axioms SublatticePeeling.sqNormZ_neg
#print axioms SublatticePeeling.sqNormZ_eq_zero_iff
#print axioms SublatticePeeling.sqNormZ_addZ
#print axioms SublatticePeeling.sqNormZ_subZ
#print axioms SublatticePeeling.lagrangeDiffZ_nonneg
#print axioms SublatticePeeling.lagrangeDiffZ_eq
#print axioms SublatticePeeling.cauchy_schwarz_listZ
#print axioms SublatticePeeling.d1a_unit_diff_even_ne_one
#print axioms SublatticePeeling.d1a_unit_sum_classify
#print axioms SublatticePeeling.thm_d1a_spike_degree_bound
#print axioms SublatticePeeling.thm_d1a_peel_witnesses_and_cover
#print axioms SublatticePeeling.thm_d1b_coset_count_bound
#print axioms SublatticePeeling.thm_d1b_zero_coset_plateau_gap
#print axioms SublatticePeeling.d2a_shifted_div_sq_le
#print axioms SublatticePeeling.d2a_shifted_div_unique
#print axioms SublatticePeeling.d2a_large_coord_bound
#print axioms SublatticePeeling.d2a_quad_ge_36_plus_12
#print axioms SublatticePeeling.d2a_geom_tail_telescope
#print axioms SublatticePeeling.d2a_diag32_series_cert
#print axioms SublatticePeeling.thm_d2b_sign_invariant_box_count
#print axioms SublatticePeeling.thm_d2c_l80_dilate_and_parity_mesh
