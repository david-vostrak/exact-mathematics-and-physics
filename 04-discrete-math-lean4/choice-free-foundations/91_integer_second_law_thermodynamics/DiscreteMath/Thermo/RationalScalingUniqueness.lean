-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.Thermo.RationalScalingUniqueness

theorem nat_pow_lt_iff {x y k : Nat} (hk : 0 < k) : x < y ↔ x ^ k < y ^ k := by
  constructor
  · intro h
    exact Nat.pow_lt_pow_left h (Nat.ne_of_gt hk)
  · intro h
    exact Nat.lt_of_not_le (fun hle => Nat.not_le_of_lt h (Nat.pow_le_pow_left hle k))

theorem nat_pow_le_iff {x y k : Nat} (hk : 0 < k) : x ≤ y ↔ x ^ k ≤ y ^ k := by
  constructor
  · intro h
    exact Nat.pow_le_pow_left h k
  · intro h
    exact Nat.le_of_not_lt (fun hlt => Nat.not_le_of_lt ((nat_pow_lt_iff hk).mp hlt) h)

structure PosQ where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

namespace PosQ

def le (a b : PosQ) : Prop := a.num * b.den ≤ b.num * a.den

def mul (a b : PosQ) : PosQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.num_pos b.num_pos, Nat.mul_pos a.den_pos b.den_pos⟩

def pow (a : PosQ) (k : Nat) : PosQ :=
  ⟨a.num ^ k, a.den ^ k, Nat.pow_pos a.num_pos, Nat.pow_pos a.den_pos⟩

instance (a b : PosQ) : Decidable (le a b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

theorem ext' {a b : PosQ} (h1 : a.num = b.num) (h2 : a.den = b.den) : a = b := by
  cases a
  cases b
  simp only at h1 h2
  subst h1
  subst h2
  rfl

theorem le_refl (a : PosQ) : le a a := Nat.le_refl _

theorem le_total (a b : PosQ) : le a b ∨ le b a := Nat.le_total _ _

theorem le_trans {a b c : PosQ} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have h3 : (a.num * b.den) * (b.num * c.den) ≤ (b.num * a.den) * (c.num * b.den) :=
    Nat.mul_le_mul h1 h2
  have e1 : (a.num * b.den) * (b.num * c.den) = (a.num * c.den) * (b.num * b.den) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : (b.num * a.den) * (c.num * b.den) = (c.num * a.den) * (b.num * b.den) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, e2] at h3
  exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos b.num_pos b.den_pos)

theorem pow_le_iff (a b : PosQ) {k : Nat} (hk : 0 < k) : le a b ↔ le (pow a k) (pow b k) := by
  unfold le pow
  simp only
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact nat_pow_le_iff hk

theorem mul_le_mul_right_iff (a b c : PosQ) : le (mul a c) (mul b c) ↔ le a b := by
  unfold le mul
  simp only
  have e1 : a.num * c.num * (b.den * c.den) = (a.num * b.den) * (c.num * c.den) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : b.num * c.num * (a.den * c.den) = (b.num * a.den) * (c.num * c.den) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, e2]
  have hc : 0 < c.num * c.den := Nat.mul_pos c.num_pos c.den_pos
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h hc, fun h => Nat.mul_le_mul_right _ h⟩

theorem pow_pow (a : PosQ) (j k : Nat) : pow (pow a j) k = pow a (j * k) :=
  ext' (by simp only [pow, Nat.pow_mul]) (by simp only [pow, Nat.pow_mul])

theorem pow_mul_distrib (a b : PosQ) (k : Nat) : pow (mul a b) k = mul (pow a k) (pow b k) :=
  ext' (by simp only [pow, mul, Nat.mul_pow]) (by simp only [pow, mul, Nat.mul_pow])

theorem mul_pow_add (a : PosQ) (j k : Nat) : mul (pow a j) (pow a k) = pow a (j + k) :=
  ext' (by simp only [pow, mul, Nat.pow_add]) (by simp only [pow, mul, Nat.pow_add])

theorem pow_one (a : PosQ) : pow a 1 = a := ext' (by simp only [pow, Nat.pow_one]) (by simp only [pow, Nat.pow_one])

theorem mul_comm (a b : PosQ) : mul a b = mul b a :=
  ext' (by simp only [mul, Nat.mul_comm]) (by simp only [mul, Nat.mul_comm])

theorem mul_assoc (a b c : PosQ) : mul (mul a b) c = mul a (mul b c) :=
  ext' (by simp only [mul, Nat.mul_assoc]) (by simp only [mul, Nat.mul_assoc])

end PosQ

structure Hull where
  r : PosQ
  q : Nat
  q_pos : 0 < q

namespace Hull

def le (X Y : Hull) : Prop := PosQ.le (PosQ.pow X.r Y.q) (PosQ.pow Y.r X.q)

def eqv (X Y : Hull) : Prop := le X Y ∧ le Y X

instance (X Y : Hull) : Decidable (le X Y) :=
  inferInstanceAs (Decidable (PosQ.le (PosQ.pow X.r Y.q) (PosQ.pow Y.r X.q)))

def ofPosQ (a : PosQ) : Hull := ⟨a, 1, Nat.one_pos⟩

def lift (X : Hull) (k : Nat) (hk : 0 < k) : Hull := ⟨PosQ.pow X.r k, X.q * k, Nat.mul_pos X.q_pos hk⟩

def mul (X Y : Hull) : Hull :=
  ⟨PosQ.mul (PosQ.pow X.r Y.q) (PosQ.pow Y.r X.q), X.q * Y.q, Nat.mul_pos X.q_pos Y.q_pos⟩

def scale (X : Hull) (u v : Nat) (_hu : 0 < u) (hv : 0 < v) : Hull :=
  ⟨PosQ.pow X.r u, X.q * v, Nat.mul_pos X.q_pos hv⟩

theorem ofPosQ_le_iff (a b : PosQ) : le (ofPosQ a) (ofPosQ b) ↔ PosQ.le a b := by
  unfold le ofPosQ
  simp only [PosQ.pow_one]

theorem le_refl (X : Hull) : le X X := PosQ.le_refl _

theorem le_total (X Y : Hull) : le X Y ∨ le Y X := PosQ.le_total _ _

theorem le_lift_left (X Y : Hull) (k : Nat) (hk : 0 < k) : le (lift X k hk) Y ↔ le X Y := by
  unfold le lift
  simp only
  rw [PosQ.pow_pow, PosQ.pow_le_iff (PosQ.pow X.r Y.q) (PosQ.pow Y.r X.q) hk,
    PosQ.pow_pow, PosQ.pow_pow, Nat.mul_comm k Y.q]

theorem le_lift_right (X Y : Hull) (k : Nat) (hk : 0 < k) : le X (lift Y k hk) ↔ le X Y := by
  unfold le lift
  simp only
  rw [PosQ.pow_pow, PosQ.pow_le_iff (PosQ.pow X.r Y.q) (PosQ.pow Y.r X.q) hk,
    PosQ.pow_pow, PosQ.pow_pow, Nat.mul_comm k X.q]

theorem le_same_index (X Y : Hull) (h : X.q = Y.q) : le X Y ↔ PosQ.le X.r Y.r := by
  unfold le
  rw [h]
  exact (PosQ.pow_le_iff X.r Y.r Y.q_pos).symm

theorem le_trans {X Y Z : Hull} (h1 : le X Y) (h2 : le Y Z) : le X Z := by
  have hYZ : 0 < Y.q * Z.q := Nat.mul_pos Y.q_pos Z.q_pos
  have hXZ : 0 < X.q * Z.q := Nat.mul_pos X.q_pos Z.q_pos
  have hXY : 0 < X.q * Y.q := Nat.mul_pos X.q_pos Y.q_pos
  have iXY : (lift X (Y.q * Z.q) hYZ).q = (lift Y (X.q * Z.q) hXZ).q := by
    simp only [lift, Nat.mul_left_comm]
  have iYZ : (lift Y (X.q * Z.q) hXZ).q = (lift Z (X.q * Y.q) hXY).q := by
    simp only [lift, Nat.mul_comm, Nat.mul_left_comm]
  have iXZ : (lift X (Y.q * Z.q) hYZ).q = (lift Z (X.q * Y.q) hXY).q := iXY.trans iYZ
  have a1 := (le_same_index _ _ iXY).mp
    ((le_lift_right _ _ _ hXZ).mpr ((le_lift_left _ _ _ hYZ).mpr h1))
  have a2 := (le_same_index _ _ iYZ).mp
    ((le_lift_right _ _ _ hXY).mpr ((le_lift_left _ _ _ hXZ).mpr h2))
  have a3 := (le_same_index _ _ iXZ).mpr (PosQ.le_trans a1 a2)
  exact (le_lift_left _ _ _ hYZ).mp ((le_lift_right _ _ _ hXY).mp a3)

theorem eqv_lift (X : Hull) (k : Nat) (hk : 0 < k) : eqv (lift X k hk) X :=
  ⟨(le_lift_left X X k hk).mpr (le_refl X), (le_lift_right X X k hk).mpr (le_refl X)⟩

theorem mul_le_mul_right_iff (X Y Z : Hull) : le (mul X Z) (mul Y Z) ↔ le X Y := by
  unfold le mul
  simp only
  rw [PosQ.pow_mul_distrib, PosQ.pow_mul_distrib, PosQ.pow_pow, PosQ.pow_pow, PosQ.pow_pow,
    PosQ.pow_pow]
  have ez : Z.q * (Y.q * Z.q) = Z.q * Z.q * Y.q := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have ez2 : Z.q * (X.q * Z.q) = Z.q * Z.q * X.q := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have ec : X.q * (Y.q * Z.q) = Y.q * (X.q * Z.q) := by
    simp only [Nat.mul_left_comm]
  rw [ec, PosQ.mul_le_mul_right_iff, ez, ez2, Nat.mul_comm (Z.q * Z.q) Y.q,
    Nat.mul_comm (Z.q * Z.q) X.q, ← PosQ.pow_pow X.r Y.q, ← PosQ.pow_pow Y.r X.q]
  exact (PosQ.pow_le_iff _ _ (Nat.mul_pos Z.q_pos Z.q_pos)).symm

theorem le_scale_iff (X Y : Hull) (u v : Nat) (hu : 0 < u) (hv : 0 < v) :
    le (scale X u v hu hv) (scale Y u v hu hv) ↔ le X Y := by
  unfold le scale
  simp only
  rw [PosQ.pow_pow, PosQ.pow_pow]
  have e1 : u * (Y.q * v) = Y.q * (u * v) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : u * (X.q * v) = X.q * (u * v) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, e2, ← PosQ.pow_pow X.r Y.q, ← PosQ.pow_pow Y.r X.q]
  exact (PosQ.pow_le_iff _ _ (Nat.mul_pos hu hv)).symm

theorem ext' {X Y : Hull} (h1 : X.r = Y.r) (h2 : X.q = Y.q) : X = Y := by
  cases X
  cases Y
  simp only at h1 h2
  subst h1
  subst h2
  rfl

theorem eqv_refl (X : Hull) : eqv X X := ⟨le_refl X, le_refl X⟩

theorem eqv_symm {X Y : Hull} (h : eqv X Y) : eqv Y X := ⟨h.2, h.1⟩

theorem eqv_trans {X Y Z : Hull} (h1 : eqv X Y) (h2 : eqv Y Z) : eqv X Z :=
  ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩

theorem mul_ofPosQ (a b : PosQ) : mul (ofPosQ a) (ofPosQ b) = ofPosQ (PosQ.mul a b) :=
  ext' (by simp only [mul, ofPosQ, PosQ.pow_one]) rfl

theorem mul_comm_eq (X Y : Hull) : mul X Y = mul Y X :=
  ext' (PosQ.mul_comm _ _) (Nat.mul_comm _ _)

theorem mul_assoc_eq (X Y Z : Hull) : mul (mul X Y) Z = mul X (mul Y Z) := by
  apply ext'
  · simp only [mul, PosQ.pow_mul_distrib, PosQ.pow_pow, PosQ.mul_assoc]
    have e1 : Y.q * Z.q = Y.q * Z.q := rfl
    have e2 : X.q * Z.q = Z.q * X.q := Nat.mul_comm _ _
    have e3 : X.q * Y.q = Y.q * X.q := Nat.mul_comm _ _
    rw [e2, e3]
  · exact Nat.mul_assoc _ _ _

theorem scale_mul_hom (X Y : Hull) (u v : Nat) (hu : 0 < u) (hv : 0 < v) :
    mul (scale X u v hu hv) (scale Y u v hu hv) = lift (scale (mul X Y) u v hu hv) v hv := by
  apply ext'
  · simp only [mul, scale, lift, PosQ.pow_mul_distrib, PosQ.pow_pow]
    have e1 : u * (Y.q * v) = Y.q * (u * v) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    have e2 : u * (X.q * v) = X.q * (u * v) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [e1, e2, Nat.mul_assoc Y.q u v, Nat.mul_assoc X.q u v]
  · simp only [mul, scale, lift, Nat.mul_comm, Nat.mul_left_comm]

theorem scale_mul_eqv (X Y : Hull) (u v : Nat) (hu : 0 < u) (hv : 0 < v) :
    eqv (scale (mul X Y) u v hu hv) (mul (scale X u v hu hv) (scale Y u v hu hv)) := by
  rw [scale_mul_hom]
  exact eqv_symm (eqv_lift _ v hv)

theorem scale_add_eq (X : Hull) (u1 u2 v : Nat) (h1 : 0 < u1) (h2 : 0 < u2) (hv : 0 < v) :
    mul (scale X u1 v h1 hv) (scale X u2 v h2 hv)
      = lift (scale X (u1 + u2) v (Nat.add_pos_left h1 u2) hv) (X.q * v)
          (Nat.mul_pos X.q_pos hv) := by
  apply ext'
  · simp only [mul, scale, lift, PosQ.pow_pow, PosQ.mul_pow_add, Nat.add_mul]
  · rfl

theorem scale_add_eqv (X : Hull) (u1 u2 v : Nat) (h1 : 0 < u1) (h2 : 0 < u2) (hv : 0 < v) :
    eqv (mul (scale X u1 v h1 hv) (scale X u2 v h2 hv))
      (scale X (u1 + u2) v (Nat.add_pos_left h1 u2) hv) := by
  rw [scale_add_eq]
  exact eqv_lift _ _ _

theorem scale_scale (X : Hull) (u1 v1 u2 v2 : Nat) (hu1 : 0 < u1) (hv1 : 0 < v1)
    (hu2 : 0 < u2) (hv2 : 0 < v2) :
    scale (scale X u2 v2 hu2 hv2) u1 v1 hu1 hv1
      = scale X (u2 * u1) (v2 * v1) (Nat.mul_pos hu2 hu1) (Nat.mul_pos hv2 hv1) :=
  ext' (PosQ.pow_pow _ _ _) (Nat.mul_assoc _ _ _)

theorem scale_one (X : Hull) : scale X 1 1 Nat.one_pos Nat.one_pos = X :=
  ext' (PosQ.pow_one _) (Nat.mul_one _)

theorem scale_frac_invariant (X : Hull) (u v k : Nat) (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) :
    scale X (u * k) (v * k) (Nat.mul_pos hu hk) (Nat.mul_pos hv hk)
      = lift (scale X u v hu hv) k hk :=
  ext' (PosQ.pow_pow _ _ _).symm (Nat.mul_assoc _ _ _).symm

def two : PosQ := ⟨2, 1, by decide, by decide⟩
def three : PosQ := ⟨3, 1, by decide, by decide⟩

example : le ⟨two, 2, by decide⟩ ⟨three, 3, by decide⟩ := by decide
example : ¬ le ⟨three, 3, by decide⟩ ⟨two, 2, by decide⟩ := by decide

end Hull

theorem root_le_iff {a b p q r s x y : Nat} (hq : 0 < q) (hs : 0 < s)
    (hx : x ^ q = a ^ p) (hy : y ^ s = b ^ r) :
    x ≤ y ↔ a ^ (p * s) ≤ b ^ (r * q) := by
  have hqs : 0 < q * s := Nat.mul_pos hq hs
  rw [nat_pow_le_iff hqs]
  have e1 : x ^ (q * s) = a ^ (p * s) := by rw [Nat.pow_mul, hx, ← Nat.pow_mul]
  have e2 : y ^ (q * s) = b ^ (r * q) := by
    rw [Nat.mul_comm q s, Nat.pow_mul, hy, ← Nat.pow_mul]
  rw [e1, e2]

theorem root_lt_iff {a b p q r s x y : Nat} (hq : 0 < q) (hs : 0 < s)
    (hx : x ^ q = a ^ p) (hy : y ^ s = b ^ r) :
    x < y ↔ a ^ (p * s) < b ^ (r * q) := by
  have hqs : 0 < q * s := Nat.mul_pos hq hs
  rw [nat_pow_lt_iff hqs]
  have e1 : x ^ (q * s) = a ^ (p * s) := by rw [Nat.pow_mul, hx, ← Nat.pow_mul]
  have e2 : y ^ (q * s) = b ^ (r * q) := by
    rw [Nat.mul_comm q s, Nat.pow_mul, hy, ← Nat.pow_mul]
  rw [e1, e2]

theorem frac_le_iff_cross {x z y w k : Nat} (hk : 0 < k) :
    x * w ≤ y * z ↔ (x * w) ^ k ≤ (y * z) ^ k := nat_pow_le_iff hk

def rootLe (a p q b r s : Nat) : Prop := a ^ (p * s) ≤ b ^ (r * q)

instance (a p q b r s : Nat) : Decidable (rootLe a p q b r s) :=
  inferInstanceAs (Decidable (a ^ (p * s) ≤ b ^ (r * q)))

theorem rootLe_rep_invariant {a p q b r s p' q' : Nat} (hq : 0 < q) (hq' : 0 < q')
    (hrep : p * q' = p' * q) :
    rootLe a p q b r s ↔ rootLe a p' q' b r s := by
  unfold rootLe
  have hk : 0 < q' := hq'
  have hk2 : 0 < q := hq
  rw [nat_pow_le_iff hk, ← Nat.pow_mul, ← Nat.pow_mul]
  rw [nat_pow_le_iff hk2 (x := a ^ (p' * s)), ← Nat.pow_mul, ← Nat.pow_mul]
  have l : p * s * q' = p' * s * q := by
    rw [Nat.mul_right_comm, hrep, Nat.mul_right_comm]
  have r1 : r * q * q' = r * q' * q := Nat.mul_right_comm r q q'
  rw [l, r1]

example : rootLe 2 1 2 3 1 3 := by decide
example : ¬ rootLe 3 1 3 2 1 2 := by decide

structure EV (n : Nat) where
  e : Fin n → Int
  d : Nat
  d_pos : 0 < d

namespace EV

def equiv {n : Nat} (X Y : EV n) : Prop := ∀ i, X.e i * (Y.d : Int) = Y.e i * (X.d : Int)

def comp {n : Nat} (X Y : EV n) : EV n :=
  ⟨fun i => X.e i * (Y.d : Int) + Y.e i * (X.d : Int), X.d * Y.d, Nat.mul_pos X.d_pos Y.d_pos⟩

def scale {n : Nat} (u : Int) (v : Nat) (hv : 0 < v) (X : EV n) : EV n :=
  ⟨fun i => X.e i * u, X.d * v, Nat.mul_pos X.d_pos hv⟩

theorem equiv_refl {n : Nat} (X : EV n) : equiv X X := fun _ => rfl

theorem equiv_symm {n : Nat} {X Y : EV n} (h : equiv X Y) : equiv Y X := fun i => (h i).symm

theorem comp_comm {n : Nat} (X Y : EV n) : equiv (comp X Y) (comp Y X) := by
  intro i
  simp only [comp, Int.natCast_mul]
  rw [Int.add_comm (X.e i * (Y.d : Int)), Int.mul_comm (X.d : Int)]

theorem comp_assoc {n : Nat} (X Y Z : EV n) :
    equiv (comp (comp X Y) Z) (comp X (comp Y Z)) := by
  intro i
  simp only [comp, Int.natCast_mul, Int.add_mul, Int.mul_assoc, Int.add_assoc]
  simp only [Int.mul_comm, Int.mul_left_comm]

theorem scale_comp {n : Nat} (u : Int) (v : Nat) (hv : 0 < v) (X Y : EV n) :
    equiv (scale u v hv (comp X Y)) (comp (scale u v hv X) (scale u v hv Y)) := by
  intro i
  simp only [scale, comp, Int.natCast_mul, Int.add_mul, Int.mul_assoc]
  simp only [Int.mul_comm, Int.mul_left_comm]

theorem scale_add {n : Nat} (u1 u2 : Int) (v1 v2 : Nat) (h1 : 0 < v1) (h2 : 0 < v2) (X : EV n) :
    equiv (comp (scale u1 v1 h1 X) (scale u2 v2 h2 X))
      (scale (u1 * (v2 : Int) + u2 * (v1 : Int)) (v1 * v2) (Nat.mul_pos h1 h2) X) := by
  intro i
  simp only [scale, comp, Int.natCast_mul, Int.add_mul, Int.mul_add]
  ac_rfl

theorem scale_mul {n : Nat} (u1 u2 : Int) (v1 v2 : Nat) (h1 : 0 < v1) (h2 : 0 < v2) (X : EV n) :
    equiv (scale u1 v1 h1 (scale u2 v2 h2 X))
      (scale (u2 * u1) (v2 * v1) (Nat.mul_pos h2 h1) X) := by
  intro i
  simp only [scale, Int.natCast_mul, Int.mul_assoc]

theorem scale_one {n : Nat} (X : EV n) : equiv (scale 1 1 Nat.one_pos X) X := by
  intro i
  simp only [scale, Int.mul_one, Nat.mul_one]

end EV

theorem additive_linear_on_grid (N : Nat) (f : Nat → Int)
    (hadd : ∀ a b, a + b ≤ N → f (a + b) = f a + f b) :
    ∀ k, k ≤ N → f k = (k : Int) * f 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    have h := hadd 0 0 (Nat.zero_le N)
    simp only [Nat.add_zero] at h
    have : f 0 = 0 := by omega
    simp [this]
  | succ m ih =>
    intro hm
    have h := hadd m 1 hm
    rw [h, ih (Nat.le_of_succ_le hm)]
    simp only [Int.natCast_add, Int.add_mul, Int.one_mul, Int.ofNat_one]

theorem additive_monotone_scale_pos (f : Nat → Int) (h0 : f 0 = 0)
    (hmono : f 0 < f 1) : 0 < f 1 := by omega

theorem uniqueness_on_grid (N : Nat) (f g : Nat → Int)
    (hf : ∀ a b, a + b ≤ N → f (a + b) = f a + f b)
    (hg : ∀ a b, a + b ≤ N → g (a + b) = g a + g b) :
    ∀ k, k ≤ N → g 1 * f k = f 1 * g k := by
  intro k hk
  rw [additive_linear_on_grid N f hf k hk, additive_linear_on_grid N g hg k hk]
  ac_rfl

theorem affine_uniqueness_on_grid (N : Nat) (F G : Nat → Int)
    (hf : ∀ a b, a + b ≤ N → F (a + b) - F 0 = (F a - F 0) + (F b - F 0))
    (hg : ∀ a b, a + b ≤ N → G (a + b) - G 0 = (G a - G 0) + (G b - G 0)) :
    ∀ k, k ≤ N → (G 1 - G 0) * (F k - F 0) = (F 1 - F 0) * (G k - G 0) := by
  intro k hk
  have lf : F k - F 0 = (k : Int) * (F 1 - F 0) :=
    additive_linear_on_grid N (fun x => F x - F 0) hf k hk
  have lg : G k - G 0 = (k : Int) * (G 1 - G 0) :=
    additive_linear_on_grid N (fun x => G x - G 0) hg k hk
  rw [lf, lg]
  ac_rfl

theorem grid_stability {x y : Int} {m : Int} (hm : 0 < m)
    (h : m * x ≤ m * y + (m - 1)) : x ≤ y := by
  apply Int.not_lt.mp
  intro hlt
  have h1 : y + 1 ≤ x := hlt
  have h2 : m * (y + 1) ≤ m * x := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hm)
  rw [Int.mul_add, Int.mul_one] at h2
  omega

theorem grid_stability_one_test {x y : Int} (h : 2 * x ≤ 2 * y + 1) : x ≤ y := by omega

theorem grid_stability_family {x y : Int} (h : ∀ m : Int, 0 < m → m * x ≤ m * y + 1) :
    x ≤ y := grid_stability_one_test (h 2 (by decide))

theorem lt_of_mul_lt_mul_right' {a b c : Nat} (h : b * a < c * a) : b < c :=
  Nat.lt_of_not_le (fun hle => Nat.not_le_of_lt h (Nat.mul_le_mul_right a hle))

theorem bernoulli_nat (a k : Nat) : a ^ k * (a + k) ≤ (a + 1) ^ k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : a * (a + (k + 1)) ≤ (a + k) * (a + 1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_comm k a]
      omega
    calc a ^ (k + 1) * (a + (k + 1)) = a ^ k * (a * (a + (k + 1))) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ a ^ k * ((a + k) * (a + 1)) := Nat.mul_le_mul_left _ step
      _ = (a ^ k * (a + k)) * (a + 1) := by rw [Nat.mul_assoc]
      _ ≤ ((a + 1) ^ k * a) * (a + 1) := Nat.mul_le_mul_right _ ih
      _ = (a + 1) ^ (k + 1) * a := by rw [Nat.pow_succ, Nat.mul_right_comm]

theorem bernoulli_strict (a c : Nat) (ha : 0 < a) :
    c * a ^ (c * a + 1) < (a + 1) ^ (c * a + 1) := by
  have hb := bernoulli_nat a (c * a + 1)
  have hX : 0 < a ^ (c * a + 1) := Nat.pow_pos ha
  have h3 : c * a ^ (c * a + 1) * a < a ^ (c * a + 1) * (a + (c * a + 1)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have e : c * a ^ (c * a + 1) * a = a ^ (c * a + 1) * (c * a) := by
      rw [Nat.mul_comm c, Nat.mul_assoc, Nat.mul_comm c a]
    rw [e]
    omega
  exact lt_of_mul_lt_mul_right' (Nat.lt_of_lt_of_le h3 hb)

theorem stability_explicit_modulus (u w e f : Nat) (hf : 0 < f)
    (h : u ^ (w * e + 1) * f ≤ w ^ (w * e + 1) * e) : u ≤ w := by
  apply Nat.le_of_not_lt
  intro hlt
  have hw : 0 < w + 1 := Nat.succ_pos w
  rcases Nat.eq_zero_or_pos w with hw0 | hwpos
  · subst hw0
    have hu : 0 < u ^ (0 * e + 1) := Nat.pow_pos hlt
    have hp : 0 < u ^ (0 * e + 1) * f := Nat.mul_pos hu hf
    simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_one, Nat.zero_mul] at h hp
    omega
  · have h1 : (w + 1) ^ (w * e + 1) ≤ u ^ (w * e + 1) := Nat.pow_le_pow_left hlt _
    have h2 : u ^ (w * e + 1) ≤ u ^ (w * e + 1) * f := Nat.le_mul_of_pos_right _ hf
    have h5 : e * w ^ (e * w + 1) < (w + 1) ^ (e * w + 1) := bernoulli_strict w e hwpos
    rw [Nat.mul_comm e w] at h5
    rw [Nat.mul_comm (w ^ (w * e + 1)) e] at h
    omega

theorem stability_family (u w e f : Nat) (hf : 0 < f)
    (h : ∀ m : Nat, 0 < m → u ^ m * f ≤ w ^ m * e) : u ≤ w :=
  stability_explicit_modulus u w e f hf (h (w * e + 1) (Nat.succ_pos _))

theorem stability_converse (u w e f m : Nat) (huw : u ≤ w) (hfe : f ≤ e) :
    u ^ m * f ≤ w ^ m * e :=
  Nat.mul_le_mul (Nat.pow_le_pow_left huw m) hfe

theorem three_pow_mod_two (q : Nat) : 3 ^ q % 2 = 1 := by
  rw [Nat.pow_mod]
  show 1 ^ q % 2 = 1
  rw [Nat.one_pow]

theorem two_pow_mod_two {p : Nat} (hp : 0 < p) : 2 ^ p % 2 = 0 := by
  rw [Nat.pow_mod]
  show 0 ^ p % 2 = 0
  rw [Nat.zero_pow hp]

theorem two_pow_ne_three_pow (p q : Nat) (h : 0 < p + q) : 2 ^ p ≠ 3 ^ q := by
  intro e
  cases p with
  | zero =>
    have hq : 0 < q := by simpa using h
    have h3 : 3 ≤ 3 ^ q := by
      have := Nat.pow_le_pow_right (show 0 < 3 by decide) hq
      simpa using this
    rw [Nat.pow_zero] at e
    rw [← e] at h3
    exact absurd h3 (by decide)
  | succ p =>
    have h2 := two_pow_mod_two (Nat.succ_pos p)
    rw [e, three_pow_mod_two] at h2
    exact absurd h2 (by decide)

theorem rigidity_case_lt (k m n q L : Nat)
    (hd : (2 ^ k) ^ L * n ^ q ≤ m ^ q) (hU : 3 ^ q < 2 ^ (L + 1))
    (hS : 2 ^ k * m ^ q < (m + 1) ^ q) (hlt : m < 3 ^ k * n) : False := by
  have hUk := Nat.pow_le_pow_left (Nat.le_of_lt hU) k
  rw [Nat.pow_succ, Nat.mul_pow, Nat.pow_right_comm 2 L k] at hUk
  have hM : (m + 1) ^ q ≤ (3 ^ k * n) ^ q := Nat.pow_le_pow_left hlt q
  rw [Nat.mul_pow, Nat.pow_right_comm 3 k q] at hM
  have hA := Nat.mul_le_mul_right (n ^ q) hUk
  have hB : (2 ^ k) ^ L * 2 ^ k * n ^ q ≤ 2 ^ k * m ^ q := by
    rw [Nat.mul_right_comm, Nat.mul_comm _ (2 ^ k)]
    exact Nat.mul_le_mul_left _ hd
  omega

theorem rigidity_case_gt (k m n q L : Nat)
    (hu : m ^ q ≤ (2 ^ k) ^ (L + 1) * n ^ q) (hL : 2 ^ L ≤ 3 ^ q)
    (hS : 2 ^ k * (3 ^ k * n) ^ q < (3 ^ k * n + 1) ^ q) (hgt : 3 ^ k * n < m) : False := by
  have hLk : (2 ^ (L + 1)) ^ k ≤ (2 * 3 ^ q) ^ k := by
    apply Nat.pow_le_pow_left
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 hL
  rw [Nat.pow_right_comm 2 (L + 1) k, Nat.mul_pow, Nat.pow_right_comm 3 q k] at hLk
  have hA := Nat.mul_le_mul_right (n ^ q) hLk
  rw [Nat.mul_assoc, ← Nat.mul_pow] at hA
  have hM : (3 ^ k * n + 1) ^ q ≤ m ^ q := Nat.pow_le_pow_left hgt q
  omega

theorem rigidity_two_three (k m n : Nat) (hn : 0 < n)
    (hup : ∀ p q : Nat, 3 ^ q < 2 ^ p → m ^ q ≤ (2 ^ k) ^ p * n ^ q)
    (hdn : ∀ p q : Nat, 2 ^ p < 3 ^ q → (2 ^ k) ^ p * n ^ q ≤ m ^ q) :
    m = 3 ^ k * n := by
  rcases Nat.lt_trichotomy m (3 ^ k * n) with hlt | heq | hgt
  · exfalso
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      have h := hdn 0 1 (by decide)
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_one] at h
      omega
    · have h3ne : 3 ^ (2 ^ k * m + 1) ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))
      have hL := Nat.log2_self_le h3ne
      have hne := two_pow_ne_three_pow (3 ^ (2 ^ k * m + 1)).log2 (2 ^ k * m + 1) (by omega)
      exact rigidity_case_lt k m n (2 ^ k * m + 1) (3 ^ (2 ^ k * m + 1)).log2
        (hdn _ _ (Nat.lt_of_le_of_ne hL hne)) Nat.lt_log2_self
        (bernoulli_strict m (2 ^ k) hmpos) hlt
  · exact heq
  · exfalso
    have hapos : 0 < 3 ^ k * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn
    have h3ne : 3 ^ (2 ^ k * (3 ^ k * n) + 1) ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))
    exact rigidity_case_gt k m n (2 ^ k * (3 ^ k * n) + 1) (3 ^ (2 ^ k * (3 ^ k * n) + 1)).log2
      (hup _ _ Nat.lt_log2_self) (Nat.log2_self_le h3ne)
      (bernoulli_strict (3 ^ k * n) (2 ^ k) hapos) hgt

theorem no_rational_additive_entropy (α β : Nat)
    (hlt : ∀ p q : Nat, 2 ^ p < 3 ^ q → α * p < β * q)
    (hgt : ∀ p q : Nat, 3 ^ q < 2 ^ p → β * q < α * p) : False := by
  rcases Nat.eq_zero_or_pos (α + β) with h0 | hpos
  · have h := hgt 1 0 (by decide)
    omega
  · have hne := two_pow_ne_three_pow β α (by omega)
    rcases Nat.lt_or_gt_of_ne hne with hl | hg
    · have h := hlt β α hl
      rw [Nat.mul_comm] at h
      exact Nat.lt_irrefl _ h
    · have h := hgt β α hg
      rw [Nat.mul_comm] at h
      exact Nat.lt_irrefl _ h

end DiscreteMath.Thermo.RationalScalingUniqueness
