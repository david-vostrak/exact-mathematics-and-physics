-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.Thermo.AdiabaticAccessibilityCut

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

def prodF : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => f 0 * prodF n (fun i => f i.succ)

theorem prodF_congr : ∀ (n : Nat) (f g : Fin n → Nat), (∀ i, f i = g i) → prodF n f = prodF n g := by
  intro n f g h
  have : f = g := funext h
  rw [this]

theorem prodF_mul : ∀ (n : Nat) (f g : Fin n → Nat),
    prodF n (fun i => f i * g i) = prodF n f * prodF n g := by
  intro n
  induction n with
  | zero => intro f g; rfl
  | succ n ih =>
    intro f g
    simp only [prodF]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem prodF_pow : ∀ (n : Nat) (f : Fin n → Nat) (k : Nat),
    prodF n (fun i => f i ^ k) = prodF n f ^ k := by
  intro n
  induction n with
  | zero => intro f k; simp only [prodF, Nat.one_pow]
  | succ n ih =>
    intro f k
    simp only [prodF]
    rw [ih (fun i => f i.succ) k, Nat.mul_pow]

theorem prodF_pos : ∀ (n : Nat) (f : Fin n → Nat), (∀ i, 0 < f i) → 0 < prodF n f := by
  intro n
  induction n with
  | zero => intro f _; exact Nat.one_pos
  | succ n ih =>
    intro f h
    exact Nat.mul_pos (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

theorem dvd_prodF : ∀ (n : Nat) (f : Fin n → Nat) (i : Fin n), f i ∣ prodF n f := by
  intro n
  induction n with
  | zero => intro f i; exact i.elim0
  | succ n ih =>
    intro f i
    simp only [prodF]
    cases i using Fin.cases with
    | zero => exact Nat.dvd_mul_right _ _
    | succ j => exact Nat.dvd_trans (ih (fun i => f i.succ) j) (Nat.dvd_mul_left _ _)

theorem coprime_prodF : ∀ (n : Nat) (a : Nat) (f : Fin n → Nat),
    (∀ i, Nat.Coprime a (f i)) → Nat.Coprime a (prodF n f) := by
  intro n
  induction n with
  | zero => intro a f _; exact Nat.coprime_one_right a
  | succ n ih =>
    intro a f h
    exact Nat.Coprime.mul_right (h 0) (ih a (fun i => f i.succ) (fun i => h i.succ))

section Cone

variable {n : Nat} (P : Fin n → Nat)

def Npart (c : Fin n → Int) : Nat := prodF n (fun i => P i ^ (c i).toNat)

def Dpart (c : Fin n → Int) : Nat := prodF n (fun i => P i ^ (-c i).toNat)

def G (c : Fin n → Int) : Prop := Npart P c ≤ Dpart P c

instance (c : Fin n → Int) : Decidable (G P c) := inferInstanceAs (Decidable (_ ≤ _))

theorem G_congr {c c' : Fin n → Int} (h : ∀ i, c i = c' i) : G P c ↔ G P c' := by
  have : c = c' := funext h
  rw [this]

theorem toNat_natmul (k : Nat) (c : Int) : ((k : Int) * c).toNat = k * c.toNat := by
  rcases Int.le_total 0 c with hc | hc
  · have h1 : 0 ≤ (k : Int) * c := Int.mul_nonneg (Int.natCast_nonneg k) hc
    have e : ((((k : Int) * c).toNat : Nat) : Int) = ((k * c.toNat : Nat) : Int) := by
      rw [Int.toNat_of_nonneg h1, Int.natCast_mul, Int.toNat_of_nonneg hc]
    omega
  · have h1 : (k : Int) * c ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) hc
    have e1 : ((k : Int) * c).toNat = 0 := by omega
    have e2 : c.toNat = 0 := by omega
    rw [e1, e2, Nat.mul_zero]

theorem Npart_smul (k : Nat) (c : Fin n → Int) :
    Npart P (fun i => (k : Int) * c i) = Npart P c ^ k := by
  unfold Npart
  rw [← prodF_pow]
  apply prodF_congr
  intro i
  rw [toNat_natmul, ← Nat.pow_mul, Nat.mul_comm]

theorem Dpart_smul (k : Nat) (c : Fin n → Int) :
    Dpart P (fun i => (k : Int) * c i) = Dpart P c ^ k := by
  unfold Dpart
  rw [← prodF_pow]
  apply prodF_congr
  intro i
  rw [← Int.mul_neg, toNat_natmul, ← Nat.pow_mul, Nat.mul_comm]

theorem G_smul (k : Nat) (hk : 0 < k) (c : Fin n → Int) :
    G P (fun i => (k : Int) * c i) ↔ G P c := by
  unfold G
  rw [Npart_smul, Dpart_smul]
  exact (nat_pow_le_iff hk).symm

theorem Dpart_pos (hP : ∀ i, 0 < P i) (c : Fin n → Int) : 0 < Dpart P c :=
  prodF_pos n _ (fun i => Nat.pow_pos (hP i))

theorem add_identity (c c' : Fin n → Int) :
    Npart P (fun i => c i + c' i) * (Dpart P c * Dpart P c')
      = Npart P c * Npart P c' * Dpart P (fun i => c i + c' i) := by
  unfold Npart Dpart
  rw [← prodF_mul, ← prodF_mul, ← prodF_mul, ← prodF_mul]
  apply prodF_congr
  intro i
  simp only [← Nat.pow_add]
  congr 1
  omega

theorem G_add (hP : ∀ i, 0 < P i) {c c' : Fin n → Int} (h1 : G P c) (h2 : G P c') :
    G P (fun i => c i + c' i) := by
  unfold G at *
  have hD : 0 < Dpart P c * Dpart P c' := Nat.mul_pos (Dpart_pos P hP c) (Dpart_pos P hP c')
  apply Nat.le_of_mul_le_mul_right _ hD
  rw [add_identity]
  calc Npart P c * Npart P c' * Dpart P (fun i => c i + c' i)
      ≤ Dpart P c * Dpart P c' * Dpart P (fun i => c i + c' i) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ = Dpart P (fun i => c i + c' i) * (Dpart P c * Dpart P c') := Nat.mul_comm _ _

theorem G_total (c : Fin n → Int) : G P c ∨ G P (fun i => - c i) := by
  unfold G Npart Dpart
  simp only [Int.neg_neg]
  exact Nat.le_total _ _

theorem zero_of_N_eq_D (h2 : ∀ i, 2 ≤ P i) (hcop : ∀ i j, i ≠ j → Nat.Coprime (P i) (P j))
    (c : Fin n → Int) (h : Npart P c = Dpart P c) : ∀ i, c i = 0 := by
  intro i
  have key : ∀ (d : Fin n → Int), Npart P d = Dpart P d → ¬ (0 < d i) := by
    intro d hd hpos
    have hdvdN : P i ∣ Npart P d := by
      apply Nat.dvd_trans _ (dvd_prodF n (fun j => P j ^ (d j).toNat) i)
      have : (d i).toNat = ((d i).toNat - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      exact Nat.dvd_mul_left _ _
    have hcopD : Nat.Coprime (P i) (Dpart P d) := by
      apply coprime_prodF
      intro j
      by_cases hij : i = j
      · subst hij
        have : (-d i).toNat = 0 := by omega
        rw [this, Nat.pow_zero]
        exact Nat.coprime_one_right _
      · have hc := Nat.Coprime.pow 1 ((-d j).toNat) (hcop i j hij)
        rwa [Nat.pow_one] at hc
    rw [hd] at hdvdN
    have h1 : P i = 1 := Nat.Coprime.eq_one_of_dvd hcopD hdvdN
    have := h2 i
    omega
  have hpos := key c h
  have hneg : ¬ (0 < - c i) := key (fun j => - c j) (by
    unfold Npart Dpart at *
    simp only [Int.neg_neg]
    exact h.symm)
  omega

theorem G_sub_iff (hP : ∀ i, 0 < P i) (e f : Fin n → Int) :
    G P (fun i => e i - f i) ↔ Npart P e * Dpart P f ≤ Npart P f * Dpart P e := by
  have hid : Npart P (fun i => e i - f i) * (Npart P f * Dpart P e)
      = Dpart P (fun i => e i - f i) * (Npart P e * Dpart P f) := by
    unfold Npart Dpart
    rw [← prodF_mul, ← prodF_mul, ← prodF_mul, ← prodF_mul]
    apply prodF_congr
    intro i
    simp only [← Nat.pow_add]
    congr 1
    omega
  have hNpos : ∀ c : Fin n → Int, 0 < Npart P c := fun c => prodF_pos n _ (fun i => Nat.pow_pos (hP i))
  have hB := Dpart_pos P hP (fun i => e i - f i)
  have hX : 0 < Npart P f * Dpart P e := Nat.mul_pos (hNpos f) (Dpart_pos P hP e)
  unfold G
  constructor
  · intro h
    apply Nat.le_of_mul_le_mul_left _ hB
    rw [← hid]
    exact Nat.mul_le_mul_right _ h
  · intro h
    apply Nat.le_of_mul_le_mul_right _ hX
    rw [hid]
    exact Nat.mul_le_mul_left _ h

end Cone

structure EV (n : Nat) where
  e : Fin n → Int
  d : Nat
  d_pos : 0 < d

namespace EV

variable {n : Nat}

def equiv (X Y : EV n) : Prop := ∀ i, X.e i * (Y.d : Int) = Y.e i * (X.d : Int)

def comp (X Y : EV n) : EV n :=
  ⟨fun i => X.e i * (Y.d : Int) + Y.e i * (X.d : Int), X.d * Y.d, Nat.mul_pos X.d_pos Y.d_pos⟩

def scale (u : Nat) (v : Nat) (hv : 0 < v) (X : EV n) : EV n :=
  ⟨fun i => X.e i * (u : Int), X.d * v, Nat.mul_pos X.d_pos hv⟩

def cvec (X Y : EV n) : Fin n → Int := fun i => X.e i * (Y.d : Int) - Y.e i * (X.d : Int)

def le (P : Fin n → Nat) (X Y : EV n) : Prop := G P (cvec X Y)

instance (P : Fin n → Nat) (X Y : EV n) : Decidable (le P X Y) :=
  inferInstanceAs (Decidable (G P (cvec X Y)))

theorem le_refl (P : Fin n → Nat) (X : EV n) : le P X X := by
  unfold le G Npart Dpart cvec
  simp only [Int.sub_self, Int.neg_zero]
  exact Nat.le_refl _

theorem le_total (P : Fin n → Nat) (X Y : EV n) : le P X Y ∨ le P Y X := by
  unfold le
  rcases G_total P (cvec X Y) with h | h
  · exact Or.inl h
  · refine Or.inr ((G_congr P ?_).mp h)
    intro i
    simp only [cvec]
    omega

theorem le_trans (P : Fin n → Nat) (hP : ∀ i, 0 < P i) {X Y Z : EV n}
    (h1 : le P X Y) (h2 : le P Y Z) : le P X Z := by
  unfold le at *
  have a1 := (G_smul P Z.d Z.d_pos (cvec X Y)).mpr h1
  have a2 := (G_smul P X.d X.d_pos (cvec Y Z)).mpr h2
  have a3 := G_add P hP a1 a2
  have a4 : G P (fun i => (Y.d : Int) * cvec X Z i) := by
    refine (G_congr P ?_).mp a3
    intro i
    simp only [cvec, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
    omega
  exact (G_smul P Y.d Y.d_pos (cvec X Z)).mp a4

theorem le_comp_iff (P : Fin n → Nat) (X Y Z : EV n) :
    le P (comp X Z) (comp Y Z) ↔ le P X Y := by
  unfold le
  have hk : 0 < Z.d * Z.d := Nat.mul_pos Z.d_pos Z.d_pos
  rw [← G_smul P (Z.d * Z.d) hk (cvec X Y)]
  apply G_congr
  intro i
  simp only [cvec, comp, Int.natCast_mul, Int.mul_add, Int.mul_sub,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem le_scale_iff (P : Fin n → Nat) (u v : Nat) (hu : 0 < u) (hv : 0 < v) (X Y : EV n) :
    le P (scale u v hv X) (scale u v hv Y) ↔ le P X Y := by
  unfold le
  rw [← G_smul P (u * v) (Nat.mul_pos hu hv) (cvec X Y)]
  apply G_congr
  intro i
  simp only [cvec, scale, Int.natCast_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]

theorem le_rep_invariant (P : Fin n → Nat) {X X' : EV n} (h : equiv X X') (Y : EV n) :
    le P X Y ↔ le P X' Y := by
  unfold le
  rw [← G_smul P X'.d X'.d_pos (cvec X Y), ← G_smul P X.d X.d_pos (cvec X' Y)]
  apply G_congr
  intro i
  have hi := h i
  have hm : X.e i * (X'.d : Int) * (Y.d : Int) = X'.e i * (X.d : Int) * (Y.d : Int) := by rw [hi]
  simp only [cvec, Int.mul_sub, Int.mul_comm, Int.mul_left_comm] at hm ⊢
  omega

theorem le_antisymm (P : Fin n → Nat) (h2 : ∀ i, 2 ≤ P i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (P i) (P j)) {X Y : EV n}
    (h1 : le P X Y) (h1' : le P Y X) : equiv X Y := by
  unfold le G at *
  have hneg : Npart P (cvec Y X) = Dpart P (cvec X Y) ∧ Dpart P (cvec Y X) = Npart P (cvec X Y) := by
    have e : cvec Y X = fun i => - cvec X Y i := by
      funext i
      simp only [cvec]
      omega
    rw [e]
    unfold Npart Dpart
    exact ⟨rfl, by simp only [Int.neg_neg]⟩
  rw [hneg.1, hneg.2] at h1'
  have heq := zero_of_N_eq_D P h2 hcop (cvec X Y) (Nat.le_antisymm h1 h1')
  intro i
  have := heq i
  simp only [cvec] at this
  omega

theorem le_iff_values (P : Fin n → Nat) (hP : ∀ i, 0 < P i) (X Y : EV n) :
    le P X Y ↔ Npart P X.e ^ Y.d * Dpart P Y.e ^ X.d ≤ Npart P Y.e ^ X.d * Dpart P X.e ^ Y.d := by
  unfold le
  have e : ∀ i, cvec X Y i = (fun j => (Y.d : Int) * X.e j) i - (fun j => (X.d : Int) * Y.e j) i := by
    intro i
    simp only [cvec, Int.mul_comm]
  rw [G_congr P e, G_sub_iff P hP, Npart_smul, Npart_smul, Dpart_smul, Dpart_smul]

end EV

def P23 : Fin 2 → Nat := fun i => i.val + 2

def sqrt2 : EV 2 := ⟨fun i => 1 - (i.val : Int), 2, by decide⟩
def cbrt3 : EV 2 := ⟨fun i => (i.val : Int), 3, by decide⟩
def sixth : EV 2 := ⟨fun i => 1 - 2 * (i.val : Int), 6, by decide⟩

example : EV.le P23 sqrt2 cbrt3 := by decide
example : ¬ EV.le P23 cbrt3 sqrt2 := by decide
example : EV.le P23 sixth sqrt2 := by decide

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

theorem growth_witness (u w e f : Nat) (hf : 0 < f) (hlt : w < u) :
    w ^ (w * e + 1) * e < u ^ (w * e + 1) * f := by
  rcases Nat.eq_zero_or_pos w with hw0 | hwpos
  · subst hw0
    simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_one]
    exact Nat.mul_pos hlt hf
  · have h1 : (w + 1) ^ (w * e + 1) ≤ u ^ (w * e + 1) := Nat.pow_le_pow_left hlt _
    have h2 : u ^ (w * e + 1) ≤ u ^ (w * e + 1) * f := Nat.le_mul_of_pos_right _ hf
    have h5 : e * w ^ (e * w + 1) < (w + 1) ^ (e * w + 1) := bernoulli_strict w e hwpos
    rw [Nat.mul_comm e w] at h5
    rw [Nat.mul_comm (w ^ (w * e + 1)) e]
    omega

theorem stability_explicit_modulus (u w e f : Nat) (hf : 0 < f)
    (h : u ^ (w * e + 1) * f ≤ w ^ (w * e + 1) * e) : u ≤ w := by
  apply Nat.le_of_not_lt
  intro hlt
  have := growth_witness u w e f hf hlt
  omega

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

structure PosQ where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

namespace PosQ

def le (a b : PosQ) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : PosQ) : Prop := a.num * b.den < b.num * a.den

def mul (a b : PosQ) : PosQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.num_pos b.num_pos, Nat.mul_pos a.den_pos b.den_pos⟩

def pow (a : PosQ) (k : Nat) : PosQ :=
  ⟨a.num ^ k, a.den ^ k, Nat.pow_pos a.num_pos, Nat.pow_pos a.den_pos⟩

def inv (a : PosQ) : PosQ := ⟨a.den, a.num, a.den_pos, a.num_pos⟩

def one : PosQ := ⟨1, 1, Nat.one_pos, Nat.one_pos⟩
def two : PosQ := ⟨2, 1, by decide, Nat.one_pos⟩
def three : PosQ := ⟨3, 1, by decide, Nat.one_pos⟩

def eqv (a b : PosQ) : Prop := a.num * b.den = b.num * a.den

instance (a b : PosQ) : Decidable (le a b) := inferInstanceAs (Decidable (_ ≤ _))
instance (a b : PosQ) : Decidable (lt a b) := inferInstanceAs (Decidable (_ < _))

theorem ext' {a b : PosQ} (h1 : a.num = b.num) (h2 : a.den = b.den) : a = b := by
  cases a
  cases b
  simp only at h1 h2
  subst h1
  subst h2
  rfl

theorem not_lt_iff_le (a b : PosQ) : ¬ lt a b ↔ le b a := by
  unfold lt le
  exact Nat.not_lt

theorem not_le_of_lt {a b : PosQ} (h : lt a b) : ¬ le b a := by
  unfold lt le at *
  exact Nat.not_le_of_lt h

theorem le_of_lt {a b : PosQ} (h : lt a b) : le a b := by
  unfold lt le at *
  exact Nat.le_of_lt h

theorem le_refl (a : PosQ) : le a a := Nat.le_refl _

theorem le_antisymm_eqv {a b : PosQ} (h1 : le a b) (h2 : le b a) : eqv a b := by
  unfold le eqv at *
  exact Nat.le_antisymm h1 h2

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

theorem lt_of_lt_of_le {a b c : PosQ} (h1 : lt a b) (h2 : le b c) : lt a c := by
  unfold lt le at *
  have h3 : (a.num * b.den) * (b.num * c.den) < (b.num * a.den) * (c.num * b.den) :=
    Nat.mul_lt_mul_of_lt_of_le h1 h2 (Nat.mul_pos c.num_pos b.den_pos)
  have e1 : (a.num * b.den) * (b.num * c.den) = (a.num * c.den) * (b.num * b.den) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : (b.num * a.den) * (c.num * b.den) = (c.num * a.den) * (b.num * b.den) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, e2] at h3
  exact lt_of_mul_lt_mul_right' h3

theorem lt_of_le_of_lt {a b c : PosQ} (h1 : le a b) (h2 : lt b c) : lt a c := by
  unfold lt le at *
  have h3 : (a.num * b.den) * (b.num * c.den) < (b.num * a.den) * (c.num * b.den) :=
    Nat.mul_lt_mul_of_le_of_lt h1 h2 (Nat.mul_pos b.num_pos a.den_pos)
  have e1 : (a.num * b.den) * (b.num * c.den) = (a.num * c.den) * (b.num * b.den) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : (b.num * a.den) * (c.num * b.den) = (c.num * a.den) * (b.num * b.den) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, e2] at h3
  exact lt_of_mul_lt_mul_right' h3

theorem mul_le_mul_right {a b : PosQ} (c : PosQ) (h : le a b) : le (mul a c) (mul b c) := by
  unfold le mul at *
  simp only
  have e1 : a.num * c.num * (b.den * c.den) = (a.num * b.den) * (c.num * c.den) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : b.num * c.num * (a.den * c.den) = (b.num * a.den) * (c.num * c.den) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, e2]
  exact Nat.mul_le_mul_right _ h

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

theorem mul_comm (a b : PosQ) : mul a b = mul b a :=
  ext' (by simp only [mul, Nat.mul_comm]) (by simp only [mul, Nat.mul_comm])

theorem mul_assoc (a b c : PosQ) : mul (mul a b) c = mul a (mul b c) :=
  ext' (by simp only [mul, Nat.mul_assoc]) (by simp only [mul, Nat.mul_assoc])

theorem pow_succ (a : PosQ) (p : Nat) : pow a (p + 1) = mul (pow a p) a :=
  ext' (by simp only [pow, mul, Nat.pow_succ]) (by simp only [pow, mul, Nat.pow_succ])

theorem pow_zero (a : PosQ) : pow a 0 = one :=
  ext' (by simp only [pow, one, Nat.pow_zero]) (by simp only [pow, one, Nat.pow_zero])

theorem pow_one (a : PosQ) : pow a 1 = a :=
  ext' (by simp only [pow, Nat.pow_one]) (by simp only [pow, Nat.pow_one])

theorem pow_pow (a : PosQ) (j k : Nat) : pow (pow a j) k = pow a (j * k) :=
  ext' (by simp only [pow, Nat.pow_mul]) (by simp only [pow, Nat.pow_mul])

theorem one_le_pow {a : PosQ} (h : le one a) (q : Nat) : le one (pow a q) := by
  unfold le one pow at *
  simp only [Nat.one_mul, Nat.mul_one] at *
  exact Nat.pow_le_pow_left h q

theorem pow_le_iff (a b : PosQ) {k : Nat} (hk : 0 < k) : le a b ↔ le (pow a k) (pow b k) := by
  unfold le pow
  simp only
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact nat_pow_le_iff hk

theorem pow_injective_eqv (a b : PosQ) {k : Nat} (hk : 0 < k)
    (h : eqv (pow a k) (pow b k)) : eqv a b := by
  have h1 : le (pow a k) (pow b k) := by unfold le; unfold eqv at h; omega
  have h2 : le (pow b k) (pow a k) := by unfold le; unfold eqv at h; omega
  exact le_antisymm_eqv ((pow_le_iff a b hk).mpr h1) ((pow_le_iff b a hk).mpr h2)

theorem two_le_three_pow {p q : Nat} (h : 2 ^ p < 3 ^ q) : le (pow two p) (pow three q) := by
  unfold le pow two three
  simp only [Nat.one_pow, Nat.mul_one]
  exact Nat.le_of_lt h

theorem three_le_two_pow {p q : Nat} (h : 3 ^ q < 2 ^ p) : le (pow three q) (pow two p) := by
  unfold le pow two three
  simp only [Nat.one_pow, Nat.mul_one]
  exact Nat.le_of_lt h

end PosQ

open PosQ

def Constr (x y : PosQ) : Prop :=
  (∀ p q : Nat, 2 ^ p < 3 ^ q → le (pow x p) (pow y q)) ∧
  (∀ p q : Nat, 3 ^ q < 2 ^ p → le (pow y q) (pow x p))

theorem constr_of_monotone (φ : PosQ → PosQ) (x y : PosQ)
    (h2 : ∀ p, φ (pow two p) = pow x p) (h3 : ∀ q, φ (pow three q) = pow y q)
    (hmono : ∀ a b, le a b → le (φ a) (φ b)) : Constr x y := by
  constructor
  · intro p q h
    rw [← h2, ← h3]
    exact hmono _ _ (two_le_three_pow h)
  · intro p q h
    rw [← h2, ← h3]
    exact hmono _ _ (three_le_two_pow h)

theorem one_lt_of_strict (φ : PosQ → PosQ) (x : PosQ)
    (h2 : ∀ p, φ (pow two p) = pow x p)
    (hstrict : ∀ a b, lt a b → lt (φ a) (φ b)) : lt one x := by
  have h := hstrict (pow two 0) (pow two 1) (by decide)
  rw [h2, h2, pow_zero, pow_one] at h
  exact h

theorem unbounded (x Y : PosQ) (hx : lt one x) : ∃ P, lt Y (pow x P) := by
  refine ⟨x.den * Y.num + 1, ?_⟩
  unfold lt one at hx
  simp only [Nat.one_mul, Nat.mul_one] at hx
  have h := growth_witness x.num x.den Y.num Y.den Y.den_pos hx
  unfold lt pow
  simp only
  rw [Nat.mul_comm Y.num]
  exact h

theorem floor_exists (x Y : PosQ) (h1 : le one Y) :
    ∀ P, lt Y (pow x P) → ∃ p, le (pow x p) Y ∧ lt Y (pow x (p + 1)) := by
  intro P
  induction P with
  | zero =>
    intro h
    rw [pow_zero] at h
    exact absurd h1 (not_le_of_lt h)
  | succ P ih =>
    intro h
    by_cases hP : lt Y (pow x P)
    · exact ih hP
    · exact ⟨P, (not_lt_iff_le _ _).mp hP, h⟩

theorem gap (x y y' : PosQ) (hyy : lt y y') :
    ∃ q, 0 < q ∧ lt (mul x (pow y q)) (pow y' q) := by
  refine ⟨y.num * y'.den * x.num + 1, Nat.succ_pos _, ?_⟩
  unfold lt at hyy
  have h := growth_witness (y'.num * y.den) (y.num * y'.den) x.num x.den x.den_pos hyy
  rw [Nat.mul_pow, Nat.mul_pow] at h
  unfold lt mul pow
  simp only
  have e1 : x.num * y.num ^ (y.num * y'.den * x.num + 1) * y'.den ^ (y.num * y'.den * x.num + 1)
      = y.num ^ (y.num * y'.den * x.num + 1) * y'.den ^ (y.num * y'.den * x.num + 1) * x.num := by
    ac_rfl
  have e2 : y'.num ^ (y.num * y'.den * x.num + 1) * (x.den * y.den ^ (y.num * y'.den * x.num + 1))
      = y'.num ^ (y.num * y'.den * x.num + 1) * y.den ^ (y.num * y'.den * x.num + 1) * x.den := by
    ac_rfl
  rw [e1, e2]
  exact h

theorem phi3_no_strict_gap (x y y' : PosQ) (hx : lt one x) (Cy : Constr x y) (Cy' : Constr x y') :
    ¬ lt y y' := by
  intro hyy
  obtain ⟨q, hq, hg⟩ := gap x y y' hyy
  have hy1 : le one y := by
    have h := Cy.1 0 1 (by decide)
    rw [pow_zero, pow_one] at h
    exact h
  obtain ⟨P, hP⟩ := unbounded x (pow y q) hx
  obtain ⟨p, hp1, hp2⟩ := floor_exists x (pow y q) (one_le_pow hy1 q) P hP
  have hup : lt (pow x (p + 1)) (pow y' q) := by
    rw [pow_succ]
    refine lt_of_le_of_lt (mul_le_mul_right x hp1) ?_
    rw [mul_comm]
    exact hg
  have hne := two_pow_ne_three_pow (p + 1) q (by omega)
  rcases Nat.lt_or_gt_of_ne hne with hl | hgt
  · exact not_le_of_lt hp2 (Cy.1 (p + 1) q hl)
  · exact not_le_of_lt hup (Cy'.2 (p + 1) q hgt)

theorem phi3_unique (x y y' : PosQ) (hx : lt one x) (Cy : Constr x y) (Cy' : Constr x y') :
    eqv y y' := by
  have h1 := (not_lt_iff_le _ _).mp (phi3_no_strict_gap x y y' hx Cy Cy')
  have h2 := (not_lt_iff_le _ _).mp (phi3_no_strict_gap x y' y hx Cy' Cy)
  exact le_antisymm_eqv h2 h1

theorem monotone_reps_agree (φ ψ : PosQ → PosQ) (x y y' : PosQ)
    (hφ2 : ∀ p, φ (pow two p) = pow x p) (hφ3 : ∀ q, φ (pow three q) = pow y q)
    (hψ2 : ∀ p, ψ (pow two p) = pow x p) (hψ3 : ∀ q, ψ (pow three q) = pow y' q)
    (hφm : ∀ a b, le a b → le (φ a) (φ b)) (hψm : ∀ a b, le a b → le (ψ a) (ψ b))
    (hstrict : ∀ a b, lt a b → lt (φ a) (φ b)) : eqv y y' :=
  phi3_unique x y y' (one_lt_of_strict φ x hφ2 hstrict)
    (constr_of_monotone φ x y hφ2 hφ3 hφm) (constr_of_monotone ψ x y' hψ2 hψ3 hψm)

theorem le_of_eqv_left {a a' b : PosQ} (h : eqv a a') (hab : le a b) : le a' b := by
  unfold eqv le at *
  apply Nat.le_of_mul_le_mul_right _ a.den_pos
  have e1 : a'.num * b.den * a.den = (a'.num * a.den) * b.den := by ac_rfl
  have e2 : b.num * a'.den * a.den = (b.num * a.den) * a'.den := by ac_rfl
  rw [e1, e2, ← h]
  have e3 : a.num * a'.den * b.den = (a.num * b.den) * a'.den := by ac_rfl
  rw [e3]
  exact Nat.mul_le_mul_right _ hab

theorem le_of_eqv_right {a b b' : PosQ} (h : eqv b b') (hab : le a b) : le a b' := by
  unfold eqv le at *
  apply Nat.le_of_mul_le_mul_right _ b.den_pos
  have e1 : a.num * b'.den * b.den = (a.num * b.den) * b'.den := by ac_rfl
  have e2 : b'.num * a.den * b.den = (b'.num * b.den) * a.den := by ac_rfl
  rw [e1, e2, ← h]
  have e3 : b.num * b'.den * a.den = (b.num * a.den) * b'.den := by ac_rfl
  rw [e3]
  exact Nat.mul_le_mul_right _ hab

theorem eqv_symm {a b : PosQ} (h : eqv a b) : eqv b a := by
  unfold eqv at *
  exact h.symm

theorem pow_eqv {a a' : PosQ} (h : eqv a a') (p : Nat) : eqv (pow a p) (pow a' p) := by
  unfold eqv pow at *
  simp only
  rw [← Nat.mul_pow, ← Nat.mul_pow, h]

theorem constr_congr_left {x x' y : PosQ} (h : eqv x x') (C : Constr x y) : Constr x' y :=
  ⟨fun p q hpq => le_of_eqv_left (pow_eqv h p) (C.1 p q hpq),
   fun p q hpq => le_of_eqv_right (pow_eqv h p) (C.2 p q hpq)⟩

theorem constr_pow {x y : PosQ} (l : Nat) (hl : 0 < l) (C : Constr x y) :
    Constr (pow x l) (pow y l) := by
  constructor
  · intro p q h
    rw [pow_pow, pow_pow]
    apply C.1
    rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_right_comm 2 l p, Nat.pow_right_comm 3 l q]
    exact Nat.pow_lt_pow_left h (Nat.ne_of_gt hl)
  · intro p q h
    rw [pow_pow, pow_pow]
    apply C.2
    rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_right_comm 2 l p, Nat.pow_right_comm 3 l q]
    exact Nat.pow_lt_pow_left h (Nat.ne_of_gt hl)

theorem constr_power_law (k : Nat) : Constr (pow two k) (pow three k) := by
  constructor
  · intro p q h
    rw [pow_pow, pow_pow]
    unfold le pow two three
    simp only [Nat.one_pow, Nat.mul_one]
    rw [Nat.mul_comm k p, Nat.mul_comm k q, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt h) k
  · intro p q h
    rw [pow_pow, pow_pow]
    unfold le pow two three
    simp only [Nat.one_pow, Nat.mul_one]
    rw [Nat.mul_comm k p, Nat.mul_comm k q, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt h) k

theorem one_lt_pow_two {k : Nat} (hk : 0 < k) : lt one (pow two k) := by
  unfold lt one pow two
  simp only [Nat.one_pow, Nat.mul_one]
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  simp only [Nat.pow_one] at this
  omega

theorem rational_exponent_rigidity (x y : PosQ) (k l : Nat) (hk : 0 < k) (hl : 0 < l)
    (C : Constr x y) (hx : eqv (pow x l) (pow two k)) : eqv (pow y l) (pow three k) :=
  phi3_unique (pow two k) (pow y l) (pow three k) (one_lt_pow_two hk)
    (constr_congr_left hx (constr_pow l hl C)) (constr_power_law k)

theorem monotone_rep_is_power (φ : PosQ → PosQ) (x y : PosQ) (k l : Nat) (hk : 0 < k) (hl : 0 < l)
    (h2 : ∀ p, φ (pow two p) = pow x p) (h3 : ∀ q, φ (pow three q) = pow y q)
    (hmono : ∀ a b, le a b → le (φ a) (φ b)) (hx : eqv (pow x l) (pow two k)) :
    eqv (pow y l) (pow three k) :=
  rational_exponent_rigidity x y k l hk hl (constr_of_monotone φ x y h2 h3 hmono) hx

def ratioQ (a b : PosQ) : PosQ := mul a (inv b)

theorem heat_exchange_iff (g g' r r' : PosQ) :
    le (mul g r) (mul g' r') ↔ le (ratioQ g g') (ratioQ r' r) := by
  unfold le ratioQ mul inv
  simp only
  have e1 : g.num * r.num * (g'.den * r'.den) = g.num * g'.den * (r'.den * r.num) := by ac_rfl
  have e2 : g'.num * r'.num * (g.den * r.den) = r'.num * r.den * (g.den * g'.num) := by ac_rfl
  rw [e1, e2]

def theta (Ω : Nat → PosQ) (δ U : Nat) : PosQ := ratioQ (Ω (U + δ)) (Ω U)

theorem heat_flow_law (Ω1 Ω2 : Nat → PosQ) (δ U1 U2 : Nat) :
    le (mul (Ω1 (U1 + δ)) (Ω2 U2)) (mul (Ω1 U1) (Ω2 (U2 + δ)))
      ↔ le (theta Ω1 δ U1) (theta Ω2 δ U2) :=
  heat_exchange_iff _ _ _ _

theorem colder_trans (Ω1 Ω2 Ω3 : Nat → PosQ) (δ U1 U2 U3 : Nat)
    (h12 : le (theta Ω1 δ U1) (theta Ω2 δ U2)) (h23 : le (theta Ω2 δ U2) (theta Ω3 δ U3)) :
    le (theta Ω1 δ U1) (theta Ω3 δ U3) := le_trans h12 h23

def gasΩ (f : Nat) (U : Nat) : PosQ := ⟨(U + 1) ^ f, 1, Nat.pow_pos (Nat.succ_pos U), Nat.one_pos⟩

theorem gas_theta_value (f δ U : Nat) :
    (theta (gasΩ f) δ U).num = (U + δ + 1) ^ f ∧ (theta (gasΩ f) δ U).den = (U + 1) ^ f := by
  unfold theta ratioQ mul inv gasΩ
  simp only [Nat.mul_one, Nat.one_mul, and_self]

theorem gas_theta_antitone (f δ U U' : Nat) (h : U ≤ U') :
    le (theta (gasΩ f) δ U') (theta (gasΩ f) δ U) := by
  unfold le theta ratioQ mul inv gasΩ
  simp only [Nat.mul_one, Nat.one_mul]
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  have h1 : (U' + δ + 1) * (U + 1) = (U' + 1) * (U + 1) + δ * (U + 1) := by
    rw [show U' + δ + 1 = (U' + 1) + δ by omega, Nat.add_mul]
  have h2 : (U + δ + 1) * (U' + 1) = (U + 1) * (U' + 1) + δ * (U' + 1) := by
    rw [show U + δ + 1 = (U + 1) + δ by omega, Nat.add_mul]
  rw [h1, h2, Nat.mul_comm (U' + 1) (U + 1)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left δ (Nat.succ_le_succ h)) _

theorem cycle_accessible_iff (H C th tc : PosQ) (nh nc : Nat) :
    le (mul (mul H (pow th nh)) C) (mul H (mul C (pow tc nc)))
      ↔ le (pow th nh) (pow tc nc) := by
  have e1 : mul (mul H (pow th nh)) C = mul (pow th nh) (mul H C) :=
    ext' (by simp only [mul]; ac_rfl) (by simp only [mul]; ac_rfl)
  have e2 : mul H (mul C (pow tc nc)) = mul (pow tc nc) (mul H C) :=
    ext' (by simp only [mul]; ac_rfl) (by simp only [mul]; ac_rfl)
  rw [e1, e2]
  exact mul_le_mul_right_iff _ _ _

theorem nat_pow_le_pow_iff_right' {g s t : Nat} (hg : 2 ≤ g) : g ^ s ≤ g ^ t ↔ s ≤ t := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hts
    have h1 : g ^ (t + 1) ≤ g ^ s := Nat.pow_le_pow_right (by omega) hts
    have h2 : g ^ t < g ^ (t + 1) := by
      rw [Nat.pow_succ]
      have hp : 0 < g ^ t := Nat.pow_pos (by omega)
      have : g ^ t * 2 ≤ g ^ t * g := Nat.mul_le_mul_left _ hg
      omega
    omega
  · intro h
    exact Nat.pow_le_pow_right (by omega) h

def natQ (g : Nat) (hg : 0 < g) : PosQ := ⟨g, 1, hg, Nat.one_pos⟩

theorem commensurable_cycle_iff (g : Nat) (hg : 2 ≤ g) (a b nh nc : Nat) :
    le (pow (pow (natQ g (by omega)) a) nh) (pow (pow (natQ g (by omega)) b) nc)
      ↔ a * nh ≤ b * nc := by
  rw [pow_pow, pow_pow]
  unfold le pow natQ
  simp only [Nat.one_pow, Nat.mul_one]
  exact nat_pow_le_pow_iff_right' hg

theorem carnot_bound (a b nh nc W : Nat) (hacc : a * nh ≤ b * nc) (hW : nc + W = nh) :
    b * W + a * nh ≤ b * nh := by
  have e : b * nh = b * nc + b * W := by rw [← hW, Nat.mul_add]
  omega

theorem carnot_attained (a b k : Nat) :
    a * (b * k) ≤ b * (a * k) ∧ b * (a * k) ≤ a * (b * k) := by
  have e : a * (b * k) = b * (a * k) := by ac_rfl
  rw [e]
  exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem incommensurable_no_reversible_cycle (nh nc : Nat) (h : 0 < nh + nc) :
    ¬ eqv (pow two nh) (pow three nc) := by
  unfold eqv pow two three
  simp only [Nat.one_pow, Nat.mul_one]
  exact two_pow_ne_three_pow nh nc h

example : le (pow two 3) (pow three 2) := by decide
example : ¬ le (pow two 8) (pow three 5) := by decide
example : le (pow two 19) (pow three 12) := by decide

theorem pow_mono {a b : PosQ} (h : le a b) (k : Nat) : le (pow a k) (pow b k) := by
  unfold le pow at *
  simp only
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h k

theorem pow_mul_distrib (a b : PosQ) (k : Nat) : pow (mul a b) k = mul (pow a k) (pow b k) :=
  ext' (by simp only [pow, mul, Nat.mul_pow]) (by simp only [pow, mul, Nat.mul_pow])

theorem mul_pow_add (a : PosQ) (j k : Nat) : mul (pow a j) (pow a k) = pow a (j + k) :=
  ext' (by simp only [pow, mul, Nat.pow_add]) (by simp only [pow, mul, Nat.pow_add])

theorem mul_le_mul' {a b c d : PosQ} (h1 : le a b) (h2 : le c d) : le (mul a c) (mul b d) :=
  le_trans (mul_le_mul_right c h1) (by rw [mul_comm b c, mul_comm b d]; exact mul_le_mul_right b h2)

theorem mul_one_left (a : PosQ) : mul one a = a :=
  ext' (by simp only [mul, one, Nat.one_mul]) (by simp only [mul, one, Nat.one_mul])

theorem not_le_iff_lt (a b : PosQ) : ¬ le a b ↔ lt b a := by
  unfold lt le
  exact Nat.not_le

theorem mul_lt_mul_right {a b : PosQ} (c : PosQ) (h : lt a b) : lt (mul a c) (mul b c) := by
  unfold lt mul at *
  simp only
  have e1 : a.num * c.num * (b.den * c.den) = (a.num * b.den) * (c.num * c.den) := by ac_rfl
  have e2 : b.num * c.num * (a.den * c.den) = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  rw [e1, e2]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos c.num_pos c.den_pos)

def Cut (a0 a1 x : PosQ) (u w : Nat) : Prop := le (mul (pow a0 w) (pow a1 u)) (pow x (u + w))

instance (a0 a1 x : PosQ) (u w : Nat) : Decidable (Cut a0 a1 x u w) :=
  inferInstanceAs (Decidable (le _ _))

theorem cut_state_mono {a0 a1 x y : PosQ} (hxy : le x y) {u w : Nat}
    (h : Cut a0 a1 x u w) : Cut a0 a1 y u w :=
  le_trans h (pow_mono hxy _)

theorem cut_rep_invariant (a0 a1 x : PosQ) (u w k : Nat) (hk : 0 < k) :
    Cut a0 a1 x (k * u) (k * w) ↔ Cut a0 a1 x u w := by
  unfold Cut
  have e1 : mul (pow a0 (k * w)) (pow a1 (k * u)) = pow (mul (pow a0 w) (pow a1 u)) k := by
    rw [pow_mul_distrib, pow_pow, pow_pow, Nat.mul_comm w k, Nat.mul_comm u k]
  have e2 : pow x (k * u + k * w) = pow (pow x (u + w)) k := by
    rw [pow_pow, Nat.mul_comm (u + w) k, Nat.mul_add]
  rw [e1, e2]
  exact (pow_le_iff _ _ hk).symm

theorem shift_mono {a0 a1 : PosQ} (h : le a0 a1) (W U d : Nat) :
    le (mul (pow a0 (W + d)) (pow a1 U)) (mul (pow a0 W) (pow a1 (U + d))) := by
  rw [← mul_pow_add a0 W d, ← mul_pow_add a1 U d, mul_assoc]
  have e : mul (pow a1 U) (pow a1 d) = mul (pow a1 d) (pow a1 U) := mul_comm _ _
  rw [e]
  rw [mul_comm (pow a0 W) (mul (pow a0 d) (pow a1 U)), mul_comm (pow a0 W) (mul (pow a1 d) (pow a1 U))]
  apply mul_le_mul_right
  apply mul_le_mul_right
  exact pow_mono h d

theorem cut_lower_closed {a0 a1 x : PosQ} (h01 : le a0 a1) {u w u' w' : Nat}
    (hpos : 0 < u + w) (hpos' : 0 < u' + w') (hlam : u' * w ≤ u * w')
    (h : Cut a0 a1 x u w) : Cut a0 a1 x u' w' := by
  have h1 := (cut_rep_invariant a0 a1 x u w (u' + w') hpos').mpr h
  apply (cut_rep_invariant a0 a1 x u' w' (u + w) hpos).mp
  unfold Cut at *
  have htot : (u + w) * u' + (u + w) * w' = (u' + w') * u + (u' + w') * w := by
    simp only [Nat.mul_add, Nat.mul_comm]
    omega
  rw [htot]
  have hU : (u + w) * u' ≤ (u' + w') * u := by
    simp only [Nat.mul_add, Nat.mul_comm]
    rw [Nat.mul_comm w u'] at *
    omega
  obtain ⟨d, hd⟩ : ∃ d, (u' + w') * u = (u + w) * u' + d := ⟨(u' + w') * u - (u + w) * u', by omega⟩
  have hW : (u + w) * w' = (u' + w') * w + d := by omega
  rw [hW]
  refine le_trans ?_ h1
  rw [hd]
  exact shift_mono h01 _ _ d

theorem search_last (p : Nat → Prop) [DecidablePred p] (h0 : p 0) :
    ∀ n, ∃ u, u ≤ n ∧ p u ∧ (u = n ∨ ¬ p (u + 1)) := by
  intro n
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, h0, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨u, hun, hpu, hor⟩ := ih
    rcases hor with heq | hnot
    · subst heq
      by_cases hp : p (u + 1)
      · exact ⟨u + 1, Nat.le_refl _, hp, Or.inl rfl⟩
      · exact ⟨u, Nat.le_succ u, hpu, Or.inr hp⟩
    · exact ⟨u, Nat.le_succ_of_le hun, hpu, Or.inr hnot⟩

theorem gap2 (r0 r1 y x : PosQ) (hyx : lt y x) :
    ∃ v, 0 < v ∧ lt (mul (pow y v) r1) (mul (pow x v) r0) := by
  obtain ⟨q, hq, hg⟩ := gap (mul r1 (inv r0)) y x hyx
  refine ⟨q, hq, ?_⟩
  unfold lt mul inv pow at *
  simp only at *
  have e1 : y.num ^ q * r1.num * (x.den ^ q * r0.den) = r1.num * r0.den * y.num ^ q * x.den ^ q := by
    ac_rfl
  have e2 : x.num ^ q * r0.num * (y.den ^ q * r1.den) = x.num ^ q * (r1.den * r0.num * y.den ^ q) := by
    ac_rfl
  rw [e1, e2]
  exact hg

theorem cut_separates (a0 a1 x y : PosQ) (h0 : le a0 y) (h1 : le x a1) (hyx : lt y x) :
    ∃ u w, Cut a0 a1 x u w ∧ ¬ Cut a0 a1 y u w := by
  obtain ⟨v, hv, hg⟩ := gap2 a0 a1 y x hyx
  have hp0 : le (mul (pow a0 (v - 0)) (pow a1 0)) (pow x v) := by
    rw [Nat.sub_zero, pow_zero]
    have e : mul (pow a0 v) one = pow a0 v := ext' (by simp only [mul, pow, one, Nat.mul_one])
      (by simp only [mul, pow, one, Nat.mul_one])
    rw [e]
    exact pow_mono (le_trans h0 (le_of_lt hyx)) v
  obtain ⟨u, huv, hpu, hor⟩ := search_last (fun u => le (mul (pow a0 (v - u)) (pow a1 u)) (pow x v))
    hp0 v
  refine ⟨u, v - u, ?_, ?_⟩
  · unfold Cut
    rw [show u + (v - u) = v by omega]
    exact hpu
  · unfold Cut
    rw [show u + (v - u) = v by omega]
    intro hy
    by_cases huv' : u = v
    · subst huv'
      rw [Nat.sub_self, pow_zero, mul_one_left] at hy
      have ha1y : le a1 y := (pow_le_iff a1 y hv).mpr hy
      exact not_le_of_lt (lt_of_lt_of_le hyx h1) ha1y
    · have hnot : ¬ le (mul (pow a0 (v - (u + 1))) (pow a1 (u + 1))) (pow x v) := by
        rcases hor with heq | hn
        · exact absurd heq huv'
        · exact hn
      have hlt : lt (pow x v) (mul (pow a0 (v - (u + 1))) (pow a1 (u + 1))) :=
        (not_le_iff_lt _ _).mp hnot
      obtain ⟨w, hw⟩ : ∃ w, v - u = w + 1 := ⟨v - (u + 1), by omega⟩
      have hw' : v - (u + 1) = w := by omega
      rw [hw] at hy
      rw [hw'] at hlt
      have ident : mul (mul (pow a0 (w + 1)) (pow a1 u)) a1 = mul (mul (pow a0 w) (pow a1 (u + 1))) a0 :=
        ext' (by simp only [mul, pow, Nat.pow_succ]; ac_rfl) (by simp only [mul, pow, Nat.pow_succ]; ac_rfl)
      have c1 : lt (mul (pow x v) a0) (mul (mul (pow a0 w) (pow a1 (u + 1))) a0) :=
        mul_lt_mul_right a0 hlt
      rw [← ident] at c1
      have c2 : le (mul (mul (pow a0 (w + 1)) (pow a1 u)) a1) (mul (pow y v) a1) :=
        mul_le_mul_right a1 hy
      have c3 := lt_of_lt_of_le c1 c2
      have c4 := lt_of_lt_of_le c3 (le_of_lt hg)
      unfold lt at c4
      exact Nat.lt_irrefl _ c4

theorem entropy_principle_cut (a0 a1 x y : PosQ) (_h0x : le a0 x) (h0y : le a0 y)
    (h1x : le x a1) (_h1y : le y a1) :
    le x y ↔ ∀ u w, Cut a0 a1 x u w → Cut a0 a1 y u w := by
  constructor
  · intro hxy u w h
    exact cut_state_mono hxy h
  · intro hcut
    apply (not_lt_iff_le y x).mp
    intro hyx
    obtain ⟨u, w, hx, hy⟩ := cut_separates a0 a1 x y h0y h1x hyx
    exact hy (hcut u w hx)

theorem odd_pow_mod_two (T q : Nat) (hT : T % 2 = 1) : T ^ q % 2 = 1 := by
  rw [Nat.pow_mod, hT, Nat.one_pow]

theorem two_pow_ne_odd_pow (T p q : Nat) (hT : T % 2 = 1) (hT3 : 3 ≤ T) (h : 0 < p + q) :
    2 ^ p ≠ T ^ q := by
  intro e
  cases p with
  | zero =>
    have hq : 0 < q := by omega
    have h3 : T ≤ T ^ q := by
      have := Nat.pow_le_pow_right (show 0 < T by omega) hq
      simpa using this
    rw [Nat.pow_zero] at e
    omega
  | succ p =>
    have h2 := two_pow_mod_two (Nat.succ_pos p)
    rw [e, odd_pow_mod_two T q hT] at h2
    exact absurd h2 (by decide)

def natQ' (T : Nat) (hT : 0 < T) : PosQ := ⟨T, 1, hT, Nat.one_pos⟩

def ConstrT (T : Nat) (x y : PosQ) : Prop :=
  (∀ p q : Nat, 2 ^ p < T ^ q → le (pow x p) (pow y q)) ∧
  (∀ p q : Nat, T ^ q < 2 ^ p → le (pow y q) (pow x p))

theorem constrT_of_monotone (T : Nat) (hT : 0 < T) (φ : PosQ → PosQ) (x y : PosQ)
    (h2 : ∀ p, φ (pow two p) = pow x p) (h3 : ∀ q, φ (pow (natQ' T hT) q) = pow y q)
    (hmono : ∀ a b, le a b → le (φ a) (φ b)) : ConstrT T x y := by
  constructor
  · intro p q h
    rw [← h2, ← h3]
    apply hmono
    unfold le pow two natQ'
    simp only [Nat.one_pow, Nat.mul_one]
    exact Nat.le_of_lt h
  · intro p q h
    rw [← h2, ← h3]
    apply hmono
    unfold le pow two natQ'
    simp only [Nat.one_pow, Nat.mul_one]
    exact Nat.le_of_lt h

theorem phiT_no_strict_gap (T : Nat) (hT : T % 2 = 1) (hT3 : 3 ≤ T) (x y y' : PosQ)
    (hx : lt one x) (Cy : ConstrT T x y) (Cy' : ConstrT T x y') : ¬ lt y y' := by
  intro hyy
  obtain ⟨q, hq, hg⟩ := gap x y y' hyy
  have hy1 : le one y := by
    have h := Cy.1 0 1 (by simp only [Nat.pow_zero, Nat.pow_one]; omega)
    rw [pow_zero, pow_one] at h
    exact h
  obtain ⟨P, hP⟩ := unbounded x (pow y q) hx
  obtain ⟨p, hp1, hp2⟩ := floor_exists x (pow y q) (one_le_pow hy1 q) P hP
  have hup : lt (pow x (p + 1)) (pow y' q) := by
    rw [pow_succ]
    refine lt_of_le_of_lt (mul_le_mul_right x hp1) ?_
    rw [mul_comm]
    exact hg
  have hne := two_pow_ne_odd_pow T (p + 1) q hT hT3 (by omega)
  rcases Nat.lt_or_gt_of_ne hne with hl | hgt
  · exact not_le_of_lt hp2 (Cy.1 (p + 1) q hl)
  · exact not_le_of_lt hup (Cy'.2 (p + 1) q hgt)

theorem phiT_unique (T : Nat) (hT : T % 2 = 1) (hT3 : 3 ≤ T) (x y y' : PosQ) (hx : lt one x)
    (Cy : ConstrT T x y) (Cy' : ConstrT T x y') : eqv y y' := by
  have h1 := (not_lt_iff_le _ _).mp (phiT_no_strict_gap T hT hT3 x y y' hx Cy Cy')
  have h2 := (not_lt_iff_le _ _).mp (phiT_no_strict_gap T hT hT3 x y' y hx Cy' Cy)
  exact le_antisymm_eqv h2 h1

theorem monotone_reps_agree_odd (T : Nat) (hT : T % 2 = 1) (hT3 : 3 ≤ T)
    (φ ψ : PosQ → PosQ) (x y y' : PosQ)
    (hφ2 : ∀ p, φ (pow two p) = pow x p) (hφT : ∀ q, φ (pow (natQ' T (by omega)) q) = pow y q)
    (hψ2 : ∀ p, ψ (pow two p) = pow x p) (hψT : ∀ q, ψ (pow (natQ' T (by omega)) q) = pow y' q)
    (hφm : ∀ a b, le a b → le (φ a) (φ b)) (hψm : ∀ a b, le a b → le (ψ a) (ψ b))
    (hstrict : ∀ a b, lt a b → lt (φ a) (φ b)) : eqv y y' :=
  phiT_unique T hT hT3 x y y' (one_lt_of_strict φ x hφ2 hstrict)
    (constrT_of_monotone T (by omega) φ x y hφ2 hφT hφm)
    (constrT_of_monotone T (by omega) ψ x y' hψ2 hψT hψm)

end DiscreteMath.Thermo.AdiabaticAccessibilityCut
