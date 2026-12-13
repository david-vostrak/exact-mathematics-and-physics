-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.Thermo.EntropyRepresentation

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

def nsm {S : Type} (comp : S → S → S) (e : S) : Nat → S → S
  | 0, _ => e
  | n + 1, x => comp (nsm comp e n x) x

structure LYSys (S : Type) where
  comp : S → S → S
  e : S
  le : S → S → Prop
  dec : ∀ a b, Decidable (le a b)
  comp_comm : ∀ a b, comp a b = comp b a
  comp_assoc : ∀ a b c, comp (comp a b) c = comp a (comp b c)
  e_comp : ∀ a, comp e a = a
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  mono : ∀ a b c, le a b → le (comp a c) (comp b c)
  cancel : ∀ a b c, le (comp a c) (comp b c) → le a b
  arch : ∀ x y r0 r1, ¬ le x y →
    ∃ v, 0 < v ∧ ¬ le (comp (nsm comp e v x) r0) (comp (nsm comp e v y) r1)

namespace LYSys

variable {S : Type} (L : LYSys S)

def sm (n : Nat) (x : S) : S := nsm L.comp L.e n x

theorem sm_zero (x : S) : L.sm 0 x = L.e := rfl

theorem sm_succ (n : Nat) (x : S) : L.sm (n + 1) x = L.comp (L.sm n x) x := rfl

theorem comp_e (a : S) : L.comp a L.e = a := by
  rw [L.comp_comm, L.e_comp]

theorem swap4 (a b c d : S) :
    L.comp (L.comp a b) (L.comp c d) = L.comp (L.comp a c) (L.comp b d) := by
  rw [L.comp_assoc, L.comp_assoc, ← L.comp_assoc b c d, L.comp_comm b c, L.comp_assoc c b d]

theorem sm_add (a b : Nat) (x : S) : L.sm (a + b) x = L.comp (L.sm a x) (L.sm b x) := by
  induction b with
  | zero => rw [Nat.add_zero, L.sm_zero, L.comp_e]
  | succ b ih => rw [← Nat.add_assoc, L.sm_succ, ih, L.sm_succ, L.comp_assoc]

theorem sm_comp (n : Nat) (x y : S) : L.sm n (L.comp x y) = L.comp (L.sm n x) (L.sm n y) := by
  induction n with
  | zero => rw [L.sm_zero, L.sm_zero, L.sm_zero, L.e_comp]
  | succ n ih => rw [L.sm_succ, L.sm_succ, L.sm_succ, ih, L.swap4]

theorem sm_one (x : S) : L.sm 1 x = x := by
  rw [L.sm_succ, L.sm_zero, L.e_comp]

def lt (a b : S) : Prop := ¬ L.le b a

theorem lt_of_not_le {a b : S} (h : ¬ L.le a b) : L.lt b a := h

theorem le_of_lt {a b : S} (h : L.lt a b) : L.le a b := by
  rcases L.le_total a b with h1 | h1
  · exact h1
  · exact absurd h1 h

theorem mono2 {a b c d : S} (h1 : L.le a b) (h2 : L.le c d) : L.le (L.comp a c) (L.comp b d) := by
  have s1 := L.mono a b c h1
  have s2 := L.mono c d b h2
  rw [L.comp_comm c b, L.comp_comm d b] at s2
  exact L.le_trans _ _ _ s1 s2

theorem lt_comp_le {a b c d : S} (h1 : L.lt a b) (h2 : L.le c d) : L.lt (L.comp a c) (L.comp b d) := by
  intro h
  have s := L.mono c d a h2
  rw [L.comp_comm c a, L.comp_comm d a] at s
  exact h1 (L.cancel b a d (L.le_trans _ _ _ h s))

theorem lt_comp_lt {a b c d : S} (h1 : L.lt a b) (h2 : L.lt c d) : L.lt (L.comp a c) (L.comp b d) :=
  L.lt_comp_le h1 (L.le_of_lt h2)

theorem lt_of_lt_of_le {a b c : S} (h1 : L.lt a b) (h2 : L.le b c) : L.lt a c := by
  intro h
  exact h1 (L.le_trans _ _ _ h2 h)

theorem lt_of_le_of_lt {a b c : S} (h1 : L.le a b) (h2 : L.lt b c) : L.lt a c := by
  intro h
  exact h2 (L.le_trans _ _ _ h h1)

theorem sm_mono {a b : S} (h : L.le a b) (n : Nat) : L.le (L.sm n a) (L.sm n b) := by
  induction n with
  | zero => exact L.le_refl _
  | succ n ih => exact L.mono2 ih h

theorem sm_strict {a b : S} (h : L.lt a b) (n : Nat) : L.lt (L.sm (n + 1) a) (L.sm (n + 1) b) := by
  induction n with
  | zero => rw [L.sm_one, L.sm_one]; exact h
  | succ n ih =>
    rw [L.sm_succ (n + 1) a, L.sm_succ (n + 1) b]
    exact L.lt_comp_lt ih h

theorem sm_reflect {a b : S} {n : Nat} (hn : 0 < n) (h : L.le (L.sm n a) (L.sm n b)) : L.le a b := by
  rcases L.dec a b with hab | hab
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact absurd h (L.sm_strict (L.lt_of_not_le hab) m)
  · exact hab

def Cut (X0 X1 x : S) (u w : Nat) : Prop :=
  L.le (L.comp (L.sm w X0) (L.sm u X1)) (L.sm (u + w) x)

theorem cut_state_mono {X0 X1 x y : S} (hxy : L.le x y) {u w : Nat}
    (h : L.Cut X0 X1 x u w) : L.Cut X0 X1 y u w :=
  L.le_trans _ _ _ h (L.sm_mono hxy _)

theorem shift_le {X0 X1 : S} (h : L.le X0 X1) (W U d : Nat) :
    L.le (L.comp (L.sm (W + d) X0) (L.sm U X1)) (L.comp (L.sm W X0) (L.sm (U + d) X1)) := by
  rw [L.sm_add W d X0, L.sm_add U d X1, L.comp_assoc]
  apply L.mono2 (L.le_refl _)
  rw [L.comp_comm (L.sm U X1) (L.sm d X1)]
  exact L.mono _ _ _ (L.sm_mono h d)

theorem search_last (p : Nat → Prop) (dp : ∀ n, Decidable (p n)) (h0 : p 0) :
    ∀ n, ∃ u, u ≤ n ∧ p u ∧ (u = n ∨ ¬ p (u + 1)) := by
  intro n
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, h0, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨u, hun, hpu, hor⟩ := ih
    rcases hor with heq | hnot
    · subst heq
      rcases dp (u + 1) with hp | hp
      · exact ⟨u, Nat.le_succ u, hpu, Or.inr hp⟩
      · exact ⟨u + 1, Nat.le_refl _, hp, Or.inl rfl⟩
    · exact ⟨u, Nat.le_succ_of_le hun, hpu, Or.inr hnot⟩

theorem step_identity (X0 X1 : S) (w u : Nat) :
    L.comp (L.comp (L.sm (w + 1) X0) (L.sm u X1)) X1
      = L.comp (L.comp (L.sm w X0) (L.sm (u + 1) X1)) X0 := by
  rw [L.sm_succ, L.sm_succ, L.comp_assoc, L.comp_assoc, L.comp_assoc, L.comp_assoc]
  congr 1
  rw [← L.comp_assoc, L.comp_comm X0 (L.sm u X1), L.comp_assoc, L.comp_comm X0 X1]

theorem max_cut (X0 X1 x : S) (hx : L.le X0 x) (v : Nat) :
    ∃ u, u ≤ v ∧ L.le (L.comp (L.sm (v - u) X0) (L.sm u X1)) (L.sm v x) ∧
      (u = v ∨ L.lt (L.sm v x) (L.comp (L.sm (v - (u + 1)) X0) (L.sm (u + 1) X1))) := by
  have h0 : L.le (L.comp (L.sm (v - 0) X0) (L.sm 0 X1)) (L.sm v x) := by
    rw [Nat.sub_zero, L.sm_zero, L.comp_e]
    exact L.sm_mono hx v
  obtain ⟨u, huv, hpu, hor⟩ := search_last
    (fun u => L.le (L.comp (L.sm (v - u) X0) (L.sm u X1)) (L.sm v x))
    (fun n => L.dec _ _) h0 v
  refine ⟨u, huv, hpu, ?_⟩
  rcases hor with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem cut_separates (X0 X1 x y : S) (h0 : L.le X0 y) (h1 : L.le x X1) (hxy : ¬ L.le x y) :
    ∃ u w, L.Cut X0 X1 x u w ∧ ¬ L.Cut X0 X1 y u w := by
  obtain ⟨v, hv, H⟩ := L.arch x y X0 X1 hxy
  have hyx : L.le y x := by
    rcases L.le_total x y with h | h
    · exact absurd h hxy
    · exact h
  obtain ⟨u, huv, hpu, hor⟩ := L.max_cut X0 X1 x (L.le_trans _ _ _ h0 hyx) v
  refine ⟨u, v - u, ?_, ?_⟩
  · unfold Cut
    rw [show u + (v - u) = v by omega]
    exact hpu
  · unfold Cut
    rw [show u + (v - u) = v by omega]
    intro hy
    by_cases huv' : u = v
    · subst huv'
      rw [Nat.sub_self, L.sm_zero, L.e_comp] at hy
      exact hxy (L.le_trans _ _ _ h1 (L.sm_reflect hv hy))
    · have hlt : L.lt (L.sm v x) (L.comp (L.sm (v - (u + 1)) X0) (L.sm (u + 1) X1)) := by
        rcases hor with h | h
        · exact absurd h huv'
        · exact h
      obtain ⟨w, hw⟩ : ∃ w, v - u = w + 1 := ⟨v - (u + 1), by omega⟩
      have hw' : v - (u + 1) = w := by omega
      rw [hw] at hy
      rw [hw'] at hlt
      have c1 := L.lt_comp_le hlt (L.le_refl X0)
      rw [← L.step_identity] at c1
      have c2 := L.lt_of_lt_of_le c1 (L.mono _ _ X1 hy)
      rcases L.le_total (L.comp (L.sm v x) X0) (L.comp (L.sm v y) X1) with h | h
      · exact H h
      · exact c2 h

theorem entropy_principle (X0 X1 x y : S) (h0y : L.le X0 y) (h1x : L.le x X1) :
    L.le x y ↔ ∀ u w, L.Cut X0 X1 x u w → L.Cut X0 X1 y u w := by
  constructor
  · intro hxy u w h
    exact L.cut_state_mono hxy h
  · intro hcut
    rcases L.dec x y with hxy | hxy
    · obtain ⟨u, w, hx, hy⟩ := L.cut_separates X0 X1 x y h0y h1x hxy
      exact absurd (hcut u w hx) hy
    · exact hxy

theorem cut_superadditive (X0 X1 x y : S) (u1 w1 u2 w2 v : Nat)
    (hx : L.le (L.comp (L.sm w1 X0) (L.sm u1 X1)) (L.sm v x))
    (hy : L.le (L.comp (L.sm w2 X0) (L.sm u2 X1)) (L.sm v y)) :
    L.le (L.comp (L.sm (w1 + w2) X0) (L.sm (u1 + u2) X1)) (L.sm v (L.comp x y)) := by
  rw [L.sm_add, L.sm_add, L.sm_comp, L.swap4]
  exact L.mono2 hx hy

theorem pair_sum (X0 X1 : S) (a b c d : Nat) :
    L.comp (L.comp (L.sm a X0) (L.sm b X1)) (L.comp (L.sm c X0) (L.sm d X1))
      = L.comp (L.sm (a + c) X0) (L.sm (b + d) X1) := by
  rw [L.swap4, ← L.sm_add, ← L.sm_add]

theorem top_bound (X0 X1 x : S) (hx1 : L.le x X1) (v : Nat) :
    L.le (L.sm v x) (L.comp (L.sm (v - v) X0) (L.sm v X1)) := by
  rw [Nat.sub_self, L.sm_zero, L.e_comp]
  exact L.sm_mono hx1 v

theorem bound_strict_or_top (X0 X1 x : S) (hx0 : L.le X0 x) (v : Nat) :
    ∃ u1, u1 ≤ v ∧ L.le (L.comp (L.sm (v - u1) X0) (L.sm u1 X1)) (L.sm v x) ∧
      ((u1 < v ∧ L.lt (L.sm v x) (L.comp (L.sm (v - (u1 + 1)) X0) (L.sm (u1 + 1) X1))) ∨
       u1 = v) := by
  obtain ⟨u1, hu1, p1, or1⟩ := L.max_cut X0 X1 x hx0 v
  refine ⟨u1, hu1, p1, ?_⟩
  rcases or1 with h | h
  · exact Or.inr h
  · rcases Nat.lt_or_ge u1 v with h' | h'
    · exact Or.inl ⟨h', h⟩
    · exact Or.inr (by omega)

theorem finish_contra (X0 X1 z : S) (h01 : L.le X0 X1) (v u w W' t : Nat)
    (hsum : W' + t = u + w) (ht : t ≤ u)
    (hs : L.lt (L.sm v z) (L.comp (L.sm W' X0) (L.sm t X1)))
    (hz : L.le (L.comp (L.sm w X0) (L.sm u X1)) (L.sm v z)) : False := by
  obtain ⟨d, hd⟩ : ∃ d, u = t + d := ⟨u - t, by omega⟩
  have hW : W' = w + d := by omega
  have sh := L.shift_le h01 w t d
  rw [← hW, ← hd] at sh
  exact hs (L.le_trans _ _ _ sh hz)

theorem cut_subadditive (X0 X1 x y : S) (h01 : L.le X0 X1)
    (hx0 : L.le X0 x) (hy0 : L.le X0 y) (hx1 : L.le x X1) (hy1 : L.le y X1)
    (u w v : Nat) (huw : u + w = v + v)
    (hxy : L.le (L.comp (L.sm w X0) (L.sm u X1)) (L.sm v (L.comp x y))) :
    ∃ u1 u2, u1 ≤ v ∧ u2 ≤ v ∧
      L.le (L.comp (L.sm (v - u1) X0) (L.sm u1 X1)) (L.sm v x) ∧
      L.le (L.comp (L.sm (v - u2) X0) (L.sm u2 X1)) (L.sm v y) ∧
      u ≤ u1 + u2 + 1 := by
  obtain ⟨u1, hu1, p1, or1⟩ := L.bound_strict_or_top X0 X1 x hx0 v
  obtain ⟨u2, hu2, p2, or2⟩ := L.bound_strict_or_top X0 X1 y hy0 v
  refine ⟨u1, u2, hu1, hu2, p1, p2, ?_⟩
  apply Nat.le_of_not_lt
  intro hbig
  rw [L.sm_comp] at hxy
  rcases or1 with ⟨l1, s1⟩ | e1 <;> rcases or2 with ⟨l2, s2⟩ | e2
  · have s3 := L.lt_comp_lt s1 s2
    rw [L.pair_sum, ← L.sm_comp] at s3
    rw [← L.sm_comp] at hxy
    exact L.finish_contra X0 X1 (L.comp x y) h01 v u w _ _ (by omega) (by omega) s3 hxy
  · subst e2
    have s3 := L.lt_comp_le s1 (L.top_bound X0 X1 y hy1 u2)
    rw [L.pair_sum, ← L.sm_comp] at s3
    rw [← L.sm_comp] at hxy
    exact L.finish_contra X0 X1 (L.comp x y) h01 u2 u w _ _ (by omega) (by omega) s3 hxy
  · subst e1
    have s3 := L.lt_comp_le s2 (L.top_bound X0 X1 x hx1 u1)
    rw [L.pair_sum, ← L.sm_comp, L.comp_comm y x] at s3
    rw [← L.sm_comp] at hxy
    exact L.finish_contra X0 X1 (L.comp x y) h01 u1 u w _ _ (by omega) (by omega) s3 hxy
  · omega

theorem sm_mul (m n : Nat) (x : S) : L.sm n (L.sm m x) = L.sm (m * n) x := by
  induction n with
  | zero => rw [Nat.mul_zero, L.sm_zero, L.sm_zero]
  | succ n ih => rw [L.sm_succ, ih, Nat.mul_succ, L.sm_add]

theorem cut_scale (X0 X1 z : S) (u w v N : Nat)
    (h : L.le (L.comp (L.sm w X0) (L.sm u X1)) (L.sm v z)) :
    L.le (L.comp (L.sm (w * N) X0) (L.sm (u * N) X1)) (L.sm (v * N) z) := by
  have k := L.sm_mono h N
  rw [L.sm_comp, L.sm_mul, L.sm_mul, L.sm_mul] at k
  exact k

theorem cut_additive_refined (X0 X1 x y : S) (h01 : L.le X0 X1)
    (hx0 : L.le X0 x) (hy0 : L.le X0 y) (hx1 : L.le x X1) (hy1 : L.le y X1)
    (u w v : Nat) (huw : u + w = v + v)
    (hxy : L.le (L.comp (L.sm w X0) (L.sm u X1)) (L.sm v (L.comp x y))) (N : Nat) :
    ∃ u1 u2, u1 ≤ v * N ∧ u2 ≤ v * N ∧
      L.le (L.comp (L.sm (v * N - u1) X0) (L.sm u1 X1)) (L.sm (v * N) x) ∧
      L.le (L.comp (L.sm (v * N - u2) X0) (L.sm u2 X1)) (L.sm (v * N) y) ∧
      u * N ≤ u1 + u2 + 1 := by
  have hN := L.cut_scale X0 X1 (L.comp x y) u w v N hxy
  exact L.cut_subadditive X0 X1 x y h01 hx0 hy0 hx1 hy1 (u * N) (w * N) (v * N)
    (by rw [← Nat.add_mul, huw, Nat.add_mul]) hN

end LYSys

theorem PosQ.le_total' (a b : PosQ) : le a b ∨ le b a := Nat.le_total _ _

theorem nsm_eq_pow (x : PosQ) : ∀ n, nsm mul one n x = pow x n := by
  intro n
  induction n with
  | zero => exact (pow_zero x).symm
  | succ n ih =>
    show mul (nsm mul one n x) x = pow x (n + 1)
    rw [ih, pow_succ]

def qModel : LYSys PosQ where
  comp := mul
  e := one
  le := le
  dec := fun a b => inferInstanceAs (Decidable (le a b))
  comp_comm := mul_comm
  comp_assoc := mul_assoc
  e_comp := mul_one_left
  le_refl := PosQ.le_refl
  le_trans := fun _ _ _ h1 h2 => PosQ.le_trans h1 h2
  le_total := PosQ.le_total'
  mono := fun _ _ c h => mul_le_mul_right c h
  cancel := fun a b c h => (mul_le_mul_right_iff a b c).mp h
  arch := by
    intro x y r0 r1 h
    obtain ⟨v, hv, hg⟩ := gap2 r0 r1 y x ((not_le_iff_lt x y).mp h)
    refine ⟨v, hv, ?_⟩
    rw [nsm_eq_pow, nsm_eq_pow]
    exact not_le_of_lt hg

theorem qModel_entropy_principle (X0 X1 x y : PosQ) (h0y : le X0 y) (h1x : le x X1) :
    le x y ↔ ∀ u w, qModel.Cut X0 X1 x u w → qModel.Cut X0 X1 y u w :=
  qModel.entropy_principle X0 X1 x y h0y h1x

def four : PosQ := ⟨4, 1, by decide, Nat.one_pos⟩

theorem cut_boundary_never_rational (u w : Nat) (h : 0 < u + w) :
    ¬ eqv (mul (pow one w) (pow four u)) (pow three (u + w)) := by
  unfold eqv mul pow one four three
  simp only [Nat.one_pow, Nat.one_mul, Nat.mul_one]
  have e : (4 : Nat) ^ u = 2 ^ (2 * u) := by
    rw [Nat.pow_mul]
  rw [e]
  intro hq
  rcases Nat.eq_zero_or_pos u with hu | hu
  · subst hu
    simp only [Nat.pow_zero, Nat.zero_add, Nat.mul_zero] at hq
    exact two_pow_ne_three_pow 0 w (by omega) hq
  · exact two_pow_ne_three_pow (2 * u) (u + w) (by omega) hq

def binS (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => f (j + 1) + binS f j

def bin : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, j => binS (bin k) j

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem bin_zero_left (j : Nat) : bin 0 j = 1 := by cases j <;> rfl

theorem bin_zero_right (k : Nat) : bin k 0 = 1 := by cases k <;> rfl

theorem bin_fact : ∀ n k j, k + j = n → bin k j * fact k * fact j = fact (k + j) := by
  intro n
  induction n with
  | zero =>
    intro k j h
    have hk : k = 0 := by omega
    have hj : j = 0 := by omega
    subst hk
    subst hj
    decide
  | succ n ih =>
    intro k j h
    cases k with
    | zero =>
      rw [bin_zero_left, Nat.zero_add]
      simp only [fact, Nat.one_mul]
    | succ k =>
      cases j with
      | zero =>
        rw [bin_zero_right, Nat.add_zero]
        simp only [fact, Nat.one_mul, Nat.mul_one]
      | succ j =>
        have h1 := ih k (j + 1) (by omega)
        have h2 := ih (k + 1) j (by omega)
        show (bin k (j + 1) + bin (k + 1) j) * fact (k + 1) * fact (j + 1) = fact (k + 1 + (j + 1))
        have e1 : fact (k + 1) = (k + 1) * fact k := rfl
        have e2 : fact (j + 1) = (j + 1) * fact j := rfl
        have e3 : fact (k + 1 + (j + 1)) = (k + j + 2) * fact (k + (j + 1)) := by
          rw [show k + 1 + (j + 1) = (k + (j + 1)) + 1 by omega]
          rfl
        have e4 : k + 1 + j = k + (j + 1) := by omega
        rw [e4] at h2
        rw [e3, Nat.add_mul, Nat.add_mul]
        have t1 : bin k (j + 1) * fact (k + 1) * fact (j + 1)
            = (k + 1) * (bin k (j + 1) * fact k * fact (j + 1)) := by
          rw [e1]; ac_rfl
        have t2 : bin (k + 1) j * fact (k + 1) * fact (j + 1)
            = (j + 1) * (bin (k + 1) j * fact (k + 1) * fact j) := by
          rw [e2]; ac_rfl
        rw [t1, t2, h1, h2, ← Nat.add_mul]
        congr 1
        omega

theorem bin_pos (k j : Nat) : 0 < bin k j := by
  have h := bin_fact (k + j) k j rfl
  rcases Nat.eq_zero_or_pos (bin k j) with h0 | hp
  · rw [h0, Nat.zero_mul, Nat.zero_mul] at h
    have := fact_pos (k + j)
    omega
  · exact hp

theorem bin_ratio (i l : Nat) : bin (i + 1) l * (i + 1) = bin i (l + 1) * (l + 1) := by
  have h1 := bin_fact (i + 1 + l) (i + 1) l rfl
  have h2 := bin_fact (i + (l + 1)) i (l + 1) rfl
  have e : i + 1 + l = i + (l + 1) := by omega
  rw [e] at h1
  have hpos : 0 < fact i * fact l := Nat.mul_pos (fact_pos i) (fact_pos l)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have a1 : bin (i + 1) l * (i + 1) * (fact i * fact l) = bin (i + 1) l * fact (i + 1) * fact l := by
    show _ = bin (i + 1) l * ((i + 1) * fact i) * fact l
    ac_rfl
  have a2 : bin i (l + 1) * (l + 1) * (fact i * fact l) = bin i (l + 1) * fact i * fact (l + 1) := by
    show _ = bin i (l + 1) * fact i * ((l + 1) * fact l)
    ac_rfl
  rw [a1, a2, h1, h2]

theorem bin_shift (U N : Nat) : bin (U + 1) N * (U + 1) = bin U N * (U + N + 1) := by
  have h1 := bin_fact (U + 1 + N) (U + 1) N rfl
  have h2 := bin_fact (U + N) U N rfl
  have hpos : 0 < fact U * fact N := Nat.mul_pos (fact_pos U) (fact_pos N)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have a1 : bin (U + 1) N * (U + 1) * (fact U * fact N) = bin (U + 1) N * fact (U + 1) * fact N := by
    show _ = bin (U + 1) N * ((U + 1) * fact U) * fact N
    ac_rfl
  have e3 : fact (U + 1 + N) = (U + N + 1) * fact (U + N) := by
    rw [show U + 1 + N = (U + N) + 1 by omega]
    rfl
  rw [a1, h1, e3, ← h2]
  ac_rfl

def LogConcave (Ω : Nat → PosQ) : Prop :=
  ∀ U, le (mul (Ω U) (Ω (U + 2))) (mul (Ω (U + 1)) (Ω (U + 1)))

theorem theta_step_of_logconcave (Ω : Nat → PosQ) (h : LogConcave Ω) (U : Nat) :
    le (theta Ω 1 (U + 1)) (theta Ω 1 U) := by
  have hU := h U
  unfold theta ratioQ le mul inv at *
  simp only at *
  have e1 : (Ω (U + 1 + 1)).num * (Ω (U + 1)).den * ((Ω (U + 1)).den * (Ω U).num)
      = (Ω U).num * (Ω (U + 2)).num * ((Ω (U + 1)).den * (Ω (U + 1)).den) := by
    show (Ω (U + 2)).num * (Ω (U + 1)).den * ((Ω (U + 1)).den * (Ω U).num) = _
    ac_rfl
  have e2 : (Ω (U + 1)).num * (Ω U).den * ((Ω (U + 1 + 1)).den * (Ω (U + 1)).num)
      = (Ω (U + 1)).num * (Ω (U + 1)).num * ((Ω U).den * (Ω (U + 2)).den) := by
    show (Ω (U + 1)).num * (Ω U).den * ((Ω (U + 2)).den * (Ω (U + 1)).num) = _
    ac_rfl
  rw [e1, e2]
  exact hU

theorem theta_antitone_of_logconcave (Ω : Nat → PosQ) (h : LogConcave Ω) :
    ∀ U k, le (theta Ω 1 (U + k)) (theta Ω 1 U) := by
  intro U k
  induction k with
  | zero => exact PosQ.le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact PosQ.le_trans (theta_step_of_logconcave Ω h (U + k)) ih

theorem logconcave_mul (Ω1 Ω2 : Nat → PosQ) (h1 : LogConcave Ω1) (h2 : LogConcave Ω2) :
    LogConcave (fun U => mul (Ω1 U) (Ω2 U)) := by
  intro U
  have k := mul_le_mul' (h1 U) (h2 U)
  have e1 : mul (mul (Ω1 U) (Ω2 U)) (mul (Ω1 (U + 2)) (Ω2 (U + 2)))
      = mul (mul (Ω1 U) (Ω1 (U + 2))) (mul (Ω2 U) (Ω2 (U + 2))) :=
    ext' (by simp only [mul]; ac_rfl) (by simp only [mul]; ac_rfl)
  have e2 : mul (mul (Ω1 (U + 1)) (Ω2 (U + 1))) (mul (Ω1 (U + 1)) (Ω2 (U + 1)))
      = mul (mul (Ω1 (U + 1)) (Ω1 (U + 1))) (mul (Ω2 (U + 1)) (Ω2 (U + 1))) :=
    ext' (by simp only [mul]; ac_rfl) (by simp only [mul]; ac_rfl)
  show le (mul (mul (Ω1 U) (Ω2 U)) (mul (Ω1 (U + 2)) (Ω2 (U + 2))))
    (mul (mul (Ω1 (U + 1)) (Ω2 (U + 1))) (mul (Ω1 (U + 1)) (Ω2 (U + 1))))
  rw [e1, e2]
  exact k

def shiftPow (c f : Nat) (U : Nat) : PosQ :=
  ⟨(U + c + 1) ^ f, 1, Nat.pow_pos (Nat.succ_pos _), Nat.one_pos⟩

theorem logconcave_shiftPow (c f : Nat) : LogConcave (shiftPow c f) := by
  intro U
  unfold le mul shiftPow
  simp only [Nat.mul_one]
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  rw [show U + 2 + c + 1 = (U + c + 1) + 2 by omega, show U + 1 + c + 1 = (U + c + 1) + 1 by omega]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

theorem polynomial_theta_antitone (c1 f1 c2 f2 U k : Nat) :
    le (theta (fun U => mul (shiftPow c1 f1 U) (shiftPow c2 f2 U)) 1 (U + k))
      (theta (fun U => mul (shiftPow c1 f1 U) (shiftPow c2 f2 U)) 1 U) :=
  theta_antitone_of_logconcave _ (logconcave_mul _ _ (logconcave_shiftPow c1 f1)
    (logconcave_shiftPow c2 f2)) U k

def einΩ (N : Nat) (U : Nat) : PosQ := ⟨bin U N, 1, bin_pos U N, Nat.one_pos⟩

theorem einstein_logconcave (N : Nat) : LogConcave (einΩ N) := by
  intro U
  unfold le mul einΩ
  simp only [Nat.mul_one]
  have s1 := bin_shift U N
  have s2 := bin_shift (U + 1) N
  have hp : 0 < (U + 1) * (U + 2) := Nat.mul_pos (Nat.succ_pos U) (Nat.succ_pos (U + 1))
  apply Nat.le_of_mul_le_mul_right _ hp
  have l1 : bin U N * bin (U + 2) N * ((U + 1) * (U + 2))
      = (bin U N * (U + 1)) * (bin (U + 1) N * (U + 1 + N + 1)) := by
    rw [← s2]
    show _ = bin U N * (U + 1) * (bin (U + 1 + 1) N * (U + 1 + 1))
    ac_rfl
  have r1 : bin (U + 1) N * bin (U + 1) N * ((U + 1) * (U + 2))
      = (bin (U + 1) N * (U + 2)) * (bin U N * (U + N + 1)) := by
    rw [← s1]
    ac_rfl
  rw [l1, r1]
  have key : (U + 1) * (U + 1 + N + 1) ≤ (U + 2) * (U + N + 1) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    have : U * N ≤ U * N := Nat.le_refl _
    omega
  calc bin U N * (U + 1) * (bin (U + 1) N * (U + 1 + N + 1))
      = (bin U N * bin (U + 1) N) * ((U + 1) * (U + 1 + N + 1)) := by ac_rfl
    _ ≤ (bin U N * bin (U + 1) N) * ((U + 2) * (U + N + 1)) := Nat.mul_le_mul_left _ key
    _ = bin (U + 1) N * (U + 2) * (bin U N * (U + N + 1)) := by ac_rfl

theorem einstein_theta_antitone (N U k : Nat) :
    le (theta (einΩ N) 1 (U + k)) (theta (einΩ N) 1 U) :=
  theta_antitone_of_logconcave (einΩ N) (einstein_logconcave N) U k

def twoLevelTheta (U D : Nat) : PosQ := ratioQ (einΩ D (U + 1)) (einΩ (D + 1) U)

theorem two_level_theta_lt_one_iff (U D : Nat) : lt (twoLevelTheta U D) one ↔ D < U := by
  unfold twoLevelTheta ratioQ lt mul inv einΩ one
  simp only [Nat.mul_one, Nat.one_mul]
  have r := bin_ratio U D
  have hb := bin_pos U (D + 1)
  constructor
  · intro h
    have k := Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos U)
    rw [r] at k
    have := lt_of_mul_lt_mul_right' (by
      calc (D + 1) * bin U (D + 1) = bin U (D + 1) * (D + 1) := Nat.mul_comm _ _
        _ < bin U (D + 1) * (U + 1) := k
        _ = (U + 1) * bin U (D + 1) := Nat.mul_comm _ _)
    omega
  · intro h
    apply lt_of_mul_lt_mul_right' (a := U + 1)
    rw [r]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hb

theorem two_level_theta_one_iff (U D : Nat) : eqv (twoLevelTheta U D) one ↔ D = U := by
  unfold twoLevelTheta ratioQ eqv mul inv einΩ one
  simp only [Nat.mul_one, Nat.one_mul]
  have r := bin_ratio U D
  have hb := bin_pos U (D + 1)
  constructor
  · intro h
    rw [h] at r
    have := Nat.eq_of_mul_eq_mul_left hb r
    omega
  · intro h
    subst h
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos D)
    rw [r]

example : bin 3 2 = 10 := by decide
example : lt (twoLevelTheta 3 1) one := by decide
example : ¬ lt (twoLevelTheta 1 3) one := by decide

end DiscreteMath.Thermo.EntropyRepresentation
