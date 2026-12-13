/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ArithmeticCombinatorics/CRT.lean
  Pillar 1: Constructive Chinese Remainder Theorem for two moduli and
  arbitrary pairwise-coprime finite lists of moduli via Bézout (`extGcd`).
  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide.
-/
import ArithmeticCombinatorics.Core

namespace ArithmeticCombinatorics

/-- Helper lemma: if `x % m = y % m` and `x ≤ y`, then `m ∣ (y - x)`. -/
theorem dvd_sub_of_mod_eq {x y m : Nat} (hle : x ≤ y) (hmod : x % m = y % m) : m ∣ y - x := by
  by_cases hm : m = 0
  · subst hm
    simp at hmod
    omega
  · have h1 : y = m * (y / m) + y % m := (Nat.div_add_mod y m).symm
    have h2 : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
    have hdiv_le : x / m ≤ y / m := Nat.div_le_div_right hle
    refine ⟨y / m - x / m, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega

/-- Helper lemma: if `m ∣ (y - x)` and `x ≤ y`, then `x % m = y % m`. -/
theorem mod_eq_of_dvd_sub {x y m : Nat} (hle : x ≤ y) (hdvd : m ∣ y - x) : x % m = y % m := by
  rcases hdvd with ⟨k, hk⟩
  have hy : y = x + m * k := by omega
  rw [hy, Nat.add_mul_mod_self_left]

/-- Constructive CRT witness for two coprime moduli `m1, m2`. -/
def crtTwo (a1 m1 a2 m2 : Nat) : Nat :=
  let M := m1 * m2
  if M = 0 then 0
  else
    let res := extGcd m1 m2
    let u := res.1
    let v := res.2.1
    let xInt : Int := (a1 : Int) * ((m2 : Int) * v) + (a2 : Int) * ((m1 : Int) * u)
    (xInt % (M : Int)).toNat

/-- Helper: integer mod reduction modulo a factor `m1` of `m1 * m2`. -/
theorem int_emod_emod_mul_left (x : Int) (m1 m2 : Nat) :
    (x % ((m1 * m2 : Nat) : Int)) % (m1 : Int) = x % (m1 : Int) := by
  have hcast : ((m1 * m2 : Nat) : Int) = (m1 : Int) * (m2 : Int) := by simp
  rw [hcast]
  have hdiv : ((m1 : Int) * (m2 : Int)) * (x / ((m1 : Int) * (m2 : Int))) +
      x % ((m1 : Int) * (m2 : Int)) = x := Int.mul_ediv_add_emod x _
  calc (x % ((m1 : Int) * (m2 : Int))) % (m1 : Int)
      = (x % ((m1 : Int) * (m2 : Int)) +
          (m1 : Int) * ((m2 : Int) * (x / ((m1 : Int) * (m2 : Int))))) % (m1 : Int) := by
            rw [Int.add_mul_emod_self_left]
    _ = x % (m1 : Int) := by
          congr 1
          rw [← Int.mul_assoc, Int.add_comm]
          exact hdiv

theorem int_emod_emod_mul_right (x : Int) (m1 m2 : Nat) :
    (x % ((m1 * m2 : Nat) : Int)) % (m2 : Int) = x % (m2 : Int) := by
  have hcomm : m1 * m2 = m2 * m1 := Nat.mul_comm m1 m2
  rw [hcomm]
  exact int_emod_emod_mul_left x m2 m1

/-- **THEOREM 1A — Constructive Chinese Remainder Theorem (Two Coprime Moduli)**:
    For any `m1, m2 > 0` with `gcd m1 m2 = 1`, `crtTwo a1 m1 a2 m2` is an explicit
    computable witness `< m1 * m2` solving `x ≡ a1 (mod m1)` and `x ≡ a2 (mod m2)`. -/
theorem crt_two_coprime {a1 m1 a2 m2 : Nat} (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hcop : Nat.gcd m1 m2 = 1) :
    crtTwo a1 m1 a2 m2 < m1 * m2 ∧
    crtTwo a1 m1 a2 m2 % m1 = a1 % m1 ∧
    crtTwo a1 m1 a2 m2 % m2 = a2 % m2 := by
  have hMpos : 0 < m1 * m2 := Nat.mul_pos hm1 hm2
  have hMne : m1 * m2 ≠ 0 := Nat.ne_of_gt hMpos
  unfold crtTwo
  simp only [hMne, ↓reduceIte]
  let u := (extGcd m1 m2).1
  let v := (extGcd m1 m2).2.1
  let xInt : Int := (a1 : Int) * ((m2 : Int) * v) + (a2 : Int) * ((m1 : Int) * u)
  have hspec := extGcd_spec m1 m2
  dsimp only at hspec
  have hbez : (m1 : Int) * u + (m2 : Int) * v = 1 := by
    change (m1 : Int) * (extGcd m1 m2).1 + (m2 : Int) * (extGcd m1 m2).2.1 = 1
    rw [hspec.1, hspec.2, hcop]; rfl
  have hMint_pos : (0 : Int) < ((m1 * m2 : Nat) : Int) := by omega
  have hnn : 0 ≤ xInt % ((m1 * m2 : Nat) : Int) :=
    Int.emod_nonneg xInt (Int.ne_of_gt hMint_pos)
  have hlt : xInt % ((m1 * m2 : Nat) : Int) < ((m1 * m2 : Nat) : Int) :=
    Int.emod_lt_of_pos xInt hMint_pos
  have htoNat : (((xInt % ((m1 * m2 : Nat) : Int)).toNat : Nat) : Int) =
      xInt % ((m1 * m2 : Nat) : Int) := Int.toNat_of_nonneg hnn
  change (xInt % ((m1 * m2 : Nat) : Int)).toNat < m1 * m2 ∧
    (xInt % ((m1 * m2 : Nat) : Int)).toNat % m1 = a1 % m1 ∧
    (xInt % ((m1 * m2 : Nat) : Int)).toNat % m2 = a2 % m2
  refine ⟨by omega, ?_, ?_⟩
  · -- Congruence mod m1
    have hmod1 : xInt % (m1 : Int) = (a1 : Int) % (m1 : Int) := by
      have hm2v : (m2 : Int) * v = 1 - (m1 : Int) * u := by omega
      have hx1 : xInt = (a1 : Int) + (m1 : Int) * ((a2 : Int) * u - (a1 : Int) * u) := by
        dsimp only [xInt]
        rw [hm2v, Int.mul_sub, Int.mul_one]
        have e1 : (a1 : Int) * ((m1 : Int) * u) = (m1 : Int) * ((a1 : Int) * u) := by
          rw [Int.mul_left_comm]
        have e2 : (a2 : Int) * ((m1 : Int) * u) = (m1 : Int) * ((a2 : Int) * u) := by
          rw [Int.mul_left_comm]
        rw [e1, e2, Int.mul_sub]
        omega
      rw [hx1, Int.add_mul_emod_self_left]
    have hcast : ((((xInt % ((m1 * m2 : Nat) : Int)).toNat % m1 : Nat)) : Int) =
        (xInt % ((m1 * m2 : Nat) : Int)) % (m1 : Int) := by
      rw [← htoNat]; simp [Int.natCast_emod]
    rw [int_emod_emod_mul_left, hmod1] at hcast
    have hrhs : (((a1 % m1 : Nat)) : Int) = (a1 : Int) % (m1 : Int) := by simp [Int.natCast_emod]
    omega
  · -- Congruence mod m2
    have hmod2 : xInt % (m2 : Int) = (a2 : Int) % (m2 : Int) := by
      have hm1u : (m1 : Int) * u = 1 - (m2 : Int) * v := by omega
      have hx2 : xInt = (a2 : Int) + (m2 : Int) * ((a1 : Int) * v - (a2 : Int) * v) := by
        dsimp only [xInt]
        rw [hm1u, Int.mul_sub, Int.mul_one]
        have e1 : (a1 : Int) * ((m2 : Int) * v) = (m2 : Int) * ((a1 : Int) * v) := by
          rw [Int.mul_left_comm]
        have e2 : (a2 : Int) * ((m2 : Int) * v) = (m2 : Int) * ((a2 : Int) * v) := by
          rw [Int.mul_left_comm]
        rw [e1, e2, Int.mul_sub]
        omega
      rw [hx2, Int.add_mul_emod_self_left]
    have hcast : ((((xInt % ((m1 * m2 : Nat) : Int)).toNat % m2 : Nat)) : Int) =
        (xInt % ((m1 * m2 : Nat) : Int)) % (m2 : Int) := by
      rw [← htoNat]; simp [Int.natCast_emod]
    rw [int_emod_emod_mul_right, hmod2] at hcast
    have hrhs : (((a2 % m2 : Nat)) : Int) = (a2 : Int) % (m2 : Int) := by simp [Int.natCast_emod]
    omega

/-- **THEOREM 1B — Uniqueness of CRT Solution (Two Coprime Moduli)**:
    Any two naturals congruent modulo coprime `m1` and `m2` are congruent modulo `m1 * m2`. -/
theorem crt_two_unique {x y m1 m2 : Nat} (hcop : Nat.gcd m1 m2 = 1)
    (h1 : x % m1 = y % m1) (h2 : x % m2 = y % m2) :
    x % (m1 * m2) = y % (m1 * m2) := by
  cases Nat.le_total x y with
  | inl hle =>
    have hd1 : m1 ∣ y - x := dvd_sub_of_mod_eq hle h1
    have hd2 : m2 ∣ y - x := dvd_sub_of_mod_eq hle h2
    exact mod_eq_of_dvd_sub hle (coprime_mul_dvd hcop hd1 hd2)
  | inr hle =>
    have hd1 : m1 ∣ x - y := dvd_sub_of_mod_eq hle h1.symm
    have hd2 : m2 ∣ x - y := dvd_sub_of_mod_eq hle h2.symm
    exact (mod_eq_of_dvd_sub hle (coprime_mul_dvd hcop hd1 hd2)).symm

/-- Pairwise coprimality of a list of moduli. -/
inductive PairwiseCoprime : List Nat → Prop
  | nil : PairwiseCoprime []
  | cons {m : Nat} {ms : List Nat} :
      (∀ m', m' ∈ ms → Nat.gcd m m' = 1) → PairwiseCoprime ms → PairwiseCoprime (m :: ms)

theorem gcd_prodList_of_forall_coprime {m : Nat} {ms : List Nat}
    (h : ∀ m', m' ∈ ms → Nat.gcd m m' = 1) : Nat.gcd m (prodList ms) = 1 := by
  induction ms with
  | nil =>
    simp [prodList]
  | cons x xs ih =>
    simp only [prodList]
    have hx : Nat.gcd m x = 1 := h x List.mem_cons_self
    have hxs : Nat.gcd m (prodList xs) = 1 := ih (fun m' hm' => h m' (List.mem_cons_of_mem x hm'))
    rw [Nat.gcd_comm]
    exact coprime_mul_left (by rw [Nat.gcd_comm]; exact hx) (by rw [Nat.gcd_comm]; exact hxs)

theorem prodList_pos {ms : List Nat} (hpos : ∀ m, m ∈ ms → 0 < m) : 0 < prodList ms := by
  induction ms with
  | nil => decide
  | cons x xs ih =>
    simp only [prodList]
    exact Nat.mul_pos (hpos x List.mem_cons_self) (ih (fun m hm => hpos m (List.mem_cons_of_mem x hm)))

theorem dvd_prodList_of_mem {m : Nat} {ms : List Nat} (hm : m ∈ ms) : m ∣ prodList ms := by
  induction ms with
  | nil => cases hm
  | cons x xs ih =>
    simp only [prodList]
    cases hm with
    | head => exact Nat.dvd_mul_right _ (prodList xs)
    | tail _ hxs => exact Nat.dvd_trans (ih hxs) (Nat.dvd_mul_left (prodList xs) _)

theorem mod_eq_of_mod_mul_eq {x y d M : Nat} (hd : d ∣ M) (h : x % M = y % M) :
    x % d = y % d := by
  rcases hd with ⟨k, rfl⟩
  have hx : (x % (d * k)) % d = x % d := Nat.mod_mul_right_mod x d k
  have hy : (y % (d * k)) % d = y % d := Nat.mod_mul_right_mod y d k
  rw [← hx, h, hy]

/-- Constructive CRT solver for an arbitrary list of `(remainder, modulus)` pairs. -/
def crtList : List (Nat × Nat) → Nat
  | [] => 0
  | (a, m) :: rest =>
    crtTwo a m (crtList rest) (prodList (rest.map Prod.snd))

/-- **THEOREM 1C — Constructive Chinese Remainder Theorem (Arbitrary Pairwise-Coprime List)**:
    For any list `sys` of `(a_i, m_i)` with positive, pairwise-coprime moduli `m_i`,
    `crtList sys` is an explicit computable witness strictly less than `∏ m_i`
    simultaneously satisfying `x ≡ a_i (mod m_i)` for every entry. -/
theorem crt_list_coprime (sys : List (Nat × Nat))
    (hpos : ∀ p, p ∈ sys → 0 < p.2)
    (hcop : PairwiseCoprime (sys.map Prod.snd)) :
    crtList sys < prodList (sys.map Prod.snd) ∧
    ∀ p, p ∈ sys → crtList sys % p.2 = p.1 % p.2 := by
  induction sys with
  | nil =>
    refine ⟨by decide, fun p hp => nomatch hp⟩
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    simp only [List.map_cons, prodList] at hcop ⊢
    cases hcop with
    | cons hcop_hd hcop_tl =>
      have hm_pos : 0 < m := hpos (a, m) List.mem_cons_self
      have htl_pos : ∀ p, p ∈ tl → 0 < p.2 :=
        fun p hp => hpos p (List.mem_cons_of_mem (a, m) hp)
      have hM_pos : 0 < prodList (tl.map Prod.snd) := by
        apply prodList_pos
        intro m' hm'
        rcases List.mem_map.mp hm' with ⟨p, hp, rfl⟩
        exact htl_pos p hp
      have hg : Nat.gcd m (prodList (tl.map Prod.snd)) = 1 :=
        gcd_prodList_of_forall_coprime hcop_hd
      have ⟨_, hih_mod⟩ := ih htl_pos hcop_tl
      have htwo := crt_two_coprime (a1 := a) (a2 := crtList tl) hm_pos hM_pos hg
      simp only [crtList]
      refine ⟨htwo.1, ?_⟩
      intro p hp
      cases hp with
      | head => exact htwo.2.1
      | tail _ hptl =>
        have hdvd : p.2 ∣ prodList (tl.map Prod.snd) :=
          dvd_prodList_of_mem (List.mem_map.mpr ⟨p, hptl, rfl⟩)
        have hred := mod_eq_of_mod_mul_eq hdvd htwo.2.2
        rw [hred, hih_mod p hptl]

/-- **THEOREM 1D — Uniqueness of CRT Solution (Arbitrary Pairwise-Coprime List)**:
    Any two naturals matching modulo every entry in a pairwise-coprime system
    are congruent modulo the full product `∏ m_i`. -/
theorem crt_list_unique (sys : List (Nat × Nat))
    (hcop : PairwiseCoprime (sys.map Prod.snd)) {x y : Nat}
    (hmatch : ∀ p, p ∈ sys → x % p.2 = y % p.2) :
    x % prodList (sys.map Prod.snd) = y % prodList (sys.map Prod.snd) := by
  induction sys with
  | nil =>
    simp [prodList, Nat.mod_one]
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    simp only [List.map_cons, prodList] at hcop ⊢
    cases hcop with
    | cons hcop_hd hcop_tl =>
      have hg : Nat.gcd m (prodList (tl.map Prod.snd)) = 1 :=
        gcd_prodList_of_forall_coprime hcop_hd
      have h1 : x % m = y % m := hmatch (a, m) List.mem_cons_self
      have h2 : x % prodList (tl.map Prod.snd) = y % prodList (tl.map Prod.snd) :=
        ih hcop_tl (fun p hp => hmatch p (List.mem_cons_of_mem (a, m) hp))
      exact crt_two_unique hg h1 h2

end ArithmeticCombinatorics
