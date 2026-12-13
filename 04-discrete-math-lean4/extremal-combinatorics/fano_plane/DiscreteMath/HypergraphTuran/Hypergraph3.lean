-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.HypergraphTuran

/-!
# Core 3-Uniform Hypergraphs and Finite Summation Machinery

Zero-Mathlib, choice-free foundation for extremal 3-uniform hypergraph theory:
* Finite `Nat` and `Int` sums over `Fin n` with Fubini, vertex-deletion splitting,
  and bijection invariance.
* Exact binomial coefficients `choose2`, `choose3` and cleared-denominator identities.
* 3-uniform hypergraphs `Hypergraph3 n` with `edgeCount`, `orderedEdgeCount = 6 * edgeCount`,
  induced subhypergraphs, and forbidden-subhypergraph predicates for the Fano plane `F_7`,
  `K_4^{3-}`, and `K_4^3`.
-/

/-- Finite sum of a `Nat`-valued function over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

/-- Finite sum of an `Int`-valued function over `Fin n`. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFin_zero (f : Fin 0 → Nat) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.succ_mul]

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.add_mul]

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    rw [sumFin_const, Nat.mul_zero]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem sumFin_ite_eq {n : Nat} (a : Fin n) (f : Fin n → Nat) :
    sumFin n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [sumFin]
    by_cases ha : a.val < n
    · have hne : Fin.last n ≠ a := by
        intro heq
        have : n = a.val := congrArg Fin.val heq
        omega
      simp only [hne, ↓reduceIte, Nat.add_zero]
      let a' : Fin n := ⟨a.val, ha⟩
      have hcast : ∀ i : Fin n, (i.castSucc = a) ↔ (i = a') := by
        intro i
        constructor
        · intro h
          have hv : i.val = a.val := congrArg Fin.val h
          exact Fin.ext hv
        · intro h
          have hv : i.val = a.val := congrArg Fin.val h
          exact Fin.ext hv
      have hcongr : sumFin n (fun i => if i.castSucc = a then f i.castSucc else 0) =
          sumFin n (fun i => if i = a' then f i.castSucc else 0) := by
        apply sumFin_congr
        intro i
        by_cases hi : i = a'
        · have h1 := (hcast i).2 hi
          simp only [h1, ↓reduceIte]
          simp only [hi, ↓reduceIte]
        · have h1 := mt (hcast i).1 hi
          simp only [h1, ↓reduceIte]
          simp only [hi, ↓reduceIte]
      rw [hcongr, ih a' (fun i => f i.castSucc)]
      have heq : a'.castSucc = a := Fin.ext rfl
      rw [heq]
    · have ha_last : a = Fin.last n := by
        apply Fin.ext
        change a.val = n
        omega
      subst ha_last
      simp only [↓reduceIte]
      have hzero : sumFin n (fun i => if i.castSucc = Fin.last n then f i.castSucc else 0) = 0 := by
        have hcongr : sumFin n (fun i => if i.castSucc = Fin.last n then f i.castSucc else 0) =
            sumFin n (fun _ => 0) := by
          apply sumFin_congr
          intro i
          have hne : i.castSucc ≠ Fin.last n := by
            intro h
            have : i.val = n := congrArg Fin.val h
            omega
          simp only [hne, ↓reduceIte]
        rw [hcongr, sumFin_const, Nat.mul_zero]
      rw [hzero, Nat.zero_add]

/-- Order-preserving injection `Fin n → Fin (n + 1)` skipping vertex `v`. -/
def skipFin {n : Nat} (v : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < v.val then
    ⟨i.val, Nat.lt_trans h v.isLt⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipFin_ne {n : Nat} (v : Fin (n + 1)) (i : Fin n) : skipFin v i ≠ v := by
  unfold skipFin
  split
  · rename_i h
    intro heq
    have hv : i.val = v.val := congrArg Fin.val heq
    omega
  · rename_i h
    intro heq
    have hv : i.val + 1 = v.val := congrArg Fin.val heq
    omega

theorem skipFin_injective {n : Nat} (v : Fin (n + 1)) : Function.Injective (skipFin v) := by
  intro i j hij
  unfold skipFin at hij
  split at hij <;> split at hij
  · have hv : i.val = j.val := congrArg (fun x : Fin (n + 1) => x.val) hij
    exact Fin.ext hv
  · have hv : i.val = j.val + 1 := congrArg Fin.val hij; omega
  · have hv : i.val + 1 = j.val := congrArg Fin.val hij; omega
  · have hv : i.val + 1 = j.val + 1 := congrArg Fin.val hij; exact Fin.ext (by omega)

/-- Partial inverse of `skipFin v` for any `x ≠ v`. -/
def unskipFin {n : Nat} (v x : Fin (n + 1)) (hx : x ≠ v) : Fin n :=
  if h : x.val < v.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ v.val := fun heq => hx (Fin.ext heq)
      omega⟩

theorem skipFin_unskipFin {n : Nat} (v x : Fin (n + 1)) (hx : x ≠ v) :
    skipFin v (unskipFin v x hx) = x := by
  unfold skipFin unskipFin
  have hne : x.val ≠ v.val := fun heq => hx (Fin.ext heq)
  by_cases h : x.val < v.val
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have hge : ¬ (x.val - 1 < v.val) := by omega
    simp only [hge, ↓reduceDIte]
    apply Fin.ext
    show x.val - 1 + 1 = x.val
    omega

theorem unskipFin_skipFin {n : Nat} (v : Fin (n + 1)) (i : Fin n) :
    unskipFin v (skipFin v i) (skipFin_ne v i) = i := by
  apply skipFin_injective v
  exact skipFin_unskipFin v (skipFin v i) (skipFin_ne v i)

theorem sumFin_split {n : Nat} (v : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    sumFin (n + 1) f = f v + sumFin n (fun i => f (skipFin v i)) := by
  induction n with
  | zero =>
    have hv : v = Fin.last 0 := Fin.ext (by omega)
    subst hv
    simp [sumFin]
  | succ n ih =>
    by_cases hv : v.val = n + 1
    · have hv_last : v = Fin.last (n + 1) := Fin.ext hv
      subst hv_last
      rw [sumFin_succ (n + 1) f]
      have hcongr : sumFin (n + 1) (fun i => f (skipFin (Fin.last (n + 1)) i)) =
          sumFin (n + 1) (fun i => f i.castSucc) := by
        apply sumFin_congr
        intro i
        have heq : skipFin (Fin.last (n + 1)) i = i.castSucc := by
          unfold skipFin
          simp
          rfl
        rw [heq]
      rw [hcongr, Nat.add_comm]
    · have hlt : v.val < n + 1 := by omega
      let v' : Fin (n + 1) := ⟨v.val, hlt⟩
      have hv_cast : v = v'.castSucc := Fin.ext rfl
      rw [sumFin_succ]
      rw [ih v' (fun i => f i.castSucc)]
      rw [sumFin_succ]
      have hlast : skipFin v (Fin.last n) = Fin.last (n + 1) := by
        unfold skipFin
        have hnot : ¬ ((Fin.last n).val < v.val) := by
          change ¬ (n < v.val)
          omega
        simp only [hnot, ↓reduceDIte]
        exact Fin.ext rfl
      have hcast_skip : ∀ i : Fin n, (skipFin v' i).castSucc = skipFin v i.castSucc := by
        intro i
        unfold skipFin
        by_cases hc : i.val < v.val
        · have hc' : i.val < v'.val := hc
          have hc2 : i.castSucc.val < v.val := hc
          simp only [hc', hc2, ↓reduceDIte]
          rfl
        · have hc' : ¬ (i.val < v'.val) := hc
          have hc2 : ¬ (i.castSucc.val < v.val) := hc
          simp only [hc', hc2, ↓reduceDIte]
          rfl
      have hcongr : sumFin n (fun i => f (skipFin v' i).castSucc) =
          sumFin n (fun i => f (skipFin v i.castSucc)) := by
        apply sumFin_congr
        intro i
        rw [hcast_skip i]
      rw [hcongr, hlast, ← hv_cast, Nat.add_assoc]

/-- Bijection invariance for `sumFin` (constructive, choice-free). -/
theorem sumFin_equiv {n : Nat} (e eInv : Fin n → Fin n)
    (hL : ∀ i, eInv (e i) = i) (hR : ∀ i, e (eInv i) = i) (f : Fin n → Nat) :
    sumFin n (fun i => f (e i)) = sumFin n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let v : Fin (n + 1) := eInv (Fin.last n)
    rw [sumFin_split v (fun i => f (e i))]
    rw [sumFin_succ]
    have hv_eq : e v = Fin.last n := hR (Fin.last n)
    rw [hv_eq, Nat.add_comm]
    congr 1
    let g : Fin n → Fin n := fun i =>
      unskipFin (Fin.last n) (e (skipFin v i)) (by
        intro heq
        have h1 : eInv (e (skipFin v i)) = eInv (Fin.last n) := congrArg eInv heq
        rw [hL] at h1
        exact skipFin_ne v i h1)
    let gInv : Fin n → Fin n := fun j =>
      unskipFin v (eInv j.castSucc) (by
        intro heq
        have h1 : e (eInv j.castSucc) = e v := congrArg e heq
        rw [hR, hv_eq] at h1
        have : j.val = n := congrArg Fin.val h1
        omega)
    have hg_cast : ∀ i : Fin n, (g i).castSucc = e (skipFin v i) := by
      intro i
      have hs := skipFin_unskipFin (Fin.last n) (e (skipFin v i)) (by
        intro heq
        have h1 : eInv (e (skipFin v i)) = eInv (Fin.last n) := congrArg eInv heq
        rw [hL] at h1
        exact skipFin_ne v i h1)
      have hskip_last : ∀ k : Fin n, skipFin (Fin.last n) k = k.castSucc := by
        intro k
        unfold skipFin
        simp [k.isLt]
        rfl
      rw [← hskip_last (g i)]
      exact hs
    have hgL : ∀ i : Fin n, gInv (g i) = i := by
      intro i
      apply skipFin_injective v
      have h1 := skipFin_unskipFin v (eInv (g i).castSucc) (by
        intro heq
        have h2 : e (eInv (g i).castSucc) = e v := congrArg e heq
        rw [hR, hv_eq] at h2
        have : (g i).val = n := congrArg Fin.val h2
        omega)
      change skipFin v (gInv (g i)) = skipFin v i
      rw [h1, hg_cast i, hL]
    have hgR : ∀ j : Fin n, g (gInv j) = j := by
      intro j
      apply Fin.ext
      have h1 : (g (gInv j)).castSucc = e (skipFin v (gInv j)) := hg_cast (gInv j)
      have h2 : skipFin v (gInv j) = eInv j.castSucc :=
        skipFin_unskipFin v (eInv j.castSucc) (by
          intro heq
          have h3 : e (eInv j.castSucc) = e v := congrArg e heq
          rw [hR, hv_eq] at h3
          have : j.val = n := congrArg Fin.val h3
          omega)
      rw [h2, hR] at h1
      have hv : (g (gInv j)).val = j.val := congrArg (fun x : Fin (n + 1) => x.val) h1
      exact hv
    have hcongr : sumFin n (fun i => f (e (skipFin v i))) =
        sumFin n (fun i => f (g i).castSucc) := by
      apply sumFin_congr
      intro i
      rw [hg_cast i]
    rw [hcongr]
    exact ih g gInv hgL hgR (fun j => f j.castSucc)

/-! ### Integer Finite Sums -/

theorem sumFinInt_zero (f : Fin 0 → Int) : sumFinInt 0 f = 0 := rfl

theorem sumFinInt_succ (n : Nat) (f : Fin (n + 1) → Int) :
    sumFinInt (n + 1) f = sumFinInt n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFinInt_sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun i => f i - g i) = sumFinInt n f - sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFinInt_const (n : Nat) (c : Int) : sumFinInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt, ih]
    have hnat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul]

theorem sumFinInt_le_sumFinInt {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFinInt n f ≤ sumFinInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFinInt]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem sumFinInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun i => c * f i) = c * sumFinInt n f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt, ih, Int.mul_add]

theorem sumFinInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFinInt n (fun i => f i * c) = sumFinInt n f * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt, ih, Int.add_mul]

theorem sumFinInt_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFinInt m (fun i => sumFinInt n (fun j => f i j)) =
    sumFinInt n (fun j => sumFinInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinInt]
    rw [sumFinInt_const, Int.mul_zero]
  | succ m ih =>
    simp only [sumFinInt]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFinInt_add]

theorem sumFinInt_ofNat {n : Nat} (f : Fin n → Nat) :
    sumFinInt n (fun i => (f i : Int)) = (sumFin n f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt, sumFin, ih]
    omega

theorem sumFinInt_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinInt n f := by
  have h0 : sumFinInt n (fun _ => (0 : Int)) = 0 := by rw [sumFinInt_const, Int.mul_zero]
  rw [← h0]
  exact sumFinInt_le_sumFinInt h

theorem sumFinInt_split {n : Nat} (v : Fin (n + 1)) (f : Fin (n + 1) → Int) :
    sumFinInt (n + 1) f = f v + sumFinInt n (fun i => f (skipFin v i)) := by
  induction n with
  | zero =>
    have hv : v = Fin.last 0 := Fin.ext (by omega)
    subst hv
    simp [sumFinInt]
  | succ n ih =>
    by_cases hv : v.val = n + 1
    · have hv_last : v = Fin.last (n + 1) := Fin.ext hv
      subst hv_last
      rw [sumFinInt_succ (n + 1) f]
      have hcongr : sumFinInt (n + 1) (fun i => f (skipFin (Fin.last (n + 1)) i)) =
          sumFinInt (n + 1) (fun i => f i.castSucc) := by
        apply sumFinInt_congr
        intro i
        have heq : skipFin (Fin.last (n + 1)) i = i.castSucc := by
          unfold skipFin; simp; rfl
        rw [heq]
      rw [hcongr, Int.add_comm]
    · have hlt : v.val < n + 1 := by omega
      let v' : Fin (n + 1) := ⟨v.val, hlt⟩
      have hv_cast : v = v'.castSucc := Fin.ext rfl
      rw [sumFinInt_succ, ih v' (fun i => f i.castSucc), sumFinInt_succ]
      have hlast : skipFin v (Fin.last n) = Fin.last (n + 1) := by
        unfold skipFin
        have hnot : ¬ ((Fin.last n).val < v.val) := by change ¬ (n < v.val); omega
        simp only [hnot, ↓reduceDIte]
        exact Fin.ext rfl
      have hcast_skip : ∀ i : Fin n, (skipFin v' i).castSucc = skipFin v i.castSucc := by
        intro i
        unfold skipFin
        by_cases hc : i.val < v.val
        · have hc' : i.val < v'.val := hc
          have hc2 : i.castSucc.val < v.val := hc
          simp only [hc', hc2, ↓reduceDIte]
          rfl
        · have hc' : ¬ (i.val < v'.val) := hc
          have hc2 : ¬ (i.castSucc.val < v.val) := hc
          simp only [hc', hc2, ↓reduceDIte]
          rfl
      have hcongr : sumFinInt n (fun i => f (skipFin v' i).castSucc) =
          sumFinInt n (fun i => f (skipFin v i.castSucc)) := by
        apply sumFinInt_congr
        intro i
        rw [hcast_skip i]
      rw [hcongr, hlast, ← hv_cast, Int.add_assoc]

theorem sumFinInt_equiv {n : Nat} (e eInv : Fin n → Fin n)
    (hL : ∀ i, eInv (e i) = i) (hR : ∀ i, e (eInv i) = i) (f : Fin n → Int) :
    sumFinInt n (fun i => f (e i)) = sumFinInt n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let v : Fin (n + 1) := eInv (Fin.last n)
    rw [sumFinInt_split v (fun i => f (e i)), sumFinInt_succ]
    have hv_eq : e v = Fin.last n := hR (Fin.last n)
    rw [hv_eq, Int.add_comm]
    congr 1
    let g : Fin n → Fin n := fun i =>
      unskipFin (Fin.last n) (e (skipFin v i)) (by
        intro heq
        have h1 : eInv (e (skipFin v i)) = eInv (Fin.last n) := congrArg eInv heq
        rw [hL] at h1
        exact skipFin_ne v i h1)
    let gInv : Fin n → Fin n := fun j =>
      unskipFin v (eInv j.castSucc) (by
        intro heq
        have h1 : e (eInv j.castSucc) = e v := congrArg e heq
        rw [hR, hv_eq] at h1
        have : j.val = n := congrArg Fin.val h1
        omega)
    have hg_cast : ∀ i : Fin n, (g i).castSucc = e (skipFin v i) := by
      intro i
      have hs := skipFin_unskipFin (Fin.last n) (e (skipFin v i)) (by
        intro heq
        have h1 : eInv (e (skipFin v i)) = eInv (Fin.last n) := congrArg eInv heq
        rw [hL] at h1
        exact skipFin_ne v i h1)
      have hskip_last : ∀ k : Fin n, skipFin (Fin.last n) k = k.castSucc := by
        intro k; unfold skipFin; simp [k.isLt]; rfl
      rw [← hskip_last (g i)]
      exact hs
    have hgL : ∀ i : Fin n, gInv (g i) = i := by
      intro i
      apply skipFin_injective v
      have h1 := skipFin_unskipFin v (eInv (g i).castSucc) (by
        intro heq
        have h2 : e (eInv (g i).castSucc) = e v := congrArg e heq
        rw [hR, hv_eq] at h2
        have : (g i).val = n := congrArg Fin.val h2
        omega)
      change skipFin v (gInv (g i)) = skipFin v i
      rw [h1, hg_cast i, hL]
    have hgR : ∀ j : Fin n, g (gInv j) = j := by
      intro j
      apply Fin.ext
      have h1 : (g (gInv j)).castSucc = e (skipFin v (gInv j)) := hg_cast (gInv j)
      have h2 : skipFin v (gInv j) = eInv j.castSucc :=
        skipFin_unskipFin v (eInv j.castSucc) (by
          intro heq
          have h3 : e (eInv j.castSucc) = e v := congrArg e heq
          rw [hR, hv_eq] at h3
          have : j.val = n := congrArg Fin.val h3
          omega)
      rw [h2, hR] at h1
      have hv : (g (gInv j)).val = j.val := congrArg (fun x : Fin (n + 1) => x.val) h1
      exact hv
    have hcongr : sumFinInt n (fun i => f (e (skipFin v i))) =
        sumFinInt n (fun i => f (g i).castSucc) := by
      apply sumFinInt_congr; intro i; rw [hg_cast i]
    rw [hcongr]
    exact ih g gInv hgL hgR (fun j => f j.castSucc)

/-- Key algebraic identity for flag-algebra Cauchy–Schwarz lifting:
    `0 ≤ (∑_i f i)^2 = ∑_{i, j} f i * f j`. -/
theorem sumFinInt_sq_eq_double_sum {n : Nat} (f : Fin n → Int) :
    (sumFinInt n f) * (sumFinInt n f) =
    sumFinInt n (fun i => sumFinInt n (fun j => f i * f j)) := by
  have h1 : sumFinInt n (fun i => sumFinInt n (fun j => f i * f j)) =
      sumFinInt n (fun i => f i * sumFinInt n f) := by
    apply sumFinInt_congr
    intro i
    exact sumFinInt_mul_left (f i) f
  rw [h1, sumFinInt_mul_right]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat k => exact Int.natCast_nonneg (k * k)
  | negSucc k =>
    have : Int.negSucc k * Int.negSucc k = ((k + 1) * (k + 1) : Nat) := rfl
    rw [this]
    exact Int.natCast_nonneg _

theorem sumFinInt_double_prod_nonneg {n : Nat} (f : Fin n → Int) :
    0 ≤ sumFinInt n (fun i => sumFinInt n (fun j => f i * f j)) := by
  rw [← sumFinInt_sq_eq_double_sum]
  exact int_sq_nonneg _

/-! ### Exact Binomial Coefficients -/

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

def choose3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

theorem two_mul_choose2 (n : Nat) : 2 * choose2 n = n * (n - 1) := by
  unfold choose2
  have hmod : n * (n - 1) % 2 = 0 := by
    induction n with
    | zero => rfl
    | succ k ih =>
      cases k with
      | zero => rfl
      | succ r =>
        have hstep : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by
          calc
            (r + 2) * (r + 1) = (r + 1) * (r + 1) + 1 * (r + 1) := Nat.add_mul (r + 1) 1 (r + 1)
            _ = (r + 1) * r + (r + 1) * 1 + 1 * (r + 1) := by rw [Nat.mul_add]
            _ = (r + 1) * r + 2 * (r + 1) := by omega
        have h1 : r + 1 + 1 - 1 = r + 1 := by omega
        have h2 : r + 1 - 1 = r := by omega
        rw [h1]
        rw [h2] at ih
        rw [show r + 1 + 1 = r + 2 from rfl, hstep, Nat.add_mul_mod_self_left]
        exact ih
  omega

theorem six_mul_choose3 (n : Nat) : 6 * choose3 n = n * (n - 1) * (n - 2) := by
  unfold choose3
  have hmod : n * (n - 1) * (n - 2) % 6 = 0 := by
    induction n with
    | zero => rfl
    | succ k ih =>
      match k with
      | 0 => rfl
      | 1 => rfl
      | r + 2 =>
        have h2 := two_mul_choose2 (r + 2)
        have h2' : (r + 2) * (r + 1) = 2 * choose2 (r + 2) := by
          have : r + 2 - 1 = r + 1 := by omega
          rw [this] at h2; exact h2.symm
        have hstep : (r + 3) * (r + 2) * (r + 1) =
            (r + 2) * (r + 1) * r + 6 * choose2 (r + 2) := by
          have ha : (r + 3) * (r + 2) = r * (r + 2) + 3 * (r + 2) := by
            rw [Nat.add_mul]
          rw [ha, Nat.add_mul, Nat.mul_assoc 3 (r + 2) (r + 1)]
          have hb : 3 * ((r + 2) * (r + 1)) = 6 * choose2 (r + 2) := by rw [h2']; omega
          rw [hb]
          congr 1
          rw [Nat.mul_comm r (r + 2), Nat.mul_assoc (r + 2) r (r + 1),
              Nat.mul_comm r (r + 1), ← Nat.mul_assoc]
        have hsub1 : r + 2 + 1 - 1 = r + 2 := by omega
        have hsub2 : r + 2 + 1 - 2 = r + 1 := by omega
        have hsub3 : r + 2 - 1 = r + 1 := by omega
        have hsub4 : r + 2 - 2 = r := by omega
        rw [hsub1, hsub2, show r + 2 + 1 = r + 3 from rfl, hstep, Nat.add_mul_mod_self_left]
        rw [hsub3, hsub4] at ih
        exact ih
  omega

theorem choose2_succ (n : Nat) : choose2 (n + 1) = choose2 n + n := by
  have h1 := two_mul_choose2 (n + 1)
  have h2 := two_mul_choose2 n
  cases n with
  | zero => decide
  | succ k =>
    have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
    have hsub2 : k + 1 - 1 = k := by omega
    rw [hsub1] at h1
    rw [hsub2] at h2
    have hmul : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      have ha : (k + 1 + 1) * (k + 1) = k * (k + 1) + 2 * (k + 1) := by
        rw [show k + 1 + 1 = k + 2 from rfl, Nat.add_mul]
      rw [ha, Nat.mul_comm k (k + 1)]
    omega

theorem choose3_succ (n : Nat) : choose3 (n + 1) = choose3 n + choose2 n := by
  have h1 := six_mul_choose3 (n + 1)
  have h2 := six_mul_choose3 n
  have h3 := two_mul_choose2 n
  match n with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have hsub1 : k + 2 + 1 - 1 = k + 2 := by omega
    have hsub2 : k + 2 + 1 - 2 = k + 1 := by omega
    have hsub3 : k + 2 - 1 = k + 1 := by omega
    have hsub4 : k + 2 - 2 = k := by omega
    rw [hsub1, hsub2] at h1
    rw [hsub3, hsub4] at h2
    rw [hsub3] at h3
    have hmul : (k + 2 + 1) * (k + 2) * (k + 1) =
        (k + 2) * (k + 1) * k + 3 * ((k + 2) * (k + 1)) := by
      have ha : (k + 2 + 1) * (k + 2) = k * (k + 2) + 3 * (k + 2) := by
        rw [show k + 2 + 1 = k + 3 from rfl, Nat.add_mul]
      rw [ha, Nat.add_mul, Nat.mul_assoc 3 (k + 2) (k + 1)]
      congr 1
      rw [Nat.mul_comm k (k + 2), Nat.mul_assoc (k + 2) k (k + 1),
          Nat.mul_comm k (k + 1), ← Nat.mul_assoc]
    omega

theorem choose3_add4 (m : Nat) :
    choose3 (m + 4) = choose3 m + 4 * choose2 m + 6 * m + 4 := by
  rw [choose3_succ (m + 3), choose3_succ (m + 2), choose3_succ (m + 1), choose3_succ m]
  rw [choose2_succ (m + 2), choose2_succ (m + 1), choose2_succ m]
  omega

/-! ### 3-Uniform Hypergraphs -/

/-- A 3-uniform hypergraph on vertex set `Fin n`, represented by a symmetric,
    irreflexive Boolean incidence predicate on triples. -/
structure Hypergraph3 (n : Nat) where
  edge : Fin n → Fin n → Fin n → Bool
  sym12 : ∀ a b c, edge a b c = edge b a c
  sym23 : ∀ a b c, edge a b c = edge a c b
  irrefl12 : ∀ a b, edge a a b = false

namespace Hypergraph3

theorem sym13 {n : Nat} (H : Hypergraph3 n) (a b c : Fin n) :
    H.edge a b c = H.edge c b a := by
  rw [H.sym12 a b c, H.sym23 b a c, H.sym12 b c a]

theorem sym_cyc {n : Nat} (H : Hypergraph3 n) (a b c : Fin n) :
    H.edge a b c = H.edge b c a := by
  rw [H.sym12 a b c, H.sym23 b a c]

theorem irrefl23 {n : Nat} (H : Hypergraph3 n) (a b : Fin n) :
    H.edge a b b = false := by
  rw [H.sym13, H.irrefl12]

theorem irrefl13 {n : Nat} (H : Hypergraph3 n) (a b : Fin n) :
    H.edge a b a = false := by
  rw [H.sym23, H.irrefl12]

theorem edge_false_of_not_distinct {n : Nat} (H : Hypergraph3 n) {a b c : Fin n}
    (h : a = b ∨ a = c ∨ b = c) : H.edge a b c = false := by
  rcases h with rfl | rfl | rfl
  · exact H.irrefl12 a c
  · exact H.irrefl13 a b
  · exact H.irrefl23 a b

/-- Pullback of a 3-uniform hypergraph along any vertex map `f : Fin m → Fin n`. -/
def pull {m n : Nat} (H : Hypergraph3 n) (f : Fin m → Fin n) : Hypergraph3 m where
  edge a b c := H.edge (f a) (f b) (f c)
  sym12 a b c := H.sym12 (f a) (f b) (f c)
  sym23 a b c := H.sym23 (f a) (f b) (f c)
  irrefl12 a b := H.irrefl12 (f a) (f b)

/-- Induced subhypergraph obtained by deleting vertex `v : Fin (n + 1)`. -/
def deleteVertex {n : Nat} (H : Hypergraph3 (n + 1)) (v : Fin (n + 1)) : Hypergraph3 n :=
  H.pull (skipFin v)

/-- Number of unordered hyperedges `{i, j, k}` (`i < j < k`). -/
def edgeCount {n : Nat} (H : Hypergraph3 n) : Nat :=
  sumFin n fun i => sumFin n fun j => sumFin n fun k =>
    if i.val < j.val && j.val < k.val && H.edge i j k then 1 else 0

/-- Number of ordered hyperedge triples `(i, j, k)`. -/
def orderedEdgeCount {n : Nat} (H : Hypergraph3 n) : Nat :=
  sumFin n fun i => sumFin n fun j => sumFin n fun k =>
    if H.edge i j k then 1 else 0

/-- Constructive 6-way strict trichotomy for three pairwise distinct naturals (zero axioms). -/
theorem nat_triple_order {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a < b ∧ b < c) ∨ (b < a ∧ a < c) ∨ (c < b ∧ b < a) ∨
    (a < c ∧ c < b) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
  rcases Nat.lt_or_gt_of_ne hbc with h3 | h3
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3⟩)))
  · exfalso; exact Nat.lt_asymm (Nat.lt_trans h1 h3) h2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exfalso; exact Nat.lt_asymm (Nat.lt_trans h3 h1) h2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h2⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨h3, h1⟩))

/-- Helper: every ordered triple of distinct vertices has a unique strict ordering
    among the 6 permutations of its 3 coordinates. -/
theorem orderedEdgeCount_eq_six_mul_edgeCount {n : Nat} (H : Hypergraph3 n) :
    H.orderedEdgeCount = 6 * H.edgeCount := by
  let S (p : Fin n → Fin n → Fin n → Bool) : Nat :=
    sumFin n fun i => sumFin n fun j => sumFin n fun k =>
      if p i j k && H.edge i j k then 1 else 0
  have h12 : S (fun i j k => decide (j.val < i.val) && decide (i.val < k.val)) = H.edgeCount := by
    unfold S edgeCount
    rw [sumFin_swap]
    apply sumFin_congr; intro i
    apply sumFin_congr; intro j
    apply sumFin_congr; intro k
    rw [H.sym12 j i k]
  have h13 : S (fun i j k => decide (k.val < j.val) && decide (j.val < i.val)) = H.edgeCount := by
    unfold S edgeCount
    rw [sumFin_swap]
    rw [sumFin_congr (fun j => sumFin_swap (fun i k =>
      if (decide (k.val < j.val) && decide (j.val < i.val) && H.edge i j k) = true then 1 else 0))]
    rw [sumFin_swap]
    apply sumFin_congr; intro i
    apply sumFin_congr; intro j
    apply sumFin_congr; intro k
    rw [H.sym13 k j i]
  have h23 : S (fun i j k => decide (i.val < k.val) && decide (k.val < j.val)) = H.edgeCount := by
    unfold S edgeCount
    apply sumFin_congr; intro i
    rw [sumFin_swap]
    apply sumFin_congr; intro j
    apply sumFin_congr; intro k
    rw [H.sym23 i k j]
  have hc1 : S (fun i j k => decide (j.val < k.val) && decide (k.val < i.val)) = H.edgeCount := by
    unfold S edgeCount
    rw [sumFin_swap]
    rw [sumFin_congr (fun j => sumFin_swap (fun i k =>
      if (decide (j.val < k.val) && decide (k.val < i.val) && H.edge i j k) = true then 1 else 0))]
    apply sumFin_congr; intro i
    apply sumFin_congr; intro j
    apply sumFin_congr; intro k
    rw [H.sym_cyc k i j]
  have hc2 : S (fun i j k => decide (k.val < i.val) && decide (i.val < j.val)) = H.edgeCount := by
    unfold S edgeCount
    rw [sumFin_congr (fun i => sumFin_swap (fun j k =>
      if (decide (k.val < i.val) && decide (i.val < j.val) && H.edge i j k) = true then 1 else 0))]
    rw [sumFin_swap]
    apply sumFin_congr; intro i
    apply sumFin_congr; intro j
    apply sumFin_congr; intro k
    rw [H.sym_cyc j k i, H.sym_cyc k i j]
  have hsplit : H.orderedEdgeCount =
      H.edgeCount +
      S (fun i j k => decide (j.val < i.val) && decide (i.val < k.val)) +
      S (fun i j k => decide (k.val < j.val) && decide (j.val < i.val)) +
      S (fun i j k => decide (i.val < k.val) && decide (k.val < j.val)) +
      S (fun i j k => decide (j.val < k.val) && decide (k.val < i.val)) +
      S (fun i j k => decide (k.val < i.val) && decide (i.val < j.val)) := by
    unfold orderedEdgeCount edgeCount S
    simp only [← sumFin_add]
    apply sumFin_congr; intro i
    apply sumFin_congr; intro j
    apply sumFin_congr; intro k
    by_cases he : H.edge i j k = true
    · have hij : i.val ≠ j.val := fun h => by
        have hij' : i = j := Fin.ext h
        rw [hij', H.irrefl12] at he; contradiction
      have hik : i.val ≠ k.val := fun h => by
        have hik' : i = k := Fin.ext h
        rw [hik', H.irrefl13] at he; contradiction
      have hjk : j.val ≠ k.val := fun h => by
        have hjk' : j = k := Fin.ext h
        rw [hjk', H.irrefl23] at he; contradiction
      simp only [he, Bool.and_true]
      have hord := nat_triple_order hij hik hjk
      rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have a1 : ¬(j.val < i.val) := by omega
        have a2 : ¬(k.val < j.val) := by omega
        have a3 : ¬(k.val < i.val) := by omega
        simp [h1, h2, a1, a2, a3]
      · have a1 : ¬(i.val < j.val) := by omega
        have a2 : ¬(k.val < i.val) := by omega
        have a3 : ¬(k.val < j.val) := by omega
        simp [h1, h2, a1, a2, a3]
      · have a1 : ¬(i.val < j.val) := by omega
        have a2 : ¬(j.val < k.val) := by omega
        have a3 : ¬(i.val < k.val) := by omega
        simp [h1, h2, a1, a2, a3]
      · have a1 : ¬(j.val < k.val) := by omega
        have a2 : ¬(j.val < i.val) := by omega
        have a3 : ¬(k.val < i.val) := by omega
        simp [h1, h2, a1, a2, a3]
      · have a1 : ¬(i.val < k.val) := by omega
        have a2 : ¬(i.val < j.val) := by omega
        have a3 : ¬(k.val < j.val) := by omega
        simp [h1, h2, a1, a2, a3]
      · have a1 : ¬(i.val < k.val) := by omega
        have a2 : ¬(j.val < k.val) := by omega
        have a3 : ¬(j.val < i.val) := by omega
        simp [h1, h2, a1, a2, a3]
    · have hf : H.edge i j k = false := by cases h : H.edge i j k <;> simp_all
      simp [hf]
  rw [hsplit, h12, h13, h23, hc1, hc2]
  omega

/-- Trivial upper bound `edgeCount H ≤ choose3 n`. -/
theorem edgeCount_le_choose3 {n : Nat} (H : Hypergraph3 n) : H.edgeCount ≤ choose3 n := by
  have h1 : H.orderedEdgeCount ≤ n * (n - 1) * (n - 2) := by
    unfold orderedEdgeCount
    have hinner : ∀ i : Fin n,
        (sumFin n fun j => sumFin n fun k => if H.edge i j k then 1 else 0) ≤
        (n - 1) * (n - 2) := by
      intro i
      cases n with
      | zero => exact Fin.elim0 i
      | succ m =>
        rw [sumFin_split i]
        have hi0 : (sumFin (m + 1) fun k => if H.edge i i k then 1 else 0) = 0 := by
          have hc : (sumFin (m + 1) fun k => if H.edge i i k then 1 else 0) =
              sumFin (m + 1) (fun _ => 0) := by
            apply sumFin_congr; intro k; simp [H.irrefl12]
          rw [hc, sumFin_const, Nat.mul_zero]
        rw [hi0, Nat.zero_add]
        have hstep : ∀ j : Fin m,
            (sumFin (m + 1) fun k => if H.edge i (skipFin i j) k then 1 else 0) ≤ m - 1 := by
          intro j
          rw [sumFin_split i]
          simp only [H.irrefl13, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          cases m with
          | zero => exact Fin.elim0 j
          | succ r =>
            rw [sumFin_split j]
            simp only [H.irrefl23, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hle : (sumFin r fun k => if H.edge i (skipFin i j) (skipFin i (skipFin j k)) then 1 else 0) ≤
                sumFin r (fun _ => 1) := by
              apply sumFin_le_sumFin; intro k; split <;> omega
            rw [sumFin_const, Nat.mul_one] at hle
            simpa using hle
        have hsum := sumFin_le_sumFin hstep
        rw [sumFin_const] at hsum
        simpa using hsum
    have hall := sumFin_le_sumFin hinner
    rw [sumFin_const] at hall
    simpa [Nat.mul_assoc] using hall
  have h6 := H.orderedEdgeCount_eq_six_mul_edgeCount
  have hc := six_mul_choose3 n
  omega

/-- Ordered vertex-deletion decomposition:
    `orderedEdgeCount H = orderedEdgeCount (deleteVertex H v) + 3 * orderedLinkCount`. -/
theorem orderedEdgeCount_deleteVertex {n : Nat} (H : Hypergraph3 (n + 1)) (v : Fin (n + 1)) :
    H.orderedEdgeCount =
      (H.deleteVertex v).orderedEdgeCount +
      3 * (sumFin n fun i => sumFin n fun j =>
        if H.edge v (skipFin v i) (skipFin v j) then 1 else 0) := by
  unfold orderedEdgeCount deleteVertex pull
  dsimp only
  rw [sumFin_split v]
  have hfirst :
      (sumFin (n + 1) fun j => sumFin (n + 1) fun k => if H.edge v j k then 1 else 0) =
      sumFin n (fun i => sumFin n fun j => if H.edge v (skipFin v i) (skipFin v j) then 1 else 0) := by
    rw [sumFin_split v]
    have h0 : (sumFin (n + 1) fun k => if H.edge v v k then 1 else 0) = 0 := by
      have hc : (sumFin (n + 1) fun k => if H.edge v v k then 1 else 0) = sumFin (n + 1) (fun _ => 0) := by
        apply sumFin_congr; intro k; simp [H.irrefl12]
      rw [hc, sumFin_const, Nat.mul_zero]
    rw [h0, Nat.zero_add]
    apply sumFin_congr; intro i
    rw [sumFin_split v]
    simp [H.irrefl13]
  have hrest :
      (sumFin n fun i => sumFin (n + 1) fun j => sumFin (n + 1) fun k =>
        if H.edge (skipFin v i) j k then 1 else 0) =
      (sumFin n fun i => sumFin n fun j => sumFin n fun k =>
        if H.edge (skipFin v i) (skipFin v j) (skipFin v k) then 1 else 0) +
      2 * (sumFin n fun i => sumFin n fun j =>
        if H.edge v (skipFin v i) (skipFin v j) then 1 else 0) := by
    have hinner : ∀ i : Fin n,
        (sumFin (n + 1) fun j => sumFin (n + 1) fun k =>
          if H.edge (skipFin v i) j k then 1 else 0) =
        (sumFin n fun j => sumFin n fun k =>
          if H.edge (skipFin v i) (skipFin v j) (skipFin v k) then 1 else 0) +
        (sumFin n fun j => if H.edge v (skipFin v i) (skipFin v j) then 1 else 0) +
        (sumFin n fun j => if H.edge v (skipFin v i) (skipFin v j) then 1 else 0) := by
      intro i
      rw [sumFin_split v]
      have hjv : (sumFin (n + 1) fun k => if H.edge (skipFin v i) v k then 1 else 0) =
          sumFin n (fun k => if H.edge v (skipFin v i) (skipFin v k) then 1 else 0) := by
        rw [sumFin_split v]
        simp only [H.irrefl23, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        apply sumFin_congr; intro k
        rw [H.sym12 (skipFin v i) v (skipFin v k)]
      have hjrest : (sumFin n fun j => sumFin (n + 1) fun k =>
            if H.edge (skipFin v i) (skipFin v j) k then 1 else 0) =
          (sumFin n fun j => if H.edge v (skipFin v i) (skipFin v j) then 1 else 0) +
          (sumFin n fun j => sumFin n fun k =>
            if H.edge (skipFin v i) (skipFin v j) (skipFin v k) then 1 else 0) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro j
        rw [sumFin_split v]
        rw [H.sym13 (skipFin v i) (skipFin v j) v, H.sym23 v (skipFin v j) (skipFin v i)]
      rw [hjv, hjrest]
      omega
    rw [sumFin_congr hinner]
    simp only [sumFin_add]
    omega
  rw [hfirst, hrest]
  omega

/-- Edge-count invariance under vertex bijection. -/
theorem edgeCount_equiv {n : Nat} (H : Hypergraph3 n) (e eInv : Fin n → Fin n)
    (hL : ∀ i, eInv (e i) = i) (hR : ∀ i, e (eInv i) = i) :
    (H.pull e).edgeCount = H.edgeCount := by
  have hord : (H.pull e).orderedEdgeCount = H.orderedEdgeCount := by
    unfold orderedEdgeCount pull
    dsimp only
    rw [sumFin_equiv e eInv hL hR (fun i => sumFin n fun j => sumFin n fun k => if H.edge i (e j) (e k) then 1 else 0)]
    apply sumFin_congr; intro i
    rw [sumFin_equiv e eInv hL hR (fun j => sumFin n fun k => if H.edge i j (e k) then 1 else 0)]
    apply sumFin_congr; intro j
    exact sumFin_equiv e eInv hL hR (fun k => if H.edge i j k then 1 else 0)
  have h1 := (H.pull e).orderedEdgeCount_eq_six_mul_edgeCount
  have h2 := H.orderedEdgeCount_eq_six_mul_edgeCount
  omega

/-! ### Forbidden Subhypergraphs -/

/-- A 3-uniform hypergraph `H` is `F_7`-free (Fano-plane-free) if there is no
    injective embedding of the 7-triple Steiner triple system `S(2, 3, 7)` into `H`. -/
def IsFanoFree {n : Nat} (H : Hypergraph3 n) : Prop :=
  ∀ (v0 v1 v2 v3 v4 v5 v6 : Fin n),
    v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v0 ≠ v4 → v0 ≠ v5 → v0 ≠ v6 →
    v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v1 ≠ v5 → v1 ≠ v6 →
    v2 ≠ v3 → v2 ≠ v4 → v2 ≠ v5 → v2 ≠ v6 →
    v3 ≠ v4 → v3 ≠ v5 → v3 ≠ v6 →
    v4 ≠ v5 → v4 ≠ v6 →
    v5 ≠ v6 →
    ¬ (H.edge v0 v1 v2 = true ∧
       H.edge v0 v3 v4 = true ∧
       H.edge v0 v5 v6 = true ∧
       H.edge v1 v3 v5 = true ∧
       H.edge v1 v4 v6 = true ∧
       H.edge v2 v3 v6 = true ∧
       H.edge v2 v4 v5 = true)

/-- `H` is `K_4^{3-}`-free if no 4 distinct vertices span 3 or more hyperedges. -/
def IsK4MinusFree {n : Nat} (H : Hypergraph3 n) : Prop :=
  ∀ (a b c d : Fin n),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ (H.edge a b c = true ∧ H.edge a b d = true ∧ H.edge a c d = true)

/-- `H` is `K_4^3`-free (tetrahedron-free) if no 4 distinct vertices span all 4 hyperedges. -/
def IsK4Free {n : Nat} (H : Hypergraph3 n) : Prop :=
  ∀ (a b c d : Fin n),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ (H.edge a b c = true ∧ H.edge a b d = true ∧ H.edge a c d = true ∧ H.edge b c d = true)

theorem IsFanoFree.pull {m n : Nat} {H : Hypergraph3 n} (hF : H.IsFanoFree)
    {f : Fin m → Fin n} (hf : Function.Injective f) : (H.pull f).IsFanoFree := by
  intro v0 v1 v2 v3 v4 v5 v6
    h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
  exact hF (f v0) (f v1) (f v2) (f v3) (f v4) (f v5) (f v6)
    (hf.ne h01) (hf.ne h02) (hf.ne h03) (hf.ne h04) (hf.ne h05) (hf.ne h06)
    (hf.ne h12) (hf.ne h13) (hf.ne h14) (hf.ne h15) (hf.ne h16)
    (hf.ne h23) (hf.ne h24) (hf.ne h25) (hf.ne h26)
    (hf.ne h34) (hf.ne h35) (hf.ne h36) (hf.ne h45) (hf.ne h46) (hf.ne h56)

theorem IsFanoFree.deleteVertex {n : Nat} {H : Hypergraph3 (n + 1)} (hF : H.IsFanoFree)
    (v : Fin (n + 1)) : (H.deleteVertex v).IsFanoFree :=
  hF.pull (skipFin_injective v)

theorem IsK4MinusFree.pull {m n : Nat} {H : Hypergraph3 n} (hF : H.IsK4MinusFree)
    {f : Fin m → Fin n} (hf : Function.Injective f) : (H.pull f).IsK4MinusFree := by
  intro a b c d hab hac had hbc hbd hcd
  exact hF (f a) (f b) (f c) (f d)
    (hf.ne hab) (hf.ne hac) (hf.ne had) (hf.ne hbc) (hf.ne hbd) (hf.ne hcd)

theorem IsK4Free.pull {m n : Nat} {H : Hypergraph3 n} (hF : H.IsK4Free)
    {f : Fin m → Fin n} (hf : Function.Injective f) : (H.pull f).IsK4Free := by
  intro a b c d hab hac had hbc hbd hcd
  exact hF (f a) (f b) (f c) (f d)
    (hf.ne hab) (hf.ne hac) (hf.ne had) (hf.ne hbc) (hf.ne hbd) (hf.ne hcd)

end Hypergraph3

end DiscreteMath.HypergraphTuran
