-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.Quantum.StabilizerSSA

def lsum (L : List Nat) (f : Nat → Nat) : Nat := (L.map f).sum

theorem lsum_nil (f : Nat → Nat) : lsum [] f = 0 := rfl

theorem lsum_cons (a : Nat) (L : List Nat) (f : Nat → Nat) : lsum (a :: L) f = f a + lsum L f := by
  simp [lsum]

theorem lsum_add (L : List Nat) (f g : Nat → Nat) : lsum L (fun x => f x + g x) = lsum L f + lsum L g := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [lsum_cons, lsum_cons, lsum_cons, ih]; omega

theorem lsum_ind (L : List Nat) (p : Nat → Bool) :
    lsum L (fun x => if p x = true then 1 else 0) = L.countP p := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [lsum_cons, ih, List.countP_cons]; omega

theorem lsum_zero (L : List Nat) : lsum L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [lsum_cons, ih]

theorem lsum_le (L : List Nat) (f g : Nat → Nat) (h : ∀ x, x ∈ L → f x ≤ g x) : lsum L f ≤ lsum L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    rw [lsum_cons, lsum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem lsum_congr (L : List Nat) (f g : Nat → Nat) (h : ∀ x, x ∈ L → f x = g x) : lsum L f = lsum L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [lsum_cons, lsum_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem lsum_ind_mul (L : List Nat) (p : Nat → Bool) (k : Nat) :
    lsum L (fun x => if p x = true then k else 0) = L.countP p * k := by
  induction L with
  | nil => simp [lsum]
  | cons a t ih =>
    rw [lsum_cons, ih, List.countP_cons]
    cases p a <;> simp [Nat.add_mul] <;> omega

theorem swap_count (L1 L2 : List Nat) (R : Nat → Nat → Bool) :
    lsum L1 (fun v => L2.countP (fun u => R u v)) = lsum L2 (fun u => L1.countP (fun v => R u v)) := by
  induction L1 with
  | nil =>
    simp only [lsum_nil, List.countP_nil]
    exact (lsum_zero L2).symm
  | cons a t ih =>
    rw [lsum_cons, ih]
    have e : lsum L2 (fun u => (a :: t).countP (fun v => R u v))
        = lsum L2 (fun u => t.countP (fun v => R u v) + (if R u a = true then 1 else 0)) :=
      lsum_congr _ _ _ (fun u _ => List.countP_cons)
    rw [e, lsum_add, lsum_ind]
    omega

theorem cp_zero (L : List Nat) (p : Nat → Bool) (h : ∀ x, p x = false) : L.countP p = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [List.countP_cons, ih, h a]; rfl

def cnt (m : Nat) (p : Nat → Bool) : Nat := (List.range (2 ^ m)).countP p

theorem xor_inj (a b k : Nat) (h : a ^^^ k = b ^^^ k) : a = b := by
  have := congrArg (· ^^^ k) h
  simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  exact this

theorem tb_high (m y i : Nat) (hy : y < 2 ^ m) (hi : m < i) : (2 ^ m + y).testBit i = false := by
  refine Nat.testBit_lt_two_pow ?_
  have h1 : 2 ^ m + y < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
  have h2 : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  omega

theorem tb_mid (m y : Nat) (hy : y < 2 ^ m) : (2 ^ m + y).testBit m = true := by
  rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hy]; rfl

theorem tb_low (m y i : Nat) (hi : i < m) : (2 ^ m + y).testBit i = y.testBit i :=
  Nat.testBit_two_pow_add_gt hi y

theorem tb_ge (m y i : Nat) (hy : y < 2 ^ m) (hi : m ≤ i) : y.testBit i = false := by
  refine Nat.testBit_lt_two_pow ?_
  have : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  omega

theorem xor_top_left (m x k : Nat) (hx : x < 2 ^ m) (hk : k < 2 ^ m) :
    (2 ^ m + x) ^^^ k = 2 ^ m + (x ^^^ k) := by
  have hxk : x ^^^ k < 2 ^ m := Nat.xor_lt_two_pow hx hk
  refine Nat.eq_of_testBit_eq (fun i => ?_)
  rw [Nat.testBit_xor]
  rcases Nat.lt_trichotomy i m with h | h | h
  · rw [tb_low m x i h, tb_low m (x ^^^ k) i h, Nat.testBit_xor]
  · subst h; rw [tb_mid i x hx, tb_mid i _ hxk, tb_ge i k i hk (Nat.le_refl i)]; rfl
  · rw [tb_high m x i hx h, tb_high m _ i hxk h, tb_ge m k i hk (Nat.le_of_lt h)]; rfl

theorem xor_top_right (m x k : Nat) (hx : x < 2 ^ m) (hk : k < 2 ^ m) :
    x ^^^ (2 ^ m + k) = 2 ^ m + (x ^^^ k) := by
  rw [Nat.xor_comm, xor_top_left m k x hk hx, Nat.xor_comm]

theorem xor_top_both (m x k : Nat) (hx : x < 2 ^ m) (hk : k < 2 ^ m) :
    (2 ^ m + x) ^^^ (2 ^ m + k) = x ^^^ k := by
  have hxk : x ^^^ k < 2 ^ m := Nat.xor_lt_two_pow hx hk
  refine Nat.eq_of_testBit_eq (fun i => ?_)
  rw [Nat.testBit_xor]
  rcases Nat.lt_trichotomy i m with h | h | h
  · rw [tb_low m x i h, tb_low m k i h, Nat.testBit_xor]
  · subst h; rw [tb_mid i x hx, tb_mid i k hk, tb_ge i _ i hxk (Nat.le_refl i)]; rfl
  · rw [tb_high m x i hx h, tb_high m k i hk h, tb_ge m _ i hxk (Nat.le_of_lt h)]; rfl

theorem range_split (m : Nat) :
    List.range (2 ^ (m + 1)) = List.range (2 ^ m) ++ (List.range (2 ^ m)).map (fun x => 2 ^ m + x) := by
  rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [Nat.pow_succ]; omega, List.range_add]

theorem translate_invariant (m k : Nat) (hk : k < 2 ^ m) (p : Nat → Bool) :
    (List.range (2 ^ m)).countP (fun v => p (v ^^^ k)) = cnt m p := by
  induction m generalizing k p with
  | zero =>
    have : k = 0 := by simp at hk; omega
    subst this
    simp [cnt]
  | succ m ih =>
    simp only [cnt]
    rw [range_split, List.countP_append, List.countP_append, List.countP_map, List.countP_map]
    rcases Nat.lt_or_ge k (2 ^ m) with hlt | hge
    · have h1 := ih k hlt p
      have h2 := ih k hlt (fun w => p (2 ^ m + w))
      simp only [cnt] at h1 h2
      have e : (List.range (2 ^ m)).countP ((fun v => p (v ^^^ k)) ∘ fun x => 2 ^ m + x)
          = (List.range (2 ^ m)).countP (fun w => p (2 ^ m + (w ^^^ k))) :=
        List.countP_congr (fun w hw => by
          simp only [Function.comp, xor_top_left m w k (List.mem_range.mp hw) hlt])
      rw [e, h1, h2]
      rfl
    · obtain ⟨k', rfl⟩ : ∃ k', k = 2 ^ m + k' := ⟨k - 2 ^ m, by omega⟩
      have hk' : k' < 2 ^ m := by rw [Nat.pow_succ] at hk; omega
      have h1 := ih k' hk' p
      have h2 := ih k' hk' (fun w => p (2 ^ m + w))
      simp only [cnt] at h1 h2
      have e1 : (List.range (2 ^ m)).countP (fun v => p (v ^^^ (2 ^ m + k')))
          = (List.range (2 ^ m)).countP (fun w => p (2 ^ m + (w ^^^ k'))) :=
        List.countP_congr (fun w hw => by
          simp only [xor_top_right m w k' (List.mem_range.mp hw) hk'])
      have e2 : (List.range (2 ^ m)).countP ((fun v => p (v ^^^ (2 ^ m + k'))) ∘ fun x => 2 ^ m + x)
          = (List.range (2 ^ m)).countP (fun w => p (w ^^^ k')) :=
        List.countP_congr (fun w hw => by
          simp only [Function.comp, xor_top_both m w k' (List.mem_range.mp hw) hk'])
      rw [e1, e2, h1, h2]
      have e3 : (List.range (2 ^ m)).countP (p ∘ fun x => 2 ^ m + x)
          = (List.range (2 ^ m)).countP (fun w => p (2 ^ m + w)) := rfl
      rw [e3]
      omega

def closedXor (m : Nat) (U : Nat → Bool) : Prop :=
  ∀ a b, a < 2 ^ m → b < 2 ^ m → U a = true → U b = true → U (a ^^^ b) = true

theorem fiber_bound (m : Nat) (U W V : Nat → Bool) (hU : closedXor m U) (hW : closedXor m W)
    (hV : ∀ u w, u < 2 ^ m → w < 2 ^ m → U u = true → W w = true → V (u ^^^ w) = true)
    (v : Nat) (hv : v < 2 ^ m) :
    (List.range (2 ^ m)).countP (fun u => U u && W (v ^^^ u))
      ≤ (if V v = true then cnt m (fun x => U x && W x) else 0) := by
  rcases Nat.eq_zero_or_pos ((List.range (2 ^ m)).countP (fun u => U u && W (v ^^^ u))) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨u0, hu0m, hu0⟩ := List.countP_pos_iff.mp hpos
    rw [List.mem_range] at hu0m
    simp only [Bool.and_eq_true] at hu0
    obtain ⟨hU0, hW0⟩ := hu0
    have hw0 : v ^^^ u0 < 2 ^ m := Nat.xor_lt_two_pow hv hu0m
    have hVv : V v = true := by
      have := hV u0 (v ^^^ u0) hu0m hw0 hU0 hW0
      have e : u0 ^^^ (v ^^^ u0) = v := by
        rw [Nat.xor_comm v u0, ← Nat.xor_assoc, Nat.xor_self, Nat.xor_comm, Nat.xor_zero]
      rw [e] at this; exact this
    rw [hVv]
    simp only [ite_true]
    refine Nat.le_of_eq ?_
    rw [← translate_invariant m u0 hu0m]
    refine List.countP_congr (fun u hu => ?_)
    rw [List.mem_range] at hu
    have hx : u ^^^ u0 < 2 ^ m := Nat.xor_lt_two_pow hu hu0m
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hU u u0 hu hu0m h1 hU0, ?_⟩
      have := hW (v ^^^ u) (v ^^^ u0) (Nat.xor_lt_two_pow hv hu) hw0 h2 hW0
      have e : (v ^^^ u) ^^^ (v ^^^ u0) = u ^^^ u0 := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc u v u0, Nat.xor_comm u v, Nat.xor_assoc v u u0,
          ← Nat.xor_assoc v v, Nat.xor_self, Nat.xor_comm 0, Nat.xor_zero]
      rw [e] at this; exact this
    · rintro ⟨h1, h2⟩
      have eu : (u ^^^ u0) ^^^ u0 = u := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      refine ⟨?_, ?_⟩
      · have := hU (u ^^^ u0) u0 hx hu0m h1 hU0
        rw [eu] at this; exact this
      · have := hW (u ^^^ u0) (v ^^^ u0) hx hw0 h2 hW0
        have e : (u ^^^ u0) ^^^ (v ^^^ u0) = v ^^^ u := by
          rw [Nat.xor_assoc, ← Nat.xor_assoc u0 v u0, Nat.xor_comm u0 v, Nat.xor_assoc v u0 u0,
            Nat.xor_self, Nat.xor_zero, Nat.xor_comm]
        rw [e] at this; exact this

theorem subgroup_product_bound (m : Nat) (U W V : Nat → Bool) (hU : closedXor m U) (hW : closedXor m W)
    (hV : ∀ u w, u < 2 ^ m → w < 2 ^ m → U u = true → W w = true → V (u ^^^ w) = true) :
    cnt m U * cnt m W ≤ cnt m (fun x => U x && W x) * cnt m V := by
  have hsum : lsum (List.range (2 ^ m)) (fun v => (List.range (2 ^ m)).countP (fun u => U u && W (v ^^^ u)))
      = cnt m U * cnt m W := by
    rw [swap_count (List.range (2 ^ m)) (List.range (2 ^ m)) (fun u v => U u && W (v ^^^ u))]
    have e : ∀ u, u ∈ List.range (2 ^ m) →
        (List.range (2 ^ m)).countP (fun v => U u && W (v ^^^ u)) = (if U u = true then cnt m W else 0) := by
      intro u hu
      rw [List.mem_range] at hu
      cases hUu : U u
      · show List.countP _ _ = 0
        exact cp_zero _ _ (fun _ => rfl)
      · show List.countP _ _ = cnt m W
        exact translate_invariant m u hu W
    rw [lsum_congr _ _ _ e, lsum_ind_mul]
    rfl
  have hle : lsum (List.range (2 ^ m)) (fun v => (List.range (2 ^ m)).countP (fun u => U u && W (v ^^^ u)))
      ≤ lsum (List.range (2 ^ m)) (fun v => if V v = true then cnt m (fun x => U x && W x) else 0) :=
    lsum_le _ _ _ (fun v hv => fiber_bound m U W V hU hW hV v (List.mem_range.mp hv))
  rw [hsum, lsum_ind_mul] at hle
  rw [Nat.mul_comm (cnt m (fun x => U x && W x))]
  exact hle

def qfree (n p : Nat) (j : Fin n) : Bool := !p.testBit j.val && !p.testBit (n + j.val)

def suppIn (n : Nat) (R : Fin n → Bool) (p : Nat) : Bool :=
  (List.finRange n).all (fun j => R j || qfree n p j)

theorem suppIn_iff (n : Nat) (R : Fin n → Bool) (p : Nat) :
    suppIn n R p = true ↔ ∀ j : Fin n, (R j || qfree n p j) = true := by
  simp only [suppIn, List.all_eq_true, List.mem_finRange, true_implies]

theorem qfree_xor (n p q : Nat) (j : Fin n) (hp : qfree n p j = true) (hq : qfree n q j = true) :
    qfree n (p ^^^ q) j = true := by
  simp only [qfree, Bool.and_eq_true, Bool.not_eq_true'] at hp hq ⊢
  simp only [Nat.testBit_xor, hp.1, hp.2, hq.1, hq.2]
  decide

theorem suppIn_xor (n : Nat) (R : Fin n → Bool) (p q : Nat)
    (hp : suppIn n R p = true) (hq : suppIn n R q = true) : suppIn n R (p ^^^ q) = true := by
  rw [suppIn_iff] at hp hq ⊢
  intro j
  have a := hp j
  have b := hq j
  cases hR : R j
  · simp only [hR, Bool.false_or] at a b ⊢
    exact qfree_xor n p q j a b
  · rfl

theorem suppIn_mono (n : Nat) (R T : Fin n → Bool) (hRT : ∀ j, R j = true → T j = true) (p : Nat)
    (hp : suppIn n R p = true) : suppIn n T p = true := by
  rw [suppIn_iff] at hp ⊢
  intro j
  have a := hp j
  cases hR : R j
  · simp only [hR, Bool.false_or] at a; simp [a]
  · simp [hRT j hR]

def runion (n : Nat) (R T : Fin n → Bool) : Fin n → Bool := fun j => R j || T j

def G (n : Nat) (S : Nat → Bool) (R : Fin n → Bool) (p : Nat) : Bool := S p && suppIn n R p

theorem G_closed (n : Nat) (S : Nat → Bool) (hS : closedXor (2 * n) S) (R : Fin n → Bool) :
    closedXor (2 * n) (G n S R) := by
  intro a b ha hb hGa hGb
  simp only [G, Bool.and_eq_true] at hGa hGb ⊢
  exact ⟨hS a b ha hb hGa.1 hGb.1, suppIn_xor n R a b hGa.2 hGb.2⟩

theorem G_meet (n : Nat) (S : Nat → Bool) (A B C : Fin n → Bool) (hAC : ∀ j, (A j && C j) = false)
    (p : Nat) :
    (G n S (runion n A B) p && G n S (runion n B C) p) = G n S B p := by
  simp only [G]
  cases hS : S p
  · simp
  · simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, suppIn_iff, suppIn_iff, suppIn_iff]
    constructor
    · rintro ⟨h1, h2⟩ j
      have a := h1 j
      have b := h2 j
      have c := hAC j
      simp only [runion] at a b
      cases hA : A j <;> cases hB : B j <;> cases hC : C j <;> cases hq : qfree n p j <;>
        simp_all
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have a := h j
        simp only [runion]
        cases hB : B j <;> simp_all
      · have a := h j
        simp only [runion]
        cases hB : B j <;> simp_all

theorem stabilizer_ssa_counts (n : Nat) (S : Nat → Bool) (hS : closedXor (2 * n) S)
    (A B C : Fin n → Bool) (hAC : ∀ j, (A j && C j) = false) :
    cnt (2 * n) (G n S (runion n A B)) * cnt (2 * n) (G n S (runion n B C))
      ≤ cnt (2 * n) (G n S B) * cnt (2 * n) (G n S (runion n (runion n A B) C)) := by
  have h := subgroup_product_bound (2 * n) (G n S (runion n A B)) (G n S (runion n B C))
    (G n S (runion n (runion n A B) C)) (G_closed n S hS _) (G_closed n S hS _) ?_
  · have e : cnt (2 * n) (fun x => G n S (runion n A B) x && G n S (runion n B C) x) = cnt (2 * n) (G n S B) := by
      simp only [cnt]
      exact List.countP_congr (fun x _ => by rw [G_meet n S A B C hAC x])
    rw [e] at h
    exact h
  · intro u w hu hw hGu hGw
    simp only [G, Bool.and_eq_true] at hGu hGw ⊢
    refine ⟨hS u w hu hw hGu.1 hGw.1, suppIn_xor n _ u w ?_ ?_⟩
    · refine suppIn_mono n (runion n A B) (runion n (runion n A B) C) (fun j h => ?_) u hGu.2
      simp only [runion, Bool.or_eq_true] at h ⊢
      exact Or.inl h
    · refine suppIn_mono n (runion n B C) (runion n (runion n A B) C) (fun j h => ?_) w hGw.2
      simp only [runion, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

def span : List Nat → List Nat
  | [] => [0]
  | g :: gs => span gs ++ (span gs).map (· ^^^ g)

theorem span_xor (gs : List Nat) (p q : Nat) (hp : p ∈ span gs) (hq : q ∈ span gs) : p ^^^ q ∈ span gs := by
  induction gs generalizing p q with
  | nil =>
    simp only [span, List.mem_singleton] at hp hq ⊢
    subst hp hq; rfl
  | cons g gs ih =>
    simp only [span, List.mem_append, List.mem_map] at hp hq ⊢
    rcases hp with hp | ⟨p', hp', rfl⟩ <;> rcases hq with hq | ⟨q', hq', rfl⟩
    · exact Or.inl (ih p q hp hq)
    · refine Or.inr ⟨p ^^^ q', ih p q' hp hq', ?_⟩
      rw [Nat.xor_assoc]
    · refine Or.inr ⟨p' ^^^ q, ih p' q hp' hq, ?_⟩
      rw [Nat.xor_assoc, Nat.xor_comm q g, ← Nat.xor_assoc]
    · refine Or.inl ?_
      have e : p' ^^^ g ^^^ (q' ^^^ g) = p' ^^^ q' := by
        rw [Nat.xor_assoc, Nat.xor_comm q' g, ← Nat.xor_assoc g g q', Nat.xor_self, Nat.xor_comm 0,
          Nat.xor_zero]
      rw [e]; exact ih p' q' hp' hq'

def stabOf (gs : List Nat) (p : Nat) : Bool := (span gs).any (fun x => x == p)

theorem stabOf_iff (gs : List Nat) (p : Nat) : stabOf gs p = true ↔ p ∈ span gs := by
  simp only [stabOf, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro h; exact ⟨p, h, rfl⟩

theorem stabOf_closed (n : Nat) (gs : List Nat) : closedXor (2 * n) (stabOf gs) := by
  intro a b _ _ ha hb
  rw [stabOf_iff] at ha hb ⊢
  exact span_xor gs a b ha hb

def regOf (n A : Nat) : Fin n → Bool := fun j => A.testBit j.val

def pop (n A : Nat) : Nat := (List.range n).countP (fun j => A.testBit j)

def isum (L : List Nat) (f : Nat → Int) : Int := L.foldl (fun acc x => acc + f x) 0

def Tm (n A : Nat) (s : Nat → Int) (x y : Nat) : Int :=
  if (x &&& ((2 ^ n - 1) ^^^ A)) == (y &&& ((2 ^ n - 1) ^^^ A)) then
    isum ((List.range (2 ^ n)).filter (fun c => (c &&& A) == 0)) (fun c => s ((x &&& A) ||| c) * s ((y &&& A) ||| c))
  else 0

def densityOK (n A k D : Nat) (s : Nat → Int) : Bool :=
  (List.range (2 ^ n)).all (fun x => (List.range (2 ^ n)).all (fun y =>
    (2 ^ k : Int) * isum (List.range (2 ^ n)) (fun z => Tm n A s x z * Tm n A s z y) == (D : Int) * Tm n A s x y)) &&
  (isum (List.range (2 ^ n)) (fun x => Tm n A s x x) == (D : Int) * (2 ^ (n - pop n A) : Int))

def gcount (n : Nat) (gs : List Nat) (A : Nat) : Nat := cnt (2 * n) (G n (stabOf gs) (regOf n A))

def kOf (n : Nat) (gs : List Nat) (A : Nat) : Nat := pop n A - Nat.log2 (gcount n gs A)

def entropyFormulaOK (n D : Nat) (gs : List Nat) (s : Nat → Int) : Bool :=
  (List.range (2 ^ n)).all (fun A =>
    (gcount n gs A * 2 ^ kOf n gs A == 2 ^ pop n A) && densityOK n A (kOf n gs A) D s)

def ghzGens : List Nat := [7, 24, 48]
def ghzState : Nat → Int := fun x => if x == 0 || x == 7 then 1 else 0

def clusterGens : List Nat := [33, 82, 164, 72]
def clusterState : Nat → Int := fun x =>
  if ((if x.testBit 0 && x.testBit 1 then 1 else 0) + (if x.testBit 1 && x.testBit 2 then 1 else 0)
      + (if x.testBit 2 && x.testBit 3 then 1 else 0)) % 2 == 0 then 1 else -1

set_option maxRecDepth 100000 in
theorem ghz3_entropy_formula : entropyFormulaOK 3 2 ghzGens ghzState = true := by decide

set_option maxRecDepth 100000 in
theorem cluster4_entropy_formula : entropyFormulaOK 4 16 clusterGens clusterState = true := by decide

def kTable (n : Nat) (gs : List Nat) : List Nat := (List.range (2 ^ n)).map (kOf n gs)

set_option maxRecDepth 100000 in
theorem ghz3_entropies : kTable 3 ghzGens = [0, 1, 1, 1, 1, 1, 1, 0] := by decide

set_option maxRecDepth 100000 in
theorem cluster4_entropies :
    kTable 4 clusterGens = [0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 1, 1, 0] := by decide

theorem ghz3_ssa (A B C : Fin 3 → Bool) (hAC : ∀ j, (A j && C j) = false) :
    cnt 6 (G 3 (stabOf ghzGens) (runion 3 A B)) * cnt 6 (G 3 (stabOf ghzGens) (runion 3 B C))
      ≤ cnt 6 (G 3 (stabOf ghzGens) B) * cnt 6 (G 3 (stabOf ghzGens) (runion 3 (runion 3 A B) C)) :=
  stabilizer_ssa_counts 3 (stabOf ghzGens) (stabOf_closed 3 ghzGens) A B C hAC

theorem cluster4_ssa (A B C : Fin 4 → Bool) (hAC : ∀ j, (A j && C j) = false) :
    cnt 8 (G 4 (stabOf clusterGens) (runion 4 A B)) * cnt 8 (G 4 (stabOf clusterGens) (runion 4 B C))
      ≤ cnt 8 (G 4 (stabOf clusterGens) B) * cnt 8 (G 4 (stabOf clusterGens) (runion 4 (runion 4 A B) C)) :=
  stabilizer_ssa_counts 4 (stabOf clusterGens) (stabOf_closed 4 clusterGens) A B C hAC

end DiscreteMath.Quantum.StabilizerSSA
