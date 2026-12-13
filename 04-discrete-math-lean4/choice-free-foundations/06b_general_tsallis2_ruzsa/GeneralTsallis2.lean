-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  GeneralTsallis2.lean

  Standalone, choice-free, Init-only Lean 4.34.1 formalization of:
    1. Universal Strengthened Tsallis-2 Ruzsa Triangle Inequality on ALL finite
       abelian groups G via an exact physical-space 2D discrete mixed-difference
       Dirichlet energy identity (zero Fourier analysis, zero Complex, zero Real):
           ‖p_{X-Y}‖_2^2 + ‖p_{Y-Z}‖_2^2 ≤ ‖p_Y‖_2^2 + ‖p_{X-Y-Z}‖_2^2
                                          ≤ ‖p_Y‖_2^2 + ‖p_{X-Z}‖_2^2.
    2. Exact Physical-Space 1D + 2D Dirichlet Energy Decomposition of the full
       Tsallis-2 Ruzsa Triangle Deficit on ALL finite abelian groups G.
    3. Exact Convolution Sign-Invariance of Collision Sums on ALL finite abelian
       groups G:
           L_2(p ⊖ q) = L_2(p ⊕ q)  and  L_2((p ⊖ q) ⊖ r) = L_2((p ⊕ r) ⊕ q).
    4. Sharp Universal Rényi-2 Ceiling on ALL finite abelian groups G:
           4 * |G| * (L_2(X-Y) * L_2(Y-Z))^2 ≤ (|G| * M_Y^2 * L_2(X-Z) * L_2(Y) + L_2(X-Y) * L_2(Y-Z))^2,
       i.e., R_2(X, Y, Z) ≤ |G| / (2 * √|G| - 1) ~ (1/2) * √|G|.
    5. Universal Tsallis-2 Submodularity for ALL finite joint distributions
       (with exact nonnegative combinatorial off-diagonal slack):
           L_2(p_{A,B}) + L_2(p_{B,C}) ≤ L_2(p_B) + L_2(p_{A,B,C}).

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide.
-/

namespace Paper47

/-! ### Section 1: Constructive Abelian Groups and Finite Sums over `Int` / `Nat` -/

/-- Constructive abelian group with decidable equality (zero Mathlib). -/
class AbelianGroup (G : Type u) where
  decEq : DecidableEq G
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_left_neg : ∀ a : G, add (neg a) a = zero

instance instDecEqAbelian {G : Type u} [AbelianGroup G] : DecidableEq G :=
  AbelianGroup.decEq

namespace AbelianGroup

variable {G : Type u} [AbelianGroup G]

def sub (a b : G) : G := add a (neg b)

theorem add_zero (a : G) : add a zero = a := by rw [add_comm, zero_add]
theorem add_right_neg (a : G) : add a (neg a) = zero := by rw [add_comm, add_left_neg]

theorem add_left_cancel {a b c : G} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : G} (h : add b a = add c a) : b = c := by
  rw [add_comm b a, add_comm c a] at h
  exact add_left_cancel h

theorem neg_neg (a : G) : neg (neg a) = a := by
  apply add_left_cancel (a := neg a)
  rw [add_right_neg, add_left_neg]

theorem neg_add (a b : G) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_right_neg]
  symm
  calc add (add a b) (add (neg a) (neg b))
      = add a (add b (add (neg a) (neg b))) := add_assoc ..
    _ = add a (add (neg a) (add b (neg b))) := by
          congr 1; rw [← add_assoc, add_comm b (neg a), add_assoc]
    _ = add a (add (neg a) zero) := by rw [add_right_neg]
    _ = add a (neg a) := by rw [add_zero]
    _ = zero := add_right_neg a

theorem sub_add_cancel (a b : G) : add (sub a b) b = a := by
  simp only [sub]; rw [add_assoc, add_left_neg, add_zero]

theorem add_sub_cancel (a b : G) : sub (add a b) b = a := by
  simp only [sub]; rw [add_assoc, add_right_neg, add_zero]

theorem sub_sub_cancel (a b : G) : sub a (sub a b) = b := by
  simp only [sub, neg_add, neg_neg]
  rw [← add_assoc, add_right_neg, zero_add]

theorem add_sub_assoc (a b c : G) : sub (add a b) c = add a (sub b c) :=
  add_assoc a b (neg c)

theorem sub_sub (a b c : G) : sub (sub a b) c = sub a (add b c) := by
  simp only [sub, neg_add, add_assoc]

theorem add_left_comm (a b c : G) : add a (add b c) = add b (add a c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_right_comm (a b c : G) : add (add a b) c = add (add a c) b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem sub_add_eq_add_sub (a b c : G) : sub (add a b) c = add (sub a c) b := by
  simp only [sub]; exact add_right_comm a b (neg c)

theorem sub_add_right_comm (a b c : G) : sub (sub a b) c = sub (sub a c) b := by
  simp only [sub]; exact add_right_comm a (neg b) (neg c)

end AbelianGroup

/-! ### Constructive List Erasing and Permutations -/

def eraseList [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseList a xs

theorem mem_eraseList_of_nodup [DecidableEq α] {a x : α} {l : List α} (hn : l.Nodup) :
    x ∈ eraseList a l ↔ x ∈ l ∧ x ≠ a := by
  induction l with
  | nil => simp [eraseList]
  | cons y ys ih =>
    rcases List.nodup_cons.mp hn with ⟨hy, hys⟩
    simp only [eraseList]
    split
    · rename_i heq; subst heq
      constructor
      · intro hx; exact ⟨List.mem_cons_of_mem y hx, fun hxy => hy (hxy ▸ hx)⟩
      · rintro ⟨hx, hne⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hne
        · exact hx'
    · rename_i hne
      simp only [List.mem_cons, ih hys]
      constructor
      · rintro (rfl | ⟨hx, hxa⟩)
        · exact ⟨Or.inl rfl, hne⟩
        · exact ⟨Or.inr hx, hxa⟩
      · rintro ⟨rfl | hx, hxa⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxa⟩

theorem nodup_eraseList [DecidableEq α] {a : α} {l : List α} (hn : l.Nodup) :
    (eraseList a l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    rcases List.nodup_cons.mp hn with ⟨hy, hys⟩
    simp only [eraseList]
    split
    · exact hys
    · refine List.nodup_cons.mpr ⟨?_, ih hys⟩
      intro hmem
      exact hy ((mem_eraseList_of_nodup hys).mp hmem).1

/-! ### Constructive `Int` Finite Sums -/

def sumI (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

@[simp] theorem sumI_nil (f : α → Int) : sumI [] f = 0 := rfl
@[simp] theorem sumI_cons (a : α) (l : List α) (f : α → Int) :
    sumI (a :: l) f = f a + sumI l f := rfl

theorem sumI_congr {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x = g x) :
    sumI l f = sumI l g := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumI_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumI_add (l : List α) (f g : α → Int) :
    sumI l (fun x => f x + g x) = sumI l f + sumI l g := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [sumI_cons, ih]; omega

theorem sumI_sub (l : List α) (f g : α → Int) :
    sumI l (fun x => f x - g x) = sumI l f - sumI l g := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [sumI_cons, ih]; omega

theorem sumI_mul_left (l : List α) (c : Int) (f : α → Int) :
    sumI l (fun x => c * f x) = c * sumI l f := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [sumI_cons, ih, Int.mul_add]

theorem sumI_mul_right (l : List α) (c : Int) (f : α → Int) :
    sumI l (fun x => f x * c) = sumI l f * c := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [sumI_cons, ih, Int.add_mul]

theorem sumI_comm (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumI l1 (fun x => sumI l2 (fun y => f x y)) =
    sumI l2 (fun y => sumI l1 (fun x => f x y)) := by
  induction l1 with
  | nil =>
    simp only [sumI_nil]
    induction l2 with
    | nil => rfl
    | cons b ys ihy => rw [sumI_cons, ← ihy, Int.zero_add]
  | cons a xs ih =>
    simp only [sumI_cons]
    rw [ih, ← sumI_add]

theorem sumI_nonneg {l : List α} {f : α → Int} (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ sumI l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
    simp only [sumI_cons]
    have ha := h a (List.mem_cons_self ..)
    have hxs := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumI_eraseList [DecidableEq α] {a : α} {l : List α} (hn : l.Nodup) (hm : a ∈ l) (f : α → Int) :
    sumI l f = f a + sumI (eraseList a l) f := by
  induction l with
  | nil => cases hm
  | cons x xs ih =>
    rcases List.nodup_cons.mp hn with ⟨hx, hxs⟩
    simp only [eraseList]
    split
    · rename_i heq; subst heq; rfl
    · rename_i hne
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact absurd rfl hne
      · simp only [sumI_cons]
        rw [ih hxs hm']
        omega

theorem sumI_eq_of_perm [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      ∀ f : α → Int, sumI l1 f = sumI l2 f
  | [], l2, _, _, hiff, f => by
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have := (hiff b).mpr (List.mem_cons_self ..)
      cases this
  | a :: xs, l2, hn1, hn2, hiff, f => by
    rcases List.nodup_cons.mp hn1 with ⟨ha, hxs⟩
    have ha2 : a ∈ l2 := (hiff a).mp (List.mem_cons_self ..)
    rw [sumI_eraseList hn2 ha2 f]
    simp only [sumI_cons]
    congr 1
    apply sumI_eq_of_perm hxs (nodup_eraseList hn2)
    intro x
    rw [mem_eraseList_of_nodup hn2, ← hiff x]
    constructor
    · intro hx; exact ⟨List.mem_cons_of_mem a hx, fun hxa => ha (hxa ▸ hx)⟩
    · rintro ⟨hx, hne⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd rfl hne
      · exact hx'

theorem sumI_eq_of_bij [DecidableEq α] [DecidableEq β] {l1 : List α} {l2 : List β}
    (hn1 : l1.Nodup) (hn2 : l2.Nodup)
    (f : α → β) (g : β → α)
    (hf : ∀ x ∈ l1, f x ∈ l2)
    (hg : ∀ y ∈ l2, g y ∈ l1)
    (hleft : ∀ x ∈ l1, g (f x) = x)
    (hright : ∀ y ∈ l2, f (g y) = y)
    (w : β → Int) :
    sumI l1 (fun x => w (f x)) = sumI l2 w := by
  have hnd : (l1.map f).Nodup := by
    have : ∀ l : List α, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a xs ih =>
        intro hnd hi
        rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
        refine List.nodup_cons.mpr ⟨?_, ih hxs ?_⟩
        · intro hm
          rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩
          have := hi x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hfx
          exact ha (this ▸ hx)
        · intro x hx y hy hxy
          exact hi x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
    refine this l1 hn1 ?_
    intro x hx y hy hxy
    have := congrArg g hxy
    rw [hleft x hx, hleft y hy] at this
    exact this
  have hmapSum : ∀ l : List α, sumI l (fun x => w (f x)) = sumI (l.map f) w := by
    intro l
    induction l with
    | nil => rfl
    | cons a xs ih => simp [ih]
  rw [hmapSum]
  refine sumI_eq_of_perm hnd hn2 ?_ w
  intro y
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hf x hx
  · intro hy; exact ⟨g y, hg y hy, hright y hy⟩

/-! ### Constructive `Nat` Finite Sums and Casting -/

def sumN (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x acc => f x + acc) 0

@[simp] theorem sumN_nil (f : α → Nat) : sumN [] f = 0 := rfl
@[simp] theorem sumN_cons (a : α) (l : List α) (f : α → Nat) :
    sumN (a :: l) f = f a + sumN l f := rfl

theorem sumI_ofNat (l : List α) (f : α → Nat) :
    sumI l (fun x => (f x : Int)) = (sumN l f : Int) := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp only [sumI_cons, sumN_cons, ih]; omega

theorem sumN_congr {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    sumN l f = sumN l g := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumN_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumN_add (l : List α) (f g : α → Nat) :
    sumN l (fun x => f x + g x) = sumN l f + sumN l g := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [sumN_cons, ih]; omega

theorem sumN_mul_left (l : List α) (c : Nat) (f : α → Nat) :
    sumN l (fun x => c * f x) = c * sumN l f := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [sumN_cons, ih, Nat.mul_add]

theorem sumN_mul_right (l : List α) (c : Nat) (f : α → Nat) :
    sumN l (fun x => f x * c) = sumN l f * c := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [sumN_cons, ih, Nat.add_mul]

theorem sumN_comm (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    sumN l1 (fun x => sumN l2 (fun y => f x y)) =
    sumN l2 (fun y => sumN l1 (fun x => f x y)) := by
  induction l1 with
  | nil =>
    simp only [sumN_nil]
    induction l2 with
    | nil => rfl
    | cons b ys ihy => rw [sumN_cons, ← ihy, Nat.zero_add]
  | cons a xs ih =>
    simp only [sumN_cons]
    rw [ih, ← sumN_add]

theorem sumN_le_sumN {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    sumN l f ≤ sumN l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    simp only [sumN_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumN_const (l : List α) (c : Nat) : sumN l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.succ_mul]; omega

/-- Constructive `Int` nonnegativity helpers (zero `Classical.choice`). -/
theorem int_mul_nonneg_c {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat k => exact Int.natCast_nonneg (m * k)
    | negSucc k =>
      have : (Int.negSucc k) - 0 = Int.negSucc k := Int.sub_zero _
      have hne := Int.le_def.mp hb
      rw [this] at hne; cases hne
  | negSucc m =>
    have : (Int.negSucc m) - 0 = Int.negSucc m := Int.sub_zero _
    have hne := Int.le_def.mp ha
    rw [this] at hne; cases hne

theorem int_sq_nonneg_c (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat m => exact Int.natCast_nonneg (m * m)
  | negSucc m =>
    change 0 ≤ Int.negSucc m * Int.negSucc m
    exact Int.natCast_nonneg ((m + 1) * (m + 1))

/-! ### Section 2: General Finite Abelian Group Convolution & Autocorrelation Algebra -/

section GeneralAbelianTsallis

variable {G : Type u} [AbelianGroup G]

open AbelianGroup

/-- Group-complete duplicate-free enumeration `(U, hnd, hU)`. -/
structure FinGroupEnum (G : Type u) [AbelianGroup G] where
  elems : List G
  nodup : elems.Nodup
  complete : ∀ g : G, g ∈ elems

def FinGroupEnum.order (U : FinGroupEnum G) : Nat := U.elems.length

/-- Translation invariance of `sumI` over a complete finite abelian group `U`. -/
theorem sumI_shift_add (U : FinGroupEnum G) (a : G) (f : G → Int) :
    sumI U.elems (fun g => f (add g a)) = sumI U.elems f :=
  sumI_eq_of_bij U.nodup U.nodup (fun g => add g a) (fun u => sub u a)
    (fun _ _ => U.complete _) (fun _ _ => U.complete _)
    (fun g _ => add_sub_cancel g a) (fun u _ => sub_add_cancel u a) f

theorem sumI_shift_sub_left (U : FinGroupEnum G) (a : G) (f : G → Int) :
    sumI U.elems (fun g => f (sub a g)) = sumI U.elems f :=
  sumI_eq_of_bij U.nodup U.nodup (fun g => sub a g) (fun u => sub a u)
    (fun _ _ => U.complete _) (fun _ _ => U.complete _)
    (fun g _ => sub_sub_cancel a g) (fun u _ => sub_sub_cancel a u) f

/-- Unnormalized integer mass, collision sum, autocorrelation, sum-convolution,
    and difference-convolution on ANY finite abelian group `G`. -/
def massI (U : FinGroupEnum G) (f : G → Int) : Int := sumI U.elems f
def collI (U : FinGroupEnum G) (f : G → Int) : Int := sumI U.elems (fun g => f g * f g)
def autocorrI (U : FinGroupEnum G) (f : G → Int) (d : G) : Int :=
  sumI U.elems (fun g => f g * f (add g d))

def addConvI (U : FinGroupEnum G) (p q : G → Int) (w : G) : Int :=
  sumI U.elems (fun x => p x * q (sub w x))

def diffConvI (U : FinGroupEnum G) (p q : G → Int) (w : G) : Int :=
  sumI U.elems (fun x => p x * q (sub x w))

/-- Natural-number counterparts for clean statement of theorems. -/
def massN (U : FinGroupEnum G) (p : G → Nat) : Nat := sumN U.elems p
def collN (U : FinGroupEnum G) (p : G → Nat) : Nat := sumN U.elems (fun g => p g * p g)
def addConvN (U : FinGroupEnum G) (p q : G → Nat) (w : G) : Nat :=
  sumN U.elems (fun x => p x * q (sub w x))
def diffConvN (U : FinGroupEnum G) (p q : G → Nat) (w : G) : Nat :=
  sumN U.elems (fun x => p x * q (sub x w))

theorem massI_ofNat (U : FinGroupEnum G) (p : G → Nat) :
    massI U (fun x => (p x : Int)) = (massN U p : Int) :=
  sumI_ofNat U.elems p

theorem collI_ofNat (U : FinGroupEnum G) (p : G → Nat) :
    collI U (fun x => (p x : Int)) = (collN U p : Int) := by
  unfold collI collN
  rw [← sumI_ofNat]
  apply sumI_congr; intro x _; simp

theorem addConvI_ofNat (U : FinGroupEnum G) (p q : G → Nat) (w : G) :
    addConvI U (fun x => (p x : Int)) (fun x => (q x : Int)) w = (addConvN U p q w : Int) := by
  unfold addConvI addConvN
  rw [← sumI_ofNat]
  apply sumI_congr; intro x _; simp

theorem diffConvI_ofNat (U : FinGroupEnum G) (p q : G → Nat) (w : G) :
    diffConvI U (fun x => (p x : Int)) (fun x => (q x : Int)) w = (diffConvN U p q w : Int) := by
  unfold diffConvI diffConvN
  rw [← sumI_ofNat]
  apply sumI_congr; intro x _; simp

/-- Shifted inner product equals autocorrelation:
    `∑_g f(g - a) * f(g - b) = autocorr(f, a - b)`. -/
theorem sumI_shift_pair_eq_autocorr (U : FinGroupEnum G) (f : G → Int) (a b : G) :
    sumI U.elems (fun g => f (sub g a) * f (sub g b)) = autocorrI U f (sub a b) := by
  rw [← sumI_shift_add U a (fun g => f (sub g a) * f (sub g b))]
  unfold autocorrI
  apply sumI_congr
  intro g _
  rw [add_sub_cancel, add_sub_assoc]

/-- Difference-shifted inner product also equals autocorrelation via the involution `w ↦ a + b - w`:
    `∑_w f(a - w) * f(b - w) = autocorr(f, a - b)`. -/
theorem sumI_diff_pair_eq_autocorr (U : FinGroupEnum G) (f : G → Int) (a b : G) :
    sumI U.elems (fun w => f (sub a w) * f (sub b w)) = autocorrI U f (sub a b) := by
  have hInv :
      sumI U.elems (fun w => f (sub a w) * f (sub b w)) =
      sumI U.elems (fun u => f (sub u b) * f (sub u a)) := by
    rw [← sumI_shift_sub_left U (add a b) (fun w => f (sub a w) * f (sub b w))]
    apply sumI_congr
    intro u _
    have h1 : sub a (sub (add a b) u) = sub u b := by
      simp only [sub, neg_add, neg_neg]
      calc add a (add (add (neg a) (neg b)) u)
          = add a (add (neg a) (add (neg b) u)) := by rw [add_assoc (neg a) (neg b) u]
        _ = add (add a (neg a)) (add (neg b) u) := (add_assoc ..).symm
        _ = add zero (add (neg b) u) := by rw [add_right_neg]
        _ = add (neg b) u := zero_add _
        _ = add u (neg b) := add_comm ..
    have h2 : sub b (sub (add a b) u) = sub u a := by
      simp only [sub, neg_add, neg_neg]
      calc add b (add (add (neg a) (neg b)) u)
          = add b (add (add (neg b) (neg a)) u) := by rw [add_comm (neg a) (neg b)]
        _ = add b (add (neg b) (add (neg a) u)) := by rw [add_assoc (neg b) (neg a) u]
        _ = add (add b (neg b)) (add (neg a) u) := (add_assoc ..).symm
        _ = add zero (add (neg a) u) := by rw [add_right_neg]
        _ = add (neg a) u := zero_add _
        _ = add u (neg a) := add_comm ..
    rw [h1, h2]
  rw [hInv]
  have hComm :
      sumI U.elems (fun u => f (sub u b) * f (sub u a)) =
      sumI U.elems (fun u => f (sub u a) * f (sub u b)) :=
    sumI_congr (fun u _ => Int.mul_comm ..)
  rw [hComm]
  exact sumI_shift_pair_eq_autocorr U f a b

/-- Collision sum of sum-convolution in terms of autocorrelation:
    `coll(p ⊕ q) = ∑_{x, x'} p(x) * p(x') * autocorr(q, x - x')`. -/
theorem collI_addConv_eq_autocorr (U : FinGroupEnum G) (p q : G → Int) :
    collI U (addConvI U p q) =
    sumI U.elems (fun x => sumI U.elems (fun x' => p x * p x' * autocorrI U q (sub x x'))) := by
  unfold collI addConvI
  have hExpand : ∀ w : G,
      sumI U.elems (fun x => p x * q (sub w x)) * sumI U.elems (fun x' => p x' * q (sub w x')) =
      sumI U.elems (fun x => sumI U.elems (fun x' => p x * p x' * (q (sub w x) * q (sub w x')))) := by
    intro w
    rw [← sumI_mul_right]
    apply sumI_congr
    intro x _
    rw [← sumI_mul_left]
    apply sumI_congr
    intro x' _
    ac_rfl
  calc sumI U.elems (fun w => sumI U.elems (fun x => p x * q (sub w x)) *
                               sumI U.elems (fun x' => p x' * q (sub w x')))
      = sumI U.elems (fun w => sumI U.elems (fun x => sumI U.elems (fun x' =>
          p x * p x' * (q (sub w x) * q (sub w x'))))) := sumI_congr (fun w _ => hExpand w)
    _ = sumI U.elems (fun x => sumI U.elems (fun w => sumI U.elems (fun x' =>
          p x * p x' * (q (sub w x) * q (sub w x'))))) := sumI_comm U.elems U.elems _
    _ = sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun w =>
          p x * p x' * (q (sub w x) * q (sub w x'))))) :=
          sumI_congr (fun x _ => sumI_comm U.elems U.elems _)
    _ = sumI U.elems (fun x => sumI U.elems (fun x' =>
          p x * p x' * sumI U.elems (fun w => q (sub w x) * q (sub w x')))) :=
          sumI_congr (fun x _ => sumI_congr (fun x' _ => sumI_mul_left U.elems (p x * p x') _))
    _ = sumI U.elems (fun x => sumI U.elems (fun x' =>
          p x * p x' * autocorrI U q (sub x x'))) :=
          sumI_congr (fun x _ => sumI_congr (fun x' _ => by rw [sumI_shift_pair_eq_autocorr]))

/-- Collision sum of difference-convolution in terms of autocorrelation:
    `coll(p ⊖ q) = ∑_{x, x'} p(x) * p(x') * autocorr(q, x - x')`. -/
theorem collI_diffConv_eq_autocorr (U : FinGroupEnum G) (p q : G → Int) :
    collI U (diffConvI U p q) =
    sumI U.elems (fun x => sumI U.elems (fun x' => p x * p x' * autocorrI U q (sub x x'))) := by
  unfold collI diffConvI
  have hExpand : ∀ w : G,
      sumI U.elems (fun x => p x * q (sub x w)) * sumI U.elems (fun x' => p x' * q (sub x' w)) =
      sumI U.elems (fun x => sumI U.elems (fun x' => p x * p x' * (q (sub x w) * q (sub x' w)))) := by
    intro w
    rw [← sumI_mul_right]
    apply sumI_congr
    intro x _
    rw [← sumI_mul_left]
    apply sumI_congr
    intro x' _
    ac_rfl
  calc sumI U.elems (fun w => sumI U.elems (fun x => p x * q (sub x w)) *
                               sumI U.elems (fun x' => p x' * q (sub x' w)))
      = sumI U.elems (fun w => sumI U.elems (fun x => sumI U.elems (fun x' =>
          p x * p x' * (q (sub x w) * q (sub x' w))))) := sumI_congr (fun w _ => hExpand w)
    _ = sumI U.elems (fun x => sumI U.elems (fun w => sumI U.elems (fun x' =>
          p x * p x' * (q (sub x w) * q (sub x' w))))) := sumI_comm U.elems U.elems _
    _ = sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun w =>
          p x * p x' * (q (sub x w) * q (sub x' w))))) :=
          sumI_congr (fun x _ => sumI_comm U.elems U.elems _)
    _ = sumI U.elems (fun x => sumI U.elems (fun x' =>
          p x * p x' * sumI U.elems (fun w => q (sub x w) * q (sub x' w)))) :=
          sumI_congr (fun x _ => sumI_congr (fun x' _ => sumI_mul_left U.elems (p x * p x') _))
    _ = sumI U.elems (fun x => sumI U.elems (fun x' =>
          p x * p x' * autocorrI U q (sub x x'))) :=
          sumI_congr (fun x _ => sumI_congr (fun x' _ => by rw [sumI_diff_pair_eq_autocorr]))

/-- **Exact Collision Sign-Invariance**: `L_2(p ⊖ q) = L_2(p ⊕ q)` on ALL finite abelian groups. -/
theorem collI_diffConv_eq_addConv (U : FinGroupEnum G) (p q : G → Int) :
    collI U (diffConvI U p q) = collI U (addConvI U p q) := by
  rw [collI_diffConv_eq_autocorr, collI_addConv_eq_autocorr]

/-- Commutativity of `addConvI`. -/
theorem addConvI_comm (U : FinGroupEnum G) (p q : G → Int) (w : G) :
    addConvI U p q w = addConvI U q p w := by
  unfold addConvI
  rw [← sumI_shift_sub_left U w (fun x => p x * q (sub w x))]
  apply sumI_congr
  intro y _
  rw [sub_sub_cancel, Int.mul_comm]

/-- Symmetry of `collI (diffConvI p q)` in `p` and `q`. -/
theorem collI_diffConv_comm (U : FinGroupEnum G) (p q : G → Int) :
    collI U (diffConvI U p q) = collI U (diffConvI U q p) := by
  rw [collI_diffConv_eq_addConv, collI_diffConv_eq_addConv]
  unfold collI
  apply sumI_congr
  intro w _
  rw [addConvI_comm]

/-- Exact triple-convolution identity:
    `((p ⊖ q) ⊕ r)(w) = ((p ⊕ r) ⊖ q)(w)` on ALL finite abelian groups. -/
theorem addConvI_diffConv_eq_diffConv_addConv (U : FinGroupEnum G) (p q r : G → Int) (w : G) :
    addConvI U (diffConvI U p q) r w = diffConvI U (addConvI U p r) q w := by
  unfold addConvI diffConvI
  calc sumI U.elems (fun u => sumI U.elems (fun x => p x * q (sub x u)) * r (sub w u))
      = sumI U.elems (fun u => sumI U.elems (fun x => p x * q (sub x u) * r (sub w u))) :=
          sumI_congr (fun u _ => (sumI_mul_right U.elems (r (sub w u)) _).symm)
    _ = sumI U.elems (fun x => sumI U.elems (fun u => p x * q (sub x u) * r (sub w u))) :=
          sumI_comm U.elems U.elems _
    _ = sumI U.elems (fun x => sumI U.elems (fun s => p x * q (sub x (sub w s)) * r s)) := by
          apply sumI_congr; intro x _
          rw [← sumI_shift_sub_left U w (fun u => p x * q (sub x u) * r (sub w u))]
          apply sumI_congr; intro s _
          rw [sub_sub_cancel]
    _ = sumI U.elems (fun x => sumI U.elems (fun s => p x * r s * q (sub (add x s) w))) := by
          apply sumI_congr; intro x _; apply sumI_congr; intro s _
          have harg : sub x (sub w s) = sub (add x s) w := by
            simp only [sub, neg_add, neg_neg]
            calc add x (add (neg w) s)
                = add x (add s (neg w)) := by rw [add_comm (neg w) s]
              _ = add (add x s) (neg w) := (add_assoc ..).symm
          rw [harg]; ac_rfl
    _ = sumI U.elems (fun x => sumI U.elems (fun t => p x * r (sub t x) * q (sub t w))) := by
          apply sumI_congr; intro x _
          have hbij := sumI_eq_of_bij U.nodup U.nodup
            (fun s => add x s) (fun t => sub t x)
            (fun _ _ => U.complete _) (fun _ _ => U.complete _)
            (fun s _ => by rw [add_comm, add_sub_cancel])
            (fun t _ => by rw [add_comm, sub_add_cancel])
            (fun t => p x * r (sub t x) * q (sub t w))
          rw [← hbij]
          apply sumI_congr; intro s _
          rw [add_comm x s, add_sub_cancel, add_comm s x]
    _ = sumI U.elems (fun t => sumI U.elems (fun x => p x * r (sub t x) * q (sub t w))) :=
          sumI_comm U.elems U.elems _
    _ = sumI U.elems (fun t => sumI U.elems (fun x => p x * r (sub t x)) * q (sub t w)) :=
          sumI_congr (fun t _ => sumI_mul_right U.elems (q (sub t w)) _)

/-- **Exact Triple-Convolution Sign-Invariance** (`L_2(X - Y - Z) = L_2((X + Z) - Y) = L_2((X + Z) + Y)`):
    and its exact 4-index autocorrelation expansion! -/
theorem collI_triple_diffConv_eq_autocorr (U : FinGroupEnum G) (p q r : G → Int) :
    collI U (diffConvI U (diffConvI U p q) r) =
    sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' =>
      p x * p x' * r z * r z' * autocorrI U q (sub (add x z) (add x' z')))))) := by
  have h1 : collI U (diffConvI U (diffConvI U p q) r) =
            collI U (diffConvI U (addConvI U p r) q) := by
    rw [collI_diffConv_eq_addConv]
    unfold collI
    apply sumI_congr; intro w _
    rw [addConvI_diffConv_eq_diffConv_addConv]
  rw [h1, collI_diffConv_eq_autocorr]
  unfold addConvI
  -- Rewrite ∑_{t, t'} (∑_x p(x) r(t-x)) * (∑_{x'} p(x') r(t'-x')) * autocorr(q, t - t')
  -- via t = x + z and t' = x' + z'!
  have hInner : ∀ t t' : G,
      sumI U.elems (fun x => p x * r (sub t x)) * sumI U.elems (fun x' => p x' * r (sub t' x')) *
      autocorrI U q (sub t t') =
      sumI U.elems (fun x => sumI U.elems (fun x' =>
        p x * p x' * r (sub t x) * r (sub t' x') * autocorrI U q (sub t t'))) := by
    intro t t'
    rw [← sumI_mul_right, ← sumI_mul_right]
    apply sumI_congr; intro x _
    rw [← sumI_mul_left, ← sumI_mul_right]
    apply sumI_congr; intro x' _
    ac_rfl
  calc sumI U.elems (fun t => sumI U.elems (fun t' =>
        sumI U.elems (fun x => p x * r (sub t x)) * sumI U.elems (fun x' => p x' * r (sub t' x')) *
        autocorrI U q (sub t t')))
      = sumI U.elems (fun t => sumI U.elems (fun t' => sumI U.elems (fun x => sumI U.elems (fun x' =>
          p x * p x' * r (sub t x) * r (sub t' x') * autocorrI U q (sub t t'))))) :=
          sumI_congr (fun t _ => sumI_congr (fun t' _ => hInner t t'))
    _ = sumI U.elems (fun t => sumI U.elems (fun x => sumI U.elems (fun t' => sumI U.elems (fun x' =>
          p x * p x' * r (sub t x) * r (sub t' x') * autocorrI U q (sub t t'))))) :=
          sumI_congr (fun t _ => sumI_comm U.elems U.elems _)
    _ = sumI U.elems (fun x => sumI U.elems (fun t => sumI U.elems (fun t' => sumI U.elems (fun x' =>
          p x * p x' * r (sub t x) * r (sub t' x') * autocorrI U q (sub t t'))))) :=
          sumI_comm U.elems U.elems _
    _ = sumI U.elems (fun x => sumI U.elems (fun t => sumI U.elems (fun x' => sumI U.elems (fun t' =>
          p x * p x' * r (sub t x) * r (sub t' x') * autocorrI U q (sub t t'))))) :=
          sumI_congr (fun x _ => sumI_congr (fun t _ => sumI_comm U.elems U.elems _))
    _ = sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun t => sumI U.elems (fun t' =>
          p x * p x' * r (sub t x) * r (sub t' x') * autocorrI U q (sub t t'))))) :=
          sumI_congr (fun x _ => sumI_comm U.elems U.elems _)
    _ = sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' =>
          p x * p x' * r z * r z' * autocorrI U q (sub (add x z) (add x' z')))))) := by
          apply sumI_congr; intro x _; apply sumI_congr; intro x' _
          rw [← sumI_shift_add U x (fun t => sumI U.elems (fun t' =>
                p x * p x' * r (sub t x) * r (sub t' x') * autocorrI U q (sub t t')))]
          apply sumI_congr; intro z _
          rw [← sumI_shift_add U x' (fun t' =>
                p x * p x' * r (sub (add z x) x) * r (sub t' x') * autocorrI U q (sub (add z x) t'))]
          apply sumI_congr; intro z' _
          rw [add_sub_cancel, add_sub_cancel, add_comm z x, add_comm z' x']

/-! ### Section 3: Exact 2D & 1D Physical-Space Dirichlet Energy Identities -/

/-- Exact 1D discrete Dirichlet energy of `(q, s)`:
    `D_1(q, s) = ∑_{y, y', g} q(y) * q(y') * (s(g - y) - s(g - y'))^2`. -/
def dirichlet1D (U : FinGroupEnum G) (q s : G → Int) : Int :=
  sumI U.elems (fun y => sumI U.elems (fun y' => sumI U.elems (fun g =>
    q y * q y' * ((s (sub g y) - s (sub g y')) * (s (sub g y) - s (sub g y'))))))

/-- Exact 2D discrete mixed-difference Dirichlet energy of `(p, q, r)`:
    `D_2(p, q, r) = ∑_{x, x', z, z', g} p(x)*p(x')*r(z)*r(z') * (Δ_{x,x'} Δ_{z,z'} q(g))^2`. -/
def dirichlet2D (U : FinGroupEnum G) (p q r : G → Int) : Int :=
  sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' =>
    sumI U.elems (fun g =>
      p x * p x' * r z * r z' *
      ((q (sub g (add x z)) - q (sub g (add x' z)) - q (sub g (add x z')) + q (sub g (add x' z'))) *
       (q (sub g (add x z)) - q (sub g (add x' z)) - q (sub g (add x z')) + q (sub g (add x' z')))))))))

theorem dirichlet1D_nonneg (U : FinGroupEnum G) (q s : G → Int) (hq : ∀ y, 0 ≤ q y) :
    0 ≤ dirichlet1D U q s := by
  unfold dirichlet1D
  refine sumI_nonneg (fun y _ => sumI_nonneg (fun y' _ => sumI_nonneg (fun g _ => ?_)))
  exact int_mul_nonneg_c (int_mul_nonneg_c (hq y) (hq y')) (int_sq_nonneg_c _)

theorem dirichlet2D_nonneg (U : FinGroupEnum G) (p q r : G → Int)
    (hp : ∀ x, 0 ≤ p x) (hr : ∀ z, 0 ≤ r z) :
    0 ≤ dirichlet2D U p q r := by
  unfold dirichlet2D
  refine sumI_nonneg (fun x _ => sumI_nonneg (fun x' _ => sumI_nonneg (fun z _ =>
    sumI_nonneg (fun z' _ => sumI_nonneg (fun g _ => ?_)))))
  exact int_mul_nonneg_c
    (int_mul_nonneg_c (int_mul_nonneg_c (int_mul_nonneg_c (hp x) (hp x')) (hr z)) (hr z'))
    (int_sq_nonneg_c _)

/-- **Exact 1D Physical-Space Dirichlet Energy Identity (ALL finite abelian groups G)**:
    `D_1(q, s) = 2 * (M_q^2 * L_2(s) - L_2(s ⊖ q))`. -/
theorem dirichlet1D_eq_gap (U : FinGroupEnum G) (q s : G → Int) :
    dirichlet1D U q s = 2 * (massI U q * massI U q * collI U s - collI U (diffConvI U s q)) := by
  have hInner : ∀ y y' : G,
      sumI U.elems (fun g => (s (sub g y) - s (sub g y')) * (s (sub g y) - s (sub g y'))) =
      2 * collI U s - 2 * autocorrI U s (sub y y') := by
    intro y y'
    have hsq : ∀ g : G,
        (s (sub g y) - s (sub g y')) * (s (sub g y) - s (sub g y')) =
        (s (sub g y) * s (sub g y) + s (sub g y') * s (sub g y')) -
        2 * (s (sub g y) * s (sub g y')) := by
      intro g
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (s (sub g y')) (s (sub g y))]
      omega
    rw [sumI_congr (fun g _ => hsq g), sumI_sub, sumI_add, sumI_mul_left]
    have h1 : sumI U.elems (fun g => s (sub g y) * s (sub g y)) = collI U s := by
      unfold collI
      exact sumI_shift_add U (neg y) (fun g => s g * s g)
    have h2 : sumI U.elems (fun g => s (sub g y') * s (sub g y')) = collI U s := by
      unfold collI
      exact sumI_shift_add U (neg y') (fun g => s g * s g)
    rw [h1, h2, sumI_shift_pair_eq_autocorr]
    omega
  unfold dirichlet1D
  have hStep :
      sumI U.elems (fun y => sumI U.elems (fun y' => sumI U.elems (fun g =>
        q y * q y' * ((s (sub g y) - s (sub g y')) * (s (sub g y) - s (sub g y')))))) =
      sumI U.elems (fun y => sumI U.elems (fun y' =>
        q y * q y' * (2 * collI U s) - q y * q y' * (2 * autocorrI U s (sub y y')))) := by
    apply sumI_congr; intro y _; apply sumI_congr; intro y' _
    rw [sumI_mul_left, hInner y y', Int.mul_sub]
  rw [hStep]
  have hSplit :
      sumI U.elems (fun y => sumI U.elems (fun y' =>
        q y * q y' * (2 * collI U s) - q y * q y' * (2 * autocorrI U s (sub y y')))) =
      sumI U.elems (fun y => sumI U.elems (fun y' => q y * q y' * (2 * collI U s))) -
      sumI U.elems (fun y => sumI U.elems (fun y' => q y * q y' * (2 * autocorrI U s (sub y y')))) := by
    rw [← sumI_sub]
    apply sumI_congr; intro y _
    rw [← sumI_sub]
  rw [hSplit]
  have hFirst :
      sumI U.elems (fun y => sumI U.elems (fun y' => q y * q y' * (2 * collI U s))) =
      2 * (massI U q * massI U q * collI U s) := by
    have : ∀ y : G, sumI U.elems (fun y' => q y * q y' * (2 * collI U s)) =
                    q y * (2 * collI U s) * massI U q := by
      intro y
      have e : (fun y' => q y * q y' * (2 * collI U s)) = (fun y' => q y * (2 * collI U s) * q y') := by
        funext y'; ac_rfl
      rw [e, sumI_mul_left]; rfl
    rw [sumI_congr (fun y _ => this y)]
    have e2 : (fun y => q y * (2 * collI U s) * massI U q) =
              (fun y => (2 * collI U s * massI U q) * q y) := by
      funext y; ac_rfl
    rw [e2, sumI_mul_left]
    unfold massI; ac_rfl
  have hSecond :
      sumI U.elems (fun y => sumI U.elems (fun y' => q y * q y' * (2 * autocorrI U s (sub y y')))) =
      2 * collI U (diffConvI U s q) := by
    rw [collI_diffConv_comm U s q, collI_diffConv_eq_autocorr U q s]
    rw [← sumI_mul_left]
    apply sumI_congr; intro y _
    rw [← sumI_mul_left]
    apply sumI_congr; intro y' _
    ac_rfl
  rw [hFirst, hSecond, Int.mul_sub]

/-- **Exact 2D Physical-Space Mixed-Difference Dirichlet Energy Identity (ALL finite abelian groups G)**:
    `D_2(p, q, r) = 4 * (M_p^2 * M_r^2 * L_2(q) + L_2(p ⊖ q ⊖ r) - M_r^2 * L_2(p ⊖ q) - M_p^2 * L_2(q ⊖ r))`. -/
theorem dirichlet2D_eq_gap (U : FinGroupEnum G) (p q r : G → Int) :
    dirichlet2D U p q r =
    4 * (massI U p * massI U p * (massI U r * massI U r) * collI U q +
         collI U (diffConvI U (diffConvI U p q) r) -
         massI U r * massI U r * collI U (diffConvI U p q) -
         massI U p * massI U p * collI U (diffConvI U q r)) := by
  have hInner : ∀ x x' z z' : G,
      sumI U.elems (fun g =>
        (q (sub g (add x z)) - q (sub g (add x' z)) - q (sub g (add x z')) + q (sub g (add x' z'))) *
        (q (sub g (add x z)) - q (sub g (add x' z)) - q (sub g (add x z')) + q (sub g (add x' z')))) =
      4 * collI U q - 4 * autocorrI U q (sub x x') - 4 * autocorrI U q (sub z z') +
      2 * autocorrI U q (sub (add x z) (add x' z')) +
      2 * autocorrI U q (sub (add x' z) (add x z')) := by
    intro x x' z z'
    have hAlg : ∀ t1 t2 t3 t4 : Int,
        (t1 - t2 - t3 + t4) * (t1 - t2 - t3 + t4) =
        (t1 * t1 + t2 * t2 + t3 * t3 + t4 * t4) -
        (2 * (t1 * t2) + 2 * (t3 * t4)) -
        (2 * (t1 * t3) + 2 * (t2 * t4)) +
        (2 * (t1 * t4) + 2 * (t2 * t3)) := by
      intro t1 t2 t3 t4
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have c12 : t2 * t1 = t1 * t2 := Int.mul_comm ..
      have c13 : t3 * t1 = t1 * t3 := Int.mul_comm ..
      have c14 : t4 * t1 = t1 * t4 := Int.mul_comm ..
      have c23 : t3 * t2 = t2 * t3 := Int.mul_comm ..
      have c24 : t4 * t2 = t2 * t4 := Int.mul_comm ..
      have c34 : t4 * t3 = t3 * t4 := Int.mul_comm ..
      omega
    rw [sumI_congr (fun g _ => hAlg _ _ _ _)]
    rw [sumI_add, sumI_sub, sumI_sub]
    -- Diagonal squares: each equals collI U q
    have hSq : ∀ a : G, sumI U.elems (fun g => q (sub g a) * q (sub g a)) = collI U q := by
      intro a; unfold collI; exact sumI_shift_add U (neg a) (fun g => q g * q g)
    have hD : sumI U.elems (fun g =>
        q (sub g (add x z)) * q (sub g (add x z)) + q (sub g (add x' z)) * q (sub g (add x' z)) +
        q (sub g (add x z')) * q (sub g (add x z')) + q (sub g (add x' z')) * q (sub g (add x' z'))) =
        4 * collI U q := by
      rw [sumI_add, sumI_add, sumI_add, hSq, hSq, hSq, hSq]; omega
    -- Cross-x terms: sub (add x z) (add x' z) = sub x x'
    have hSubX : ∀ u : G, sub (add x u) (add x' u) = sub x x' := by
      intro u
      simp only [sub, neg_add]
      calc add (add x u) (add (neg x') (neg u))
          = add (add x u) (add (neg u) (neg x')) := by rw [add_comm (neg x') (neg u)]
        _ = add x (add (add u (neg u)) (neg x')) := by rw [add_assoc, ← add_assoc u (neg u)]
        _ = add x (add zero (neg x')) := by rw [add_right_neg]
        _ = add x (neg x') := by rw [zero_add]
    have hSubZ : ∀ u : G, sub (add u z) (add u z') = sub z z' := by
      intro u
      rw [add_comm u z, add_comm u z']
      simp only [sub, neg_add]
      calc add (add z u) (add (neg z') (neg u))
          = add (add z u) (add (neg u) (neg z')) := by rw [add_comm (neg z') (neg u)]
        _ = add z (add (add u (neg u)) (neg z')) := by rw [add_assoc, ← add_assoc u (neg u)]
        _ = add z (add zero (neg z')) := by rw [add_right_neg]
        _ = add z (neg z') := by rw [zero_add]
    have hX : sumI U.elems (fun g =>
        2 * (q (sub g (add x z)) * q (sub g (add x' z))) +
        2 * (q (sub g (add x z')) * q (sub g (add x' z')))) = 4 * autocorrI U q (sub x x') := by
      rw [sumI_add, sumI_mul_left, sumI_mul_left,
          sumI_shift_pair_eq_autocorr, sumI_shift_pair_eq_autocorr, hSubX, hSubX]
      omega
    have hZ : sumI U.elems (fun g =>
        2 * (q (sub g (add x z)) * q (sub g (add x z'))) +
        2 * (q (sub g (add x' z)) * q (sub g (add x' z')))) = 4 * autocorrI U q (sub z z') := by
      rw [sumI_add, sumI_mul_left, sumI_mul_left,
          sumI_shift_pair_eq_autocorr, sumI_shift_pair_eq_autocorr, hSubZ, hSubZ]
      omega
    have hXZ : sumI U.elems (fun g =>
        2 * (q (sub g (add x z)) * q (sub g (add x' z'))) +
        2 * (q (sub g (add x' z)) * q (sub g (add x z')))) =
        2 * autocorrI U q (sub (add x z) (add x' z')) +
        2 * autocorrI U q (sub (add x' z) (add x z')) := by
      rw [sumI_add, sumI_mul_left, sumI_mul_left,
          sumI_shift_pair_eq_autocorr, sumI_shift_pair_eq_autocorr]
    rw [hD, hX, hZ, hXZ]
    omega
  -- Now evaluate the 4-fold weighted sum over x, x', z, z'
  unfold dirichlet2D
  have hPush :
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' =>
        sumI U.elems (fun g =>
          p x * p x' * r z * r z' *
          ((q (sub g (add x z)) - q (sub g (add x' z)) - q (sub g (add x z')) + q (sub g (add x' z'))) *
           (q (sub g (add x z)) - q (sub g (add x' z)) - q (sub g (add x z')) + q (sub g (add x' z'))))))))) =
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' =>
        p x * p x' * r z * r z' *
        (4 * collI U q - 4 * autocorrI U q (sub x x') - 4 * autocorrI U q (sub z z') +
         2 * autocorrI U q (sub (add x z) (add x' z')) +
         2 * autocorrI U q (sub (add x' z) (add x z'))))))) := by
    apply sumI_congr; intro x _; apply sumI_congr; intro x' _
    apply sumI_congr; intro z _; apply sumI_congr; intro z' _
    rw [sumI_mul_left, hInner]
  rw [hPush]
  -- Split the 5 terms across the 4-fold sum
  have hSum4_add : ∀ (F1 F2 : G → G → G → G → Int),
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' =>
        F1 x x' z z' + F2 x x' z z')))) =
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' => F1 x x' z z')))) +
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' => F2 x x' z z')))) := by
    intro F1 F2
    rw [← sumI_add]; apply sumI_congr; intro x _
    rw [← sumI_add]; apply sumI_congr; intro x' _
    rw [← sumI_add]; apply sumI_congr; intro z _
    rw [← sumI_add]
  have hSum4_sub : ∀ (F1 F2 : G → G → G → G → Int),
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' =>
        F1 x x' z z' - F2 x x' z z')))) =
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' => F1 x x' z z')))) -
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' => F2 x x' z z')))) := by
    intro F1 F2
    rw [← sumI_sub]; apply sumI_congr; intro x _
    rw [← sumI_sub]; apply sumI_congr; intro x' _
    rw [← sumI_sub]; apply sumI_congr; intro z _
    rw [← sumI_sub]
  have hDist : ∀ x x' z z' : G,
      p x * p x' * r z * r z' *
        (4 * collI U q - 4 * autocorrI U q (sub x x') - 4 * autocorrI U q (sub z z') +
         2 * autocorrI U q (sub (add x z) (add x' z')) +
         2 * autocorrI U q (sub (add x' z) (add x z'))) =
      p x * p x' * r z * r z' * (4 * collI U q) -
      p x * p x' * r z * r z' * (4 * autocorrI U q (sub x x')) -
      p x * p x' * r z * r z' * (4 * autocorrI U q (sub z z')) +
      p x * p x' * r z * r z' * (2 * autocorrI U q (sub (add x z) (add x' z'))) +
      p x * p x' * r z * r z' * (2 * autocorrI U q (sub (add x' z) (add x z'))) := by
    intro x x' z z'
    simp only [Int.mul_add, Int.mul_sub]
  rw [sumI_congr (fun x _ => sumI_congr (fun x' _ => sumI_congr (fun z _ => sumI_congr (fun z' _ => hDist x x' z z'))))]
  rw [hSum4_add, hSum4_add, hSum4_sub, hSum4_sub]
  -- Helper: ∑_{u, u'} f(u) * f(u') = mass(f) * mass(f)
  have hMassSq : ∀ f : G → Int,
      sumI U.elems (fun u => sumI U.elems (fun u' => f u * f u')) = massI U f * massI U f := by
    intro f
    have h1 : ∀ u : G, sumI U.elems (fun u' => f u * f u') = f u * massI U f :=
      fun u => sumI_mul_left U.elems (f u) f
    rw [sumI_congr (fun u _ => h1 u), sumI_mul_right]; rfl
  -- Term 1: 4 * M_p^2 * M_r^2 * coll(q)
  have hT1 :
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' =>
        p x * p x' * r z * r z' * (4 * collI U q))))) =
      4 * (massI U p * massI U p * (massI U r * massI U r) * collI U q) := by
    have hInnerZ : ∀ x x' : G,
        sumI U.elems (fun z => sumI U.elems (fun z' => p x * p x' * r z * r z' * (4 * collI U q))) =
        p x * p x' * (4 * collI U q * (massI U r * massI U r)) := by
      intro x x'
      have e : ∀ z z' : G, p x * p x' * r z * r z' * (4 * collI U q) =
                           (p x * p x' * (4 * collI U q)) * (r z * r z') := fun z z' => by ac_rfl
      rw [sumI_congr (fun z _ => sumI_congr (fun z' _ => e z z'))]
      rw [sumI_congr (fun z _ => sumI_mul_left U.elems _ _), sumI_mul_left, hMassSq]
      ac_rfl
    rw [sumI_congr (fun x _ => sumI_congr (fun x' _ => hInnerZ x x'))]
    rw [sumI_congr (fun x _ => sumI_mul_right U.elems _ _), sumI_mul_right, hMassSq]
    ac_rfl
  -- Term 2: 4 * M_r^2 * coll(p ⊖ q)
  have hT2 :
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' =>
        p x * p x' * r z * r z' * (4 * autocorrI U q (sub x x')))))) =
      4 * (massI U r * massI U r * collI U (diffConvI U p q)) := by
    have hInnerZ : ∀ x x' : G,
        sumI U.elems (fun z => sumI U.elems (fun z' =>
          p x * p x' * r z * r z' * (4 * autocorrI U q (sub x x')))) =
        (4 * (massI U r * massI U r)) * (p x * p x' * autocorrI U q (sub x x')) := by
      intro x x'
      have e : ∀ z z' : G, p x * p x' * r z * r z' * (4 * autocorrI U q (sub x x')) =
                           (4 * (p x * p x' * autocorrI U q (sub x x'))) * (r z * r z') :=
        fun z z' => by ac_rfl
      rw [sumI_congr (fun z _ => sumI_congr (fun z' _ => e z z'))]
      rw [sumI_congr (fun z _ => sumI_mul_left U.elems _ _), sumI_mul_left, hMassSq]
      ac_rfl
    rw [sumI_congr (fun x _ => sumI_congr (fun x' _ => hInnerZ x x'))]
    rw [sumI_congr (fun x _ => sumI_mul_left U.elems _ _), sumI_mul_left, ← collI_diffConv_eq_autocorr]
    ac_rfl
  -- Term 3: 4 * M_p^2 * coll(q ⊖ r)
  have hT3 :
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' =>
        p x * p x' * r z * r z' * (4 * autocorrI U q (sub z z')))))) =
      4 * (massI U p * massI U p * collI U (diffConvI U q r)) := by
    have hInnerZ : ∀ x x' : G,
        sumI U.elems (fun z => sumI U.elems (fun z' =>
          p x * p x' * r z * r z' * (4 * autocorrI U q (sub z z')))) =
        (p x * p x') * (4 * collI U (diffConvI U r q)) := by
      intro x x'
      have e : ∀ z z' : G, p x * p x' * r z * r z' * (4 * autocorrI U q (sub z z')) =
                           (p x * p x' * 4) * (r z * r z' * autocorrI U q (sub z z')) :=
        fun z z' => by ac_rfl
      rw [sumI_congr (fun z _ => sumI_congr (fun z' _ => e z z'))]
      rw [sumI_congr (fun z _ => sumI_mul_left U.elems _ _), sumI_mul_left, ← collI_diffConv_eq_autocorr]
      ac_rfl
    rw [sumI_congr (fun x _ => sumI_congr (fun x' _ => hInnerZ x x'))]
    rw [sumI_congr (fun x _ => sumI_mul_right U.elems _ _), sumI_mul_right, hMassSq, collI_diffConv_comm U r q]
    ac_rfl
  -- Term 4: 2 * coll(p ⊖ q ⊖ r)
  have hT4 :
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' =>
        p x * p x' * r z * r z' * (2 * autocorrI U q (sub (add x z) (add x' z'))))))) =
      2 * collI U (diffConvI U (diffConvI U p q) r) := by
    rw [collI_triple_diffConv_eq_autocorr]
    rw [← sumI_mul_left]; apply sumI_congr; intro x _
    rw [← sumI_mul_left]; apply sumI_congr; intro x' _
    rw [← sumI_mul_left]; apply sumI_congr; intro z _
    rw [← sumI_mul_left]; apply sumI_congr; intro z' _
    ac_rfl
  -- Term 5: swap x ↔ x' to see Term 5 = Term 4!
  have hT5 :
      sumI U.elems (fun x => sumI U.elems (fun x' => sumI U.elems (fun z => sumI U.elems (fun z' =>
        p x * p x' * r z * r z' * (2 * autocorrI U q (sub (add x' z) (add x z'))))))) =
      2 * collI U (diffConvI U (diffConvI U p q) r) := by
    rw [sumI_comm U.elems U.elems]
    rw [← hT4]
    apply sumI_congr; intro x _; apply sumI_congr; intro x' _
    apply sumI_congr; intro z _; apply sumI_congr; intro z' _
    ac_rfl
  rw [hT1, hT2, hT3, hT4, hT5]
  omega

/-! ### Section 4: Universal Theorems on ALL Finite Abelian Groups G -/

/-- **THEOREM A (Universal Strengthened Abelian Tsallis-2 Ruzsa Triangle Inequality)**:
    For EVERY finite abelian group `(G, U)` and ALL nonnegative weights `pX, pY, pZ : G → Nat`:
      `M_Z^2 * L_2(X - Y) + M_X^2 * L_2(Y - Z) ≤ M_X^2 * M_Z^2 * L_2(Y) + L_2(X - Y - Z)`,
    i.e., `‖p_{X-Y}‖_2^2 + ‖p_{Y-Z}‖_2^2 ≤ ‖p_Y‖_2^2 + ‖p_{X-Y-Z}‖_2^2`.
    100% physical-space, choice-free, Init-only, valid for ALL finite abelian groups `G`! -/
theorem tsallis2_ruzsa_triangle_strengthened_general (U : FinGroupEnum G) (pX pY pZ : G → Nat) :
    (massN U pZ) ^ 2 * collN U (diffConvN U pX pY) +
    (massN U pX) ^ 2 * collN U (diffConvN U pY pZ) ≤
    (massN U pX) ^ 2 * (massN U pZ) ^ 2 * collN U pY +
    collN U (diffConvN U (diffConvN U pX pY) pZ) := by
  let fX : G → Int := fun x => (pX x : Int)
  let fY : G → Int := fun x => (pY x : Int)
  let fZ : G → Int := fun x => (pZ x : Int)
  have hNonneg : 0 ≤ dirichlet2D U fX fY fZ :=
    dirichlet2D_nonneg U fX fY fZ (fun x => Int.natCast_nonneg _) (fun z => Int.natCast_nonneg _)
  rw [dirichlet2D_eq_gap] at hNonneg
  have hGap :
      massI U fZ * massI U fZ * collI U (diffConvI U fX fY) +
      massI U fX * massI U fX * collI U (diffConvI U fY fZ) ≤
      massI U fX * massI U fX * (massI U fZ * massI U fZ) * collI U fY +
      collI U (diffConvI U (diffConvI U fX fY) fZ) := by omega
  have hCXY : collI U (diffConvI U fX fY) = (collN U (diffConvN U pX pY) : Int) := by
    rw [← collI_ofNat]; unfold collI; apply sumI_congr; intro w _; rw [diffConvI_ofNat]
  have hCYZ : collI U (diffConvI U fY fZ) = (collN U (diffConvN U pY pZ) : Int) := by
    rw [← collI_ofNat]; unfold collI; apply sumI_congr; intro w _; rw [diffConvI_ofNat]
  have hCXYZ : collI U (diffConvI U (diffConvI U fX fY) fZ) =
               (collN U (diffConvN U (diffConvN U pX pY) pZ) : Int) := by
    rw [← collI_ofNat]; unfold collI; apply sumI_congr; intro w _
    have hD : diffConvI U (diffConvI U fX fY) fZ w =
              (diffConvN U (diffConvN U pX pY) pZ w : Int) := by
      have heq : diffConvI U fX fY = (fun u => (diffConvN U pX pY u : Int)) := by
        funext u; exact diffConvI_ofNat U pX pY u
      rw [heq]
      exact diffConvI_ofNat U (diffConvN U pX pY) pZ w
    rw [hD]
  rw [massI_ofNat, massI_ofNat, collI_ofNat, hCXY, hCYZ, hCXYZ] at hGap
  have hCast :
      (((massN U pZ) ^ 2 * collN U (diffConvN U pX pY) +
        (massN U pX) ^ 2 * collN U (diffConvN U pY pZ) : Nat) : Int) ≤
      (((massN U pX) ^ 2 * (massN U pZ) ^ 2 * collN U pY +
        collN U (diffConvN U (diffConvN U pX pY) pZ) : Nat) : Int) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    push_cast
    exact hGap
  exact Int.ofNat_le.mp hCast

/-- **THEOREM B (Universal Triple-to-Pair Collision Contraction via 1D Dirichlet Energy)**:
    For EVERY finite abelian group `(G, U)`:
      `L_2(X - Y - Z) ≤ M_Y^2 * L_2(X - Z)`,
    i.e., `‖p_{X-Y-Z}‖_2^2 ≤ ‖p_{X-Z}‖_2^2`. -/
theorem collN_triple_le_pair (U : FinGroupEnum G) (pX pY pZ : G → Nat) :
    collN U (diffConvN U (diffConvN U pX pY) pZ) ≤
    (massN U pY) ^ 2 * collN U (diffConvN U pX pZ) := by
  let fX : G → Int := fun x => (pX x : Int)
  let fY : G → Int := fun x => (pY x : Int)
  let fZ : G → Int := fun x => (pZ x : Int)
  have h1D : 0 ≤ dirichlet1D U fY (addConvI U fX fZ) :=
    dirichlet1D_nonneg U fY (addConvI U fX fZ) (fun y => Int.natCast_nonneg _)
  rw [dirichlet1D_eq_gap] at h1D
  have hGap : collI U (diffConvI U (addConvI U fX fZ) fY) ≤
              massI U fY * massI U fY * collI U (addConvI U fX fZ) := by omega
  have hEqL : collI U (diffConvI U (diffConvI U fX fY) fZ) =
              collI U (diffConvI U (addConvI U fX fZ) fY) := by
    rw [collI_diffConv_eq_addConv]
    unfold collI; apply sumI_congr; intro w _
    rw [addConvI_diffConv_eq_diffConv_addConv]
  rw [← hEqL, ← collI_diffConv_eq_addConv U fX fZ] at hGap
  have hCXYZ : collI U (diffConvI U (diffConvI U fX fY) fZ) =
               (collN U (diffConvN U (diffConvN U pX pY) pZ) : Int) := by
    rw [← collI_ofNat]; unfold collI; apply sumI_congr; intro w _
    have heq : diffConvI U fX fY = (fun u => (diffConvN U pX pY u : Int)) := by
      funext u; exact diffConvI_ofNat U pX pY u
    rw [heq, diffConvI_ofNat]
  have hCXZ : collI U (diffConvI U fX fZ) = (collN U (diffConvN U pX pZ) : Int) := by
    rw [← collI_ofNat]; unfold collI; apply sumI_congr; intro w _; rw [diffConvI_ofNat]
  rw [massI_ofNat, hCXYZ, hCXZ] at hGap
  have hCast :
      ((collN U (diffConvN U (diffConvN U pX pY) pZ) : Nat) : Int) ≤
      (((massN U pY) ^ 2 * collN U (diffConvN U pX pZ) : Nat) : Int) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    push_cast
    exact hGap
  exact Int.ofNat_le.mp hCast

/-- **THEOREM C (Universal Abelian Two-Step Tsallis-2 Ruzsa Triangle Chain)**:
    For EVERY finite abelian group `(G, U)` and ALL distributions `pX, pY, pZ`:
      `‖p_{X-Y}‖_2^2 + ‖p_{Y-Z}‖_2^2 ≤ ‖p_Y‖_2^2 + ‖p_{X-Y-Z}‖_2^2 ≤ ‖p_Y‖_2^2 + ‖p_{X-Z}‖_2^2`. -/
theorem tsallis2_ruzsa_triangle_general (U : FinGroupEnum G) (pX pY pZ : G → Nat) :
    (massN U pZ) ^ 2 * collN U (diffConvN U pX pY) +
    (massN U pX) ^ 2 * collN U (diffConvN U pY pZ) ≤
    (massN U pX) ^ 2 * (massN U pZ) ^ 2 * collN U pY +
    (massN U pY) ^ 2 * collN U (diffConvN U pX pZ) :=
  Nat.le_trans (tsallis2_ruzsa_triangle_strengthened_general U pX pY pZ)
    (Nat.add_le_add_left (collN_triple_le_pair U pX pY pZ) _)

/-- **THEOREM D (Exact Full Physical-Space 1D + 2D Dirichlet Decomposition of Tsallis-2 Deficit)**:
    For EVERY finite abelian group `(G, U)`:
      `4 * (M_X^2*M_Z^2*L_2(Y) + M_Y^2*L_2(X-Z) - M_Z^2*L_2(X-Y) - M_X^2*L_2(Y-Z))`
      `= D_2(pX, pY, pZ) + 2 * D_1(pY, pX ⊕ pZ)`. -/
theorem tsallis2_full_dirichlet_decomposition (U : FinGroupEnum G) (pX pY pZ : G → Int) :
    4 * (massI U pX * massI U pX * (massI U pZ * massI U pZ) * collI U pY +
         massI U pY * massI U pY * collI U (diffConvI U pX pZ) -
         massI U pZ * massI U pZ * collI U (diffConvI U pX pY) -
         massI U pX * massI U pX * collI U (diffConvI U pY pZ)) =
    dirichlet2D U pX pY pZ + 2 * dirichlet1D U pY (addConvI U pX pZ) := by
  rw [dirichlet2D_eq_gap, dirichlet1D_eq_gap]
  have hEqL : collI U (diffConvI U (diffConvI U pX pY) pZ) =
              collI U (diffConvI U (addConvI U pX pZ) pY) := by
    rw [collI_diffConv_eq_addConv]
    unfold collI; apply sumI_congr; intro w _
    rw [addConvI_diffConv_eq_diffConv_addConv]
  rw [hEqL, collI_diffConv_eq_addConv U pX pZ]
  omega

/-! ### Section 5: Universal Sharp `N / (2√N - 1)` Rényi-2 Ceiling on ALL Finite Abelian Groups -/

/-- Pure `Nat` elementary helpers: `2*a*b ≤ a^2 + b^2`, `4*a*b ≤ (a + b)^2`,
    and Cauchy-Schwarz `(∑ f)^2 ≤ |U| * ∑ f^2`. -/
theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · have hsub : b = a + (b - a) := (Nat.add_sub_of_le h).symm
    have hmul : b * b = a * a + 2 * (a * (b - a)) + (b - a) * (b - a) := by
      conv => lhs; rw [hsub]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (b - a) a]; omega
    have hprod : a * b = a * a + a * (b - a) := by
      conv => lhs; rw [hsub]; rw [Nat.mul_add]
    omega
  · have h' : b ≤ a := Nat.le_of_not_le h
    have hsub : a = b + (a - b) := (Nat.add_sub_of_le h').symm
    have hmul : a * a = b * b + 2 * (b * (a - b)) + (a - b) * (a - b) := by
      conv => lhs; rw [hsub]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (a - b) b]; omega
    have hprod : a * b = b * b + b * (a - b) := by
      conv => lhs; rw [hsub]; rw [Nat.add_mul, Nat.mul_comm (a - b) b]
    omega

theorem four_mul_le_add_sq (a b : Nat) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have h2 := two_mul_le_sq_add_sq a b
  have hsq : (a + b) ^ 2 = a * a + b * b + 2 * (a * b) := by
    rw [Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
    omega
  omega

theorem cauchy_schwarz_one_list (l : List α) (f : α → Nat) :
    (sumN l f) ^ 2 ≤ l.length * sumN l (fun x => f x * f x) := by
  have hdouble :
      2 * (sumN l f * sumN l f) ≤ 2 * (l.length * sumN l (fun x => f x * f x)) := by
    have hL : 2 * (sumN l f * sumN l f) = sumN l (fun x => sumN l (fun y => 2 * (f x * f y))) := by
      have h1 : sumN l f * sumN l f = sumN l (fun x => sumN l (fun y => f x * f y)) := by
        rw [← sumN_mul_right]
        apply sumN_congr; intro x _
        rw [← sumN_mul_left]
      rw [h1, ← sumN_mul_left]
      apply sumN_congr; intro x _
      rw [← sumN_mul_left]
    have hR : 2 * (l.length * sumN l (fun x => f x * f x)) =
              sumN l (fun x => sumN l (fun y => f x * f x + f y * f y)) := by
      have hA : l.length * sumN l (fun x => f x * f x) =
                sumN l (fun x => sumN l (fun _ => f x * f x)) := by
        have : ∀ x : α, sumN l (fun _ => f x * f x) = l.length * (f x * f x) :=
          fun x => sumN_const l (f x * f x)
        rw [sumN_congr (fun x _ => this x), sumN_mul_left]
      have hB : l.length * sumN l (fun x => f x * f x) =
                sumN l (fun _ => sumN l (fun y => f y * f y)) := by
        rw [sumN_const]
      have h2 : 2 * (l.length * sumN l (fun x => f x * f x)) =
                l.length * sumN l (fun x => f x * f x) + l.length * sumN l (fun x => f x * f x) := by omega
      rw [h2]
      conv => lhs; arg 1; rw [hA]
      conv => lhs; arg 2; rw [hB]
      rw [← sumN_add]
      apply sumN_congr; intro x _
      rw [← sumN_add]
    rw [hL, hR]
    exact sumN_le_sumN (fun x _ => sumN_le_sumN (fun y _ => two_mul_le_sq_add_sq (f x) (f y)))
  have hsq : (sumN l f) ^ 2 = sumN l f * sumN l f := by simp [Nat.pow_succ]
  rw [hsq]; omega

/-- Pure `Nat` subadditivity & contraction needed for the sharp ceiling. -/
theorem sumN_sq_le_sq_sumN (l : List α) (f : α → Nat) :
    sumN l (fun x => f x * f x) ≤ sumN l f * sumN l f := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [sumN_cons, Nat.add_mul, Nat.mul_add]; omega

theorem diffConvN_mass (U : FinGroupEnum G) (p q : G → Nat) :
    massN U (diffConvN U p q) = massN U p * massN U q := by
  have hI : massI U (diffConvI U (fun x => (p x : Int)) (fun x => (q x : Int))) =
            massI U (fun x => (p x : Int)) * massI U (fun x => (q x : Int)) := by
    unfold massI diffConvI
    rw [sumI_comm]
    calc sumI U.elems (fun x => sumI U.elems (fun w => (p x : Int) * (q (sub x w) : Int)))
        = sumI U.elems (fun x => (p x : Int) * sumI U.elems (fun w => (q (sub x w) : Int))) :=
            sumI_congr (fun x _ => sumI_mul_left U.elems _ _)
      _ = sumI U.elems (fun x => (p x : Int) * sumI U.elems (fun w => (q w : Int))) :=
            sumI_congr (fun x _ => by rw [sumI_shift_sub_left U x (fun w => (q w : Int))])
      _ = sumI U.elems (fun x => (p x : Int)) * sumI U.elems (fun w => (q w : Int)) :=
            sumI_mul_right U.elems _ _
  have hL : massI U (diffConvI U (fun x => (p x : Int)) (fun x => (q x : Int))) =
            (massN U (diffConvN U p q) : Int) := by
    rw [← massI_ofNat]; unfold massI; apply sumI_congr; intro w _; rw [diffConvI_ofNat]
  rw [hL, massI_ofNat, massI_ofNat] at hI
  exact Int.ofNat.inj (by simpa using hI)

theorem renyi2_subadd_general (U : FinGroupEnum G) (p q : G → Nat) :
    collN U p * collN U q ≤ collN U (diffConvN U p q) := by
  have h1 : (collN U p * collN U q : Int) =
      sumI U.elems (fun w => sumI U.elems (fun x => ((p x * q (sub x w)) * (p x * q (sub x w)) : Nat))) := by
    rw [← collI_ofNat, ← collI_ofNat]
    unfold collI
    rw [sumI_comm]
    calc sumI U.elems (fun x => (p x : Int) * (p x : Int)) *
         sumI U.elems (fun y => (q y : Int) * (q y : Int))
        = sumI U.elems (fun x => ((p x : Int) * (p x : Int)) *
            sumI U.elems (fun y => (q y : Int) * (q y : Int))) :=
            (sumI_mul_right U.elems _ _).symm
      _ = sumI U.elems (fun x => ((p x : Int) * (p x : Int)) *
            sumI U.elems (fun w => (q (sub x w) : Int) * (q (sub x w) : Int))) :=
            sumI_congr (fun x _ => by rw [sumI_shift_sub_left U x (fun y => (q y : Int) * (q y : Int))])
      _ = sumI U.elems (fun x => sumI U.elems (fun w =>
            ((p x : Int) * (p x : Int)) * ((q (sub x w) : Int) * (q (sub x w) : Int)))) :=
            sumI_congr (fun x _ => (sumI_mul_left U.elems _ _).symm)
      _ = sumI U.elems (fun x => sumI U.elems (fun w =>
            ((p x * q (sub x w)) * (p x * q (sub x w)) : Nat))) := by
            apply sumI_congr; intro x _; apply sumI_congr; intro w _
            push_cast; ac_rfl
  have h1N : collN U p * collN U q =
      sumN U.elems (fun w => sumN U.elems (fun x => (p x * q (sub x w)) * (p x * q (sub x w)))) := by
    have hRHS :
        sumI U.elems (fun w => sumI U.elems (fun x => ((p x * q (sub x w)) * (p x * q (sub x w)) : Nat))) =
        (sumN U.elems (fun w => sumN U.elems (fun x => (p x * q (sub x w)) * (p x * q (sub x w)))) : Int) := by
      rw [← sumI_ofNat]
      apply sumI_congr; intro w _
      exact sumI_ofNat U.elems _
    rw [hRHS] at h1
    exact Int.ofNat.inj h1
  rw [h1N]
  unfold collN diffConvN
  exact sumN_le_sumN (fun w _ => sumN_sq_le_sq_sumN U.elems (fun x => p x * q (sub x w)))

theorem collN_contraction_left (U : FinGroupEnum G) (p q : G → Nat) :
    collN U (diffConvN U p q) ≤ (massN U q) ^ 2 * collN U p := by
  let fP : G → Int := fun x => (p x : Int)
  let fQ : G → Int := fun x => (q x : Int)
  have h1D : 0 ≤ dirichlet1D U fQ fP :=
    dirichlet1D_nonneg U fQ fP (fun y => Int.natCast_nonneg _)
  rw [dirichlet1D_eq_gap] at h1D
  have hGap : collI U (diffConvI U fP fQ) ≤ massI U fQ * massI U fQ * collI U fP := by omega
  have hC : collI U (diffConvI U fP fQ) = (collN U (diffConvN U p q) : Int) := by
    rw [← collI_ofNat]; unfold collI; apply sumI_congr; intro w _; rw [diffConvI_ofNat]
  rw [massI_ofNat, collI_ofNat, hC] at hGap
  have hCast : ((collN U (diffConvN U p q) : Nat) : Int) ≤ (((massN U q) ^ 2 * collN U p : Nat) : Int) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; push_cast; exact hGap
  exact Int.ofNat_le.mp hCast

theorem collN_diffConv_comm (U : FinGroupEnum G) (p q : G → Nat) :
    collN U (diffConvN U p q) = collN U (diffConvN U q p) := by
  let fP : G → Int := fun x => (p x : Int)
  let fQ : G → Int := fun x => (q x : Int)
  have h := collI_diffConv_comm U fP fQ
  have hL : collI U (diffConvI U fP fQ) = (collN U (diffConvN U p q) : Int) := by
    rw [← collI_ofNat]; unfold collI; apply sumI_congr; intro w _; rw [diffConvI_ofNat]
  have hR : collI U (diffConvI U fQ fP) = (collN U (diffConvN U q p) : Int) := by
    rw [← collI_ofNat]; unfold collI; apply sumI_congr; intro w _; rw [diffConvI_ofNat]
  rw [hL, hR] at h
  exact Int.ofNat.inj h

theorem collN_contraction_right (U : FinGroupEnum G) (p q : G → Nat) :
    collN U (diffConvN U p q) ≤ (massN U p) ^ 2 * collN U q := by
  rw [collN_diffConv_comm U p q]
  exact collN_contraction_left U q p

/-- **Master Pure-`Nat` Algebraic Lemma for the Sharp `N / (2√N - 1)` Ceiling**:
    Proved via two exact 1-line factorized identities (zero division, zero square roots):
      (1) `d*(N*c + M)^2 - N*M*(c + d)^2 = (N*d - M)*(N*c^2 - M*d) ≥ 0`
      (2) `M*d*(N*Q + P)^2 - d^2*P*(N*c + M)^2 = (M*d - P)*(N^2*Q^2 - M*d*P) ≥ 0`. -/
theorem sharp_ceiling_algebra {N a b c d M : Nat}
    (hNc : M ≤ N * c)
    (hNd : M ≤ N * d)
    (hTrunc : a * b ≤ M * d)
    (hTsallis : a + b ≤ c + d)
    (hCond : c ≤ d → a * b ≤ c * d) :
    4 * N * (a * b) ^ 2 ≤ (N * (c * d) + a * b) ^ 2 := by
  let P := a * b
  let Q := c * d
  have hsq : ∀ x : Nat, x ^ 2 = x * x := fun x => by simp [Nat.pow_succ]
  by_cases hPQ : P ≤ Q
  · have h1 : 4 * N * (P * P) ≤ 4 * ((N * Q) * P) := by
      have eL : 4 * N * (P * P) = (4 * N * P) * P := by ac_rfl
      have eR : 4 * ((N * Q) * P) = (4 * N * P) * Q := by ac_rfl
      rw [eL, eR]
      exact Nat.mul_le_mul_left _ hPQ
    have h2 := four_mul_le_add_sq (N * Q) P
    rw [hsq]
    exact Nat.le_trans h1 h2
  · have hQltP : Q < P := Nat.lt_of_not_le hPQ
    have hd_le_c : d ≤ c := by
      by_cases hcd : c ≤ d
      · exact absurd (hCond hcd) hPQ
      · exact Nat.le_of_not_le hcd
    have hd_pos : 0 < d := by
      by_cases hd0 : d = 0
      · subst hd0; simp only [Nat.mul_zero] at hTrunc; omega
      · omega
    have hM_pos : 0 < M := by
      by_cases hM0 : M = 0
      · subst hM0; simp only [Nat.zero_mul] at hTrunc; omega
      · omega
    have hMd_pos : 0 < M * d := Nat.mul_pos hM_pos hd_pos
    -- Step 1: 4 * P ≤ (c + d)^2
    have hAMGM : 4 * P ≤ (c + d) ^ 2 :=
      Nat.le_trans (four_mul_le_add_sq a b) (Nat.pow_le_pow_left hTsallis 2)
    -- Step 2: N * M * (c + d)^2 ≤ d * (N * c + M)^2
    -- Factorized proof in Int: d*(N*c + M)^2 - N*M*(c + d)^2 = (N*d - M)*(N*c^2 - M*d) ≥ 0!
    have hId1 : N * M * (c + d) ^ 2 ≤ d * (N * c + M) ^ 2 := by
      have hF1 : M ≤ N * d := hNd
      have hF2 : M * d ≤ N * (c * c) := by
        calc M * d ≤ (N * d) * d := Nat.mul_le_mul_right d hNd
          _ = N * (d * d) := by ac_rfl
          _ ≤ N * (c * c) := Nat.mul_le_mul_left N (Nat.mul_le_mul hd_le_c hd_le_c)
      have hInt :
          (((N * M * (c + d) ^ 2 : Nat) : Int)) ≤ (((d * (N * c + M) ^ 2 : Nat) : Int)) := by
        have hNonneg :
            0 ≤ ((N * d : Int) - (M : Int)) * ((N * (c * c) : Int) - (M * d : Int)) :=
          int_mul_nonneg_c
            (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hF1))
            (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hF2))
        have hEq :
            (((d * (N * c + M) ^ 2 : Nat) : Int)) - (((N * M * (c + d) ^ 2 : Nat) : Int)) =
            ((N * d : Int) - (M : Int)) * ((N * (c * c) : Int) - (M * d : Int)) := by
          simp only [hsq]
          push_cast
          simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
          have e1 : (d : Int) * ((N : Int) * (c : Int) * ((N : Int) * (c : Int))) =
                    (N : Int) * (d : Int) * ((N : Int) * ((c : Int) * (c : Int))) := by ac_rfl
          have e2 : (d : Int) * ((N : Int) * (c : Int) * (M : Int)) =
                    (N : Int) * (M : Int) * ((c : Int) * (d : Int)) := by ac_rfl
          have e3 : (d : Int) * ((M : Int) * ((N : Int) * (c : Int))) =
                    (N : Int) * (M : Int) * ((d : Int) * (c : Int)) := by ac_rfl
          have e4 : (d : Int) * ((M : Int) * (M : Int)) =
                    (M : Int) * ((M : Int) * (d : Int)) := by ac_rfl
          have e5 : (N : Int) * (M : Int) * ((c : Int) * (c : Int)) =
                    (M : Int) * ((N : Int) * ((c : Int) * (c : Int))) := by ac_rfl
          have e6 : (N : Int) * (M : Int) * ((d : Int) * (d : Int)) =
                    (N : Int) * (d : Int) * ((M : Int) * (d : Int)) := by ac_rfl
          rw [e1, e2, e3, e4, e5, e6]
          have ec : (d : Int) * (c : Int) = (c : Int) * (d : Int) := Int.mul_comm ..
          rw [ec]
          omega
        omega
      exact Int.ofNat_le.mp hInt
    -- Step 3: d^2 * P * (N * c + M)^2 ≤ M * d * (N * Q + P)^2
    -- Factorized proof in Int: M*d*(N*Q + P)^2 - d^2*P*(N*c + M)^2 = (M*d - P)*(N^2*Q^2 - M*d*P) ≥ 0!
    have hId2 : d * d * P * (N * c + M) ^ 2 ≤ M * d * (N * Q + P) ^ 2 := by
      have hG1 : P ≤ M * d := hTrunc
      have hG2 : M * d * P ≤ (N * Q) * (N * Q) := by
        have hM2 : M * d ≤ N * Q := by
          calc M * d ≤ (N * c) * d := Nat.mul_le_mul_right d hNc
            _ = N * Q := by dsimp only [Q]; ac_rfl
        calc M * d * P ≤ (M * d) * (M * d) := Nat.mul_le_mul_left (M * d) hTrunc
          _ ≤ (N * Q) * (N * Q) := Nat.mul_le_mul hM2 hM2
      have hInt :
          (((d * d * P * (N * c + M) ^ 2 : Nat) : Int)) ≤
          (((M * d * (N * Q + P) ^ 2 : Nat) : Int)) := by
        have hNonneg :
            0 ≤ ((M * d : Int) - (P : Int)) * (((N * Q) * (N * Q) : Int) - (M * d * P : Int)) :=
          int_mul_nonneg_c
            (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hG1))
            (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hG2))
        have hEq :
            (((M * d * (N * Q + P) ^ 2 : Nat) : Int)) -
            (((d * d * P * (N * c + M) ^ 2 : Nat) : Int)) =
            ((M * d : Int) - (P : Int)) * (((N * Q) * (N * Q) : Int) - (M * d * P : Int)) := by
          simp only [hsq, Q]
          push_cast
          simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
          have f1 : (M : Int) * (d : Int) * ((N : Int) * ((c : Int) * (d : Int)) * ((N : Int) * ((c : Int) * (d : Int)))) =
                    (M : Int) * (d : Int) * ((N : Int) * ((c : Int) * (d : Int)) * ((N : Int) * ((c : Int) * (d : Int)))) := rfl
          have f2 : (d : Int) * (d : Int) * (P : Int) * ((N : Int) * (c : Int) * ((N : Int) * (c : Int))) =
                    (P : Int) * ((N : Int) * ((c : Int) * (d : Int)) * ((N : Int) * ((c : Int) * (d : Int)))) := by ac_rfl
          have f3 : (d : Int) * (d : Int) * (P : Int) * ((N : Int) * (c : Int) * (M : Int)) =
                    (M : Int) * (d : Int) * ((N : Int) * ((c : Int) * (d : Int)) * (P : Int)) := by ac_rfl
          have f4 : (d : Int) * (d : Int) * (P : Int) * ((M : Int) * ((N : Int) * (c : Int))) =
                    (M : Int) * (d : Int) * ((P : Int) * ((N : Int) * ((c : Int) * (d : Int)))) := by ac_rfl
          have f5 : (d : Int) * (d : Int) * (P : Int) * ((M : Int) * (M : Int)) =
                    (M : Int) * (d : Int) * ((M : Int) * (d : Int) * (P : Int)) := by ac_rfl
          have f6 : (M : Int) * (d : Int) * ((P : Int) * (P : Int)) =
                    (P : Int) * ((M : Int) * (d : Int) * (P : Int)) := by ac_rfl
          rw [f2, f3, f4, f5, f6]
          omega
        omega
      exact Int.ofNat_le.mp hInt
    -- Step 4: Chain: (M*d) * (4*N*P^2) ≤ d^2*P*(N*c+M)^2 ≤ (M*d) * (N*Q+P)^2 and cancel M*d > 0!
    have hChain : (M * d) * (4 * N * P ^ 2) ≤ (M * d) * (N * Q + P) ^ 2 := by
      calc (M * d) * (4 * N * P ^ 2)
          = d * P * (N * M * (4 * P)) := by rw [hsq P]; ac_rfl
        _ ≤ d * P * (N * M * (c + d) ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hAMGM)
        _ ≤ d * P * (d * (N * c + M) ^ 2) := Nat.mul_le_mul_left _ hId1
        _ = d * d * P * (N * c + M) ^ 2 := by ac_rfl
        _ ≤ (M * d) * (N * Q + P) ^ 2 := hId2
    exact Nat.le_of_mul_le_mul_left hChain hMd_pos

/-- **THEOREM E (Universal AM-GM Rényi-2 Quasi-Triangle on ALL Finite Abelian Groups G)**:
    Directly from `tsallis2_ruzsa_triangle_general`:
      `4 * M_X^2 * M_Z^2 * L_2(X-Y) * L_2(Y-Z) ≤ (M_X^2 * M_Z^2 * L_2(Y) + M_Y^2 * L_2(X-Z))^2`. -/
theorem renyi2_quasi_triangle_general (U : FinGroupEnum G) (pX pY pZ : G → Nat) :
    4 * ((massN U pZ) ^ 2 * collN U (diffConvN U pX pY) *
         ((massN U pX) ^ 2 * collN U (diffConvN U pY pZ))) ≤
    ((massN U pX) ^ 2 * (massN U pZ) ^ 2 * collN U pY +
     (massN U pY) ^ 2 * collN U (diffConvN U pX pZ)) ^ 2 :=
  Nat.le_trans (four_mul_le_add_sq _ _)
    (Nat.pow_le_pow_left (tsallis2_ruzsa_triangle_general U pX pY pZ) 2)

/-- **THEOREM F (Universal Sharp `|G| / (2√|G| - 1)` Rényi-2 Ceiling on ALL Finite Abelian Groups G)**:
    For EVERY finite abelian group `(G, U)` of order `N = U.order` and ALL `pX, pY, pZ : G → Nat`:
      `4 * N * (L_2(X-Y) * L_2(Y-Z))^2 ≤ (N * M_Y^2 * L_2(X-Z) * L_2(Y) + L_2(X-Y) * L_2(Y-Z))^2`,
    which is algebraically equivalent (for positive masses) to the sharp universal ceiling
      `R_2(X, Y, Z) ≤ |G| / (2 * √|G| - 1) ~ (1/2) * √|G|`. -/
theorem renyi2_sharp_universal_ceiling_general (U : FinGroupEnum G) (pX pY pZ : G → Nat) :
    4 * U.order * (collN U (diffConvN U pX pY) * collN U (diffConvN U pY pZ)) ^ 2 ≤
    (U.order * ((massN U pY) ^ 2 * collN U (diffConvN U pX pZ) * collN U pY) +
     collN U (diffConvN U pX pY) * collN U (diffConvN U pY pZ)) ^ 2 := by
  let mx := massN U pX
  let my := massN U pY
  let mz := massN U pZ
  let a := mz ^ 2 * collN U (diffConvN U pX pY)
  let b := mx ^ 2 * collN U (diffConvN U pY pZ)
  let c := mx ^ 2 * mz ^ 2 * collN U pY
  let d := my ^ 2 * collN U (diffConvN U pX pZ)
  let M := mx ^ 2 * my ^ 2 * mz ^ 2
  have hCS_Y : my ^ 2 ≤ U.order * collN U pY := cauchy_schwarz_one_list U.elems pY
  have hCS_XZ : (mx * mz) ^ 2 ≤ U.order * collN U (diffConvN U pX pZ) := by
    rw [← diffConvN_mass U pX pZ]
    exact cauchy_schwarz_one_list U.elems (diffConvN U pX pZ)
  have hNc : M ≤ U.order * c := by
    calc M = (mx ^ 2 * mz ^ 2) * my ^ 2 := by dsimp only [M]; ac_rfl
      _ ≤ (mx ^ 2 * mz ^ 2) * (U.order * collN U pY) := Nat.mul_le_mul_left _ hCS_Y
      _ = U.order * c := by dsimp only [c]; ac_rfl
  have hNd : M ≤ U.order * d := by
    calc M = my ^ 2 * (mx * mz) ^ 2 := by dsimp only [M]; rw [Nat.mul_pow]; ac_rfl
      _ ≤ my ^ 2 * (U.order * collN U (diffConvN U pX pZ)) := Nat.mul_le_mul_left _ hCS_XZ
      _ = U.order * d := by dsimp only [d]; ac_rfl
  have hTrunc : a * b ≤ M * d := by
    have h1 := collN_contraction_left U pX pY
    have h2 := collN_contraction_right U pY pZ
    have h3 := renyi2_subadd_general U pX pZ
    calc a * b
        = (mx ^ 2 * mz ^ 2) * (collN U (diffConvN U pX pY) * collN U (diffConvN U pY pZ)) := by
            dsimp only [a, b]; ac_rfl
      _ ≤ (mx ^ 2 * mz ^ 2) * ((my ^ 2 * collN U pX) * (my ^ 2 * collN U pZ)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = (mx ^ 2 * my ^ 2 * mz ^ 2 * my ^ 2) * (collN U pX * collN U pZ) := by ac_rfl
      _ ≤ (mx ^ 2 * my ^ 2 * mz ^ 2 * my ^ 2) * collN U (diffConvN U pX pZ) :=
            Nat.mul_le_mul_left _ h3
      _ = M * d := by dsimp only [M, d]; ac_rfl
  have hTsallis : a + b ≤ c + d := tsallis2_ruzsa_triangle_general U pX pY pZ
  have hCond : c ≤ d → a * b ≤ c * d := by
    intro hcd
    have h1 := collN_contraction_right U pX pY
    have h2 := collN_contraction_left U pY pZ
    calc a * b
        = (mx ^ 2 * mz ^ 2) * (collN U (diffConvN U pX pY) * collN U (diffConvN U pY pZ)) := by
            dsimp only [a, b]; ac_rfl
      _ ≤ (mx ^ 2 * mz ^ 2) * ((mx ^ 2 * collN U pY) * (mz ^ 2 * collN U pY)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = c * c := by dsimp only [c]; ac_rfl
      _ ≤ c * d := Nat.mul_le_mul_left c hcd
  have hMaster := sharp_ceiling_algebra hNc hNd hTrunc hTsallis hCond
  -- Factor out K = (mx^2 * mz^2)^2 from both sides!
  let K := mx ^ 2 * mz ^ 2
  have hAB : a * b = K * (collN U (diffConvN U pX pY) * collN U (diffConvN U pY pZ)) := by
    dsimp only [a, b, K]; ac_rfl
  have hCD : c * d = K * (my ^ 2 * collN U (diffConvN U pX pZ) * collN U pY) := by
    dsimp only [c, d, K]; ac_rfl
  rw [hAB, hCD] at hMaster
  by_cases hK : K = 0
  · -- If mx = 0 or mz = 0, then diffConv(pX, pY) or diffConv(pY, pZ) is identically 0!
    have hZero : collN U (diffConvN U pX pY) * collN U (diffConvN U pY pZ) = 0 := by
      have hmxz : mx = 0 ∨ mz = 0 := by
        have h1 : mx ^ 2 = 0 ∨ mz ^ 2 = 0 := Nat.mul_eq_zero.mp hK
        rcases h1 with h1 | h1
        · have h2 : mx * mx = 0 := by simpa [Nat.pow_succ] using h1
          exact Or.inl ((Nat.mul_eq_zero.mp h2).elim id id)
        · have h2 : mz * mz = 0 := by simpa [Nat.pow_succ] using h1
          exact Or.inr ((Nat.mul_eq_zero.mp h2).elim id id)
      rcases hmxz with hmx0 | hmz0
      · have hL := collN_contraction_right U pX pY
        have h0 : collN U (diffConvN U pX pY) = 0 := by
          have : collN U (diffConvN U pX pY) ≤ 0 := by simpa [mx, hmx0] using hL
          omega
        simp [h0]
      · have hR := collN_contraction_left U pY pZ
        have h0 : collN U (diffConvN U pY pZ) = 0 := by
          have : collN U (diffConvN U pY pZ) ≤ 0 := by simpa [mz, hmz0] using hR
          omega
        simp [h0]
    rw [hZero]
    simp
  · have hK2pos : 0 < K ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hK)
    have hL : 4 * U.order * (K * (collN U (diffConvN U pX pY) * collN U (diffConvN U pY pZ))) ^ 2 =
              K ^ 2 * (4 * U.order * (collN U (diffConvN U pX pY) * collN U (diffConvN U pY pZ)) ^ 2) := by
      rw [Nat.mul_pow]; ac_rfl
    have hR : (U.order * (K * (my ^ 2 * collN U (diffConvN U pX pZ) * collN U pY)) +
               K * (collN U (diffConvN U pX pY) * collN U (diffConvN U pY pZ))) ^ 2 =
              K ^ 2 * (U.order * (my ^ 2 * collN U (diffConvN U pX pZ) * collN U pY) +
                       collN U (diffConvN U pX pY) * collN U (diffConvN U pY pZ)) ^ 2 := by
      have hfac : U.order * (K * (my ^ 2 * collN U (diffConvN U pX pZ) * collN U pY)) +
                  K * (collN U (diffConvN U pX pY) * collN U (diffConvN U pY pZ)) =
                  K * (U.order * (my ^ 2 * collN U (diffConvN U pX pZ) * collN U pY) +
                       collN U (diffConvN U pX pY) * collN U (diffConvN U pY pZ)) := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      rw [hfac, Nat.mul_pow]
    rw [hL, hR] at hMaster
    exact Nat.le_of_mul_le_mul_left hMaster hK2pos

end GeneralAbelianTsallis

/-! ### Section 6: Universal Tsallis-2 Submodularity for ALL Finite Joint Distributions -/

section Tsallis2Submodularity

theorem sumN_ite_eq_of_mem [DecidableEq τ] (l : List τ) (hnd : l.Nodup)
    (a : τ) (ha : a ∈ l) (f : τ → Nat) :
    sumN l (fun x => if a = x then f x else 0) = f a := by
  induction l with
  | nil => cases ha
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨hy, hys⟩
    simp only [sumN_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hzero : sumN ys (fun x => if a = x then f x else 0) = 0 := by
        have : sumN ys (fun x => if a = x then f x else 0) = sumN ys (fun _ => 0) :=
          sumN_congr (fun x hx => by
            have hne : a ≠ x := fun h => hy (h ▸ hx)
            simp [hne])
        rw [this, sumN_const]; simp
      simp [hzero]
    · have hne : a ≠ y := fun h => hy (h ▸ ha')
      simp [hne, ih hys ha']

/-- Exact 2D matrix collision identity with off-diagonal nonnegative slack:
    For ANY finite duplicate-free lists `lA, lC` and ANY nonnegative matrix `q : α → γ → Nat`:
      `S^2 + ∑_{a,c} q(a,c)^2 = ∑_a (∑_c q(a,c))^2 + ∑_c (∑_a q(a,c))^2 + ∑_{a≠a', c≠c'} q(a,c)*q(a',c')`. -/
theorem matrix_tsallis2_submodularity_exact [DecidableEq α] [DecidableEq γ]
    (lA : List α) (lC : List γ) (hA : lA.Nodup) (hC : lC.Nodup) (q : α → γ → Nat) :
    (sumN lA (fun a => sumN lC (fun c => q a c))) ^ 2 +
    sumN lA (fun a => sumN lC (fun c => q a c * q a c)) =
    sumN lA (fun a => (sumN lC (fun c => q a c)) ^ 2) +
    sumN lC (fun c => (sumN lA (fun a => q a c)) ^ 2) +
    sumN lA (fun a => sumN lA (fun a' => sumN lC (fun c => sumN lC (fun c' =>
      if a ≠ a' ∧ c ≠ c' then q a c * q a' c' else 0)))) := by
  have hsq : ∀ n : Nat, n ^ 2 = n * n := fun n => by simp [Nat.pow_succ]
  simp only [hsq]
  -- Rewrite every term as a 4-fold sum over (a, a', c, c')!
  have hFull :
      sumN lA (fun a => sumN lC (fun c => q a c)) * sumN lA (fun a' => sumN lC (fun c' => q a' c')) =
      sumN lA (fun a => sumN lA (fun a' => sumN lC (fun c => sumN lC (fun c' => q a c * q a' c')))) := by
    rw [← sumN_mul_right]
    apply sumN_congr; intro a _
    rw [← sumN_mul_left]
    apply sumN_congr; intro a' _
    rw [← sumN_mul_right]
    apply sumN_congr; intro c _
    rw [← sumN_mul_left]
  have hDiag2 :
      sumN lA (fun a => sumN lC (fun c => q a c * q a c)) =
      sumN lA (fun a => sumN lA (fun a' => sumN lC (fun c => sumN lC (fun c' =>
        if a = a' ∧ c = c' then q a c * q a' c' else 0)))) := by
    apply sumN_congr; intro a ha
    have h1 : ∀ c ∈ lC,
        q a c * q a c = sumN lC (fun c' => if c = c' then q a c * q a c' else 0) :=
      fun c hc => (sumN_ite_eq_of_mem lC hC c hc (fun c' => q a c * q a c')).symm
    have h2 : sumN lC (fun c => q a c * q a c) =
              sumN lC (fun c => sumN lC (fun c' => if c = c' then q a c * q a c' else 0)) :=
      sumN_congr h1
    rw [h2]
    have h3 : sumN lC (fun c => sumN lC (fun c' => if c = c' then q a c * q a c' else 0)) =
              sumN lA (fun a' => if a = a' then sumN lC (fun c => sumN lC (fun c' =>
                if c = c' then q a c * q a' c' else 0)) else 0) :=
      (sumN_ite_eq_of_mem lA hA a ha (fun a' => sumN lC (fun c => sumN lC (fun c' =>
        if c = c' then q a c * q a' c' else 0)))).symm
    rw [h3]
    apply sumN_congr; intro a' _
    by_cases haa' : a = a'
    · subst haa'
      simp only [↓reduceIte, true_and]
    · simp only [haa', ↓reduceIte, false_and]
      have h0 : ∀ l : List γ, sumN l (fun _ => 0) = 0 := fun l => by rw [sumN_const]; simp
      have hInner0 : ∀ c : γ, sumN lC (fun _ => (0 : Nat)) = 0 := fun _ => h0 lC
      have hOuter0 : sumN lC (fun _ => sumN lC (fun _ => (0 : Nat))) = 0 := by
        rw [sumN_congr (fun c _ => hInner0 c), h0]
      exact hOuter0.symm
  have hRows :
      sumN lA (fun a => sumN lC (fun c => q a c) * sumN lC (fun c' => q a c')) =
      sumN lA (fun a => sumN lA (fun a' => sumN lC (fun c => sumN lC (fun c' =>
        if a = a' then q a c * q a' c' else 0)))) := by
    apply sumN_congr; intro a ha
    have h1 : sumN lC (fun c => q a c) * sumN lC (fun c' => q a c') =
              sumN lC (fun c => sumN lC (fun c' => q a c * q a c')) := by
      rw [← sumN_mul_right]
      apply sumN_congr; intro c _
      rw [← sumN_mul_left]
    rw [h1]
    have h2 : sumN lC (fun c => sumN lC (fun c' => q a c * q a c')) =
              sumN lA (fun a' => if a = a' then sumN lC (fun c => sumN lC (fun c' => q a c * q a' c')) else 0) :=
      (sumN_ite_eq_of_mem lA hA a ha (fun a' => sumN lC (fun c => sumN lC (fun c' => q a c * q a' c')))).symm
    rw [h2]
    apply sumN_congr; intro a' _
    by_cases haa' : a = a'
    · simp [haa']
    · simp only [haa', ↓reduceIte]
      have h0 : ∀ l : List γ, sumN l (fun _ => 0) = 0 := fun l => by rw [sumN_const]; simp
      have hOuter0 : sumN lC (fun _ => sumN lC (fun _ => (0 : Nat))) = 0 := by
        rw [sumN_congr (fun _ _ => h0 lC), h0]
      exact hOuter0.symm
  have hCols :
      sumN lC (fun c => sumN lA (fun a => q a c) * sumN lA (fun a' => q a' c)) =
      sumN lA (fun a => sumN lA (fun a' => sumN lC (fun c => sumN lC (fun c' =>
        if c = c' then q a c * q a' c' else 0)))) := by
    have h1 : sumN lC (fun c => sumN lA (fun a => q a c) * sumN lA (fun a' => q a' c)) =
              sumN lC (fun c => sumN lA (fun a => sumN lA (fun a' => q a c * q a' c))) := by
      apply sumN_congr; intro c _
      rw [← sumN_mul_right]
      apply sumN_congr; intro a _
      rw [← sumN_mul_left]
    rw [h1, sumN_comm lC lA]
    apply sumN_congr; intro a _
    rw [sumN_comm lC lA]
    apply sumN_congr; intro a' _
    apply sumN_congr; intro c hc
    exact (sumN_ite_eq_of_mem lC hC c hc (fun c' => q a c * q a' c')).symm
  -- Combine all 4-fold sums and check pointwise for each (a, a', c, c')!
  have hAdd4 : ∀ (F1 F2 : α → α → γ → γ → Nat),
      sumN lA (fun a => sumN lA (fun a' => sumN lC (fun c => sumN lC (fun c' => F1 a a' c c')))) +
      sumN lA (fun a => sumN lA (fun a' => sumN lC (fun c => sumN lC (fun c' => F2 a a' c c')))) =
      sumN lA (fun a => sumN lA (fun a' => sumN lC (fun c => sumN lC (fun c' =>
        F1 a a' c c' + F2 a a' c c')))) := by
    intro F1 F2
    rw [← sumN_add]; apply sumN_congr; intro a _
    rw [← sumN_add]; apply sumN_congr; intro a' _
    rw [← sumN_add]; apply sumN_congr; intro c _
    rw [← sumN_add]
  rw [hFull, hDiag2, hRows, hCols, hAdd4, hAdd4, hAdd4]
  apply sumN_congr; intro a _
  apply sumN_congr; intro a' _
  apply sumN_congr; intro c _
  apply sumN_congr; intro c' _
  by_cases haa' : a = a' <;> by_cases hcc' : c = c' <;> simp [haa', hcc']

/-- **THEOREM G (Universal Tsallis-2 Submodularity for ALL Finite Joint Distributions)**:
    For ANY finite alphabets `A, B, C` and ANY joint nonnegative weight `p : A × B × C → Nat`:
      `L_2(p_{A,B}) + L_2(p_{B,C}) ≤ L_2(p_B) + L_2(p_{A,B,C})`,
    equivalently `T_2(A, B, C) + T_2(B) ≤ T_2(A, B) + T_2(B, C)`!
    In stark contrast to Rényi-2 and Rényi-∞ submodularity (which fail by `Θ(log m)` bits),
    Tsallis-2 entropy is universally submodular with exact nonnegative off-diagonal slack. -/
theorem tsallis2_submodularity_general [DecidableEq α] [DecidableEq γ]
    (lA : List α) (lB : List β) (lC : List γ)
    (hA : lA.Nodup) (hC : lC.Nodup)
    (p : α → β → γ → Nat) :
    sumN lB (fun b => sumN lA (fun a => (sumN lC (fun c => p a b c)) ^ 2)) +
    sumN lB (fun b => sumN lC (fun c => (sumN lA (fun a => p a b c)) ^ 2)) ≤
    sumN lB (fun b => (sumN lA (fun a => sumN lC (fun c => p a b c))) ^ 2) +
    sumN lB (fun b => sumN lA (fun a => sumN lC (fun c => p a b c * p a b c))) := by
  rw [← sumN_add, ← sumN_add]
  apply sumN_le_sumN
  intro b _
  have hExact := matrix_tsallis2_submodularity_exact lA lC hA hC (fun a c => p a b c)
  omega

end Tsallis2Submodularity

/-! ### Section 7: Exact Universal Rényi-2 Ruzsa Triangle on Cyclic `Z_4`
    (Separating Order-4 Abelian Groups: Holds on `Z_4`, Fails on `Z_2 × Z_2`!) -/

section Renyi2CyclicZ4

/-- Elementary 1-line concave-quadratic box lemma in `Int` (zero division!):
    If `c2 ≥ 0`, `0 ≤ t ≤ M`, `c0 ≥ 0`, and `c0 + c1 * M - c2 * M^2 ≥ 0`,
    then `M * (c0 + c1 * t - c2 * t^2) ≥ 0`. -/
theorem concave_quad_nonneg {M t c0 c1 c2 : Int}
    (ht0 : 0 ≤ t) (htM : t ≤ M) (hc2 : 0 ≤ c2)
    (h0 : 0 ≤ c0) (hM : 0 ≤ c0 + c1 * M - c2 * (M * M)) :
    0 ≤ M * (c0 + c1 * t - c2 * (t * t)) := by
  have hM0 : 0 ≤ M := by omega
  have h1 : 0 ≤ (M - t) * c0 := int_mul_nonneg_c (by omega) h0
  have h2 : 0 ≤ t * (c0 + c1 * M - c2 * (M * M)) := int_mul_nonneg_c ht0 hM
  have h3 : 0 ≤ c2 * (t * ((M - t) * M)) :=
    int_mul_nonneg_c hc2 (int_mul_nonneg_c ht0 (int_mul_nonneg_c (by omega) hM0))
  have hid :
      M * (c0 + c1 * t - c2 * (t * t)) =
      (M - t) * c0 + t * (c0 + c1 * M - c2 * (M * M)) + c2 * (t * ((M - t) * M)) := by
    simp only [Int.mul_add, Int.sub_mul, Int.mul_sub]
    have e1 : M * (c1 * t) = t * (c1 * M) := by ac_rfl
    have e2 : c2 * (t * (M * M)) = t * (c2 * (M * M)) := by ac_rfl
    have e3 : c2 * (t * (t * M)) = M * (c2 * (t * t)) := by ac_rfl
    rw [e1, e2, e3]
    omega
  omega

/-- Affine special case (`c2 = 0`): if `0 ≤ t ≤ M`, `0 ≤ c0`, `0 ≤ c0 + c1 * M`,
    then `0 ≤ M * (c0 + c1 * t)`. -/
theorem affine_nonneg {M t c0 c1 : Int}
    (ht0 : 0 ≤ t) (htM : t ≤ M) (h0 : 0 ≤ c0) (hM : 0 ≤ c0 + c1 * M) :
    0 ≤ M * (c0 + c1 * t) := by
  have h := concave_quad_nonneg (M := M) (t := t) (c0 := c0) (c1 := c1) (c2 := 0) ht0 htM (by omega) h0 (by simpa using hM)
  simpa using h

/-- Positive cancellation for `M * X ≥ 0` when `M > 0` (constructive, zero choice). -/
theorem nonneg_of_mul_nonneg_left {M X : Int} (hM : 0 < M) (hMX : 0 ≤ M * X) : 0 ≤ X := by
  by_cases hX : 0 ≤ X
  · exact hX
  · have hneg : 0 < -X := by omega
    have hprod : 0 < M * (-X) := by
      cases M with
      | ofNat m =>
        cases hnx : (-X) with
        | ofNat k =>
          have hm : 0 < m := Int.ofNat_lt.mp hM
          rw [hnx] at hneg
          have hk : 0 < k := Int.ofNat_lt.mp hneg
          exact Int.ofNat_lt.mpr (Nat.mul_pos hm hk)
        | negSucc k => rw [hnx] at hneg; omega
      | negSucc m => omega
    have : M * (-X) = -(M * X) := Int.mul_neg M X
    omega

/-- Spectral box inequality for `Z_4`:
    For all `0 ≤ Bx ≤ Ax`, `0 ≤ By ≤ Ay`, `0 ≤ Bz ≤ Az`,
    and `0 ≤ ux ≤ Ax + Bx`, `0 ≤ uy ≤ Ay + By`, `0 ≤ uz ≤ Az + Bz`:
      `(2*Ax*Ay + 2*Bx*By + ux*uy) * (2*Ay*Az + 2*By*Bz + uy*uz)`
      `≤ 2 * Ay * (Ay + By + uy) * (2*Ax*Az + 2*Bx*Bz + ux*uz)`. -/
theorem z4_spectral_box_ineq (Ax Bx Ay By Az Bz ux uy uz : Int)
    (hAx : 0 ≤ Ax) (hAy : 0 ≤ Ay) (hAz : 0 ≤ Az)
    (hBx0 : 0 ≤ Bx) (hBxA : Bx ≤ Ax)
    (hBy0 : 0 ≤ By) (hByA : By ≤ Ay)
    (hBz0 : 0 ≤ Bz) (hBzA : Bz ≤ Az)
    (hux0 : 0 ≤ ux) (huxM : ux ≤ Ax + Bx)
    (huy0 : 0 ≤ uy) (huyM : uy ≤ Ay + By)
    (huz0 : 0 ≤ uz) (huzM : uz ≤ Az + Bz) :
    (2 * Ax * Ay + 2 * Bx * By + ux * uy) * (2 * Ay * Az + 2 * By * Bz + uy * uz) ≤
    2 * Ay * (Ay + By + uy) * (2 * Ax * Az + 2 * Bx * Bz + ux * uz) := by
  -- Trivial if Ax = 0, Ay = 0, or Az = 0
  by_cases hAx0 : Ax = 0
  · have hBx_eq : Bx = 0 := by omega
    have hux_eq : ux = 0 := by omega
    subst hAx0; rw [hBx_eq, hux_eq]; simp
  by_cases hAy0 : Ay = 0
  · have hBy_eq : By = 0 := by omega
    have huy_eq : uy = 0 := by omega
    subst hAy0; rw [hBy_eq, huy_eq]; simp
  by_cases hAz0 : Az = 0
  · have hBz_eq : Bz = 0 := by omega
    have huz_eq : uz = 0 := by omega
    subst hAz0; rw [hBz_eq, huz_eq]; simp
  have hAx_pos : 0 < Ax := by omega
  have hAy_pos : 0 < Ay := by omega
  have hAz_pos : 0 < Az := by omega
  have hMx_pos : 0 < Ax + Bx := by omega
  have hMy_pos : 0 < Ay + By := by omega
  have hMz_pos : 0 < Az + Bz := by omega
  -- Define the slack F(ux, uy, uz)
  let F : Int → Int → Int → Int := fun u v w =>
    2 * Ay * (Ay + By + v) * (2 * Ax * Az + 2 * Bx * Bz + u * w) -
    (2 * Ax * Ay + 2 * Bx * By + u * v) * (2 * Ay * Az + 2 * By * Bz + v * w)
  -- Helper: reduce a polynomial in (Bx, By, Bz) that is affine in Bx, concave in By, affine in Bz
  -- Step 1: Base inequality (Z_2 flat spectrum): Ay*(Ay+By)*(Ax*Az+Bx*Bz) ≥ (Ax*Ay+Bx*By)*(Ay*Az+By*Bz)
  have hBase : 0 ≤ Ay * (Ay + By) * (Ax * Az + Bx * Bz) - (Ax * Ay + Bx * By) * (Ay * Az + By * Bz) := by
    have h1 : 0 ≤ Ay * (By * ((Ax - Bx) * (Az - Bz))) :=
      int_mul_nonneg_c hAy (int_mul_nonneg_c hBy0 (int_mul_nonneg_c (by omega) (by omega)))
    have h2 : 0 ≤ Bx * (Bz * ((Ay - By) * (Ay + By))) :=
      int_mul_nonneg_c hBx0 (int_mul_nonneg_c hBz0 (int_mul_nonneg_c (by omega) (by omega)))
    have hid :
        Ay * (Ay + By) * (Ax * Az + Bx * Bz) - (Ax * Ay + Bx * By) * (Ay * Az + By * Bz) =
        Ay * (By * ((Ax - Bx) * (Az - Bz))) + Bx * (Bz * ((Ay - By) * (Ay + By))) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have e1 : Ay * Ay * (Ax * Az) = Ax * Ay * (Ay * Az) := by ac_rfl
      have e2 : Ay * By * (Ax * Az) = Ay * (By * (Ax * Az)) := by ac_rfl
      have e3 : Ay * Ay * (Bx * Bz) = Bx * (Bz * (Ay * Ay)) := by ac_rfl
      have e4 : Ay * By * (Bx * Bz) = Ay * (By * (Bx * Bz)) := by ac_rfl
      have e5 : Ax * Ay * (By * Bz) = Ay * (By * (Ax * Bz)) := by ac_rfl
      have e6 : Bx * By * (Ay * Az) = Ay * (By * (Bx * Az)) := by ac_rfl
      have e7 : Bx * By * (By * Bz) = Bx * (Bz * (By * By)) := by ac_rfl
      have e8 : Bx * (Bz * (By * Ay)) = Bx * (Bz * (Ay * By)) := by ac_rfl
      rw [e1, e2, e3, e4, e5, e6, e7, e8]
      omega
    omega
  -- Check all 8 corners of (u, v, w) ∈ {0, Ax+Bx} × {0, Ay+By} × {0, Az+Bz}
  have hC000 : 0 ≤ F 0 0 0 := by
    dsimp only [F]
    have : 2 * Ay * (Ay + By + 0) * (2 * Ax * Az + 2 * Bx * Bz + 0 * 0) -
           (2 * Ax * Ay + 2 * Bx * By + 0 * 0) * (2 * Ay * Az + 2 * By * Bz + 0 * 0) =
           4 * (Ay * (Ay + By) * (Ax * Az + Bx * Bz) - (Ax * Ay + Bx * By) * (Ay * Az + By * Bz)) := by
      simp only [Int.add_zero, Int.mul_zero, Int.add_mul, Int.mul_add, Int.mul_sub]
      have e1 : 2 * Ay * Ay * (2 * Ax * Az) = 4 * (Ay * Ay * (Ax * Az)) := by ac_rfl
      have e2 : 2 * Ay * Ay * (2 * Bx * Bz) = 4 * (Ay * Ay * (Bx * Bz)) := by ac_rfl
      have e3 : 2 * Ay * By * (2 * Ax * Az) = 4 * (Ay * By * (Ax * Az)) := by ac_rfl
      have e4 : 2 * Ay * By * (2 * Bx * Bz) = 4 * (Ay * By * (Bx * Bz)) := by ac_rfl
      have e5 : 2 * Ax * Ay * (2 * Ay * Az) = 4 * (Ax * Ay * (Ay * Az)) := by ac_rfl
      have e6 : 2 * Ax * Ay * (2 * By * Bz) = 4 * (Ax * Ay * (By * Bz)) := by ac_rfl
      have e7 : 2 * Bx * By * (2 * Ay * Az) = 4 * (Bx * By * (Ay * Az)) := by ac_rfl
      have e8 : 2 * Bx * By * (2 * By * Bz) = 4 * (Bx * By * (By * Bz)) := by ac_rfl
      rw [e1, e2, e3, e4, e5, e6, e7, e8]
    omega
  have hC100 : 0 ≤ F (Ax + Bx) 0 0 := by
    simpa [F] using hC000
  have hC001 : 0 ≤ F 0 0 (Az + Bz) := by
    simpa [F] using hC000
  have hC101 : 0 ≤ F (Ax + Bx) 0 (Az + Bz) := by
    have hdiff : F (Ax + Bx) 0 (Az + Bz) - F 0 0 0 =
        2 * Ay * (Ay + By) * ((Ax + Bx) * (Az + Bz)) := by
      dsimp only [F]; simp only [Int.add_zero, Int.mul_zero, Int.zero_mul, Int.mul_add]; omega
    have hpos : 0 ≤ 2 * Ay * (Ay + By) * ((Ax + Bx) * (Az + Bz)) :=
      int_mul_nonneg_c (int_mul_nonneg_c (by omega) (by omega)) (int_mul_nonneg_c (by omega) (by omega))
    omega
  have hC010 : 0 ≤ F 0 (Ay + By) 0 := by
    have hdiff : F 0 (Ay + By) 0 - F 0 0 0 =
        2 * Ay * (Ay + By) * (2 * Ax * Az + 2 * Bx * Bz) := by
      dsimp only [F]; simp only [Int.add_zero, Int.mul_zero, Int.zero_mul, Int.add_mul, Int.mul_add]; omega
    have hpos : 0 ≤ 2 * Ay * (Ay + By) * (2 * Ax * Az + 2 * Bx * Bz) :=
      int_mul_nonneg_c (int_mul_nonneg_c (by omega) (by omega))
        (by
          have := int_mul_nonneg_c (a := 2 * Ax) (b := Az) (by omega) hAz
          have := int_mul_nonneg_c (a := 2 * Bx) (b := Bz) (by omega) hBz0
          omega)
    omega
  -- Corner (0, Ay+By, Az+Bz):
  -- F(0, Ay+By, Az+Bz) = 2 * [4*Ay*(Ay+By)*(Ax*Az+Bx*Bz) - (Ax*Ay+Bx*By)*(3*Ay*Az + By*Az + Ay*Bz + 3*By*Bz)]
  -- Exact 3-term nonnegative decomposition of `F 0 (Ay + By) (Az + Bz)` in `(Ax - Bx, Ay - By, Az - Bz)`.
  have hC011 : 0 ≤ F 0 (Ay + By) (Az + Bz) := by
    let p := Ax - Bx
    let q := Ay - By
    let r := Az - Bz
    have hp : 0 ≤ p := by omega
    have hq : 0 ≤ q := by omega
    have hr : 0 ≤ r := by omega
    have hAx_eq : Ax = Bx + p := by omega
    have hAy_eq : Ay = By + q := by omega
    have hAz_eq : Az = Bz + r := by omega
    -- Identity: `F 0 (Ay + By) (Az + Bz)` splits as a 3-term sum of nonnegative products:
    --   (Az - Bz) * (Ax - Bx) * Ay * (Ay + 3*By)
    -- + (Az - Bz) * Bx * (Ay - By) * (Ay + By)
    -- + 4 * Bz * Bx * (Ay - By) * (Ay + By).
    have hT1 : 0 ≤ (Az - Bz) * ((Ax - Bx) * (Ay * (Ay + 3 * By))) :=
      int_mul_nonneg_c (by omega) (int_mul_nonneg_c (by omega) (int_mul_nonneg_c hAy (by omega)))
    have hT2 : 0 ≤ (Az + 3 * Bz) * (Bx * ((Ay - By) * (Ay + By))) :=
      int_mul_nonneg_c (by omega) (int_mul_nonneg_c hBx0 (int_mul_nonneg_c (by omega) (by omega)))
    have hEq : F 0 (Ay + By) (Az + Bz) =
        2 * ((Az - Bz) * ((Ax - Bx) * (Ay * (Ay + 3 * By))) +
             (Az + 3 * Bz) * (Bx * ((Ay - By) * (Ay + By)))) := by
      dsimp only [F]
      simp only [Int.zero_mul, Int.add_zero, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      -- Normalize every monomial canonically to (A/B)_x * (A/B)_y * (A/B)_y * (A/B)_z
      have n1 : 2 * Ay * Ay * (2 * Ax * Az) = 4 * (Ax * Ay * Ay * Az) := by ac_rfl
      have n2 : 2 * Ay * Ay * (2 * Bx * Bz) = 4 * (Bx * Ay * Ay * Bz) := by ac_rfl
      have n3 : 2 * Ay * By * (2 * Ax * Az) = 4 * (Ax * Ay * By * Az) := by ac_rfl
      have n4 : 2 * Ay * By * (2 * Bx * Bz) = 4 * (Bx * Ay * By * Bz) := by ac_rfl
      have n5 : 2 * Ax * Ay * (2 * Ay * Az) = 4 * (Ax * Ay * Ay * Az) := by ac_rfl
      have n6 : 2 * Ax * Ay * (2 * By * Bz) = 4 * (Ax * Ay * By * Bz) := by ac_rfl
      have n7 : 2 * Ax * Ay * (Ay * Az) = 2 * (Ax * Ay * Ay * Az) := by ac_rfl
      have n8 : 2 * Ax * Ay * (Ay * Bz) = 2 * (Ax * Ay * Ay * Bz) := by ac_rfl
      have n9 : 2 * Ax * Ay * (By * Az) = 2 * (Ax * Ay * By * Az) := by ac_rfl
      have n10 : 2 * Ax * Ay * (By * Bz) = 2 * (Ax * Ay * By * Bz) := by ac_rfl
      have n11 : 2 * Bx * By * (2 * Ay * Az) = 4 * (Bx * Ay * By * Az) := by ac_rfl
      have n12 : 2 * Bx * By * (2 * By * Bz) = 4 * (Bx * By * By * Bz) := by ac_rfl
      have n13 : 2 * Bx * By * (Ay * Az) = 2 * (Bx * Ay * By * Az) := by ac_rfl
      have n14 : 2 * Bx * By * (Ay * Bz) = 2 * (Bx * Ay * By * Bz) := by ac_rfl
      have n15 : 2 * Bx * By * (By * Az) = 2 * (Bx * By * By * Az) := by ac_rfl
      have n16 : 2 * Bx * By * (By * Bz) = 2 * (Bx * By * By * Bz) := by ac_rfl
      have r1 : 2 * (Az * (Ax * (Ay * Ay))) = 2 * (Ax * Ay * Ay * Az) := by ac_rfl
      have r2 : 2 * (Az * (Ax * (Ay * (3 * By)))) = 6 * (Ax * Ay * By * Az) := by ac_rfl
      have r3 : 2 * (Az * (Bx * (Ay * Ay))) = 2 * (Bx * Ay * Ay * Az) := by ac_rfl
      have r4 : 2 * (Az * (Bx * (Ay * (3 * By)))) = 6 * (Bx * Ay * By * Az) := by ac_rfl
      have r5 : 2 * (Bz * (Ax * (Ay * Ay))) = 2 * (Ax * Ay * Ay * Bz) := by ac_rfl
      have r6 : 2 * (Bz * (Ax * (Ay * (3 * By)))) = 6 * (Ax * Ay * By * Bz) := by ac_rfl
      have r7 : 2 * (Bz * (Bx * (Ay * Ay))) = 2 * (Bx * Ay * Ay * Bz) := by ac_rfl
      have r8 : 2 * (Bz * (Bx * (Ay * (3 * By)))) = 6 * (Bx * Ay * By * Bz) := by ac_rfl
      have r9 : 2 * (Az * (Bx * (Ay * Ay))) = 2 * (Bx * Ay * Ay * Az) := by ac_rfl
      have r10 : 2 * (Az * (Bx * (Ay * By))) = 2 * (Bx * Ay * By * Az) := by ac_rfl
      have r11 : 2 * (Az * (Bx * (By * Ay))) = 2 * (Bx * Ay * By * Az) := by ac_rfl
      have r12 : 2 * (Az * (Bx * (By * By))) = 2 * (Bx * By * By * Az) := by ac_rfl
      have r13 : 2 * (3 * Bz * (Bx * (Ay * Ay))) = 6 * (Bx * Ay * Ay * Bz) := by ac_rfl
      have r14 : 2 * (3 * Bz * (Bx * (Ay * By))) = 6 * (Bx * Ay * By * Bz) := by ac_rfl
      have r15 : 2 * (3 * Bz * (Bx * (By * Ay))) = 6 * (Bx * Ay * By * Bz) := by ac_rfl
      have r16 : 2 * (3 * Bz * (Bx * (By * By))) = 6 * (Bx * By * By * Bz) := by ac_rfl
      rw [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16,
          r1, r2, r3, r4, r5, r6, r7, r8, r10, r11, r12, r13, r14, r15, r16]
      omega
    omega
  -- Corner (Ax+Bx, Ay+By, 0): symmetric to (0, Ay+By, Az+Bz) under X ↔ Z!
  have hC110 : 0 ≤ F (Ax + Bx) (Ay + By) 0 := by
    have hT1 : 0 ≤ (Ax - Bx) * ((Az - Bz) * (Ay * (Ay + 3 * By))) :=
      int_mul_nonneg_c (by omega) (int_mul_nonneg_c (by omega) (int_mul_nonneg_c hAy (by omega)))
    have hT2 : 0 ≤ (Ax + 3 * Bx) * (Bz * ((Ay - By) * (Ay + By))) :=
      int_mul_nonneg_c (by omega) (int_mul_nonneg_c hBz0 (int_mul_nonneg_c (by omega) (by omega)))
    have hEq : F (Ax + Bx) (Ay + By) 0 =
        2 * ((Ax - Bx) * ((Az - Bz) * (Ay * (Ay + 3 * By))) +
             (Ax + 3 * Bx) * (Bz * ((Ay - By) * (Ay + By)))) := by
      dsimp only [F]
      simp only [Int.mul_zero, Int.add_zero, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have n1 : 2 * Ay * Ay * (2 * Ax * Az) = 4 * (Ax * Ay * Ay * Az) := by ac_rfl
      have n2 : 2 * Ay * Ay * (2 * Bx * Bz) = 4 * (Bx * Ay * Ay * Bz) := by ac_rfl
      have n3 : 2 * Ay * By * (2 * Ax * Az) = 4 * (Ax * Ay * By * Az) := by ac_rfl
      have n4 : 2 * Ay * By * (2 * Bx * Bz) = 4 * (Bx * Ay * By * Bz) := by ac_rfl
      have n5 : 2 * Ax * Ay * (2 * Ay * Az) = 4 * (Ax * Ay * Ay * Az) := by ac_rfl
      have n6 : 2 * Ax * Ay * (2 * By * Bz) = 4 * (Ax * Ay * By * Bz) := by ac_rfl
      have n7 : 2 * Bx * By * (2 * Ay * Az) = 4 * (Bx * Ay * By * Az) := by ac_rfl
      have n8 : 2 * Bx * By * (2 * By * Bz) = 4 * (Bx * By * By * Bz) := by ac_rfl
      have n9 : Ax * Ay * (2 * Ay * Az) = 2 * (Ax * Ay * Ay * Az) := by ac_rfl
      have n10 : Ax * Ay * (2 * By * Bz) = 2 * (Ax * Ay * By * Bz) := by ac_rfl
      have n11 : Ax * By * (2 * Ay * Az) = 2 * (Ax * Ay * By * Az) := by ac_rfl
      have n12 : Ax * By * (2 * By * Bz) = 2 * (Ax * By * By * Bz) := by ac_rfl
      have n13 : Bx * Ay * (2 * Ay * Az) = 2 * (Bx * Ay * Ay * Az) := by ac_rfl
      have n14 : Bx * Ay * (2 * By * Bz) = 2 * (Bx * Ay * By * Bz) := by ac_rfl
      have n15 : Bx * By * (2 * Ay * Az) = 2 * (Bx * Ay * By * Az) := by ac_rfl
      have n16 : Bx * By * (2 * By * Bz) = 2 * (Bx * By * By * Bz) := by ac_rfl
      have r1 : 2 * (Ax * (Az * (Ay * Ay))) = 2 * (Ax * Ay * Ay * Az) := by ac_rfl
      have r2 : 2 * (Ax * (Az * (Ay * (3 * By)))) = 6 * (Ax * Ay * By * Az) := by ac_rfl
      have r3 : 2 * (Ax * (Bz * (Ay * Ay))) = 2 * (Ax * Ay * Ay * Bz) := by ac_rfl
      have r4 : 2 * (Ax * (Bz * (Ay * (3 * By)))) = 6 * (Ax * Ay * By * Bz) := by ac_rfl
      have r5 : 2 * (Bx * (Az * (Ay * Ay))) = 2 * (Bx * Ay * Ay * Az) := by ac_rfl
      have r6 : 2 * (Bx * (Az * (Ay * (3 * By)))) = 6 * (Bx * Ay * By * Az) := by ac_rfl
      have r7 : 2 * (Bx * (Bz * (Ay * Ay))) = 2 * (Bx * Ay * Ay * Bz) := by ac_rfl
      have r8 : 2 * (Bx * (Bz * (Ay * (3 * By)))) = 6 * (Bx * Ay * By * Bz) := by ac_rfl
      have r10 : 2 * (Ax * (Bz * (Ay * By))) = 2 * (Ax * Ay * By * Bz) := by ac_rfl
      have r11 : 2 * (Ax * (Bz * (By * Ay))) = 2 * (Ax * Ay * By * Bz) := by ac_rfl
      have r12 : 2 * (Ax * (Bz * (By * By))) = 2 * (Ax * By * By * Bz) := by ac_rfl
      have r13 : 2 * (3 * Bx * (Bz * (Ay * Ay))) = 6 * (Bx * Ay * Ay * Bz) := by ac_rfl
      have r14 : 2 * (3 * Bx * (Bz * (Ay * By))) = 6 * (Bx * Ay * By * Bz) := by ac_rfl
      have r15 : 2 * (3 * Bx * (Bz * (By * Ay))) = 6 * (Bx * Ay * By * Bz) := by ac_rfl
      have r16 : 2 * (3 * Bx * (Bz * (By * By))) = 6 * (Bx * By * By * Bz) := by ac_rfl
      rw [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16,
          r1, r2, r3, r4, r5, r6, r7, r8, r10, r11, r12, r13, r14, r15, r16]
      omega
    omega
  -- Corner (Ax+Bx, Ay+By, Az+Bz):
  -- F(Ax+Bx, Ay+By, Az+Bz) = 4*Ay*(Ay+By)*(3*Ax*Az + Ax*Bz + Bx*Az + 3*Bx*Bz)
  --                        - (3*Ax*Ay + Bx*Ay + Ax*By + 3*Bx*By)*(3*Ay*Az + By*Az + Ay*Bz + 3*By*Bz)
  -- Expanding in `By` and `q = Ay - By >= 0` yields three manifestly nonnegative coefficients:
  --   By^2: 8*(Ax - Bx)*(Az - Bz)
  --   By*q: 4*(Ax - Bx)*(Az - Bz) + 8*Ax*Az + 24*Bx*Bz
  --   q^2:  3*Ax*Az + Ax*Bz + Bx*Az + 11*Bx*Bz.
  have hC111 : 0 ≤ F (Ax + Bx) (Ay + By) (Az + Bz) := by
    let q := Ay - By
    have hq : 0 ≤ q := by omega
    have hAy_eq : Ay = By + q := by omega
    have hK1 : 0 ≤ 8 * (By * By) * ((Ax - Bx) * (Az - Bz)) :=
      int_mul_nonneg_c (int_mul_nonneg_c (by omega) (int_mul_nonneg_c hBy0 hBy0))
        (int_mul_nonneg_c (by omega) (by omega))
    have hK2 : 0 ≤ (By * q) * (4 * ((Ax - Bx) * (Az - Bz)) + 8 * (Ax * Az) + 24 * (Bx * Bz)) :=
      int_mul_nonneg_c (int_mul_nonneg_c hBy0 hq)
        (by
          have := int_mul_nonneg_c (a := Ax - Bx) (b := Az - Bz) (by omega) (by omega)
          have := int_mul_nonneg_c hAx hAz
          have := int_mul_nonneg_c hBx0 hBz0
          omega)
    have hK3 : 0 ≤ (q * q) * (3 * (Ax * Az) + Ax * Bz + Bx * Az + 11 * (Bx * Bz)) :=
      int_mul_nonneg_c (int_mul_nonneg_c hq hq)
        (by
          have := int_mul_nonneg_c hAx hAz
          have := int_mul_nonneg_c hAx hBz0
          have := int_mul_nonneg_c hBx0 hAz
          have := int_mul_nonneg_c hBx0 hBz0
          omega)
    have hEq : F (Ax + Bx) (Ay + By) (Az + Bz) =
        8 * (By * By) * ((Ax - Bx) * (Az - Bz)) +
        (By * q) * (4 * ((Ax - Bx) * (Az - Bz)) + 8 * (Ax * Az) + 24 * (Bx * Bz)) +
        (q * q) * (3 * (Ax * Az) + Ax * Bz + Bx * Az + 11 * (Bx * Bz)) := by
      dsimp only [F]
      rw [hAy_eq]
      -- Both sides are bilinear in (By^2, By*q, q^2) × (Ax*Az, Ax*Bz, Bx*Az, Bx*Bz)!
      have hL1 : 2 * (By + q) * (By + q + By + (By + q + By)) =
                 8 * (By * By) + 12 * (By * q) + 4 * (q * q) := by
        simp only [Int.add_mul, Int.mul_add]
        have e1 : 2 * By * By = 2 * (By * By) := Int.mul_assoc ..
        have e2 : 2 * By * q = 2 * (By * q) := Int.mul_assoc ..
        have e3 : 2 * q * By = 2 * (By * q) := by ac_rfl
        have e4 : 2 * q * q = 2 * (q * q) := Int.mul_assoc ..
        rw [e1, e2, e3, e4]; omega
      have hL2 : 2 * Ax * Az + 2 * Bx * Bz + (Ax + Bx) * (Az + Bz) =
                 3 * (Ax * Az) + Ax * Bz + Bx * Az + 3 * (Bx * Bz) := by
        simp only [Int.add_mul, Int.mul_add]
        have e1 : 2 * Ax * Az = 2 * (Ax * Az) := Int.mul_assoc ..
        have e2 : 2 * Bx * Bz = 2 * (Bx * Bz) := Int.mul_assoc ..
        rw [e1, e2]; omega
      have hL3 : 2 * Ax * (By + q) + 2 * Bx * By + (Ax + Bx) * (By + q + By) =
                 (4 * Ax + 4 * Bx) * By + (3 * Ax + Bx) * q := by
        simp only [Int.add_mul, Int.mul_add]
        have e1 : 2 * Ax * By = 2 * (Ax * By) := Int.mul_assoc ..
        have e2 : 2 * Ax * q = 2 * (Ax * q) := Int.mul_assoc ..
        have e3 : 2 * Bx * By = 2 * (Bx * By) := Int.mul_assoc ..
        have e4 : 4 * Ax * By = 4 * (Ax * By) := Int.mul_assoc ..
        have e5 : 4 * Bx * By = 4 * (Bx * By) := Int.mul_assoc ..
        have e6 : 3 * Ax * q = 3 * (Ax * q) := Int.mul_assoc ..
        rw [e1, e2, e3, e4, e5, e6]; omega
      have hL4 : 2 * (By + q) * Az + 2 * By * Bz + (By + q + By) * (Az + Bz) =
                 (4 * Az + 4 * Bz) * By + (3 * Az + Bz) * q := by
        simp only [Int.add_mul, Int.mul_add]
        have e1 : 2 * By * Az = 2 * (Az * By) := by ac_rfl
        have e2 : 2 * q * Az = 2 * (Az * q) := by ac_rfl
        have e3 : 2 * By * Bz = 2 * (Bz * By) := by ac_rfl
        have e4 : 4 * Az * By = 4 * (Az * By) := Int.mul_assoc ..
        have e5 : 4 * Bz * By = 4 * (Bz * By) := Int.mul_assoc ..
        have e6 : 3 * Az * q = 3 * (Az * q) := Int.mul_assoc ..
        have c1 : By * Az = Az * By := Int.mul_comm ..
        have c2 : By * Bz = Bz * By := Int.mul_comm ..
        have c3 : q * Az = Az * q := Int.mul_comm ..
        have c4 : q * Bz = Bz * q := Int.mul_comm ..
        rw [e1, e2, e3, e4, e5, e6, c1, c2, c3, c4]; omega
      rw [hL1, hL2, hL3, hL4]
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      -- Canonicalize all 12 monomials (By*By / By*q / q*q) * (Ax*Az / Ax*Bz / Bx*Az / Bx*Bz)
      have m1 : 8 * (By * By) * (3 * (Ax * Az)) = 24 * (By * By * (Ax * Az)) := by ac_rfl
      have m2 : 8 * (By * By) * (Ax * Bz) = 8 * (By * By * (Ax * Bz)) := by ac_rfl
      have m3 : 8 * (By * By) * (Bx * Az) = 8 * (By * By * (Bx * Az)) := by ac_rfl
      have m4 : 8 * (By * By) * (3 * (Bx * Bz)) = 24 * (By * By * (Bx * Bz)) := by ac_rfl
      have m5 : 12 * (By * q) * (3 * (Ax * Az)) = 36 * (By * q * (Ax * Az)) := by ac_rfl
      have m6 : 12 * (By * q) * (Ax * Bz) = 12 * (By * q * (Ax * Bz)) := by ac_rfl
      have m7 : 12 * (By * q) * (Bx * Az) = 12 * (By * q * (Bx * Az)) := by ac_rfl
      have m8 : 12 * (By * q) * (3 * (Bx * Bz)) = 36 * (By * q * (Bx * Bz)) := by ac_rfl
      have m9 : 4 * (q * q) * (3 * (Ax * Az)) = 12 * (q * q * (Ax * Az)) := by ac_rfl
      have m10 : 4 * (q * q) * (Ax * Bz) = 4 * (q * q * (Ax * Bz)) := by ac_rfl
      have m11 : 4 * (q * q) * (Bx * Az) = 4 * (q * q * (Bx * Az)) := by ac_rfl
      have m12 : 4 * (q * q) * (3 * (Bx * Bz)) = 12 * (q * q * (Bx * Bz)) := by ac_rfl
      have p1 : 4 * Ax * By * (4 * Az * By) = 16 * (By * By * (Ax * Az)) := by ac_rfl
      have p2 : 4 * Ax * By * (4 * Bz * By) = 16 * (By * By * (Ax * Bz)) := by ac_rfl
      have p3 : 4 * Bx * By * (4 * Az * By) = 16 * (By * By * (Bx * Az)) := by ac_rfl
      have p4 : 4 * Bx * By * (4 * Bz * By) = 16 * (By * By * (Bx * Bz)) := by ac_rfl
      have p5 : 4 * Ax * By * (3 * Az * q) = 12 * (By * q * (Ax * Az)) := by ac_rfl
      have p6 : 4 * Ax * By * (Bz * q) = 4 * (By * q * (Ax * Bz)) := by ac_rfl
      have p7 : 4 * Bx * By * (3 * Az * q) = 12 * (By * q * (Bx * Az)) := by ac_rfl
      have p8 : 4 * Bx * By * (Bz * q) = 4 * (By * q * (Bx * Bz)) := by ac_rfl
      have p9 : 3 * Ax * q * (4 * Az * By) = 12 * (By * q * (Ax * Az)) := by ac_rfl
      have p10 : 3 * Ax * q * (4 * Bz * By) = 12 * (By * q * (Ax * Bz)) := by ac_rfl
      have p11 : Bx * q * (4 * Az * By) = 4 * (By * q * (Bx * Az)) := by ac_rfl
      have p12 : Bx * q * (4 * Bz * By) = 4 * (By * q * (Bx * Bz)) := by ac_rfl
      have p13 : 3 * Ax * q * (3 * Az * q) = 9 * (q * q * (Ax * Az)) := by ac_rfl
      have p14 : 3 * Ax * q * (Bz * q) = 3 * (q * q * (Ax * Bz)) := by ac_rfl
      have p15 : Bx * q * (3 * Az * q) = 3 * (q * q * (Bx * Az)) := by ac_rfl
      have p16 : Bx * q * (Bz * q) = q * q * (Bx * Bz) := by ac_rfl
      have s1 : 8 * (By * By) * (Ax * Az) = 8 * (By * By * (Ax * Az)) := by ac_rfl
      have s4 : 8 * (By * By) * (Bx * Bz) = 8 * (By * By * (Bx * Bz)) := by ac_rfl
      have s5 : By * q * (4 * (Ax * Az)) = 4 * (By * q * (Ax * Az)) := by ac_rfl
      have s6 : By * q * (4 * (Ax * Bz)) = 4 * (By * q * (Ax * Bz)) := by ac_rfl
      have s7 : By * q * (4 * (Bx * Az)) = 4 * (By * q * (Bx * Az)) := by ac_rfl
      have s8 : By * q * (4 * (Bx * Bz)) = 4 * (By * q * (Bx * Bz)) := by ac_rfl
      have s9 : By * q * (8 * (Ax * Az)) = 8 * (By * q * (Ax * Az)) := by ac_rfl
      have s10 : By * q * (24 * (Bx * Bz)) = 24 * (By * q * (Bx * Bz)) := by ac_rfl
      have s11 : q * q * (3 * (Ax * Az)) = 3 * (q * q * (Ax * Az)) := by ac_rfl
      have s12 : q * q * (11 * (Bx * Bz)) = 11 * (q * q * (Bx * Bz)) := by ac_rfl
      rw [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12,
          p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16,
          s1, s4, s5, s6, s7, s8, s9, s10, s11, s12]
      omega
    omega
  -- Now interpolate from the 8 corners via affine in ux, affine in uz, concave in uy!
  have hAffX : ∀ (v w : Int), 0 ≤ F 0 v w → 0 ≤ F (Ax + Bx) v w → 0 ≤ F ux v w := by
    intro v w h0 h1
    let c0 := F 0 v w
    let c1 := 2 * Ay * (Ay + By + v) * w - v * (2 * Ay * Az + 2 * By * Bz + v * w)
    have hF_lin : ∀ u : Int, F u v w = c0 + c1 * u := by
      intro u; dsimp only [F, c0, c1]
      let P := 2 * Ay * (Ay + By + v)
      let Q := 2 * Ax * Az + 2 * Bx * Bz
      let R := 2 * Ax * Ay + 2 * Bx * By
      let S := 2 * Ay * Az + 2 * By * Bz + v * w
      change P * (Q + u * w) - (R + u * v) * S =
             (P * (Q + 0 * w) - (R + 0 * v) * S) + (P * w - v * S) * u
      simp only [Int.zero_mul, Int.add_zero, Int.add_mul, Int.mul_add, Int.sub_mul]
      have e1 : P * (u * w) = P * w * u := by ac_rfl
      have e2 : u * v * S = v * S * u := by ac_rfl
      rw [e1, e2]; omega
    rw [hF_lin ux]
    have hMul := affine_nonneg hux0 huxM h0 (by rw [← hF_lin]; exact h1)
    exact nonneg_of_mul_nonneg_left hMx_pos hMul
  have hAffZ : ∀ (u v : Int), 0 ≤ F u v 0 → 0 ≤ F u v (Az + Bz) → 0 ≤ F u v uz := by
    intro u v h0 h1
    let c0 := F u v 0
    let c1 := 2 * Ay * (Ay + By + v) * u - (2 * Ax * Ay + 2 * Bx * By + u * v) * v
    have hF_lin : ∀ w : Int, F u v w = c0 + c1 * w := by
      intro w; dsimp only [F, c0, c1]
      let P := 2 * Ay * (Ay + By + v)
      let Q := 2 * Ax * Az + 2 * Bx * Bz
      let R := 2 * Ax * Ay + 2 * Bx * By + u * v
      let S := 2 * Ay * Az + 2 * By * Bz
      change P * (Q + u * w) - R * (S + v * w) =
             (P * (Q + u * 0) - R * (S + v * 0)) + (P * u - R * v) * w
      simp only [Int.mul_zero, Int.add_zero, Int.mul_add, Int.sub_mul]
      have e1 : P * (u * w) = P * u * w := by ac_rfl
      have e2 : R * (v * w) = R * v * w := by ac_rfl
      rw [e1, e2]; omega
    rw [hF_lin uz]
    have hMul := affine_nonneg huz0 huzM h0 (by rw [← hF_lin]; exact h1)
    exact nonneg_of_mul_nonneg_left hMz_pos hMul
  have hAt0 : 0 ≤ F ux 0 uz := hAffZ ux 0 (hAffX 0 0 hC000 hC100) (hAffX 0 (Az + Bz) hC001 hC101)
  have hAtM : 0 ≤ F ux (Ay + By) uz :=
    hAffZ ux (Ay + By) (hAffX (Ay + By) 0 hC010 hC110) (hAffX (Ay + By) (Az + Bz) hC011 hC111)
  -- Finally, concave quadratic interpolation in uy ∈ [0, Ay + By]!
  let q0 := F ux 0 uz
  let q1 := 2 * Ay * (2 * Ax * Az + 2 * Bx * Bz + ux * uz) -
            (ux * (2 * Ay * Az + 2 * By * Bz) + (2 * Ax * Ay + 2 * Bx * By) * uz)
  let q2 := ux * uz
  have hF_quad : ∀ v : Int, F ux v uz = q0 + q1 * v - q2 * (v * v) := by
    intro v; dsimp only [F, q0, q1, q2]
    let K := 2 * Ax * Az + 2 * Bx * Bz + ux * uz
    let R := 2 * Ax * Ay + 2 * Bx * By
    let S := 2 * Ay * Az + 2 * By * Bz
    change 2 * Ay * (Ay + By + v) * K - (R + ux * v) * (S + v * uz) =
           (2 * Ay * (Ay + By + 0) * K - (R + ux * 0) * (S + 0 * uz)) +
           (2 * Ay * K - (ux * S + R * uz)) * v - (ux * uz) * (v * v)
    simp only [Int.add_zero, Int.mul_zero, Int.zero_mul, Int.add_mul, Int.mul_add, Int.sub_mul]
    have e1 : 2 * Ay * v * K = 2 * Ay * K * v := by ac_rfl
    have e2 : R * (v * uz) = R * uz * v := by ac_rfl
    have e3 : ux * v * S = ux * S * v := by ac_rfl
    have e4 : ux * v * (v * uz) = ux * uz * (v * v) := by ac_rfl
    rw [e1, e2, e3, e4]; omega
  have hFinal : 0 ≤ F ux uy uz := by
    rw [hF_quad uy]
    have hMul := concave_quad_nonneg huy0 huyM (int_mul_nonneg_c hux0 huz0) hAt0
      (by rw [← hF_quad]; exact hAtM)
    exact nonneg_of_mul_nonneg_left hMy_pos hMul
  dsimp only [F] at hFinal
  omega

/-- **THEOREM H (Exact Universal Rényi-2 Ruzsa Triangle on Cyclic `Z_4`)**:
    For ALL distributions `(x0, x1, x2, x3)`, `(y0, y1, y2, y3)`, `(z0, z1, z2, z3)` on `Z_4`,
      `L_2(X - Y) * L_2(Y - Z) ≤ M_Y^2 * L_2(X - Z) * L_2(Y)`.
    Together with the Klein four-group counterexample (`R_2 = 25/24 > 1` on `Z_2 × Z_2`),
    this proves that Rényi-2 Ruzsa triangle validity separates the two abelian groups of order 4! -/
theorem renyi2_triangle_z4_direct (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : Nat) :
    let l2 := fun a0 a1 a2 a3 : Nat => a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3
    let c2 := fun a0 a1 a2 a3 b0 b1 b2 b3 : Nat =>
      l2 (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3)
         (a0 * b3 + a1 * b0 + a2 * b1 + a3 * b2)
         (a0 * b2 + a1 * b3 + a2 * b0 + a3 * b1)
         (a0 * b1 + a1 * b2 + a2 * b3 + a3 * b0)
    c2 x0 x1 x2 x3 y0 y1 y2 y3 * c2 y0 y1 y2 y3 z0 z1 z2 z3 ≤
    (y0 + y1 + y2 + y3) * (y0 + y1 + y2 + y3) *
    c2 x0 x1 x2 x3 z0 z1 z2 z3 * l2 y0 y1 y2 y3 := by
  intro l2 c2
  -- Plancherel identity on Z_4 in Int:
  -- 4 * c2(a, b) = A(a)*A(b) + B(a)*B(b) + 2*C(a)*C(b),
  -- where A(a) = (a0+a1+a2+a3)^2, B(a) = (a0-a1+a2-a3)^2, C(a) = (a0-a2)^2 + (a1-a3)^2.
  let A : Int → Int → Int → Int → Int := fun a0 a1 a2 a3 => (a0 + a1 + a2 + a3) * (a0 + a1 + a2 + a3)
  let B : Int → Int → Int → Int → Int := fun a0 a1 a2 a3 => (a0 - a1 + a2 - a3) * (a0 - a1 + a2 - a3)
  let C : Int → Int → Int → Int → Int := fun a0 a1 a2 a3 =>
    (a0 - a2) * (a0 - a2) + (a1 - a3) * (a1 - a3)
  have hPlanch1 : ∀ a0 a1 a2 a3 : Int,
      4 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) = A a0 a1 a2 a3 + B a0 a1 a2 a3 + 2 * C a0 a1 a2 a3 := by
    intro a0 a1 a2 a3; dsimp only [A, B, C]
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have c01 : a1 * a0 = a0 * a1 := Int.mul_comm ..
    have c02 : a2 * a0 = a0 * a2 := Int.mul_comm ..
    have c03 : a3 * a0 = a0 * a3 := Int.mul_comm ..
    have c12 : a2 * a1 = a1 * a2 := Int.mul_comm ..
    have c13 : a3 * a1 = a1 * a3 := Int.mul_comm ..
    have c23 : a3 * a2 = a2 * a3 := Int.mul_comm ..
    omega
  have hConvZ4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Int,
      let d0 := a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3
      let d1 := a0 * b3 + a1 * b0 + a2 * b1 + a3 * b2
      let d2 := a0 * b2 + a1 * b3 + a2 * b0 + a3 * b1
      let d3 := a0 * b1 + a1 * b2 + a2 * b3 + a3 * b0
      A d0 d1 d2 d3 = A a0 a1 a2 a3 * A b0 b1 b2 b3 ∧
      B d0 d1 d2 d3 = B a0 a1 a2 a3 * B b0 b1 b2 b3 ∧
      C d0 d1 d2 d3 = C a0 a1 a2 a3 * C b0 b1 b2 b3 := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 d3
    have hS : d0 + d1 + d2 + d3 = (a0 + a1 + a2 + a3) * (b0 + b1 + b2 + b3) := by
      dsimp only [d0, d1, d2, d3]; simp only [Int.add_mul, Int.mul_add]; omega
    have hAlt : d0 - d1 + d2 - d3 = (a0 - a1 + a2 - a3) * (b0 - b1 + b2 - b3) := by
      dsimp only [d0, d1, d2, d3]; simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]; omega
    have hR : d0 - d2 = (a0 - a2) * (b0 - b2) + (a1 - a3) * (b1 - b3) := by
      dsimp only [d0, d2]; simp only [Int.sub_mul, Int.mul_sub]; omega
    have hI : d1 - d3 = (a1 - a3) * (b0 - b2) - (a0 - a2) * (b1 - b3) := by
      dsimp only [d1, d3]; simp only [Int.sub_mul, Int.mul_sub]; omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [A]; rw [hS]; ac_rfl
    · dsimp only [B]; rw [hAlt]; ac_rfl
    · dsimp only [C]; rw [hR, hI]
      -- Brahmagupta-Fibonacci identity: (u*v + w*t)^2 + (w*v - u*t)^2 = (u^2 + w^2)*(v^2 + t^2)!
      let u := a0 - a2; let w := a1 - a3; let v := b0 - b2; let t := b1 - b3
      change (u * v + w * t) * (u * v + w * t) + (w * v - u * t) * (w * v - u * t) =
             (u * u + w * w) * (v * v + t * t)
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have e1 : u * v * (u * v) = u * u * (v * v) := by ac_rfl
      have e2 : w * t * (w * t) = w * w * (t * t) := by ac_rfl
      have e3 : w * v * (w * v) = w * w * (v * v) := by ac_rfl
      have e4 : u * t * (u * t) = u * u * (t * t) := by ac_rfl
      have e5 : u * v * (w * t) = u * w * (v * t) := by ac_rfl
      have e6 : w * t * (u * v) = u * w * (v * t) := by ac_rfl
      have e7 : w * v * (u * t) = u * w * (v * t) := by ac_rfl
      have e8 : u * t * (w * v) = u * w * (v * t) := by ac_rfl
      rw [e1, e2, e3, e4, e5, e6, e7, e8]; omega
  -- Spectral box bounds for any nonneg (a0, a1, a2, a3 : Nat):
  -- 0 ≤ B ≤ A and 0 ≤ 2*C ≤ A + B!
  have hSpecBounds : ∀ a0 a1 a2 a3 : Nat,
      let ia0 : Int := a0; let ia1 : Int := a1; let ia2 : Int := a2; let ia3 : Int := a3
      0 ≤ A ia0 ia1 ia2 ia3 ∧ 0 ≤ B ia0 ia1 ia2 ia3 ∧ B ia0 ia1 ia2 ia3 ≤ A ia0 ia1 ia2 ia3 ∧
      0 ≤ 2 * C ia0 ia1 ia2 ia3 ∧ 2 * C ia0 ia1 ia2 ia3 ≤ A ia0 ia1 ia2 ia3 + B ia0 ia1 ia2 ia3 := by
    intro a0 a1 a2 a3 ia0 ia1 ia2 ia3
    have hBA : A ia0 ia1 ia2 ia3 - B ia0 ia1 ia2 ia3 = 4 * ((ia0 + ia2) * (ia1 + ia3)) := by
      dsimp only [A, B]; simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have c01 : ia1 * ia0 = ia0 * ia1 := Int.mul_comm ..
      have c02 : ia2 * ia0 = ia0 * ia2 := Int.mul_comm ..
      have c03 : ia3 * ia0 = ia0 * ia3 := Int.mul_comm ..
      have c12 : ia2 * ia1 = ia1 * ia2 := Int.mul_comm ..
      have c13 : ia3 * ia1 = ia1 * ia3 := Int.mul_comm ..
      have c23 : ia3 * ia2 = ia2 * ia3 := Int.mul_comm ..
      omega
    have hCB : A ia0 ia1 ia2 ia3 + B ia0 ia1 ia2 ia3 - 2 * C ia0 ia1 ia2 ia3 =
               8 * (ia0 * ia2 + ia1 * ia3) := by
      dsimp only [A, B, C]; simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have c01 : ia1 * ia0 = ia0 * ia1 := Int.mul_comm ..
      have c02 : ia2 * ia0 = ia0 * ia2 := Int.mul_comm ..
      have c03 : ia3 * ia0 = ia0 * ia3 := Int.mul_comm ..
      have c12 : ia2 * ia1 = ia1 * ia2 := Int.mul_comm ..
      have c13 : ia3 * ia1 = ia1 * ia3 := Int.mul_comm ..
      have c23 : ia3 * ia2 = ia2 * ia3 := Int.mul_comm ..
      omega
    have hA0 : 0 ≤ A ia0 ia1 ia2 ia3 := int_sq_nonneg_c _
    have hB0 : 0 ≤ B ia0 ia1 ia2 ia3 := int_sq_nonneg_c _
    have hC0 : 0 ≤ C ia0 ia1 ia2 ia3 := by
      dsimp only [C]; have := int_sq_nonneg_c (ia0 - ia2); have := int_sq_nonneg_c (ia1 - ia3); omega
    have hp1 : 0 ≤ (ia0 + ia2) * (ia1 + ia3) := int_mul_nonneg_c (by omega) (by omega)
    have hp2 : 0 ≤ ia0 * ia2 + ia1 * ia3 := by
      have := int_mul_nonneg_c (a := ia0) (b := ia2) (by omega) (by omega)
      have := int_mul_nonneg_c (a := ia1) (b := ia3) (by omega) (by omega)
      omega
    refine ⟨hA0, hB0, by omega, by omega, by omega⟩
  rcases hSpecBounds x0 x1 x2 x3 with ⟨hAx, hBx0, hBxA, hux0, huxM⟩
  rcases hSpecBounds y0 y1 y2 y3 with ⟨hAy, hBy0, hByA, huy0, huyM⟩
  rcases hSpecBounds z0 z1 z2 z3 with ⟨hAz, hBz0, hBzA, huz0, huzM⟩
  have hBox := z4_spectral_box_ineq
    (A x0 x1 x2 x3) (B x0 x1 x2 x3) (A y0 y1 y2 y3) (B y0 y1 y2 y3) (A z0 z1 z2 z3) (B z0 z1 z2 z3)
    (2 * C x0 x1 x2 x3) (2 * C y0 y1 y2 y3) (2 * C z0 z1 z2 z3)
    hAx hAy hAz hBx0 hBxA hBy0 hByA hBz0 hBzA hux0 huxM huy0 huyM huz0 huzM
  -- Translate each spectral factor back to 8 * c2 and 4 * l2!
  have h4c : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Nat,
      2 * A a0 a1 a2 a3 * A b0 b1 b2 b3 + 2 * B a0 a1 a2 a3 * B b0 b1 b2 b3 +
      2 * C a0 a1 a2 a3 * (2 * C b0 b1 b2 b3) = 8 * (c2 a0 a1 a2 a3 b0 b1 b2 b3 : Int) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    rcases hConvZ4 a0 a1 a2 a3 b0 b1 b2 b3 with ⟨hA', hB', hC'⟩
    have hP := hPlanch1
      ((a0 : Int) * b0 + a1 * b1 + a2 * b2 + a3 * b3)
      ((a0 : Int) * b3 + a1 * b0 + a2 * b1 + a3 * b2)
      ((a0 : Int) * b2 + a1 * b3 + a2 * b0 + a3 * b1)
      ((a0 : Int) * b1 + a1 * b2 + a2 * b3 + a3 * b0)
    rw [hA', hB', hC'] at hP
    have hcast : ((c2 a0 a1 a2 a3 b0 b1 b2 b3 : Nat) : Int) =
        ((a0 : Int) * b0 + a1 * b1 + a2 * b2 + a3 * b3) * ((a0 : Int) * b0 + a1 * b1 + a2 * b2 + a3 * b3) +
        ((a0 : Int) * b3 + a1 * b0 + a2 * b1 + a3 * b2) * ((a0 : Int) * b3 + a1 * b0 + a2 * b1 + a3 * b2) +
        ((a0 : Int) * b2 + a1 * b3 + a2 * b0 + a3 * b1) * ((a0 : Int) * b2 + a1 * b3 + a2 * b0 + a3 * b1) +
        ((a0 : Int) * b1 + a1 * b2 + a2 * b3 + a3 * b0) * ((a0 : Int) * b1 + a1 * b2 + a2 * b3 + a3 * b0) := by
      dsimp only [c2, l2]; push_cast; rfl
    rw [hcast]
    have e1 : 2 * C a0 a1 a2 a3 * (2 * C b0 b1 b2 b3) = 4 * (C a0 a1 a2 a3 * C b0 b1 b2 b3) := by
      have : (2 : Int) * 2 = 4 := rfl
      rw [← this]; ac_rfl
    have e2 : 2 * A a0 a1 a2 a3 * A b0 b1 b2 b3 = 2 * (A a0 a1 a2 a3 * A b0 b1 b2 b3) := by ac_rfl
    have e3 : 2 * B a0 a1 a2 a3 * B b0 b1 b2 b3 = 2 * (B a0 a1 a2 a3 * B b0 b1 b2 b3) := by ac_rfl
    rw [e1, e2, e3]; omega
  have hY4 : A y0 y1 y2 y3 + B y0 y1 y2 y3 + 2 * C y0 y1 y2 y3 = 4 * (l2 y0 y1 y2 y3 : Int) := by
    have hP := hPlanch1 y0 y1 y2 y3
    have hcast : (l2 y0 y1 y2 y3 : Int) = (y0 : Int) * y0 + y1 * y1 + y2 * y2 + y3 * y3 := by
      dsimp only [l2]; push_cast; rfl
    rw [hcast, ← hP]
  rw [h4c x0 x1 x2 x3 y0 y1 y2 y3, h4c y0 y1 y2 y3 z0 z1 z2 z3,
      h4c x0 x1 x2 x3 z0 z1 z2 z3, hY4] at hBox
  have hAy_cast : A y0 y1 y2 y3 = (((y0 + y1 + y2 + y3) * (y0 + y1 + y2 + y3) : Nat) : Int) := by
    dsimp only [A]; push_cast; rfl
  rw [hAy_cast] at hBox
  have hL : 8 * (c2 x0 x1 x2 x3 y0 y1 y2 y3 : Int) * (8 * (c2 y0 y1 y2 y3 z0 z1 z2 z3 : Int)) =
            64 * ((c2 x0 x1 x2 x3 y0 y1 y2 y3 * c2 y0 y1 y2 y3 z0 z1 z2 z3 : Nat) : Int) := by
    have h64 : (8 : Int) * 8 = 64 := rfl
    rw [← h64]; push_cast; ac_rfl
  have hR : 2 * (((y0 + y1 + y2 + y3) * (y0 + y1 + y2 + y3) : Nat) : Int) *
            (4 * (l2 y0 y1 y2 y3 : Int)) * (8 * (c2 x0 x1 x2 x3 z0 z1 z2 z3 : Int)) =
            64 * (((y0 + y1 + y2 + y3) * (y0 + y1 + y2 + y3) *
                   c2 x0 x1 x2 x3 z0 z1 z2 z3 * l2 y0 y1 y2 y3 : Nat) : Int) := by
    have hstep :
        2 * (((y0 + y1 + y2 + y3) * (y0 + y1 + y2 + y3) : Nat) : Int) *
          (4 * (l2 y0 y1 y2 y3 : Int)) * (8 * (c2 x0 x1 x2 x3 z0 z1 z2 z3 : Int)) =
        ((2 : Int) * 4 * 8) *
          ((((y0 + y1 + y2 + y3) * (y0 + y1 + y2 + y3) : Nat) : Int) *
           (c2 x0 x1 x2 x3 z0 z1 z2 z3 : Int) * (l2 y0 y1 y2 y3 : Int)) := by ac_rfl
    have h64 : (2 : Int) * 4 * 8 = 64 := rfl
    rw [hstep, h64]
    push_cast
    rfl
  rw [hL, hR] at hBox
  exact Int.ofNat_le.mp (by omega)

end Renyi2CyclicZ4

end Paper47

