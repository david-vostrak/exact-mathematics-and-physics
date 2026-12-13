-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.Statistical.PeierlsContours

def sumL {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: l => w x + sumL w l

def ND {α : Type} : List α → Prop
  | [] => True
  | x :: l => x ∉ l ∧ ND l

def rem {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: l => if y = x then l else y :: rem x l

theorem sum_rem {α : Type} [DecidableEq α] (w : α → Nat) (x : α) :
    ∀ l : List α, x ∈ l → sumL w l = w x + sumL w (rem x l)
  | [], h => absurd h List.not_mem_nil
  | y :: l, h => by
    by_cases hy : y = x
    · subst hy
      simp only [rem, ↓reduceIte]
      rfl
    · simp only [rem, hy, ↓reduceIte]
      have hx : x ∈ l := by
        cases h with
        | head => exact absurd rfl hy
        | tail _ h' => exact h'
      simp only [sumL]
      rw [sum_rem w x l hx]
      omega

theorem mem_rem_of_ne {α : Type} [DecidableEq α] (x z : α) (hzx : z ≠ x) :
    ∀ l : List α, z ∈ l → z ∈ rem x l
  | [], h => absurd h List.not_mem_nil
  | y :: l, h => by
    by_cases hy : y = x
    · subst hy
      simp only [rem, ↓reduceIte]
      cases h with
      | head => exact absurd rfl hzx
      | tail _ h' => exact h'
    · simp only [rem, hy, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_rem_of_ne x z hzx l h')

theorem sum_le_of_nd_subset {α : Type} [DecidableEq α] (w : α → Nat) :
    ∀ (L Ω : List α), ND L → (∀ z, z ∈ L → z ∈ Ω) → sumL w L ≤ sumL w Ω
  | [], Ω, _, _ => Nat.zero_le _
  | x :: L, Ω, hnd, hsub => by
    have hx : x ∈ Ω := hsub x (List.Mem.head _)
    rw [sum_rem w x Ω hx]
    simp only [sumL]
    have hsub' : ∀ z, z ∈ L → z ∈ rem x Ω := by
      intro z hz
      have hzx : z ≠ x := fun e => hnd.1 (e ▸ hz)
      exact mem_rem_of_ne x z hzx Ω (hsub z (List.Mem.tail _ hz))
    have := sum_le_of_nd_subset w L (rem x Ω) hnd.2 hsub'
    omega

def filt {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: l => if p x = true then x :: filt p l else filt p l

theorem mem_filt {α : Type} {p : α → Bool} {z : α} :
    ∀ {l : List α}, z ∈ filt p l → z ∈ l ∧ p z = true
  | [], h => absurd h List.not_mem_nil
  | x :: l, h => by
    cases hpx : p x with
    | true =>
      simp only [filt, hpx, ↓reduceIte] at h
      cases h with
      | head => exact ⟨List.Mem.head _, hpx⟩
      | tail _ h' => exact ⟨List.Mem.tail _ (mem_filt h').1, (mem_filt h').2⟩
    | false =>
      simp only [filt, hpx, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨List.Mem.tail _ (mem_filt h).1, (mem_filt h).2⟩

theorem nd_filt {α : Type} (p : α → Bool) : ∀ l : List α, ND l → ND (filt p l)
  | [], _ => trivial
  | x :: l, h => by
    cases hpx : p x with
    | true =>
      simp only [filt, hpx, ↓reduceIte]
      exact ⟨fun hm => h.1 (mem_filt hm).1, nd_filt p l h.2⟩
    | false =>
      simp only [filt, hpx, Bool.false_eq_true, ↓reduceIte]
      exact nd_filt p l h.2

def mapL {α γ : Type} (f : α → γ) : List α → List γ
  | [] => []
  | x :: l => f x :: mapL f l

theorem mem_mapL {α γ : Type} {f : α → γ} {z : γ} :
    ∀ {l : List α}, z ∈ mapL f l → ∃ x, x ∈ l ∧ f x = z
  | [], h => absurd h List.not_mem_nil
  | x :: l, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨y, hy, e⟩ := mem_mapL h'
      exact ⟨y, List.Mem.tail _ hy, e⟩

theorem nd_mapL {α γ : Type} (f : α → γ) :
    ∀ l : List α, ND l → (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) → ND (mapL f l)
  | [], _, _ => trivial
  | x :: l, h, hinj => by
    refine ⟨?_, nd_mapL f l h.2
      (fun a b ha hb e => hinj a b (List.Mem.tail _ ha) (List.Mem.tail _ hb) e)⟩
    intro hm
    obtain ⟨y, hy, e⟩ := mem_mapL hm
    have := hinj y x (List.Mem.tail _ hy) (List.Mem.head _) e
    exact h.1 (this ▸ hy)

theorem sumL_mapL {α γ : Type} (w : γ → Nat) (f : α → γ) :
    ∀ l : List α, sumL w (mapL f l) = sumL (fun x => w (f x)) l
  | [] => rfl
  | x :: l => by simp only [mapL, sumL, sumL_mapL w f l]

theorem sumL_filt {α : Type} (w : α → Nat) (p : α → Bool) :
    ∀ l : List α, sumL w (filt p l) = sumL (fun x => if p x = true then w x else 0) l
  | [] => rfl
  | x :: l => by
    cases hpx : p x with
    | true => simp only [filt, sumL, hpx, ↓reduceIte, sumL_filt w p l]
    | false => simp only [filt, sumL, hpx, Bool.false_eq_true, ↓reduceIte, sumL_filt w p l, Nat.zero_add]

theorem sumL_mono {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x, x ∈ l → f x ≤ g x) → sumL f l ≤ sumL g l
  | [], _ => Nat.le_refl _
  | x :: l, h => Nat.add_le_add (h x (List.Mem.head _))
      (sumL_mono f g l (fun y hy => h y (List.Mem.tail _ hy)))

theorem sumL_mul {α : Type} (c : Nat) (f : α → Nat) :
    ∀ l : List α, sumL (fun x => c * f x) l = c * sumL f l
  | [] => rfl
  | x :: l => by simp only [sumL, sumL_mul c f l, Nat.mul_add]

theorem sumL_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, sumL (fun x => f x + g x) l = sumL f l + sumL g l
  | [] => rfl
  | x :: l => by simp only [sumL, sumL_add f g l]; omega

theorem sumL_zero {α : Type} : ∀ l : List α, sumL (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => by simp only [sumL, sumL_zero l]

theorem sumL_swap {α β : Type} (F : α → β → Nat) (A : List α) :
    ∀ B : List β, sumL (fun a => sumL (fun b => F a b) B) A = sumL (fun b => sumL (fun a => F a b) A) B
  | [] => by simp only [sumL]; exact sumL_zero A
  | b :: B => by
    simp only [sumL]
    rw [sumL_add (fun a => F a b) (fun a => sumL (fun b => F a b) B) A, sumL_swap F A B]

theorem le_sumL {α : Type} (f : α → Nat) : ∀ (l : List α) (x : α), x ∈ l → f x ≤ sumL f l
  | [], _, h => absurd h List.not_mem_nil
  | y :: l, x, h => by
    simp only [sumL]
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ h' => exact Nat.le_trans (le_sumL f l x h') (Nat.le_add_left _ _)

theorem sumL_mul_right {α : Type} (c : Nat) (f : α → Nat) (l : List α) :
    sumL (fun x => f x * c) l = sumL f l * c := by
  rw [Nat.mul_comm, ← sumL_mul c f l]
  congr 1
  funext x
  exact Nat.mul_comm _ _

theorem sumL_ext {α : Type} (f g : α → Nat) : ∀ l : List α, (∀ x, x ∈ l → f x = g x) → sumL f l = sumL g l
  | [], _ => rfl
  | x :: l, h => by
    simp only [sumL]
    rw [h x (List.Mem.head _), sumL_ext f g l (fun y hy => h y (List.Mem.tail _ hy))]

structure Model (α β : Type) [DecidableEq α] where
  Ω : List α
  nd : ND Ω
  E : α → Nat
  M : Nat
  Ebound : ∀ σ, σ ∈ Ω → E σ ≤ M
  C : List β
  len : β → Nat
  has : β → α → Bool
  minus : α → Bool
  flip : β → α → α
  flip_mem : ∀ γ σ, σ ∈ Ω → has γ σ = true → flip γ σ ∈ Ω
  flip_inj : ∀ γ σ τ, σ ∈ Ω → τ ∈ Ω → has γ σ = true → has γ τ = true → flip γ σ = flip γ τ → σ = τ
  flip_E : ∀ γ σ, σ ∈ Ω → has γ σ = true → E (flip γ σ) + len γ = E σ
  cover : ∀ σ, σ ∈ Ω → minus σ = true → ∃ γ, γ ∈ C ∧ has γ σ = true

namespace Model

variable {α β : Type} [DecidableEq α] (S : Model α β) (p q : Nat)

def w (σ : α) : Nat := p ^ S.E σ * q ^ (S.M - S.E σ)

def Z : Nat := sumL (S.w p q) S.Ω

def Zminus : Nat := sumL (fun σ => if S.minus σ = true then S.w p q σ else 0) S.Ω

def Zc (γ : β) : Nat := sumL (fun σ => if S.has γ σ = true then S.w p q σ else 0) S.Ω

theorem weight_shift (γ : β) (σ : α) (hσ : σ ∈ S.Ω) (hh : S.has γ σ = true) :
    S.w p q σ * q ^ S.len γ = p ^ S.len γ * S.w p q (S.flip γ σ) := by
  have e := S.flip_E γ σ hσ hh
  have b := S.Ebound σ hσ
  unfold w
  rw [← e]
  have hM : S.M - S.E (S.flip γ σ) = (S.M - (S.E (S.flip γ σ) + S.len γ)) + S.len γ := by omega
  rw [hM, Nat.pow_add, Nat.pow_add]
  ac_rfl

theorem peierls_single (γ : β) : S.Zc p q γ * q ^ S.len γ ≤ p ^ S.len γ * S.Z p q := by
  unfold Zc Z
  rw [← sumL_filt, ← sumL_mul_right]
  have hm : ∀ σ, σ ∈ filt (S.has γ) S.Ω → S.w p q σ * q ^ S.len γ = p ^ S.len γ * S.w p q (S.flip γ σ) :=
    fun σ h => S.weight_shift p q γ σ (mem_filt h).1 (mem_filt h).2
  rw [sumL_ext _ _ _ hm, sumL_mul, ← sumL_mapL]
  apply Nat.mul_le_mul_left
  apply sum_le_of_nd_subset
  · apply nd_mapL
    · exact nd_filt _ _ S.nd
    · intro x y hx hy e
      exact S.flip_inj γ x y (mem_filt hx).1 (mem_filt hy).1 (mem_filt hx).2 (mem_filt hy).2 e
  · intro z hz
    obtain ⟨x, hx, e⟩ := mem_mapL hz
    rw [← e]
    exact S.flip_mem γ x (mem_filt hx).1 (mem_filt hx).2

theorem union_bound : S.Zminus p q ≤ sumL (fun γ => S.Zc p q γ) S.C := by
  unfold Zminus Zc
  rw [sumL_swap (fun γ σ => if S.has γ σ = true then S.w p q σ else 0) S.C S.Ω]
  apply sumL_mono
  intro σ hσ
  cases hm : S.minus σ with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
  | true =>
    simp only [↓reduceIte]
    obtain ⟨γ, hγ, hh⟩ := S.cover σ hσ hm
    have := le_sumL (fun γ => if S.has γ σ = true then S.w p q σ else 0) S.C γ hγ
    simp only [hh, ↓reduceIte] at this
    exact this

theorem peierls_sum (K : Nat) (hK : ∀ γ, γ ∈ S.C → S.len γ ≤ K) :
    S.Zminus p q * q ^ K ≤ S.Z p q * sumL (fun γ => p ^ S.len γ * q ^ (K - S.len γ)) S.C := by
  have u := Nat.mul_le_mul_right (q ^ K) (S.union_bound p q)
  refine Nat.le_trans u ?_
  rw [← sumL_mul_right, ← sumL_mul]
  apply sumL_mono
  intro γ hγ
  have hs := S.peierls_single p q γ
  have e : q ^ K = q ^ S.len γ * q ^ (K - S.len γ) := by
    rw [← Nat.pow_add]
    congr 1
    have := hK γ hγ
    omega
  rw [e, ← Nat.mul_assoc]
  calc S.Zc p q γ * q ^ S.len γ * q ^ (K - S.len γ)
      ≤ p ^ S.len γ * S.Z p q * q ^ (K - S.len γ) := Nat.mul_le_mul_right _ hs
    _ = S.Z p q * (p ^ S.len γ * q ^ (K - S.len γ)) := by ac_rfl

end Model

def cntLen {β : Type} (C : List β) (len : β → Nat) (L : Nat) : Nat :=
  sumL (fun γ => if len γ = L then 1 else 0) C

def G {β : Type} (C : List β) (len : β → Nat) (K : Nat) : Nat :=
  sumL (fun γ => if len γ ≤ K then 9 ^ (K - len γ) else 0) C

def bnd (L : Nat) : Nat := if 4 ≤ L then 2 * L * 3 ^ (L - 1) else 0

def Bser : Nat → Nat
  | 0 => bnd 0
  | K + 1 => 9 * Bser K + bnd (K + 1)

theorem G_zero {β : Type} (C : List β) (len : β → Nat) : G C len 0 = cntLen C len 0 := by
  unfold G cntLen
  apply sumL_ext
  intro γ _
  by_cases h : len γ = 0
  · simp only [h, Nat.le_refl, ↓reduceIte, Nat.sub_zero, Nat.pow_zero]
  · have h' : ¬ len γ ≤ 0 := by omega
    simp only [h, h', ↓reduceIte]

theorem G_succ {β : Type} (C : List β) (len : β → Nat) (K : Nat) :
    G C len (K + 1) = 9 * G C len K + cntLen C len (K + 1) := by
  unfold G cntLen
  rw [← sumL_mul, ← sumL_add]
  apply sumL_ext
  intro γ _
  by_cases h1 : len γ ≤ K
  · have h2 : len γ ≤ K + 1 := by omega
    have h3 : ¬ len γ = K + 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte, Nat.add_zero]
    rw [show K + 1 - len γ = (K - len γ) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  · by_cases h3 : len γ = K + 1
    · rw [h3]
      simp only [show ¬ (K + 1 ≤ K) by omega, Nat.le_refl, ↓reduceIte, Nat.sub_self, Nat.pow_zero,
        Nat.mul_zero, Nat.zero_add]
    · have h2 : ¬ len γ ≤ K + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, Nat.mul_zero, Nat.add_zero]

theorem G_le_B {β : Type} (C : List β) (len : β → Nat) (hc : ∀ L, cntLen C len L ≤ bnd L) :
    ∀ K, G C len K ≤ Bser K := by
  intro K
  induction K with
  | zero => rw [G_zero]; exact hc 0
  | succ K ih =>
    rw [G_succ]
    show 9 * G C len K + cntLen C len (K + 1) ≤ 9 * Bser K + bnd (K + 1)
    exact Nat.add_le_add (Nat.mul_le_mul_left 9 ih) (hc (K + 1))

theorem Bser_small : Bser 3 = 0 := by decide

theorem bser_step (d X B Y : Nat) (ih : 18 * B + X * (6 * d + 27) = Y) :
    18 * (9 * B + 2 * (d + 4) * X) + X * 3 * (6 * (d + 1) + 27) = Y * 9 := by
  have e1 : 2 * (d + 4) * X = 2 * (d * X) + 8 * X := by
    rw [Nat.mul_assoc, Nat.add_mul]; omega
  have e2 : X * 3 * (6 * (d + 1) + 27) = 18 * (d * X) + 99 * X := by
    rw [Nat.mul_comm X 3, Nat.mul_assoc 3 X, Nat.mul_comm X, Nat.add_mul, Nat.mul_assoc 6 (d + 1) X,
      Nat.add_mul d 1 X]
    omega
  have e3 : X * (6 * d + 27) = 6 * (d * X) + 27 * X := by
    rw [Nat.mul_comm X, Nat.add_mul, Nat.mul_assoc]
  rw [e1, e2]
  rw [e3] at ih
  omega

theorem Bser_identity : ∀ d, 18 * Bser (d + 3) + 3 ^ (d + 3) * (6 * d + 27) = 9 ^ (d + 3) := by
  intro d
  induction d with
  | zero => decide
  | succ d ih =>
    have hb : Bser (d + 1 + 3) = 9 * Bser (d + 3) + 2 * (d + 4) * 3 ^ (d + 3) := by
      show 9 * Bser (d + 3) + bnd (d + 3 + 1) = _
      unfold bnd
      simp only [show 4 ≤ d + 3 + 1 by omega, ↓reduceIte]
      rw [show d + 3 + 1 - 1 = d + 3 by omega, show d + 3 + 1 = d + 4 by omega]
    rw [hb, show d + 1 + 3 = (d + 3) + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    exact bser_step d (3 ^ (d + 3)) (Bser (d + 3)) (9 ^ (d + 3)) ih

theorem Bser_bound (K : Nat) : 18 * Bser K ≤ 9 ^ K := by
  rcases Nat.lt_or_ge K 3 with h | h
  · have : Bser K = 0 := by
      rcases K with _ | _ | _ | K
      · decide
      · decide
      · decide
      · omega
    rw [this]
    exact Nat.zero_le _
  · obtain ⟨d, rfl⟩ : ∃ d, K = d + 3 := ⟨K - 3, by omega⟩
    have := Bser_identity d
    omega

theorem term_bound (p q K l : Nat) (h9 : 9 * p ≤ q) (hl : l ≤ K) :
    p ^ l * q ^ (K - l) * 9 ^ K ≤ q ^ K * 9 ^ (K - l) := by
  have h1 : (p * 9) ^ l ≤ q ^ l := Nat.pow_le_pow_left (by rw [Nat.mul_comm]; exact h9) l
  have e1 : 9 ^ K = 9 ^ l * 9 ^ (K - l) := by rw [← Nat.pow_add]; congr 1; omega
  have e2 : q ^ K = q ^ l * q ^ (K - l) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e1, e2]
  calc p ^ l * q ^ (K - l) * (9 ^ l * 9 ^ (K - l))
      = (p * 9) ^ l * (q ^ (K - l) * 9 ^ (K - l)) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ q ^ l * (q ^ (K - l) * 9 ^ (K - l)) := Nat.mul_le_mul_right _ h1
    _ = q ^ l * q ^ (K - l) * 9 ^ (K - l) := by ac_rfl

namespace Model

variable {α β : Type} [DecidableEq α] (S : Model α β)

theorem peierls_bound (p q K : Nat) (hq : 0 < q) (h9 : 9 * p ≤ q)
    (hK : ∀ γ, γ ∈ S.C → S.len γ ≤ K) (hc : ∀ L, cntLen S.C S.len L ≤ bnd L) :
    18 * S.Zminus p q ≤ S.Z p q := by
  have ps := S.peierls_sum p q K hK
  have hsum : sumL (fun γ => p ^ S.len γ * q ^ (K - S.len γ)) S.C * 9 ^ K ≤ q ^ K * Bser K := by
    rw [← sumL_mul_right]
    have hG : sumL (fun γ => q ^ K * 9 ^ (K - S.len γ)) S.C = q ^ K * G S.C S.len K := by
      unfold G
      rw [← sumL_mul]
      apply sumL_ext
      intro γ hγ
      simp only [hK γ hγ, ↓reduceIte]
    calc sumL (fun γ => p ^ S.len γ * q ^ (K - S.len γ) * 9 ^ K) S.C
        ≤ sumL (fun γ => q ^ K * 9 ^ (K - S.len γ)) S.C :=
          sumL_mono _ _ _ (fun γ hγ => term_bound p q K (S.len γ) h9 (hK γ hγ))
      _ = q ^ K * G S.C S.len K := hG
      _ ≤ q ^ K * Bser K := Nat.mul_le_mul_left _ (G_le_B S.C S.len hc K)
  have hpos : 0 < q ^ K * 9 ^ K := Nat.mul_pos (Nat.pow_pos hq) (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc 18 * S.Zminus p q * (q ^ K * 9 ^ K)
      = 18 * (S.Zminus p q * q ^ K * 9 ^ K) := by ac_rfl
    _ ≤ 18 * (S.Z p q * sumL (fun γ => p ^ S.len γ * q ^ (K - S.len γ)) S.C * 9 ^ K) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ps)
    _ = S.Z p q * (sumL (fun γ => p ^ S.len γ * q ^ (K - S.len γ)) S.C * 9 ^ K) * 18 := by ac_rfl
    _ ≤ S.Z p q * (q ^ K * Bser K) * 18 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum)
    _ = S.Z p q * q ^ K * (18 * Bser K) := by ac_rfl
    _ ≤ S.Z p q * q ^ K * 9 ^ K := Nat.mul_le_mul_left _ (Bser_bound K)
    _ = S.Z p q * (q ^ K * 9 ^ K) := by ac_rfl

end Model

def rev4 (d : Fin 4) : Fin 4 := d + 2

def nbB : List (Fin 4) → Bool
  | [] => true
  | [_] => true
  | d :: e :: w => decide (e ≠ rev4 d) && nbB (e :: w)

def allowed (e : Fin 4) : List (Fin 4) := filt (fun d => decide (e ≠ rev4 d)) [0, 1, 2, 3]

def ext1 : List (Fin 4) → List (List (Fin 4))
  | [] => []
  | e :: w => mapL (fun d => d :: e :: w) (allowed e)

def extAll : List (List (Fin 4)) → List (List (Fin 4))
  | [] => []
  | w :: ws => ext1 w ++ extAll ws

def gen : Nat → List (List (Fin 4))
  | 0 => [[0], [1], [2], [3]]
  | L + 1 => extAll (gen L)

theorem allowed_length : ∀ e : Fin 4, (allowed e).length = 3 := by decide

theorem length_mapL {α γ : Type} (f : α → γ) : ∀ l : List α, (mapL f l).length = l.length
  | [] => rfl
  | _ :: l => by simp only [mapL, List.length_cons, length_mapL f l]

theorem gen_lengths : ∀ L, ∀ w, w ∈ gen L → w.length = L + 1 := by
  intro L
  induction L with
  | zero => intro w h; revert w; decide
  | succ L ih =>
    intro w h
    have key : ∀ ws : List (List (Fin 4)), (∀ v, v ∈ ws → v.length = L + 1) →
        ∀ u, u ∈ extAll ws → u.length = L + 2 := by
      intro ws
      induction ws with
      | nil => intro _ u hu; exact absurd hu List.not_mem_nil
      | cons v ws ihw =>
        intro hv u hu
        simp only [extAll] at hu
        rcases List.mem_append.mp hu with h1 | h2
        · cases v with
          | nil => exact absurd h1 List.not_mem_nil
          | cons e w' =>
            obtain ⟨d, _, hd⟩ := mem_mapL h1
            rw [← hd]
            have := hv (e :: w') (List.Mem.head _)
            simp only [List.length_cons] at this ⊢
            omega
        · exact ihw (fun v' hv' => hv v' (List.Mem.tail _ hv')) u h2
    exact key (gen L) (ih) w h

theorem gen_length : ∀ L, (gen L).length = 4 * 3 ^ L := by
  intro L
  induction L with
  | zero => rfl
  | succ L ih =>
    have key : ∀ ws : List (List (Fin 4)), (∀ v, v ∈ ws → v ≠ []) →
        (extAll ws).length = 3 * ws.length := by
      intro ws
      induction ws with
      | nil => intro _; rfl
      | cons v ws ihw =>
        intro hv
        simp only [extAll, List.length_append, List.length_cons]
        rw [ihw (fun v' hv' => hv v' (List.Mem.tail _ hv'))]
        cases v with
        | nil => exact absurd rfl (hv [] (List.Mem.head _))
        | cons e w' =>
          simp only [ext1, length_mapL, allowed_length]
          omega
    show (extAll (gen L)).length = 4 * 3 ^ (L + 1)
    rw [key (gen L) (fun v hv h0 => by
      have := gen_lengths L v hv
      rw [h0, List.length_nil] at this
      omega), ih, Nat.pow_succ]
    ac_rfl

theorem mem_filt_of {α : Type} {p : α → Bool} {z : α} :
    ∀ {l : List α}, z ∈ l → p z = true → z ∈ filt p l
  | [], h, _ => absurd h List.not_mem_nil
  | x :: l, h, hp => by
    cases hpx : p x with
    | true =>
      simp only [filt, hpx, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_filt_of h' hp)
    | false =>
      simp only [filt, hpx, Bool.false_eq_true, ↓reduceIte]
      cases h with
      | head => rw [hp] at hpx; exact absurd hpx (by decide)
      | tail _ h' => exact mem_filt_of h' hp

theorem mem_mapL_of {α γ : Type} (f : α → γ) {x : α} : ∀ {l : List α}, x ∈ l → f x ∈ mapL f l
  | [], h => absurd h List.not_mem_nil
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_mapL_of f h')

theorem mem_extAll {v u : List (Fin 4)} : ∀ {ws : List (List (Fin 4))}, v ∈ ws → u ∈ ext1 v →
    u ∈ extAll ws
  | [], h, _ => absurd h List.not_mem_nil
  | _ :: ws, h, hu => by
    simp only [extAll]
    cases h with
    | head => exact List.mem_append.mpr (Or.inl hu)
    | tail _ h' => exact List.mem_append.mpr (Or.inr (mem_extAll h' hu))

theorem all_dirs : ∀ d : Fin 4, d ∈ ([0, 1, 2, 3] : List (Fin 4)) := by decide

theorem gen_complete : ∀ L, ∀ w : List (Fin 4), nbB w = true → w.length = L + 1 → w ∈ gen L := by
  intro L
  induction L with
  | zero =>
    intro w _ hl
    match w, hl with
    | [d], _ => revert d; decide
  | succ L ih =>
    intro w hnb hl
    match w, hnb, hl with
    | d :: e :: w', hnb, hl =>
      simp only [nbB, Bool.and_eq_true, decide_eq_true_eq] at hnb
      have hw' := ih (e :: w') hnb.2 (by simp only [List.length_cons] at hl ⊢; omega)
      show d :: e :: w' ∈ extAll (gen L)
      apply mem_extAll hw'
      simp only [ext1]
      exact mem_mapL_of (fun d => d :: e :: w') (mem_filt_of (all_dirs d) (by simp only [decide_eq_true_eq]; exact hnb.1))

theorem sumL_one_length {α : Type} : ∀ l : List α, sumL (fun _ => 1) l = l.length
  | [] => rfl
  | _ :: l => by simp only [sumL, List.length_cons, sumL_one_length l]; omega

theorem contour_count (L : Nat) (S : List (List (Fin 4))) (hnd : ND S)
    (hS : ∀ w, w ∈ S → nbB w = true ∧ w.length = L + 1) : S.length ≤ 4 * 3 ^ L := by
  rw [← gen_length L, ← sumL_one_length S, ← sumL_one_length (gen L)]
  exact sum_le_of_nd_subset _ S (gen L) hnd (fun w hw => gen_complete L w (hS w hw).1 (hS w hw).2)

theorem origin_count_arith (L : Nat) : L / 2 * (4 * 3 ^ (L - 1)) ≤ 2 * L * 3 ^ (L - 1) := by
  have h : L / 2 * 4 ≤ 2 * L := by omega
  calc L / 2 * (4 * 3 ^ (L - 1)) = (L / 2 * 4) * 3 ^ (L - 1) := (Nat.mul_assoc _ _ _).symm
    _ ≤ (2 * L) * 3 ^ (L - 1) := Nat.mul_le_mul_right _ h

theorem bnd_of_count (L c : Nat) (h4 : 4 ≤ L) (hc : c ≤ L / 2 * (4 * 3 ^ (L - 1))) : c ≤ bnd L := by
  unfold bnd
  simp only [h4, ↓reduceIte]
  exact Nat.le_trans hc (origin_count_arith L)

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f k

def spin (s n i j : Nat) : Bool := s.testBit (i * n + j)

def bnd2 (n i j : Nat) : Nat :=
  (if i = 0 then 1 else 0) + (if i + 1 = n then 1 else 0) +
  (if j = 0 then 1 else 0) + (if j + 1 = n then 1 else 0)

def siteE (n s t : Nat) : Nat :=
  let i := t / n
  let j := t % n
  (if spin s n i j then bnd2 n i j else 0) +
  (if j + 1 < n ∧ spin s n i j ≠ spin s n i (j + 1) then 1 else 0) +
  (if i + 1 < n ∧ spin s n i j ≠ spin s n (i + 1) j then 1 else 0)

def boxE (n s : Nat) : Nat := sumTo (siteE n s) (n * n)

def boxZ (n M q : Nat) : Nat := sumTo (fun s => q ^ (M - boxE n s)) (2 ^ (n * n))

def boxZminus (n M q o : Nat) : Nat :=
  sumTo (fun s => if s.testBit o then q ^ (M - boxE n s) else 0) (2 ^ (n * n))

theorem box1_check : 18 * boxZminus 1 4 9 0 ≤ boxZ 1 4 9 := by decide
theorem box2_check : 18 * boxZminus 2 12 9 0 ≤ boxZ 2 12 9 := by decide
set_option maxRecDepth 200000 in
theorem box3_check : 18 * boxZminus 3 24 9 4 ≤ boxZ 3 24 9 := by decide

theorem sumTo_add (f : Nat → Nat) (a : Nat) : ∀ b, sumTo f (a + b) = sumTo f a + sumTo (fun j => f (a + j)) b
  | 0 => rfl
  | b + 1 => by
    show sumTo f (a + b) + f (a + b) = sumTo f a + (sumTo (fun j => f (a + j)) b + f (a + b))
    rw [sumTo_add f a b, Nat.add_assoc]

theorem sumTo_mono (f g : Nat → Nat) : ∀ n, (∀ t, t < n → f t ≤ g t) → sumTo f n ≤ sumTo g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (sumTo_mono f g n (fun t ht => h t (by omega))) (h n (by omega))

theorem sumTo_ext (f g : Nat → Nat) : ∀ n, (∀ t, t < n → f t = g t) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    show sumTo f n + f n = sumTo g n + g n
    rw [sumTo_ext f g n (fun t ht => h t (by omega)), h n (by omega)]

theorem sumTo_plus (f g : Nat → Nat) : ∀ n, sumTo (fun t => f t + g t) n = sumTo f n + sumTo g n
  | 0 => rfl
  | n + 1 => by
    show sumTo (fun t => f t + g t) n + (f n + g n) = sumTo f n + f n + (sumTo g n + g n)
    rw [sumTo_plus f g n]
    omega

theorem sumTo_grid (f : Nat → Nat) (n : Nat) :
    ∀ m, sumTo f (m * n) = sumTo (fun i => sumTo (fun j => f (i * n + j)) n) m
  | 0 => by rw [Nat.zero_mul]; rfl
  | m + 1 => by
    rw [Nat.succ_mul, sumTo_add, sumTo_grid f n m]
    rfl

theorem sumTo_swap (g : Nat → Nat → Nat) (n : Nat) :
    ∀ m, sumTo (fun i => sumTo (fun j => g i j) n) m = sumTo (fun j => sumTo (fun i => g i j) m) n
  | 0 => by
    show 0 = sumTo (fun _ => 0) n
    induction n with
    | zero => rfl
    | succ n ih => show 0 = sumTo (fun _ => 0) n + 0; rw [← ih]
  | m + 1 => by
    show sumTo (fun i => sumTo (fun j => g i j) n) m + sumTo (fun j => g m j) n
      = sumTo (fun j => sumTo (fun i => g i j) m + g m j) n
    rw [sumTo_swap g n m, sumTo_plus]

theorem sumTo_one (f : Nat → Nat) : sumTo f 1 = f 0 := Nat.zero_add _

def chg (b : Nat → Bool) (i : Nat) : Nat := if b i = b (i + 1) then 0 else 1

def ind (c : Bool) : Nat := if c = true then 1 else 0

theorem up_claim (b : Nat → Bool) : ∀ k, b k = true → 1 ≤ ind (b 0) + sumTo (chg b) k
  | 0, h => by simp only [ind, h, ↓reduceIte, sumTo]; omega
  | k + 1, h => by
    show 1 ≤ ind (b 0) + (sumTo (chg b) k + chg b k)
    cases hk : b k with
    | true => have := up_claim b k hk; omega
    | false =>
      have : chg b k = 1 := by
        unfold chg
        rw [hk, h]
        rfl
      omega

theorem down_claim (b : Nat → Bool) (N : Nat) :
    ∀ d k, k + d = N → b k = true → 1 ≤ ind (b N) + sumTo (fun j => chg b (k + j)) d
  | 0, k, hd, h => by
    rw [Nat.add_zero] at hd
    subst hd
    simp only [ind, h, ↓reduceIte, sumTo]
    omega
  | d + 1, k, hd, h => by
    have split := sumTo_add (fun j => chg b (k + j)) 1 d
    rw [Nat.add_comm 1 d] at split
    rw [split]
    show 1 ≤ ind (b N) + (sumTo (fun j => chg b (k + j)) 0 + chg b (k + 0)
      + sumTo (fun j => chg b (k + (1 + j))) d)
    cases hk : b (k + 1) with
    | true =>
      have ih := down_claim b N d (k + 1) (by omega) hk
      have e : sumTo (fun j => chg b (k + (1 + j))) d = sumTo (fun j => chg b (k + 1 + j)) d :=
        sumTo_ext _ _ d (fun t _ => by rw [Nat.add_assoc])
      rw [e]
      omega
    | false =>
      have : chg b (k + 0) = 1 := by
        unfold chg
        rw [Nat.add_zero, h, hk]
        rfl
      omega

theorem column_two (b : Nat → Bool) (n : Nat) (k : Nat) (hk : k < n) (hb : b k = true) :
    2 ≤ ind (b 0) + ind (b (n - 1)) + sumTo (chg b) (n - 1) := by
  have u := up_claim b k hb
  have d := down_claim b (n - 1) (n - 1 - k) k (by omega) hb
  have s := sumTo_add (chg b) k (n - 1 - k)
  rw [show k + (n - 1 - k) = n - 1 by omega] at s
  omega

def colTerm (b : Nat → Bool) (n i : Nat) : Nat :=
  (if b i = true then (if i = 0 then 1 else 0) + (if i + 1 = n then 1 else 0) else 0) +
  (if i + 1 < n ∧ b i ≠ b (i + 1) then 1 else 0)

set_option linter.unusedSimpArgs false in
theorem colTerm_sum (b : Nat → Bool) (n : Nat) (hn : 0 < n) :
    sumTo (colTerm b n) n = ind (b 0) + ind (b (n - 1)) + sumTo (chg b) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have e1 := sumTo_add (colTerm b (m + 1)) 1 m
  rw [Nat.add_comm 1 m] at e1
  rw [e1, sumTo_one]
  cases m with
  | zero =>
    simp only [colTerm, sumTo, ind]
    cases b 0 <;> simp only [show ¬ (0 + 1 < 0 + 1) by omega, ↓reduceIte, ne_eq, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, and_true, and_false, true_and, false_and, Nat.add_zero, Nat.zero_add] <;> (try omega)
  | succ m =>
    have e2 := sumTo_add (fun j => colTerm b (m + 2) (1 + j)) m 1
    rw [e2, sumTo_one]
    have e3 : sumTo (chg b) (m + 1) = chg b 0 + sumTo (fun j => chg b (1 + j)) m := by
      have := sumTo_add (chg b) 1 m
      rw [Nat.add_comm 1 m] at this
      rw [this, sumTo_one]
    rw [e3]
    have mid : sumTo (fun j => colTerm b (m + 2) (1 + j)) m = sumTo (fun j => chg b (1 + j)) m := by
      apply sumTo_ext
      intro t ht
      unfold colTerm chg
      have h1 : ¬ (1 + t = 0) := by omega
      have h2 : ¬ (1 + t + 1 = m + 2) := by omega
      have h3 : 1 + t + 1 < m + 2 := by omega
      cases b (1 + t) <;> cases b (1 + t + 1) <;> simp only [h1, h2, h3, ↓reduceIte, ne_eq, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, and_true, and_false, true_and, false_and, Nat.add_zero, Nat.zero_add] <;> (try omega)
    rw [mid]
    unfold colTerm chg ind
    rw [show 1 + (m + 0) = m + 1 by omega]
    have h4 : 0 + 1 < m + 2 := by omega
    have h5 : ¬ (m + 1 + 1 < m + 2) := by omega
    cases b 0 <;> cases b 1 <;> cases b (m + 1) <;> simp only [h4, h5, show ¬ (m + 1 = 0) by omega, show (m + 1 + 1 = m + 2) by omega, show ¬ (0 + 1 = m + 2) by omega, ↓reduceIte, ne_eq, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, and_true, and_false, true_and, false_and, Nat.add_zero, Nat.zero_add] <;> (try omega)

def vpart (n s t : Nat) : Nat :=
  (if spin s n (t / n) (t % n) = true then
    (if t / n = 0 then 1 else 0) + (if t / n + 1 = n then 1 else 0) else 0) +
  (if t / n + 1 < n ∧ spin s n (t / n) (t % n) ≠ spin s n (t / n + 1) (t % n) then 1 else 0)

theorem vpart_le (n s t : Nat) : vpart n s t ≤ siteE n s t := by
  unfold vpart siteE bnd2
  cases h : spin s n (t / n) (t % n) <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem boxE_ge_vertical (n s : Nat) : sumTo (vpart n s) (n * n) ≤ boxE n s :=
  sumTo_mono _ _ _ (fun t _ => vpart_le n s t)

theorem vpart_grid (n s i j : Nat) (hj : j < n) :
    vpart n s (i * n + j) = colTerm (fun i => spin s n i j) n i := by
  have hn : 0 < n := by omega
  have hd : (i * n + j) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right j i hn, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hm : (i * n + j) % n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  unfold vpart colTerm
  rw [hd, hm]

theorem sumTo_const (c : Nat) : ∀ d, sumTo (fun _ => c) d = c * d
  | 0 => rfl
  | d + 1 => by
    show sumTo (fun _ => c) d + c = c * (d + 1)
    rw [sumTo_const c d, Nat.mul_succ]

theorem sumTo_window (f : Nat → Nat) (n c0 d : Nat) (h : c0 + d ≤ n) :
    sumTo (fun k => f (c0 + k)) d ≤ sumTo f n := by
  obtain ⟨e, he⟩ : ∃ e, n = c0 + (d + e) := ⟨n - (c0 + d), by omega⟩
  rw [he, sumTo_add, sumTo_add (fun j => f (c0 + j)) d e]
  omega

theorem axis_crossing (n s r c0 d : Nat) (hr : r < n) (hc : c0 + d ≤ n)
    (hrun : ∀ k, k < d → spin s n r (c0 + k) = true) : 2 * d ≤ boxE n s := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [hd]; exact Nat.zero_le _
  have hn : 0 < n := by omega
  refine Nat.le_trans ?_ (boxE_ge_vertical n s)
  rw [sumTo_grid (vpart n s) n n]
  have e1 : sumTo (fun i => sumTo (fun j => vpart n s (i * n + j)) n) n
      = sumTo (fun i => sumTo (fun j => colTerm (fun i => spin s n i j) n i) n) n :=
    sumTo_ext _ _ n (fun i _ => sumTo_ext _ _ n (fun j hj => vpart_grid n s i j hj))
  rw [e1, sumTo_swap (fun i j => colTerm (fun i => spin s n i j) n i) n n]
  refine Nat.le_trans ?_ (sumTo_window (fun j => sumTo (fun i => colTerm (fun i => spin s n i j) n i) n) n c0 d hc)
  rw [show 2 * d = sumTo (fun _ => 2) d from (sumTo_const 2 d).symm]
  apply sumTo_mono
  intro k hk
  show 2 ≤ sumTo (colTerm (fun i => spin s n i (c0 + k)) n) n
  rw [colTerm_sum _ n hn]
  exact column_two (fun i => spin s n i (c0 + k)) n r hr (hrun k hk)

theorem crossing_within_half (n s r c0 d : Nat) (hr : r < n) (hc : c0 + d ≤ n)
    (hrun : ∀ k, k < d → spin s n r (c0 + k) = true) : d ≤ boxE n s / 2 := by
  have := axis_crossing n s r c0 d hr hc hrun
  omega

def rangeL : Nat → List Nat
  | 0 => []
  | k + 1 => k :: rangeL k

theorem mem_rangeL : ∀ {k x : Nat}, x ∈ rangeL k → x < k
  | 0, _, h => absurd h List.not_mem_nil
  | k + 1, x, h => by
    cases h with
    | head => exact Nat.lt_succ_self k
    | tail _ h' => exact Nat.lt_succ_of_lt (mem_rangeL h')

theorem rangeL_mem : ∀ {k x : Nat}, x < k → x ∈ rangeL k
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, x, h => by
    by_cases e : x = k
    · rw [e]; exact List.Mem.head _
    · exact List.Mem.tail _ (rangeL_mem (by omega))

theorem nd_rangeL : ∀ k, ND (rangeL k)
  | 0 => trivial
  | k + 1 => ⟨fun h => Nat.lt_irrefl k (mem_rangeL h), nd_rangeL k⟩

def nbIn (n S t : Nat) : Bool :=
  (decide (0 < t % n) && S.testBit (t - 1)) ||
  (decide (t % n + 1 < n) && S.testBit (t + 1)) ||
  (decide (n ≤ t) && S.testBit (t - n)) ||
  (decide (t + n < n * n) && S.testBit (t + n))

def grow (n allow S : Nat) : Nat :=
  sumTo (fun t => if allow.testBit t && (S.testBit t || nbIn n S t) then 2 ^ t else 0) (n * n)

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iter f k (f x)

def onEdge (n t : Nat) : Bool :=
  decide (t / n = 0) || decide (t / n + 1 = n) || decide (t % n = 0) || decide (t % n + 1 = n)

def full (n : Nat) : Nat := 2 ^ (n * n) - 1

def cluster (n o σ : Nat) : Nat :=
  iter (grow n σ) (n * n) (if σ.testBit o then 2 ^ o else 0)

def outside (n o σ : Nat) : Nat :=
  let cl := cluster n o σ
  let allow := full n ^^^ cl
  iter (grow n allow) (n * n)
    (sumTo (fun t => if onEdge n t && allow.testBit t then 2 ^ t else 0) (n * n))

def fillR (n o σ : Nat) : Nat := full n ^^^ outside n o σ

def boxModel (n o : Nat)
    (hE : ∀ σ, σ < 2 ^ (n * n) → boxE n σ ≤ 2 * n * (n + 1))
    (hF : ∀ σ, σ < 2 ^ (n * n) → σ.testBit o = true →
      σ ^^^ fillR n o σ < 2 ^ (n * n) ∧ fillR n o σ < 2 ^ (n * n) ∧ (fillR n o σ).testBit o = true ∧
      boxE n (σ ^^^ fillR n o σ) + boxE n (fillR n o σ) = boxE n σ) :
    Model Nat Nat where
  Ω := rangeL (2 ^ (n * n))
  nd := nd_rangeL _
  E := boxE n
  M := 2 * n * (n + 1)
  Ebound := fun σ h => hE σ (mem_rangeL h)
  C := filt (fun I => I.testBit o) (rangeL (2 ^ (n * n)))
  len := boxE n
  has := fun I σ => σ.testBit o && decide (fillR n o σ = I)
  minus := fun σ => σ.testBit o
  flip := fun I σ => σ ^^^ I
  flip_mem := by
    intro I σ hσ hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    rw [← hh.2]
    exact rangeL_mem (hF σ (mem_rangeL hσ) hh.1).1
  flip_inj := by
    intro I σ τ _ _ _ _ e
    have e2 : σ ^^^ I ^^^ I = τ ^^^ I ^^^ I := by rw [e]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at e2
    exact e2
  flip_E := by
    intro I σ hσ hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    rw [← hh.2]
    exact (hF σ (mem_rangeL hσ) hh.1).2.2.2
  cover := by
    intro σ hσ hm
    have hf := hF σ (mem_rangeL hσ) hm
    refine ⟨fillR n o σ, mem_filt_of (rangeL_mem hf.2.1) hf.2.2.1, ?_⟩
    simp only [hm, decide_true, Bool.and_self]

theorem box2_E : ∀ σ, σ < 2 ^ (2 * 2) → boxE 2 σ ≤ 2 * 2 * (2 + 1) := by decide

theorem box2_F : ∀ σ, σ < 2 ^ (2 * 2) → σ.testBit 0 = true →
    σ ^^^ fillR 2 0 σ < 2 ^ (2 * 2) ∧ fillR 2 0 σ < 2 ^ (2 * 2) ∧ (fillR 2 0 σ).testBit 0 = true ∧
    boxE 2 (σ ^^^ fillR 2 0 σ) + boxE 2 (fillR 2 0 σ) = boxE 2 σ := by decide

set_option maxRecDepth 100000 in
theorem box3_E : ∀ σ, σ < 2 ^ (3 * 3) → boxE 3 σ ≤ 2 * 3 * (3 + 1) := by decide

set_option maxRecDepth 100000 in
theorem box3_F : ∀ σ, σ < 2 ^ (3 * 3) → σ.testBit 4 = true →
    σ ^^^ fillR 3 4 σ < 2 ^ (3 * 3) ∧ fillR 3 4 σ < 2 ^ (3 * 3) ∧ (fillR 3 4 σ).testBit 4 = true ∧
    boxE 3 (σ ^^^ fillR 3 4 σ) + boxE 3 (fillR 3 4 σ) = boxE 3 σ := by decide

theorem box_peierls (n o : Nat)
    (hE : ∀ σ, σ < 2 ^ (n * n) → boxE n σ ≤ 2 * n * (n + 1))
    (hF : ∀ σ, σ < 2 ^ (n * n) → σ.testBit o = true →
      σ ^^^ fillR n o σ < 2 ^ (n * n) ∧ fillR n o σ < 2 ^ (n * n) ∧ (fillR n o σ).testBit o = true ∧
      boxE n (σ ^^^ fillR n o σ) + boxE n (fillR n o σ) = boxE n σ)
    (hc : ∀ L, L < 2 * n * (n + 1) + 1 →
      cntLen (filt (fun I => I.testBit o) (rangeL (2 ^ (n * n)))) (boxE n) L ≤ bnd L) :
    18 * (boxModel n o hE hF).Zminus 1 9 ≤ (boxModel n o hE hF).Z 1 9 := by
  have hK : ∀ γ, γ ∈ (boxModel n o hE hF).C → (boxModel n o hE hF).len γ ≤ 2 * n * (n + 1) :=
    fun γ hγ => hE γ (mem_rangeL (mem_filt hγ).1)
  apply Model.peierls_bound _ 1 9 (2 * n * (n + 1)) (by decide) (by decide) hK
  intro L
  by_cases hL : L < 2 * n * (n + 1) + 1
  · exact hc L hL
  · have h0 : cntLen (boxModel n o hE hF).C (boxModel n o hE hF).len L = 0 := by
      unfold cntLen
      rw [sumL_ext _ (fun _ => 0) _ (fun γ hγ => by
        have := hK γ hγ
        simp only [show ¬ ((boxModel n o hE hF).len γ = L) by omega, ↓reduceIte])]
      exact sumL_zero _
    rw [h0]
    exact Nat.zero_le _

theorem box2_count : ∀ L, L < 2 * 2 * (2 + 1) + 1 →
    cntLen (filt (fun I => I.testBit 0) (rangeL (2 ^ (2 * 2)))) (boxE 2) L ≤ bnd L := by decide

set_option maxRecDepth 100000 in
theorem box3_count : ∀ L, L < 2 * 3 * (3 + 1) + 1 →
    cntLen (filt (fun I => I.testBit 4) (rangeL (2 ^ (3 * 3)))) (boxE 3) L ≤ bnd L := by decide

theorem box2_peierls_instance :
    18 * (boxModel 2 0 box2_E box2_F).Zminus 1 9 ≤ (boxModel 2 0 box2_E box2_F).Z 1 9 :=
  box_peierls 2 0 box2_E box2_F box2_count

theorem box3_peierls_instance :
    18 * (boxModel 3 4 box3_E box3_F).Zminus 1 9 ≤ (boxModel 3 4 box3_E box3_F).Z 1 9 :=
  box_peierls 3 4 box3_E box3_F box3_count

set_option maxRecDepth 100000 in
theorem box3_model_nonvacuous :
    (boxModel 3 4 box3_E box3_F).Ω.length = 512 ∧ 0 < (boxModel 3 4 box3_E box3_F).Zminus 1 9 := by
  constructor
  · rfl
  · decide

end DiscreteMath.Statistical.PeierlsContours
