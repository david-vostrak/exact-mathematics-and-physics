-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.ExceptionalAlgebra.AlbertPolyRing

abbrev Mon := List Nat

def mev (ρ : Nat → Int) : Mon → Int
  | [] => 1
  | v :: m => ρ v * mev ρ m

def len {α : Type} : List α → Nat
  | [] => 0
  | _ :: l => len l + 1

def mmergeF : Nat → Mon → Mon → Mon
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, x :: as, [] => x :: as
  | n + 1, x :: as, y :: bs =>
    cond (Nat.ble x y) (x :: mmergeF n as (y :: bs)) (y :: mmergeF n (x :: as) bs)

def mmerge (a b : Mon) : Mon := mmergeF (len a + len b) a b

def lexCmp : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: as, y :: bs => cond (Nat.blt x y) .lt (cond (Nat.blt y x) .gt (lexCmp as bs))

def mcmp (a b : Mon) : Ordering :=
  cond (Nat.blt (len a) (len b)) .lt (cond (Nat.blt (len b) (len a)) .gt (lexCmp a b))

abbrev Terms := List (Mon × Int)

def tev (ρ : Nat → Int) : Terms → Int
  | [] => 0
  | t :: p => t.2 * mev ρ t.1 + tev ρ p

def taddF : Nat → Terms → Terms → Terms
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, t :: p', [] => t :: p'
  | n + 1, t :: p', s :: q' =>
    Ordering.casesOn (motive := fun _ => Terms) (mcmp t.1 s.1)
      (t :: taddF n p' (s :: q'))
      (cond (decide (t.2 + s.2 = 0)) (taddF n p' q') ((t.1, t.2 + s.2) :: taddF n p' q'))
      (s :: taddF n (t :: p') q')

def tadd (p q : Terms) : Terms := taddF (len p + len q) p q

def tscale (m : Mon) (c : Int) : Terms → Terms
  | [] => []
  | s :: q => (mmerge m s.1, c * s.2) :: tscale m c q

def pairUpAux : Option Terms → List Terms → List Terms
  | none, [] => []
  | some a, [] => [a]
  | none, x :: l => pairUpAux (some x) l
  | some a, x :: l => tadd a x :: pairUpAux none l

def pairUp (l : List Terms) : List Terms := pairUpAux none l

def sumSeq : List Terms → Terms
  | [] => []
  | a :: l => tadd a (sumSeq l)

def mergeAll : Nat → List Terms → Terms
  | 0, l => sumSeq l
  | n + 1, l => mergeAll n (pairUp l)

def scaleAll : Terms → Terms → List Terms
  | [], _ => []
  | t :: p, q => tscale t.1 t.2 q :: scaleAll p q

def tmul (p q : Terms) : Terms := mergeAll (len p) (scaleAll p q)

def tneg : Terms → Terms
  | [] => []
  | t :: p => (t.1, -t.2) :: tneg p

structure Poly where
  terms : Terms
  deriving DecidableEq, Repr

class Ops (R : Type) extends Add R, Sub R, Mul R, Neg R where
  zero : R

instance : Ops Int where
  add := Int.add
  sub := Int.sub
  mul := Int.mul
  neg := Int.neg
  zero := 0

instance : Ops Poly where
  add p q := ⟨tadd p.terms q.terms⟩
  sub p q := ⟨tadd p.terms (tneg q.terms)⟩
  mul p q := ⟨tmul p.terms q.terms⟩
  neg p := ⟨tneg p.terms⟩
  zero := ⟨[]⟩

def Poly.var (i : Nat) : Poly := ⟨[([i], 1)]⟩

def Poly.eval (ρ : Nat → Int) (p : Poly) : Int := tev ρ p.terms

structure IsHom {R S : Type} [Ops R] [Ops S] (f : R → S) : Prop where
  add : ∀ a b, f (a + b) = f a + f b
  sub : ∀ a b, f (a - b) = f a - f b
  mul : ∀ a b, f (a * b) = f a * f b
  neg : ∀ a, f (-a) = -f a
  zero : f Ops.zero = Ops.zero

theorem mev_append (ρ : Nat → Int) (a b : Mon) : mev ρ (a ++ b) = mev ρ a * mev ρ b := by
  induction a with
  | nil => simp only [List.nil_append, mev, Int.one_mul]
  | cons v a ih => simp only [List.cons_append, mev, ih, Int.mul_assoc]

theorem mev_mmergeF (ρ : Nat → Int) (n : Nat) :
    ∀ a b : Mon, mev ρ (mmergeF n a b) = mev ρ a * mev ρ b := by
  induction n with
  | zero => intro a b; exact mev_append ρ a b
  | succ n ih =>
    intro a b
    cases a with
    | nil => show mev ρ b = 1 * mev ρ b; rw [Int.one_mul]
    | cons x as =>
      cases b with
      | nil => show mev ρ (x :: as) = mev ρ (x :: as) * 1; rw [Int.mul_one]
      | cons y bs =>
        show mev ρ (cond (Nat.ble x y) (x :: mmergeF n as (y :: bs)) (y :: mmergeF n (x :: as) bs)) = _
        cases Nat.ble x y with
        | true => simp only [cond, mev, ih, Int.mul_assoc]
        | false =>
          simp only [cond, mev, ih]
          exact Int.mul_left_comm _ _ _

theorem mev_mmerge (ρ : Nat → Int) (a b : Mon) : mev ρ (mmerge a b) = mev ρ a * mev ρ b :=
  mev_mmergeF ρ _ a b

theorem lexCmp_eq : ∀ a b : Mon, lexCmp a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Ordering.noConfusion h
  | _ :: _, [], h => Ordering.noConfusion h
  | x :: as, y :: bs, h => by
    have h' : cond (Nat.blt x y) .lt (cond (Nat.blt y x) .gt (lexCmp as bs)) = .eq := h
    cases h1 : Nat.blt x y with
    | true => rw [h1] at h'; exact Ordering.noConfusion h'
    | false =>
      cases h2 : Nat.blt y x with
      | true => rw [h1, h2] at h'; exact Ordering.noConfusion h'
      | false =>
        rw [h1, h2] at h'
        have e1 : ¬ x < y := fun hl => by rw [Nat.blt_eq.mpr hl] at h1; contradiction
        have e2 : ¬ y < x := fun hl => by rw [Nat.blt_eq.mpr hl] at h2; contradiction
        have hxy : x = y := by omega
        rw [hxy, lexCmp_eq as bs h']

theorem mcmp_eq (a b : Mon) (h : mcmp a b = .eq) : a = b := by
  have h' : cond (Nat.blt (len a) (len b)) .lt (cond (Nat.blt (len b) (len a)) .gt (lexCmp a b)) = .eq := h
  cases h1 : Nat.blt (len a) (len b) with
  | true => rw [h1] at h'; exact Ordering.noConfusion h'
  | false =>
    cases h2 : Nat.blt (len b) (len a) with
    | true => rw [h1, h2] at h'; exact Ordering.noConfusion h'
    | false =>
      rw [h1, h2] at h'
      exact lexCmp_eq a b h'

theorem tev_append (ρ : Nat → Int) (p q : Terms) : tev ρ (p ++ q) = tev ρ p + tev ρ q := by
  induction p with
  | nil => simp only [List.nil_append, tev, Int.zero_add]
  | cons t p ih => simp only [List.cons_append, tev, ih, Int.add_assoc]

theorem tev_taddF (ρ : Nat → Int) (n : Nat) :
    ∀ p q : Terms, tev ρ (taddF n p q) = tev ρ p + tev ρ q := by
  induction n with
  | zero => intro p q; exact tev_append ρ p q
  | succ n ih =>
    intro p q
    cases p with
    | nil => show tev ρ q = 0 + tev ρ q; rw [Int.zero_add]
    | cons t p =>
      cases q with
      | nil => show tev ρ (t :: p) = tev ρ (t :: p) + 0; rw [Int.add_zero]
      | cons s q =>
        show tev ρ (Ordering.casesOn (motive := fun _ => Terms) (mcmp t.1 s.1)
            (t :: taddF n p (s :: q))
            (cond (decide (t.2 + s.2 = 0)) (taddF n p q) ((t.1, t.2 + s.2) :: taddF n p q))
            (s :: taddF n (t :: p) q)) = _
        cases hc : mcmp t.1 s.1 with
        | lt =>
          simp only [tev, ih]
          omega
        | gt =>
          simp only [tev, ih]
          omega
        | eq =>
          have he : t.1 = s.1 := mcmp_eq _ _ hc
          cases hz : decide (t.2 + s.2 = 0) with
          | true =>
            have hz' : t.2 + s.2 = 0 := of_decide_eq_true hz
            simp only [cond, ih, tev]
            rw [he]
            have hm : t.2 * mev ρ s.1 + s.2 * mev ρ s.1 = 0 := by
              rw [← Int.add_mul, hz', Int.zero_mul]
            omega
          | false =>
            simp only [cond, ih, tev]
            rw [he, Int.add_mul]
            omega

theorem tev_tadd (ρ : Nat → Int) (p q : Terms) : tev ρ (tadd p q) = tev ρ p + tev ρ q :=
  tev_taddF ρ _ p q

theorem tev_tscale (ρ : Nat → Int) (m : Mon) (c : Int) (q : Terms) :
    tev ρ (tscale m c q) = c * mev ρ m * tev ρ q := by
  induction q with
  | nil => show (0 : Int) = c * mev ρ m * 0; rw [Int.mul_zero]
  | cons s q ih =>
    show (c * s.2) * mev ρ (mmerge m s.1) + tev ρ (tscale m c q) = _
    simp only [tev, ih, mev_mmerge, Int.mul_add]
    congr 1
    rw [Int.mul_assoc c, Int.mul_assoc c, Int.mul_left_comm s.2 (mev ρ m) (mev ρ s.1)]

def lsum (ρ : Nat → Int) : List Terms → Int
  | [] => 0
  | a :: l => tev ρ a + lsum ρ l

theorem lsum_pairUp_aux (ρ : Nat → Int) (l : List Terms) :
    ∀ pend : Option Terms,
      lsum ρ (pairUpAux pend l)
      = (Option.casesOn (motive := fun _ => Int) pend 0 (fun a => tev ρ a)) + lsum ρ l := by
  induction l with
  | nil =>
    intro pend
    cases pend with
    | none => show (0 : Int) = 0 + 0; rfl
    | some a => show tev ρ a + 0 = tev ρ a + 0; rfl
  | cons x l ih =>
    intro pend
    cases pend with
    | none =>
      show lsum ρ (pairUpAux (some x) l) = _
      rw [ih (some x)]
      show tev ρ x + lsum ρ l = 0 + (tev ρ x + lsum ρ l)
      rw [Int.zero_add]
    | some a =>
      show tev ρ (tadd a x) + lsum ρ (pairUpAux none l) = _
      rw [ih none, tev_tadd]
      show tev ρ a + tev ρ x + (0 + lsum ρ l) = tev ρ a + (tev ρ x + lsum ρ l)
      rw [Int.zero_add, Int.add_assoc]

theorem lsum_pairUp (ρ : Nat → Int) (l : List Terms) : lsum ρ (pairUp l) = lsum ρ l := by
  have h := lsum_pairUp_aux ρ l none
  rw [Int.zero_add] at h
  exact h

theorem tev_sumSeq (ρ : Nat → Int) (l : List Terms) : tev ρ (sumSeq l) = lsum ρ l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show tev ρ (tadd a (sumSeq l)) = _
    rw [tev_tadd, ih]
    rfl

theorem tev_mergeAll (ρ : Nat → Int) (n : Nat) : ∀ l : List Terms, tev ρ (mergeAll n l) = lsum ρ l := by
  induction n with
  | zero => intro l; exact tev_sumSeq ρ l
  | succ n ih =>
    intro l
    show tev ρ (mergeAll n (pairUp l)) = _
    rw [ih, lsum_pairUp]

theorem lsum_scaleAll (ρ : Nat → Int) (p q : Terms) : lsum ρ (scaleAll p q) = tev ρ p * tev ρ q := by
  induction p with
  | nil => show (0 : Int) = 0 * tev ρ q; rw [Int.zero_mul]
  | cons t p ih =>
    show tev ρ (tscale t.1 t.2 q) + lsum ρ (scaleAll p q) = _
    rw [tev_tscale, ih]
    simp only [tev, Int.add_mul, Int.mul_comm t.2 (mev ρ t.1)]

theorem tev_tmul (ρ : Nat → Int) (p q : Terms) : tev ρ (tmul p q) = tev ρ p * tev ρ q := by
  show tev ρ (mergeAll (len p) (scaleAll p q)) = _
  rw [tev_mergeAll, lsum_scaleAll]

theorem tev_tneg (ρ : Nat → Int) (p : Terms) : tev ρ (tneg p) = - tev ρ p := by
  induction p with
  | nil => show (0 : Int) = -0; rfl
  | cons t p ih =>
    show (-t.2) * mev ρ t.1 + tev ρ (tneg p) = _
    simp only [tev, ih, Int.neg_add, Int.neg_mul]

theorem eval_isHom (ρ : Nat → Int) : IsHom (Poly.eval ρ) where
  add a b := tev_tadd ρ a.terms b.terms
  sub a b := by
    show tev ρ (tadd a.terms (tneg b.terms)) = tev ρ a.terms - tev ρ b.terms
    rw [tev_tadd, tev_tneg, Int.sub_eq_add_neg]
  mul a b := tev_tmul ρ a.terms b.terms
  neg a := tev_tneg ρ a.terms
  zero := rfl

theorem eval_var (ρ : Nat → Int) (i : Nat) : (Poly.var i).eval ρ = ρ i := by
  show 1 * (ρ i * 1) + 0 = ρ i
  rw [Int.mul_one, Int.one_mul, Int.add_zero]

end DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
