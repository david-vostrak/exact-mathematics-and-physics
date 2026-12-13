-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.Quantum.DephasingMajorization.Tactic

theorem mul_lit (a : Int) (n : Nat) :
    a * (no_index (OfNat.ofNat n : Int)) = (OfNat.ofNat n : Int) * a := Int.mul_comm _ _

theorem mul_lit_left (a b : Int) (n : Nat) :
    a * ((no_index (OfNat.ofNat n : Int)) * b) = (OfNat.ofNat n : Int) * (a * b) := Int.mul_left_comm _ _ _

end DiscreteMath.Quantum.DephasingMajorization.Tactic

macro "dmNorm" : tactic => `(tactic| (
  (try simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg,
    Int.neg_add, Int.one_mul, Int.mul_one, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero] at *);
  (try ac_nf at *);
  (try simp only [Int.reduceMul] at *);
  (try simp only [DiscreteMath.Quantum.DephasingMajorization.Tactic.mul_lit, DiscreteMath.Quantum.DephasingMajorization.Tactic.mul_lit_left] at *);
  (try simp only [Int.mul_assoc] at *);
  all_goals omega))

namespace DiscreteMath.Quantum.DephasingMajorization

theorem two_mul_le_sq_add_sq (A B : Nat) : A * B + A * B ≤ A * A + B * B := by
  rcases Nat.le_total A B with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add]; ac_nf; omega
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add]; ac_nf; omega

theorem bernoulli_nat (A B n : Nat) :
    B ^ n * ((n + 1) * A) ≤ A ^ (n + 1) + n * B ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hA := Nat.mul_le_mul_right A ih
    clear ih
    have hsq := Nat.mul_le_mul_left (B ^ n * (n + 1)) (two_mul_le_sq_add_sq A B)
    have e1 : A ^ (n + 1 + 1) = A ^ (n + 1) * A := Nat.pow_succ _ _
    have e2 : B ^ (n + 1 + 1) = B ^ n * B * B := by rw [Nat.pow_succ, Nat.pow_succ]
    have e3 : B ^ (n + 1) = B ^ n * B := Nat.pow_succ _ _
    rw [e3] at hA ⊢
    rw [e1, e2]
    generalize B ^ n = P at hA hsq ⊢
    generalize A ^ (n + 1) = Q at hA hsq ⊢
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hA hsq ⊢
    ac_nf at hA hsq ⊢
    have hk : P * B * B = B * (B * P) := by ac_rfl
    omega

theorem amgm_step (K Q S y : Nat) (h : K ^ K * Q ≤ S ^ K) :
    (K + 1) ^ (K + 1) * (Q * y) ≤ (S + y) ^ (K + 1) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.pow_one] at h ⊢
    have := Nat.mul_le_mul_right y h
    omega
  · have hb := bernoulli_nat (K * (S + y)) ((K + 1) * S) K
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.pow_succ (K + 1) K, Nat.pow_succ S K, Nat.pow_succ K K] at hb
    rw [Nat.pow_succ (K + 1) K]
    have hE : 0 < K ^ K := Nat.pow_pos hK
    generalize (K + 1) ^ K = C at hb ⊢
    generalize S ^ K = D at hb h ⊢
    generalize K ^ K = E at hb h hE ⊢
    generalize (S + y) ^ (K + 1) = F at hb ⊢
    have star : K * (C * (K + 1) * D * y) ≤ K * (E * F) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hb ⊢
      ac_nf at hb ⊢
      omega
    have star' := Nat.le_of_mul_le_mul_left star hK
    have h2 := Nat.mul_le_mul_left (C * (K + 1) * y) h
    refine Nat.le_of_mul_le_mul_left (c := E) ?_ hE
    calc E * (C * (K + 1) * (Q * y)) = C * (K + 1) * y * (E * Q) := by ac_rfl
      _ ≤ C * (K + 1) * y * D := h2
      _ = C * (K + 1) * D * y := by ac_rfl
      _ ≤ E * F := star'

theorem amgm_rep (K Q S y k : Nat) (h : K ^ K * Q ≤ S ^ K) :
    (K + k) ^ (K + k) * (Q * y ^ k) ≤ (S + k * y) ^ (K + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have st := amgm_step (K + k) (Q * y ^ k) (S + k * y) y ih
    rw [show K + (k + 1) = K + k + 1 by omega, Nat.pow_succ y k, show S + (k + 1) * y = S + k * y + y by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]]
    rw [← Nat.mul_assoc Q]; exact st

theorem amgm_two (a1 a2 y1 y2 : Nat) :
    (a1 + a2) ^ (a1 + a2) * (y1 ^ a1 * y2 ^ a2) ≤ (a1 * y1 + a2 * y2) ^ (a1 + a2) := by
  have h0 : (0:Nat) ^ 0 * 1 ≤ 0 ^ 0 := by decide
  have h1 := amgm_rep 0 1 0 y1 a1 h0
  rw [Nat.zero_add, Nat.zero_add, Nat.one_mul] at h1
  have h2 := amgm_rep a1 (y1 ^ a1) (a1 * y1) y2 a2 h1
  exact h2

theorem logsum_two (a1 a2 b1 b2 : Nat) :
    (a1 + a2) ^ (a1 + a2) * (b1 ^ a1 * b2 ^ a2) ≤ (a1 ^ a1 * a2 ^ a2) * (b1 + b2) ^ (a1 + a2) := by
  rcases Nat.eq_zero_or_pos a1 with h1 | h1
  · subst h1
    simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    have := Nat.pow_le_pow_left (Nat.le_add_left b2 b1) a2
    exact Nat.mul_le_mul_left _ this
  rcases Nat.eq_zero_or_pos a2 with h2 | h2
  · subst h2
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    have := Nat.pow_le_pow_left (Nat.le_add_right b1 b2) a1
    exact Nat.mul_le_mul_left _ this
  have h := amgm_two a1 a2 (b1 * a2) (b2 * a1)
  have e : a1 * (b1 * a2) + a2 * (b2 * a1) = a1 * a2 * (b1 + b2) := by
    simp only [Nat.mul_add]; ac_rfl
  rw [e, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at h
  rw [Nat.pow_add a1 a1 a2, Nat.pow_add a2 a1 a2] at h
  have hC : 0 < a2 ^ a1 * a1 ^ a2 := Nat.mul_pos (Nat.pow_pos h2) (Nat.pow_pos h1)
  refine Nat.le_of_mul_le_mul_left (c := a2 ^ a1 * a1 ^ a2) ?_ hC
  calc a2 ^ a1 * a1 ^ a2 * ((a1 + a2) ^ (a1 + a2) * (b1 ^ a1 * b2 ^ a2))
      = (a1 + a2) ^ (a1 + a2) * (b1 ^ a1 * a2 ^ a1 * (b2 ^ a2 * a1 ^ a2)) := by ac_rfl
    _ ≤ a1 ^ a1 * a1 ^ a2 * (a2 ^ a1 * a2 ^ a2) * (b1 + b2) ^ (a1 + a2) := h
    _ = a2 ^ a1 * a1 ^ a2 * (a1 ^ a1 * a2 ^ a2 * (b1 + b2) ^ (a1 + a2)) := by ac_rfl

def sumN : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumN n (fun i => f i.castSucc) + f (Fin.last n)

def prodN : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodN n (fun i => f i.castSucc) * f (Fin.last n)

theorem sumN_add (n : Nat) (f g : Fin n → Nat) : sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih]; omega

theorem sumN_mul_left (n : Nat) (c : Nat) (f : Fin n → Nat) : sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN]; rw [ih, Nat.mul_add]

theorem sumN_mul_right (n : Nat) (c : Nat) (f : Fin n → Nat) : sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN]; rw [ih, Nat.add_mul]

theorem sumN_le (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) : sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [sumN]; exact Nat.add_le_add (ih _ _ (fun i => h _)) (h _)

theorem sumN_congr (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih _ _ (fun i => h _), h]

theorem sumN_swap (n m : Nat) (f : Fin n → Fin m → Nat) :
    sumN n (fun i => sumN m (fun j => f i j)) = sumN m (fun j => sumN n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumN]
    induction m with
    | zero => rfl
    | succ m ihm => simp only [sumN]; rw [← ihm (fun i j => f i j.castSucc)]
  | succ n ih =>
    simp only [sumN]
    rw [ih (fun i j => f i.castSucc j), ← sumN_add]

theorem prodN_mul (n : Nat) (f g : Fin n → Nat) : prodN n (fun i => f i * g i) = prodN n f * prodN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prodN]; rw [ih]; ac_rfl

theorem prodN_le (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) : prodN n f ≤ prodN n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [prodN]; exact Nat.mul_le_mul (ih _ _ (fun i => h _)) (h _)

theorem prodN_pos (n : Nat) (f : Fin n → Nat) (h : ∀ i, 0 < f i) : 0 < prodN n f := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => simp only [prodN]; exact Nat.mul_pos (ih _ (fun i => h _)) (h _)

theorem prodN_congr (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i = g i) : prodN n f = prodN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prodN]; rw [ih _ _ (fun i => h _), h]

theorem prodN_swap (n m : Nat) (f : Fin n → Fin m → Nat) :
    prodN n (fun i => prodN m (fun j => f i j)) = prodN m (fun j => prodN n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [prodN]
    induction m with
    | zero => rfl
    | succ m ihm => simp only [prodN]; rw [← ihm (fun i j => f i j.castSucc)]
  | succ n ih =>
    simp only [prodN]
    rw [ih (fun i j => f i.castSucc j), ← prodN_mul]

theorem prodN_pow (n k : Nat) (f : Fin n → Nat) : prodN n (fun i => f i ^ k) = prodN n f ^ k := by
  induction n with
  | zero => simp [prodN]
  | succ n ih => simp only [prodN]; rw [ih, Nat.mul_pow]

theorem prodN_pow_sum (n x : Nat) (e : Fin n → Nat) : prodN n (fun i => x ^ e i) = x ^ sumN n e := by
  induction n with
  | zero => simp [prodN, sumN]
  | succ n ih => simp only [prodN, sumN]; rw [ih, Nat.pow_add]

theorem self_pow_pos (A : Nat) : 0 < A ^ A := by
  rcases Nat.eq_zero_or_pos A with h | h
  · subst h; decide
  · exact Nat.pow_pos h

theorem logsum_mult (m : Nat) (a b : Fin m → Nat) :
    sumN m a ^ sumN m a * prodN m (fun j => b j ^ a j)
      ≤ prodN m (fun j => a j ^ a j) * sumN m b ^ sumN m a := by
  induction m with
  | zero => simp [sumN, prodN]
  | succ m ih =>
    simp only [sumN, prodN]
    have hI := ih (fun j => a j.castSucc) (fun j => b j.castSucc)
    generalize sumN m (fun j => a j.castSucc) = A at hI ⊢
    generalize sumN m (fun j => b j.castSucc) = B at hI ⊢
    generalize prodN m (fun j => b j.castSucc ^ a j.castSucc) = Pb at hI ⊢
    generalize prodN m (fun j => a j.castSucc ^ a j.castSucc) = Pa at hI ⊢
    generalize a (Fin.last m) = x
    generalize b (Fin.last m) = y
    have two := logsum_two A x B y
    have hA := self_pow_pos A
    refine Nat.le_of_mul_le_mul_left (c := A ^ A) ?_ hA
    have s1 := Nat.mul_le_mul_left ((A + x) ^ (A + x) * y ^ x) hI
    have s2 := Nat.mul_le_mul_left Pa two
    calc A ^ A * ((A + x) ^ (A + x) * (Pb * y ^ x))
        = (A + x) ^ (A + x) * y ^ x * (A ^ A * Pb) := by ac_rfl
      _ ≤ (A + x) ^ (A + x) * y ^ x * (Pa * B ^ A) := s1
      _ = Pa * ((A + x) ^ (A + x) * (B ^ A * y ^ x)) := by ac_rfl
      _ ≤ Pa * (A ^ A * x ^ x * (B + y) ^ (A + x)) := s2
      _ = A ^ A * (Pa * x ^ x * (B + y) ^ (A + x)) := by ac_rfl

theorem row_entropy_bound (n r di : Nat) (Bi l : Fin n → Nat) (hr : 0 < r)
    (hrow : sumN n Bi = r) (hd : r * di = sumN n (fun j => Bi j * l j)) :
    di ^ (r * di) ≤ prodN n (fun j => l j ^ (Bi j * l j)) := by
  have h := logsum_mult n (fun j => Bi j * l j) Bi
  rw [← hd, hrow] at h
  have e1 : prodN n (fun j => (Bi j * l j) ^ (Bi j * l j))
      = prodN n (fun j => Bi j ^ (Bi j * l j)) * prodN n (fun j => l j ^ (Bi j * l j)) := by
    rw [← prodN_mul]; exact prodN_congr _ _ _ (fun j => Nat.mul_pow _ _ _)
  rw [e1, Nat.mul_pow] at h
  have hG : 0 < prodN n (fun j => Bi j ^ (Bi j * l j)) := by
    refine prodN_pos _ _ (fun j => ?_)
    rcases Nat.eq_zero_or_pos (Bi j) with h0 | h0
    · rw [h0, Nat.zero_mul]; decide
    · exact Nat.pow_pos h0
  have hR : 0 < r ^ (r * di) := Nat.pow_pos hr
  refine Nat.le_of_mul_le_mul_left (c := r ^ (r * di) * prodN n (fun j => Bi j ^ (Bi j * l j))) ?_ (Nat.mul_pos hR hG)
  calc r ^ (r * di) * prodN n (fun j => Bi j ^ (Bi j * l j)) * di ^ (r * di)
      = r ^ (r * di) * di ^ (r * di) * prodN n (fun j => Bi j ^ (Bi j * l j)) := by ac_rfl
    _ ≤ prodN n (fun j => Bi j ^ (Bi j * l j)) * prodN n (fun j => l j ^ (Bi j * l j)) * r ^ (r * di) := h
    _ = r ^ (r * di) * prodN n (fun j => Bi j ^ (Bi j * l j)) * prodN n (fun j => l j ^ (Bi j * l j)) := by ac_rfl

theorem dephasing_entropy_order_all_n (n k r : Nat) (B : Fin n → Fin k → Nat) (d : Fin n → Nat)
    (l mult : Fin k → Nat) (hr : 0 < r)
    (hrow : ∀ i, sumN k (B i) = r)
    (hcol : ∀ j, sumN n (fun i => B i j) = r * mult j)
    (hd : ∀ i, r * d i = sumN k (fun j => B i j * l j)) :
    prodN n (fun i => d i ^ d i) ≤ prodN k (fun j => (l j ^ l j) ^ mult j) := by
  have rows : ∀ i, d i ^ (r * d i) ≤ prodN k (fun j => l j ^ (B i j * l j)) :=
    fun i => row_entropy_bound k r (d i) (B i) l hr (hrow i) (hd i)
  have hp := prodN_le n _ _ rows
  rw [prodN_swap] at hp
  have e1 : prodN k (fun j => prodN n (fun i => l j ^ (B i j * l j)))
      = prodN k (fun j => (l j ^ l j) ^ mult j) ^ r := by
    rw [← prodN_pow]
    refine prodN_congr _ _ _ (fun j => ?_)
    rw [prodN_pow_sum, sumN_mul_right, hcol j, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1; ac_rfl
  have e2 : prodN n (fun i => d i ^ (r * d i)) = prodN n (fun i => d i ^ d i) ^ r := by
    rw [← prodN_pow]
    refine prodN_congr _ _ _ (fun i => ?_)
    rw [← Nat.pow_mul, Nat.mul_comm]
  rw [e1, e2] at hp
  exact (Nat.pow_le_pow_iff_left (Nat.pos_iff_ne_zero.mp hr)).mp hp

theorem mul_tsub_le (r d t S : Nat) (h : r * d ≤ S + r * t) : r * (d - t) ≤ S := by
  rcases Nat.le_total d t with hdt | hdt
  · rw [Nat.sub_eq_zero_of_le hdt, Nat.mul_zero]; exact Nat.zero_le _
  · have e : r * (d - t) + r * t = r * d := by rw [← Nat.mul_add, Nat.sub_add_cancel hdt]
    omega

theorem threshold_majorization_all_n (n k r : Nat) (B : Fin n → Fin k → Nat) (d : Fin n → Nat)
    (l mult : Fin k → Nat) (hr : 0 < r)
    (hrow : ∀ i, sumN k (B i) = r)
    (hcol : ∀ j, sumN n (fun i => B i j) = r * mult j)
    (hd : ∀ i, r * d i = sumN k (fun j => B i j * l j)) (t : Nat) :
    sumN n (fun i => d i - t) ≤ sumN k (fun j => mult j * (l j - t)) := by
  have row : ∀ i, r * (d i - t) ≤ sumN k (fun j => B i j * (l j - t)) := by
    intro i
    refine mul_tsub_le r (d i) t _ ?_
    rw [hd i]
    have h1 : sumN k (fun j => B i j * l j) ≤ sumN k (fun j => B i j * (l j - t) + B i j * t) :=
      sumN_le _ _ _ (fun j => by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))
    rw [sumN_add, sumN_mul_right, hrow i] at h1
    omega
  have hs := sumN_le n _ _ row
  rw [sumN_mul_left, sumN_swap] at hs
  have e : sumN k (fun j => sumN n (fun i => B i j * (l j - t))) = r * sumN k (fun j => mult j * (l j - t)) := by
    rw [← sumN_mul_left]
    refine sumN_congr _ _ _ (fun j => ?_)
    rw [sumN_mul_right, hcol j, Nat.mul_assoc]
  rw [e] at hs
  exact Nat.le_of_mul_le_mul_left hs hr

theorem trace_preserved_all_n (n k r : Nat) (B : Fin n → Fin k → Nat) (d : Fin n → Nat)
    (l mult : Fin k → Nat) (hr : 0 < r)
    (hcol : ∀ j, sumN n (fun i => B i j) = r * mult j)
    (hd : ∀ i, r * d i = sumN k (fun j => B i j * l j)) :
    sumN n d = sumN k (fun j => mult j * l j) := by
  have h1 : r * sumN n d = sumN n (fun i => sumN k (fun j => B i j * l j)) := by
    rw [← sumN_mul_left]; exact sumN_congr _ _ _ hd
  rw [sumN_swap] at h1
  have e : sumN k (fun j => sumN n (fun i => B i j * l j)) = r * sumN k (fun j => mult j * l j) := by
    rw [← sumN_mul_left]
    refine sumN_congr _ _ _ (fun j => ?_)
    rw [sumN_mul_right, hcol j, Nat.mul_assoc]
  rw [e] at h1
  exact Nat.eq_of_mul_eq_mul_left hr h1

theorem topk_bound (n : Nat) (w d : Fin n → Nat) (hw : ∀ i, w i ≤ 1) (t : Nat) :
    sumN n (fun i => w i * d i) ≤ sumN n w * t + sumN n (fun i => d i - t) := by
  rw [← sumN_mul_right, ← sumN_add]
  refine sumN_le _ _ _ (fun i => ?_)
  have hwi := hw i
  rcases Nat.lt_or_ge (w i) 1 with h0 | h1
  · have : w i = 0 := by omega
    rw [this]; simp
  · have : w i = 1 := by omega
    rw [this]; omega

theorem prodN_self_pow_pos (n : Nat) (f : Fin n → Nat) : 0 < prodN n (fun i => f i ^ f i) :=
  prodN_pos _ _ (fun i => self_pow_pos (f i))

theorem logsum_mult2 (n m : Nat) (a b : Fin n → Fin m → Nat) :
    sumN n (fun x => sumN m (a x)) ^ sumN n (fun x => sumN m (a x))
      * prodN n (fun x => prodN m (fun z => b x z ^ a x z))
    ≤ prodN n (fun x => prodN m (fun z => a x z ^ a x z))
      * sumN n (fun x => sumN m (b x)) ^ sumN n (fun x => sumN m (a x)) := by
  have inner : ∀ x, sumN m (a x) ^ sumN m (a x) * prodN m (fun z => b x z ^ a x z)
      ≤ prodN m (fun z => a x z ^ a x z) * sumN m (b x) ^ sumN m (a x) :=
    fun x => logsum_mult m (a x) (b x)
  have hin := prodN_le n _ _ inner
  rw [prodN_mul, prodN_mul] at hin
  have outer := logsum_mult n (fun x => sumN m (a x)) (fun x => sumN m (b x))
  have hPA := prodN_self_pow_pos n (fun x => sumN m (a x))
  generalize sumN n (fun x => sumN m (a x)) = A at outer ⊢
  generalize sumN n (fun x => sumN m (b x)) = B at outer ⊢
  generalize prodN n (fun x => sumN m (a x) ^ sumN m (a x)) = PA at hin outer hPA
  generalize prodN n (fun x => sumN m (b x) ^ sumN m (a x)) = PB at hin outer
  generalize prodN n (fun x => prodN m (fun z => b x z ^ a x z)) = Pb at hin ⊢
  generalize prodN n (fun x => prodN m (fun z => a x z ^ a x z)) = Pa at hin ⊢
  refine Nat.le_of_mul_le_mul_left (c := PA) ?_ hPA
  have s1 := Nat.mul_le_mul_left (A ^ A) hin
  have s2 := Nat.mul_le_mul_left Pa outer
  calc PA * (A ^ A * Pb) = A ^ A * (PA * Pb) := by ac_rfl
    _ ≤ A ^ A * (Pa * PB) := s1
    _ = Pa * (A ^ A * PB) := by ac_rfl
    _ ≤ Pa * (PA * B ^ A) := s2
    _ = PA * (Pa * B ^ A) := by ac_rfl

theorem classical_ssa_slice (nx nz : Nat) (c : Fin nx → Fin nz → Nat) :
    prodN nx (fun x => sumN nz (c x) ^ sumN nz (c x))
      * prodN nz (fun z => sumN nx (fun x => c x z) ^ sumN nx (fun x => c x z))
    ≤ prodN nx (fun x => prodN nz (fun z => c x z ^ c x z))
      * sumN nx (fun x => sumN nz (c x)) ^ sumN nx (fun x => sumN nz (c x)) := by
  have h := logsum_mult2 nx nz c (fun x z => sumN nz (c x) * sumN nx (fun x' => c x' z))
  have eb : prodN nx (fun x => prodN nz (fun z => (sumN nz (c x) * sumN nx (fun x' => c x' z)) ^ c x z))
      = prodN nx (fun x => sumN nz (c x) ^ sumN nz (c x))
        * prodN nz (fun z => sumN nx (fun x => c x z) ^ sumN nx (fun x => c x z)) := by
    have e1 : ∀ x, prodN nz (fun z => (sumN nz (c x) * sumN nx (fun x' => c x' z)) ^ c x z)
        = sumN nz (c x) ^ sumN nz (c x) * prodN nz (fun z => sumN nx (fun x' => c x' z) ^ c x z) := by
      intro x
      rw [← prodN_pow_sum]
      rw [← prodN_mul]
      exact prodN_congr _ _ _ (fun z => Nat.mul_pow _ _ _)
    rw [prodN_congr _ _ _ e1, prodN_mul, prodN_swap]
    congr 1
    exact prodN_congr _ _ _ (fun z => prodN_pow_sum _ _ _)
  have es : sumN nx (fun x => sumN nz (fun z => sumN nz (c x) * sumN nx (fun x' => c x' z)))
      = sumN nx (fun x => sumN nz (c x)) * sumN nx (fun x => sumN nz (c x)) := by
    have e2 : ∀ x, sumN nz (fun z => sumN nz (c x) * sumN nx (fun x' => c x' z))
        = sumN nz (c x) * sumN nz (fun z => sumN nx (fun x' => c x' z)) := fun x => sumN_mul_left _ _ _
    rw [sumN_congr _ _ _ e2, sumN_mul_right, ← sumN_swap nx nz c]
  rw [eb, es, Nat.mul_pow] at h
  generalize sumN nx (fun x => sumN nz (c x)) = Y at h ⊢
  have hY := self_pow_pos Y
  refine Nat.le_of_mul_le_mul_left (c := Y ^ Y) ?_ hY
  calc Y ^ Y * (prodN nx (fun x => sumN nz (c x) ^ sumN nz (c x))
        * prodN nz (fun z => sumN nx (fun x => c x z) ^ sumN nx (fun x => c x z)))
      ≤ prodN nx (fun x => prodN nz (fun z => c x z ^ c x z)) * (Y ^ Y * Y ^ Y) := h
    _ = Y ^ Y * (prodN nx (fun x => prodN nz (fun z => c x z ^ c x z)) * Y ^ Y) := by ac_rfl

theorem classical_ssa_multiplicative (nx ny nz : Nat) (c : Fin nx → Fin ny → Fin nz → Nat) :
    prodN ny (fun y => prodN nx (fun x => sumN nz (c x y) ^ sumN nz (c x y)))
      * prodN ny (fun y => prodN nz (fun z => sumN nx (fun x => c x y z) ^ sumN nx (fun x => c x y z)))
    ≤ prodN ny (fun y => prodN nx (fun x => prodN nz (fun z => c x y z ^ c x y z)))
      * prodN ny (fun y => sumN nx (fun x => sumN nz (c x y)) ^ sumN nx (fun x => sumN nz (c x y))) := by
  rw [← prodN_mul, ← prodN_mul]
  exact prodN_le _ _ _ (fun y => classical_ssa_slice nx nz (fun x z => c x y z))

def sumI : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumI n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumI_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ sumI n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih => simp only [sumI]; exact Int.add_nonneg (ih _ (fun i => h _)) (h _)

theorem sumI_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) : sumI n f = sumI n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumI]; rw [ih _ _ (fun i => h _), h]

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at this

theorem hermitian_projector_diag_nonneg (n : Nat) (s : Int) (hs : 0 < s)
    (Pre Pim : Fin n → Fin n → Int)
    (hre : ∀ i k, Pre k i = Pre i k) (him : ∀ i k, Pim k i = - Pim i k)
    (i : Fin n)
    (hidem : s * Pre i i = sumI n (fun k => Pre i k * Pre k i - Pim i k * Pim k i)) :
    0 ≤ Pre i i := by
  have e : sumI n (fun k => Pre i k * Pre k i - Pim i k * Pim k i)
      = sumI n (fun k => Pre i k * Pre i k + Pim i k * Pim i k) := by
    refine sumI_congr _ _ _ (fun k => ?_)
    rw [hre i k, him i k, Int.mul_neg, Int.sub_neg]
  rw [e] at hidem
  have hnn := sumI_nonneg n (fun k => Pre i k * Pre i k + Pim i k * Pim i k)
    (fun k => Int.add_nonneg (sq_nonneg_int _) (sq_nonneg_int _))
  rw [← hidem] at hnn
  refine Int.not_lt.mp (fun hneg => ?_)
  have := Int.mul_neg_of_pos_of_neg hs hneg
  omega

structure GI where
  re : Int
  im : Int
deriving DecidableEq

def GI.mul (z w : GI) : GI := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def GI.add (z w : GI) : GI := ⟨z.re + w.re, z.im + w.im⟩

def M3 := Fin 3 → Fin 3 → GI

def m3mul (A B : M3) : M3 := fun i j =>
  GI.add (GI.add (GI.mul (A i 0) (B 0 j)) (GI.mul (A i 1) (B 1 j))) (GI.mul (A i 2) (B 2 j))

def m3eq (A B : M3) : Bool :=
  decide (A 0 0 = B 0 0) && decide (A 0 1 = B 0 1) && decide (A 0 2 = B 0 2) &&
  decide (A 1 0 = B 1 0) && decide (A 1 1 = B 1 1) && decide (A 1 2 = B 1 2) &&
  decide (A 2 0 = B 2 0) && decide (A 2 1 = B 2 1) && decide (A 2 2 = B 2 2)

def m3lin (a : Int) (A : M3) (b : Int) (B : M3) : M3 := fun i j =>
  ⟨a * (A i j).re + b * (B i j).re, a * (A i j).im + b * (B i j).im⟩

def m3herm (A : M3) : Bool :=
  decide ((A 0 1).re = (A 1 0).re) && decide ((A 0 1).im = - (A 1 0).im) &&
  decide ((A 0 2).re = (A 2 0).re) && decide ((A 0 2).im = - (A 2 0).im) &&
  decide ((A 1 2).re = (A 2 1).re) && decide ((A 1 2).im = - (A 2 1).im) &&
  decide ((A 0 0).im = 0) && decide ((A 1 1).im = 0) && decide ((A 2 2).im = 0)

def Hw : M3
  | 0, 0 => ⟨2, 0⟩ | 0, 1 => ⟨0, 1⟩ | 0, 2 => ⟨0, 0⟩
  | 1, 0 => ⟨0, -1⟩ | 1, 1 => ⟨2, 0⟩ | 1, 2 => ⟨0, 0⟩
  | 2, 0 => ⟨0, 0⟩ | 2, 1 => ⟨0, 0⟩ | 2, 2 => ⟨1, 0⟩

def Id3 : M3 := fun i j => if i = j then ⟨1, 0⟩ else ⟨0, 0⟩

def P1w : M3 := m3lin 1 Hw (-1) Id3
def P2w : M3 := m3lin (-1) Hw 3 Id3

def Bw : Fin 3 → Fin 2 → Nat
  | 0, 0 => 1 | 0, 1 => 1
  | 1, 0 => 1 | 1, 1 => 1
  | 2, 0 => 0 | 2, 1 => 2
def dw : Fin 3 → Nat | 0 => 2 | 1 => 2 | 2 => 1
def lw : Fin 2 → Nat | 0 => 3 | 1 => 1
def multw : Fin 2 → Nat | 0 => 1 | 1 => 2

theorem witness_3x3_projectors_without_eigenvectors :
    m3herm Hw = true ∧ m3herm P1w = true ∧ m3herm P2w = true ∧
    m3eq (m3mul P1w P1w) (m3lin 2 P1w 0 P1w) = true ∧
    m3eq (m3mul P2w P2w) (m3lin 2 P2w 0 P2w) = true ∧
    m3eq (m3lin 1 P1w 1 P2w) (m3lin 2 Id3 0 Id3) = true ∧
    m3eq (m3lin 3 P1w 1 P2w) (m3lin 2 Hw 0 Hw) = true ∧
    (∀ i : Fin 3, (Bw i 0 : Int) = (P1w i i).re ∧ (Bw i 1 : Int) = (P2w i i).re) := by
  decide

theorem witness_3x3_dephasing_entropy :
    prodN 3 (fun i => dw i ^ dw i) ≤ prodN 2 (fun j => (lw j ^ lw j) ^ multw j) := by
  refine dephasing_entropy_order_all_n 3 2 2 Bw dw lw multw (by decide) ?_ ?_ ?_
  · intro i; revert i; decide
  · intro j; revert j; decide
  · intro i; revert i; decide

theorem witness_3x3_values :
    prodN 3 (fun i => dw i ^ dw i) = 16 ∧ prodN 2 (fun j => (lw j ^ lw j) ^ multw j) = 27 := by
  decide

end DiscreteMath.Quantum.DephasingMajorization

namespace DiscreteMath.Quantum.DephasingMajorization.Gauss3

structure GI where
  re : Int
  im : Int

def GI.mul (z w : GI) : GI := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def GI.add (z w : GI) : GI := ⟨z.re + w.re, z.im + w.im⟩

abbrev M3 := Fin 3 → Fin 3 → GI

def mmul (A B : M3) : M3 := fun i j =>
  GI.add (GI.add (GI.mul (A i 0) (B 0 j)) (GI.mul (A i 1) (B 1 j))) (GI.mul (A i 2) (B 2 j))

def madd (A B : M3) : M3 := fun i j => GI.add (A i j) (B i j)

def msc (c : Int) (A : M3) : M3 := fun i j => ⟨c * (A i j).re, c * (A i j).im⟩

def mI : M3 := fun i j => ⟨if i = j then 1 else 0, 0⟩

theorem fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨n + 3, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n))

theorem m3_ext (A B : M3) (h : ∀ i j, (A i j).re = (B i j).re ∧ (A i j).im = (B i j).im) : A = B := by
  funext i j
  have ⟨h1, h2⟩ := h i j
  cases hA : A i j
  cases hB : B i j
  rw [hA, hB] at h1 h2
  simp only at h1 h2
  rw [h1, h2]

theorem mmul_assoc (A B C : M3) : mmul (mmul A B) C = mmul A (mmul B C) := by
  apply m3_ext
  intro i j
  simp only [mmul, GI.add, GI.mul]
  constructor <;> dmNorm

theorem mmul_madd_right (A B C : M3) : mmul A (madd B C) = madd (mmul A B) (mmul A C) := by
  apply m3_ext
  intro i j
  simp only [mmul, madd, GI.add, GI.mul]
  constructor <;> dmNorm

theorem mmul_madd_left (A B C : M3) : mmul (madd A B) C = madd (mmul A C) (mmul B C) := by
  apply m3_ext
  intro i j
  simp only [mmul, madd, GI.add, GI.mul]
  constructor <;> dmNorm

theorem mmul_msc_right (c : Int) (A B : M3) : mmul A (msc c B) = msc c (mmul A B) := by
  apply m3_ext
  intro i j
  simp only [mmul, msc, GI.add, GI.mul]
  constructor <;> dmNorm

theorem mmul_msc_left (c : Int) (A B : M3) : mmul (msc c A) B = msc c (mmul A B) := by
  apply m3_ext
  intro i j
  simp only [mmul, msc, GI.add, GI.mul]
  constructor <;> dmNorm

theorem mmul_I_right (A : M3) : mmul A mI = A := by
  apply m3_ext
  intro i j
  revert j
  refine fin3_cases _ ?_ ?_ ?_ <;> simp only [mmul, mI, GI.add, GI.mul] <;> constructor <;> simp <;> dmNorm

theorem mmul_I_left (A : M3) : mmul mI A = A := by
  apply m3_ext
  intro i j
  revert i
  refine fin3_cases _ ?_ ?_ ?_ <;> simp only [mmul, mI, GI.add, GI.mul] <;> constructor <;> simp <;> dmNorm

def S (H : M3) (a : Int) : M3 := madd H (msc (-a) mI)

def mherm (H : M3) : Prop := ∀ i j, (H j i).re = (H i j).re ∧ (H j i).im = -(H i j).im

def mzero (A : M3) : Prop := ∀ i j, (A i j).re = 0 ∧ (A i j).im = 0

theorem S_comm (H : M3) (a b : Int) : mmul (S H a) (S H b) = mmul (S H b) (S H a) := by
  apply m3_ext
  intro i j
  revert i
  refine fin3_cases _ ?_ ?_ ?_ <;> revert j <;> refine fin3_cases _ ?_ ?_ ?_ <;>
    simp only [mmul, S, madd, msc, mI, GI.add, GI.mul] <;> constructor <;> simp <;> dmNorm

theorem S_shift (H : M3) (a b : Int) : S H a = madd (S H b) (msc (b - a) mI) := by
  apply m3_ext
  intro i j
  simp only [S, madd, msc, GI.add]
  constructor <;> dmNorm

theorem mmul_zero_left (A B : M3) (h : mzero A) : mzero (mmul A B) := by
  intro i j
  simp only [mmul, GI.add, GI.mul]
  have h0 := h i 0
  have h1 := h i 1
  have h2 := h i 2
  rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  constructor <;> simp

theorem madd_zero_left (A B : M3) (h : mzero A) : madd A B = B := by
  apply m3_ext
  intro i j
  simp only [madd, GI.add]
  rw [(h i j).1, (h i j).2]
  constructor <;> simp

theorem msc_msc (c d : Int) (A : M3) : msc c (msc d A) = msc (c * d) A := by
  apply m3_ext
  intro i j
  simp only [msc]
  constructor <;> dmNorm

theorem annihilate_shift (M H : M3) (a b : Int) (h : mzero (mmul M (S H a))) :
    mmul M (S H b) = msc (a - b) M := by
  rw [S_shift H b a, mmul_madd_right, mmul_msc_right, mmul_I_right]
  have hz := h
  have e : madd (mmul M (S H a)) (msc (a - b) M) = msc (a - b) M := madd_zero_left _ _ hz
  exact e

theorem projector_square (H : M3) (a b c : Int)
    (hch : mzero (mmul (mmul (S H a) (S H b)) (S H c))) :
    mmul (mmul (S H a) (S H b)) (mmul (S H a) (S H b))
      = msc ((c - a) * (c - b)) (mmul (S H a) (S H b)) := by
  rw [← mmul_assoc]
  rw [annihilate_shift _ H c a hch]
  rw [mmul_msc_left]
  rw [annihilate_shift _ H c b hch]
  rw [msc_msc]

theorem herm_S (H : M3) (hH : mherm H) (a : Int) : mherm (S H a) := by
  intro i j
  have hij := hH i j
  revert hij
  revert i
  refine fin3_cases _ ?_ ?_ ?_ <;> revert j <;> refine fin3_cases _ ?_ ?_ ?_ <;>
    simp only [S, madd, msc, mI, GI.add] <;> simp <;> omega

theorem herm_mul_comm (A B : M3) (hA : mherm A) (hB : mherm B) (hc : mmul A B = mmul B A) :
    mherm (mmul A B) := by
  intro i j
  have e : mmul A B j i = mmul B A j i := by rw [hc]
  rw [e]
  simp only [mmul, GI.add, GI.mul]
  have a0 := hA 0 i
  have a1 := hA 1 i
  have a2 := hA 2 i
  have b0 := hB j 0
  have b1 := hB j 1
  have b2 := hB j 2
  rw [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]
  constructor <;> dmNorm

theorem herm_diag_sq (M : M3) (hM : mherm M) (i : Fin 3) :
    (mmul M M i i).re = ((M i 0).re * (M i 0).re + (M i 0).im * (M i 0).im)
      + ((M i 1).re * (M i 1).re + (M i 1).im * (M i 1).im)
      + ((M i 2).re * (M i 2).re + (M i 2).im * (M i 2).im) := by
  simp only [mmul, GI.add, GI.mul]
  have c0 := hM i 0
  have c1 := hM i 1
  have c2 := hM i 2
  rw [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]
  dmNorm

theorem sq_nonneg_i (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

theorem projector_diag_sign (H : M3) (hH : mherm H) (a b c : Int)
    (hch : mzero (mmul (mmul (S H a) (S H b)) (S H c))) (i : Fin 3) :
    0 ≤ ((c - a) * (c - b)) * (mmul (S H a) (S H b) i i).re := by
  have hM : mherm (mmul (S H a) (S H b)) :=
    herm_mul_comm _ _ (herm_S H hH a) (herm_S H hH b) (S_comm H a b)
  have hsq := projector_square H a b c hch
  have e1 : (mmul (mmul (S H a) (S H b)) (mmul (S H a) (S H b)) i i).re
      = ((c - a) * (c - b)) * (mmul (S H a) (S H b) i i).re := by
    rw [hsq]; rfl
  rw [← e1, herm_diag_sq _ hM i]
  have := sq_nonneg_i (mmul (S H a) (S H b) i 0).re
  have := sq_nonneg_i (mmul (S H a) (S H b) i 0).im
  have := sq_nonneg_i (mmul (S H a) (S H b) i 1).re
  have := sq_nonneg_i (mmul (S H a) (S H b) i 1).im
  have := sq_nonneg_i (mmul (S H a) (S H b) i 2).re
  have := sq_nonneg_i (mmul (S H a) (S H b) i 2).im
  omega

theorem projector_diag_formula (H : M3) (a b : Int) (i : Fin 3) :
    (mmul (S H a) (S H b) i i).re = (mmul H H i i).re - (a + b) * (H i i).re + a * b := by
  revert i
  refine fin3_cases _ ?_ ?_ ?_ <;> simp only [mmul, S, madd, msc, mI, GI.add, GI.mul] <;> simp <;> dmNorm

theorem ch_reorder_1 (H : M3) (a b c : Int) (h : mzero (mmul (mmul (S H a) (S H b)) (S H c))) :
    mzero (mmul (mmul (S H b) (S H c)) (S H a)) := by
  have e : mmul (mmul (S H b) (S H c)) (S H a) = mmul (mmul (S H a) (S H b)) (S H c) := by
    rw [mmul_assoc, S_comm H c a, ← mmul_assoc, S_comm H b a]
  rw [e]; exact h

theorem ch_reorder_2 (H : M3) (a b c : Int) (h : mzero (mmul (mmul (S H a) (S H b)) (S H c))) :
    mzero (mmul (mmul (S H a) (S H c)) (S H b)) := by
  have e : mmul (mmul (S H a) (S H c)) (S H b) = mmul (mmul (S H a) (S H b)) (S H c) := by
    rw [mmul_assoc, S_comm H c b, ← mmul_assoc]
  rw [e]; exact h

theorem lagrange_row (x h a b c : Int) :
    (x - (b + c) * h + b * c) * (((b - a) * (b - c)) * ((c - a) * (c - b)))
    + (x - (a + c) * h + a * c) * (((a - b) * (a - c)) * ((c - a) * (c - b)))
    + (x - (a + b) * h + a * b) * (((a - b) * (a - c)) * ((b - a) * (b - c)))
    = ((a - b) * (a - c)) * ((b - a) * (b - c)) * ((c - a) * (c - b)) := by
  dmNorm

theorem lagrange_mean (x h a b c : Int) :
    a * ((x - (b + c) * h + b * c) * (((b - a) * (b - c)) * ((c - a) * (c - b))))
    + b * ((x - (a + c) * h + a * c) * (((a - b) * (a - c)) * ((c - a) * (c - b))))
    + c * ((x - (a + b) * h + a * b) * (((a - b) * (a - c)) * ((b - a) * (b - c))))
    = ((a - b) * (a - c)) * ((b - a) * (b - c)) * ((c - a) * (c - b)) * h := by
  dmNorm

theorem lagrange_trace (X Hs a b c : Int) (h1 : Hs = a + b + c) (h2 : X = a * a + b * b + c * c) :
    X - (b + c) * Hs + (b * c + b * c + b * c) = (a - b) * (a - c) := by
  subst h1 h2
  dmNorm

end DiscreteMath.Quantum.DephasingMajorization.Gauss3

namespace DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang

theorem c4_palindromic_reduction (U V W z : Int) :
    V + 4*U*z + (4*U + 2*W)*(z*z) + 4*U*(z*z*z) + V*(z*z*z*z)
      = V*((z*z + 1)*(z*z + 1)) + 4*U*(z*(z*z + 1)) + (4*U + 2*W - 2*V)*(z*z) := by
  dmNorm

theorem c4_disc_identity (u v : Int) :
    (4*(u*u*(v*v)))*(4*(u*u*(v*v))) - 4*(v*v*(v*v))*(4*(u*u*(v*v)) + 2*(u*u*(u*u)) - 2*(v*v*(v*v)))
      = 8*(v*v*(v*v))*((v*v - u*u)*(v*v - u*u)) := by
  dmNorm

theorem c4_q_at_minus_two (u v : Int) :
    4*(v*v*(v*v)) - 2*(4*(u*u*(v*v))) + (4*(u*u*(v*v)) + 2*(u*u*(u*u)) - 2*(v*v*(v*v)))
      = 2*((v*v - u*u)*(v*v - u*u)) := by
  dmNorm

theorem c4_q_at_two (u v : Int) :
    4*(v*v*(v*v)) + 2*(4*(u*u*(v*v))) + (4*(u*u*(v*v)) + 2*(u*u*(u*u)) - 2*(v*v*(v*v)))
      = 2*(v*v*(v*v)) + 12*(u*u*(v*v)) + 2*(u*u*(u*u)) := by
  dmNorm

theorem k4_palindromic_reduction (U V W z : Int) :
    V + 4*U*z + 6*W*(z*z) + 4*U*(z*z*z) + V*(z*z*z*z)
      = V*((z*z + 1)*(z*z + 1)) + 4*U*(z*(z*z + 1)) + (6*W - 2*V)*(z*z) := by
  dmNorm

theorem k4_q_at_minus_two (u v : Int) :
    4*(v*v*(v*v)) - 2*(4*(u*u*u*v)) + (6*(u*u*(u*u)) - 2*(v*v*(v*v)))
      = 2*((u - v)*(u - v))*(3*(u*u) + 2*(u*v) + v*v) := by
  dmNorm

theorem k4_disc_identity (u v : Int) :
    (4*(u*u*u*v))*(4*(u*u*u*v)) - 4*(v*v*(v*v))*(6*(u*u*(u*u)) - 2*(v*v*(v*v)))
      = 8*(v*v)*((v*v - u*u)*(v*v - u*u))*(2*(u*u) + v*v) := by
  dmNorm

theorem quadratic_roots_in_interval (c0 c1 c2 X w : Int) (hc0 : 0 < c0) (hw : 0 < w)
    (hq2 : 0 ≤ 4*c0 + 2*c1 + c2) (hqm2 : 0 ≤ 4*c0 - 2*c1 + c2)
    (hv1 : c1 ≤ 4*c0) (hv2 : -(4*c0) ≤ c1)
    (hroot : c0*(X*X) + c1*(X*w) + c2*(w*w) = 0) :
    X ≤ 2*w ∧ -(2*w) ≤ X := by
  have key1 : c0*(X*X) + c1*(X*w) + c2*(w*w)
      = (4*c0 + 2*c1 + c2)*(w*w) + (X - 2*w)*(c0*(X + 2*w) + c1*w) := by dmNorm
  have key2 : c0*(X*X) + c1*(X*w) + c2*(w*w)
      = (4*c0 - 2*c1 + c2)*(w*w) + (X + 2*w)*(c0*(X - 2*w) + c1*w) := by dmNorm
  have hww : 0 < w*w := Int.mul_pos hw hw
  refine ⟨Int.not_lt.mp (fun h => ?_), Int.not_lt.mp (fun h => ?_)⟩
  · have h1 : 0 < X - 2*w := by omega
    have h2 : 0 < c0*(X + 2*w) + c1*w := by
      have : 0 < c0*(X + 2*w - 4*w) := Int.mul_pos hc0 (by omega)
      have h3 : 0 ≤ (4*c0 + c1)*w := Int.mul_nonneg (by omega) (by omega)
      have e : c0*(X + 2*w) + c1*w = c0*(X + 2*w - 4*w) + (4*c0 + c1)*w := by dmNorm
      omega
    have h4 := Int.mul_pos h1 h2
    have h5 := Int.mul_nonneg hq2 (Int.le_of_lt hww)
    omega
  · have h1 : X + 2*w < 0 := by omega
    have h2 : c0*(X - 2*w) + c1*w < 0 := by
      have : c0*(-(X - 2*w + 4*w)) > 0 := Int.mul_pos hc0 (by omega)
      have h3 : 0 ≤ (4*c0 - c1)*w := Int.mul_nonneg (by omega) (by omega)
      have e : c0*(X - 2*w) + c1*w = -(c0*(-(X - 2*w + 4*w))) - (4*c0 - c1)*w := by dmNorm
      omega
    have h4 := Int.mul_pos_of_neg_of_neg h1 h2
    have h5 := Int.mul_nonneg hqm2 (Int.le_of_lt hww)
    omega

theorem sq_nonneg_i (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

theorem eq_zero_of_sq_eq_zero (a : Int) (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h

theorem unit_circle_nonreal_root (p s m X w : Int) (hw : 0 < w) (hs : s ≠ 0)
    (hre : w*(p*p - s*s) - X*(m*p) + w*(m*m) = 0) (him : 2*(w*(p*s)) - X*(m*s) = 0) :
    p*p + s*s = m*m := by
  have e : s*(2*(w*p) - X*m) = 0 := by dmNorm
  rcases Int.mul_eq_zero.mp e with h | h
  · exact absurd h hs
  · have hx : X*m = 2*(w*p) := by omega
    have e2 : w*(p*p - s*s) - X*(m*p) + w*(m*m) = w*(m*m - p*p - s*s) := by
      have : X*(m*p) = (X*m)*p := by rw [Int.mul_assoc]
      rw [this, hx]; dmNorm
    rw [e2] at hre
    rcases Int.mul_eq_zero.mp hre with h0 | h0
    · omega
    · omega

theorem unit_circle_real_root (p m X w : Int) (hw : 0 < w)
    (hX : X*X ≤ 4*(w*w))
    (hre : w*(p*p) - X*(m*p) + w*(m*m) = 0) :
    p*p = m*m := by
  have e : (2*(w*p) - X*m)*(2*(w*p) - X*m) + (m*m)*(4*(w*w) - X*X) = 4*w*(w*(p*p) - X*(m*p) + w*(m*m)) := by
    dmNorm
  rw [hre, Int.mul_zero] at e
  have h1 := sq_nonneg_i (2*(w*p) - X*m)
  have h2 : 0 ≤ (m*m)*(4*(w*w) - X*X) := Int.mul_nonneg (sq_nonneg_i m) (by omega)
  have h3 : (2*(w*p) - X*m)*(2*(w*p) - X*m) = 0 := by omega
  have h4 : (m*m)*(4*(w*w) - X*X) = 0 := by omega
  have hx : X*m = 2*(w*p) := by have := eq_zero_of_sq_eq_zero _ h3; omega
  rcases Int.mul_eq_zero.mp h4 with h5 | h5
  · have hm : m = 0 := eq_zero_of_sq_eq_zero _ h5
    subst hm
    have : w*p = 0 := by
      have : X*0 = 2*(w*p) := hx
      rw [Int.mul_zero] at this; omega
    rcases Int.mul_eq_zero.mp this with h | h
    · omega
    · subst h; rfl
  · have hXX : X*X = 4*(w*w) := by omega
    have e3 : (X*m)*(X*m) = (X*X)*(m*m) := by dmNorm
    rw [hx, hXX] at e3
    have e4 : (2*(w*p))*(2*(w*p)) = 4*(w*w)*(p*p) := by dmNorm
    rw [e4] at e3
    have hpos : 0 < 4*(w*w) := by have := Int.mul_pos hw hw; omega
    have e5 : 4*(w*w)*(p*p - m*m) = 0 := by
      rw [Int.mul_sub]; omega
    rcases Int.mul_eq_zero.mp e5 with h | h
    · omega
    · omega

def c4c0 (_u v : Int) : Int := v*v*(v*v)
def c4c1 (u v : Int) : Int := 4*(u*u*(v*v))
def c4c2 (u v : Int) : Int := 4*(u*u*(v*v)) + 2*(u*u*(u*u)) - 2*(v*v*(v*v))

theorem c4_lee_yang_ferro_roots (u v X w : Int) (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) (hw : 0 < w)
    (hroot : c4c0 u v * (X*X) + c4c1 u v * (X*w) + c4c2 u v * (w*w) = 0) :
    X ≤ 2*w ∧ -(2*w) ≤ X := by
  have huu : 0 ≤ u*u := Int.mul_nonneg hu hu
  have hvv : 0 < v*v := Int.mul_pos hv hv
  have huv2 : u*u ≤ v*v := Int.mul_le_mul huv huv hu (by omega)
  have hc0 : 0 < c4c0 u v := Int.mul_pos hvv hvv
  have h1 : 0 ≤ u*u*(v*v) := Int.mul_nonneg huu (Int.le_of_lt hvv)
  have h2 : 0 ≤ u*u*(u*u) := Int.mul_nonneg huu huu
  have h3 : u*u*(v*v) ≤ v*v*(v*v) := Int.mul_le_mul_of_nonneg_right huv2 (Int.le_of_lt hvv)
  refine quadratic_roots_in_interval (c4c0 u v) (c4c1 u v) (c4c2 u v) X w hc0 hw ?_ ?_ ?_ ?_ hroot
  · have e := c4_q_at_two u v
    simp only [c4c0, c4c1, c4c2]; omega
  · have e := c4_q_at_minus_two u v
    have := sq_nonneg_i (v*v - u*u)
    simp only [c4c0, c4c1, c4c2]; omega
  · simp only [c4c0, c4c1]; omega
  · simp only [c4c0, c4c1]; omega

theorem c4_antiferro_roots_left_of_minus_two (u v X w : Int) (hu : 0 ≤ u) (hvu : v < u) (hv : 0 < v) (hw : 0 < w)
    (hroot : c4c0 u v * (X*X) + c4c1 u v * (X*w) + c4c2 u v * (w*w) = 0) :
    X < -(2*w) := by
  have hvv : 0 < v*v := Int.mul_pos hv hv
  have huv2 : v*v < u*u := Int.mul_lt_mul' (Int.le_of_lt hvu) hvu (by omega) (by omega)
  have hc0 : 0 < c4c0 u v := Int.mul_pos hvv hvv
  have h3 : v*v*(v*v) < u*u*(v*v) := Int.mul_lt_mul_of_pos_right huv2 hvv
  have key : c4c0 u v * (X*X) + c4c1 u v * (X*w) + c4c2 u v * (w*w)
      = 2*((v*v - u*u)*(v*v - u*u))*(w*w) + (X + 2*w)*(c4c0 u v*(X - 2*w) + c4c1 u v*w) := by
    simp only [c4c0, c4c1, c4c2]; dmNorm
  refine Int.not_le.mp (fun h => ?_)
  have hnz : v*v - u*u ≠ 0 := by omega
  have hsq : 0 < (v*v - u*u)*(v*v - u*u) := by
    rcases Int.lt_or_gt_of_ne hnz with h' | h'
    · exact Int.mul_pos_of_neg_of_neg h' h'
    · exact Int.mul_pos h' h'
  have hA : 0 < 2*((v*v - u*u)*(v*v - u*u))*(w*w) := Int.mul_pos (by omega) (Int.mul_pos hw hw)
  have hB : 0 < c4c0 u v*(X - 2*w) + c4c1 u v*w := by
    have e1 : c4c0 u v*(X - 2*w) + c4c1 u v*w = c4c0 u v*(X + 2*w) + (c4c1 u v - 4*c4c0 u v)*w := by dmNorm
    have p1 : 0 ≤ c4c0 u v*(X + 2*w) := Int.mul_nonneg (Int.le_of_lt hc0) (by omega)
    have p2 : 0 < (c4c1 u v - 4*c4c0 u v)*w := Int.mul_pos (by simp only [c4c0, c4c1]; omega) hw
    omega
  have hC : 0 ≤ (X + 2*w)*(c4c0 u v*(X - 2*w) + c4c1 u v*w) := Int.mul_nonneg (by omega) (Int.le_of_lt hB)
  omega

def k4c0 (_u v : Int) : Int := v*v*(v*v)
def k4c1 (u v : Int) : Int := 4*(u*u*u*v)
def k4c2 (u v : Int) : Int := 6*(u*u*(u*u)) - 2*(v*v*(v*v))

theorem k4_lee_yang_ferro_roots (u v X w : Int) (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) (hw : 0 < w)
    (hroot : k4c0 u v * (X*X) + k4c1 u v * (X*w) + k4c2 u v * (w*w) = 0) :
    X ≤ 2*w ∧ -(2*w) ≤ X := by
  have hvv : 0 < v*v := Int.mul_pos hv hv
  have hc0 : 0 < k4c0 u v := Int.mul_pos hvv hvv
  have huu : 0 ≤ u*u := Int.mul_nonneg hu hu
  have hu3 : 0 ≤ u*u*u := Int.mul_nonneg huu hu
  have h1 : 0 ≤ u*u*u*v := Int.mul_nonneg hu3 (by omega)
  have h2 : 0 ≤ u*u*(u*u) := Int.mul_nonneg huu huu
  have huv2 : u*u ≤ v*v := Int.mul_le_mul huv huv hu (by omega)
  have huv3 : u*u*u ≤ v*v*v := Int.mul_le_mul huv2 huv hu (Int.le_of_lt hvv)
  have huv4 : u*u*u*v ≤ v*v*v*v := Int.mul_le_mul_of_nonneg_right huv3 (by omega)
  have e4 : v*v*v*v = v*v*(v*v) := by rw [Int.mul_assoc (v*v)]
  refine quadratic_roots_in_interval (k4c0 u v) (k4c1 u v) (k4c2 u v) X w hc0 hw ?_ ?_ ?_ ?_ hroot
  · simp only [k4c0, k4c1, k4c2]; omega
  · have e := k4_q_at_minus_two u v
    have hq : 0 ≤ 2*((u - v)*(u - v))*(3*(u*u) + 2*(u*v) + v*v) :=
      Int.mul_nonneg (by have := sq_nonneg_i (u - v); omega)
        (by have := Int.mul_nonneg hu (show (0:Int) ≤ v by omega); omega)
    simp only [k4c0, k4c1, k4c2]; omega
  · simp only [k4c0, k4c1]; omega
  · simp only [k4c0, k4c1]; omega

theorem witness_c4_a_half_root_interval :
    c4c0 1 2 = 16 ∧ c4c1 1 2 = 16 ∧ c4c2 1 2 = -14 := by decide

end DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang

namespace DiscreteMath.Quantum.DephasingMajorization.Gauss3

def f3 (a b c : Int) : Fin 3 → Int
  | 0 => a
  | 1 => b
  | 2 => c

theorem sumN3 (f : Fin 3 → Nat) : DiscreteMath.Quantum.DephasingMajorization.sumN 3 f = f 0 + f 1 + f 2 := by
  simp only [DiscreteMath.Quantum.DephasingMajorization.sumN, Nat.zero_add]; rfl

theorem prodN3 (f : Fin 3 → Nat) : DiscreteMath.Quantum.DephasingMajorization.prodN 3 f = f 0 * f 1 * f 2 := by
  simp only [DiscreteMath.Quantum.DephasingMajorization.prodN, Nat.one_mul]; rfl

def mdiag (H : M3) (a b : Int) (i : Fin 3) : Int := (mmul (S H a) (S H b) i i).re

def bint (H : M3) (a b c : Int) (i : Fin 3) : Fin 3 → Int :=
  f3 (mdiag H b c i * (((b - a) * (b - c)) * ((c - a) * (c - b))))
     (mdiag H a c i * (((a - b) * (a - c)) * ((c - a) * (c - b))))
     (mdiag H a b i * (((a - b) * (a - c)) * ((b - a) * (b - c))))

def rr (a b c : Int) : Int := ((a - b) * (a - c)) * ((b - a) * (b - c)) * ((c - a) * (c - b))

theorem sign_helper_1 (D1 D2 D3 m : Int) (h : 0 ≤ D1 * m) : 0 ≤ (D1 * D2 * D3) * (m * (D2 * D3)) := by
  have e : (D1 * D2 * D3) * (m * (D2 * D3)) = (D1 * m) * ((D2 * D3) * (D2 * D3)) := by dmNorm
  rw [e]; exact Int.mul_nonneg h (sq_nonneg_i _)

theorem sign_helper_2 (D1 D2 D3 m : Int) (h : 0 ≤ D2 * m) : 0 ≤ (D1 * D2 * D3) * (m * (D1 * D3)) := by
  have e : (D1 * D2 * D3) * (m * (D1 * D3)) = (D2 * m) * ((D1 * D3) * (D1 * D3)) := by dmNorm
  rw [e]; exact Int.mul_nonneg h (sq_nonneg_i _)

theorem sign_helper_3 (D1 D2 D3 m : Int) (h : 0 ≤ D3 * m) : 0 ≤ (D1 * D2 * D3) * (m * (D1 * D2)) := by
  have e : (D1 * D2 * D3) * (m * (D1 * D2)) = (D3 * m) * ((D1 * D2) * (D1 * D2)) := by dmNorm
  rw [e]; exact Int.mul_nonneg h (sq_nonneg_i _)

theorem bint_sign (H : M3) (hH : mherm H) (a b c : Int)
    (hch : mzero (mmul (mmul (S H a) (S H b)) (S H c))) (i j : Fin 3) :
    0 ≤ rr a b c * bint H a b c i j := by
  have s1 := projector_diag_sign H hH b c a (ch_reorder_1 H a b c hch) i
  have s2 := projector_diag_sign H hH a c b (ch_reorder_2 H a b c hch) i
  have s3 := projector_diag_sign H hH a b c hch i
  revert j
  refine fin3_cases _ ?_ ?_ ?_ <;> simp only [bint, f3, rr, mdiag]
  · exact sign_helper_1 _ _ _ _ s1
  · exact sign_helper_2 _ _ _ _ s2
  · exact sign_helper_3 _ _ _ _ s3

theorem bint_row (H : M3) (a b c : Int) (i : Fin 3) :
    bint H a b c i 0 + bint H a b c i 1 + bint H a b c i 2 = rr a b c := by
  simp only [bint, f3, rr, mdiag]
  rw [projector_diag_formula, projector_diag_formula, projector_diag_formula]
  exact lagrange_row _ _ a b c

theorem bint_mean (H : M3) (a b c : Int) (i : Fin 3) :
    a * bint H a b c i 0 + b * bint H a b c i 1 + c * bint H a b c i 2 = rr a b c * (H i i).re := by
  simp only [bint, f3, rr, mdiag]
  rw [projector_diag_formula, projector_diag_formula, projector_diag_formula]
  exact lagrange_mean _ _ a b c

theorem bint_col (H : M3) (a b c : Int)
    (htr1 : (H 0 0).re + (H 1 1).re + (H 2 2).re = a + b + c)
    (htr2 : (mmul H H 0 0).re + (mmul H H 1 1).re + (mmul H H 2 2).re = a * a + b * b + c * c)
    (j : Fin 3) :
    bint H a b c 0 j + bint H a b c 1 j + bint H a b c 2 j = rr a b c := by
  revert j
  refine fin3_cases _ ?_ ?_ ?_ <;> simp only [bint, f3, rr, mdiag] <;>
    rw [projector_diag_formula, projector_diag_formula, projector_diag_formula]
  · have t := lagrange_trace ((mmul H H 0 0).re + (mmul H H 1 1).re + (mmul H H 2 2).re) ((H 0 0).re + (H 1 1).re + (H 2 2).re) a b c htr1 htr2
    generalize (mmul H H 0 0).re = x0 at t ⊢
    generalize (mmul H H 1 1).re = x1 at t ⊢
    generalize (mmul H H 2 2).re = x2 at t ⊢
    generalize (H 0 0).re = h0 at t ⊢
    generalize (H 1 1).re = h1 at t ⊢
    generalize (H 2 2).re = h2 at t ⊢
    have e : (x0 - (b + c) * h0 + b * c) * (((b - a) * (b - c)) * ((c - a) * (c - b)))
        + (x1 - (b + c) * h1 + b * c) * (((b - a) * (b - c)) * ((c - a) * (c - b)))
        + (x2 - (b + c) * h2 + b * c) * (((b - a) * (b - c)) * ((c - a) * (c - b)))
        = (x0 + x1 + x2 - (b + c) * (h0 + h1 + h2) + (b * c + b * c + b * c))
          * (((b - a) * (b - c)) * ((c - a) * (c - b))) := by dmNorm
    rw [e, t]; dmNorm
  · have t := lagrange_trace ((mmul H H 0 0).re + (mmul H H 1 1).re + (mmul H H 2 2).re) ((H 0 0).re + (H 1 1).re + (H 2 2).re) b a c (by rw [htr1]; omega) (by rw [htr2]; omega)
    generalize (mmul H H 0 0).re = x0 at t ⊢
    generalize (mmul H H 1 1).re = x1 at t ⊢
    generalize (mmul H H 2 2).re = x2 at t ⊢
    generalize (H 0 0).re = h0 at t ⊢
    generalize (H 1 1).re = h1 at t ⊢
    generalize (H 2 2).re = h2 at t ⊢
    have e : (x0 - (a + c) * h0 + a * c) * (((a - b) * (a - c)) * ((c - a) * (c - b)))
        + (x1 - (a + c) * h1 + a * c) * (((a - b) * (a - c)) * ((c - a) * (c - b)))
        + (x2 - (a + c) * h2 + a * c) * (((a - b) * (a - c)) * ((c - a) * (c - b)))
        = (x0 + x1 + x2 - (a + c) * (h0 + h1 + h2) + (a * c + a * c + a * c))
          * (((a - b) * (a - c)) * ((c - a) * (c - b))) := by dmNorm
    rw [e, t]; dmNorm
  · have t := lagrange_trace ((mmul H H 0 0).re + (mmul H H 1 1).re + (mmul H H 2 2).re) ((H 0 0).re + (H 1 1).re + (H 2 2).re) c a b (by rw [htr1]; omega) (by rw [htr2]; omega)
    generalize (mmul H H 0 0).re = x0 at t ⊢
    generalize (mmul H H 1 1).re = x1 at t ⊢
    generalize (mmul H H 2 2).re = x2 at t ⊢
    generalize (H 0 0).re = h0 at t ⊢
    generalize (H 1 1).re = h1 at t ⊢
    generalize (H 2 2).re = h2 at t ⊢
    have e : (x0 - (a + b) * h0 + a * b) * (((a - b) * (a - c)) * ((b - a) * (b - c)))
        + (x1 - (a + b) * h1 + a * b) * (((a - b) * (a - c)) * ((b - a) * (b - c)))
        + (x2 - (a + b) * h2 + a * b) * (((a - b) * (a - c)) * ((b - a) * (b - c)))
        = (x0 + x1 + x2 - (a + b) * (h0 + h1 + h2) + (a * b + a * b + a * b))
          * (((a - b) * (a - c)) * ((b - a) * (b - c))) := by dmNorm
    rw [e, t]; dmNorm

end DiscreteMath.Quantum.DephasingMajorization.Gauss3

namespace DiscreteMath.Quantum.DephasingMajorization.Gauss3

def gB (H : M3) (a b c : Int) (i j : Fin 3) : Nat := (rr a b c * bint H a b c i j).toNat
def gr (a b c : Int) : Nat := (rr a b c * rr a b c).toNat
def gd (H : M3) (i : Fin 3) : Nat := (H i i).re.toNat
def gl (a b c : Int) (j : Fin 3) : Nat := (f3 a b c j).toNat

theorem gauss3_data (H : M3) (a b c : Int) (hH : mherm H)
    (hch : mzero (mmul (mmul (S H a) (S H b)) (S H c)))
    (htr1 : (H 0 0).re + (H 1 1).re + (H 2 2).re = a + b + c)
    (htr2 : (mmul H H 0 0).re + (mmul H H 1 1).re + (mmul H H 2 2).re = a * a + b * b + c * c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : ∀ i, 0 ≤ (H i i).re) :
    0 < gr a b c ∧
    (∀ i, DiscreteMath.Quantum.DephasingMajorization.sumN 3 (gB H a b c i) = gr a b c) ∧
    (∀ j, DiscreteMath.Quantum.DephasingMajorization.sumN 3 (fun i => gB H a b c i j) = gr a b c * 1) ∧
    (∀ i, gr a b c * gd H i = DiscreteMath.Quantum.DephasingMajorization.sumN 3 (fun j => gB H a b c i j * gl a b c j)) := by
  have hR : rr a b c ≠ 0 := by
    simp only [rr]
    refine Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero ?_ ?_) (Int.mul_ne_zero ?_ ?_))
      (Int.mul_ne_zero ?_ ?_) <;> omega
  have hRR : 0 < rr a b c * rr a b c := by
    rcases Int.lt_or_gt_of_ne hR with h | h
    · exact Int.mul_pos_of_neg_of_neg h h
    · exact Int.mul_pos h h
  have sg := bint_sign H hH a b c hch
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gr]; omega
  · intro i
    rw [sumN3]
    have row := bint_row H a b c i
    have e : rr a b c * bint H a b c i 0 + rr a b c * bint H a b c i 1 + rr a b c * bint H a b c i 2
        = rr a b c * rr a b c := by rw [← Int.mul_add, ← Int.mul_add, row]
    have s0 := sg i 0
    have s1 := sg i 1
    have s2 := sg i 2
    simp only [gB, gr]
    omega
  · intro j
    rw [sumN3]
    have col := bint_col H a b c htr1 htr2 j
    have e : rr a b c * bint H a b c 0 j + rr a b c * bint H a b c 1 j + rr a b c * bint H a b c 2 j
        = rr a b c * rr a b c := by rw [← Int.mul_add, ← Int.mul_add, col]
    have s0 := sg 0 j
    have s1 := sg 1 j
    have s2 := sg 2 j
    simp only [gB, gr]
    omega
  · intro i
    rw [sumN3]
    have mean := bint_mean H a b c i
    have s0 := sg i 0
    have s1 := sg i 1
    have s2 := sg i 2
    have hdi := hd i
    simp only [gB, gr, gd, gl, f3]
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_mul, Int.natCast_add]
    rw [Int.toNat_of_nonneg (Int.le_of_lt hRR), Int.toNat_of_nonneg hdi, Int.toNat_of_nonneg s0,
      Int.toNat_of_nonneg s1, Int.toNat_of_nonneg s2, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb,
      Int.toNat_of_nonneg hc]
    generalize bint H a b c i 0 = b0 at mean ⊢
    generalize bint H a b c i 1 = b1 at mean ⊢
    generalize bint H a b c i 2 = b2 at mean ⊢
    generalize rr a b c = R at mean ⊢
    generalize (H i i).re = h at mean ⊢
    have e : R * b0 * a + R * b1 * b + R * b2 * c = R * (a * b0 + b * b1 + c * b2) := by dmNorm
    rw [e, mean]; dmNorm

theorem gauss3_dephasing_entropy (H : M3) (a b c : Int) (hH : mherm H)
    (hch : mzero (mmul (mmul (S H a) (S H b)) (S H c)))
    (htr1 : (H 0 0).re + (H 1 1).re + (H 2 2).re = a + b + c)
    (htr2 : (mmul H H 0 0).re + (mmul H H 1 1).re + (mmul H H 2 2).re = a * a + b * b + c * c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : ∀ i, 0 ≤ (H i i).re) :
    DiscreteMath.Quantum.DephasingMajorization.prodN 3 (fun i => gd H i ^ gd H i)
      ≤ DiscreteMath.Quantum.DephasingMajorization.prodN 3 (fun j => (gl a b c j ^ gl a b c j) ^ 1) := by
  obtain ⟨hr, hrow, hcol, hdd⟩ := gauss3_data H a b c hH hch htr1 htr2 hab hac hbc ha hb hc hd
  exact DiscreteMath.Quantum.DephasingMajorization.dephasing_entropy_order_all_n 3 3 (gr a b c) (gB H a b c) (gd H) (gl a b c)
    (fun _ => 1) hr hrow hcol hdd

theorem gauss3_diag_majorized (H : M3) (a b c : Int) (hH : mherm H)
    (hch : mzero (mmul (mmul (S H a) (S H b)) (S H c)))
    (htr1 : (H 0 0).re + (H 1 1).re + (H 2 2).re = a + b + c)
    (htr2 : (mmul H H 0 0).re + (mmul H H 1 1).re + (mmul H H 2 2).re = a * a + b * b + c * c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : ∀ i, 0 ≤ (H i i).re) (t : Nat) :
    DiscreteMath.Quantum.DephasingMajorization.sumN 3 (fun i => gd H i - t) ≤ DiscreteMath.Quantum.DephasingMajorization.sumN 3 (fun j => 1 * (gl a b c j - t)) := by
  obtain ⟨hr, hrow, hcol, hdd⟩ := gauss3_data H a b c hH hch htr1 htr2 hab hac hbc ha hb hc hd
  exact DiscreteMath.Quantum.DephasingMajorization.threshold_majorization_all_n 3 3 (gr a b c) (gB H a b c) (gd H) (gl a b c)
    (fun _ => 1) hr hrow hcol hdd t

end DiscreteMath.Quantum.DephasingMajorization.Gauss3

namespace DiscreteMath.Quantum.DephasingMajorization.Gauss3

def Hx : M3
  | 0, 0 => ⟨1, 0⟩ | 0, 1 => ⟨0, 1⟩ | 0, 2 => ⟨0, 0⟩
  | 1, 0 => ⟨0, -1⟩ | 1, 1 => ⟨1, 0⟩ | 1, 2 => ⟨0, 0⟩
  | 2, 0 => ⟨0, 0⟩ | 2, 1 => ⟨0, 0⟩ | 2, 2 => ⟨3, 0⟩

theorem witness_gauss3_hypotheses :
    mherm Hx ∧ mzero (mmul (mmul (S Hx 3) (S Hx 2)) (S Hx 0)) ∧
    (Hx 0 0).re + (Hx 1 1).re + (Hx 2 2).re = 3 + 2 + 0 ∧
    (mmul Hx Hx 0 0).re + (mmul Hx Hx 1 1).re + (mmul Hx Hx 2 2).re = 3 * 3 + 2 * 2 + 0 * 0 ∧
    (∀ i, 0 ≤ (Hx i i).re) := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · unfold mherm; decide
  · unfold mzero; decide

theorem witness_gauss3_entropy :
    DiscreteMath.Quantum.DephasingMajorization.prodN 3 (fun i => gd Hx i ^ gd Hx i)
      ≤ DiscreteMath.Quantum.DephasingMajorization.prodN 3 (fun j => (gl 3 2 0 j ^ gl 3 2 0 j) ^ 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := witness_gauss3_hypotheses
  exact gauss3_dephasing_entropy Hx 3 2 0 h1 h2 h3 h4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h5

theorem witness_gauss3_values :
    DiscreteMath.Quantum.DephasingMajorization.prodN 3 (fun i => gd Hx i ^ gd Hx i) = 27 ∧
    DiscreteMath.Quantum.DephasingMajorization.prodN 3 (fun j => (gl 3 2 0 j ^ gl 3 2 0 j) ^ 1) = 108 := by
  decide

end DiscreteMath.Quantum.DephasingMajorization.Gauss3

namespace DiscreteMath.Quantum.DephasingMajorization.Gauss3

theorem two_level_diag_sign (H : M3) (hH : mherm H) (a b : Int)
    (hmin : mzero (mmul (S H b) (S H a))) (i : Fin 3) :
    0 ≤ (a - b) * (S H b i i).re := by
  have hs := annihilate_shift (S H b) H a b hmin
  have e1 : (mmul (S H b) (S H b) i i).re = (a - b) * (S H b i i).re := by rw [hs]; rfl
  rw [← e1, herm_diag_sq _ (herm_S H hH b) i]
  have := sq_nonneg_i (S H b i 0).re
  have := sq_nonneg_i (S H b i 0).im
  have := sq_nonneg_i (S H b i 1).re
  have := sq_nonneg_i (S H b i 1).im
  have := sq_nonneg_i (S H b i 2).re
  have := sq_nonneg_i (S H b i 2).im
  omega

theorem S_diag (H : M3) (a : Int) (i : Fin 3) : (S H a i i).re = (H i i).re - a := by
  simp only [S, madd, msc, mI, GI.add]; simp; omega

def f2 (a b : Int) : Fin 2 → Int
  | 0 => a
  | 1 => b

theorem sumN2 (f : Fin 2 → Nat) : DiscreteMath.Quantum.DephasingMajorization.sumN 2 f = f 0 + f 1 := by
  simp only [DiscreteMath.Quantum.DephasingMajorization.sumN, Nat.zero_add]; rfl

theorem fin2_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨n + 2, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 n))

def dB (H : M3) (a b : Int) (i : Fin 3) : Fin 2 → Nat :=
  fun j => (f2 ((a - b) * ((H i i).re - b)) ((b - a) * ((H i i).re - a)) j).toNat

def dl (a b : Int) (j : Fin 2) : Nat := (f2 a b j).toNat

def dmult : Fin 2 → Nat
  | 0 => 1
  | 1 => 2

theorem gauss3_degenerate_data (H : M3) (a b : Int) (hH : mherm H)
    (hmin : mzero (mmul (S H a) (S H b)))
    (htr1 : (H 0 0).re + (H 1 1).re + (H 2 2).re = a + b + b)
    (hab : a ≠ b) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : ∀ i, 0 ≤ (H i i).re) :
    0 < ((a - b) * (a - b)).toNat ∧
    (∀ i, DiscreteMath.Quantum.DephasingMajorization.sumN 2 (dB H a b i) = ((a - b) * (a - b)).toNat) ∧
    (∀ j, DiscreteMath.Quantum.DephasingMajorization.sumN 3 (fun i => dB H a b i j) = ((a - b) * (a - b)).toNat * dmult j) ∧
    (∀ i, ((a - b) * (a - b)).toNat * gd H i = DiscreteMath.Quantum.DephasingMajorization.sumN 2 (fun j => dB H a b i j * dl a b j)) := by
  have hmin' : mzero (mmul (S H b) (S H a)) := by rw [S_comm]; exact hmin
  have sA : ∀ i, 0 ≤ (a - b) * ((H i i).re - b) := by
    intro i; have := two_level_diag_sign H hH a b hmin' i; rw [S_diag] at this; exact this
  have sB : ∀ i, 0 ≤ (b - a) * ((H i i).re - a) := by
    intro i; have := two_level_diag_sign H hH b a hmin i; rw [S_diag] at this; exact this
  have hpos : 0 < (a - b) * (a - b) := by
    rcases Int.lt_or_gt_of_ne (show a - b ≠ 0 by omega) with h | h
    · exact Int.mul_pos_of_neg_of_neg h h
    · exact Int.mul_pos h h
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i
    rw [sumN2]
    have e : (a - b) * ((H i i).re - b) + (b - a) * ((H i i).re - a) = (a - b) * (a - b) := by
      generalize (H i i).re = h; dmNorm
    have s1 := sA i
    have s2 := sB i
    simp only [dB, f2]
    omega
  · have e0 : (a - b) * ((H 0 0).re - b) + (a - b) * ((H 1 1).re - b) + (a - b) * ((H 2 2).re - b)
        = (a - b) * (a - b) := by
      have : (a - b) * ((H 0 0).re - b) + (a - b) * ((H 1 1).re - b) + (a - b) * ((H 2 2).re - b)
          = (a - b) * ((H 0 0).re + (H 1 1).re + (H 2 2).re - b - b - b) := by
        generalize (H 0 0).re = x; generalize (H 1 1).re = y; generalize (H 2 2).re = z; dmNorm
      rw [this, htr1]; congr 1; omega
    have e1 : (b - a) * ((H 0 0).re - a) + (b - a) * ((H 1 1).re - a) + (b - a) * ((H 2 2).re - a)
        = (a - b) * (a - b) * 2 := by
      have : (b - a) * ((H 0 0).re - a) + (b - a) * ((H 1 1).re - a) + (b - a) * ((H 2 2).re - a)
          = (b - a) * ((H 0 0).re + (H 1 1).re + (H 2 2).re - a - a - a) := by
        generalize (H 0 0).re = x; generalize (H 1 1).re = y; generalize (H 2 2).re = z; dmNorm
      rw [this, htr1]
      have : a + b + b - a - a - a = (b - a) * 2 := by omega
      rw [this]; dmNorm
    have a0 := sA 0
    have a1 := sA 1
    have a2 := sA 2
    have b0 := sB 0
    have b1 := sB 1
    have b2 := sB 2
    refine fin2_cases _ ?_ ?_
    · rw [sumN3]
      simp only [dB, f2, dmult]
      show ((a - b) * ((H 0 0).re - b)).toNat + ((a - b) * ((H 1 1).re - b)).toNat
        + ((a - b) * ((H 2 2).re - b)).toNat = ((a - b) * (a - b)).toNat * 1
      omega
    · rw [sumN3]
      simp only [dB, f2, dmult]
      show ((b - a) * ((H 0 0).re - a)).toNat + ((b - a) * ((H 1 1).re - a)).toNat
        + ((b - a) * ((H 2 2).re - a)).toNat = ((a - b) * (a - b)).toNat * 2
      omega
  · intro i
    rw [sumN2]
    have s1 := sA i
    have s2 := sB i
    have hdi := hd i
    simp only [dB, dl, gd, f2]
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_mul, Int.natCast_add]
    rw [Int.toNat_of_nonneg (Int.le_of_lt hpos), Int.toNat_of_nonneg hdi, Int.toNat_of_nonneg s1,
      Int.toNat_of_nonneg s2, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
    generalize (H i i).re = h
    dmNorm

theorem gauss3_degenerate_dephasing_entropy (H : M3) (a b : Int) (hH : mherm H)
    (hmin : mzero (mmul (S H a) (S H b)))
    (htr1 : (H 0 0).re + (H 1 1).re + (H 2 2).re = a + b + b)
    (hab : a ≠ b) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : ∀ i, 0 ≤ (H i i).re) :
    DiscreteMath.Quantum.DephasingMajorization.prodN 3 (fun i => gd H i ^ gd H i)
      ≤ DiscreteMath.Quantum.DephasingMajorization.prodN 2 (fun j => (dl a b j ^ dl a b j) ^ dmult j) := by
  obtain ⟨hr, hrow, hcol, hdd⟩ := gauss3_degenerate_data H a b hH hmin htr1 hab ha hb hd
  exact DiscreteMath.Quantum.DephasingMajorization.dephasing_entropy_order_all_n 3 2 _ (dB H a b) (gd H) (dl a b) dmult hr hrow hcol hdd

end DiscreteMath.Quantum.DephasingMajorization.Gauss3

namespace DiscreteMath.Quantum.DephasingMajorization.GaussianLeeYang

def wr2 (p s : Int) : Int := p*p - s*s
def wi2 (p s : Int) : Int := 2*(p*s)
def wr3 (p s : Int) : Int := p*wr2 p s - s*wi2 p s
def wi3 (p s : Int) : Int := p*wi2 p s + s*wr2 p s
def wr4 (p s : Int) : Int := p*wr3 p s - s*wi3 p s
def wi4 (p s : Int) : Int := p*wi3 p s + s*wr3 p s

def palZr (c0 c1 c2 p s m : Int) : Int :=
  c0*wr4 p s + c1*(m*wr3 p s) + (c2 + 2*c0)*(m*m*wr2 p s) + c1*(m*m*m*p) + c0*(m*m*m*m)
def palZi (c0 c1 c2 p s m : Int) : Int :=
  c0*wi4 p s + c1*(m*wi3 p s) + (c2 + 2*c0)*(m*m*wi2 p s) + c1*(m*m*m*s)

theorem key_re (c0 c1 c2 p s m : Int) :
    c0*((p*(p*p + s*s + m*m))*(p*(p*p + s*s + m*m)) - (s*(p*p + s*s - m*m))*(s*(p*p + s*s - m*m)))
      + c1*((p*(p*p + s*s + m*m))*(m*(p*p + s*s))) + c2*((m*(p*p + s*s))*(m*(p*p + s*s)))
    = palZr c0 c1 c2 p s m * wr2 p s + palZi c0 c1 c2 p s m * wi2 p s := by
  simp only [palZr, palZi, wr2, wi2, wr3, wi3, wr4, wi4]
  dmNorm

theorem key_im (c0 c1 c2 p s m : Int) :
    2*c0*((p*(p*p + s*s + m*m))*(s*(p*p + s*s - m*m))) + c1*((s*(p*p + s*s - m*m))*(m*(p*p + s*s)))
    = palZi c0 c1 c2 p s m * wr2 p s - palZr c0 c1 c2 p s m * wi2 p s := by
  simp only [palZr, palZi, wr2, wi2, wr3, wi3, wr4, wi4]
  dmNorm

theorem palZr_origin (c0 c1 c2 m : Int) : palZr c0 c1 c2 0 0 m = c0*(m*m*m*m) := by
  simp only [palZr, wr2, wi2, wr3, wi3, wr4, wi4]; dmNorm

theorem palindromic_quartic_lee_yang (c0 c1 c2 p s m : Int) (hc0 : 0 < c0) (hm : 0 < m)
    (hdisc : 4*(c0*c2) ≤ c1*c1)
    (hq2 : 0 ≤ 4*c0 + 2*c1 + c2) (hqm2 : 0 ≤ 4*c0 - 2*c1 + c2)
    (hv1 : c1 ≤ 4*c0) (hv2 : -(4*c0) ≤ c1)
    (hZr : palZr c0 c1 c2 p s m = 0) (hZi : palZi c0 c1 c2 p s m = 0) :
    p*p + s*s = m*m := by
  have hN : 0 < p*p + s*s := by
    have hp := DiscreteMath.Quantum.DephasingMajorization.Gauss3.sq_nonneg_i p
    have hs := DiscreteMath.Quantum.DephasingMajorization.Gauss3.sq_nonneg_i s
    refine Int.not_le.mp (fun hle => ?_)
    have h0 : p*p + s*s = 0 := by omega
    have hp0 : p*p = 0 := by omega
    have hs0 : s*s = 0 := by omega
    have e1 := DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.eq_zero_of_sq_eq_zero p hp0
    have e2 := DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.eq_zero_of_sq_eq_zero s hs0
    subst e1 e2
    rw [palZr_origin] at hZr
    have hm4 : 0 < m*m*m*m := Int.mul_pos (Int.mul_pos (Int.mul_pos hm hm) hm) hm
    have := Int.mul_pos hc0 hm4
    omega
  have Ere := key_re c0 c1 c2 p s m
  have Eim := key_im c0 c1 c2 p s m
  rw [hZr, hZi] at Ere Eim
  simp only [Int.zero_mul, Int.add_zero, Int.sub_zero] at Ere Eim
  generalize hXr : p*(p*p + s*s + m*m) = Xr at Ere Eim
  generalize hXi : s*(p*p + s*s - m*m) = Xi at Ere Eim
  generalize hW : m*(p*p + s*s) = W at Ere Eim
  have hWpos : 0 < W := by rw [← hW]; exact Int.mul_pos hm hN
  have hXi0 : Xi = 0 := by
    have f : Xi*(2*(c0*Xr) + c1*W) = 0 := by
      have : Xi*(2*(c0*Xr) + c1*W) = 2*c0*(Xr*Xi) + c1*(Xi*W) := by dmNorm
      rw [this]; exact Eim
    rcases Int.mul_eq_zero.mp f with h | h
    · exact h
    · have g : 4*c0*(c0*(Xr*Xr - Xi*Xi) + c1*(Xr*W) + c2*(W*W))
          = (2*(c0*Xr) + c1*W)*(2*(c0*Xr) + c1*W) - (c1*c1 - 4*(c0*c2))*(W*W) - 4*(c0*c0)*(Xi*Xi) := by
        dmNorm
      rw [Ere, Int.mul_zero, h, Int.zero_mul] at g
      have hw2 : 0 ≤ (c1*c1 - 4*(c0*c2))*(W*W) := Int.mul_nonneg (by omega) (DiscreteMath.Quantum.DephasingMajorization.Gauss3.sq_nonneg_i W)
      have hx2 : 0 ≤ (c0*c0)*(Xi*Xi) := Int.mul_nonneg (DiscreteMath.Quantum.DephasingMajorization.Gauss3.sq_nonneg_i c0) (DiscreteMath.Quantum.DephasingMajorization.Gauss3.sq_nonneg_i Xi)
      have e4 : 4*(c0*c0)*(Xi*Xi) = 4*((c0*c0)*(Xi*Xi)) := Int.mul_assoc _ _ _
      have hz : (c0*c0)*(Xi*Xi) = 0 := by omega
      rcases Int.mul_eq_zero.mp hz with h1 | h1
      · have := Int.mul_pos hc0 hc0; omega
      · exact DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.eq_zero_of_sq_eq_zero Xi h1
  rw [hXi0] at hXi
  rcases Int.mul_eq_zero.mp hXi with hs | hs
  · subst hs
    have hroot : c0*(Xr*Xr) + c1*(Xr*W) + c2*(W*W) = 0 := by
      rw [hXi0] at Ere; simp only [Int.mul_zero, Int.sub_zero] at Ere; exact Ere
    have hI := DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.quadratic_roots_in_interval c0 c1 c2 Xr W hc0 hWpos hq2 hqm2 hv1 hv2 hroot
    rw [← hXr, ← hW] at hI
    simp only [Int.mul_zero, Int.add_zero] at hI ⊢
    have hp2 : 0 < p*p := by simpa using hN
    rcases Int.lt_trichotomy p 0 with hp | hp | hp
    · have h1 : p*(p*p + m*m) ≥ -(2*(m*(p*p))) := hI.2
      have e : p*(p*p + m*m) + 2*(m*(p*p)) = p*((p + m)*(p + m)) := by dmNorm
      have h2 : 0 ≤ p*((p + m)*(p + m)) := by omega
      have h3 : (p + m)*(p + m) ≤ 0 := by
        refine Int.not_lt.mp (fun hlt => ?_)
        have := Int.mul_neg_of_neg_of_pos hp hlt
        omega
      have h4 : (p + m)*(p + m) = 0 := by have := DiscreteMath.Quantum.DephasingMajorization.Gauss3.sq_nonneg_i (p + m); omega
      have h5 := DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.eq_zero_of_sq_eq_zero _ h4
      have : p = -m := by omega
      subst this; rw [Int.neg_mul_neg]
    · subst hp; simp at hp2
    · have h1 : p*(p*p + m*m) ≤ 2*(m*(p*p)) := hI.1
      have e : 2*(m*(p*p)) - p*(p*p + m*m) = -(p*((p - m)*(p - m))) := by dmNorm
      have h2 : p*((p - m)*(p - m)) ≤ 0 := by omega
      have h3 : (p - m)*(p - m) ≤ 0 := by
        refine Int.not_lt.mp (fun hlt => ?_)
        have := Int.mul_pos hp hlt
        omega
      have h4 : (p - m)*(p - m) = 0 := by have := DiscreteMath.Quantum.DephasingMajorization.Gauss3.sq_nonneg_i (p - m); omega
      have h5 := DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.eq_zero_of_sq_eq_zero _ h4
      have : p = m := by omega
      subst this; rfl
  · omega

theorem c4_lee_yang_gaussian_rational (u v p s m : Int) (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) (hm : 0 < m)
    (hZr : palZr (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c0 u v) (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c1 u v) (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c2 u v) p s m = 0)
    (hZi : palZi (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c0 u v) (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c1 u v) (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c2 u v) p s m = 0) :
    p*p + s*s = m*m := by
  have huu : 0 ≤ u*u := Int.mul_nonneg hu hu
  have hvv : 0 < v*v := Int.mul_pos hv hv
  have huv2 : u*u ≤ v*v := Int.mul_le_mul huv huv hu (by omega)
  have h1 : 0 ≤ u*u*(v*v) := Int.mul_nonneg huu (Int.le_of_lt hvv)
  have h2 : 0 ≤ u*u*(u*u) := Int.mul_nonneg huu huu
  have h3 : u*u*(v*v) ≤ v*v*(v*v) := Int.mul_le_mul_of_nonneg_right huv2 (Int.le_of_lt hvv)
  have hc0 : 0 < DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c0 u v := Int.mul_pos hvv hvv
  refine palindromic_quartic_lee_yang _ _ _ p s m hc0 hm ?_ ?_ ?_ ?_ ?_ hZr hZi
  · have e := DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4_disc_identity u v
    have q := Int.mul_nonneg (Int.mul_nonneg (by omega : (0:Int) ≤ 8) (Int.le_of_lt hc0))
      (DiscreteMath.Quantum.DephasingMajorization.Gauss3.sq_nonneg_i (v*v - u*u))
    simp only [DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c0, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c1, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c2] at q ⊢
    have e2 : 4*(v*v*(v*v))*(4*(u*u*(v*v)) + 2*(u*u*(u*u)) - 2*(v*v*(v*v)))
        = 4*(v*v*(v*v)*(4*(u*u*(v*v)) + 2*(u*u*(u*u)) - 2*(v*v*(v*v)))) := Int.mul_assoc _ _ _
    omega
  · have e := DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4_q_at_two u v
    simp only [DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c0, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c1, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c2]; omega
  · have e := DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4_q_at_minus_two u v
    have := DiscreteMath.Quantum.DephasingMajorization.Gauss3.sq_nonneg_i (v*v - u*u)
    simp only [DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c0, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c1, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c2]; omega
  · simp only [DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c0, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c1]; omega
  · simp only [DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c0, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c1]; omega

theorem k4_lee_yang_gaussian_rational (u v p s m : Int) (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) (hm : 0 < m)
    (hZr : palZr (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c0 u v) (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c1 u v) (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c2 u v) p s m = 0)
    (hZi : palZi (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c0 u v) (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c1 u v) (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c2 u v) p s m = 0) :
    p*p + s*s = m*m := by
  have hvv : 0 < v*v := Int.mul_pos hv hv
  have hc0 : 0 < DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c0 u v := Int.mul_pos hvv hvv
  have huu : 0 ≤ u*u := Int.mul_nonneg hu hu
  have hu3 : 0 ≤ u*u*u := Int.mul_nonneg huu hu
  have h1 : 0 ≤ u*u*u*v := Int.mul_nonneg hu3 (by omega)
  have h2 : 0 ≤ u*u*(u*u) := Int.mul_nonneg huu huu
  have huv2 : u*u ≤ v*v := Int.mul_le_mul huv huv hu (by omega)
  have huv3 : u*u*u ≤ v*v*v := Int.mul_le_mul huv2 huv hu (Int.le_of_lt hvv)
  have huv4 : u*u*u*v ≤ v*v*v*v := Int.mul_le_mul_of_nonneg_right huv3 (by omega)
  have e4 : v*v*v*v = v*v*(v*v) := by rw [Int.mul_assoc (v*v)]
  refine palindromic_quartic_lee_yang _ _ _ p s m hc0 hm ?_ ?_ ?_ ?_ ?_ hZr hZi
  · have e := DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4_disc_identity u v
    have q : 0 ≤ 8*(v*v)*((v*v - u*u)*(v*v - u*u))*(2*(u*u) + v*v) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (DiscreteMath.Quantum.DephasingMajorization.Gauss3.sq_nonneg_i _)) (by omega)
    simp only [DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c0, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c1, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c2]
    have e2 : 4*(v*v*(v*v))*(6*(u*u*(u*u)) - 2*(v*v*(v*v)))
        = 4*(v*v*(v*v)*(6*(u*u*(u*u)) - 2*(v*v*(v*v)))) := Int.mul_assoc _ _ _
    omega
  · simp only [DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c0, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c1, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c2]; omega
  · have e := DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4_q_at_minus_two u v
    have hq : 0 ≤ 2*((u - v)*(u - v))*(3*(u*u) + 2*(u*v) + v*v) :=
      Int.mul_nonneg (by have := DiscreteMath.Quantum.DephasingMajorization.Gauss3.sq_nonneg_i (u - v); omega)
        (by have := Int.mul_nonneg hu (show (0:Int) ≤ v by omega); omega)
    simp only [DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c0, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c1, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c2]; omega
  · simp only [DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c0, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c1]; omega
  · simp only [DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c0, DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.k4c1]; omega

theorem witness_c4_at_a_one_zero_minus_one :
    palZr (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c0 1 1) (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c1 1 1) (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c2 1 1) (-1) 0 1 = 0 ∧
    palZi (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c0 1 1) (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c1 1 1) (DiscreteMath.Quantum.DephasingMajorization.CycleLeeYang.c4c2 1 1) (-1) 0 1 = 0 := by
  decide

end DiscreteMath.Quantum.DephasingMajorization.GaussianLeeYang

namespace DiscreteMath.Quantum.DephasingMajorization.Karamata

open DiscreteMath.Quantum.DephasingMajorization

theorem kbern (N k : Nat) (h : 1 ≤ N) : N ^ k * (N - k) ≤ N * (N - 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : N * (N - 1) ^ (k + 1) = (N - 1) * (N * (N - 1) ^ k) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [e1]
    have h2 : (N - 1) * (N ^ k * (N - k)) ≤ (N - 1) * (N * (N - 1) ^ k) := Nat.mul_le_mul_left _ ih
    refine Nat.le_trans ?_ h2
    have h3 : N * (N - (k + 1)) ≤ (N - 1) * (N - k) := by
      rcases Nat.lt_or_ge N (k + 1) with hl | hl
      · have : N - (k + 1) = 0 := by omega
        rw [this, Nat.mul_zero]; exact Nat.zero_le _
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
        have a1 : k + 1 + m - (k + 1) = m := by omega
        have a2 : k + 1 + m - 1 = k + m := by omega
        have a3 : k + 1 + m - k = m + 1 := by omega
        rw [a1, a2, a3]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        ac_nf
        omega
    have h4 : N ^ k * (N * (N - (k + 1))) ≤ N ^ k * ((N - 1) * (N - k)) := Nat.mul_le_mul_left _ h3
    rw [Nat.pow_succ]
    calc N ^ k * N * (N - (k + 1)) = N ^ k * (N * (N - (k + 1))) := by ac_rfl
      _ ≤ N ^ k * ((N - 1) * (N - k)) := h4
      _ = (N - 1) * (N ^ k * (N - k)) := by ac_rfl

theorem kpolyI (k : Int) : ((k + 1) * (k + 1)) * ((k + 1) * (k + 1)) + (k*k*k + (k*k + k*k + k*k) + (k + k + k + k) + 1 + 1 + 1) = (k + 1 + 1) * (k + 1 + 1) * (k * k + k + 1) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul] <;> ac_nf <;> omega

theorem kpolyN (k : Nat) : ((k + 1) * (k + 1)) * ((k + 1) * (k + 1)) ≤ (k + 1 + 1) * (k + 1 + 1) * (k * k + k + 1) := by
  have h := kpolyI (k : Int)
  have h1 := Int.natCast_nonneg (k*k*k)
  have h2 := Int.natCast_nonneg (k*k)
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at h1 h2 ⊢
  omega

theorem klog_convex_step (k : Nat) : (k + 1) ^ (2 * k + 2) ≤ (k + 1 + 1) ^ (k + 2) * k ^ k := by
  have hN : 1 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (Nat.le_add_left 1 k) (Nat.le_add_left 1 k)
  have hb := kbern ((k + 1) * (k + 1)) k hN
  have hNm1 : (k + 1) * (k + 1) - 1 = (k + 1 + 1) * k := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  have hNmk : (k + 1) * (k + 1) - k = k * k + k + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  rw [hNm1, hNmk] at hb
  have lhs : (k + 1) ^ (2 * k + 2) = ((k + 1) * (k + 1)) ^ k * ((k + 1) * (k + 1)) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, Nat.pow_mul, Nat.pow_succ, Nat.pow_two]
  have rhs : (k + 1 + 1) ^ (k + 2) * k ^ k = (k + 1 + 1) * (k + 1 + 1) * ((k + 1 + 1) * k) ^ k := by
    rw [Nat.mul_pow, Nat.pow_add, Nat.pow_two]; ac_rfl
  rw [lhs, rhs]
  have poly := kpolyN k
  have hpos : 0 < (k + 1) * (k + 1) := hN
  refine Nat.le_of_mul_le_mul_left (c := (k + 1) * (k + 1)) ?_ hpos
  generalize hNg : (k + 1) * (k + 1) = N at hb poly ⊢
  generalize hPg : N ^ k = P at hb ⊢
  generalize hQg : ((k + 1 + 1) * k) ^ k = Q at hb ⊢
  have s2 : P * (N * N) ≤ P * ((k + 1 + 1) * (k + 1 + 1) * (k * k + k + 1)) := Nat.mul_le_mul_left _ poly
  have s3 : (k + 1 + 1) * (k + 1 + 1) * (P * (k * k + k + 1)) ≤ (k + 1 + 1) * (k + 1 + 1) * (N * Q) := Nat.mul_le_mul_left _ hb
  calc N * (P * N) = P * (N * N) := by ac_rfl
    _ ≤ P * ((k + 1 + 1) * (k + 1 + 1) * (k * k + k + 1)) := s2
    _ = (k + 1 + 1) * (k + 1 + 1) * (P * (k * k + k + 1)) := by ac_rfl
    _ ≤ (k + 1 + 1) * (k + 1 + 1) * (N * Q) := s3
    _ = N * ((k + 1 + 1) * (k + 1 + 1) * Q) := by ac_rfl

def ka (t : Nat) : Nat := (t + 1) ^ (t + 1) * (t - 1) ^ (t - 1)
def kb (t : Nat) : Nat := t ^ (t + t)

theorem kb_le_ka (t : Nat) : kb t ≤ ka t := by
  rcases t with _ | k
  · decide
  · have h := klog_convex_step k
    simp only [kb, ka]
    rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, show k + 1 - 1 = k by omega, show k + 1 + 1 = k + 1 + 1 from rfl]
    rw [show (k + 1 + 1) ^ (k + 1 + 1) = (k + 1 + 1) ^ (k + 2) from rfl]
    exact h

theorem kb_pos (t : Nat) : 0 < kb t := by
  rcases t with _ | k
  · decide
  · exact Nat.pow_pos (Nat.succ_pos k)

theorem telescope (K : Nat) :
    (K + 1) ^ (K + 1) * prodN (K + 1) (fun t => kb t.val) = K ^ K * prodN (K + 1) (fun t => ka t.val) := by
  induction K with
  | zero => decide
  | succ K ih =>
    have e1 : prodN (K + 1 + 1) (fun t => kb t.val) = prodN (K + 1) (fun t => kb t.val) * kb (K + 1) := rfl
    have e2 : prodN (K + 1 + 1) (fun t => ka t.val) = prodN (K + 1) (fun t => ka t.val) * ka (K + 1) := rfl
    rw [e1, e2]
    generalize prodN (K + 1) (fun t => kb t.val) = B at ih ⊢
    generalize prodN (K + 1) (fun t => ka t.val) = A at ih ⊢
    simp only [ka, kb]
    rw [show K + 1 - 1 = K by omega]
    rw [show K + 1 + (K + 1) = (K + 1) + (K + 1) from rfl, Nat.pow_add (K + 1) (K + 1) (K + 1)]
    generalize (K + 1) ^ (K + 1) = P at ih ⊢
    generalize (K + 1 + 1) ^ (K + 1 + 1) = Q
    generalize K ^ K = R at ih ⊢
    calc Q * (B * (P * P)) = Q * P * (P * B) := by ac_rfl
      _ = Q * P * (R * A) := by rw [ih]
      _ = P * (A * (Q * R)) := by ac_rfl

theorem entry_identity (K : Nat) : ∀ x, x ≤ K →
    x ^ x * prodN K (fun t => kb t.val ^ (x - t.val)) = prodN K (fun t => ka t.val ^ (x - t.val)) := by
  induction K with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this; rfl
  | succ K ih =>
    intro x hx
    have eb : prodN (K + 1) (fun t => kb t.val ^ (x - t.val))
        = prodN K (fun t => kb t.val ^ (x - t.val)) * kb K ^ (x - K) := by
      simp only [prodN, Fin.val_castSucc, Fin.val_last]
    have ea : prodN (K + 1) (fun t => ka t.val ^ (x - t.val))
        = prodN K (fun t => ka t.val ^ (x - t.val)) * ka K ^ (x - K) := by
      simp only [prodN, Fin.val_castSucc, Fin.val_last]
    rw [eb, ea]
    rcases Nat.lt_or_ge x (K + 1) with hlt | hge
    · have h0 : x - K = 0 := by omega
      rw [h0, Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
      exact ih x (by omega)
    · have hxK : x = K + 1 := by omega
      subst hxK
      rw [show K + 1 - K = 1 by omega, Nat.pow_one, Nat.pow_one]
      have splitb : prodN K (fun t => kb t.val ^ (K + 1 - t.val))
          = prodN K (fun t => kb t.val ^ (K - t.val)) * prodN K (fun t => kb t.val) := by
        rw [← prodN_mul]
        refine prodN_congr _ _ _ (fun t => ?_)
        rw [show K + 1 - t.val = (K - t.val) + 1 by have := t.isLt; omega, Nat.pow_succ]
      have splita : prodN K (fun t => ka t.val ^ (K + 1 - t.val))
          = prodN K (fun t => ka t.val ^ (K - t.val)) * prodN K (fun t => ka t.val) := by
        rw [← prodN_mul]
        refine prodN_congr _ _ _ (fun t => ?_)
        rw [show K + 1 - t.val = (K - t.val) + 1 by have := t.isLt; omega, Nat.pow_succ]
      rw [splitb, splita]
      have hI := ih K (Nat.le_refl K)
      have tel := telescope K
      have eB : prodN (K + 1) (fun t => kb t.val) = prodN K (fun t => kb t.val) * kb K := by
        simp only [prodN, Fin.val_castSucc, Fin.val_last]
      have eA : prodN (K + 1) (fun t => ka t.val) = prodN K (fun t => ka t.val) * ka K := by
        simp only [prodN, Fin.val_castSucc, Fin.val_last]
      rw [eB, eA] at tel
      generalize prodN K (fun t => kb t.val ^ (K - t.val)) = PbK at hI ⊢
      generalize prodN K (fun t => ka t.val ^ (K - t.val)) = PaK at hI ⊢
      generalize prodN K (fun t => kb t.val) = Pb at tel ⊢
      generalize prodN K (fun t => ka t.val) = Pa at tel ⊢
      rw [← hI]
      calc (K + 1) ^ (K + 1) * (PbK * Pb * kb K) = PbK * ((K + 1) ^ (K + 1) * (Pb * kb K)) := by ac_rfl
        _ = PbK * (K ^ K * (Pa * ka K)) := by rw [tel]
        _ = K ^ K * PbK * Pa * ka K := by ac_rfl

theorem pow_sum_split (n K : Nat) (f : Fin K → Nat) (g : Fin n → Fin K → Nat) :
    prodN K (fun t => f t ^ sumN n (fun i => g i t)) = prodN n (fun i => prodN K (fun t => f t ^ g i t)) := by
  rw [← prodN_swap]
  exact prodN_congr _ _ _ (fun t => (prodN_pow_sum n (f t) (fun i => g i t)).symm)

theorem vector_identity (n K : Nat) (x : Fin n → Nat) (hx : ∀ i, x i ≤ K) :
    prodN n (fun i => x i ^ x i) * prodN K (fun t => kb t.val ^ sumN n (fun i => x i - t.val))
      = prodN K (fun t => ka t.val ^ sumN n (fun i => x i - t.val)) := by
  rw [pow_sum_split n K (fun t => kb t.val) (fun i t => x i - t.val),
    pow_sum_split n K (fun t => ka t.val) (fun i t => x i - t.val), ← prodN_mul]
  exact prodN_congr _ _ _ (fun i => entry_identity K (x i) (hx i))

theorem karamata_multiplicative_bounded (n K : Nat) (x y : Fin n → Nat)
    (hx : ∀ i, x i ≤ K) (hy : ∀ i, y i ≤ K)
    (hT : ∀ t : Fin K, sumN n (fun i => x i - t.val) ≤ sumN n (fun i => y i - t.val)) :
    prodN n (fun i => x i ^ x i) ≤ prodN n (fun i => y i ^ y i) := by
  have Ix := vector_identity n K x hx
  have Iy := vector_identity n K y hy
  have splitE : ∀ (f : Fin K → Nat), prodN K (fun t => f t ^ sumN n (fun i => y i - t.val))
      = prodN K (fun t => f t ^ sumN n (fun i => x i - t.val))
        * prodN K (fun t => f t ^ (sumN n (fun i => y i - t.val) - sumN n (fun i => x i - t.val))) := by
    intro f
    rw [← prodN_mul]
    refine prodN_congr _ _ _ (fun t => ?_)
    rw [← Nat.pow_add]
    congr 1
    have := hT t
    omega
  rw [splitE] at Iy
  rw [splitE] at Iy
  have hE : prodN K (fun t => kb t.val ^ (sumN n (fun i => y i - t.val) - sumN n (fun i => x i - t.val)))
      ≤ prodN K (fun t => ka t.val ^ (sumN n (fun i => y i - t.val) - sumN n (fun i => x i - t.val))) :=
    prodN_le _ _ _ (fun t => Nat.pow_le_pow_left (kb_le_ka t.val) _)
  have hBpos : 0 < prodN K (fun t => kb t.val ^ sumN n (fun i => x i - t.val))
      * prodN K (fun t => kb t.val ^ (sumN n (fun i => y i - t.val) - sumN n (fun i => x i - t.val))) :=
    Nat.mul_pos (prodN_pos _ _ (fun t => Nat.pow_pos (kb_pos t.val)))
      (prodN_pos _ _ (fun t => Nat.pow_pos (kb_pos t.val)))
  generalize prodN K (fun t => kb t.val ^ sumN n (fun i => x i - t.val)) = Bx at Ix Iy hBpos
  generalize prodN K (fun t => ka t.val ^ sumN n (fun i => x i - t.val)) = Ax at Ix Iy
  generalize prodN K (fun t => kb t.val ^ (sumN n (fun i => y i - t.val) - sumN n (fun i => x i - t.val))) = Eb at Iy hE hBpos
  generalize prodN K (fun t => ka t.val ^ (sumN n (fun i => y i - t.val) - sumN n (fun i => x i - t.val))) = Ea at Iy hE
  generalize prodN n (fun i => x i ^ x i) = Px at Ix ⊢
  generalize prodN n (fun i => y i ^ y i) = Py at Iy ⊢
  refine Nat.le_of_mul_le_mul_left (c := Bx * Eb) ?_ hBpos
  have s1 : Ax * Eb ≤ Ax * Ea := Nat.mul_le_mul_left _ hE
  calc Bx * Eb * Px = Px * Bx * Eb := by ac_rfl
    _ = Ax * Eb := by rw [Ix]
    _ ≤ Ax * Ea := s1
    _ = Py * (Bx * Eb) := by rw [Iy]
    _ = Bx * Eb * Py := by ac_rfl

theorem le_sumN (n : Nat) (f : Fin n → Nat) (i : Fin n) : f i ≤ sumN n f := by
  induction n with
  | zero => exact absurd i.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [sumN]
    rcases Nat.lt_or_ge i.val n with h | h
    · have := ih (fun j => f j.castSucc) ⟨i.val, h⟩
      have e : (⟨i.val, h⟩ : Fin n).castSucc = i := Fin.ext rfl
      rw [e] at this; omega
    · have e : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      rw [e]; omega

theorem karamata_multiplicative (n : Nat) (x y : Fin n → Nat)
    (hT : ∀ t : Nat, sumN n (fun i => x i - t) ≤ sumN n (fun i => y i - t)) :
    prodN n (fun i => x i ^ x i) ≤ prodN n (fun i => y i ^ y i) :=
  karamata_multiplicative_bounded n (sumN n x + sumN n y) x y
    (fun i => by have := le_sumN n x i; omega) (fun i => by have := le_sumN n y i; omega)
    (fun t => hT t.val)

def kx : Fin 3 → Nat
  | 0 => 2
  | 1 => 2
  | 2 => 1

def ky : Fin 3 → Nat
  | 0 => 3
  | 1 => 1
  | 2 => 1

theorem witness_karamata_thresholds :
    ∀ t : Fin 6, sumN 3 (fun i => kx i - t.val) ≤ sumN 3 (fun i => ky i - t.val) := by
  decide

theorem witness_karamata :
    prodN 3 (fun i => kx i ^ kx i) ≤ prodN 3 (fun i => ky i ^ ky i) ∧
    prodN 3 (fun i => kx i ^ kx i) = 16 ∧ prodN 3 (fun i => ky i ^ ky i) = 27 := by
  refine ⟨karamata_multiplicative_bounded 3 5 kx ky ?_ ?_ ?_, by decide, by decide⟩
  · intro i; revert i; decide
  · intro i; revert i; decide
  · intro t; have := witness_karamata_thresholds ⟨t.val, by have := t.isLt; omega⟩; exact this

end DiscreteMath.Quantum.DephasingMajorization.Karamata
