/-
  G5_Graph_AMGM_InitOnly.lean
  SPDX-License-Identifier: Apache-2.0

  Self-contained Init-only Lean 4.34.1 proof (no Mathlib, no Classical.choice,
  no Real, no sorry, no native_decide) of pure-Nat AM-GM and finite graph-collision
  product bounds:

    1. Pure-Nat Bernoulli inequality (no subtraction, no rationals).
    2. Pure-Nat weighted AM-GM: W^W * weightedProd ps <= (weightedSum ps)^W.
    3. Upper Graph-Collision Product Bound:
         sum ns = N^k  ∧  sumSq ns <= C * N^(2*k - D)  ==>  selfPowProd ns <= (C * N^(k - D))^(N^k).
    4. Lower Graph-Collision Product Bound (pure Nat via P = listProd ns):
         (∀ x ∈ ns, 0 < x) ∧ sum ns = N^k ∧ ns.length <= N^D ∧ D <= k
           ==>  N^((k - D) * N^k) <= selfPowProd ns.
    5. Constructive LimLe Refutation Step (pairs with Paper 05 `DecisionW11.limLe_sums_iff`):
         C^p < N  ∧  sumD_Q + 1 <= sumD_P  ==>  RHS_bound < LHS_bound.

  Pinned toolchain: leanprover/lean4:v4.34.1 (Init-only).
-/

namespace G5GraphAMGMInitOnly

/-! ## Section 1: Pure-Nat Bernoulli & Two-Term AM-GM Step -/

/-- Pure-Nat Bernoulli inequality: v^(k+1) + (k+1)*u*v^k <= (u + v)^(k+1). -/
theorem nat_bernoulli (u v : Nat) :
    ∀ k : Nat, v ^ (k + 1) + (k + 1) * u * v ^ k ≤ (u + v) ^ (k + 1)
  | 0 => by
    simp [Nat.pow_succ, Nat.pow_zero, Nat.add_comm]
  | k + 1 => by
    have ih := nat_bernoulli u v k
    -- (u + v)^(k+2) = (u + v)^(k+1) * (u + v) >= (v^(k+1) + (k+1)*u*v^k) * (u + v)
    have h1 : (v ^ (k + 1) + (k + 1) * u * v ^ k) * (u + v) ≤ (u + v) ^ (k + 1) * (u + v) :=
      Nat.mul_le_mul_right (u + v) ih
    have h2 : (u + v) ^ (k + 2) = (u + v) ^ (k + 1) * (u + v) := Nat.pow_succ (u + v) (k + 1)
    have hv1 : v ^ (k + 2) = v ^ (k + 1) * v := Nat.pow_succ v (k + 1)
    have hv0 : v ^ (k + 1) = v ^ k * v := Nat.pow_succ v k
    -- Expand (v^(k+1) + (k+1)*u*v^k)*(u + v)
    --   = v^(k+1)*u + v^(k+2) + (k+1)*u*v^k*u + (k+1)*u*v^(k+1)
    --   >= v^(k+2) + (k+2)*u*v^(k+1)
    have hexp :
        v ^ (k + 2) + (k + 2) * u * v ^ (k + 1)
          ≤ (v ^ (k + 1) + (k + 1) * u * v ^ k) * (u + v) := by
      rw [Nat.mul_add, Nat.add_mul (v ^ (k + 1)) ((k + 1) * u * v ^ k) u,
          Nat.add_mul (v ^ (k + 1)) ((k + 1) * u * v ^ k) v, ← hv1]
      have hterm : (k + 1) * u * v ^ k * v = (k + 1) * u * v ^ (k + 1) := by
        rw [Nat.mul_assoc ((k + 1) * u), ← hv0]
      rw [hterm]
      have hcomb : v ^ (k + 1) * u + (k + 1) * u * v ^ (k + 1) = (k + 2) * u * v ^ (k + 1) := by
        rw [Nat.mul_comm (v ^ (k + 1)) u]
        have hku : (k + 2) * u = u + (k + 1) * u := by
          rw [Nat.succ_mul (k + 1) u, Nat.add_comm]
        rw [hku]
        exact (Nat.add_mul u ((k + 1) * u) (v ^ (k + 1))).symm
      omega
    rw [h2]
    exact Nat.le_trans hexp h1

/-- Pure-Nat two-term weighted AM-GM step (subtraction-free!):
    for all n, A, B : Nat, (n + 1)^(n + 1) * A * B^n <= (A + n * B)^(n + 1). -/
theorem nat_amgm_step :
    ∀ (n A B : Nat), (n + 1) ^ (n + 1) * A * B ^ n ≤ (A + n * B) ^ (n + 1)
  | 0, A, _ => by
    simp
  | n + 1, A, B => by
    by_cases hBA : B ≤ A
    · -- Case 1: B <= A, write A = B + d, apply Bernoulli with v = (n+2)*B, u = d, k = n+1
      let d := A - B
      have hA : A = B + d := by omega
      have hbern := nat_bernoulli d ((n + 2) * B) (n + 1)
      have hsum : d + (n + 2) * B = A + (n + 1) * B := by
        have h1 : (n + 2) * B = B + (n + 1) * B := by
          rw [Nat.succ_mul, Nat.add_comm]
        rw [h1, ← Nat.add_assoc, Nat.add_comm d B, ← hA]
      rw [hsum] at hbern
      -- Factor LHS of hbern: ((n+2)*B)^(n+2) + (n+2)*d*((n+2)*B)^(n+1) = (n+2)^(n+2) * (B + d) * B^(n+1)
      have hlhs :
          (n + 2) ^ (n + 2) * A * B ^ (n + 1)
            = ((n + 2) * B) ^ (n + 2) + (n + 2) * d * ((n + 2) * B) ^ (n + 1) := by
        rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_succ (n + 2) (n + 1), Nat.pow_succ B (n + 1), hA]
        -- ((n+2)^(n+1)*(n+2))*(B+d)*B^(n+1) = (n+2)^(n+1)*(n+2)*(B^(n+1)*B) + (n+2)*d*((n+2)^(n+1)*B^(n+1))
        have t1 : (n + 2) ^ (n + 1) * (n + 2) * (B + d) * B ^ (n + 1)
            = (n + 2) ^ (n + 1) * (n + 2) * B * B ^ (n + 1)
              + (n + 2) ^ (n + 1) * (n + 2) * d * B ^ (n + 1) := by
          rw [Nat.mul_add, Nat.add_mul]
        rw [t1]
        congr 1
        · rw [Nat.mul_assoc ((n + 2) ^ (n + 1) * (n + 2)), Nat.mul_comm B (B ^ (n + 1))]
        · rw [Nat.mul_assoc ((n + 2) ^ (n + 1)), Nat.mul_comm ((n + 2) ^ (n + 1)) ((n + 2) * d)]
          rw [Nat.mul_assoc ((n + 2) * d)]
      rw [hlhs]
      exact hbern
    · -- Case 2: A < B, so X := A + n*B <= (n+1)*B =: V; write V = X + d and use IH!
      let X := A + n * B
      let V := (n + 1) * B
      have hXV : X ≤ V := by
        have : A ≤ B := Nat.le_of_lt (Nat.lt_of_not_ge hBA)
        have : A + n * B ≤ B + n * B := Nat.add_le_add_right this (n * B)
        have hV : B + n * B = (n + 1) * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega
      let d := V - X
      have hVeq : V = X + d := by omega
      have hbern := nat_bernoulli d ((n + 2) * X) (n + 1)
      have hsum : d + (n + 2) * X = (n + 1) * (A + (n + 1) * B) := by
        have h1 : d + (n + 2) * X = (n + 1) * X + V := by
          have h2 : (n + 2) * X = (n + 1) * X + X := Nat.succ_mul (n + 1) X
          rw [h2, Nat.add_comm d, Nat.add_assoc, ← hVeq]
        rw [h1]
        show (n + 1) * (A + n * B) + (n + 1) * B = (n + 1) * (A + (n + 1) * B)
        rw [← Nat.mul_add, Nat.add_assoc, ← Nat.succ_mul]
      rw [hsum] at hbern
      rw [Nat.mul_pow (n + 1)] at hbern
      -- Factor LHS of hbern as (n+2)^(n+2) * V * X^(n+1)
      have hlhs :
          (n + 2) ^ (n + 2) * V * X ^ (n + 1)
            = ((n + 2) * X) ^ (n + 2) + (n + 2) * d * ((n + 2) * X) ^ (n + 1) := by
        rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_succ (n + 2) (n + 1), Nat.pow_succ X (n + 1), hVeq]
        have t1 : (n + 2) ^ (n + 1) * (n + 2) * (X + d) * X ^ (n + 1)
            = (n + 2) ^ (n + 1) * (n + 2) * X * X ^ (n + 1)
              + (n + 2) ^ (n + 1) * (n + 2) * d * X ^ (n + 1) := by
          rw [Nat.mul_add, Nat.add_mul]
        rw [t1]
        congr 1
        · rw [Nat.mul_assoc ((n + 2) ^ (n + 1) * (n + 2)), Nat.mul_comm X (X ^ (n + 1))]
        · rw [Nat.mul_assoc ((n + 2) ^ (n + 1)), Nat.mul_comm ((n + 2) ^ (n + 1)) ((n + 2) * d)]
          rw [Nat.mul_assoc ((n + 2) * d)]
      rw [← hlhs] at hbern
      -- Combine with IH: (n+1)^(n+1) * A * B^n <= X^(n+1)
      have ih := nat_amgm_step n A B
      have hmul :
          (n + 2) ^ (n + 2) * V * ((n + 1) ^ (n + 1) * A * B ^ n)
            ≤ (n + 2) ^ (n + 2) * V * X ^ (n + 1) :=
        Nat.mul_le_mul_left ((n + 2) ^ (n + 2) * V) ih
      have htrans := Nat.le_trans hmul hbern
      -- Rewrite LHS as (n+1)^(n+2) * ((n+2)^(n+2) * A * B^(n+1))
      have hrew :
          (n + 2) ^ (n + 2) * V * ((n + 1) ^ (n + 1) * A * B ^ n)
            = (n + 1) ^ (n + 2) * ((n + 2) ^ (n + 2) * A * B ^ (n + 1)) := by
        show (n + 2) ^ (n + 2) * ((n + 1) * B) * ((n + 1) ^ (n + 1) * A * B ^ n)
             = (n + 1) ^ (n + 2) * ((n + 2) ^ (n + 2) * A * B ^ (n + 1))
        rw [Nat.pow_succ (n + 1) (n + 1), Nat.pow_succ B n]
        ac_rfl
      rw [hrew] at htrans
      have hpos : 0 < (n + 1) ^ (n + 2) := Nat.pow_pos (Nat.succ_pos n)
      exact Nat.le_of_mul_le_mul_left htrans hpos

/-! ## Section 2: Unweighted & Weighted Pure-Nat AM-GM -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Unweighted pure-Nat AM-GM: n^n * prod xs <= (sum xs)^n. -/
theorem nat_list_amgm :
    ∀ xs : List Nat, xs.length ^ xs.length * listProd xs ≤ listSum xs ^ xs.length
  | [] => by simp [listSum, listProd]
  | x :: xs => by
    have ih := nat_list_amgm xs
    let n := xs.length
    let S := listSum xs
    let P := listProd xs
    cases hxs : xs with
    | nil =>
      simp [listSum, listProd]
    | cons y ys =>
      have hn_pos : 0 < n := by simp [n, hxs]
      -- Substitute A = n * x, B = S into nat_amgm_step n (n*x) S:
      have hstep2 := nat_amgm_step n (n * x) S
      -- hstep2: (n+1)^(n+1) * (n*x) * S^n <= (n*x + n*S)^(n+1) = n^(n+1) * (x + S)^(n+1)!
      have hfac : n * x + n * S = n * (x + S) := (Nat.mul_add n x S).symm
      rw [hfac, Nat.mul_pow] at hstep2
      have hmul_n :
          (n + 1) ^ (n + 1) * (n * x) * (n ^ n * P)
            ≤ (n + 1) ^ (n + 1) * (n * x) * S ^ n :=
        Nat.mul_le_mul_left ((n + 1) ^ (n + 1) * (n * x)) ih
      have htr := Nat.le_trans hmul_n hstep2
      -- LHS = n^(n+1) * ((n+1)^(n+1) * (x * P))
      have hlhs :
          (n + 1) ^ (n + 1) * (n * x) * (n ^ n * P)
            = n ^ (n + 1) * ((n + 1) ^ (n + 1) * (x * P)) := by
        rw [Nat.pow_succ n n]
        ac_rfl
      rw [hlhs] at htr
      have hnpos : 0 < n ^ (n + 1) := Nat.pow_pos hn_pos
      have hres := Nat.le_of_mul_le_mul_left htr hnpos
      simpa [n, S, P, hxs, listSum, listProd] using hres

/-- Weighted list operations on (weight, value) pairs. -/
def weightTotal : List (Nat × Nat) → Nat
  | [] => 0
  | (w, _) :: ps => w + weightTotal ps

def weightedSum : List (Nat × Nat) → Nat
  | [] => 0
  | (w, v) :: ps => w * v + weightedSum ps

def weightedProd : List (Nat × Nat) → Nat
  | [] => 1
  | (w, v) :: ps => v ^ w * weightedProd ps

def expandWeighted : List (Nat × Nat) → List Nat
  | [] => []
  | (w, v) :: ps => List.replicate w v ++ expandWeighted ps

theorem listSum_append (xs ys : List Nat) : listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons a t ih => simp [listSum, ih, Nat.add_assoc]

theorem listProd_append (xs ys : List Nat) : listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons a t ih => simp [listProd, ih, Nat.mul_assoc]

theorem listSum_replicate (w v : Nat) : listSum (List.replicate w v) = w * v := by
  induction w with
  | zero => simp [listSum]
  | succ k ih =>
    simp [List.replicate, listSum, ih, Nat.succ_mul, Nat.add_comm]

theorem listProd_replicate (w v : Nat) : listProd (List.replicate w v) = v ^ w := by
  induction w with
  | zero => simp [listProd]
  | succ k ih =>
    simp [List.replicate, listProd, ih, Nat.pow_succ, Nat.mul_comm]

theorem expand_length (ps : List (Nat × Nat)) : (expandWeighted ps).length = weightTotal ps := by
  induction ps with
  | nil => simp [expandWeighted, weightTotal]
  | cons p t ih =>
    cases p with
    | mk w v => simp [expandWeighted, weightTotal, ih]

theorem expand_sum (ps : List (Nat × Nat)) : listSum (expandWeighted ps) = weightedSum ps := by
  induction ps with
  | nil => simp [expandWeighted, weightedSum, listSum]
  | cons p t ih =>
    cases p with
    | mk w v => simp [expandWeighted, weightedSum, listSum_append, listSum_replicate, ih]

theorem expand_prod (ps : List (Nat × Nat)) : listProd (expandWeighted ps) = weightedProd ps := by
  induction ps with
  | nil => simp [expandWeighted, weightedProd, listProd]
  | cons p t ih =>
    cases p with
    | mk w v => simp [expandWeighted, weightedProd, listProd_append, listProd_replicate, ih]

/-- Pure-Nat Weighted AM-GM: W^W * prod v_i^{w_i} <= (sum w_i v_i)^W. -/
theorem nat_weighted_amgm (ps : List (Nat × Nat)) :
    weightTotal ps ^ weightTotal ps * weightedProd ps ≤ weightedSum ps ^ weightTotal ps := by
  have h := nat_list_amgm (expandWeighted ps)
  rw [expand_length, expand_sum, expand_prod] at h
  exact h

/-! ## Section 3: Finite Graph-Collision Upper & Lower Product Bounds -/

def sumSq : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSq xs

def selfPowProd : List Nat → Nat
  | [] => 1
  | x :: xs => x ^ x * selfPowProd xs

theorem up_weightTotal (ns : List Nat) :
    weightTotal (ns.map (fun x => (x, x))) = listSum ns := by
  induction ns with
  | nil => rfl
  | cons x xs ih => simp [weightTotal, listSum, ih]

theorem up_weightedSum (ns : List Nat) :
    weightedSum (ns.map (fun x => (x, x))) = sumSq ns := by
  induction ns with
  | nil => rfl
  | cons x xs ih => simp [weightedSum, sumSq, ih]

theorem up_weightedProd (ns : List Nat) :
    weightedProd (ns.map (fun x => (x, x))) = selfPowProd ns := by
  induction ns with
  | nil => rfl
  | cons x xs ih => simp [weightedProd, selfPowProd, ih]

/-- G5 Upper Graph-Collision Product Bound:
    From sum ns = N^k (N > 0), D <= k, and collision bound sumSq ns <= C * N^(2*k - D),
    proves prod n_a^{n_a} <= (C * N^(k - D))^(N^k) purely in Nat. -/
theorem g5_graph_upper_prod
    (ns : List Nat) (N k D C : Nat)
    (hN : 0 < N) (hDk : D ≤ k)
    (hsum : listSum ns = N ^ k)
    (hcoll : sumSq ns ≤ C * N ^ (2 * k - D)) :
    selfPowProd ns ≤ (C * N ^ (k - D)) ^ (N ^ k) := by
  have ham := nat_weighted_amgm (ns.map (fun x => (x, x)))
  rw [up_weightTotal, up_weightedSum, up_weightedProd, hsum] at ham
  have hpow : sumSq ns ^ (N ^ k) ≤ (C * N ^ (2 * k - D)) ^ (N ^ k) :=
    Nat.pow_le_pow_left hcoll (N ^ k)
  have htr := Nat.le_trans ham hpow
  have hexp : 2 * k - D = k + (k - D) := by omega
  have hsplit : C * N ^ (2 * k - D) = N ^ k * (C * N ^ (k - D)) := by
    rw [hexp, Nat.pow_add]
    ac_rfl
  rw [hsplit, Nat.mul_pow] at htr
  have hpos : 0 < (N ^ k) ^ (N ^ k) := Nat.pow_pos (Nat.pow_pos hN)
  exact Nat.le_of_mul_le_mul_left htr hpos

theorem dvd_listProd_of_mem :
    ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ∣ listProd xs
  | [], _, h => nomatch h
  | y :: ys, _, List.Mem.head _ => ⟨listProd ys, rfl⟩
  | y :: ys, x, List.Mem.tail _ h => by
    have ⟨q, hq⟩ := dvd_listProd_of_mem h
    exact ⟨y * q, by simp [listProd, hq]; ac_rfl⟩

theorem listProd_pos_of_pos :
    ∀ {xs : List Nat}, (∀ x ∈ xs, 0 < x) → 0 < listProd xs
  | [], _ => Nat.zero_lt_one
  | x :: xs, h => by
    have hx : 0 < x := h x (List.Mem.head _)
    have hxs : 0 < listProd xs := listProd_pos_of_pos (fun y hy => h y (List.Mem.tail _ hy))
    exact Nat.mul_pos hx hxs

theorem lo_weightTotal (ns : List Nat) (P : Nat) :
    weightTotal (ns.map (fun x => (x, P / x))) = listSum ns := by
  induction ns with
  | nil => rfl
  | cons x xs ih => simp [weightTotal, listSum, ih]

theorem lo_weightedSum (ns : List Nat) (P : Nat) (hdvd : ∀ x ∈ ns, x ∣ P) :
    weightedSum (ns.map (fun x => (x, P / x))) = ns.length * P := by
  induction ns with
  | nil => simp [weightedSum]
  | cons x xs ih =>
    have hx : x ∣ P := hdvd x (List.Mem.head _)
    have hxs := ih (fun y hy => hdvd y (List.Mem.tail _ hy))
    simp only [List.map_cons, weightedSum, List.length_cons, hxs]
    rw [Nat.mul_div_cancel' hx, Nat.succ_mul, Nat.add_comm]

theorem lo_weightedProd_mul_selfPow (ns : List Nat) (P : Nat) (hdvd : ∀ x ∈ ns, x ∣ P) :
    weightedProd (ns.map (fun x => (x, P / x))) * selfPowProd ns = P ^ listSum ns := by
  induction ns with
  | nil => simp [weightedProd, selfPowProd, listSum]
  | cons x xs ih =>
    have hx : x ∣ P := hdvd x (List.Mem.head _)
    have hxs := ih (fun y hy => hdvd y (List.Mem.tail _ hy))
    simp only [List.map_cons, weightedProd, selfPowProd, listSum]
    rw [Nat.pow_add]
    have hrearr :
        (P / x) ^ x * weightedProd (xs.map (fun y => (y, P / y))) * (x ^ x * selfPowProd xs)
          = ((P / x) ^ x * x ^ x) * (weightedProd (xs.map (fun y => (y, P / y))) * selfPowProd xs) := by
      ac_rfl
    rw [hrearr, hxs, ← Nat.mul_pow, Nat.div_mul_cancel hx]

/-- G5 Lower Graph-Collision Product Bound (pure Nat, zero QNN!):
    From (∀ x ∈ ns, 0 < x), sum ns = N^k, ns.length <= N^D, D <= k, N > 0,
    proves N^((k - D) * N^k) <= prod n_a^{n_a} purely in Nat. -/
theorem g5_graph_lower_prod
    (ns : List Nat) (N k D : Nat)
    (hN : 0 < N) (hDk : D ≤ k)
    (hpos : ∀ x ∈ ns, 0 < x)
    (hsum : listSum ns = N ^ k)
    (hlen : ns.length ≤ N ^ D) :
    N ^ ((k - D) * N ^ k) ≤ selfPowProd ns := by
  let P := listProd ns
  have hPpos : 0 < P := listProd_pos_of_pos hpos
  have hdvd : ∀ x ∈ ns, x ∣ P := fun x hx => dvd_listProd_of_mem hx
  have ham := nat_weighted_amgm (ns.map (fun x => (x, P / x)))
  rw [lo_weightTotal, lo_weightedSum ns P hdvd, hsum] at ham
  -- Multiply both sides by selfPowProd ns:
  have hmul := Nat.mul_le_mul_right (selfPowProd ns) ham
  rw [Nat.mul_assoc, lo_weightedProd_mul_selfPow ns P hdvd, hsum] at hmul
  rw [Nat.mul_pow] at hmul
  -- Rewrite RHS to P^(N^k) * (ns.length^(N^k) * selfPowProd ns) and LHS to P^(N^k) * (N^k)^(N^k)
  have hrewL : (N ^ k) ^ (N ^ k) * P ^ (N ^ k) = P ^ (N ^ k) * (N ^ k) ^ (N ^ k) := Nat.mul_comm _ _
  have hrewR : ns.length ^ (N ^ k) * P ^ (N ^ k) * selfPowProd ns
      = P ^ (N ^ k) * (ns.length ^ (N ^ k) * selfPowProd ns) := by ac_rfl
  rw [hrewL, hrewR] at hmul
  have hstep := Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hPpos)
  -- Use ns.length <= N^D:
  have hlenPow : ns.length ^ (N ^ k) ≤ (N ^ D) ^ (N ^ k) := Nat.pow_le_pow_left hlen (N ^ k)
  have hstep2 := Nat.le_trans hstep (Nat.mul_le_mul_right (selfPowProd ns) hlenPow)
  -- Factor (N^k)^(N^k) = (N^D)^(N^k) * N^((k - D) * N^k)
  have hk_split : k = D + (k - D) := by omega
  have hfac : (N ^ k) ^ (N ^ k) = (N ^ D) ^ (N ^ k) * N ^ ((k - D) * N ^ k) := by
    rw [Nat.pow_mul N (k - D) (N ^ k), ← Nat.mul_pow, ← Nat.pow_add, ← hk_split]
  rw [hfac] at hstep2
  exact Nat.le_of_mul_le_mul_left hstep2 (Nat.pow_pos (Nat.pow_pos hN))

/-! ## Section 4: Constructive Refutation Step (Connects to Paper 05 `DecisionW11.limLe_sums_iff`) -/

/-- If the line profile violates a homogeneous linear inequality (sumD_Q + 1 <= sumD_P)
    and N = 2^m > C^p (with W = N^k > 0), then the upper RHS bound is strictly below the lower LHS bound,
    constructively refuting the inequality in `DecisionW11.limLe_sums_iff`. -/
theorem g5_graph_refutes_limLe_counts
    (N C W p sumD_P sumD_Q totalK : Nat)
    (hN : 0 < N) (hW : 0 < W)
    (hcap : C ^ p < N)
    (hviol : sumD_Q + 1 ≤ sumD_P)
    (hbound : sumD_P ≤ totalK) :
    C ^ (W * p) * N ^ (W * (totalK - sumD_P)) < N ^ (W * (totalK - sumD_Q)) := by
  have hgap : totalK - sumD_Q = (totalK - sumD_P) + (sumD_P - sumD_Q) := by omega
  have hdiff_ge : 1 ≤ sumD_P - sumD_Q := by omega
  have hpowC : (C ^ p) ^ W < N ^ W := Nat.pow_lt_pow_left hcap (Nat.ne_of_gt hW)
  have hCeq : C ^ (W * p) = (C ^ p) ^ W := by rw [Nat.mul_comm, Nat.pow_mul]
  have hN_ge : N ^ W ≤ N ^ (W * (sumD_P - sumD_Q)) := by
    have hexp : W ≤ W * (sumD_P - sumD_Q) := by
      simpa [Nat.mul_one] using Nat.mul_le_mul_left W hdiff_ge
    exact Nat.pow_le_pow_right hN hexp
  have hlt1 : C ^ (W * p) < N ^ (W * (sumD_P - sumD_Q)) := by
    rw [hCeq]
    exact Nat.lt_of_lt_of_le hpowC hN_ge
  have hpos_rem : 0 < N ^ (W * (totalK - sumD_P)) := Nat.pow_pos hN
  have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 hpos_rem
  have hcombine :
      N ^ (W * (sumD_P - sumD_Q)) * N ^ (W * (totalK - sumD_P))
        = N ^ (W * (totalK - sumD_Q)) := by
    rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_comm (sumD_P - sumD_Q), ← hgap]
  rw [hcombine] at hlt2
  exact hlt2

#print axioms nat_bernoulli
#print axioms nat_amgm_step
#print axioms nat_list_amgm
#print axioms nat_weighted_amgm
#print axioms g5_graph_upper_prod
#print axioms g5_graph_lower_prod
#print axioms g5_graph_refutes_limLe_counts


#print axioms listSum_append
#print axioms listProd_append
#print axioms listSum_replicate
#print axioms listProd_replicate
#print axioms expand_length
#print axioms expand_sum
#print axioms expand_prod
#print axioms up_weightTotal
#print axioms up_weightedSum
#print axioms up_weightedProd
#print axioms dvd_listProd_of_mem
#print axioms listProd_pos_of_pos
#print axioms lo_weightTotal
#print axioms lo_weightedSum
#print axioms lo_weightedProd_mul_selfPow

end G5GraphAMGMInitOnly
