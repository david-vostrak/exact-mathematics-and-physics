-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  SignedInterlacing/BipartiteClifford.lean

  UNIVERSAL BIPARTITE-CLIFFORD SIGNED INTERLACING & CARTESIAN PRODUCT LIFT:
    - Master Theorem 4 (`bipartite_rayleigh_interlacing`):
      For ANY bipartite graph `(adj, side)` with symmetric signed adjacency `mat`
      satisfying `||mat * y||_2^2 >= c * ||y||_2^2` (NO `mat^2 = c I` needed,
      NO eigendecomposition needed!), every subset `S` with `|S| > N - |V_+ |`
      contains a vertex `u in S` with `deg_S(u)^2 >= c` (pure `Nat` theorem!).
    - Master Theorem 5 (`BipartiteSignedGraph.prod` & `BipartiteSignedGraph.pow`):
      Constructive Bipartite-Clifford Cartesian product `A_1 ⊗ I + P_1 ⊗ A_2`
      proving additive energy composition `c_1 + c_2` via skew-symmetric
      cross-term cancellation over ANY `OrdDom R`!
    - Universal Power Theorem (`bipartite_clifford_power_interlacing`):
      For ANY balanced bipartite signed graph `(G, c)` and ALL `n >= 1`,
      every `S subseteq V(G^{square n})` with `|S| > |V(G)|^n / 2` satisfies
        `exists u in S, deg_{G^{square n}[S]}(u)^2 >= c * n`!
-/
import SignedInterlacing.UniversalInterlacing

namespace SignedInterlacing

open OrdDom

/-- A finite bipartite graph equipped with a symmetric `{-1, 0, +1}` signed adjacency
    matrix whose squared-norm operator lower bound is `c : Nat` over every `OrdDom R`. -/
structure BipartiteSignedGraph where
  N : Nat
  adj : Fin N → Fin N → Bool
  side : Fin N → Bool
  mat : Fin N → Fin N → Int
  c : Nat
  adj_sym : ∀ u w, adj u w = adj w u
  bipartite : ∀ u w, adj u w = true → side u ≠ side w
  mat_sym : ∀ u w, mat u w = mat w u
  mat_supp : ∀ u w, adj u w = false → mat u w = 0
  mat_bound : ∀ u w, -1 ≤ mat u w ∧ mat u w ≤ 1
  energy : ∀ (R : Type) [OrdDom R] (y : Fin N → R),
    le (mul (ofNat c) (sumSq N y))
       (sumSq N (matVec (fun u w => ofInt (mat u w)) y))

namespace BipartiteSignedGraph

/-- Helper: if `mat^2 = c * I` identically over `Int`, then `energy` holds with equality
    over EVERY `OrdDom R`! -/
theorem energy_of_sq_eq_scalar
    {N c : Nat} (mat : Fin N → Fin N → Int)
    (hSym : ∀ u w, mat u w = mat w u)
    (hSq : ∀ u w : Fin N,
      sumFin (R := Int) N (fun t => mat u t * mat t w) = if u = w then (c : Int) else 0)
    (R : Type) [OrdDom R] (y : Fin N → R) :
    le (mul (ofNat c) (sumSq N y))
       (sumSq N (matVec (fun u w => ofInt (mat u w)) y)) := by
  have hsqR : ∀ u w : Fin N,
      sumFin (R := R) N (fun t => mul (ofInt (mat u t)) (ofInt (mat t w))) =
      if u = w then ofNat c else zero := by
    intro u w
    have hmap : ∀ (m : Nat) (f : Fin m → Int),
        sumFin (R := R) m (fun i => ofInt (f i)) = ofInt (sumFin (R := Int) m f) := by
      intro m f
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [sumFin]
        rw [ih (fun i => f i.castSucc)]
        exact (ofInt_add _ _).symm
    calc
      sumFin (R := R) N (fun t => mul (ofInt (mat u t)) (ofInt (mat t w)))
        = sumFin (R := R) N (fun t => ofInt (mat u t * mat t w)) := by
          apply sumFin_congr; intro t; exact (ofInt_mul _ _).symm
      _ = ofInt (sumFin (R := Int) N (fun t => mat u t * mat t w)) := hmap N _
      _ = ofInt (if u = w then (c : Int) else 0) := by rw [hSq u w]
      _ = if u = w then ofNat c else zero := by
          by_cases h : u = w <;> simp [h, ofInt_ofNat, ofInt_zero]
  have heq : sumSq N (matVec (fun u w => ofInt (mat u w)) y) = mul (ofNat c) (sumSq N y) := by
    unfold sumSq dotFin matVec
    calc
      sumFin N (fun t =>
          mul (sumFin N (fun u => mul (ofInt (mat t u)) (y u)))
              (sumFin N (fun w => mul (ofInt (mat t w)) (y w))))
        = sumFin N (fun t => sumFin N (fun u => sumFin N (fun w =>
            mul (mul (ofInt (mat t u)) (y u)) (mul (ofInt (mat t w)) (y w))))) := by
          apply sumFin_congr; intro t
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro u
          rw [← sumFin_mul_left]
      _ = sumFin N (fun u => sumFin N (fun w =>
            mul (mul (y u) (y w))
                (sumFin N (fun t => mul (ofInt (mat u t)) (ofInt (mat t w)))))) := by
          rw [sumFin_comm]
          apply sumFin_congr; intro u
          rw [sumFin_comm]
          apply sumFin_congr; intro w
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro t
          rw [hSym t u]
          rw [mul_assoc (ofInt (mat u t)) (y u) _, ← mul_assoc (y u) (ofInt (mat t w)) (y w),
              mul_comm (y u) (ofInt (mat t w)), mul_assoc (ofInt (mat t w)) (y u) (y w),
              ← mul_assoc (ofInt (mat u t)) (ofInt (mat t w)) _,
              mul_comm (mul (ofInt (mat u t)) (ofInt (mat t w))) (mul (y u) (y w))]
      _ = sumFin N (fun u => sumFin N (fun w =>
            mul (mul (y u) (y w)) (if u = w then ofNat c else zero))) := by
          apply sumFin_congr; intro u; apply sumFin_congr; intro w; rw [hsqR u w]
      _ = sumFin N (fun u => mul (ofNat c) (mul (y u) (y u))) := by
          apply sumFin_congr; intro u
          have hcongr : sumFin N (fun w => mul (mul (y u) (y w)) (if u = w then ofNat c else zero)) =
              sumFin N (fun w => if u = w then mul (ofNat c) (mul (y u) (y u)) else zero) := by
            apply sumFin_congr; intro w
            by_cases h : u = w
            · subst h; simp [mul_comm]
            · simp [h, mul_zero]
          rw [hcongr, sumFin_single_left]
      _ = mul (ofNat c) (sumFin N (fun u => mul (y u) (y u))) := sumFin_mul_left N _ _
  rw [heq]
  exact le_refl _

/-- Helper: `mat u w = 0` whenever `side u = side w` (bipartiteness of `mat`). -/
theorem mat_eq_zero_of_same_side (G : BipartiteSignedGraph) {u w : Fin G.N}
    (h : G.side u = G.side w) : G.mat u w = 0 := by
  apply G.mat_supp u w
  cases hadj : G.adj u w
  · rfl
  · exact absurd h (G.bipartite u w hadj)

/-- MASTER THEOREM 4 (Universal Bipartite Rayleigh Signed Interlacing, pure `Nat` conclusion):
    For ANY `BipartiteSignedGraph` `G` and ANY vertex subset `S` with
    `|S| > G.N - |V_+|`, there exists `u in S` such that `deg_S(u)^2 >= G.c`.
    Works uniformly for ALL `G.c : Nat` (square or non-square), ZERO reals, ZERO choice! -/
theorem bipartite_rayleigh_interlacing (G : BipartiteSignedGraph) (S : Fin G.N → Bool)
    (hCard : G.N < cardBool G.N S + cardBool G.N G.side) :
    ∃ u : Fin G.N, S u = true ∧ G.c ≤ degIn G.N G.adj S u * degIn G.N G.adj S u := by
  by_cases hc0 : G.c = 0
  · rw [hc0]
    have hSpos : 0 < cardBool G.N S := by
      have := cardBool_le G.N G.side
      omega
    rcases exists_true_of_cardBool_pos hSpos with ⟨u, hu⟩
    exact ⟨u, hu, Nat.zero_le _⟩
  have hcpos : 0 < G.c := Nat.pos_of_ne_zero hc0
  apply with_ordDom_sqrt G.c
  intro R instR lam hlam_nn hlam_sq hlam_pos_fn
  have hlam_pos : lt (zero : R) lam := hlam_pos_fn hcpos
  let A : Fin G.N → Fin G.N → R := fun u w => ofInt (G.mat u w)
  let K : Nat := cardBool G.N G.side
  let E : Fin G.N → Fin K → R := fun v j =>
    add (if v = enumTrue G.N G.side j then lam else zero) (A v (enumTrue G.N G.side j))
  let extVec : (Fin K → R) → Fin G.N → R := fun x v =>
    sumFin K (fun j => if v = enumTrue G.N G.side j then x j else zero)
  have hy_false : ∀ (x : Fin K → R) (v : Fin G.N), G.side v = false → extVec x v = zero := by
    intro x v hv
    calc
      extVec x v = sumFin K (fun _ => (zero : R)) := by
        apply sumFin_congr; intro j
        have hne : v ≠ enumTrue G.N G.side j := by
          intro heq
          have hp := enumTrue_prop G.N G.side j
          rw [← heq, hv] at hp
          exact Bool.false_ne_true hp
        simp [hne]
      _ = zero := sumFin_zero K
  have hy_enum : ∀ (x : Fin K → R) (j : Fin K), extVec x (enumTrue G.N G.side j) = x j := by
    intro x j
    calc
      extVec x (enumTrue G.N G.side j) = sumFin K (fun j' => if j' = j then x j else zero) := by
        apply sumFin_congr; intro j'
        by_cases h : j' = j
        · subst h; simp
        · have hne : enumTrue G.N G.side j ≠ enumTrue G.N G.side j' :=
            fun heq => h (enumTrue_inj G.N G.side heq).symm
          simp [h, hne]
      _ = x j := sumFin_single K j (x j)
  have hEx_true : ∀ (x : Fin K → R) (v : Fin G.N),
      G.side v = true → matVec E x v = mul lam (extVec x v) := by
    intro x v hv
    unfold matVec E extVec
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro j
    have hsame : G.side v = G.side (enumTrue G.N G.side j) := by
      rw [hv, enumTrue_prop G.N G.side j]
    have hA0 : A v (enumTrue G.N G.side j) = zero := by
      dsimp only [A]; rw [G.mat_eq_zero_of_same_side hsame]; rfl
    rw [hA0, add_zero]
    by_cases h : v = enumTrue G.N G.side j <;> simp [h, zero_mul, mul_zero]
  have hEx_false : ∀ (x : Fin K → R) (v : Fin G.N),
      G.side v = false → matVec E x v = matVec A (extVec x) v := by
    intro x v hv
    unfold matVec E
    have h1 : sumFin K (fun j => mul (add (if v = enumTrue G.N G.side j then lam else zero)
                (A v (enumTrue G.N G.side j))) (x j)) =
        sumFin K (fun j => mul (A v (enumTrue G.N G.side j)) (extVec x (enumTrue G.N G.side j))) := by
      apply sumFin_congr; intro j
      have hne : v ≠ enumTrue G.N G.side j := by
        intro heq
        have hp := enumTrue_prop G.N G.side j
        rw [← heq, hv] at hp
        exact Bool.false_ne_true hp
      rw [hy_enum x j]
      simp [hne, zero_add]
    rw [h1, sumFin_enumTrue G.N G.side (fun u => mul (A v u) (extVec x u))]
    apply sumFin_congr; intro u
    cases hsu : G.side u
    · simp [hy_false x u hsu, mul_zero]
    · simp
  have hInj : ∀ x : Fin K → R, (∀ v, matVec E x v = zero) → (∀ j, x j = zero) := by
    intro x h0 j
    have h1 := h0 (enumTrue G.N G.side j)
    rw [hEx_true x _ (enumTrue_prop G.N G.side j), hy_enum x j] at h1
    rcases mul_eq_zero lam (x j) h1 with hlam0 | hxj0
    · exact absurd hlam0.symm hlam_pos.2
    · exact hxj0
  have hRayleigh : ∀ x : Fin K → R,
      le (mul lam (sumSq G.N (matVec E x))) (quadForm G.N A (matVec E x)) := by
    intro x
    let v : Fin G.N → R := matVec E x
    have hAy_true : ∀ u, G.side u = true → matVec A (extVec x) u = zero := by
      intro u hu
      unfold matVec
      calc
        sumFin G.N (fun w => mul (A u w) (extVec x w))
          = sumFin G.N (fun _ => (zero : R)) := by
            apply sumFin_congr; intro w
            cases hsw : G.side w
            · rw [hy_false x w hsw, mul_zero]
            · have hA0 : A u w = zero := by
                dsimp only [A]; rw [G.mat_eq_zero_of_same_side (by rw [hu, hsw])]; rfl
              rw [hA0, zero_mul]
        _ = zero := sumFin_zero G.N
    have hnormV : sumSq G.N v = add (mul (ofNat G.c) (sumSq G.N (extVec x))) (sumSq G.N (matVec A (extVec x))) := by
      unfold sumSq dotFin
      rw [sumFin_split_bool G.N G.side (fun u => mul (v u) (v u))]
      congr 1
      · rw [← sumFin_mul_left]
        apply sumFin_congr; intro u
        cases hsu : G.side u
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hy_false x u hsu, mul_zero, mul_zero]
        · simp only [↓reduceIte]
          change mul (matVec E x u) (matVec E x u) = mul (ofNat G.c) (mul (extVec x u) (extVec x u))
          rw [hEx_true x u hsu]
          rw [← hlam_sq, mul_assoc, ← mul_assoc (extVec x u) lam (extVec x u), mul_comm (extVec x u) lam,
              mul_assoc lam (extVec x u) (extVec x u), ← mul_assoc]
      · apply sumFin_congr; intro u
        cases hsu : G.side u
        · simp only [↓reduceIte]
          change mul (matVec E x u) (matVec E x u) = mul (matVec A (extVec x) u) (matVec A (extVec x) u)
          rw [hEx_false x u hsu]
        · simp only [Bool.true_eq_false, ↓reduceIte]
          rw [hAy_true u hsu, mul_zero]
    have hquadV : quadForm G.N A v =
        add (mul lam (sumSq G.N (matVec A (extVec x)))) (mul lam (sumSq G.N (matVec A (extVec x)))) := by
      unfold quadForm dotFin
      rw [sumFin_split_bool G.N G.side (fun u => mul (v u) (matVec A v u))]
      have hpart1 : sumFin G.N (fun u => if G.side u = true then mul (v u) (matVec A v u) else zero) =
          mul lam (sumSq G.N (matVec A (extVec x))) := by
        have hstep1 : sumFin G.N (fun u => if G.side u = true then mul (v u) (matVec A v u) else zero) =
            sumFin G.N (fun u => sumFin G.N (fun w =>
              if G.side u && !(G.side w) then
                mul lam (mul (extVec x u) (mul (A u w) (matVec A (extVec x) w)))
              else zero)) := by
          apply sumFin_congr; intro u
          cases hsu : G.side u
          · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
            exact (sumFin_zero G.N).symm
          · simp only [Bool.true_and, ↓reduceIte]
            change mul (matVec E x u) (sumFin G.N (fun w => mul (A u w) (matVec E x w))) = _
            rw [hEx_true x u hsu, ← sumFin_mul_left]
            apply sumFin_congr; intro w
            cases hsw : G.side w
            · simp only [Bool.not_false, ↓reduceIte]
              rw [hEx_false x w hsw, mul_assoc]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hA0 : A u w = zero := by
                dsimp only [A]; rw [G.mat_eq_zero_of_same_side (by rw [hsu, hsw])]; rfl
              rw [hA0, zero_mul, mul_zero]
        rw [hstep1, sumFin_comm]
        unfold sumSq dotFin
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro w
        cases hsw : G.side w
        · simp only [Bool.not_false, Bool.and_true]
          have hcongr : sumFin G.N (fun u =>
              if G.side u = true then mul lam (mul (extVec x u) (mul (A u w) (matVec A (extVec x) w))) else zero) =
              mul lam (mul (matVec A (extVec x) w) (sumFin G.N (fun u => mul (A w u) (extVec x u)))) := by
            rw [← sumFin_mul_left, ← sumFin_mul_left]
            apply sumFin_congr; intro u
            cases hsu : G.side u
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hy_false x u hsu, mul_zero, mul_zero, mul_zero]
            · simp only [↓reduceIte]
              have hsymA : A u w = A w u := by dsimp only [A]; rw [G.mat_sym]
              rw [hsymA]
              congr 1
              rw [mul_comm (extVec x u) _, mul_comm (A w u) (matVec A (extVec x) w), mul_assoc]
          rw [hcongr]; rfl
        · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [sumFin_zero G.N, hAy_true w hsw, mul_zero, mul_zero]
      have hpart2 : sumFin G.N (fun u => if G.side u = false then mul (v u) (matVec A v u) else zero) =
          mul lam (sumSq G.N (matVec A (extVec x))) := by
        unfold sumSq dotFin
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro u
        cases hsu : G.side u
        · simp only [↓reduceIte]
          change mul (matVec E x u) (sumFin G.N (fun w => mul (A u w) (matVec E x w))) =
            mul lam (mul (matVec A (extVec x) u) (matVec A (extVec x) u))
          rw [hEx_false x u hsu]
          have hAv : sumFin G.N (fun w => mul (A u w) (matVec E x w)) = mul lam (matVec A (extVec x) u) := by
            change sumFin G.N (fun w => mul (A u w) (matVec E x w)) =
              mul lam (sumFin G.N (fun w => mul (A u w) (extVec x w)))
            rw [← sumFin_mul_left]
            apply sumFin_congr; intro w
            cases hsw : G.side w
            · have hA0 : A u w = zero := by
                dsimp only [A]; rw [G.mat_eq_zero_of_same_side (by rw [hsu, hsw])]; rfl
              rw [hA0, zero_mul, zero_mul, mul_zero]
            · rw [hEx_true x w hsw, ← mul_assoc, mul_comm (A u w) lam, mul_assoc]
          rw [hAv, ← mul_assoc, mul_comm (matVec A (extVec x) u) lam, mul_assoc]
        · simp only [Bool.true_eq_false, ↓reduceIte]
          rw [hAy_true u hsu, mul_zero, mul_zero]
      rw [hpart1, hpart2]
    rw [hnormV, hquadV, left_distrib]
    exact add_le_add (mul_le_mul_of_nonneg_left (G.energy R (extVec x)) hlam_nn) (le_refl _)
  have hsuppA : ∀ u w, G.adj u w = false → A u w = zero := by
    intro u w h; dsimp only [A]; rw [G.mat_supp u w h]; rfl
  have hboundA : ∀ u w, le (abs (A u w)) (one : R) := by
    intro u w
    have ⟨h1, h2⟩ := G.mat_bound u w
    exact abs_ofInt_le_one h1 h2
  rcases universal_rayleigh_interlacing G.adj S A (one : R) lam E
      G.adj_sym zero_le_one hsuppA hboundA hRayleigh hInj hCard with ⟨u, hu, hle⟩
  rw [one_mul] at hle
  refine ⟨u, hu, ?_⟩
  have hsq : le (mul lam lam) (mul (ofNat (R := R) (degIn G.N G.adj S u))
                                   (ofNat (R := R) (degIn G.N G.adj S u))) :=
    le_trans _ _ _ (mul_le_mul_of_nonneg_left hle hlam_nn)
      (mul_le_mul_of_nonneg_right hle (ofNat_nonneg _))
  rw [hlam_sq, ← ofNat_mul] at hsq
  exact le_of_ofNat_le_ofNat hsq

/-! ### MASTER THEOREM 5: Constructive Bipartite-Clifford Cartesian Product Lift -/

private def divFin {N1 N2 : Nat} (u : Fin (N1 * N2)) : Fin N1 :=
  ⟨u.val / N2, nat_div_lt_of_lt_mul (Nat.mul_comm N1 N2 ▸ u.isLt)⟩

private def modFin {N1 N2 : Nat} (h2 : 0 < N2) (u : Fin (N1 * N2)) : Fin N2 :=
  ⟨u.val % N2, Nat.mod_lt u.val h2⟩

/-- Cartesian product adjacency on `Fin (N1 * N2)` encoded via quotient/remainder (`pairIdx`). -/
def prodAdj {N1 N2 : Nat} (adj1 : Fin N1 → Fin N1 → Bool) (adj2 : Fin N2 → Fin N2 → Bool)
    (u w : Fin (N1 * N2)) : Bool :=
  if h2 : 0 < N2 then
    (adj1 (divFin u) (divFin w) && (u.val % N2 == w.val % N2)) ||
    ((u.val / N2 == w.val / N2) && adj2 (modFin h2 u) (modFin h2 w))
  else false

/-- Bipartition parity on `G1 □ G2`: XOR of component parities. -/
def prodSide {N1 N2 : Nat} (side1 : Fin N1 → Bool) (side2 : Fin N2 → Bool)
    (u : Fin (N1 * N2)) : Bool :=
  if h2 : 0 < N2 then xor (side1 (divFin u)) (side2 (modFin h2 u))
  else false

/-- Bipartite-Clifford signed adjacency matrix: `A_1 ⊗ I + P_1 ⊗ A_2` where `P_1 = diag(+-1)`. -/
def prodMat {N1 N2 : Nat} (side1 : Fin N1 → Bool)
    (mat1 : Fin N1 → Fin N1 → Int) (mat2 : Fin N2 → Fin N2 → Int)
    (u w : Fin (N1 * N2)) : Int :=
  if h2 : 0 < N2 then
    (if u.val % N2 = w.val % N2 then mat1 (divFin u) (divFin w) else 0) +
    (if u.val / N2 = w.val / N2 then (if side1 (divFin u) then 1 else -1) * mat2 (modFin h2 u) (modFin h2 w) else 0)
  else 0

theorem pairIdx_div {N1 N2 : Nat} (i : Fin N1) (j : Fin N2) :
    (pairIdx i j).val / N2 = i.val := by
  have hj : j.val < N2 := j.isLt
  have hpos : 0 < N2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  change (i.val * N2 + j.val) / N2 = i.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add]

theorem pairIdx_mod {N1 N2 : Nat} (i : Fin N1) (j : Fin N2) :
    (pairIdx i j).val % N2 = j.val := by
  have hj : j.val < N2 := j.isLt
  change (i.val * N2 + j.val) % N2 = j.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem divFin_pairIdx {N1 N2 : Nat} (i : Fin N1) (j : Fin N2) :
    divFin (pairIdx i j) = i := Fin.ext (pairIdx_div i j)

theorem modFin_pairIdx {N1 N2 : Nat} (h2 : 0 < N2) (i : Fin N1) (j : Fin N2) :
    modFin h2 (pairIdx i j) = j := Fin.ext (pairIdx_mod i j)

theorem prodAdj_pairIdx {N1 N2 : Nat}
    (adj1 : Fin N1 → Fin N1 → Bool) (adj2 : Fin N2 → Fin N2 → Bool)
    (i1 j1 : Fin N1) (i2 j2 : Fin N2) :
    prodAdj adj1 adj2 (pairIdx i1 i2) (pairIdx j1 j2) =
    ((adj1 i1 j1 && (i2.val == j2.val)) || ((i1.val == j1.val) && adj2 i2 j2)) := by
  have hpos : 0 < N2 := Nat.lt_of_le_of_lt (Nat.zero_le _) i2.isLt
  unfold prodAdj
  simp only [hpos, ↓reduceDIte, divFin_pairIdx, modFin_pairIdx, pairIdx_div, pairIdx_mod]

theorem prodMat_pairIdx {N1 N2 : Nat} (side1 : Fin N1 → Bool)
    (mat1 : Fin N1 → Fin N1 → Int) (mat2 : Fin N2 → Fin N2 → Int)
    (i1 j1 : Fin N1) (i2 j2 : Fin N2) :
    prodMat side1 mat1 mat2 (pairIdx i1 i2) (pairIdx j1 j2) =
    (if i2 = j2 then mat1 i1 j1 else 0) +
    (if i1 = j1 then (if side1 i1 then 1 else -1) * mat2 i2 j2 else 0) := by
  have hpos : 0 < N2 := Nat.lt_of_le_of_lt (Nat.zero_le _) i2.isLt
  unfold prodMat
  simp only [hpos, ↓reduceDIte, divFin_pairIdx, modFin_pairIdx, pairIdx_div, pairIdx_mod]
  congr 1
  · by_cases h : i2 = j2
    · subst h; simp
    · have hne : i2.val ≠ j2.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  · by_cases h : i1 = j1
    · subst h; simp
    · have hne : i1.val ≠ j1.val := fun hv => h (Fin.ext hv)
      simp [h, hne]

/-- Constructive Bipartite-Clifford Cartesian product `G1 □ G2` with additive energy `c1 + c2`! -/
def prod (G1 G2 : BipartiteSignedGraph) : BipartiteSignedGraph where
  N := G1.N * G2.N
  adj := prodAdj G1.adj G2.adj
  side := prodSide G1.side G2.side
  mat := prodMat G1.side G1.mat G2.mat
  c := G1.c + G2.c
  adj_sym := fun u w => by
    unfold prodAdj
    split
    · rename_i h2
      rw [G1.adj_sym, G2.adj_sym, nat_beq_comm (u.val % G2.N), nat_beq_comm (u.val / G2.N)]
    · rfl
  bipartite := fun u w hadj => by
    unfold prodAdj at hadj
    unfold prodSide
    split at hadj
    · rename_i h2
      simp only [h2, ↓reduceDIte]
      cases h1 : G1.adj (divFin u) (divFin w) <;>
      cases h2e : (u.val % G2.N == w.val % G2.N) <;>
      simp [h1, h2e] at hadj
      · rcases hadj with ⟨hu1w1, hadj2⟩
        have h1eq : divFin u = divFin w := Fin.ext hu1w1
        have hne2 := G2.bipartite _ _ hadj2
        rw [h1eq]
        cases G1.side (divFin w) <;>
        cases hs2u : G2.side (modFin h2 u) <;>
        cases hs2w : G2.side (modFin h2 w) <;> simp_all
      · rcases hadj with ⟨hu1w1, hadj2⟩
        have h1eq : divFin u = divFin w := Fin.ext hu1w1
        have hne2 := G2.bipartite _ _ hadj2
        rw [h1eq]
        cases G1.side (divFin w) <;>
        cases hs2u : G2.side (modFin h2 u) <;>
        cases hs2w : G2.side (modFin h2 w) <;> simp_all
      · rcases hadj with ⟨hu1w1, hadj2⟩
        have h1eq : divFin u = divFin w := Fin.ext hu1w1
        have hne2 := G2.bipartite _ _ hadj2
        rw [h1eq]
        cases G1.side (divFin w) <;>
        cases hs2u : G2.side (modFin h2 u) <;>
        cases hs2w : G2.side (modFin h2 w) <;> simp_all
      · have h2eq : modFin h2 u = modFin h2 w := Fin.ext (beq_iff_eq.mp h2e)
        have hne1 := G1.bipartite _ _ h1
        rw [h2eq]
        cases G2.side (modFin h2 w) <;>
        cases hs1u : G1.side (divFin u) <;>
        cases hs1w : G1.side (divFin w) <;> simp_all
    · simp at hadj
  mat_sym := fun u w => by
    unfold prodMat
    split
    · rename_i h2
      congr 1
      · split <;> split
        · exact G1.mat_sym _ _
        · rename_i h1 h2'; exact absurd h1.symm h2'
        · rename_i h1 h2'; exact absurd h2'.symm h1
        · rfl
      · by_cases h : u.val / G2.N = w.val / G2.N
        · have hfin : divFin u = divFin w := Fin.ext h
          simp only [eq_true h, eq_true h.symm, ↓reduceIte]
          rw [hfin, G2.mat_sym]
        · have h' : w.val / G2.N ≠ u.val / G2.N := fun e => h e.symm
          simp only [eq_false h, eq_false h', ↓reduceIte]
    · rfl
  mat_supp := fun u w hadj => by
    unfold prodAdj at hadj
    unfold prodMat
    split at hadj
    · rename_i h2
      simp only [h2, ↓reduceDIte]
      have hboth : (G1.adj (divFin u) (divFin w) && (u.val % G2.N == w.val % G2.N)) = false ∧
                   ((u.val / G2.N == w.val / G2.N) && G2.adj (modFin h2 u) (modFin h2 w)) = false := by
        cases hA : (G1.adj (divFin u) (divFin w) && (u.val % G2.N == w.val % G2.N)) <;>
        cases hB : ((u.val / G2.N == w.val / G2.N) && G2.adj (modFin h2 u) (modFin h2 w)) <;>
        simp_all
      have ht1 : (if u.val % G2.N = w.val % G2.N then G1.mat (divFin u) (divFin w) else 0) = 0 := by
        by_cases h : u.val % G2.N = w.val % G2.N
        · have hb : (u.val % G2.N == w.val % G2.N) = true := beq_iff_eq.mpr h
          have ha1 : G1.adj (divFin u) (divFin w) = false := by
            have := hboth.1; rw [hb, Bool.and_true] at this; exact this
          simp [h, G1.mat_supp _ _ ha1]
        · simp [h]
      have ht2 : (if u.val / G2.N = w.val / G2.N then
          (if G1.side (divFin u) = true then 1 else -1) * G2.mat (modFin h2 u) (modFin h2 w) else 0) = 0 := by
        by_cases h : u.val / G2.N = w.val / G2.N
        · have hb : (u.val / G2.N == w.val / G2.N) = true := beq_iff_eq.mpr h
          have ha2 : G2.adj (modFin h2 u) (modFin h2 w) = false := by
            have := hboth.2; rw [hb, Bool.true_and] at this; exact this
          simp [h, G2.mat_supp _ _ ha2]
        · simp [h]
      rw [ht1, ht2]; rfl
    · rename_i h2; simp [h2]
  mat_bound := fun u w => by
    unfold prodMat
    split
    · rename_i h2
      by_cases h1 : u.val / G2.N = w.val / G2.N <;> by_cases hmod : u.val % G2.N = w.val % G2.N
      · have hfin1 : divFin u = divFin w := Fin.ext h1
        have hfin2 : modFin h2 u = modFin h2 w := Fin.ext hmod
        have hm1 : G1.mat (divFin u) (divFin w) = 0 :=
          G1.mat_eq_zero_of_same_side (congrArg G1.side hfin1)
        have hm2 : G2.mat (modFin h2 u) (modFin h2 w) = 0 :=
          G2.mat_eq_zero_of_same_side (congrArg G2.side hfin2)
        simp [h1, hmod, hm1, hm2]
      · simp only [hmod, ↓reduceIte, h1, Int.zero_add]
        have ⟨hb1, hb2⟩ := G2.mat_bound (modFin h2 u) (modFin h2 w)
        cases G1.side (divFin u)
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_mul, Int.one_mul]
          exact ⟨by omega, by omega⟩
        · simp only [↓reduceIte, Int.one_mul]
          exact ⟨hb1, hb2⟩
      · simp only [hmod, ↓reduceIte, h1, Int.add_zero]
        exact G1.mat_bound _ _
      · simp [h1, hmod]
    · simp
  energy := fun R instR y => by
    let f1 : Fin G1.N → Fin G2.N → R := fun i1 i2 =>
      sumFin G1.N (fun j1 => mul (ofInt (G1.mat i1 j1)) (y (pairIdx j1 i2)))
    let s1 : Fin G1.N → R := fun i1 => if G1.side i1 then one else neg one
    let f2 : Fin G1.N → Fin G2.N → R := fun i1 i2 =>
      mul (s1 i1) (sumFin G2.N (fun j2 => mul (ofInt (G2.mat i2 j2)) (y (pairIdx i1 j2))))
    have hmv : ∀ (i1 : Fin G1.N) (i2 : Fin G2.N),
        matVec (R := R) (fun u w => ofInt (prodMat G1.side G1.mat G2.mat u w)) y (pairIdx i1 i2) =
        add (f1 i1 i2) (f2 i1 i2) := by
      intro i1 i2
      unfold matVec
      rw [sumFin_prod G1.N G2.N]
      have hcongr : sumFin G1.N (fun j1 => sumFin G2.N (fun j2 =>
            mul (ofInt (prodMat G1.side G1.mat G2.mat (pairIdx i1 i2) (pairIdx j1 j2)))
                (y (pairIdx j1 j2)))) =
          add (sumFin G1.N (fun j1 => sumFin G2.N (fun j2 =>
                if i2 = j2 then mul (ofInt (G1.mat i1 j1)) (y (pairIdx j1 i2)) else zero)))
              (sumFin G1.N (fun j1 => sumFin G2.N (fun j2 =>
                if i1 = j1 then mul (s1 i1) (mul (ofInt (G2.mat i2 j2)) (y (pairIdx i1 j2))) else zero))) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro j1
        rw [← sumFin_add]
        apply sumFin_congr; intro j2
        rw [prodMat_pairIdx, ofInt_add, right_distrib]
        congr 1
        · by_cases h : i2 = j2
          · subst h; simp
          · simp [h, ofInt_zero, zero_mul]
        · by_cases h : i1 = j1
          · subst h
            simp only [↓reduceIte, ofInt_mul]
            have hs : ofInt (R := R) (if G1.side i1 = true then 1 else -1) = s1 i1 := by
              dsimp only [s1]; cases G1.side i1 <;> simp [ofInt_one, ofInt_neg]
            rw [hs, mul_assoc]
          · simp [h, ofInt_zero, zero_mul]
      rw [hcongr]
      congr 1
      · apply sumFin_congr; intro j1
        exact sumFin_single_left G2.N i2 _
      · rw [sumFin_comm]
        dsimp only [f2]
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro j2
        exact sumFin_single_left G1.N i1 _
    have hcross : sumFin G1.N (fun i1 => sumFin G2.N (fun i2 => mul (f1 i1 i2) (f2 i1 i2))) = zero := by
      let T : Fin G1.N → Fin G1.N → Fin G2.N → Fin G2.N → R := fun i1 j1 i2 j2 =>
        mul (mul (s1 i1) (ofInt (G1.mat i1 j1)))
            (mul (ofInt (G2.mat i2 j2)) (mul (y (pairIdx j1 i2)) (y (pairIdx i1 j2))))
      have hS_eq : sumFin G1.N (fun i1 => sumFin G2.N (fun i2 => mul (f1 i1 i2) (f2 i1 i2))) =
          sumFin G1.N (fun i1 => sumFin G1.N (fun j1 =>
            sumFin G2.N (fun i2 => sumFin G2.N (fun j2 => T i1 j1 i2 j2)))) := by
        calc
          sumFin G1.N (fun i1 => sumFin G2.N (fun i2 => mul (f1 i1 i2) (f2 i1 i2)))
            = sumFin G1.N (fun i1 => sumFin G2.N (fun i2 =>
                sumFin G1.N (fun j1 => sumFin G2.N (fun j2 => T i1 j1 i2 j2)))) := by
              apply sumFin_congr; intro i1
              apply sumFin_congr; intro i2
              dsimp only [f1, f2, T]
              rw [← sumFin_mul_right]
              apply sumFin_congr; intro j1
              rw [← sumFin_mul_left, ← sumFin_mul_left]
              apply sumFin_congr; intro j2
              have halg : ∀ (a1 u s a2 v : R),
                  mul (mul a1 u) (mul s (mul a2 v)) = mul (mul s a1) (mul a2 (mul u v)) := by
                intro a1 u s a2 v
                rw [mul_comm (mul a1 u) _, mul_assoc s (mul a2 v) (mul a1 u),
                    mul_comm (mul a2 v) (mul a1 u), ← mul_assoc s (mul a1 u) (mul a2 v),
                    ← mul_assoc s a1 u, mul_assoc (mul s a1) u (mul a2 v),
                    ← mul_assoc u a2 v, mul_comm u a2, mul_assoc a2 u v]
              exact halg _ _ _ _ _
          _ = sumFin G1.N (fun i1 => sumFin G1.N (fun j1 =>
                sumFin G2.N (fun i2 => sumFin G2.N (fun j2 => T i1 j1 i2 j2)))) := by
              apply sumFin_congr; intro i1
              exact sumFin_comm G2.N G1.N _
      have hskew : ∀ i1 j1 i2 j2, T j1 i1 j2 i2 = neg (T i1 j1 i2 j2) := by
        intro i1 j1 i2 j2
        dsimp only [T]
        have hs_mat : mul (s1 j1) (ofInt (G1.mat j1 i1)) = neg (mul (s1 i1) (ofInt (G1.mat i1 j1))) := by
          rw [G1.mat_sym j1 i1]
          cases hsi : G1.side i1 <;> cases hsj : G1.side j1
          · have h0 := G1.mat_eq_zero_of_same_side (hsi.trans hsj.symm)
            rw [h0, ofInt_zero, mul_zero, mul_zero, neg_zero]
          · dsimp only [s1]; rw [hsi, hsj]; simp [one_mul, neg_mul, neg_neg]
          · dsimp only [s1]; rw [hsi, hsj]; simp [one_mul, neg_mul]
          · have h0 := G1.mat_eq_zero_of_same_side (hsi.trans hsj.symm)
            rw [h0, ofInt_zero, mul_zero, mul_zero, neg_zero]
        rw [hs_mat, G2.mat_sym j2 i2, mul_comm (y (pairIdx i1 j2)) (y (pairIdx j1 i2)), neg_mul]
      let Sval := sumFin G1.N (fun i1 => sumFin G1.N (fun j1 =>
        sumFin G2.N (fun i2 => sumFin G2.N (fun j2 => T i1 j1 i2 j2))))
      have hS_neg : Sval = neg Sval := by
        calc
          Sval = sumFin G1.N (fun j1 => sumFin G1.N (fun i1 =>
                  sumFin G2.N (fun j2 => sumFin G2.N (fun i2 => T i1 j1 i2 j2)))) := by
                dsimp only [Sval]
                rw [sumFin_comm G1.N G1.N]
                apply sumFin_congr; intro j1; apply sumFin_congr; intro i1
                exact sumFin_comm G2.N G2.N _
          _ = sumFin G1.N (fun j1 => sumFin G1.N (fun i1 =>
                sumFin G2.N (fun j2 => sumFin G2.N (fun i2 => neg (T j1 i1 j2 i2))))) := by
                apply sumFin_congr; intro j1; apply sumFin_congr; intro i1
                apply sumFin_congr; intro j2; apply sumFin_congr; intro i2
                have h := hskew i1 j1 i2 j2
                rw [h, neg_neg]
          _ = neg Sval := by
                dsimp only [Sval]
                rw [← sumFin_neg]
                apply sumFin_congr; intro i1; rw [← sumFin_neg]
                apply sumFin_congr; intro j1; rw [← sumFin_neg]
                apply sumFin_congr; intro i2; exact sumFin_neg G2.N _
      have h2S : mul (ofNat (R := R) 2) Sval = zero := by
        calc
          mul (ofNat (R := R) 2) Sval
            = add Sval Sval := by
              change mul (add (add zero one) one) Sval = add Sval Sval
              rw [zero_add, right_distrib, one_mul]
          _ = add (neg Sval) Sval := congrArg (fun z => add z Sval) hS_neg
          _ = zero := add_left_neg Sval
      rw [hS_eq]
      rcases mul_eq_zero (ofNat (R := R) 2) Sval h2S with h20 | hS0
      · exact absurd h20.symm (ofNat_pos (R := R) (by decide)).2
      · exact hS0
    have hnorm_split : sumSq (G1.N * G2.N)
        (matVec (R := R) (fun u w => ofInt (prodMat G1.side G1.mat G2.mat u w)) y) =
        add (sumFin G1.N (fun i1 => sumFin G2.N (fun i2 => mul (f1 i1 i2) (f1 i1 i2))))
            (sumFin G1.N (fun i1 => sumFin G2.N (fun i2 => mul (f2 i1 i2) (f2 i1 i2)))) := by
      unfold sumSq dotFin
      rw [sumFin_prod G1.N G2.N]
      have hcongr : sumFin G1.N (fun i1 => sumFin G2.N (fun i2 =>
            mul (matVec (R := R) (fun u w => ofInt (prodMat G1.side G1.mat G2.mat u w)) y (pairIdx i1 i2))
                (matVec (R := R) (fun u w => ofInt (prodMat G1.side G1.mat G2.mat u w)) y (pairIdx i1 i2)))) =
          add (add (sumFin G1.N (fun i1 => sumFin G2.N (fun i2 => mul (f1 i1 i2) (f1 i1 i2))))
                   (sumFin G1.N (fun i1 => sumFin G2.N (fun i2 => mul (f2 i1 i2) (f2 i1 i2)))))
              (add (sumFin G1.N (fun i1 => sumFin G2.N (fun i2 => mul (f1 i1 i2) (f2 i1 i2))))
                   (sumFin G1.N (fun i1 => sumFin G2.N (fun i2 => mul (f1 i1 i2) (f2 i1 i2))))) := by
        rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro i1
        rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro i2
        rw [hmv i1 i2]
        have hsq : ∀ a b : R, mul (add a b) (add a b) =
            add (add (mul a a) (mul b b)) (add (mul a b) (mul a b)) := by
          intro a b
          rw [left_distrib, right_distrib, right_distrib, mul_comm b a]
          calc
            add (add (mul a a) (mul a b)) (add (mul a b) (mul b b))
              = add (mul a a) (add (mul a b) (add (mul a b) (mul b b))) := by rw [add_assoc]
            _ = add (mul a a) (add (mul b b) (add (mul a b) (mul a b))) := by
                rw [← add_assoc (mul a b) (mul a b) (mul b b),
                    add_comm (add (mul a b) (mul a b)) (mul b b)]
            _ = add (add (mul a a) (mul b b)) (add (mul a b) (mul a b)) := by rw [← add_assoc]
        exact hsq _ _
      rw [hcongr, hcross, add_zero, add_zero]
    have hnormY : sumSq (G1.N * G2.N) y =
        sumFin G1.N (fun i1 => sumFin G2.N (fun i2 => mul (y (pairIdx i1 i2)) (y (pairIdx i1 i2)))) := by
      unfold sumSq dotFin
      exact sumFin_prod G1.N G2.N _
    have hf1_ge : le (mul (ofNat G1.c) (sumSq (G1.N * G2.N) y))
        (sumFin G1.N (fun i1 => sumFin G2.N (fun i2 => mul (f1 i1 i2) (f1 i1 i2)))) := by
      rw [hnormY, sumFin_comm G1.N G2.N, sumFin_comm G1.N G2.N, ← sumFin_mul_left]
      apply sumFin_le_sumFin; intro i2
      exact G1.energy R (fun i1 => y (pairIdx i1 i2))
    have hf2_ge : le (mul (ofNat G2.c) (sumSq (G1.N * G2.N) y))
        (sumFin G1.N (fun i1 => sumFin G2.N (fun i2 => mul (f2 i1 i2) (f2 i1 i2)))) := by
      rw [hnormY, ← sumFin_mul_left]
      apply sumFin_le_sumFin; intro i1
      have hs1_sq : mul (s1 i1) (s1 i1) = one := by
        dsimp only [s1]
        cases G1.side i1 <;> simp [one_mul, neg_mul_neg]
      have hcongr : sumFin G2.N (fun i2 => mul (f2 i1 i2) (f2 i1 i2)) =
          sumSq G2.N (matVec (fun u w => ofInt (G2.mat u w)) (fun j2 => y (pairIdx i1 j2))) := by
        unfold sumSq dotFin matVec
        apply sumFin_congr; intro i2
        dsimp only [f2]
        rw [mul_assoc (s1 i1) _ _, ← mul_assoc _ (s1 i1) _, mul_comm _ (s1 i1),
            mul_assoc (s1 i1) _ _, ← mul_assoc (s1 i1) (s1 i1) _, hs1_sq, one_mul]
      rw [hcongr]
      exact G2.energy R (fun j2 => y (pairIdx i1 j2))
    rw [hnorm_split, ofNat_add, right_distrib]
    exact add_le_add hf1_ge hf2_ge

/-- Balancedness is preserved under Bipartite-Clifford Cartesian product! -/
theorem prod_balanced_right (G1 G2 : BipartiteSignedGraph)
    (hbal2 : 2 * cardBool G2.N G2.side = G2.N) :
    2 * cardBool (G1.prod G2).N (G1.prod G2).side = (G1.prod G2).N := by
  have hcard : (cardBool (G1.N * G2.N) (prodSide G1.side G2.side) : Int) =
      (G1.N : Int) * (cardBool G2.N G2.side : Int) := by
    rw [← cardBool_sumInt, sumFin_prod (R := Int) G1.N G2.N]
    have hinner : ∀ i1 : Fin G1.N,
        sumFin (R := Int) G2.N (fun i2 => if prodSide G1.side G2.side (pairIdx i1 i2) then (1 : Int) else 0) =
        (cardBool G2.N G2.side : Int) := by
      intro i1
      have hcongr : ∀ i2 : Fin G2.N,
          prodSide G1.side G2.side (pairIdx i1 i2) = xor (G1.side i1) (G2.side i2) := by
        intro i2
        have hpos : 0 < G2.N := Nat.lt_of_le_of_lt (Nat.zero_le _) i2.isLt
        unfold prodSide
        simp only [hpos, ↓reduceDIte, divFin_pairIdx, modFin_pairIdx]
      have h1 : sumFin (R := Int) G2.N (fun i2 => if prodSide G1.side G2.side (pairIdx i1 i2) then (1 : Int) else 0) =
          (cardBool G2.N (fun i2 => xor (G1.side i1) (G2.side i2)) : Int) := by
        rw [← cardBool_sumInt]
        apply sumFin_congr; intro i2; rw [hcongr i2]
      rw [h1]
      cases hsi : G1.side i1
      · have heq : cardBool G2.N (fun i2 => xor false (G2.side i2)) = cardBool G2.N G2.side :=
          cardBool_congr (fun i2 => by simp)
        rw [heq]
      · have heq : cardBool G2.N (fun i2 => xor true (G2.side i2)) =
            cardBool G2.N (fun i2 => !(G2.side i2)) :=
          cardBool_congr (fun i2 => by simp)
        have hcompl := cardBool_add_compl G2.N G2.side
        rw [heq]; omega
    have hcongr2 : sumFin (R := Int) G1.N (fun i1 =>
        sumFin (R := Int) G2.N (fun i2 => if prodSide G1.side G2.side (pairIdx i1 i2) then (1 : Int) else 0)) =
        sumFin (R := Int) G1.N (fun _ => (cardBool G2.N G2.side : Int)) :=
      sumFin_congr hinner
    rw [hcongr2, sumFinInt_const]
  change 2 * cardBool (G1.N * G2.N) (prodSide G1.side G2.side) = G1.N * G2.N
  have hnat : cardBool (G1.N * G2.N) (prodSide G1.side G2.side) = G1.N * cardBool G2.N G2.side := by
    apply Int.ofNat.inj
    change (cardBool (G1.N * G2.N) (prodSide G1.side G2.side) : Int) =
           ((G1.N * cardBool G2.N G2.side : Nat) : Int)
    rw [Int.natCast_mul]
    exact hcard
  rw [hnat, ← Nat.mul_assoc, Nat.mul_comm 2 G1.N, Nat.mul_assoc, hbal2]

/-- Trivial 1-vertex base graph `K_1` (identity for Cartesian products). -/
def unitGraph : BipartiteSignedGraph where
  N := 1
  adj := fun _ _ => false
  side := fun _ => false
  mat := fun _ _ => 0
  c := 0
  adj_sym := fun _ _ => rfl
  bipartite := fun _ _ h => absurd h Bool.false_ne_true
  mat_sym := fun _ _ => rfl
  mat_supp := fun _ _ _ => rfl
  mat_bound := fun _ _ => ⟨by decide, by decide⟩
  energy := fun R _ y => by
    rw [ofNat_zero, zero_mul]
    exact sumSq_nonneg 1 _

/-- Iterated `n`-fold Bipartite-Clifford Cartesian power `G^{square n}`. -/
def pow (G : BipartiteSignedGraph) : Nat → BipartiteSignedGraph
  | 0 => unitGraph
  | n + 1 => (pow G n).prod G

theorem pow_N (G : BipartiteSignedGraph) (n : Nat) : (G.pow n).N = G.N ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (G.pow n).N * G.N = G.N ^ (n + 1)
    rw [ih, Nat.pow_succ]

theorem pow_c (G : BipartiteSignedGraph) (n : Nat) : (G.pow n).c = G.c * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (G.pow n).c + G.c = G.c * (n + 1)
    rw [ih, Nat.mul_succ]

theorem pow_balanced (G : BipartiteSignedGraph) (hbal : 2 * cardBool G.N G.side = G.N) :
    ∀ n : Nat, 0 < n → 2 * cardBool (G.pow n).N (G.pow n).side = (G.pow n).N
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ => prod_balanced_right (G.pow n) G hbal

/-- UNIVERSAL BIPARTITE-CLIFFORD POWER THEOREM:
    For ANY balanced bipartite signed graph `(G, c)`, ANY `n >= 1`, and ANY subset
    `S subseteq V(G^{square n})` containing strictly more than half of the vertices
    (`|V(G^{square n})| < 2 * |S|`), there exists `u in S` such that:
      `deg_{G^{square n}[S]}(u)^2 >= c * n`! -/
theorem bipartite_clifford_power_interlacing
    (G : BipartiteSignedGraph) (hbal : 2 * cardBool G.N G.side = G.N)
    (n : Nat) (hn : 0 < n) (S : Fin (G.pow n).N → Bool)
    (hHalf : (G.pow n).N < 2 * cardBool (G.pow n).N S) :
    ∃ u : Fin (G.pow n).N,
      S u = true ∧ G.c * n ≤ degIn (G.pow n).N (G.pow n).adj S u * degIn (G.pow n).N (G.pow n).adj S u := by
  have hbalN := G.pow_balanced hbal n hn
  have hCard : (G.pow n).N < cardBool (G.pow n).N S + cardBool (G.pow n).N (G.pow n).side := by
    omega
  rcases (G.pow n).bipartite_rayleigh_interlacing S hCard with ⟨u, hu, hdeg⟩
  rw [G.pow_c n] at hdeg
  exact ⟨u, hu, hdeg⟩

end BipartiteSignedGraph

end SignedInterlacing
