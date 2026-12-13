-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import PolyMethod.MvPoly

/-!
# Theorem 1: Alon's Combinatorial Nullstellensatz (1999) — Theorems 1.1 & 1.2

100% constructive, choice-free proof over ALL fields `K`, ALL dimensions `n : Nat`,
and ALL finite grids `S_1 × ... × S_n` using recursive multivariate polynomial Euclidean
division (`Poly (MvPoly K n)`):
- `alon_theorem_1_1`: Ideal membership with exact degree bounds `f = ∑ h_i * g_i`.
- `alon_combinatorial_nullstellensatz`: Alon's Non-Vanishing Theorem (Theorem 1.2).
-/

namespace PolyMethod

section Nullstellensatz

variable {K : Type u} [Field K] [DecidableEq K]

/-- Univariate grid polynomial `g_i(x) = ∏_{s ∈ S} (x_i - s)` in `MvPoly K n`. -/
def gridPoly {n : Nat} (i : Fin n) (S : List K) : MvPoly K n :=
  listProd (S.map (fun s => MvPoly.varMv i - MvPoly.constMv s))

theorem gridPoly_zero {n : Nat} (S : List K) :
    gridPoly (K := K) (n := n + 1) 0 S = Poly.map MvPoly.constMv (Poly.vanishPoly S) := by
  rw [gridPoly, Poly.vanishPoly]
  rw [Poly.map_listProd MvPoly.constMv_zero MvPoly.constMv_one MvPoly.constMv_add MvPoly.constMv_mul]
  congr 1
  apply List.map_congr_left
  intro s _
  rw [Poly.map_sub MvPoly.constMv_zero MvPoly.constMv_add,
      Poly.map_X MvPoly.constMv_zero MvPoly.constMv_one,
      Poly.map_C MvPoly.constMv_zero]
  rfl

theorem gridPoly_succ {n : Nat} (j : Fin n) (S : List K) :
    gridPoly (K := K) (n := n + 1) j.succ S = Poly.C (gridPoly j S) := by
  induction S with
  | nil => simp [gridPoly, listProd, Poly.C_one]
  | cons s ss ih =>
    simp only [gridPoly, List.map_cons, listProd_cons] at ih ⊢
    rw [ih, Poly.C_mul]
    congr 1
    rw [Poly.C_sub]; rfl

theorem evalMv_gridPoly_of_mem {n : Nat} (i : Fin n) {S : List K} {x : Fin n → K}
    (hx : x i ∈ S) : MvPoly.evalMv x (gridPoly i S) = 0 := by
  rw [gridPoly, MvPoly.evalMv_listProd]
  apply listProd_eq_zero_of_mem
  have hmem := List.mem_map_of_mem (f := fun s => MvPoly.evalMv x (MvPoly.varMv i - MvPoly.constMv s)) hx
  rw [MvPoly.evalMv_sub, MvPoly.evalMv_varMv, MvPoly.evalMv_constMv, CommRing.sub_self] at hmem
  exact hmem

theorem monic_gridPoly_zero {n : Nat} (S : List K) :
    Poly.Monic (gridPoly (K := K) (n := n + 1) 0 S) ∧
    (gridPoly (K := K) (n := n + 1) 0 S).coeffs.length = S.length + 1 := by
  rw [gridPoly_zero]
  have ⟨hm, hl⟩ := Poly.monic_vanishPoly (R := K) Field.zero_ne_one S
  have hconst_inj : ∀ r : K, MvPoly.constMv (n := n) r = 0 → r = 0 := by
    intro r hr
    have hev := congrArg (MvPoly.evalMv (fun _ => 0)) hr
    rw [MvPoly.evalMv_constMv, MvPoly.evalMv_zero] at hev
    exact hev
  have hlen_le : (Poly.map (MvPoly.constMv (n := n)) (Poly.vanishPoly S)).coeffs.length ≤ S.length + 1 := by
    calc _ ≤ (Poly.vanishPoly S).coeffs.length := Poly.length_map_le _ _
      _ = S.length + 1 := hl
  have htop : (Poly.map (MvPoly.constMv (n := n)) (Poly.vanishPoly S)).coeff S.length = 1 := by
    rw [Poly.coeff_map MvPoly.constMv_zero]
    have hidx : S.length = (Poly.vanishPoly S).coeffs.length - 1 := by omega
    rw [hidx, hm.2, MvPoly.constMv_one]
  have hlen_ge : S.length + 1 ≤ (Poly.map (MvPoly.constMv (n := n)) (Poly.vanishPoly S)).coeffs.length := by
    if hlt : (Poly.map (MvPoly.constMv (n := n)) (Poly.vanishPoly S)).coeffs.length < S.length + 1 then
      exfalso
      have hz := Poly.coeff_eq_zero_of_length_le
        (Poly.map (MvPoly.constMv (n := n)) (Poly.vanishPoly S)) (i := S.length) (by omega)
      rw [htop] at hz
      have h10 : (1 : K) = 0 := hconst_inj 1 (by rw [MvPoly.constMv_one]; exact hz)
      exact Field.zero_ne_one h10.symm
    else omega
  have hlen : (Poly.map (MvPoly.constMv (n := n)) (Poly.vanishPoly S)).coeffs.length = S.length + 1 := by
    omega
  refine ⟨⟨?_, ?_⟩, hlen⟩
  · intro hnil; rw [hnil] at hlen; exact Nat.noConfusion hlen
  · rw [hlen]; simp only [Nat.add_sub_cancel]; exact htop

theorem totalDegLe_gridPoly_zero {n : Nat} (S : List K) :
    MvPoly.TotalDegLe S.length (gridPoly (K := K) (n := n + 1) 0 S) := by
  have ⟨_, hlen⟩ := monic_gridPoly_zero (n := n) S
  apply MvPoly.totalDegLe_of_succ_coeff
  intro k
  constructor
  · intro hne
    if hle : k ≤ S.length then exact hle
    else
      exfalso
      exact hne (Poly.coeff_eq_zero_of_length_le _ (by omega))
  · rw [gridPoly_zero, Poly.coeff_map MvPoly.constMv_zero]
    exact MvPoly.totalDegLe_constMv _ _

/-- Degree-bounded Euclidean division by `gridPoly 0 S` in `MvPoly K (n + 1)`. -/
theorem divModMonic_gridPoly_deg {n d : Nat} (S : List K) (f : MvPoly K (n + 1))
    (hf : MvPoly.TotalDegLe d f) :
    let g := gridPoly (K := K) (n := n + 1) 0 S
    let qr := Poly.divModMonic f g
    f = qr.1 * g + qr.2 ∧
    qr.2.coeffs.length ≤ S.length ∧
    MvPoly.TotalDegLe (n := n + 1) d qr.2 ∧
    MvPoly.TotalDegLe (n := n + 1) (d - S.length) qr.1 ∧
    (d < S.length → qr.1 = 0) := by
  let g := gridPoly (K := K) (n := n + 1) 0 S
  have ⟨hg_mon, hg_len⟩ := monic_gridPoly_zero (n := n) S
  have hg_deg : MvPoly.TotalDegLe S.length g := totalDegLe_gridPoly_zero S
  have ⟨heq, hr_lt⟩ := Poly.divModMonic_spec f g hg_mon
  have hdeg_inv :
      MvPoly.TotalDegLe (n := n + 1) d (Poly.divModMonic f g).2 ∧
      MvPoly.TotalDegLe (n := n + 1) (d - S.length) (Poly.divModMonic f g).1 ∧
      (d < S.length → (Poly.divModMonic f g).1 = 0) := by
    let Inv (p q r : MvPoly K (n + 1)) : Prop :=
      MvPoly.TotalDegLe d p →
        MvPoly.TotalDegLe d r ∧ MvPoly.TotalDegLe (d - S.length) q ∧ (d < S.length → q = 0)
    have hind : Inv f (Poly.divModMonic f g).1 (Poly.divModMonic f g).2 := by
      apply Poly.divModMonic_ind g hg_mon Inv
      · intro p _ hp
        exact ⟨hp, MvPoly.totalDegLe_zero _, fun _ => rfl⟩
      · intro p q' r hle
        dsimp only
        intro ih hp
        let k := p.coeffs.length - g.coeffs.length
        let lc := Poly.coeff p (p.coeffs.length - 1)
        have hp_ne : p ≠ 0 := by
          intro hz
          have h0 : p.coeffs.length = 0 := by rw [hz]; rfl
          rw [hg_len] at hle; omega
        have hlc_ne : lc ≠ 0 := Poly.coeff_last_ne_zero hp_ne
        have ⟨hdeg_len, hlc_deg⟩ := MvPoly.totalDegLe_succ_coeff hp (p.coeffs.length - 1)
        have hlen_le_d : p.coeffs.length - 1 ≤ d := hdeg_len hlc_ne
        have hm_le_d : S.length ≤ d := by rw [hg_len] at hle; omega
        have hk_deg : MvPoly.TotalDegLe (n := n + 1) (d - S.length) (Poly.monomial k lc) := by
          apply MvPoly.totalDegLe_of_succ_coeff
          intro j
          rw [Poly.coeff_monomial]
          if hjk : j = k then
            subst hjk
            simp only [↓reduceIte]
            have hsub : d - S.length - k = d - (p.coeffs.length - 1) := by
              have hle' : S.length + 1 ≤ p.coeffs.length := by rw [← hg_len]; exact hle
              change d - S.length - (p.coeffs.length - g.coeffs.length) = _; rw [hg_len]; omega
            rw [hsub]
            exact ⟨fun _ => by change p.coeffs.length - g.coeffs.length ≤ _; rw [hg_len]; omega, hlc_deg⟩
          else
            simp [hjk, MvPoly.totalDegLe_zero]
        have hterm_deg : MvPoly.TotalDegLe (n := n + 1) d (Poly.monomial k lc * g) := by
          have hm := MvPoly.totalDegLe_mul hk_deg hg_deg
          have hsum : d - S.length + S.length = d := by omega
          rw [hsum] at hm
          exact hm
        have hp'_deg : MvPoly.TotalDegLe (n := n + 1) d (p - Poly.monomial k lc * g) :=
          MvPoly.totalDegLe_sub hp hterm_deg
        have ⟨hr_deg, hq'_deg, _⟩ := ih hp'_deg
        exact ⟨hr_deg, MvPoly.totalDegLe_add hk_deg hq'_deg, fun hlt => absurd hm_le_d (by omega)⟩
    exact hind hf
  have hr_le : (Poly.divModMonic f g).2.coeffs.length ≤ S.length := by rw [hg_len] at hr_lt; omega
  exact ⟨heq, hr_le, hdeg_inv.1, hdeg_inv.2.1, hdeg_inv.2.2⟩

/-- **THEOREM 1A — Alon's Combinatorial Nullstellensatz, Theorem 1.1 (1999):**
Over ANY field `K`, for ALL `n : Nat`, ALL grids `S_1 × ... × S_n` of distinct elements,
and ALL polynomials `f ∈ K[x_1, ..., x_n]` of total degree `≤ d` vanishing on `S_1 × ... × S_n`,
there exist polynomials `h_1, ..., h_n ∈ K[x_1, ..., x_n]` with `deg(h_i) ≤ d - |S_i|`
(and `h_i = 0` whenever `d < |S_i|`) such that `f = ∑_i h_i * ∏_{s ∈ S_i} (x_i - s)`. -/
theorem alon_theorem_1_1 {n d : Nat} (f : MvPoly K n) (hf : MvPoly.TotalDegLe d f)
    (S : Fin n → List K) (hnd : ∀ i, (S i).Nodup)
    (hv : ∀ x : Fin n → K, (∀ i, x i ∈ S i) → MvPoly.evalMv x f = 0) :
    ∃ h : Fin n → MvPoly K n,
      (∀ i, MvPoly.TotalDegLe (d - (S i).length) (h i) ∧ (d < (S i).length → h i = 0)) ∧
      f = sumFin (fun i => h i * gridPoly i (S i)) := by
  induction n generalizing d with
  | zero =>
    have hf0 : f = 0 := hv Fin.elim0 (fun i => Fin.elim0 i)
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    rw [hf0, sumFin_zero]
  | succ n ih =>
    let g0 := gridPoly (K := K) (n := n + 1) 0 (S 0)
    let qr := Poly.divModMonic f g0
    let q := qr.1
    let r := qr.2
    have ⟨heq, hr_len, hr_deg, hq_deg, hq_zero⟩ := divModMonic_gridPoly_deg (S 0) f hf
    -- First show every coefficient `r.coeff k` vanishes on `finTail S`!
    have hr_coeff_vanish : ∀ (k : Nat) (x' : Fin n → K),
        (∀ j, x' j ∈ S j.succ) → MvPoly.evalMv x' (Poly.coeff r k) = 0 := by
      intro k x' hx'
      let rx : Poly K := Poly.map (MvPoly.evalMv x') r
      have hrx_len : rx.coeffs.length ≤ (S 0).length :=
        Nat.le_trans (Poly.length_map_le _ r) hr_len
      have hrx_vanish : ∀ s ∈ S 0, Poly.eval s rx = 0 := by
        intro s hs
        have hfull : ∀ i : Fin (n + 1), finCons s x' i ∈ S i := by
          intro i
          cases i using Fin.cases with
          | zero => exact hs
          | succ j => exact hx' j
        have hf_zero : MvPoly.evalMv (finCons s x') f = 0 := hv (finCons s x') hfull
        have hg0_zero : MvPoly.evalMv (finCons s x') g0 = 0 :=
          evalMv_gridPoly_of_mem 0 hs
        have hr_zero : MvPoly.evalMv (finCons s x') r = 0 := by
          rw [heq, MvPoly.evalMv_add, MvPoly.evalMv_mul, hg0_zero, CommRing.mul_zero,
              CommRing.zero_add] at hf_zero
          exact hf_zero
        exact hr_zero
      have hrx0 : rx = 0 := Poly.eq_zero_of_vanishes_on_nodup (hnd 0) hrx_len hrx_vanish
      have hc := congrArg (fun p => Poly.coeff p k) hrx0
      rw [Poly.coeff_map (MvPoly.evalMv_zero x'), Poly.coeff_zero] at hc
      exact hc
    -- Apply IH to each coefficient `r.coeff k` for `k < (S 0).length` by recursion on `m`!
    have hdecomp_list : ∀ (m : Nat),
        ∃ H : Fin n → MvPoly K (n + 1),
          (∀ j, MvPoly.TotalDegLe (d - (S j.succ).length) (H j) ∧
                (d < (S j.succ).length → H j = 0)) ∧
          listSum ((List.range m).map (fun k => Poly.monomial k (Poly.coeff r k))) =
          sumFin (fun j : Fin n => H j * gridPoly j.succ (S j.succ)) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun _ => 0, fun _ => ⟨MvPoly.totalDegLe_zero _, fun _ => rfl⟩, ?_⟩
        simp only [List.range_zero, List.map_nil, listSum_nil]
        symm
        apply sumFin_eq_zero
        intro j; rw [CommRing.zero_mul]
      | succ m ihm =>
        obtain ⟨Hprev, hHprev_deg, hHprev_eq⟩ := ihm
        have ⟨hrm_le, hrm_deg⟩ := MvPoly.totalDegLe_succ_coeff hr_deg m
        if hm_le_d : m ≤ d then
          obtain ⟨hm_arr, hhm_deg, hhm_eq⟩ := ih (d := d - m) (Poly.coeff r m) hrm_deg
            (finTail S) (fun j => hnd j.succ) (hr_coeff_vanish m)
          let Hnew : Fin n → MvPoly K (n + 1) := fun j => Hprev j + Poly.monomial m (hm_arr j)
          refine ⟨Hnew, ?_, ?_⟩
          · intro j
            have hmon_deg : MvPoly.TotalDegLe (n := n + 1) (d - (S j.succ).length) (Poly.monomial m (hm_arr j)) := by
              apply MvPoly.totalDegLe_of_succ_coeff
              intro k
              rw [Poly.coeff_monomial]
              if hkm : k = m then
                subst hkm
                simp only [↓reduceIte]
                have hsub : d - (S j.succ).length - k = d - k - (S j.succ).length := by omega
                rw [hsub]
                constructor
                · intro hne
                  if hlt : d - k < (S j.succ).length then
                    exact absurd ((hhm_deg j).2 hlt) hne
                  else omega
                · exact (hhm_deg j).1
              else
                simp [hkm, MvPoly.totalDegLe_zero]
            refine ⟨MvPoly.totalDegLe_add (hHprev_deg j).1 hmon_deg, ?_⟩
            intro hlt
            have hprev0 : Hprev j = 0 := (hHprev_deg j).2 hlt
            have hcur0 : hm_arr j = 0 := (hhm_deg j).2 (show d - m < (S j.succ).length by omega)
            simp only [Hnew, hprev0, hcur0, Poly.monomial_zero_right, CommRing.zero_add]
          · rw [List.range_succ, List.map_append, List.map_singleton, listSum_append,
                listSum_cons, listSum_nil, CommRing.add_zero, hHprev_eq]
            have hmon_eq : Poly.monomial m (Poly.coeff r m) =
                sumFin (fun j : Fin n => Poly.monomial m (hm_arr j) * gridPoly j.succ (S j.succ)) := by
              rw [hhm_eq]
              have hmon_sum : ∀ {t : Nat} (g : Fin t → MvPoly K n),
                  Poly.monomial m (sumFin g) = sumFin (fun i => Poly.monomial m (g i)) := by
                intro t g
                induction t with
                | zero => exact Poly.monomial_zero_right m
                | succ t iht =>
                  rw [sumFin_succ, sumFin_succ, ← iht]
                  apply Poly.ext; intro i
                  rw [Poly.coeff_add, Poly.coeff_monomial, Poly.coeff_monomial, Poly.coeff_monomial]
                  split
                  · rfl
                  · rw [CommRing.add_zero]
              rw [hmon_sum]
              apply sumFin_congr
              intro j
              rw [gridPoly_succ, Poly.monomial_eq_C_mul_X_pow, Poly.monomial_eq_C_mul_X_pow,
                  Poly.C_mul]
              calc Poly.C (hm_arr j) * Poly.C (gridPoly j (S j.succ)) * Poly.X ^ m
                  = Poly.C (hm_arr j) * (Poly.C (gridPoly j (S j.succ)) * Poly.X ^ m) :=
                      CommRing.mul_assoc _ _ _
                _ = Poly.C (hm_arr j) * (Poly.X ^ m * Poly.C (gridPoly j (S j.succ))) := by
                      rw [CommRing.mul_comm (Poly.X ^ m)]
                _ = Poly.C (hm_arr j) * Poly.X ^ m * Poly.C (gridPoly j (S j.succ)) :=
                      (CommRing.mul_assoc _ _ _).symm
            rw [hmon_eq, ← sumFin_add]
            apply sumFin_congr
            intro j
            rw [CommRing.right_distrib]
        else
          -- `m > d`, so `r.coeff m = 0`!
          have hrm0 : Poly.coeff r m = 0 := by
            if hne : Poly.coeff r m = 0 then exact hne
            else have := hrm_le hne; omega
          refine ⟨Hprev, hHprev_deg, ?_⟩
          rw [List.range_succ, List.map_append, List.map_singleton, listSum_append,
              listSum_cons, listSum_nil, CommRing.add_zero, hrm0, Poly.monomial_zero_right,
              CommRing.add_zero, hHprev_eq]
    obtain ⟨H, hH_deg, hH_eq⟩ := hdecomp_list (S 0).length
    have hr_eq : r = sumFin (fun j : Fin n => H j * gridPoly j.succ (S j.succ)) := by
      rw [← hH_eq]
      exact Poly.poly_eq_sum_monomials r (S 0).length hr_len
    refine ⟨finCons q H, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hq_deg, hq_zero⟩
      | succ j => exact hH_deg j
    · rw [sumFin_succ]
      change f = q * g0 + sumFin (fun j : Fin n => H j * gridPoly j.succ (S j.succ))
      rw [← hr_eq]
      exact heq

/-- Helper: `coeffMv (h * gridPoly i S) t = 0` when `t i < S.length` and `TotalDegLe (sumFinNat t - S.length) h`. -/
theorem coeffMv_mul_gridPoly_eq_zero {n : Nat} (i : Fin n) (S : List K)
    (t : Fin n → Nat) (ht : t i < S.length)
    (h : MvPoly K n) (hh_deg : MvPoly.TotalDegLe (sumFinNat t - S.length) h)
    (hh_zero : sumFinNat t < S.length → h = 0) :
    MvPoly.coeffMv (h * gridPoly i S) t = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    if hlt : sumFinNat t < S.length then
      rw [hh_zero hlt, CommRing.zero_mul, MvPoly.coeffMv_zero]
    else
      cases i using Fin.cases with
      | zero =>
        show MvPoly.coeffMv (Poly.coeff (h * gridPoly 0 S) (t 0)) (finTail t) = 0
        rw [Poly.coeff_mul, MvPoly.coeffMv_listSum]
        apply listSum_zero_of_all
        intro k hk
        have hkt0 : k ≤ t 0 := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
        rw [gridPoly_zero, Poly.coeff_map MvPoly.constMv_zero]
        have hmul_c : ∀ (p : MvPoly K n) (c : K) (β : Fin n → Nat),
            MvPoly.coeffMv (p * MvPoly.constMv c) β = MvPoly.coeffMv p β * c := by
          intro p c β
          clear ih hlt ht hh_deg hh_zero h S k hk hkt0 t
          induction n with
          | zero => rfl
          | succ m ihm =>
            show MvPoly.coeffMv (Poly.coeff (p * Poly.C (MvPoly.constMv c)) (β 0)) (finTail β) = _
            rw [CommRing.mul_comm, Poly.C_mul_eq_smul, Poly.coeff_smul, CommRing.mul_comm]
            exact ihm (Poly.coeff p (β 0)) (finTail β)
        rw [hmul_c]
        have hdeg_hk := (MvPoly.totalDegLe_succ_coeff hh_deg k).2
        have hgt : sumFinNat t - S.length - k < sumFinNat (finTail t) := by
          simp only [sumFinNat_succ] at hlt ⊢
          omega
        have hcz : MvPoly.coeffMv (Poly.coeff h k) (finTail t) = 0 := by
          if hc : MvPoly.coeffMv (Poly.coeff h k) (finTail t) = 0 then exact hc
          else have := hdeg_hk (finTail t) hc; omega
        rw [hcz, CommRing.zero_mul]
      | succ j =>
        show MvPoly.coeffMv (Poly.coeff (h * gridPoly j.succ S) (t 0)) (finTail t) = 0
        rw [gridPoly_succ, CommRing.mul_comm, Poly.C_mul_eq_smul, Poly.coeff_smul, CommRing.mul_comm]
        have hdeg_ht0 := MvPoly.totalDegLe_succ_coeff hh_deg (t 0)
        have hdeg_tail : MvPoly.TotalDegLe (sumFinNat (finTail t) - S.length) (Poly.coeff h (t 0)) := by
          have heq_sub : sumFinNat t - S.length - t 0 = sumFinNat (finTail t) - S.length := by
            simp only [sumFinNat_succ]; omega
          rw [← heq_sub]
          exact hdeg_ht0.2
        have hzero_tail : sumFinNat (finTail t) < S.length → Poly.coeff h (t 0) = 0 := by
          intro hlt_tail
          if hc : Poly.coeff h (t 0) = 0 then exact hc
          else
            have hle := hdeg_ht0.1 hc
            have ht_sum : sumFinNat t = t 0 + sumFinNat (finTail t) := sumFinNat_succ t
            omega
        exact ih j (finTail t) ht (Poly.coeff h (t 0)) hdeg_tail hzero_tail

/-- **THEOREM 1B — Alon's Combinatorial Nullstellensatz (1999, Theorem 1.2):**
Over ANY field `K` and ANY dimension `n : Nat`, if `f ∈ K[x_1, ..., x_n]` has total degree
`≤ ∑_i t_i`, the coefficient of `∏_i x_i^{t_i}` in `f` is nonzero, and `S_1, ..., S_n ⊆ K`
are finite lists of distinct elements with `|S_i| > t_i`, then there constructively exists
`x ∈ S_1 × ... × S_n` such that `f(x) ≠ 0`. -/
theorem alon_combinatorial_nullstellensatz {n : Nat} (f : MvPoly K n) (t : Fin n → Nat)
    (hdeg : MvPoly.TotalDegLe (sumFinNat t) f) (hcoeff : MvPoly.coeffMv f t ≠ 0)
    (S : Fin n → List K) (hnd : ∀ i, (S i).Nodup) (hlen : ∀ i, t i < (S i).length) :
    ∃ x : Fin n → K, (∀ i, x i ∈ S i) ∧ MvPoly.evalMv x f ≠ 0 := by
  have hnot_all : ¬ ∀ x ∈ MvPoly.gridFin S, MvPoly.evalMv x f = 0 := by
    intro hall
    have hv : ∀ x : Fin n → K, (∀ i, x i ∈ S i) → MvPoly.evalMv x f = 0 :=
      fun x hx => hall x ((MvPoly.mem_gridFin x).mpr hx)
    obtain ⟨h, hh_deg, hf_eq⟩ := alon_theorem_1_1 f hdeg S hnd hv
    have hct : MvPoly.coeffMv f t = 0 := by
      rw [hf_eq, MvPoly.coeffMv_sumFin]
      apply sumFin_eq_zero
      intro i
      exact coeffMv_mul_gridPoly_eq_zero i (S i) t (hlen i) (h i) (hh_deg i).1 (hh_deg i).2
    exact hcoeff hct
  obtain ⟨x, hx_mem, hx_ne⟩ := exists_of_not_forall_mem hnot_all
  exact ⟨x, (MvPoly.mem_gridFin x).mp hx_mem, hx_ne⟩

end Nullstellensatz

end PolyMethod
