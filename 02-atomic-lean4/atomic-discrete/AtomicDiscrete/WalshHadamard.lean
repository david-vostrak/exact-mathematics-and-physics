/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicDiscrete.WalshHadamard
----------------------------
Pillar 8 — Discrete Finite-Group / Walsh–Hadamard Parseval Orthogonality over `ℤ`
(exact finite Fourier analysis on `(ℤ/2ℤ)^d` without `L^2(ℝ^d)`, without `ℂ`, without Choice!):
- Exact recursive balanced binary-tree type `HFunc d` (`HFunc 0 = Int`, `HFunc (d+1) = HFunc d × HFunc d`)
- Executable Cooley–Tukey / Sylvester Fast Walsh–Hadamard Transform `HFunc.wht`
- Exact involution `wht (wht f) = 2^d • f`
- Exact Plancherel orthogonality `⟨wht f, wht g⟩ = 2^d ⟨f, g⟩`
- Exact Parseval energy conservation `‖wht f‖^2 = 2^d ‖f‖^2`.
All proofs compile with literal empty axiom set `[]`.
-/

import AtomicRat

namespace AtomicDiscrete

open AtomicRat.IntCore

/-- Exact integer power of two `2^d : Int`. -/
def pow2Int : Nat → Int
  | 0 => 1
  | d + 1 => 2 * pow2Int d

/-- Function `f : {0, 1}^d → ℤ` as a complete binary tree of `2^d` integer leaves
    (pure recursive `Prod` family, avoiding indexed-inductive pattern matching). -/
abbrev HFunc : Nat → Type
  | 0 => Int
  | d + 1 => HFunc d × HFunc d

namespace HFunc

def add : {d : Nat} → HFunc d → HFunc d → HFunc d
  | 0, a, b => a + b
  | _ + 1, (f1, g1), (f2, g2) => (add f1 f2, add g1 g2)

def sub : {d : Nat} → HFunc d → HFunc d → HFunc d
  | 0, a, b => a - b
  | _ + 1, (f1, g1), (f2, g2) => (sub f1 f2, sub g1 g2)

def scale (c : Int) : {d : Nat} → HFunc d → HFunc d
  | 0, a => c * a
  | _ + 1, (f, g) => (scale c f, scale c g)

/-- Exact integer inner product `⟨f, g⟩ = ∑_{x ∈ {0,1}^d} f(x) g(x)`. -/
def dot : {d : Nat} → HFunc d → HFunc d → Int
  | 0, a, b => a * b
  | _ + 1, (f1, g1), (f2, g2) => dot f1 f2 + dot g1 g2

/-- Exact discrete `ℓ²` energy `‖f‖² = ⟨f, f⟩`. -/
def energy {d : Nat} (f : HFunc d) : Int := dot f f

/-- Exact Fast Walsh–Hadamard Transform (`H_{d+1} = [[H_d, H_d], [H_d, -H_d]]`). -/
def wht : {d : Nat} → HFunc d → HFunc d
  | 0, a => a
  | _ + 1, (f, g) =>
    let f' := wht f
    let g' := wht g
    (add f' g', sub f' g')

theorem energy_nonneg : ∀ {d : Nat} (f : HFunc d), (0 : Int) ≤ energy f
  | 0, a => zsq_nonneg a
  | _ + 1, (f, g) => zadd_le_add (energy_nonneg f) (energy_nonneg g)

theorem scale_scale (a b : Int) : ∀ {d : Nat} (f : HFunc d),
    scale a (scale b f) = scale (a * b) f
  | 0, x => _root_.Eq.symm (zmul_assoc a b x)
  | _ + 1, (f, g) => by
    change (scale a (scale b f), scale a (scale b g)) = (scale (a * b) f, scale (a * b) g)
    rw [scale_scale a b f, scale_scale a b g]

theorem scale_add (c : Int) : ∀ {d : Nat} (u v : HFunc d),
    add (scale c u) (scale c v) = scale c (add u v)
  | 0, x, y => _root_.Eq.symm (zmul_add c x y)
  | _ + 1, (u1, u2), (v1, v2) => by
    change (add (scale c u1) (scale c v1), add (scale c u2) (scale c v2)) =
           (scale c (add u1 v1), scale c (add u2 v2))
    rw [scale_add c u1 v1, scale_add c u2 v2]

theorem scale_sub (c : Int) : ∀ {d : Nat} (u v : HFunc d),
    sub (scale c u) (scale c v) = scale c (sub u v)
  | 0, x, y => _root_.Eq.symm (zmul_sub c x y)
  | _ + 1, (u1, u2), (v1, v2) => by
    change (sub (scale c u1) (scale c v1), sub (scale c u2) (scale c v2)) =
           (scale c (sub u1 v1), scale c (sub u2 v2))
    rw [scale_sub c u1 v1, scale_sub c u2 v2]

theorem add_add_sub : ∀ {d : Nat} (f g : HFunc d),
    add (add f g) (sub f g) = scale 2 f
  | 0, a, b => by
    change (a + b) + (a - b) = 2 * a
    have h2 : (2 : Int) * a = a + a := by
      have h : (2 : Int) = 1 + 1 := rfl
      rw [h, zadd_mul, zone_mul]
    rw [h2, zsub_eq_add_neg, zadd_assoc a b (a + -b), zadd_comm b (a + -b),
        zadd_assoc a (-b) b, zadd_left_neg, zadd_zero]
  | _ + 1, (f1, g1), (f2, g2) => by
    change (add (add f1 f2) (sub f1 f2), add (add g1 g2) (sub g1 g2)) = (scale 2 f1, scale 2 g1)
    rw [add_add_sub f1 f2, add_add_sub g1 g2]

theorem sub_add_sub : ∀ {d : Nat} (f g : HFunc d),
    sub (add f g) (sub f g) = scale 2 g
  | 0, a, b => by
    change (a + b) - (a - b) = 2 * b
    have h2 : (2 : Int) * b = b + b := by
      have h : (2 : Int) = 1 + 1 := rfl
      rw [h, zadd_mul, zone_mul]
    rw [h2, zsub_eq_add_neg, zsub_eq_add_neg, zneg_add, zneg_neg,
        zadd_assoc a b (-a + b), ← zadd_assoc b (-a) b, zadd_comm b (-a),
        zadd_assoc (-a) b b, ← zadd_assoc a (-a) (b + b), zadd_right_neg, zzero_add]
  | _ + 1, (f1, g1), (f2, g2) => by
    change (sub (add f1 f2) (sub f1 f2), sub (add g1 g2) (sub g1 g2)) = (scale 2 f2, scale 2 g2)
    rw [sub_add_sub f1 f2, sub_add_sub g1 g2]

private theorem add_interchange : ∀ {d : Nat} (a b c e : HFunc d),
    add (add a b) (add c e) = add (add a c) (add b e)
  | 0, x1, x2, x3, x4 => by
    change (x1 + x2) + (x3 + x4) = (x1 + x3) + (x2 + x4)
    rw [zadd_assoc x1 x2 (x3 + x4), ← zadd_assoc x2 x3 x4, zadd_comm x2 x3,
        zadd_assoc x3 x2 x4, ← zadd_assoc x1 x3 (x2 + x4)]
  | _ + 1, (a1, a2), (b1, b2), (c1, c2), (e1, e2) => by
    change (add (add a1 b1) (add c1 e1), add (add a2 b2) (add c2 e2)) =
           (add (add a1 c1) (add b1 e1), add (add a2 c2) (add b2 e2))
    rw [add_interchange a1 b1 c1 e1, add_interchange a2 b2 c2 e2]

private theorem sub_add_interchange : ∀ {d : Nat} (a b c e : HFunc d),
    sub (add a b) (add c e) = add (sub a c) (sub b e)
  | 0, x1, x2, x3, x4 => by
    change (x1 + x2) - (x3 + x4) = (x1 - x3) + (x2 - x4)
    rw [zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg, zneg_add,
        zadd_assoc x1 x2 (-x3 + -x4), ← zadd_assoc x2 (-x3) (-x4),
        zadd_comm x2 (-x3), zadd_assoc (-x3) x2 (-x4), ← zadd_assoc x1 (-x3) (x2 + -x4)]
  | _ + 1, (a1, a2), (b1, b2), (c1, c2), (e1, e2) => by
    change (sub (add a1 b1) (add c1 e1), sub (add a2 b2) (add c2 e2)) =
           (add (sub a1 c1) (sub b1 e1), add (sub a2 c2) (sub b2 e2))
    rw [sub_add_interchange a1 b1 c1 e1, sub_add_interchange a2 b2 c2 e2]

private theorem add_sub_interchange : ∀ {d : Nat} (a b c e : HFunc d),
    add (sub a b) (sub c e) = sub (add a c) (add b e)
  | 0, x1, x2, x3, x4 => by
    change (x1 - x2) + (x3 - x4) = (x1 + x3) - (x2 + x4)
    rw [zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg, zneg_add,
        zadd_assoc x1 (-x2) (x3 + -x4), ← zadd_assoc (-x2) x3 (-x4),
        zadd_comm (-x2) x3, zadd_assoc x3 (-x2) (-x4), ← zadd_assoc x1 x3 (-x2 + -x4)]
  | _ + 1, (a1, a2), (b1, b2), (c1, c2), (e1, e2) => by
    change (add (sub a1 b1) (sub c1 e1), add (sub a2 b2) (sub c2 e2)) =
           (sub (add a1 c1) (add b1 e1), sub (add a2 c2) (add b2 e2))
    rw [add_sub_interchange a1 b1 c1 e1, add_sub_interchange a2 b2 c2 e2]

private theorem sub_sub_interchange : ∀ {d : Nat} (a b c e : HFunc d),
    sub (sub a b) (sub c e) = sub (sub a c) (sub b e)
  | 0, x1, x2, x3, x4 => by
    change (x1 - x2) - (x3 - x4) = (x1 - x3) - (x2 - x4)
    rw [zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg,
        zneg_add, zneg_neg, zneg_add, zneg_neg,
        zadd_assoc x1 (-x2) (-x3 + x4), ← zadd_assoc (-x2) (-x3) x4,
        zadd_comm (-x2) (-x3), zadd_assoc (-x3) (-x2) x4, ← zadd_assoc x1 (-x3) (-x2 + x4)]
  | _ + 1, (a1, a2), (b1, b2), (c1, c2), (e1, e2) => by
    change (sub (sub a1 b1) (sub c1 e1), sub (sub a2 b2) (sub c2 e2)) =
           (sub (sub a1 c1) (sub b1 e1), sub (sub a2 c2) (sub b2 e2))
    rw [sub_sub_interchange a1 b1 c1 e1, sub_sub_interchange a2 b2 c2 e2]

theorem wht_add : ∀ {d : Nat} (f g : HFunc d),
    wht (add f g) = add (wht f) (wht g)
  | 0, _, _ => rfl
  | _ + 1, (f1, g1), (f2, g2) => by
    change (add (wht (add f1 f2)) (wht (add g1 g2)), sub (wht (add f1 f2)) (wht (add g1 g2))) =
           (add (add (wht f1) (wht g1)) (add (wht f2) (wht g2)),
            add (sub (wht f1) (wht g1)) (sub (wht f2) (wht g2)))
    rw [wht_add f1 f2, wht_add g1 g2, add_interchange, sub_add_interchange]

theorem wht_sub : ∀ {d : Nat} (f g : HFunc d),
    wht (sub f g) = sub (wht f) (wht g)
  | 0, _, _ => rfl
  | _ + 1, (f1, g1), (f2, g2) => by
    change (add (wht (sub f1 f2)) (wht (sub g1 g2)), sub (wht (sub f1 f2)) (wht (sub g1 g2))) =
           (sub (add (wht f1) (wht g1)) (add (wht f2) (wht g2)),
            sub (sub (wht f1) (wht g1)) (sub (wht f2) (wht g2)))
    rw [wht_sub f1 f2, wht_sub g1 g2, add_sub_interchange, sub_sub_interchange]

/-- Exact Walsh–Hadamard Involution over `ℤ`: `wht (wht f) = 2^d • f`. -/
theorem wht_involution : ∀ {d : Nat} (f : HFunc d),
    wht (wht f) = scale (pow2Int d) f
  | 0, a => _root_.Eq.symm (zone_mul a)
  | d + 1, (f, g) => by
    change (add (wht (add (wht f) (wht g))) (wht (sub (wht f) (wht g))),
            sub (wht (add (wht f) (wht g))) (wht (sub (wht f) (wht g)))) =
           (scale (2 * pow2Int d) f, scale (2 * pow2Int d) g)
    rw [wht_add, wht_sub, wht_involution f, wht_involution g,
        scale_add, scale_sub, scale_add, scale_sub,
        add_add_sub, sub_add_sub, scale_scale, scale_scale, zmul_comm (pow2Int d) 2]

private theorem dot_polarization : ∀ {d : Nat} (f1 g1 f2 g2 : HFunc d),
    dot (add f1 g1) (add f2 g2) + dot (sub f1 g1) (sub f2 g2) =
    2 * (dot f1 f2 + dot g1 g2)
  | 0, a, b, c, e => by
    change (a + b) * (c + e) + (a - b) * (c - e) = 2 * (a * c + b * e)
    have h2 : (2 : Int) * (a * c + b * e) = (a * c + b * e) + (a * c + b * e) := by
      have h : (2 : Int) = 1 + 1 := rfl
      rw [h, zadd_mul, zone_mul]
    rw [zadd_mul, zmul_add, zmul_add, zsub_mul, zmul_sub, zmul_sub, h2]
    let ac := a * c; let ae := a * e; let bc := b * c; let be := b * e
    change ((ac + ae) + (bc + be)) + ((ac - ae) - (bc - be)) = (ac + be) + (ac + be)
    rw [zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg, zneg_add, zneg_neg]
    have hc1 : ae + (-ae) = 0 := zadd_right_neg ae
    have hc2 : bc + (-bc) = 0 := zadd_right_neg bc
    calc
      ((ac + ae) + (bc + be)) + ((ac + -ae) + (-bc + be))
        = ((ac + ac) + (ae + -ae)) + ((be + be) + (bc + -bc)) := by
            have hL : (ac + ae) + (ac + -ae) = (ac + ac) + (ae + -ae) := by
              rw [zadd_assoc ac ae (ac + -ae), ← zadd_assoc ae ac (-ae), zadd_comm ae ac,
                  zadd_assoc ac ae (-ae), ← zadd_assoc ac ac (ae + -ae)]
            have hR : (bc + be) + (-bc + be) = (be + be) + (bc + -bc) := by
              rw [zadd_comm bc be, zadd_comm (-bc) be, zadd_assoc be bc (be + -bc),
                  ← zadd_assoc bc be (-bc), zadd_comm bc be, zadd_assoc be bc (-bc),
                  ← zadd_assoc be be (bc + -bc)]
            rw [zadd_assoc (ac + ae) (bc + be) ((ac + -ae) + (-bc + be)),
                ← zadd_assoc (bc + be) (ac + -ae) (-bc + be),
                zadd_comm (bc + be) (ac + -ae),
                zadd_assoc (ac + -ae) (bc + be) (-bc + be),
                ← zadd_assoc (ac + ae) (ac + -ae) ((bc + be) + (-bc + be)),
                hL, hR]
      _ = (ac + ac) + (be + be) := by rw [hc1, hc2, zadd_zero, zadd_zero]
      _ = (ac + be) + (ac + be) := by
            rw [zadd_assoc ac ac (be + be), ← zadd_assoc ac be be, zadd_comm ac be,
                zadd_assoc be ac be, ← zadd_assoc ac be (ac + be), zadd_comm ac be]
  | _ + 1, (a1, a2), (b1, b2), (c1, c2), (e1, e2) => by
    change (dot (add a1 b1) (add c1 e1) + dot (add a2 b2) (add c2 e2)) +
           (dot (sub a1 b1) (sub c1 e1) + dot (sub a2 b2) (sub c2 e2)) =
           2 * ((dot a1 c1 + dot a2 c2) + (dot b1 e1 + dot b2 e2))
    have ih1 := dot_polarization a1 b1 c1 e1
    have ih2 := dot_polarization a2 b2 c2 e2
    let p1 := dot (add a1 b1) (add c1 e1); let p2 := dot (add a2 b2) (add c2 e2)
    let q1 := dot (sub a1 b1) (sub c1 e1); let q2 := dot (sub a2 b2) (sub c2 e2)
    change (p1 + p2) + (q1 + q2) = 2 * ((dot a1 c1 + dot a2 c2) + (dot b1 e1 + dot b2 e2))
    have hrearr : (p1 + p2) + (q1 + q2) = (p1 + q1) + (p2 + q2) := by
      rw [zadd_assoc p1 p2 (q1 + q2), ← zadd_assoc p2 q1 q2, zadd_comm p2 q1,
          zadd_assoc q1 p2 q2, ← zadd_assoc p1 q1 (p2 + q2)]
    have hrearrR : (dot a1 c1 + dot a2 c2) + (dot b1 e1 + dot b2 e2) =
                   (dot a1 c1 + dot b1 e1) + (dot a2 c2 + dot b2 e2) := by
      rw [zadd_assoc (dot a1 c1) (dot a2 c2), ← zadd_assoc (dot a2 c2) (dot b1 e1),
          zadd_comm (dot a2 c2) (dot b1 e1), zadd_assoc (dot b1 e1) (dot a2 c2),
          ← zadd_assoc (dot a1 c1) (dot b1 e1)]
    rw [hrearr, ih1, ih2, hrearrR, ← zmul_add]

/-- Discrete Walsh–Hadamard Plancherel Orthogonality over `ℤ` (Pillar 8):
    `⟨wht f, wht g⟩ = 2^d * ⟨f, g⟩` without `L²(ℝ^d)` or `ℂ`! -/
theorem wht_plancherel : ∀ {d : Nat} (f g : HFunc d),
    dot (wht f) (wht g) = pow2Int d * dot f g
  | 0, a, b => _root_.Eq.symm (zone_mul (a * b))
  | d + 1, (f1, g1), (f2, g2) => by
    change dot (add (wht f1) (wht g1)) (add (wht f2) (wht g2)) +
           dot (sub (wht f1) (wht g1)) (sub (wht f2) (wht g2)) =
           (2 * pow2Int d) * (dot f1 f2 + dot g1 g2)
    rw [dot_polarization (wht f1) (wht g1) (wht f2) (wht g2),
        wht_plancherel f1 f2, wht_plancherel g1 g2, ← zmul_add, ← zmul_assoc]

/-- Discrete Walsh–Hadamard Parseval Energy Identity over `ℤ` (Pillar 8):
    `‖wht f‖² = 2^d * ‖f‖²`. -/
theorem wht_parseval {d : Nat} (f : HFunc d) :
    energy (wht f) = pow2Int d * energy f :=
  wht_plancherel f f

end HFunc

end AtomicDiscrete
