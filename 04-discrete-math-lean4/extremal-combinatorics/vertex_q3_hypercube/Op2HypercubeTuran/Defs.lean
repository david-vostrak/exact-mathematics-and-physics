-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# OP-2 Shared Frozen Definitions: Hypercube Turán Flag-Algebra SOS & Orbit Verification

Self-contained, zero-`Mathlib`, zero-`Classical.choice`, zero-`native_decide` Lean 4.34.1
foundation for:
  1. Vertex-`Q_3`-free subsets of `Q_n` (`π_v(Q_3)`) at level `Q_4` (380 `B_4`-orbits).
  2. Shared hypercube definitions (`CubeVert`, `flipCoord`, `QVertexSubset`, `IsQ3VertexFree`;
     additional edge-subgraph definitions are retained only as unused shared definitions).
  3. Exact integer `L D L^T` positive-semidefinite certificate engine (`LdlCert`, `EncCert`):
     binary-compatible zigzag-encoded `LDL^T` certificate record.
-/

namespace Op2HypercubeTuran

/-! ## Section 1: Exact Finite Integer Sums & Algebraic Helpers -/

def fsum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => fsum n f + f n

theorem fsum_succ (n : Nat) (f : Nat → Int) : fsum (n + 1) f = fsum n f + f n := rfl

theorem fsum_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    fsum n f = fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fsum_succ, fsum_succ, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem fsum_eq_zero (n : Nat) (f : Nat → Int) (h : ∀ k, f k = 0) : fsum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum_succ, ih, h n]; rfl

theorem fsum_add (n : Nat) (f g : Nat → Int) :
    fsum n (fun k => f k + g k) = fsum n f + fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum_succ, fsum_succ, fsum_succ, ih]; omega

theorem fsum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    c * fsum n f = fsum n (fun k => c * f k) := by
  induction n with
  | zero => exact Int.mul_zero c
  | succ n ih => rw [fsum_succ, fsum_succ, Int.mul_add, ih]

theorem fsum_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    fsum n f * c = fsum n (fun k => f k * c) := by
  induction n with
  | zero => exact Int.zero_mul c
  | succ n ih => rw [fsum_succ, fsum_succ, Int.add_mul, ih]

theorem fsum_swap (m n : Nat) (f : Nat → Nat → Int) :
    fsum m (fun i => fsum n (fun j => f i j)) = fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero => exact (fsum_eq_zero n _ (fun _ => rfl)).symm
  | succ m ih =>
    show fsum m (fun i => fsum n (fun j => f i j)) + fsum n (fun j => f m j) = _
    rw [ih, ← fsum_add]
    rfl

theorem fsum_nonneg (n : Nat) (f : Nat → Int) (h : ∀ k, k < n → 0 ≤ f k) : 0 ≤ fsum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    rw [fsum_succ]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    omega

theorem fsum_shift (n : Nat) (f : Nat → Int) :
    fsum (n + 1) f = f 0 + fsum n (fun k => f (k + 1)) := by
  induction n with
  | zero => show (0 : Int) + f 0 = f 0 + 0; omega
  | succ n ih =>
    show fsum (n + 1) f + f (n + 1) = f 0 + (fsum n (fun k => f (k + 1)) + f (n + 1))
    rw [ih]; omega

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem le_of_mul_pos_left (c a b : Int) (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hgt : c * b < c * a := Int.mul_lt_mul_of_pos_left hlt hc
    omega

theorem mul3_swap (x d y : Int) : x * d * y = y * d * x := by
  rw [Int.mul_comm x d, Int.mul_assoc d x y, Int.mul_comm x y, ← Int.mul_assoc d y x,
    Int.mul_comm d y]

theorem mul5_regroup (l d l' x x' : Int) : l * d * l' * x * x' = d * (l * x) * (l' * x') := by
  ac_rfl

/-! ## Section 2: Exact Integer `L D L^T` & Zigzag Bit-Packed `EncCert` SOS Engine -/

def lget : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => lget l n

def rget : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, n + 1 => rget rs n

def ent (M : List (List Int)) (i j : Nat) : Int := lget (rget M i) j

def symEnt (M : List (List Int)) (i j : Nat) : Int :=
  if j ≤ i then ent M i j else ent M j i

def qf (m : Nat) (M : Nat → Nat → Int) (x : Nat → Int) : Int :=
  fsum m (fun i => fsum m (fun j => M i j * x i * x j))

def dot3 : List Int → List Int → List Int → Int
  | a :: as, d :: ds, b :: bs => a * d * b + dot3 as ds bs
  | _, _, _ => 0

theorem dot3_eq_fsum : ∀ (D li lj : List Int),
    dot3 li D lj = fsum D.length (fun k => lget li k * lget D k * lget lj k)
  | [], li, lj => by cases li <;> cases lj <;> rfl
  | d :: ds, li, lj => by
    rw [show (d :: ds).length = ds.length + 1 from rfl, fsum_shift]
    cases li with
    | nil =>
      show (0 : Int) = 0 * d * lget lj 0 + fsum ds.length (fun k => 0 * lget ds k * lget lj (k + 1))
      rw [fsum_eq_zero ds.length _ (fun k => by rw [Int.zero_mul, Int.zero_mul])]
      rw [Int.zero_mul, Int.zero_mul]; rfl
    | cons a as =>
      cases lj with
      | nil =>
        show (0 : Int) = a * d * 0 + fsum ds.length (fun k => lget as k * lget ds k * 0)
        rw [fsum_eq_zero ds.length _ (fun k => by rw [Int.mul_zero])]
        rw [Int.mul_zero]; rfl
      | cons b bs =>
        show a * d * b + dot3 as ds bs =
          a * d * b + fsum ds.length (fun k => lget as k * lget ds k * lget bs k)
        rw [dot3_eq_fsum ds as bs]

def intBeq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

theorem intBeq_sound : ∀ a b : Int, intBeq a b = true → a = b
  | Int.ofNat a, Int.ofNat b, h => by rw [Nat.eq_of_beq_eq_true h]
  | Int.negSucc a, Int.negSucc b, h => by rw [Nat.eq_of_beq_eq_true h]
  | Int.ofNat _, Int.negSucc _, h => by simp [intBeq] at h
  | Int.negSucc _, Int.ofNat _, h => by simp [intBeq] at h

def nonnegAll : List Int → Bool
  | [] => true
  | Int.ofNat _ :: l => nonnegAll l
  | Int.negSucc _ :: _ => false

theorem nonnegAll_sound : ∀ (l : List Int), nonnegAll l = true → ∀ k, 0 ≤ lget l k
  | [], _, _ => Int.le_refl 0
  | Int.ofNat n :: l, h, k => by
    cases k with
    | zero => exact Int.natCast_nonneg n
    | succ k => exact nonnegAll_sound l h k
  | Int.negSucc _ :: _, h, _ => by simp [nonnegAll] at h

def chkRow (S : Int) (li D : List Int) : List Int → List (List Int) → Bool
  | [], _ => true
  | q :: qs, lj :: ls => intBeq (S * q) (dot3 li D lj) && chkRow S li D qs ls
  | _ :: _, [] => false

theorem chkRow_sound (S : Int) (li D : List Int) : ∀ (qi : List Int) (ls : List (List Int)),
    chkRow S li D qi ls = true → ∀ j, j < qi.length → S * lget qi j = dot3 li D (rget ls j)
  | [], _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | _ :: _, [], h, _, _ => by simp [chkRow] at h
  | q :: qs, lj :: ls, h, j, hj => by
    simp only [chkRow, Bool.and_eq_true] at h
    cases j with
    | zero => exact intBeq_sound _ _ h.1
    | succ j =>
      simp only [List.length_cons] at hj
      exact chkRow_sound S li D qs ls h.2 j (by omega)

def chkRows (S : Int) (D : List Int) (Lall : List (List Int)) :
    Nat → List (List Int) → List (List Int) → Bool
  | _, [], _ => true
  | i, qi :: qs, li :: ls =>
    Nat.beq qi.length (i + 1) && chkRow S li D qi Lall && chkRows S D Lall (i + 1) qs ls
  | _, _ :: _, [] => false

theorem chkRows_sound (S : Int) (D : List Int) (Lall : List (List Int)) :
    ∀ (Q Lr : List (List Int)) (i0 : Nat), chkRows S D Lall i0 Q Lr = true →
    ∀ i, i < Q.length →
      ∀ j, j ≤ i0 + i → S * lget (rget Q i) j = dot3 (rget Lr i) D (rget Lall j)
  | [], _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | _ :: _, [], _, h, _, _ => by simp [chkRows] at h
  | qi :: qs, li :: ls, i0, h, i, hi => by
    simp only [chkRows, Bool.and_eq_true] at h
    have hlen : qi.length = i0 + 1 := Nat.eq_of_beq_eq_true h.1.1
    cases i with
    | zero =>
      intro j hj
      exact chkRow_sound S li D qi Lall h.1.2 j (by omega)
    | succ i =>
      intro j hj
      simp only [List.length_cons] at hi
      exact chkRows_sound S D Lall qs ls (i0 + 1) h.2 i (by omega) j (by omega)

structure LdlCert where
  S : Nat
  D : List Int
  L : List (List Int)
  Q : List (List Int)

def LdlCert.check (c : LdlCert) : Bool :=
  Nat.ble 1 c.S && nonnegAll c.D && chkRows (c.S : Int) c.D c.L 0 c.Q c.L

def LdlCert.dim (c : LdlCert) : Nat := c.Q.length
def LdlCert.rank (c : LdlCert) : Nat := c.D.length

def LdlCert.lin (c : LdlCert) (x : Nat → Int) (k : Nat) : Int :=
  fsum c.dim (fun i => ent c.L i k * x i)

theorem LdlCert.S_pos (c : LdlCert) (h : c.check = true) : (0 : Int) < (c.S : Int) := by
  simp only [LdlCert.check, Bool.and_eq_true] at h
  have h1 : 1 ≤ c.S := Nat.le_of_ble_eq_true h.1.1
  omega

theorem LdlCert.D_nonneg (c : LdlCert) (h : c.check = true) (k : Nat) : 0 ≤ lget c.D k := by
  simp only [LdlCert.check, Bool.and_eq_true] at h
  exact nonnegAll_sound c.D h.1.2 k

theorem LdlCert.lower_entry_sound (c : LdlCert) (h : c.check = true) (i j : Nat)
    (hi : i < c.dim) (hji : j ≤ i) :
    (c.S : Int) * ent c.Q i j = fsum c.rank (fun k => ent c.L i k * lget c.D k * ent c.L j k) := by
  simp only [LdlCert.check, Bool.and_eq_true] at h
  have e := chkRows_sound (c.S : Int) c.D c.L c.Q c.L 0 h.2 i hi j (by omega)
  unfold ent
  rw [e, dot3_eq_fsum]
  rfl

theorem LdlCert.entry_sound (c : LdlCert) (h : c.check = true) (i j : Nat)
    (hi : i < c.dim) (hj : j < c.dim) :
    (c.S : Int) * symEnt c.Q i j =
      fsum c.rank (fun k => ent c.L i k * lget c.D k * ent c.L j k) := by
  unfold symEnt
  by_cases hji : j ≤ i
  · simp only [hji, ↓reduceIte]
    exact c.lower_entry_sound h i j hi hji
  · simp only [hji, ↓reduceIte]
    rw [c.lower_entry_sound h j i hj (by omega)]
    exact fsum_congr _ _ _ (fun k _ => mul3_swap _ _ _)

theorem LdlCert.sos_identity (c : LdlCert) (h : c.check = true) (x : Nat → Int) :
    (c.S : Int) * qf c.dim (symEnt c.Q) x =
      fsum c.rank (fun k => lget c.D k * (c.lin x k * c.lin x k)) := by
  have stepA : (c.S : Int) * qf c.dim (symEnt c.Q) x =
      fsum c.dim (fun i => fsum c.dim (fun j => fsum c.rank (fun k =>
        ent c.L i k * lget c.D k * ent c.L j k * x i * x j))) := by
    unfold qf
    rw [fsum_mul_left]
    apply fsum_congr; intro i hi
    rw [fsum_mul_left]
    apply fsum_congr; intro j hj
    rw [← Int.mul_assoc, ← Int.mul_assoc, c.entry_sound h i j hi hj, fsum_mul_right,
      fsum_mul_right]
  have stepB : fsum c.dim (fun i => fsum c.dim (fun j => fsum c.rank (fun k =>
        ent c.L i k * lget c.D k * ent c.L j k * x i * x j))) =
      fsum c.rank (fun k => fsum c.dim (fun i => fsum c.dim (fun j =>
        ent c.L i k * lget c.D k * ent c.L j k * x i * x j))) := by
    rw [fsum_congr c.dim _ (fun i => fsum c.rank (fun k => fsum c.dim (fun j =>
        ent c.L i k * lget c.D k * ent c.L j k * x i * x j)))
      (fun i _ => fsum_swap c.dim c.rank (fun j k =>
        ent c.L i k * lget c.D k * ent c.L j k * x i * x j))]
    exact fsum_swap c.dim c.rank (fun i k => fsum c.dim (fun j =>
        ent c.L i k * lget c.D k * ent c.L j k * x i * x j))
  rw [stepA, stepB]
  apply fsum_congr; intro k _
  unfold LdlCert.lin
  have stepC : fsum c.dim (fun i => fsum c.dim (fun j =>
        ent c.L i k * lget c.D k * ent c.L j k * x i * x j)) =
      fsum c.dim (fun i => (lget c.D k * (ent c.L i k * x i)) *
        fsum c.dim (fun j => ent c.L j k * x j)) := by
    apply fsum_congr; intro i _
    rw [fsum_mul_left]
    apply fsum_congr; intro j _
    exact mul5_regroup _ _ _ _ _
  rw [stepC, ← fsum_mul_right, ← fsum_mul_left, Int.mul_assoc]

theorem LdlCert.psd (c : LdlCert) (h : c.check = true) (x : Nat → Int) :
    0 ≤ qf c.dim (symEnt c.Q) x := by
  have hS := c.S_pos h
  have hsum : 0 ≤ (c.S : Int) * qf c.dim (symEnt c.Q) x := by
    rw [c.sos_identity h x]
    apply fsum_nonneg; intro k _
    exact Int.mul_nonneg (c.D_nonneg h k) (sq_nonneg _)
  exact le_of_mul_pos_left (c.S : Int) 0 _ hS (by rw [Int.mul_zero]; exact hsum)

def zz (z : Nat) : Int :=
  cond (Nat.beq (z &&& 1) 0) (Int.ofNat (z >>> 1)) (Int.negSucc (z >>> 1))

def decRow (W mask : Nat) : Nat → Nat → List Int
  | 0, _ => []
  | c + 1, n => zz (n &&& mask) :: decRow W mask c (n >>> W)

def decRows (W mask : Nat) : Nat → List Nat → List (List Int)
  | _, [] => []
  | i, r :: rs => decRow W mask (i + 1) r :: decRows W mask (i + 1) rs

/-- Zigzag bit-packed lower-triangular integer `L D L^T` certificate. -/
structure EncCert where
  W : Nat
  S : Nat
  dim : Nat
  D : Nat
  L : List Nat
  Q : List Nat

def EncCert.toCert (e : EncCert) : LdlCert where
  S := e.S
  D := decRow e.W (2 ^ e.W - 1) e.dim e.D
  L := decRows e.W (2 ^ e.W - 1) 0 e.L
  Q := decRows e.W (2 ^ e.W - 1) 0 e.Q

def EncCert.check (e : EncCert) : Bool := e.toCert.check

theorem EncCert.sos_identity (e : EncCert) (h : e.check = true) (x : Nat → Int) :
    (e.toCert.S : Int) * qf e.toCert.dim (symEnt e.toCert.Q) x =
      fsum e.toCert.rank (fun k => lget e.toCert.D k * (e.toCert.lin x k * e.toCert.lin x k)) :=
  e.toCert.sos_identity h x

theorem EncCert.psd (e : EncCert) (h : e.check = true) (x : Nat → Int) :
    0 ≤ qf e.toCert.dim (symEnt e.toCert.Q) x :=
  e.toCert.psd h x

def zrow : List Nat → List Int
  | [] => []
  | z :: zs => zz z :: zrow zs

def zrows : List (List Nat) → List (List Int)
  | [] => []
  | r :: rs => zrow r :: zrows rs

/-- Zigzag Nat-list lower-triangular integer `L D L^T` certificate. -/
structure ZCert where
  S : Nat
  D : List Nat
  L : List (List Nat)
  Q : List (List Nat)

def ZCert.toCert (z : ZCert) : LdlCert where
  S := z.S
  D := zrow z.D
  L := zrows z.L
  Q := zrows z.Q

def ZCert.check (z : ZCert) : Bool := z.toCert.check

theorem ZCert.sos_identity (z : ZCert) (h : z.check = true) (x : Nat → Int) :
    (z.toCert.S : Int) * qf z.toCert.dim (symEnt z.toCert.Q) x =
      fsum z.toCert.rank (fun k => lget z.toCert.D k * (z.toCert.lin x k * z.toCert.lin x k)) :=
  z.toCert.sos_identity h x

theorem ZCert.psd (z : ZCert) (h : z.check = true) (x : Nat → Int) :
    0 ≤ qf z.toCert.dim (symEnt z.toCert.Q) x :=
  z.toCert.psd h x

/-! ## Section 3: Hypercube `Q_n` Vertex & Edge Subgraph Definitions (All-`n`) -/

abbrev CubeVert (n : Nat) := Fin n → Bool

def flipCoord {n : Nat} (v : CubeVert n) (a : Fin n) : CubeVert n :=
  fun i => if i = a then !v i else v i

/-- Vertex subset of `Q_n` (for vertex Turán problems such as `π_v(Q_3)`). -/
structure QVertexSubset (n : Nat) where
  mem : CubeVert n → Bool

/-- A vertex subset of `Q_n` is `Q_3`-free if no 3-dimensional subcube has all 8 vertices present. -/
def IsQ3VertexFree {n : Nat} (S : QVertexSubset n) : Prop :=
  ∀ (v : CubeVert n) (a b c : Fin n), a ≠ b → a ≠ c → b ≠ c →
    ¬ (S.mem v = true ∧
       S.mem (flipCoord v a) = true ∧
       S.mem (flipCoord v b) = true ∧
       S.mem (flipCoord (flipCoord v a) b) = true ∧
       S.mem (flipCoord v c) = true ∧
       S.mem (flipCoord (flipCoord v a) c) = true ∧
       S.mem (flipCoord (flipCoord v b) c) = true ∧
       S.mem (flipCoord (flipCoord (flipCoord v a) b) c) = true)

/-- Edge subgraph of `Q_n` (retained shared definition; unused in the vertex-`Q_3` proof). -/
structure QEdgeSubgraph (n : Nat) where
  hasEdge : CubeVert n → Fin n → Bool
  symm : ∀ (v : CubeVert n) (a : Fin n), hasEdge (flipCoord v a) a = hasEdge v a

/-- A subgraph of `Q_n` is `C_4`-free if no 2-face has all 4 edges present. -/
def IsC4Free {n : Nat} (H : QEdgeSubgraph n) : Prop :=
  ∀ (v : CubeVert n) (a b : Fin n), a ≠ b →
    ¬ (H.hasEdge v a = true ∧
       H.hasEdge v b = true ∧
       H.hasEdge (flipCoord v a) b = true ∧
       H.hasEdge (flipCoord v b) a = true)

/-! ## Section 4: Concrete `Q_4` Vertex-Subset Bitmasks & `B_4` Action (Order 384) -/

/-- The 8 `Q_3`-facets of `Q_4` as 16-bit vertex masks. -/
def q3FacetsQ4 : List Nat :=
  [0x5555, 0xAAAA, 0x3333, 0xCCCC, 0x0F0F, 0xF0F0, 0x00FF, 0xFF00]

/-- `true` iff 16-bit vertex mask `m < 65536` contains no full `Q_3`-facet of `Q_4`. -/
def isQ3FreeQ4 (m : Nat) : Bool :=
  (m &&& 0x5555) != 0x5555 &&
  (m &&& 0xAAAA) != 0xAAAA &&
  (m &&& 0x3333) != 0x3333 &&
  (m &&& 0xCCCC) != 0xCCCC &&
  (m &&& 0x0F0F) != 0x0F0F &&
  (m &&& 0xF0F0) != 0xF0F0 &&
  (m &&& 0x00FF) != 0x00FF &&
  (m &&& 0xFF00) != 0xFF00

def popcount16 (m : Nat) : Nat :=
  let b (k : Nat) := (m >>> k) &&& 1
  b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 +
  b 8 + b 9 + b 10 + b 11 + b 12 + b 13 + b 14 + b 15

/-- All 24 permutations of `{0,1,2,3}` (for `S_4` inside `B_4 = Z_2^4 ⋊ S_4`). -/
def s4Perm (p : Nat) : Nat × Nat × Nat × Nat :=
  match p with
  | 0  => (0, 1, 2, 3) | 1  => (0, 1, 3, 2) | 2  => (0, 2, 1, 3) | 3  => (0, 2, 3, 1)
  | 4  => (0, 3, 1, 2) | 5  => (0, 3, 2, 1) | 6  => (1, 0, 2, 3) | 7  => (1, 0, 3, 2)
  | 8  => (1, 2, 0, 3) | 9  => (1, 2, 3, 0) | 10 => (1, 3, 0, 2) | 11 => (1, 3, 2, 0)
  | 12 => (2, 0, 1, 3) | 13 => (2, 0, 3, 1) | 14 => (2, 1, 0, 3) | 15 => (2, 1, 3, 0)
  | 16 => (2, 3, 0, 1) | 17 => (2, 3, 1, 0) | 18 => (3, 0, 1, 2) | 19 => (3, 0, 2, 1)
  | 20 => (3, 1, 0, 2) | 21 => (3, 1, 2, 0) | 22 => (3, 2, 0, 1) | _  => (3, 2, 1, 0)

/-- Image of a vertex `v < 16` under `g < 384` in `B_4` (`flips = g / 24`, `perm = g % 24`). -/
def b4ActVert (g v : Nat) : Nat :=
  let fl := g / 24
  let (p0, p1, p2, p3) := s4Perm (g % 24)
  let b0 := ((v >>> p0) &&& 1) ^^^ ((fl >>> 0) &&& 1)
  let b1 := ((v >>> p1) &&& 1) ^^^ ((fl >>> 1) &&& 1)
  let b2 := ((v >>> p2) &&& 1) ^^^ ((fl >>> 2) &&& 1)
  let b3 := ((v >>> p3) &&& 1) ^^^ ((fl >>> 3) &&& 1)
  b0 ||| (b1 <<< 1) ||| (b2 <<< 2) ||| (b3 <<< 3)

/-- Action of `g < 384` in `B_4` on a 16-bit vertex subset mask `m < 65536` (hoisted `s4Perm` for fast kernel eval). -/
def b4ActMask (g m : Nat) : Nat :=
  let fl := g / 24
  let (p0, p1, p2, p3) := s4Perm (g % 24)
  let f0 := fl &&& 1
  let f1 := (fl >>> 1) &&& 1
  let f2 := (fl >>> 2) &&& 1
  let f3 := (fl >>> 3) &&& 1
  let actV (v : Nat) : Nat :=
    (((v >>> p0) &&& 1) ^^^ f0) |||
    ((((v >>> p1) &&& 1) ^^^ f1) <<< 1) |||
    ((((v >>> p2) &&& 1) ^^^ f2) <<< 2) |||
    ((((v >>> p3) &&& 1) ^^^ f3) <<< 3)
  let step (v : Nat) := if ((m >>> v) &&& 1) == 1 then 1 <<< actV v else 0
  step 0 ||| step 1 ||| step 2 ||| step 3 |||
  step 4 ||| step 5 ||| step 6 ||| step 7 |||
  step 8 ||| step 9 ||| step 10 ||| step 11 |||
  step 12 ||| step 13 ||| step 14 ||| step 15

/-- Interface record for a finite-`n` flag-algebra density upper bound (Cauchy–Schwarz lifting target). -/
structure FiniteFlagBoundSpec where
  levelDim : Nat
  numBlocks : Nat
  boundNum : Nat
  boundDen : Nat
  hDenPos : 0 < boundDen

end Op2HypercubeTuran
