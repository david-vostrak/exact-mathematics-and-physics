-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import UniversalExpander.Rat
import UniversalExpander.QuadExt

/-!
# Choice-Free Finite Simple `d`-Regular Graphs, Operators, BFS Shells & Constructive Sort

Core graph-theoretic definitions over `Fin n`:
- `RegGraph n d`: finite simple undirected `d`-regular graphs
- Adjacency operator, inner product, quadratic form, and Dirichlet energy over `Q` and `QuadExt q`
- Exact Laplacian identity: `Σ_{u~v} (f u - f v)^2 = 2 (d ‖f‖² - ⟨f, Af⟩)`
- Constructive BFS balls `Ball`, exact distance shells `Shell`, and Moore volume bound
- Constructive `FinPerm n`, sum reindexing under bijections, and constructive selection sort over `Q`
-/

namespace UniversalExpander

/-- A finite simple undirected `d`-regular graph on `n` vertices (`Fin n`). -/
structure RegGraph (n d : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false
  regular : ∀ u, sumFinInt n (fun v => if adj u v then 1 else 0) = (d : Int)

namespace RegGraph

variable {n d : Nat}

/-! ### Subsets, Cardinalities, Edge Counts, and Cuts -/

/-- Integer indicator of a vertex subset `S`. -/
@[inline] def indInt (S : Fin n → Bool) (u : Fin n) : Int :=
  if S u then 1 else 0

/-- Rational indicator of a vertex subset `S`. -/
@[inline] def indQ (S : Fin n → Bool) (u : Fin n) : Q :=
  if S u then 1 else 0

/-- Exact integer cardinality `|S|`. -/
def cardInt (S : Fin n → Bool) : Int :=
  sumFinInt n (indInt S)

/-- Exact rational cardinality `|S|`. -/
def cardQ (S : Fin n → Bool) : Q :=
  Q.ofInt (cardInt S)

/-- Complement of a vertex subset. -/
@[inline] def compl (S : Fin n → Bool) (u : Fin n) : Bool := !(S u)

/-- Exact integer directed edge count `e(S, T) = Σ_{u ∈ S, v ∈ T} A_{uv}`. -/
def edgeCountInt (G : RegGraph n d) (S T : Fin n → Bool) : Int :=
  sumFinInt n (fun u => sumFinInt n (fun v => if S u && T v && G.adj u v then 1 else 0))

/-- Exact rational directed edge count `e(S, T)`. -/
def edgeCountQ (G : RegGraph n d) (S T : Fin n → Bool) : Q :=
  Q.ofInt (edgeCountInt G S T)

/-- Exact integer cut size `e(S, S^c)` (number of undirected edges crossing the cut). -/
def cutEdgesInt (G : RegGraph n d) (S : Fin n → Bool) : Int :=
  edgeCountInt G S (compl S)

/-- Exact rational cut size `e(S, S^c)`. -/
def cutEdgesQ (G : RegGraph n d) (S : Fin n → Bool) : Q :=
  Q.ofInt (cutEdgesInt G S)

theorem cardInt_nonneg (S : Fin n → Bool) : 0 ≤ cardInt S :=
  SumFinInt.nonneg (fun u => by unfold indInt; split <;> omega)

theorem cardInt_le_n (S : Fin n → Bool) : cardInt S ≤ (n : Int) := by
  unfold cardInt
  have h1 : sumFinInt n (indInt S) ≤ sumFinInt n (fun _ => (1 : Int)) :=
    SumFinInt.le (fun u => by unfold indInt; split <;> omega)
  rw [SumFinInt.const, Int.mul_one] at h1
  exact h1

theorem cardInt_compl (S : Fin n → Bool) :
    cardInt (compl S) = (n : Int) - cardInt S := by
  unfold cardInt
  have h1 : sumFinInt n (fun u => indInt (compl S) u + indInt S u) = sumFinInt n (fun _ => (1 : Int)) :=
    SumFinInt.ext (fun u => by unfold indInt compl; cases S u <;> simp)
  rw [SumFinInt.add, SumFinInt.const, Int.mul_one] at h1
  omega

theorem edgeCountInt_nonneg (G : RegGraph n d) (S T : Fin n → Bool) :
    0 ≤ edgeCountInt G S T :=
  SumFinInt.nonneg (fun _ => SumFinInt.nonneg (fun _ => by split <;> omega))

theorem cutEdgesInt_nonneg (G : RegGraph n d) (S : Fin n → Bool) :
    0 ≤ cutEdgesInt G S := edgeCountInt_nonneg G S (compl S)

theorem edgeCountInt_symm (G : RegGraph n d) (S T : Fin n → Bool) :
    edgeCountInt G S T = edgeCountInt G T S := by
  unfold edgeCountInt
  rw [SumFinInt.comm]
  apply SumFinInt.ext; intro v
  apply SumFinInt.ext; intro u
  rw [G.symm u v]
  cases S u <;> cases T v <;> cases G.adj v u <;> rfl

theorem indQ_eq_ofInt (S : Fin n → Bool) (u : Fin n) :
    indQ S u = Q.ofInt (indInt S u) := by
  unfold indQ indInt; cases S u <;> rfl

theorem sumFinQ_indQ (S : Fin n → Bool) :
    sumFinQ n (indQ S) ≈ cardQ S := by
  unfold cardQ cardInt
  have h1 := SumFinQ.ofInt_sum (indInt S)
  exact Q.eq_symm (Q.eq_trans h1 (SumFinQ.congr (fun u => by rw [indQ_eq_ofInt]; exact Q.eq_refl _)))

theorem regularQ (G : RegGraph n d) (u : Fin n) :
    sumFinQ n (fun v => if G.adj u v then (1 : Q) else 0) ≈ Q.ofNat d := by
  have h1 : Q.ofInt (sumFinInt n (fun v => if G.adj u v then 1 else 0)) ≈
      sumFinQ n (fun v => if G.adj u v then (1 : Q) else 0) :=
    Q.eq_trans (SumFinQ.ofInt_sum _) (SumFinQ.congr (fun v => by cases G.adj u v <;> exact Q.eq_refl _))
  rw [G.regular u] at h1
  exact Q.eq_symm h1

/-! ### Linear Operators and Quadratic Forms over `Q` -/

/-- Exact rational inner product `⟨f, g⟩ = Σ_u f(u) g(u)`. -/
def innerQ (f g : Fin n → Q) : Q :=
  sumFinQ n (fun u => f u * g u)

/-- Exact squared Euclidean norm `‖f‖² = ⟨f, f⟩`. -/
def normSqQ (f : Fin n → Q) : Q :=
  innerQ f f

/-- Exact adjacency operator `(A f)(u) = Σ_{v ~ u} f(v)`. -/
def adjOpQ (G : RegGraph n d) (f : Fin n → Q) (u : Fin n) : Q :=
  sumFinQ n (fun v => if G.adj u v then f v else 0)

/-- Exact adjacency bilinear form `⟨f, A g⟩ = Σ_{u ~ v} f(u) g(v)`. -/
def quadFormQ (G : RegGraph n d) (f g : Fin n → Q) : Q :=
  innerQ f (adjOpQ G g)

/-- Exact doubled Dirichlet energy `2 E(f) = Σ_{u, v} A_{uv} (f(u) - f(v))^2`. -/
def dirichletSumQ (G : RegGraph n d) (f : Fin n → Q) : Q :=
  sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then (f u - f v) * (f u - f v) else 0))

theorem normSqQ_nonneg (f : Fin n → Q) : (0 : Q) ≤q normSqQ f :=
  SumFinQ.nonneg (fun u => Q.sq_nonneg (f u))

theorem dirichletSumQ_nonneg (G : RegGraph n d) (f : Fin n → Q) :
    (0 : Q) ≤q dirichletSumQ G f :=
  SumFinQ.nonneg (fun u => SumFinQ.nonneg (fun v => by
    split
    · exact Q.sq_nonneg _
    · exact Q.le_refl 0))

theorem innerQ_comm (f g : Fin n → Q) : innerQ f g ≈ innerQ g f :=
  SumFinQ.congr (fun u => Q.mul_comm (f u) (g u))

theorem innerQ_add_left (f1 f2 g : Fin n → Q) :
    innerQ (fun u => f1 u + f2 u) g ≈ innerQ f1 g + innerQ f2 g :=
  Q.eq_trans (SumFinQ.congr (fun u => Q.right_distrib (f1 u) (f2 u) (g u))) (SumFinQ.add _ _)

theorem innerQ_add_right (f g1 g2 : Fin n → Q) :
    innerQ f (fun u => g1 u + g2 u) ≈ innerQ f g1 + innerQ f g2 :=
  Q.eq_trans (SumFinQ.congr (fun u => Q.left_distrib (f u) (g1 u) (g2 u))) (SumFinQ.add _ _)

theorem innerQ_sub_left (f1 f2 g : Fin n → Q) :
    innerQ (fun u => f1 u - f2 u) g ≈ innerQ f1 g - innerQ f2 g :=
  Q.eq_trans (SumFinQ.congr (fun u => Q.right_distrib_sub (f1 u) (f2 u) (g u))) (SumFinQ.sub _ _)

theorem innerQ_sub_right (f g1 g2 : Fin n → Q) :
    innerQ f (fun u => g1 u - g2 u) ≈ innerQ f g1 - innerQ f g2 :=
  Q.eq_trans (SumFinQ.congr (fun u => Q.left_distrib_sub (f u) (g1 u) (g2 u))) (SumFinQ.sub _ _)

theorem innerQ_smul_left (c : Q) (f g : Fin n → Q) :
    innerQ (fun u => c * f u) g ≈ c * innerQ f g :=
  Q.eq_trans (SumFinQ.congr (fun u => Q.mul_assoc c (f u) (g u))) (SumFinQ.mul_left c _)

theorem innerQ_smul_right (f : Fin n → Q) (c : Q) (g : Fin n → Q) :
    innerQ f (fun u => c * g u) ≈ c * innerQ f g :=
  Q.eq_trans (innerQ_comm f _) (Q.eq_trans (innerQ_smul_left c g f) (Q.mul_congr (Q.eq_refl c) (innerQ_comm g f)))

theorem adjOpQ_add (G : RegGraph n d) (f g : Fin n → Q) (u : Fin n) :
    adjOpQ G (fun v => f v + g v) u ≈ adjOpQ G f u + adjOpQ G g u := by
  unfold adjOpQ
  have h1 : sumFinQ n (fun v => if G.adj u v then f v + g v else 0) ≈
      sumFinQ n (fun v => (if G.adj u v then f v else 0) + (if G.adj u v then g v else 0)) :=
    SumFinQ.congr (fun v => by
      cases G.adj u v
      · exact Q.eq_symm (Q.add_zero 0)
      · exact Q.eq_refl _)
  exact Q.eq_trans h1 (SumFinQ.add _ _)

theorem adjOpQ_sub (G : RegGraph n d) (f g : Fin n → Q) (u : Fin n) :
    adjOpQ G (fun v => f v - g v) u ≈ adjOpQ G f u - adjOpQ G g u := by
  unfold adjOpQ
  have h1 : sumFinQ n (fun v => if G.adj u v then f v - g v else 0) ≈
      sumFinQ n (fun v => (if G.adj u v then f v else 0) - (if G.adj u v then g v else 0)) :=
    SumFinQ.congr (fun v => by
      cases G.adj u v
      · exact Q.eq_symm (Q.sub_zero 0)
      · exact Q.eq_refl _)
  exact Q.eq_trans h1 (SumFinQ.sub _ _)

theorem adjOpQ_smul (G : RegGraph n d) (c : Q) (f : Fin n → Q) (u : Fin n) :
    adjOpQ G (fun v => c * f v) u ≈ c * adjOpQ G f u := by
  unfold adjOpQ
  have h1 : sumFinQ n (fun v => if G.adj u v then c * f v else 0) ≈
      sumFinQ n (fun v => c * (if G.adj u v then f v else 0)) :=
    SumFinQ.congr (fun v => by
      cases G.adj u v
      · exact Q.eq_symm (Q.mul_zero c)
      · exact Q.eq_refl _)
  exact Q.eq_trans h1 (SumFinQ.mul_left c _)

theorem adjOpQ_const (G : RegGraph n d) (c : Q) (u : Fin n) :
    adjOpQ G (fun _ => c) u ≈ Q.ofNat d * c := by
  unfold adjOpQ
  have h1 : sumFinQ n (fun v => if G.adj u v then c else 0) ≈
      sumFinQ n (fun v => (if G.adj u v then (1 : Q) else 0) * c) :=
    SumFinQ.congr (fun v => by
      cases G.adj u v
      · exact Q.eq_symm (Q.zero_mul c)
      · exact Q.eq_symm (Q.one_mul c))
  exact Q.eq_trans h1 (Q.eq_trans (SumFinQ.mul_right _ c) (Q.mul_congr (regularQ G u) (Q.eq_refl c)))

theorem quadFormQ_eq_double_sum (G : RegGraph n d) (f g : Fin n → Q) :
    quadFormQ G f g ≈ sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then f u * g v else 0)) := by
  unfold quadFormQ innerQ adjOpQ
  apply SumFinQ.congr; intro u
  have h1 := Q.eq_symm (SumFinQ.mul_left (f u) (fun v => if G.adj u v then g v else 0))
  exact Q.eq_trans h1 (SumFinQ.congr (fun v => by
    cases G.adj u v
    · exact Q.mul_zero (f u)
    · exact Q.eq_refl _))

/-- Symmetry of the adjacency bilinear form: `⟨f, A g⟩ ≈ ⟨g, A f⟩`. -/
theorem quadFormQ_symm (G : RegGraph n d) (f g : Fin n → Q) :
    quadFormQ G f g ≈ quadFormQ G g f := by
  calc quadFormQ G f g
      ≈ sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then f u * g v else 0)) :=
          quadFormQ_eq_double_sum G f g
    _ ≈ sumFinQ n (fun v => sumFinQ n (fun u => if G.adj u v then f u * g v else 0)) :=
          SumFinQ.comm _
    _ ≈ sumFinQ n (fun v => sumFinQ n (fun u => if G.adj v u then g v * f u else 0)) :=
          SumFinQ.congr (fun v => SumFinQ.congr (fun u => by
            rw [G.symm u v]
            cases G.adj v u
            · exact Q.eq_refl 0
            · exact Q.mul_comm (f u) (g v)))
    _ ≈ quadFormQ G g f := Q.eq_symm (quadFormQ_eq_double_sum G g f)

theorem quadFormQ_add_left (G : RegGraph n d) (f1 f2 g : Fin n → Q) :
    quadFormQ G (fun u => f1 u + f2 u) g ≈ quadFormQ G f1 g + quadFormQ G f2 g :=
  innerQ_add_left f1 f2 (adjOpQ G g)

theorem quadFormQ_sub_left (G : RegGraph n d) (f1 f2 g : Fin n → Q) :
    quadFormQ G (fun u => f1 u - f2 u) g ≈ quadFormQ G f1 g - quadFormQ G f2 g :=
  innerQ_sub_left f1 f2 (adjOpQ G g)

theorem quadFormQ_add_right (G : RegGraph n d) (f g1 g2 : Fin n → Q) :
    quadFormQ G f (fun u => g1 u + g2 u) ≈ quadFormQ G f g1 + quadFormQ G f g2 := by
  calc quadFormQ G f (fun u => g1 u + g2 u)
      ≈ quadFormQ G (fun u => g1 u + g2 u) f := quadFormQ_symm G _ _
    _ ≈ quadFormQ G g1 f + quadFormQ G g2 f := quadFormQ_add_left G g1 g2 f
    _ ≈ quadFormQ G f g1 + quadFormQ G f g2 := Q.add_congr (quadFormQ_symm G g1 f) (quadFormQ_symm G g2 f)

theorem quadFormQ_sub_right (G : RegGraph n d) (f g1 g2 : Fin n → Q) :
    quadFormQ G f (fun u => g1 u - g2 u) ≈ quadFormQ G f g1 - quadFormQ G f g2 := by
  calc quadFormQ G f (fun u => g1 u - g2 u)
      ≈ quadFormQ G (fun u => g1 u - g2 u) f := quadFormQ_symm G _ _
    _ ≈ quadFormQ G g1 f - quadFormQ G g2 f := quadFormQ_sub_left G g1 g2 f
    _ ≈ quadFormQ G f g1 - quadFormQ G f g2 := Q.sub_congr (quadFormQ_symm G g1 f) (quadFormQ_symm G g2 f)

theorem quadFormQ_smul_left (G : RegGraph n d) (c : Q) (f g : Fin n → Q) :
    quadFormQ G (fun u => c * f u) g ≈ c * quadFormQ G f g :=
  innerQ_smul_left c f (adjOpQ G g)

theorem quadFormQ_smul_right (G : RegGraph n d) (f : Fin n → Q) (c : Q) (g : Fin n → Q) :
    quadFormQ G f (fun u => c * g u) ≈ c * quadFormQ G f g := by
  calc quadFormQ G f (fun u => c * g u)
      ≈ quadFormQ G (fun u => c * g u) f := quadFormQ_symm G _ _
    _ ≈ c * quadFormQ G g f := quadFormQ_smul_left G c g f
    _ ≈ c * quadFormQ G f g := Q.mul_congr (Q.eq_refl c) (quadFormQ_symm G g f)

theorem quadFormQ_const_right (G : RegGraph n d) (f : Fin n → Q) (c : Q) :
    quadFormQ G f (fun _ => c) ≈ (Q.ofNat d * c) * sumFinQ n f := by
  unfold quadFormQ innerQ
  have h1 := SumFinQ.congr (fun u => Q.mul_congr (Q.eq_refl (f u)) (adjOpQ_const G c u))
  exact Q.eq_trans h1 (Q.eq_trans (SumFinQ.mul_right f (Q.ofNat d * c)) (Q.mul_comm _ _))

theorem quadFormQ_const_left (G : RegGraph n d) (c : Q) (g : Fin n → Q) :
    quadFormQ G (fun _ => c) g ≈ (Q.ofNat d * c) * sumFinQ n g :=
  Q.eq_trans (quadFormQ_symm G _ _) (quadFormQ_const_right G g c)

theorem quadFormQ_ind (G : RegGraph n d) (S T : Fin n → Bool) :
    quadFormQ G (indQ S) (indQ T) ≈ edgeCountQ G S T := by
  have h1 := quadFormQ_eq_double_sum G (indQ S) (indQ T)
  have h2 : sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then indQ S u * indQ T v else 0)) ≈
      sumFinQ n (fun u => sumFinQ n (fun v => Q.ofInt (if S u && T v && G.adj u v then 1 else 0))) := by
    apply SumFinQ.congr; intro u
    apply SumFinQ.congr; intro v
    unfold indQ
    cases S u <;> cases T v <;> cases G.adj u v
    all_goals first | exact Q.eq_refl _ | exact Q.zero_mul _ | exact Q.mul_zero _ | exact Q.one_mul _
  have h3 : edgeCountQ G S T ≈
      sumFinQ n (fun u => sumFinQ n (fun v => Q.ofInt (if S u && T v && G.adj u v then 1 else 0))) := by
    unfold edgeCountQ edgeCountInt
    exact Q.eq_trans (SumFinQ.ofInt_sum _) (SumFinQ.congr (fun u => SumFinQ.ofInt_sum _))
  exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_symm h3))

/-- Exact Laplacian identity over `Q`:
`Σ_{u,v} A_{uv} (f u - f v)^2 ≈ 2 * (d * ‖f‖² - ⟨f, A f⟩)`. -/
theorem dirichletSumQ_eq (G : RegGraph n d) (f : Fin n → Q) :
    dirichletSumQ G f ≈ (Q.ofInt 2) * (Q.ofNat d * normSqQ f - quadFormQ G f f) := by
  unfold dirichletSumQ
  let t1 := fun u v => if G.adj u v then f u * f u else 0
  let t2 := fun u v => if G.adj u v then f v * f v else 0
  let t3 := fun u v => if G.adj u v then (Q.ofInt 2) * (f u * f v) else 0
  have h1 : sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then (f u - f v) * (f u - f v) else 0)) ≈
      (sumFinQ n (fun u => sumFinQ n (fun v => t1 u v)) +
       sumFinQ n (fun u => sumFinQ n (fun v => t2 u v))) -
      sumFinQ n (fun u => sumFinQ n (fun v => t3 u v)) := by
    have step1 : sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then (f u - f v) * (f u - f v) else 0)) ≈
        sumFinQ n (fun u => sumFinQ n (fun v => (t1 u v + t2 u v) - t3 u v)) :=
      SumFinQ.congr (fun u => SumFinQ.congr (fun v => by
        dsimp only [t1, t2, t3]
        cases G.adj u v
        · exact Q.eq_symm (Q.eq_trans (Q.sub_congr (Q.add_zero 0) (Q.eq_refl 0)) (Q.sub_zero 0))
        · exact Q.sq_sub (f u) (f v)))
    have step2 : sumFinQ n (fun u => sumFinQ n (fun v => (t1 u v + t2 u v) - t3 u v)) ≈
        sumFinQ n (fun u => (sumFinQ n (fun v => t1 u v) + sumFinQ n (fun v => t2 u v)) - sumFinQ n (fun v => t3 u v)) :=
      SumFinQ.congr (fun u =>
        Q.eq_trans (SumFinQ.sub (fun v => t1 u v + t2 u v) (fun v => t3 u v))
          (Q.sub_congr (SumFinQ.add (fun v => t1 u v) (fun v => t2 u v)) (Q.eq_refl _)))
    have step3 : sumFinQ n (fun u => (sumFinQ n (fun v => t1 u v) + sumFinQ n (fun v => t2 u v)) - sumFinQ n (fun v => t3 u v)) ≈
        (sumFinQ n (fun u => sumFinQ n (fun v => t1 u v)) + sumFinQ n (fun u => sumFinQ n (fun v => t2 u v))) -
        sumFinQ n (fun u => sumFinQ n (fun v => t3 u v)) :=
      Q.eq_trans (SumFinQ.sub _ _) (Q.sub_congr (SumFinQ.add _ _) (Q.eq_refl _))
    exact Q.eq_trans step1 (Q.eq_trans step2 step3)
  have s1 : sumFinQ n (fun u => sumFinQ n (fun v => t1 u v)) ≈ Q.ofNat d * normSqQ f := by
    have p1 : sumFinQ n (fun u => sumFinQ n (fun v => t1 u v)) ≈
        sumFinQ n (fun u => Q.ofNat d * (f u * f u)) :=
      SumFinQ.congr (fun u => by
        have ha : sumFinQ n (fun v => t1 u v) ≈
            sumFinQ n (fun v => (if G.adj u v then (1 : Q) else 0) * (f u * f u)) :=
          SumFinQ.congr (fun v => by
            dsimp only [t1]
            cases G.adj u v
            · exact Q.eq_symm (Q.zero_mul _)
            · exact Q.eq_symm (Q.one_mul _))
        exact Q.eq_trans ha (Q.eq_trans (SumFinQ.mul_right _ (f u * f u))
          (Q.mul_congr (regularQ G u) (Q.eq_refl _))))
    exact Q.eq_trans p1 (SumFinQ.mul_left (Q.ofNat d) (fun u => f u * f u))
  have s2 : sumFinQ n (fun u => sumFinQ n (fun v => t2 u v)) ≈ Q.ofNat d * normSqQ f := by
    have p1 := SumFinQ.comm t2
    have p2 : sumFinQ n (fun v => sumFinQ n (fun u => t2 u v)) ≈
        sumFinQ n (fun v => sumFinQ n (fun u => t1 v u)) :=
      SumFinQ.congr (fun v => SumFinQ.congr (fun u => by
        dsimp only [t1, t2]; rw [G.symm u v]; exact Q.eq_refl _))
    exact Q.eq_trans p1 (Q.eq_trans p2 s1)
  have s3 : sumFinQ n (fun u => sumFinQ n (fun v => t3 u v)) ≈ (Q.ofInt 2) * quadFormQ G f f := by
    have p1 : sumFinQ n (fun u => sumFinQ n (fun v => t3 u v)) ≈
        sumFinQ n (fun u => (Q.ofInt 2) * sumFinQ n (fun v => if G.adj u v then f u * f v else 0)) :=
      SumFinQ.congr (fun u =>
        Q.eq_trans (SumFinQ.congr (fun v => by
          dsimp only [t3]
          cases G.adj u v
          · exact Q.eq_symm (Q.mul_zero (Q.ofInt 2))
          · exact Q.eq_refl _))
          (SumFinQ.mul_left (Q.ofInt 2) (fun v => if G.adj u v then f u * f v else 0)))
    have p2 := SumFinQ.mul_left (Q.ofInt 2) (fun u => sumFinQ n (fun v => if G.adj u v then f u * f v else 0))
    exact Q.eq_trans p1 (Q.eq_trans p2 (Q.mul_congr (Q.eq_refl _) (Q.eq_symm (quadFormQ_eq_double_sum G f f))))
  have hcomb : (Q.ofNat d * normSqQ f + Q.ofNat d * normSqQ f) - (Q.ofInt 2) * quadFormQ G f f ≈
      (Q.ofInt 2) * (Q.ofNat d * normSqQ f - quadFormQ G f f) :=
    Q.eq_trans (Q.sub_congr (Q.eq_symm (Q.two_mul _)) (Q.eq_refl _))
      (Q.eq_symm (Q.left_distrib_sub (Q.ofInt 2) _ _))
  exact Q.eq_trans h1 (Q.eq_trans (Q.sub_congr (Q.add_congr s1 s2) s3) hcomb)

/-- Exact Dirichlet energy of an indicator function equals `2 * e(S, S^c)`. -/
theorem dirichletSumQ_ind (G : RegGraph n d) (S : Fin n → Bool) :
    dirichletSumQ G (indQ S) ≈ (Q.ofInt 2) * cutEdgesQ G S := by
  unfold dirichletSumQ
  let p1 := fun u v => Q.ofInt (if S u && !(S v) && G.adj u v then 1 else 0)
  let p2 := fun u v => Q.ofInt (if !(S u) && S v && G.adj u v then 1 else 0)
  have h1 : sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then (indQ S u - indQ S v) * (indQ S u - indQ S v) else 0)) ≈
      sumFinQ n (fun u => sumFinQ n (fun v => p1 u v)) +
      sumFinQ n (fun u => sumFinQ n (fun v => p2 u v)) := by
    have step1 : sumFinQ n (fun u => sumFinQ n (fun v => if G.adj u v then (indQ S u - indQ S v) * (indQ S u - indQ S v) else 0)) ≈
        sumFinQ n (fun u => sumFinQ n (fun v => p1 u v + p2 u v)) :=
      SumFinQ.congr (fun u => SumFinQ.congr (fun v => by
        dsimp only [p1, p2, indQ]
        cases S u <;> cases S v <;> cases G.adj u v
        all_goals
          unfold Q.eq
          simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
                     ite_false, ite_true,
                     Q.add_num, Q.add_denI, Q.sub_num, Q.sub_denI, Q.mul_num, Q.mul_denI,
                     Q.zero_num, Q.zero_denI, Q.one_num, Q.one_denI, Q.ofInt_num, Q.ofInt_denI]
          decide))
    exact Q.eq_trans step1 (Q.eq_trans (SumFinQ.congr (fun u => SumFinQ.add (fun v => p1 u v) (fun v => p2 u v))) (SumFinQ.add _ _))
  have s1 : sumFinQ n (fun u => sumFinQ n (fun v => p1 u v)) ≈ cutEdgesQ G S := by
    unfold cutEdgesQ cutEdgesInt edgeCountInt compl
    exact Q.eq_symm (Q.eq_trans (SumFinQ.ofInt_sum _) (SumFinQ.congr (fun u => SumFinQ.ofInt_sum _)))
  have s2 : sumFinQ n (fun u => sumFinQ n (fun v => p2 u v)) ≈ cutEdgesQ G S := by
    have hcomm := SumFinQ.comm p2
    have hswap : sumFinQ n (fun v => sumFinQ n (fun u => p2 u v)) ≈
        sumFinQ n (fun v => sumFinQ n (fun u => p1 v u)) :=
      SumFinQ.congr (fun v => SumFinQ.congr (fun u => by
        dsimp only [p1, p2]; rw [G.symm u v]
        cases S v <;> cases S u <;> cases G.adj v u <;> exact Q.eq_refl _))
    exact Q.eq_trans hcomm (Q.eq_trans hswap s1)
  exact Q.eq_trans h1 (Q.eq_trans (Q.add_congr s1 s2) (Q.eq_symm (Q.two_mul _)))

/-! ### Linear Operators and Laplacian Identity over `QuadExt q` -/

/-- Inner product over `QuadExt q`. -/
def innerQuad {q : Nat} (f g : Fin n → QuadExt q) : QuadExt q :=
  sumFinQuad n (fun u => f u * g u)

/-- Norm squared over `QuadExt q`. -/
def normSqQuad {q : Nat} (f : Fin n → QuadExt q) : QuadExt q :=
  innerQuad f f

/-- Adjacency bilinear form over `QuadExt q`. -/
def quadFormQuad {q : Nat} (G : RegGraph n d) (f g : Fin n → QuadExt q) : QuadExt q :=
  sumFinQuad n (fun u => sumFinQuad n (fun v => if G.adj u v then f u * g v else 0))

/-- Doubled Dirichlet energy over `QuadExt q`. -/
def dirichletSumQuad {q : Nat} (G : RegGraph n d) (f : Fin n → QuadExt q) : QuadExt q :=
  sumFinQuad n (fun u => sumFinQuad n (fun v => if G.adj u v then (f u - f v) * (f u - f v) else 0))

theorem quadFormQuad_symm {q : Nat} (G : RegGraph n d) (f g : Fin n → QuadExt q) :
    quadFormQuad G f g = quadFormQuad G g f := by
  unfold quadFormQuad
  rw [SumFinQuad.comm]
  apply SumFinQuad.ext; intro v
  apply SumFinQuad.ext; intro u
  rw [G.symm u v]
  cases G.adj v u
  · rfl
  · exact QuadExt.mul_comm (f u) (g v)

theorem regularQuad {q : Nat} (G : RegGraph n d) (u : Fin n) :
    sumFinQuad (q := q) n (fun v => if G.adj u v then 1 else 0) = QuadExt.ofNat d := by
  have h1 := SumFinQuad.ofInt_sum (q := q) (fun v => if G.adj u v then 1 else 0)
  rw [G.regular u] at h1
  have h2 : sumFinQuad (q := q) n (fun v => if G.adj u v then 1 else 0) =
      sumFinQuad n (fun i => QuadExt.ofInt (if G.adj u i = true then 1 else 0)) := by
    apply SumFinQuad.ext; intro v; cases G.adj u v <;> rfl
  rw [h2, ← h1]; rfl

/-- Exact Laplacian identity over `QuadExt q`:
`Σ_{u,v} A_{uv} (f u - f v)^2 = 2 * (d * ‖f‖² - ⟨f, A f⟩)`. -/
theorem dirichletSumQuad_eq {q : Nat} (G : RegGraph n d) (f : Fin n → QuadExt q) :
    dirichletSumQuad G f =
    (QuadExt.ofInt 2) * (QuadExt.ofNat d * normSqQuad f - quadFormQuad G f f) := by
  unfold dirichletSumQuad
  have hexp : ∀ a b : QuadExt q,
      (a - b) * (a - b) = (a * a + b * b) - (QuadExt.ofInt 2) * (a * b) := by
    intro a b
    apply QuadExt.ext <;>
      simp only [QuadExt.sub_a, QuadExt.sub_b, QuadExt.add_a, QuadExt.add_b,
                 QuadExt.mul_a, QuadExt.mul_b, QuadExt.ofInt_a, QuadExt.ofInt_b, Int.zero_mul, Int.add_zero]
    · rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add]
      have e1 : a.a * b.a = b.a * a.a := Int.mul_comm _ _
      have e2 : (q : Int) * (a.b * b.b) = (q : Int) * (b.b * a.b) := by ac_rfl
      have e4 : (q : Int) * (0 : Int) = 0 := Int.mul_zero _
      rw [e1, e2, e4]; omega
    · rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : a.a * b.b = b.b * a.a := Int.mul_comm _ _
      have e2 : b.a * a.b = a.b * b.a := Int.mul_comm _ _
      have e3 : a.b * a.a = a.a * a.b := Int.mul_comm _ _
      have e4 : b.b * b.a = b.a * b.b := Int.mul_comm _ _
      rw [e1, e2, e3, e4]; omega
  have h1 : sumFinQuad n (fun u => sumFinQuad n (fun v => if G.adj u v then (f u - f v) * (f u - f v) else 0)) =
      sumFinQuad n (fun u => sumFinQuad n (fun v => if G.adj u v then f u * f u else 0)) +
      sumFinQuad n (fun u => sumFinQuad n (fun v => if G.adj u v then f v * f v else 0)) -
      sumFinQuad n (fun u => sumFinQuad n (fun v => if G.adj u v then (QuadExt.ofInt 2) * (f u * f v) else 0)) := by
    have step1 : sumFinQuad n (fun u => sumFinQuad n (fun v => if G.adj u v then (f u - f v) * (f u - f v) else 0)) =
        sumFinQuad n (fun u => sumFinQuad n (fun v =>
          ((if G.adj u v then f u * f u else 0) + (if G.adj u v then f v * f v else 0)) -
          (if G.adj u v then (QuadExt.ofInt 2) * (f u * f v) else 0))) := by
      apply SumFinQuad.ext; intro u; apply SumFinQuad.ext; intro v
      cases G.adj u v
      · simp only [Bool.false_eq_true, ite_false, QuadExt.add_zero, QuadExt.sub_self]
      · exact hexp (f u) (f v)
    rw [step1]
    simp only [SumFinQuad.sub, SumFinQuad.add]
  rw [h1]
  have s1 : sumFinQuad n (fun u => sumFinQuad n (fun v => if G.adj u v then f u * f u else 0)) =
      QuadExt.ofNat d * normSqQuad f := by
    unfold normSqQuad innerQuad
    rw [← SumFinQuad.mul_left]
    apply SumFinQuad.ext; intro u
    have ha : sumFinQuad n (fun v => if G.adj u v then f u * f u else 0) =
        sumFinQuad n (fun v => (if G.adj u v then (1 : QuadExt q) else 0) * (f u * f u)) := by
      apply SumFinQuad.ext; intro v
      cases G.adj u v
      · simp [QuadExt.zero_mul]
      · simp [QuadExt.one_mul]
    rw [ha, SumFinQuad.mul_right, regularQuad G u]
  have s2 : sumFinQuad n (fun u => sumFinQuad n (fun v => if G.adj u v then f v * f v else 0)) =
      QuadExt.ofNat d * normSqQuad f := by
    rw [SumFinQuad.comm]
    have hsym : sumFinQuad n (fun v => sumFinQuad n (fun u => if G.adj u v then f v * f v else 0)) =
        sumFinQuad n (fun v => sumFinQuad n (fun u => if G.adj v u then f v * f v else 0)) := by
      apply SumFinQuad.ext; intro v; apply SumFinQuad.ext; intro u; rw [G.symm u v]
    rw [hsym]; exact s1
  have s3 : sumFinQuad n (fun u => sumFinQuad n (fun v => if G.adj u v then (QuadExt.ofInt 2) * (f u * f v) else 0)) =
      (QuadExt.ofInt 2) * quadFormQuad G f f := by
    unfold quadFormQuad
    rw [← SumFinQuad.mul_left]
    apply SumFinQuad.ext; intro u
    rw [← SumFinQuad.mul_left]
    apply SumFinQuad.ext; intro v
    cases G.adj u v
    · simp [QuadExt.mul_zero]
    · rfl
  rw [s1, s2, s3]
  apply QuadExt.ext <;>
    simp only [QuadExt.sub_a, QuadExt.sub_b, QuadExt.add_a, QuadExt.add_b,
               QuadExt.mul_a, QuadExt.mul_b, QuadExt.ofInt_a, QuadExt.ofInt_b, Int.zero_mul, Int.add_zero] <;> omega

/-! ### Constructive BFS Balls, Exact Shells & Moore Volume Bound -/

/-- Decidable existential quantifier over `Fin n`. -/
def existsFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | m + 1, P => existsFin m (fun i => P i.castSucc) || P (Fin.last m)

theorem existsFin_eq_true {n : Nat} {P : Fin n → Bool} :
    existsFin n P = true ↔ ∃ i : Fin n, P i = true := by
  induction n with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [existsFin, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last m, hlast⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.lastCases with
      | last => exact Or.inr hi
      | cast j => exact Or.inl ⟨j, hi⟩

theorem existsFin_eq_false {n : Nat} {P : Fin n → Bool} :
    existsFin n P = false ↔ ∀ i : Fin n, P i = false := by
  constructor
  · intro h i
    cases hp : P i
    · rfl
    · have ht := existsFin_eq_true.2 ⟨i, hp⟩
      rw [h] at ht; cases ht
  · intro h
    cases he : existsFin n P
    · rfl
    · obtain ⟨i, hi⟩ := existsFin_eq_true.1 he
      rw [h i] at hi; cases hi

/-- Closed BFS ball of radius `r` around seed subset `S`. -/
def Ball (G : RegGraph n d) (S : Fin n → Bool) : Nat → Fin n → Bool
  | 0, x => S x
  | r + 1, x => Ball G S r x || existsFin n (fun y => Ball G S r y && G.adj y x)

/-- Exact BFS distance shell at distance `r` from seed subset `S`. -/
def Shell (G : RegGraph n d) (S : Fin n → Bool) : Nat → Fin n → Bool
  | 0, x => S x
  | r + 1, x => Ball G S (r + 1) x && !(Ball G S r x)

theorem ball_mono (G : RegGraph n d) (S : Fin n → Bool) {r : Nat} {x : Fin n}
    (h : Ball G S r x = true) : Ball G S (r + 1) x = true := by
  simp [Ball, h]

theorem ball_mono_le (G : RegGraph n d) (S : Fin n → Bool) {r1 r2 : Nat} (hle : r1 ≤ r2)
    {x : Fin n} (h : Ball G S r1 x = true) : Ball G S r2 x = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ball_mono G S ih

theorem ball_step (G : RegGraph n d) (S : Fin n → Bool) {r : Nat} {x y : Fin n}
    (hx : Ball G S r x = true) (hxy : G.adj x y = true) : Ball G S (r + 1) y = true := by
  simp only [Ball, Bool.or_eq_true]
  right
  exact existsFin_eq_true.2 ⟨x, by simp [hx, hxy]⟩

theorem ball_of_shell (G : RegGraph n d) (S : Fin n → Bool) {r : Nat} {x : Fin n}
    (h : Shell G S r x = true) : Ball G S r x = true := by
  cases r with
  | zero => exact h
  | succ m =>
    simp only [Shell, Bool.and_eq_true] at h
    exact h.1

theorem not_ball_prev_of_shell (G : RegGraph n d) (S : Fin n → Bool) {r : Nat} {x : Fin n}
    (h : Shell G S (r + 1) x = true) : Ball G S r x = false := by
  simp only [Shell, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- Two distinct shells are disjoint. -/
theorem shell_disjoint (G : RegGraph n d) (S : Fin n → Bool) {i j : Nat} (hne : i ≠ j)
    {x : Fin n} (hi : Shell G S i x = true) : Shell G S j x = false := by
  cases hj : Shell G S j x
  · rfl
  · exfalso
    have hbi := ball_of_shell G S hi
    have hbj := ball_of_shell G S hj
    by_cases hlt : i < j
    · cases j with
      | zero => omega
      | succ m =>
        have hm := not_ball_prev_of_shell G S hj
        have hb := ball_mono_le G S (by omega : i ≤ m) hbi
        rw [hm] at hb; cases hb
    · have hgt : j < i := by omega
      cases i with
      | zero => omega
      | succ m =>
        have hm := not_ball_prev_of_shell G S hi
        have hb := ball_mono_le G S (by omega : j ≤ m) hbj
        rw [hm] at hb; cases hb

/-- Every vertex in `Shell (r + 1)` has at least one neighbor in `Shell r`. -/
theorem shell_succ_has_prev (G : RegGraph n d) (S : Fin n → Bool) {r : Nat} {x : Fin n}
    (hx : Shell G S (r + 1) x = true) :
    ∃ y : Fin n, Shell G S r y = true ∧ G.adj x y = true := by
  have hb1 := ball_of_shell G S hx
  have hnb := not_ball_prev_of_shell G S hx
  simp only [Ball, hnb, Bool.false_or] at hb1
  obtain ⟨y, hy⟩ := existsFin_eq_true.1 hb1
  simp only [Bool.and_eq_true] at hy
  refine ⟨y, ?_, by rw [G.symm]; exact hy.2⟩
  cases r with
  | zero => exact hy.1
  | succ m =>
    simp only [Shell, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hy.1, ?_⟩
    cases hm : Ball G S m y
    · rfl
    · have hstep := ball_step G S hm hy.2
      rw [hnb] at hstep; cases hstep

/-- Adjacent vertices lie in shells differing by at most 1. -/
theorem shell_adj_diff_le_one (G : RegGraph n d) (S : Fin n → Bool) {i j : Nat} {x y : Fin n}
    (hi : Shell G S i x = true) (hj : Shell G S j y = true) (hadj : G.adj x y = true) :
    i ≤ j + 1 ∧ j ≤ i + 1 := by
  have hbi := ball_of_shell G S hi
  have hbj := ball_of_shell G S hj
  constructor
  · by_cases h : i ≤ j + 1
    · exact h
    · exfalso
      cases i with
      | zero => omega
      | succ m =>
        have hnb := not_ball_prev_of_shell G S hi
        have hstep := ball_step G S hbj (by rw [G.symm]; exact hadj)
        have hmono := ball_mono_le G S (by omega : j + 1 ≤ m) hstep
        rw [hnb] at hmono; cases hmono
  · by_cases h : j ≤ i + 1
    · exact h
    · exfalso
      cases j with
      | zero => omega
      | succ m =>
        have hnb := not_ball_prev_of_shell G S hj
        have hstep := ball_step G S hbi hadj
        have hmono := ball_mono_le G S (by omega : i + 1 ≤ m) hstep
        rw [hnb] at hmono; cases hmono

/-- Symmetric ball disjointness (triangle inequality for BFS balls). -/
theorem ball_symm_disjoint (G : RegGraph n d) (S1 S2 : Fin n → Bool) :
    ∀ a b : Nat,
      (∀ x, Ball G S1 (a + b) x = true → S2 x = false) →
      (∀ y, Ball G S1 a y = true → Ball G S2 b y = false) := by
  intro a b
  induction b generalizing a with
  | zero =>
    intro h y hy
    simpa [Ball] using h y (by simpa using hy)
  | succ m ih =>
    intro h y hy
    cases hb : Ball G S2 (m + 1) y
    · rfl
    · exfalso
      simp only [Ball, Bool.or_eq_true] at hb
      cases hb with
      | inl hm =>
        have h' : ∀ x, Ball G S1 (a + m) x = true → S2 x = false :=
          fun x hx => h x (ball_mono G S1 hx)
        have hf := ih a h' y hy
        rw [hf] at hm; cases hm
      | inr hex =>
        obtain ⟨z, hz⟩ := existsFin_eq_true.1 hex
        simp only [Bool.and_eq_true] at hz
        have h1 : Ball G S1 (a + 1) z = true :=
          ball_step G S1 hy (by rw [G.symm]; exact hz.2)
        have h' : ∀ x, Ball G S1 ((a + 1) + m) x = true → S2 x = false := by
          intro x hx
          have heq : (a + 1) + m = a + (m + 1) := by omega
          rw [heq] at hx; exact h x hx
        have hf := ih (a + 1) h' z h1
        rw [hf] at hz; cases hz.1

/-- Decomposition of `Ball G S k` into exact disjoint shells `0 .. k`. -/
theorem ball_iff_exists_shell (G : RegGraph n d) (S : Fin n → Bool) (k : Nat) (x : Fin n) :
    Ball G S k x = true ↔ ∃ i, i ≤ k ∧ Shell G S i x = true := by
  induction k with
  | zero =>
    constructor
    · intro h; exact ⟨0, Nat.le_refl 0, h⟩
    · rintro ⟨i, hi, hs⟩
      have hi0 : i = 0 := by omega
      subst hi0; exact hs
  | succ m ih =>
    constructor
    · intro h
      cases hm : Ball G S m x
      · exact ⟨m + 1, Nat.le_refl _, by simp [Shell, h, hm]⟩
      · obtain ⟨i, hi, hs⟩ := ih.1 hm
        exact ⟨i, by omega, hs⟩
    · rintro ⟨i, hi, hs⟩
      exact ball_mono_le G S hi (ball_of_shell G S hs)

/-- Edge bound from `Shell (i + 1)` to `Shell (i + 2)`: every vertex in `Shell (i + 1)` has
at least one neighbor in `Shell i`, hence at most `d - 1` neighbors in `Shell (i + 2)`. -/
theorem shell_out_edges_le (G : RegGraph n d) (S : Fin n → Bool) (i : Nat) (hd : 1 ≤ d) :
    edgeCountInt G (Shell G S (i + 1)) (Shell G S (i + 2)) ≤
    ((d - 1 : Nat) : Int) * cardInt (Shell G S (i + 1)) := by
  unfold edgeCountInt cardInt
  rw [← SumFinInt.mul_left]
  apply SumFinInt.le; intro u
  cases hu : Shell G S (i + 1) u
  · unfold indInt
    simp only [hu, Bool.false_and, Bool.false_eq_true, ite_false, Int.mul_zero]
    rw [SumFinInt.zero]; omega
  · unfold indInt
    simp only [hu, ite_true, Int.mul_one, Bool.true_and]
    obtain ⟨w, hw_shell, huw⟩ := shell_succ_has_prev G S hu
    have hw_not_next : Shell G S (i + 2) w = false :=
      shell_disjoint G S (by omega : i ≠ i + 2) hw_shell
    have hsum_le : sumFinInt n (fun v => if Shell G S (i + 2) v && G.adj u v then 1 else 0) +
        sumFinInt n (fun v => if v = w then (1 : Int) else 0) ≤
        sumFinInt n (fun v => if G.adj u v then 1 else 0) := by
      rw [← SumFinInt.add]
      apply SumFinInt.le; intro v
      by_cases hvw : v = w
      · subst hvw; simp [hw_not_next, huw]
      · simp only [hvw, ite_false, Int.add_zero]
        cases Shell G S (i + 2) v <;> cases G.adj u v <;> simp
    rw [SumFinInt.single w 1, G.regular u] at hsum_le
    omega

/-- Vertex count bound: `|Shell (i + 1)| ≤ e(Shell i, Shell (i + 1))`. -/
theorem card_shell_succ_le_edges (G : RegGraph n d) (S : Fin n → Bool) (i : Nat) :
    cardInt (Shell G S (i + 1)) ≤ edgeCountInt G (Shell G S i) (Shell G S (i + 1)) := by
  rw [edgeCountInt_symm]
  unfold cardInt edgeCountInt
  apply SumFinInt.le; intro u
  cases hu : Shell G S (i + 1) u
  · unfold indInt
    simp only [hu, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [SumFinInt.zero]; omega
  · unfold indInt
    simp only [hu, ite_true, Bool.true_and]
    obtain ⟨w, hw_shell, huw⟩ := shell_succ_has_prev G S hu
    have h1 : sumFinInt n (fun v => if v = w then (1 : Int) else 0) ≤
        sumFinInt n (fun v => if Shell G S i v && G.adj u v then 1 else 0) := by
      apply SumFinInt.le; intro v
      by_cases hvw : v = w
      · subst hvw; simp [hw_shell, huw]
      · simp only [hvw, ite_false]
        cases Shell G S i v <;> cases G.adj u v <;> simp
    rw [SumFinInt.single w 1] at h1
    exact h1

/-- Exact singleton ball cardinality bound (Moore bound):
`|Ball G {u} t| ≤ 1 + d * Σ_{j=0}^{t-1} (d - 1)^j`. -/
def mooreBound (d : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => mooreBound d t + d * (d - 1) ^ t

theorem shell_singleton_card_le (G : RegGraph n d) (u : Fin n) (hd : 1 ≤ d) :
    ∀ t : Nat, cardInt (Shell G (fun x => decide (x = u)) (t + 1)) ≤ ((d * (d - 1) ^ t : Nat) : Int) := by
  intro t
  induction t with
  | zero =>
    have h1 := card_shell_succ_le_edges G (fun x => decide (x = u)) 0
    have h2 : edgeCountInt G (Shell G (fun x => decide (x = u)) 0)
        (Shell G (fun x => decide (x = u)) 1) ≤ (d : Int) := by
      unfold edgeCountInt
      have hle : sumFinInt n (fun x => sumFinInt n (fun y =>
          if Shell G (fun z => decide (z = u)) 0 x && Shell G (fun z => decide (z = u)) 1 y && G.adj x y then 1 else 0)) ≤
          sumFinInt n (fun x => if x = u then (d : Int) else 0) := by
        apply SumFinInt.le; intro x
        by_cases hxu : x = u
        · subst hxu
          simp only [ite_true]
          rw [← G.regular x]
          apply SumFinInt.le; intro y
          cases G.adj x y <;> simp [Shell]
          split <;> omega
        · simp only [Shell, hxu, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
          rw [SumFinInt.zero]; omega
      rw [SumFinInt.single u (d : Int)] at hle
      exact hle
    have hpow : d * (d - 1) ^ 0 = d := by simp
    change cardInt (Shell G (fun x => decide (x = u)) 1) ≤ _
    change cardInt (Shell G (fun x => decide (x = u)) 1) ≤
      edgeCountInt G (Shell G (fun x => decide (x = u)) 0) (Shell G (fun x => decide (x = u)) 1) at h1
    rw [hpow]; omega
  | succ k ih =>
    have h1 : cardInt (Shell G (fun x => decide (x = u)) (k + 2)) ≤
        edgeCountInt G (Shell G (fun x => decide (x = u)) (k + 1)) (Shell G (fun x => decide (x = u)) (k + 2)) :=
      card_shell_succ_le_edges G (fun x => decide (x = u)) (k + 1)
    have h2 := shell_out_edges_le G (fun x => decide (x = u)) k hd
    have h3 : ((d - 1 : Nat) : Int) * cardInt (Shell G (fun x => decide (x = u)) (k + 1)) ≤
        ((d - 1 : Nat) : Int) * ((d * (d - 1) ^ k : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left ih (by omega)
    have h4 : ((d - 1 : Nat) : Int) * ((d * (d - 1) ^ k : Nat) : Int) = ((d * (d - 1) ^ (k + 1) : Nat) : Int) := by
      simp only [Nat.pow_succ, Int.natCast_mul]; ac_rfl
    change cardInt (Shell G (fun x => decide (x = u)) (k + 2)) ≤ _
    omega

theorem ball_singleton_card_le_moore (G : RegGraph n d) (u : Fin n) (hd : 1 ≤ d) :
    ∀ t : Nat, cardInt (Ball G (fun x => decide (x = u)) t) ≤ (mooreBound d t : Int) := by
  intro t
  induction t with
  | zero =>
    unfold cardInt mooreBound
    have h1 : sumFinInt n (indInt (Ball G (fun x => decide (x = u)) 0)) =
        sumFinInt n (fun x => if x = u then (1 : Int) else 0) := by
      apply SumFinInt.ext; intro x
      unfold indInt Ball
      by_cases hxu : x = u <;> simp [hxu]
    rw [h1, SumFinInt.single u 1]; omega
  | succ k ih =>
    have hsplit : cardInt (Ball G (fun x => decide (x = u)) (k + 1)) =
        cardInt (Ball G (fun x => decide (x = u)) k) +
        cardInt (Shell G (fun x => decide (x = u)) (k + 1)) := by
      unfold cardInt
      rw [← SumFinInt.add]
      apply SumFinInt.ext; intro x
      unfold indInt Shell
      cases hb1 : Ball G (fun x => decide (x = u)) (k + 1) x <;>
      cases hb0 : Ball G (fun x => decide (x = u)) k x
      · simp [hb1, hb0]
      · exfalso
        have hm := ball_mono G (fun z => decide (z = u)) hb0
        rw [hb1] at hm; cases hm
      · simp [hb1, hb0]
      · simp [hb1, hb0]
    rw [hsplit]
    have hs := shell_singleton_card_le G u hd k
    simp only [mooreBound]
    omega

/-! ### Constructive Bijections (`FinPerm n`), Sum Reindexing & Constructive Sort -/

/-- Explicit constructive bijection on `Fin n`. -/
structure FinPerm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

namespace FinPerm

/-- Identity permutation. -/
def id (n : Nat) : FinPerm n :=
  ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩

/-- Composition of permutations: `(comp σ τ).toFun i = σ.toFun (τ.toFun i)`. -/
def comp {n : Nat} (σ τ : FinPerm n) : FinPerm n :=
  ⟨fun i => σ.toFun (τ.toFun i),
   fun i => τ.invFun (σ.invFun i),
   fun i => by rw [σ.left_inv, τ.left_inv],
   fun i => by rw [τ.right_inv, σ.right_inv]⟩

/-- Transposition swapping `a` and `b`. -/
def swap {n : Nat} (a b : Fin n) : FinPerm n where
  toFun i := if i = a then b else if i = b then a else i
  invFun i := if i = a then b else if i = b then a else i
  left_inv i := by
    by_cases h1 : i = a
    · subst h1
      by_cases hab : b = i
      · simp [hab]
      · simp [hab]
    · by_cases h2 : i = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv i := by
    by_cases h1 : i = a
    · subst h1
      by_cases hab : b = i
      · simp [hab]
      · simp [hab]
    · by_cases h2 : i = b
      · subst h2; simp [h1]
      · simp [h1, h2]

theorem toFun_inj {n : Nat} (σ : FinPerm n) {i j : Fin n} (h : σ.toFun i = σ.toFun j) : i = j := by
  have h1 := congrArg σ.invFun h
  simpa [σ.left_inv] using h1

/-- Reindexing `sumFinQ` under a single transposition `swap a b`. -/
theorem sumFinQ_swap {n : Nat} (a b : Fin n) (f : Fin n → Q) :
    sumFinQ n (fun i => f ((swap a b).toFun i)) ≈ sumFinQ n f := by
  by_cases hab : a = b
  · subst hab
    apply SumFinQ.congr; intro i
    simp only [swap]
    by_cases hi : i = a <;> simp [hi, Q.eq_refl]
  · have hpt : ∀ i : Fin n,
        f ((swap a b).toFun i) ≈
        (f i + (if i = a then f b - f a else 0)) + (if i = b then f a - f b else 0) := by
      intro i
      simp only [swap]
      by_cases hia : i = a
      · subst hia
        simp only [ite_true, hab, ite_false]
        exact Q.eq_symm (Q.eq_trans (Q.add_zero _)
          (Q.eq_trans (Q.add_comm (f i) (f b - f i)) (Q.sub_add_cancel (f b) (f i))))
      · by_cases hib : i = b
        · subst hib
          have hba : i ≠ a := hia
          simp only [hba, ite_false, ite_true]
          exact Q.eq_symm (Q.eq_trans (Q.add_congr (Q.add_zero _) (Q.eq_refl _))
            (Q.eq_trans (Q.add_comm (f i) (f a - f i)) (Q.sub_add_cancel (f a) (f i))))
        · simp only [hia, hib, ite_false]
          exact Q.eq_symm (Q.eq_trans (Q.add_zero _) (Q.add_zero _))
    have hsum1 := SumFinQ.congr hpt
    have hsum2 : sumFinQ n (fun i => (f i + (if i = a then f b - f a else 0)) + (if i = b then f a - f b else 0)) ≈
        (sumFinQ n f + (f b - f a)) + (f a - f b) :=
      Q.eq_trans (SumFinQ.add (fun i => f i + (if i = a then f b - f a else 0)) (fun i => if i = b then f a - f b else 0))
        (Q.add_congr (Q.eq_trans (SumFinQ.add f (fun i => if i = a then f b - f a else 0))
                       (Q.add_congr (Q.eq_refl _) (SumFinQ.single a (f b - f a))))
                     (SumFinQ.single b (f a - f b)))
    have hcancel : (f b - f a) + (f a - f b) ≈ 0 :=
      Q.eq_trans (Q.sub_add_sub_cancel (f b) (f a) (f b)) (Q.sub_self (f b))
    have hsum3 : (sumFinQ n f + (f b - f a)) + (f a - f b) ≈ sumFinQ n f :=
      Q.eq_trans (Q.add_assoc _ _ _) (Q.eq_trans (Q.add_congr (Q.eq_refl _) hcancel) (Q.add_zero _))
    exact Q.eq_trans hsum1 (Q.eq_trans hsum2 hsum3)

/-- Reindexing `sumFinInt` under a single transposition `swap a b`. -/
theorem sumFinInt_swap {n : Nat} (a b : Fin n) (f : Fin n → Int) :
    sumFinInt n (fun i => f ((swap a b).toFun i)) = sumFinInt n f := by
  by_cases hab : a = b
  · subst hab
    apply SumFinInt.ext; intro i
    simp only [swap]; by_cases hi : i = a <;> simp [hi]
  · have hpt : ∀ i : Fin n,
        f ((swap a b).toFun i) =
        f i + (if i = a then f b - f a else 0) + (if i = b then f a - f b else 0) := by
      intro i; simp only [swap]
      by_cases hia : i = a
      · subst hia; simp [hab]; omega
      · by_cases hib : i = b
        · subst hib; simp [hia]; omega
        · simp [hia, hib]
    rw [SumFinInt.ext hpt, SumFinInt.add, SumFinInt.add,
        SumFinInt.single a (f b - f a), SumFinInt.single b (f a - f b)]
    omega

/-- Reindexing `sumFinQ` under ANY constructive bijection `σ : FinPerm n`. -/
theorem sumFinQ_perm : ∀ {n : Nat} (σ : FinPerm n) (f : Fin n → Q),
    sumFinQ n (fun i => f (σ.toFun i)) ≈ sumFinQ n f := by
  intro n
  induction n with
  | zero => intro _ _; exact Q.eq_refl 0
  | succ m ih =>
    intro σ f
    let k := σ.invFun (Fin.last m)
    let τ := comp σ (swap k (Fin.last m))
    have hlast : τ.toFun (Fin.last m) = Fin.last m := by
      dsimp only [τ, comp, swap, k]
      split
      · rename_i hk
        exact (congrArg σ.toFun hk).trans (σ.right_inv (Fin.last m))
      · simp only [ite_true]; exact σ.right_inv (Fin.last m)
    have hne_last : ∀ i : Fin m, i.castSucc ≠ Fin.last m := fun i h => by
      have hv := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at hv; omega
    have hlt_to : ∀ i : Fin m, (τ.toFun i.castSucc).val < m := by
      intro i
      have hne : τ.toFun i.castSucc ≠ Fin.last m := fun heq =>
        hne_last i (τ.toFun_inj (heq.trans hlast.symm))
      have hlt := (τ.toFun i.castSucc).isLt
      have hval : (τ.toFun i.castSucc).val ≠ m := fun h => hne (Fin.ext h)
      omega
    have hlt_inv : ∀ i : Fin m, (τ.invFun i.castSucc).val < m := by
      intro i
      have hne : τ.invFun i.castSucc ≠ Fin.last m := by
        intro heq
        have h1 := congrArg τ.toFun heq
        rw [τ.right_inv, hlast] at h1
        exact hne_last i h1
      have hlt := (τ.invFun i.castSucc).isLt
      have hval : (τ.invFun i.castSucc).val ≠ m := fun h => hne (Fin.ext h)
      omega
    let τ' : FinPerm m :=
      ⟨fun i => ⟨(τ.toFun i.castSucc).val, hlt_to i⟩,
       fun i => ⟨(τ.invFun i.castSucc).val, hlt_inv i⟩,
       fun i => by
         apply Fin.ext
         have h1 : (⟨(τ.toFun i.castSucc).val, hlt_to i⟩ : Fin m).castSucc = τ.toFun i.castSucc :=
           Fin.ext rfl
         simp only [h1, τ.left_inv]; rfl,
       fun i => by
         apply Fin.ext
         have h1 : (⟨(τ.invFun i.castSucc).val, hlt_inv i⟩ : Fin m).castSucc = τ.invFun i.castSucc :=
           Fin.ext rfl
         simp only [h1, τ.right_inv]; rfl⟩
    have hstep1 : sumFinQ (m + 1) (fun i => f (σ.toFun i)) ≈
        sumFinQ (m + 1) (fun i => f (τ.toFun i)) :=
      Q.eq_symm (sumFinQ_swap k (Fin.last m) (fun i => f (σ.toFun i)))
    have hstep2 : sumFinQ (m + 1) (fun i => f (τ.toFun i)) ≈ sumFinQ (m + 1) f := by
      simp only [sumFinQ, hlast]
      have hcast : ∀ i : Fin m, f (τ.toFun i.castSucc) ≈ f (τ'.toFun i).castSucc := fun i => by
        have : (τ'.toFun i).castSucc = τ.toFun i.castSucc := Fin.ext rfl
        rw [this]; exact Q.eq_refl _
      have hrec := Q.eq_trans (SumFinQ.congr hcast) (ih τ' (fun i => f i.castSucc))
      exact Q.add_congr hrec (Q.eq_refl _)
    exact Q.eq_trans hstep1 hstep2

/-- Reindexing `sumFinInt` under ANY constructive bijection `σ : FinPerm n`. -/
theorem sumFinInt_perm {n : Nat} (σ : FinPerm n) (f : Fin n → Int) :
    sumFinInt n (fun i => f (σ.toFun i)) = sumFinInt n f := by
  have h1 := sumFinQ_perm σ (fun i => Q.ofInt (f i))
  have h2 := Q.eq_trans (SumFinQ.ofInt_sum (fun i => f (σ.toFun i)))
    (Q.eq_trans h1 (Q.eq_symm (SumFinQ.ofInt_sum f)))
  exact Q.ofInt_eq.1 h2

/-! ### Constructive Selection Sort over `Q` (Non-Increasing Order) -/

/-- Recursive scan finding an index `m` in `{idx, ..., n - 1}` maximizing `val`. -/
def argmaxGo {n : Nat} (val : Fin n → Q) (idx : Nat) (hidx : idx < n) (best : Fin n) : Fin n :=
  let best' := if val best ≤q val ⟨idx, hidx⟩ then ⟨idx, hidx⟩ else best
  if h : idx + 1 < n then argmaxGo val (idx + 1) h best' else best'
termination_by n - idx

/-- Find an index `m` with `k ≤ m < n` maximizing `val m` over `Q`. -/
def argmaxFrom {n : Nat} (val : Fin n → Q) (k : Nat) (hk : k < n) : Fin n :=
  argmaxGo val k hk ⟨k, hk⟩

private theorem argmaxGo_ge_best {n : Nat} (val : Fin n → Q)
    (idx : Nat) (hidx : idx < n) (best : Fin n) :
    val best ≤q val (argmaxGo val idx hidx best) := by
  unfold argmaxGo
  let best' := if val best ≤q val ⟨idx, hidx⟩ then ⟨idx, hidx⟩ else best
  have hb : val best ≤q val best' := by
    dsimp only [best']
    by_cases hcmp : val best ≤q val ⟨idx, hidx⟩
    · simp only [hcmp, ite_true]
    · simp only [hcmp, ite_false]; exact Q.le_refl _
  by_cases hnext : idx + 1 < n
  · simp only [hnext, dite_true]
    exact Q.le_trans hb (argmaxGo_ge_best val (idx + 1) hnext best')
  · simp only [hnext, dite_false]; exact hb
termination_by n - idx

private theorem argmaxGo_ge_range {n : Nat} (val : Fin n → Q)
    (idx : Nat) (hidx : idx < n) (best : Fin n) (j : Fin n) (hj : idx ≤ j.val) :
    val j ≤q val (argmaxGo val idx hidx best) := by
  unfold argmaxGo
  let best' := if val best ≤q val ⟨idx, hidx⟩ then ⟨idx, hidx⟩ else best
  have hcur : val ⟨idx, hidx⟩ ≤q val best' := by
    dsimp only [best']
    by_cases hcmp : val best ≤q val ⟨idx, hidx⟩
    · simp only [hcmp, ite_true]; exact Q.le_refl _
    · simp only [hcmp, ite_false]
      cases Q.le_total (val best) (val ⟨idx, hidx⟩) with
      | inl h => exact False.elim (hcmp h)
      | inr h => exact h
  by_cases heq : j.val = idx
  · have hj_eq : j = ⟨idx, hidx⟩ := Fin.ext heq
    rw [hj_eq]
    by_cases hnext : idx + 1 < n
    · simp only [hnext, dite_true]
      exact Q.le_trans hcur (argmaxGo_ge_best val (idx + 1) hnext best')
    · simp only [hnext, dite_false]; exact hcur
  · have hjgt : idx + 1 ≤ j.val := by omega
    have hnext : idx + 1 < n := by have := j.isLt; omega
    simp only [hnext, dite_true]
    exact argmaxGo_ge_range val (idx + 1) hnext best' j hjgt
termination_by n - idx

private theorem argmaxGo_val_ge {n : Nat} (val : Fin n → Q)
    (idx : Nat) (hidx : idx < n) (best : Fin n) (k : Nat)
    (hk : k ≤ idx) (hbest : k ≤ best.val) :
    k ≤ (argmaxGo val idx hidx best).val := by
  unfold argmaxGo
  let best' := if val best ≤q val ⟨idx, hidx⟩ then ⟨idx, hidx⟩ else best
  have hb : k ≤ best'.val := by
    dsimp only [best']
    by_cases hcmp : val best ≤q val ⟨idx, hidx⟩
    · simp only [hcmp, ite_true]; exact hk
    · simp only [hcmp, ite_false]; exact hbest
  by_cases hnext : idx + 1 < n
  · simp only [hnext, dite_true]
    exact argmaxGo_val_ge val (idx + 1) hnext best' k (by omega) hb
  · simp only [hnext, dite_false]; exact hb
termination_by n - idx

theorem argmaxFrom_spec {n : Nat} (val : Fin n → Q) (k : Nat) (hk : k < n) :
    k ≤ (argmaxFrom val k hk).val ∧
    ∀ j : Fin n, k ≤ j.val → val j ≤q val (argmaxFrom val k hk) :=
  ⟨argmaxGo_val_ge val k hk ⟨k, hk⟩ k (Nat.le_refl k) (Nat.le_refl k),
   fun j hj => argmaxGo_ge_range val k hk ⟨k, hk⟩ j hj⟩

/-- One step of constructive selection sort at position `k`:
swaps `k` with the argmax over `{k, ..., n - 1}`. -/
def sortStep {n : Nat} (g : Fin n → Q) (k : Nat) (σ : FinPerm n) : FinPerm n :=
  if hk : k < n then
    let m := argmaxFrom (fun i => g (σ.toFun i)) k hk
    comp σ (swap ⟨k, hk⟩ m)
  else σ

/-- Iterated constructive selection sort for `k` steps (`k = 0 .. n`). -/
def sortPrefix {n : Nat} (g : Fin n → Q) : Nat → FinPerm n
  | 0 => id n
  | k + 1 => sortStep g k (sortPrefix g k)

/-- Full constructive non-increasing sort permutation of `Fin n` by `g : Fin n → Q`. -/
def sortDesc {n : Nat} (g : Fin n → Q) : FinPerm n :=
  sortPrefix g n

theorem sortPrefix_inv {n : Nat} (g : Fin n → Q) :
    ∀ (k : Nat) (i j : Fin n), i.val < k → i.val ≤ j.val →
      g ((sortPrefix g k).toFun j) ≤q g ((sortPrefix g k).toFun i) := by
  intro k
  induction k with
  | zero => intro i _ hi; omega
  | succ m ih =>
    intro i j hi hij
    simp only [sortPrefix, sortStep]
    by_cases hm : m < n
    · simp only [hm, dite_true]
      let σ := sortPrefix g m
      let best := argmaxFrom (fun x => g (σ.toFun x)) m hm
      have ⟨hbest_ge, hbest_max⟩ := argmaxFrom_spec (fun x => g (σ.toFun x)) m hm
      have hfix : ∀ x : Fin n, x.val < m → (swap ⟨m, hm⟩ best).toFun x = x := by
        intro x hx
        simp only [swap]
        have h1 : x ≠ ⟨m, hm⟩ := fun h => by have hv : x.val = m := congrArg Fin.val h; omega
        have h2 : x ≠ best := fun h => by have hv : x.val = best.val := congrArg Fin.val h; omega
        simp [h1, h2]
      have hge_m : ∀ x : Fin n, m ≤ x.val → m ≤ ((swap ⟨m, hm⟩ best).toFun x).val := by
        intro x hx
        simp only [swap]
        by_cases h1 : x = ⟨m, hm⟩
        · simp only [h1, ite_true]; exact hbest_ge
        · simp only [h1, ite_false]
          by_cases h2 : x = best
          · simp only [h2, ite_true]; exact Nat.le_refl m
          · simp only [h2, ite_false]; exact hx
      by_cases him : i.val < m
      · have hfi : (comp σ (swap ⟨m, hm⟩ best)).toFun i = σ.toFun i := by
          simp only [comp, hfix i him]
        change g ((comp σ (swap ⟨m, hm⟩ best)).toFun j) ≤q g ((comp σ (swap ⟨m, hm⟩ best)).toFun i)
        rw [hfi]
        by_cases hjm : j.val < m
        · have hfj : (comp σ (swap ⟨m, hm⟩ best)).toFun j = σ.toFun j := by
            simp only [comp, hfix j hjm]
          rw [hfj]; exact ih i j him hij
        · have hge := hge_m j (by omega)
          exact ih i ((swap ⟨m, hm⟩ best).toFun j) him (by omega)
      · have hm_le_j : m ≤ j.val := by omega
        have hi_eq : i = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega)
        have hfi : (comp σ (swap ⟨m, hm⟩ best)).toFun i = σ.toFun best := by
          simp only [comp, swap, hi_eq, ite_true]
        change g ((comp σ (swap ⟨m, hm⟩ best)).toFun j) ≤q g ((comp σ (swap ⟨m, hm⟩ best)).toFun i)
        rw [hfi]
        have hge := hge_m j hm_le_j
        exact hbest_max ((swap ⟨m, hm⟩ best).toFun j) hge
    · simp only [hm, dite_false]
      have hilt := i.isLt
      exact ih i j (by omega) hij

/-- Main constructive sorting theorem (ZERO `Classical.choice`):
`sortDesc g` is an explicit bijection `Fin n ≃ Fin n` such that `g ∘ sortDesc g` is non-increasing. -/
theorem sortDesc_antitone {n : Nat} (g : Fin n → Q) {i j : Fin n} (hij : i.val ≤ j.val) :
    g ((sortDesc g).toFun j) ≤q g ((sortDesc g).toFun i) :=
  sortPrefix_inv g n i j i.isLt hij

end FinPerm
end RegGraph
end UniversalExpander
