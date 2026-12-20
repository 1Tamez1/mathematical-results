import Channel.Projection
import Channel.TheoremOne

/-! Side information and vector queries. Inputs and outputs use the maximum
metric. Realizations in ambient spaces avoid subtype Borel conventions. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory Module
open scoped Classical
noncomputable section

structure Problem (d s m : ℕ) where
  domain : Set (Vec d)
  compact : IsCompact domain
  side : Vec d →ₗ[ℝ] Vec s
  value : Vec d → Vec m

variable {d s m r k M B : ℕ} {L ε δ p C : ℝ} {μ : Measure (Vec d)}
  {P : Problem d s m}

def tangent (P : Problem d s m) :=
  Submodule.span ℝ {v | ∃ x ∈ P.domain, ∃ y ∈ P.domain, x-y = v}

def hidden (P : Problem d s m) := tangent P ⊓ LinearMap.ker P.side

lemma difference_mem {x y : Vec d} (u : x ∈ P.domain) (v : y ∈ P.domain) :
    x-y ∈ tangent P := Submodule.subset_span ⟨x,u,y,v,rfl⟩

/-- Full relative dimension means containing a relative ball. These
hypotheses allow compact closed pieces of shapes more general than
polyhedra. Only a finite cover is used, including all its ties. -/
structure Pieces (P : Problem d s m) (ι : Type) where
  convex : Convex ℝ P.domain
  continuous : ContinuousOn P.value P.domain
  cell : ι → Set (Vec d)
  closed : ∀ i, IsClosed (cell i)
  subset : ∀ i, cell i ⊆ P.domain
  cover : ∀ x ∈ P.domain, ∃ i, x ∈ cell i
  full : ∀ i, ∃ x ∈ cell i, ∃ ρ : ℝ, 0 < ρ ∧
    ∀ z ∈ tangent P, ‖z‖ ≤ ρ → x+z ∈ cell i
  linear : ι → Vec d →ₗ[ℝ] Vec m
  offset : ι → Vec m
  formula : ∀ i, ∀ x ∈ cell i, P.value x = linear i x + offset i

variable {ι : Type} [Fintype ι] [Nonempty ι]

def Pieces.residual (D : Pieces P ι) (i : ι) := (hidden P).map (D.linear i)

def Pieces.rank (D : Pieces P ι) : ℕ :=
  Finset.univ.sup (fun i => finrank ℝ (D.residual i))

omit [Nonempty ι] in
lemma Pieces.dims (D : Pieces P ι) (i : ι) : finrank ℝ (D.residual i) ≤ D.rank :=
  Finset.le_sup (f:=fun i => finrank ℝ (D.residual i)) (Finset.mem_univ _)

lemma Pieces.max_piece (D : Pieces P ι) :
    ∃ i, finrank ℝ (D.residual i) = D.rank := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => finrank ℝ (D.residual i))
  exact ⟨i,e.symm⟩

omit [Fintype ι] in
lemma Pieces.nonempty (D : Pieces P ι) : P.domain.Nonempty := by
  let i := Classical.arbitrary ι
  obtain ⟨x,h,_⟩ := D.full i
  exact ⟨x,D.subset i h⟩

structure Code (P : Problem d s m) (k M : ℕ) (L : ℝ) where
  analog : Vec d → Vec k
  digital : Vec d → Fin M
  decode : Fin M → Vec s → Vec k → Vec m
  bounded : ∀ x ∈ P.domain, Cube (analog x)
  speed : ∀ x ∈ P.domain, ∀ y ∈ P.domain, dist (analog x) (analog y) ≤ L * dist x y
  tag : Measurable digital
  table : Measurable (fun z : Fin M × Vec s × Vec k => decode z.1 z.2.1 z.2.2)

def Code.Good (A : Code P k M L) (ε δ : ℝ) (x : Vec d) :=
  ∀ z, Within δ (A.analog x) z →
    dist (P.value x) (A.decode (A.digital x) (P.side x) z) ≤ ε

lemma Code.additive (A : Code P k M L) (h : 0 ≤ δ) (x : Vec d) :
    A.Good ε δ x ↔ ∀ w : Vec k, ‖w‖ ≤ δ →
      ‖A.decode (A.digital x) (P.side x) (A.analog x + w) - P.value x‖ ≤ ε := by
  constructor
  · intro g w hw
    rw [← dist_eq_norm,dist_comm]
    apply g
    rw [within_dist h,dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact hw
  intro g z hz
  have b : ‖z - A.analog x‖ ≤ δ := by
    rw [← dist_eq_norm,dist_comm]
    exact (within_dist h).mp hz
  rw [dist_comm,dist_eq_norm]
  simpa using g _ b

def Prior (P : Problem d s m) (μ : Measure (Vec d)) :=
  IsProbabilityMeasure μ ∧ ∀ᵐ x ∂μ, x ∈ P.domain

def Pass (A : Code P k M L) (μ : Measure (Vec d)) (ε δ p : ℝ) :=
  ∃ E : Set (Vec d), MeasurableSet E ∧ μ.real E ≤ p ∧
    ∀ x ∈ P.domain, x ∉ E → A.Good ε δ x

def Worst (P : Problem d s m) (k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∀ μ, Prior P μ → ∃ A : Code P k M L, Pass A μ ε δ p

def AllPoints (P : Problem d s m) (k : ℕ) (L ε δ : ℝ) (M : ℕ) :=
  ∃ A : Code P k M L, ∀ x ∈ P.domain, A.Good ε δ x

def size (P : Problem d s m) (k : ℕ) (L ε δ p : ℝ) := minimum (Worst P k L ε δ p)
def fullSize (P : Problem d s m) (k : ℕ) (L ε δ : ℝ) := minimum (AllPoints P k L ε δ)

/-- A single nonexpanding cube feature, a Borel finite chart label, and
a combining decoder with a uniform error multiplier. -/
structure Chart (P : Problem d s m) (r B : ℕ) (C : ℝ) where
  feature : Vec d → Vec r
  index : Vec d → Fin B
  combine : Fin B → Vec s → Vec r → Vec m
  mem : ∀ x ∈ P.domain, Cube (feature x)
  nonexp : ∀ x ∈ P.domain, ∀ y ∈ P.domain, dist (feature x) (feature y) ≤ dist x y
  correct : ∀ x ∈ P.domain, ∀ y, dist (P.value x) (combine (index x) (P.side x) y) ≤
    C * dist (feature x) y
  feature_meas : Measurable feature
  index_meas : Measurable index
  combine_meas : Measurable (fun z : Fin B × Vec s × Vec r => combine z.1 z.2.1 z.2.2)

/-- A nonexpanding hard cube, with constant side and a recovery map from
the query coordinates. -/
structure Slice (P : Problem d s m) (r : ℕ) (C : ℝ) where
  point : Vec r → Vec d
  fixed : Vec s
  read : Vec m → Vec r
  point_meas : Measurable point
  read_meas : Measurable read
  inside : ∀ x, Cube x → point x ∈ P.domain
  constant : ∀ x, Cube x → P.side (point x) = fixed
  nonexp : ∀ x, Cube x → ∀ y, Cube y → dist (point x) (point y) ≤ dist x y
  correct : ∀ x, Cube x → ∀ z, dist x (read z) ≤ C * dist (P.value (point x)) z

end
end Channel.Query

