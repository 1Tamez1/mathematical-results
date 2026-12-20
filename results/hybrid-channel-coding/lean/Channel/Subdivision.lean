import Channel.Intrinsic
import Channel.FullCover
import Channel.ScalarRank

/-! Theorem 8 starting with the entire closed affine subdivision.
No relative-interior witnesses or regularity hypotheses on the query
are needed as input. The supplied formulas agree wherever cells meet
because they represent one function. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory Module Set
open scoped Classical
noncomputable section

variable {ι κ : Type} {d s m : ℕ} {P : Problem d s m}

structure Subdivision (P : Problem d s m) (ι : Type) where
  convex : Convex ℝ P.domain
  nonempty : P.domain.Nonempty
  cell : ι → Set (Vec d)
  closed : ∀ i, IsClosed (cell i)
  subset : ∀ i, cell i ⊆ P.domain
  cover : ∀ x ∈ P.domain, ∃ i, x ∈ cell i
  linear : ι → Vec d →ₗ[ℝ] Vec m
  offset : ι → Vec m
  formula : ∀ i, ∀ x ∈ cell i, P.value x = linear i x + offset i

namespace Subdivision
variable [Fintype ι] (D : Subdivision P ι)

include D in
lemma continuous : ContinuousOn P.value P.domain := by
  apply continuousOn_iff_isClosed.mpr
  intro T h
  let S := ⋃ i, D.cell i ∩ (fun x => D.linear i x + D.offset i) ⁻¹' T
  have b : IsClosed S := isClosed_iUnion_of_finite fun i => (D.closed i).inter
    (h.preimage ((D.linear i).continuous_of_finiteDimensional.add continuous_const))
  refine ⟨S,b,Set.ext ?_⟩
  intro x
  constructor
  · rintro ⟨w,v⟩
    obtain ⟨i,u⟩ := D.cover x v
    exact ⟨Set.mem_iUnion.mpr ⟨i,u,show D.linear i x + D.offset i ∈ T by
      rwa [← D.formula i x u]⟩,v⟩
  rintro ⟨w,v⟩
  obtain ⟨i,u,q⟩ := Set.mem_iUnion.mp w
  exact ⟨show P.value x ∈ T by rw [D.formula i x u]; exact q,v⟩

def indices := {i : ι // Full P (D.cell i)}

instance index_fintype : Fintype D.indices := by unfold indices; infer_instance

lemma cover_full (x) (v : x ∈ P.domain) : ∃ i : D.indices, x ∈ D.cell i.val := by
  obtain ⟨i,h,q⟩ := full_cover D.convex D.closed D.cover v
  exact ⟨⟨i,h⟩,q⟩

instance index_nonempty : Nonempty D.indices := by
  obtain ⟨x,v⟩ := D.nonempty
  exact (D.cover_full x v).nonempty

def core : Pieces P D.indices where
  convex := D.convex
  continuous := D.continuous
  cell i := D.cell i.val
  closed i := D.closed i.val
  subset i := D.subset i.val
  cover := D.cover_full
  full i := by
    obtain ⟨x,t,h,z⟩ := i.property
    exact ⟨x,z (patch_center P x h.le),t,h,fun u y b => z ⟨_,y,b,rfl⟩⟩
  linear i := D.linear i.val
  offset i := D.offset i.val
  formula i := D.formula i.val

def rank := Finset.univ.sup
  (fun i : D.indices => finrank ℝ ((hidden P).map (D.linear i.val)))

theorem intrinsic : IsLeast (chartDims P) D.rank ∧ IsGreatest (sliceDims P) D.rank :=
  D.core.intrinsic

theorem independent [Fintype κ] (H : Subdivision P κ) : D.rank = H.rank :=
  D.core.rank_unique H.core

theorem orders :
    ∃ μ : Measure (Vec d), ∀ k : ℕ, ∃ K : ℝ, Comparable P D.rank k μ K :=
  theorem_eight D.core

theorem scalar (h : 0 < D.rank) :
    ∃ μ K, ScalarQuery.Comparable P (D.rank-1) μ K :=
  ScalarQuery.rank_orders D.core h

theorem side_iff :
    D.rank = 0 ↔ ∃ G : Vec s → Vec m, Measurable G ∧ ContinuousOn G (P.side '' P.domain) ∧
       ∀ x ∈ P.domain, G (P.side x) = P.value x :=
  D.core.rank_zero_iff

end Subdivision
end
end Channel.Query
