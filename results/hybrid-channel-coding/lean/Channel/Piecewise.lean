import Channel.Queries
import Mathlib.Topology.Separation.Connected

/-! Regularity of a continuous selection among finitely many affine
formulas on a convex set. A segment supplies a connected interval of
scalar distances. The piecewise linear estimates cover that interval. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory
open scoped Classical NNReal ENNReal
noncomputable section

variable {ι : Type} {d s m r : ℕ} {P : Problem d s m} {x y z : Vec d}

def speed {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ₗ[ℝ] F) : ℝ := ‖f.toContinuousLinearMap‖

lemma speed_nonneg {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ₗ[ℝ] F) : 0 ≤ speed f := norm_nonneg _

lemma speed_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ₗ[ℝ] F) (x y : E) : dist (f x) (f y) ≤ speed f * dist x y :=
  f.toContinuousLinearMap.lipschitz.dist_le_mul x y

lemma from_left (u : z ∈ segment ℝ x y) : dist z x ≤ dist x y := by
  obtain ⟨a,b,ha,hb,e,rfl⟩ := u
  have v : a • x + b • y - x = b • (y-x) := by
    conv_lhs => rhs; rw [← one_smul ℝ x,← e,add_smul]
    rw [smul_sub]
    abel
  rw [dist_eq_norm,v,norm_smul,Real.norm_of_nonneg hb,dist_comm x y,dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

namespace Pieces

variable (D : Pieces P ι)

def spanInterval (x y : Vec d) (i : ι) :=
  let center := dist (P.value x) (D.linear i x + D.offset i)
  let rad := speed (D.linear i) * dist x y
  Set.Icc (center-rad) (center+rad)

lemma covered (vx : x ∈ P.domain) (vy : y ∈ P.domain) :
    Set.Icc (0:ℝ) (dist (P.value x) (P.value y)) ⊆ ⋃ i, D.spanInterval x y i := by
  let f (z : Vec d) := dist (P.value x) (P.value z)
  have g : ContinuousOn f (segment ℝ x y) :=
    ((continuous_const.dist continuous_id).comp_continuousOn
      (D.continuous.mono (D.convex.segment_subset vx vy)))
  have p := (convex_segment x y).isPreconnected.image f g
  have low : 0 ∈ f '' segment ℝ x y := ⟨x,left_mem_segment _ _ _,dist_self _⟩
  have top : dist (P.value x) (P.value y) ∈ f '' segment ℝ x y :=
    ⟨y,right_mem_segment _ _ _,rfl⟩
  refine (p.Icc_subset low top).trans ?_
  rintro _ ⟨z,h,rfl⟩
  obtain ⟨i,u⟩ := D.cover z (D.convex.segment_subset vx vy h)
  have t : dist (P.value z) (D.linear i x + D.offset i) ≤ speed (D.linear i) * dist x y := by
    rw [D.formula i z u,dist_add_right]
    exact (speed_le _ _ _).trans (mul_le_mul_of_nonneg_left (from_left h) (speed_nonneg _))
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  simp only [f,spanInterval,Set.mem_Icc]
  constructor <;> linarith [dist_triangle (P.value x) (P.value z) (D.linear i x + D.offset i),
    dist_triangle_right (P.value x) (P.value z) (D.linear i x + D.offset i)]

variable [Fintype ι]

def totalSpeed := ∑ i, 2 * speed (D.linear i)

lemma total_nonneg : 0 ≤ D.totalSpeed :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (speed_nonneg _)

omit [Fintype ι] in
lemma interval_cost (x y : Vec d) (i : ι) :
    volume (D.spanInterval x y i) =
      ENNReal.ofReal ((2 * speed (D.linear i)) * dist x y) := by
  simp only [spanInterval,Real.volume_Icc]
  congr 1
  ring

lemma bound (vx : x ∈ P.domain) (vy : y ∈ P.domain) :
    dist (P.value x) (P.value y) ≤ D.totalSpeed * dist x y := by
  have v := (measure_mono (μ:=volume) (D.covered vx vy)).trans
    (measure_iUnion_fintype_le volume (D.spanInterval x y))
  rw [Real.volume_Icc,sub_zero] at v
  simp only [D.interval_cost] at v
  have u (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ 2 * speed (D.linear i) * dist x y :=
    mul_nonneg (mul_nonneg (by norm_num) (speed_nonneg _)) dist_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg u,← Finset.sum_mul] at v
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg D.total_nonneg dist_nonneg)).mp v

lemma lipschitz : LipschitzOnWith ⟨D.totalSpeed,D.total_nonneg⟩ P.value P.domain :=
  LipschitzOnWith.of_dist_le_mul fun _ vx _ vy => D.bound vx vy

end Pieces
end
end Channel.Query

