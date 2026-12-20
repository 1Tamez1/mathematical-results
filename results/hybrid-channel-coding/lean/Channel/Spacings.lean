import Channel.OrderedLaw
import Mathlib.LinearAlgebra.Matrix.Block

/-! Running sums and consecutive differences are inverse linear maps.
Running sums preserve Lebesgue volume by a triangular determinant. -/
namespace Channel.Simplex
open Presentation.Mesh MeasureTheory Query Finset
open scoped Classical ENNReal
noncomputable section

variable {r : ℕ}

def lower (r : ℕ) : Matrix (Fin r) (Fin r) ℝ := Matrix.of (fun i j => if j ≤ i then 1 else 0)

def running (z : Vec r) : Vec r := Matrix.toLin' (lower r) z
def before (x : Vec r) (j : Fin r) :=
  if _ : j.val = 0 then 0 else x ⟨j.val-1,by omega⟩
def gaps (x : Vec r) : Vec r := fun j => x j - before x j

lemma lower_det (r : ℕ) : (lower r).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [lower]
  intro i j h
  change i < j at h
  simp [lower,h.not_ge]

lemma run_sum (z : Vec r) (i : Fin r) : running z i = ∑ j ∈ Iic i, z j := by
  have e : Iic i = univ.filter (fun j => j ≤ i) := by ext; simp
  rw [e,Finset.sum_filter]
  simp [running,lower,Matrix.mulVec,dotProduct,ite_mul]

lemma before_sum (z : Vec r) (i : Fin r) : before (running z) i = ∑ j ∈ Iio i, z j := by
  unfold before
  split
  next h =>
    have e : Iio i = ∅ := by ext; simp; omega
    rw [e,sum_empty]
  next h =>
    rw [run_sum]
    congr 1
    ext j
    rw [mem_Iic,mem_Iio]
    change j.val ≤ i.val-1 ↔ j.val < i.val
    omega

lemma gaps_run (z : Vec r) : gaps (running z) = z := by
  funext i
  rw [gaps,run_sum,before_sum,← Iio_insert,sum_insert (by simp),add_sub_cancel_right]

lemma run_gaps (x : Vec r) : running (gaps x) = x := by
  have inj : Function.Injective (Matrix.toLin' (lower r)) :=
    Function.LeftInverse.injective (g:=gaps) gaps_run
  obtain ⟨z,h⟩ := LinearMap.surjective_of_injective inj x
  change running z = x at h
  rw [← h,gaps_run]

lemma run_preserves (r : ℕ) : MeasurePreserving (running (r:=r)) volume volume := by
  refine ⟨(Matrix.toLin' (lower r)).continuous_of_finiteDimensional.measurable,?_⟩
  have u := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (show (lower r).det ≠ 0 from (lower_det _).trans_ne one_ne_zero)
  rw [lower_det,inv_one,abs_one,ENNReal.ofReal_one,one_smul] at u
  exact u

lemma gaps_dist (x y : Vec r) : dist (gaps x) (gaps y) ≤ 2 * dist x y := by
  rw [dist_pi_le_iff (by positivity)]
  intro j
  have t : dist (before x j) (before y j) ≤ dist x y := by
    unfold before
    split
    · simp
    exact dist_le_pi_dist _ _ _
  rw [two_mul]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (dist_le_pi_dist x y j) t)

lemma gaps_cont (r : ℕ) : Continuous (gaps (r:=r)) :=
  (LipschitzWith.of_dist_le_mul (K:=⟨2,by norm_num⟩) (gaps_dist (r:=r))).continuous

lemma run_dist (x y : Vec r) : dist (running x) (running y) ≤ (r:ℝ) * dist x y := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq,run_sum,run_sum,← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have t (j : Fin r) (_ : j ∈ Iic i) : |x j - y j| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ _
  refine (sum_le_sum t).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    ((card_le_univ (Iic i)).trans_eq (Fintype.card_fin r))) dist_nonneg

end
end Channel.Simplex
