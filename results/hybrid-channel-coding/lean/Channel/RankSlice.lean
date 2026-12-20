import Channel.RankChart
import Channel.QueryOrders

/-! A rank-attaining affine piece contains a nonexpanding cube on a
single side fiber. The distribution witnessing the converse can be chosen
before all the channel parameters. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι] {d s m r : ℕ} {P : Problem d s m}

lemma cube_norm {x : Vec r} (h : Cube x) : ‖x‖ ≤ 1 := by
  rw [← dist_zero_right,← within_dist zero_le_one]
  intro i
  simp only [Pi.zero_apply,zero_add]
  exact ⟨(h i).2,by linarith [(h i).1]⟩

lemma scaled_dist {t : ℝ} (p : 0 ≤ t) (x y : Vec r) :
    dist (t • x) (t • y) = t * dist x y := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg p,dist_eq_norm]

theorem Pieces.slice (D : Pieces P ι) :
    ∃ C : ℝ, 1 ≤ C ∧ Nonempty (Slice P D.rank C) := by
  obtain ⟨i,e⟩ := D.max_piece
  obtain ⟨x,h,ρ,pρ,ball⟩ := D.full i
  obtain ⟨J,H,hJ,w⟩ := lift_basis (hidden P) (D.linear i) e
  have jp := speed_nonneg J
  let t := min 1 ρ / (1 + speed J)
  have p : 0 < t := by unfold t; positivity
  have small : t * speed J ≤ min 1 ρ := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) p.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  let φ (y : Vec D.rank) := x + t • J y
  let G (z : Vec m) := t⁻¹ • H (z - P.value x)
  have pc := J.continuous_of_finiteDimensional
  have gc := H.continuous_of_finiteDimensional
  have φc : Continuous φ := by unfold φ; fun_prop
  have Gc : Continuous G := by unfold G; fun_prop
  have v (y : Vec D.rank) (hy : Cube y) : φ y ∈ D.cell i := by
    apply ball _ ((tangent P).smul_mem _ (hJ y).1)
    rw [norm_smul,Real.norm_of_nonneg p.le]
    have z := speed_le J y 0
    rw [map_zero,dist_zero_right,dist_zero_right] at z
    exact (mul_le_mul_of_nonneg_left (z.trans (mul_le_of_le_one_right jp (cube_norm hy)))
      p.le).trans (small.trans (min_le_right _ _))
  have inv (y : Vec D.rank) (hy : Cube y) : G (P.value (φ y)) = y := by
    unfold G
    rw [D.formula i _ (v y hy),D.formula i x h,add_sub_add_right_eq_sub]
    unfold φ
    rw [map_add,add_sub_cancel_left,map_smul,map_smul,w,inv_smul_smul₀ p.ne']
  refine ⟨max 1 (t⁻¹ * speed H),le_max_left _ _,⟨φ,P.side x,G,φc.measurable,Gc.measurable,
    fun y hy => D.subset i (v y hy),?_,?_,?_⟩⟩
  · intro y _
    have z : P.side (J y) = 0 := (hJ y).2
    unfold φ
    rw [map_add,map_smul,z,smul_zero,add_zero]
  · intro a _ b _
    unfold φ
    rw [dist_add_left,scaled_dist p.le]
    refine (mul_le_mul_of_nonneg_left (speed_le J _ _) p.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left dist_nonneg (small.trans (min_le_left _ _))
  intro y hy z
  conv_lhs => lhs; rw [← inv y hy]
  unfold G
  rw [scaled_dist (inv_nonneg.mpr p.le)]
  refine (mul_le_mul_of_nonneg_left (speed_le H _ _) (inv_nonneg.mpr p.le)).trans ?_
  rw [dist_sub_right,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

theorem theorem_eight (D : Pieces P ι) :
    ∃ μ : Measure (Vec d), ∀ k : ℕ, ∃ K : ℝ, Comparable P D.rank k μ K := by
  obtain ⟨C,c,⟨A⟩⟩ := D.chart
  obtain ⟨J,j,⟨V⟩⟩ := D.slice
  exact ⟨V.law (uniform D.rank),fun k => ⟨_,chart_slice A V c j k⟩⟩

end
end Channel.Query
