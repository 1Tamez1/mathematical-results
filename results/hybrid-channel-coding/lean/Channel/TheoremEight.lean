import Channel.RankZero

/-! Noiseless recovery of a piecewise affine query without sending a
piece label. The chart uses the full ambient input space. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι] {d s m k : ℕ} {P : Problem d s m}
    {L ε δ p : ℝ} (D : Pieces P ι)

include D

omit [Nonempty ι] in
lemma Pieces.ambient : ∃ J : ℝ, 1 ≤ J ∧ Nonempty (Chart P d 1 J) := by
  obtain ⟨C,c,⟨F⟩⟩ := frame_exists (K:=1) P.compact continuousOn_id
    (by intro x _ y _; simp)
  obtain ⟨g,b,h⟩ := D.lipschitz.extend_pi
  refine ⟨max 1 (D.totalSpeed*C),le_max_left _ _,⟨F.feature,fun _ => 0,
    fun _ _ z => g (F.undo z),F.mem,F.nonexp,?_,F.feature_meas,measurable_const,
    b.continuous.measurable.comp (F.undo_meas.comp (measurable_snd.comp measurable_snd))⟩⟩
  intro x hx y
  rw [h hx]
  refine (b.dist_le_mul _ _).trans
    ((mul_le_mul_of_nonneg_left (F.accuracy x hx y) D.total_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

theorem Pieces.noiseless_one (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) (q : 0 ≤ p)
    (b : d ≤ k ∨ 2 ≤ k ∨ 1 ≤ k ∧ 0 < p) :
    Worst P k L ε 0 p 1 ∧ size P k L ε 0 p = 1 := by
  obtain ⟨J,c,⟨A⟩⟩ := D.ambient
  have j := zero_lt_one.trans_le c
  have w := (Channel.noiseless_one d (div_pos u j) ((div_le_one j).mpr (v.trans c)) l q b).1
  have g : Worst P k L ε 0 p 1 := A.worst (zero_le_one.trans l) j u.le w
  exact ⟨g,single_message g (fun _ z => z.one D.nonempty)⟩

theorem Pieces.zero_size (h : D.rank = 0) (k : ℕ) (l : 0 ≤ L) (u : 0 ≤ ε) (δ : ℝ)
    (q : 0 ≤ p) : size P k L ε δ p = 1 :=
  single_message ((D.zero_code h k l u δ).1.worst q) fun _ z => z.one D.nonempty

end
end Channel.Query
