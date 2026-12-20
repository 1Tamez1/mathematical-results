import Constants.RareWeight

/-! Discard the bad columns before taking a maximum. -/
namespace BD.Optim.Lift
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

lemma total_line (F : (X → ℤ) →+ ℝ) :
    2*value F = (∑ i, |F (pick i)|)+|F 1| := by
  apply le_antisymm _ (absolute_line F)
  let v := best F + best F - 1
  have cmp : |F v| ≤ ∑ i, |F (pick i)| := by
    rw [eval_line F v]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    rcases best_bits F i with h|h <;> simp [v,h]
  have e : 2*value F = |F v + F 1| := by
    unfold value v
    rw [map_sub,map_add,sub_add_cancel,←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add cmp le_rfl)

lemma bad_peak (A : Matrix X X ℤ) {P : (X → Bool) → Prop} (h : pr P ≤ 0.01) :
    (𝔼 w, peak A w * flag (P w)) ≤ 0.18 * 𝔼 w, peak A w := by
  let F (w) := linearBorder A (vecBit w)
  have pay (z) := rare_weight (border_form A z) h
  have eq (w : X → Bool) : 2*peak A w = (∑ i, |F w (pick i)|)+|F w 1| := total_line _
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [mul_left_comm 2 (0.18:ℝ),mul_expect,mul_expect]
  simp_rw [←mul_assoc (2:ℝ),eq,add_mul,sum_mul]
  rw [expect_add_distrib,expect_add_distrib,expect_sum_comm,expect_sum_comm,
    mul_add,mul_sum]
  exact add_le_add (sum_le_sum fun i _ => pay _) (pay _)

theorem good_column (b : Binary A) (nz : A.det ≠ 0) (hn : 99 ≤ Fintype.card X)
    {P : (X → Bool) → Prop} (h : pr P ≤ 0.01) :
    ∃ w, ¬ P w ∧ 0.82 * (growth (Fintype.card X) * |(A.det:ℝ)|) ≤ peak A w := by
  let f (w) := peak A w - peak A w * flag (P w)
  obtain ⟨w,_,best⟩ := exists_max_image univ f univ_nonempty
  have e : 0.82 * (growth (Fintype.card X) * |(A.det:ℝ)|) ≤ f w := by
    apply le_trans _ (expect_le univ_nonempty best)
    unfold f
    rw [expect_sub_distrib]
    linarith only [peak_mean b hn,bad_peak A h]
  have hw : ¬ P w := by
    intro g
    simp only [f,flag_of _ g,mul_one,sub_self] at e
    have d : 0 < |(A.det:ℝ)| := abs_pos.mpr (by exact_mod_cast nz)
    unfold growth at e
    exact (by positivity : 0 < 0.82 * ((1+0.795*√((Fintype.card X:ℝ)+1))/2 * |(A.det:ℝ)|)).not_ge e
  exact ⟨w,hw,by simpa only [f,flag_not _ hw,mul_zero,sub_zero] using e⟩

end
end BD.Optim.Lift
