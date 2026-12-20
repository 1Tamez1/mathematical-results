import Constants.Bias

/-! Best row away from a small exceptional set under the biased law. -/
namespace BD.Optim.Drive
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

lemma tilt_rim {x : X → ℤ} (b : ∀ i, Bit (x i)) (z : ℤ)
    (F : (X ⊕ Unit → ℤ) →+ ℝ) :
    (𝔼 w, rho x w * F (rim (vecBit w) z)) =
      9/10 * F (rim x z) + 1/10 * F (rim (1-x) z) := by
  let c := F (pick (.inr ())) * (z:ℝ)
  let a (i) := F (pick (.inl i))
  have eq (y : X → ℤ) : F (rim y z) = c + ∑ i, a i * (y i:ℝ) := by
    rw [eval_line F,Fintype.sum_sum_type,Fintype.sum_unique (ι:=Unit),add_comm];rfl
  have t (w : X → Bool) : rho x w * F (rim (vecBit w) z) =
      rho x w * c + ∑ i, a i * (rho x w * (vecBit w i:ℝ)) := by
    rw [eq,mul_add,mul_sum]
    congr 1;exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [t]
  rw [expect_add_distrib,←expect_mul,rho_one b,expect_sum_comm]
  simp_rw [←mul_expect,rho_bit b,eq]
  simp only [Pi.sub_apply,Pi.one_apply,Int.cast_sub,Int.cast_one]
  rw [mul_add,mul_add,mul_sum,mul_sum]
  have e : (∑ i, a i * (9/10*(x i:ℝ)+1/10*(1-(x i:ℝ)))) =
      (∑ i, 9/10*(a i * (x i:ℝ))) + ∑ i, 1/10*(a i * (1-(x i:ℝ))) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro _ _;ring
  rw [e];ring

lemma rim_bits {x : X → ℤ} (b : ∀ i, Bit (x i)) {z : ℤ} (h : Bit z) :
    ∀ i, Bit (rim x z i) := by
  rintro (i|u)
  · exact b _
  exact h

lemma tilt_paid {x : X → ℤ} (b : ∀ i, Bit (x i)) {z : ℤ} (h : Bit z)
    (F : (X ⊕ Unit → ℤ) →+ ℝ) (e : |F (rim x z)| = value F) :
    0.8 * value F ≤ 𝔼 w, rho x w * |F (rim (vecBit w) z)| := by
  have c := abs_le.mp (optimal F (rim (1-x) z)
    (rim_bits (by intro i;rcases b i with h|h <;> simp [Bit,h]) h))
  have u := expect_le_expect (s:=univ) (fun w _ => mul_le_mul_of_nonneg_left
    (le_abs_self (F (rim (vecBit w) z))) (rho_nn x w))
  have v := expect_le_expect (s:=univ) (fun w _ => mul_le_mul_of_nonneg_left
    (neg_le_abs (F (rim (vecBit w) z))) (rho_nn x w))
  rw [tilt_rim b] at u
  simp only [mul_neg,expect_neg_distrib,tilt_rim b] at v
  rcases le_total 0 (F (rim x z)) with a|a
  · rw [abs_of_nonneg a] at e;linarith
  rw [abs_of_nonpos a] at e;linarith

theorem good_row (F : (X ⊕ Unit → ℤ) →+ ℝ) (p : 0 < value F)
    {P : (X → Bool) → Prop} (h : ∀ x, (∀ i, Bit (x i)) → tilted x P ≤ 0.029) :
    ∃ (w : X → Bool) (z : ℤ), ¬ P w ∧ Bit z ∧ 0.77 * value F ≤ |F (rim (vecBit w) z)| := by
  let x := best F ∘ Sum.inl
  let z := best F (.inr ())
  have b : ∀ i, Bit (x i) := fun i => best_bits F _
  have bz : Bit z := best_bits F _
  have e : rim x z = best F := by ext (i|u) <;> rfl
  have low := tilt_paid b bz F (by rw [e];rfl)
  by_contra! contra
  have bound (w : X → Bool) :
      rho x w * |F (rim (vecBit w) z)| ≤
        (0.77 * value F)*rho x w + value F*(rho x w*flag (P w)) := by
    by_cases hw : P w
    · have cmp := optimal F (rim (vecBit w) z)
        (rim_bits (by intro i;simp [vecBit,token,Bit]) bz)
      rw [flag_of _ hw,mul_one]
      linarith only [mul_le_mul_of_nonneg_left cmp (rho_nn x w),mul_nonneg p.le (rho_nn x w)]
    rw [flag_not _ hw,mul_zero,mul_zero,add_zero,mul_comm (0.77 * _)]
    exact mul_le_mul_of_nonneg_left (contra w z hw bz).le (rho_nn x w)
  have pay := low.trans (expect_le_expect (fun w _ => bound w))
  rw [expect_add_distrib,←mul_expect,←mul_expect,rho_one b] at pay
  have g := h x b
  unfold tilted at g
  linarith only [pay,mul_le_mul_of_nonneg_left g p.le,p]

end
end BD.Optim.Drive
