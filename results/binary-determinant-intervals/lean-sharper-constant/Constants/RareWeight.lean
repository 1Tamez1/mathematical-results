import Constants.Fourth

/-! No small exceptional set carries much of the absolute determinant. -/
namespace BD.Optim.Lift
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

lemma cauchy [Nonempty X] (f g : X → ℝ) :
    (𝔼 w, f w*g w)^2 ≤ (𝔼 w, (f w)^2)*(𝔼 w, (g w)^2) := by
  simp only [Fintype.expect_eq_sum_div_card,div_pow,div_mul_div_comm,sq (Fintype.card X:ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ f g) (by positivity)

lemma interpolate {x q c : ℝ} (p : 0 ≤ q) (h : q^2 ≤ x*c) (b : c^2 ≤ q*(3*q^2)) :
    q ≤ 3*x^2 := by
  rcases p.eq_or_lt with e|e
  · rw [←e];positivity
  have hh := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [mul_pow] at hh
  apply le_of_mul_le_mul_right _ (pow_pos e 3)
  linarith only [hh.trans (mul_le_mul_of_nonneg_left b (sq_nonneg x))]

lemma rms {f : (X → Bool) → ℝ} (hf : Form f) :
    (𝔼 w, f w^2) ≤ 3*(𝔼 w, |f w|)^2 := by
  have h := cauchy (fun w => √|f w|) (fun w => √|f w| *|f w|)
  have a (v : ℝ) : √|v| * (√|v| * |v|) = v^2 := by
    rw [←mul_assoc,←sq,sq_sqrt (abs_nonneg _),←sq,sq_abs]
  have z (v : ℝ) : (√|v| * |v|)^2 = |v| *v^2 := by
    rw [mul_pow,sq_sqrt (abs_nonneg _),sq_abs]
  simp only [a,z,sq_sqrt (abs_nonneg _)] at h
  have g := cauchy (fun w => |f w|) (fun w => f w ^ 2)
  simp only [sq_abs,←pow_mul,show 2*2=4 by decide] at g
  have q : 0 ≤ 𝔼 w, f w^2 := expect_nonneg fun _ _ => sq_nonneg _
  exact interpolate q h (g.trans (mul_le_mul_of_nonneg_left (fourth hf) q))

lemma cauchy_event [Nonempty X] (f : X → ℝ) (P : X → Prop) :
    (𝔼 w, |f w| * flag (P w))^2 ≤ (𝔼 w, f w^2) * pr P := by
  have g := cauchy (fun w => |f w|) (fun w => flag (P w))
  have a (p : Prop) : flag p ^ 2 = flag p := by by_cases h : p <;> simp [flag,h]
  simpa only [a,sq_abs,pr] using g

lemma rare_weight {f : (X → Bool) → ℝ} (hf : Form f) {P : (X → Bool) → Prop}
    (h : pr P ≤ 0.01) :
    (𝔼 w, |f w| * flag (P w)) ≤ 0.18 * 𝔼 w, |f w| := by
  have hh := (cauchy_event f P).trans (mul_le_mul (rms hf) h (pr_nn _)
    (mul_nonneg (by norm_num) (sq_nonneg _)))
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => abs_nonneg _))
  linarith only [hh,sq_nonneg (𝔼 w, |f w|)]

end
end BD.Optim.Lift
