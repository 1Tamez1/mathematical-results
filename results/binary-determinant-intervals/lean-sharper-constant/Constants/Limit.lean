import Constants.GridBound

/-! A family of exact large-order thresholds and the limiting coefficient.
Write x = ln n and y = ln x. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k : ℕ} {x y : ℝ}
variable {B Q a t r : ℝ}

lemma root_log (p : 0 < x) : log x ≤ √x := by
  have v := log_le_sub_one_of_pos (by positivity : 0 < √x/2)
  rw [log_div (by positivity) (by norm_num),log_sqrt p.le] at v
  linarith [log_two_lt_d9]

lemma steady (b : 1 ≤ B) (h : B ≤ log x) :
    B-log B-4.86 ≤ denominator x := by
  have p : 0 < B := by linarith
  have t := log_le_sub_one_of_pos (div_pos (by linarith : 0<log x) p)
  rw [log_div (by linarith) p.ne'] at t
  have f : log x/B ≤ 1+(log x-B) := by
    rw [div_le_iff₀ p];nlinarith
  unfold denominator;linarith

lemma log_ratio_param (h : 8192 ≤ x) (q : 1 ≤ Q) (scale : Q^2 ≤ x)
    (a0 : 0 < a) (al : a ≤ denominator x) :
    profile x ≤ x*((1/log 2) + (11/Q+108/Q^2) + 4*(1+2.21/Q^2)/a) := by
  have p : 0 < x := by linarith
  have qp : 0 < Q := by linarith
  have hp := sq_sqrt p.le
  have l : Q ≤ √x := le_of_sq_le_sq (by rwa [hp]) (sqrt_nonneg _)
  have k : √x ≤ x/Q := by
    rw [le_div_iff₀ qp];nlinarith only [hp,mul_le_mul_of_nonneg_left l (sqrt_nonneg x)]
  have g : 0 < log 2 := by linarith [log_two_gt_d9]
  have z : log x/log 2 ≤ 1.94*√x := by
    rw [div_le_iff₀ g];nlinarith only [root_log p,sqrt_nonneg x,
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (sqrt_nonneg x)]
  have eq : 1 ≤ x/Q^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have e : 4*(x+2.21)/denominator x ≤ x*(4*(1+2.21/Q^2)/a) := by
    rw [←mul_div_assoc]
    apply (div_le_div_of_nonneg_left (by positivity) a0 al).trans
    apply div_le_div_of_nonneg_right _ a0.le
    simp only [div_eq_mul_inv] at eq ⊢
    linarith only [eq]
  unfold profile;rw [add_div]
  simp only [div_eq_mul_inv] at e k z eq ⊢
  linarith only [k,z,eq,e]

lemma exact_limit (h : 8192 ≤ x) :
    profile x ≤ x*(1/log 2 + 46/log x) := by
  have l := (light_log h).1
  have p : 0 < log x := by linarith
  have a : log x/8 ≤ denominator x := by
    unfold denominator;linarith [inner_upper l]
  have w : (√x)^2 ≤ x := (sq_sqrt (by linarith)).le
  have q : 1 ≤ √x := one_le_sqrt.mpr (by linarith)
  apply (log_ratio_param h q w (a:=log x/8) (by positivity) a).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have s := root_log (show 0 < x by linarith)
  have u : 90 ≤ √x := by
    nlinarith only [sq_sqrt (show 0 ≤ x by linarith),h,sqrt_nonneg x]
  have e : 11/√x+108/(√x)^2 ≤ 13/log x := by
    apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤13) p s)
    have r : 0 < √x := by linarith
    field_simp;linarith
  have f : 4*(1+2.21/(√x)^2)/(log x/8) ≤ 33/log x := by
    rw [sq_sqrt (by linarith)]
    have r : 0<x := by linarith
    field_simp;linarith
  rw [show (46:ℝ)/log x=13/log x+33/log x by ring];linarith only [e,f]

theorem limit_shift {ε : ℝ} (p : 0 < ε) (h : 8192 ≤ log (n:ℝ))
    (q : 46/ε ≤ log (log (n:ℝ))) :
    Covers n (n+added (1/log 2+ε) n) := by
  apply (refined h).pad
  apply Nat.add_le_add_left
  apply Nat.ceil_mono
  apply (exact_limit h).trans
  rw [mul_comm (1/log 2+ε)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((div_le_iff₀ (by linarith [(light_log h).1] : 0 < log (log (n:ℝ)))).mpr
      (by rw [mul_comm];exact (div_le_iff₀ p).mp q))) (by linarith)

end
end BD.Optim.Fast
