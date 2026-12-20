import Constants.Volumes

/-! Exact factorial discount and a real-variable upper estimate for the
same-order shortfall. -/
namespace BD.Optim.Minors
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s t : Finset X} {k n m : ℕ}

def gap (n : ℕ) := log (M n) - log (bStar n)

lemma fact_lower (p : 0 < k) : (k:ℝ)*log k-k+1 ≤ log k.factorial := by
  induction k,p using Nat.le_induction with
  | base => simp
  | succ k pos ih =>
    have w : 0 < (k:ℝ) := by exact_mod_cast pos
    have d := log_le_sub_one_of_pos (div_pos (show (0:ℝ)<k+1 by positivity) w)
    rw [log_div (by positivity) w.ne'] at d
    have b : (k:ℝ)*(log (k+1)-log k) ≤ 1 := by
      apply (mul_le_mul_of_nonneg_left d w.le).trans
      rw [mul_sub,mul_div_cancel₀ _ w.ne'];linarith
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero _)]
    linarith

theorem fact_cost (p : 2 ≤ n) (cnt : k + m = n) (h : M m ≤ bStar n) :
    gap n ≤ k*(log (n+1)-log 2) - log k.factorial / 2 := by
  have b : k.factorial * (2^k * M n)^2 ≤ (n+1)^k * (n+1)^k * bStar n^2 := by
    apply (Nat.mul_le_mul_left k.factorial (covered cnt h)).trans
    rw [←mul_assoc,←mul_assoc,←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _))
  have a : (k.factorial:ℝ) * (2^k * M n)^2 ≤ ((n:ℝ)+1)^k * (n+1)^k * bStar n^2 := by
    exact_mod_cast b
  have r : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have g := M_pos n
  have z := star_pos p
  have t := log_le_log (by positivity) a
  rw [log_mul r.ne' (by positivity),log_pow,log_mul (by positivity) g.ne',log_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,
    log_pow] at t
  push_cast at t
  unfold gap;linarith

theorem sum_cost (p : 2 ≤ n) (cnt : k+m = n) (h : M m ≤ bStar n) (pos : 0 < k) :
    gap n ≤ k*(log (n+1)-log 2+0.5-log k/2)-0.5 := by
  linarith only [fact_cost p cnt h,fact_lower pos]

theorem crude_cost (p : 2 ≤ n) (cnt : k+m = n) (h : M m ≤ bStar n) :
    gap n ≤ k*log n := by
  have b := fact_cost p cnt h
  have q : 0 ≤ log k.factorial := log_nonneg (by exact_mod_cast Nat.factorial_pos _)
  have w : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have e : log ((n:ℝ)+1) ≤ log n + log 2 := by
    rw [←log_mul (by linarith) (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  linarith only [b,q,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) k)]

end
end BD.Optim.Minors
