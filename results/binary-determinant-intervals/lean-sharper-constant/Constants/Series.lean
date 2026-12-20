import Constants.Adaptive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Quadratic and cubic terms matter at the small end of a taper.
Use the convergent logarithm series with a one-sided geometric tail. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {a b k c δ : ℝ} {w : ℕ}

lemma log_series {x : ℝ} (p : 0 ≤ x) (h : x < 1) :
    x + x^2/2 + x^3/3 ≤ -log (1-x) ∧ -log (1-x) ≤ x + x^2/2 + x^3/(3*(1-x)) := by
  let f (i : ℕ) := x^(i+1)/((i:ℝ)+1)
  have s : HasSum f (-log (1-x)) :=
    hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg p])
  have tail : HasSum (fun i => f (i+2)) (-log (1-x)-(x+x^2/2)) := by
    rw [hasSum_nat_add_iff (f:=f)]
    convert s using 1
    norm_num [f,sum_range_succ]
  constructor
  · have t : HasSum (fun i => f (i+3)) (-log (1-x)-(x+x^2/2+x^3/3)) := by
      rw [hasSum_nat_add_iff (f:=f)]
      convert s using 1
      norm_num [f,sum_range_succ]
    exact sub_nonneg.mp (t.nonneg (by intro i;unfold f;positivity))
  have g := (hasSum_geometric_of_lt_one p h).mul_left (x^3/3)
  have pos : 0 ≤ x^3/3*(1-x)⁻¹ - (-log (1-x)-(x+x^2/2)) := by
    apply (g.sub tail).nonneg
    intro i
    apply sub_nonneg.mpr
    dsimp [f]
    rw [show i+2+1=3+i by omega,pow_add,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) i])
  rw [←div_div]
  rw [←div_eq_mul_inv] at pos
  linarith

def factor3 (b : ℝ) := 8/(3*(1-2*b))

lemma log_drift (p : 0 ≤ a) (l : a ≤ b) (h : 2*b < 1) :
    -log (1-2*a) ≤ 2*a + 2*a^2 + factor3 b * a^3 := by
  apply (log_series (by positivity : 0 ≤ 2*a) (by linarith)).2.trans
  rw [show (2*a)^2/2=2*a^2 by ring,show (2*a)^3=8*a^3 by ring,factor3,div_mul_eq_mul_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))

lemma pivot_drift (p : 0 ≤ a) (l : a ≤ b) (h : 2*b < 1) (e : w*a=c)
    (corr : (2-c/2)+(2-c/3)*a+factor3 b*a^2 ≤ k) (clip : 0 ≤ k) :
    (1-a)^w ≤ (1-2*a)*exp (k*b-c) := by
  have ha : 0 < 1-a := by linarith
  have ht : 0 < 1-2*a := by linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_mul ht.ne' (exp_pos _).ne',log_exp]
  have u := mul_le_mul_of_nonneg_left
    (log_series p (show a < 1 by linarith)).1 (Nat.cast_nonneg (α:=ℝ) w)
  subst c
  linarith only [u,log_drift p l h,mul_le_mul_of_nonneg_left corr p,
    mul_le_mul_of_nonneg_left l clip]

end
end BD.Optim.Flex
