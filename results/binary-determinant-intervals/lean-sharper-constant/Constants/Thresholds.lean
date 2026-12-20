import Constants.Limit

/-! Numerical instances with fully explicit very-large-order thresholds. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k : ℕ} {x y : ℝ}

def TestAt (B i j : ℕ) (c : ℝ) :=
  1 ≤ B ∧ 7 ≤ j ∧ 2*j*0.693148 ≤ (B:ℝ) ∧
  0 < (B:ℝ) - Flex.high8 B i - 4.86 ∧
  1/0.693147 + (11/2^j+108/((2:ℝ)^j)^2) + 4*(1+2.21/((2:ℝ)^j)^2)/
    ((B:ℝ)-Flex.high8 B i-4.86) ≤ c

theorem at_height {B i j : ℕ} {c : ℝ} (test : TestAt B i j c) (pn : 2 ≤ n)
    (h : (B:ℝ) ≤ log (log (n:ℝ))) : Covers n (n+added c n) := by
  obtain ⟨p,q,z,hc,hb⟩ := test
  have pos : 0 < log (n:ℝ) := by linarith [log_lower pn]
  have r : 8192 ≤ ((2:ℝ)^j)^2 := by
    exact (by norm_num : (8192:ℝ) ≤ (2^7)^2).trans
      (pow_le_pow_left₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) q) _)
  have size : ((2:ℝ)^j)^2 ≤ log (n:ℝ) := by
    rw [←log_le_log_iff (by positivity) pos,log_pow,log_pow];push_cast
    linarith only [h,z,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) j)]
  have l := r.trans size
  apply (refined l).pad
  apply Nat.add_le_add_left
  apply Nat.ceil_mono
  have cost : (B:ℝ)-Flex.high8 B i-4.86 ≤ denominator (log (n:ℝ)) :=
    (sub_le_sub (sub_le_sub le_rfl (Flex.high8_ok i p)) le_rfl).trans
      (steady (by exact_mod_cast p) h)
  apply (log_ratio_param l (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) size hc cost).trans
  rw [mul_comm c]
  apply mul_le_mul_of_nonneg_left _ pos.le
  have cmp := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1)
    (by norm_num : (0:ℝ)<0.693147) (show (0.693147:ℝ)≤log 2 by linarith [log_two_gt_d9])
  linarith only [cmp,hb]

theorem at15 (pn : 2 ≤ n) (h : 15 ≤ log (log (n:ℝ))) : Covers n (n+added 1.992 n) :=
  at_height (B:=15) (i:=31) (j:=10) (by norm_num [TestAt,Flex.high8,Flex.highlog]) pn
    (by simpa using h)

theorem at20 (pn : 2 ≤ n) (h : 20 ≤ log (log (n:ℝ))) : Covers n (n+added 1.773 n) :=
  at_height (B:=20) (i:=35) (j:=14) (by norm_num [TestAt,Flex.high8,Flex.highlog]) pn
    (by simpa using h)

theorem at35 (pn : 2 ≤ n) (h : 35 ≤ log (log (n:ℝ))) : Covers n (n+added 1.594 n) :=
  at_height (B:=35) (i:=41) (j:=25) (by norm_num [TestAt,Flex.high8,Flex.highlog]) pn
    (by simpa using h)

theorem at80 (pn : 2 ≤ n) (h : 80 ≤ log (log (n:ℝ))) : Covers n (n+added 1.5 n) :=
  at_height (B:=80) (i:=51) (j:=57) (by norm_num [TestAt,Flex.high8,Flex.highlog]) pn
    (by simpa using h)

end
end BD.Optim.Fast
