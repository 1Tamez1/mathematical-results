import Constants.Mesh

/-! Loss in Hadamard height when transferring down by a ceiling. -/
namespace BD.Optim.Minors
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s t : Finset X} {k n m : ℕ}

variable {c : ℝ}

lemma slope (a : 40 ≤ n) (l : m ≤ n) :
    log (BD.H n) - log (BD.H m) ≤ ((n:ℝ)-m)*(log n/2-0.18) := by
  have x : (40:ℝ) ≤ n := by exact_mod_cast a
  have np : 0 < (n:ℝ) := by linarith
  have ml : (m:ℝ) ≤ n := by exact_mod_cast l
  have inc : log ((n:ℝ)+1) ≤ log n + 0.025 := by
    have e := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [log_div (by positivity) np.ne'] at e
    have r : ((n:ℝ)+1)/n ≤ 1.025 := by rw [div_le_iff₀ np];linarith
    linarith
  have d := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/(m+1) by positivity)
  rw [log_div (by positivity) (by positivity),le_sub_iff_add_le,
    le_div_iff₀ (by positivity)] at d
  rw [log_bin_bound,log_bin_bound]
  linarith only [d,ml,mul_le_mul_of_nonneg_left inc (sub_nonneg.mpr ml),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (sub_nonneg.mpr ml)]

lemma from40 (a : 40 ≤ n) : 3.68 ≤ log (n:ℝ) := by
  apply le_trans _ (log_le_log (by norm_num : (0:ℝ)<40)
    (by exact_mod_cast a : (40:ℝ)≤n))
  apply le_trans _ (Flex.low8_ok 43 (by decide : 0<40))
  norm_num [Flex.low8,Flex.lowlog]

lemma sub_shift (a : 40 ≤ n) (l : 7 ≤ c) (cnt : k + m = n)
    (d : k = added c n) (h : M m ≤ bStar n)
    (t : log (BD.H m) - log (M m) ≤ (5.5-c/2)*log (n:ℝ)^2) :
    gap n ≤ 5.5*log (n:ℝ)^2 := by
  have x := from40 a
  have cost : (k:ℝ) ≤ c*log n+1 := by
    rw [d];exact (Nat.ceil_lt_add_one (by nlinarith : 0 ≤ c*log n)).le
  have g : (n:ℝ) = k+m := by exact_mod_cast cnt.symm
  have y : ((n:ℝ)-m) ≤ c*log n+1 := by linarith
  have b := log_le_log (M_pos n) (binary_upper n)
  have f := log_le_log (M_pos m) (by exact_mod_cast h : (M m:ℝ) ≤ bStar n)
  unfold gap
  linarith only [b,f,slope a (show m≤n by omega),t,
    mul_le_mul_of_nonneg_right y (show 0≤log (n:ℝ)/2-0.18 by linarith),
    mul_le_mul_of_nonneg_right l (show 0≤log (n:ℝ) by linarith),x]

lemma direct (p : 2 ≤ n) (sm : n ≤ 40) : gap n ≤ 5.5*log (n:ℝ)^2 := by
  have c : (n:ℝ) ≤ 11*log n := by
    by_cases b : n < 4
    · have h : (n:ℝ)≤3 := by exact_mod_cast (show n≤3 by omega)
      linarith [log_lower p]
    have w : 1 ≤ log (n:ℝ) := by
      have u := log_le_log (by norm_num : 0 < (2:ℝ)^2)
        (by exact_mod_cast (show 2^2 ≤ n by omega) : (2:ℝ)^2 ≤ n)
      rw [log_pow] at u;push_cast at u;linarith [log_two_gt_d9]
    have e := log_ratio w sm (by omega)
    have v := from40 (show 40 ≤ 40 by decide)
    push_cast at e v
    linarith only [e,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) n),
      Nat.cast_nonneg (α:=ℝ) n]
  have z : (M n:ℝ)^2 ≤ (n:ℝ)^n := by exact_mod_cast M_squared n
  have u := M_pos n
  have h := log_le_log (by positivity) z
  rw [log_pow,log_pow] at h;push_cast at h
  have g : 0 ≤ log (bStar n:ℝ) := log_nonneg (by exact_mod_cast one_le_bStar p)
  unfold gap
  linarith only [g,h,mul_le_mul_of_nonneg_right c (show 0 ≤ log (n:ℝ) by linarith [log_lower p])]

end
end BD.Optim.Minors
