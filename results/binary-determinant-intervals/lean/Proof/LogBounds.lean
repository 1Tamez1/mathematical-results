import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Common elementary logarithm bounds. -/
namespace BD
open Real
noncomputable section
variable {n : ℕ}

lemma log_two_lower : (1:ℝ)/2 ≤ log 2 := by
  have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at t
  norm_num at t
  linarith

lemma log_lower (h : 2 ≤ n) : (1:ℝ)/2 ≤ log n :=
  log_two_lower.trans (log_le_log (by norm_num) (by exact_mod_cast h))

def cutoff : ℕ := 10^15

lemma log_at_scale (h : cutoff ≤ n) : 4000000000000 * log n ≤ (n:ℝ) := by
  have l : (10:ℝ)^15 ≤ n := by exact_mod_cast h
  have p : 0 < (n:ℝ) := by linarith
  have h1 := log_le_sub_one_of_pos (div_pos p (by positivity : 0 < (10:ℝ)^15))
  rw [log_div p.ne' (by norm_num),log_pow] at h1
  push_cast at h1
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

end
end BD
