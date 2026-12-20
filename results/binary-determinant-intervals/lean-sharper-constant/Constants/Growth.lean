import Constants.Bridge
import Proof.SignGrowth

/-! Recover polynomial determinant losses at constant order cost. -/
namespace BD.Optim
open Real Matrix Presentation.DetRange
noncomputable section
variable {n m k : ℕ}

lemma binary_growth (n : ℕ) :
    (M n:ℝ) * ((1+9/16 * √((n:ℝ)+1))/2) ≤ M (n+1) := by
  have t := sign_growth (Nat.succ_pos n)
  rw [sign_binary,sign_binary,pow_succ] at t
  push_cast at t
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n*2)
  convert t using 1
  ring

lemma growth_log (n : ℕ) :
    log (M n) + log (n+1:ℝ)/2 - 1.28 ≤ log (M (n+1)) := by
  have a : (0:ℝ) < M n := M_pos _
  have s : 0 < √((n:ℝ)+1) := by positivity
  have u : (M n:ℝ) * ((9/32) * √((n:ℝ)+1)) ≤ M (n+1) :=
    (mul_le_mul_of_nonneg_left (by linarith : 9/32 * √((n:ℝ)+1) ≤
      (1+9/16 * √((n:ℝ)+1))/2) a.le).trans (binary_growth _)
  have h := log_le_log (by positivity) u
  rw [log_mul a.ne' (by positivity),log_mul (by norm_num) s.ne',log_sqrt (by positivity)] at h
  have z := log_from_pow (a:=9/8) (by norm_num) 0
  have eq : log (9/32) = log (9/8) - 2*log 2 := by
    rw [show (9/32:ℝ) = (9/8)/2^2 by norm_num,log_div (by norm_num) (by norm_num),
      log_pow]; norm_num
  norm_num at z
  linarith [log_two_lt_d9]

theorem grow_by (n k : ℕ) :
    log (M n) + k * (log (n+1:ℝ)/2 - 1.28) ≤ log (M (n+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    have t := growth_log (n+k)
    have l : log (n+1:ℝ) ≤ log (↑(n+k:ℕ)+1:ℝ) :=
      log_le_log (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k])
    push_cast at *
    linarith

theorem growth_budget {z : ℝ} (p : 0 < z)
    (budget : log z ≤ k * (log (n+1:ℝ)/2 - 1.28)) :
    z * (M n:ℝ) ≤ M (n+k) := by
  have nn := M_pos n
  apply (log_le_log_iff (by positivity) (M_pos _)).mp
  rw [log_mul p.ne' nn.ne']
  linarith [grow_by n k]

/-- Every factor of the target order is paid for by three extra rows
once the target is at most twice the initial order and n ≥ 16384. -/
theorem grow_pow (hn : 16384 ≤ n) (hm : m ≤ 2*n) (k : ℕ) :
    m^k * M n ≤ M (n+3*k) := by
  have e : (2*(n+1):ℝ)^k * (M n:ℝ) ≤ M (n+3*k) := by
    apply growth_budget (by positivity)
    rw [log_pow,log_mul (by norm_num) (by positivity)]
    have l : (2:ℝ)^14 ≤ (n:ℝ)+1 := by
      norm_num
      have u : (16384:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have t := log_le_log (by positivity) l
    rw [log_pow] at t
    push_cast at *
    have d : log 2 + log (n+1:ℝ) ≤ 3*(log (n+1:ℝ)/2 - 1.28) := by
      linarith [log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) k)]
  apply le_trans (b:=(2*(n+1))^k * M n)
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  exact_mod_cast e

end
end BD.Optim
