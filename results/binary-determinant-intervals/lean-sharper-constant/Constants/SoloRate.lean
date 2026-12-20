import Constants.Solo
import Constants.Thresholds

/-! A sharper elementary inversion of the cost of the scalar. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k : ℕ} {x y : ℝ}

def rate (x : ℝ) := log x - 4.86 - log (log x - 4.86)
def soloBlock (x : ℝ) := ⌈2*(x+2.21)/rate x⌉₊

lemma rate_bounds (h : 8192 ≤ x) :
    0.30 * log x ≤ rate x ∧ rate x ≤ log x - 4.86 := by
  have t := (light_log h).1
  have s := log_le_sub_one_of_pos (by linarith : 0 < (log x-4.86)/2^2)
  rw [log_div (by linarith) (by norm_num),log_pow] at s
  push_cast at s
  unfold rate
  constructor <;> linarith only [t,s,log_nonneg (by linarith : 1 ≤ log x-4.86),log_two_lt_d9]

lemma solo_bounds (h : 8192 ≤ x) :
    1024 ≤ soloBlock x ∧ (soloBlock x:ℝ) ≤ 2*x ∧
    (soloBlock x:ℝ) ≤ 2*(x+2.21)/rate x+1 := by
  have ⟨low,high⟩ := rate_bounds h
  have low' : 1.14 ≤ rate x := by linarith [(light_log h).1]
  have p : 0 < rate x := by linarith
  have s : 1024 ≤ 2*(x+2.21)/rate x := by
    rw [le_div_iff₀ p]
    linarith [(light_log h).2]
  have v := Nat.ceil_lt_add_one (show 0 ≤ 2*(x+2.21)/rate x by linarith)
  have f : 2*(x+2.21)/rate x ≤ 2*x-1 := by
    rw [div_le_iff₀ p];nlinarith
  unfold soloBlock
  exact ⟨by exact_mod_cast s.trans (Nat.le_ceil _),by linarith,v.le⟩

lemma solo_payment (h : 8192 ≤ x) :
    2*(x+2.21) ≤ (soloBlock x:ℝ)*(log (soloBlock x:ℝ)-8*log 2) := by
  have xp : 0 < x := by linarith
  have lp : 0 < log x-4.86 := by linarith [(light_log h).1]
  have ds := rate_bounds h
  have u : 2*(x+2.21) ≤ (soloBlock x:ℝ)*rate x := (div_le_iff₀ (show 0 < rate x by linarith [(light_log h).1])).mp
    (Nat.le_ceil (2*(x+2.21)/rate x))
  have g : 2*x/(log x-4.86) ≤ (soloBlock x:ℝ) := by
    rw [div_le_iff₀ lp]
    linarith only [u,mul_le_mul_of_nonneg_left ds.2
      (Nat.cast_nonneg (α:=ℝ) (soloBlock x))]
  have t := log_le_log (by positivity) g
  rw [log_div (by positivity) lp.ne',log_mul (by norm_num) xp.ne'] at t
  apply u.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold rate;linarith only [t,log_two_lt_d9]

theorem tiny_entry (h : 8192 ≤ log (n:ℝ)) (m : ℕ) (u : m < target (n+44)) :
    Entry (soloBlock (log (n:ℝ))) m := by
  let k := soloBlock (log (n:ℝ))
  have sz : 1024 ≤ k := (solo_bounds h).1
  apply explicit_entry sz
  rw [explicit_iff]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u.le 2))
  have kp : 0 < k := by omega
  have p : 0 < target (n+44) := by omega
  rw [←Nat.cast_le (α:=ℝ)];push_cast
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  linarith only [target_upper (big_order h),solo_payment h]

end
end BD.Optim.Fast
