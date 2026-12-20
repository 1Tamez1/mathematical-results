import Constants.ScalarFrame

/-! A fully explicit parameter for the two small determinant witnesses.
Here x is the natural logarithm of the requested matrix order. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k : ℕ} {x y : ℝ}

def denominator (x : ℝ) := log x - log (log x) - 4.86
def blockSize (x : ℝ) := ⌈2*(x+2.21)/denominator x⌉₊

lemma light_log (h : 8192 ≤ x) : 9 ≤ log x ∧ 512 * log x ≤ x := by
  have p : 0 < x := by linarith
  have t := log_le_log (by norm_num : (0:ℝ)<2^13) (show (2:ℝ)^13 ≤ x by norm_num;linarith)
  rw [log_pow] at t;push_cast at t
  have u := log_le_sub_one_of_pos (by positivity : 0 < x/2^10)
  rw [log_div p.ne' (by norm_num),log_pow] at u;push_cast at u
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]

lemma inner_upper (h : 9 ≤ y) : log y ≤ y/3 := by
  have s := log_le_sub_one_of_pos (by linarith : 0 < y/2^2)
  rw [log_div (by linarith) (by norm_num),log_pow] at s
  push_cast at s;linarith [log_two_lt_d9]

lemma denom_bounds (h : 8192 ≤ x) : 1.14 ≤ denominator x ∧ denominator x ≤ log x := by
  have t := (light_log h).1
  unfold denominator
  constructor <;> linarith only [t,inner_upper t,log_nonneg (by linarith : 1 ≤ log x)]

lemma block_bounds (h : 8192 ≤ x) :
    1024 ≤ blockSize x ∧ (blockSize x:ℝ) ≤ 2*x ∧
    (blockSize x:ℝ) ≤ 2*(x+2.21)/denominator x+1 := by
  have ⟨low,high⟩ := denom_bounds h
  have p : 0 < denominator x := by linarith
  have s : 1024 ≤ 2*(x+2.21)/denominator x := by
    rw [le_div_iff₀ p]
    linarith [(light_log h).2]
  have v := Nat.ceil_lt_add_one (show 0 ≤ 2*(x+2.21)/denominator x by linarith)
  have f : 2*(x+2.21)/denominator x ≤ 2*x-1 := by
    rw [div_le_iff₀ p];nlinarith
  unfold blockSize
  exact ⟨by exact_mod_cast s.trans (Nat.le_ceil _),by linarith,v.le⟩

lemma block_pay (h : 8192 ≤ x) :
    2*(x+2.21) ≤ (blockSize x:ℝ)*(log (blockSize x:ℝ)-8*log 2) := by
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith [(light_log h).1]
  have ds := denom_bounds h
  have u : 2*(x+2.21) ≤ (blockSize x:ℝ)*denominator x := (div_le_iff₀ (show 0 < denominator x by linarith)).mp
    (Nat.le_ceil (2*(x+2.21)/denominator x))
  have g : 2*x/log x ≤ (blockSize x:ℝ) := by
    rw [div_le_iff₀ lp]
    linarith only [u,mul_le_mul_of_nonneg_left ds.2
      (Nat.cast_nonneg (α:=ℝ) (blockSize x))]
  have t := log_le_log (by positivity) g
  rw [log_div (by positivity) lp.ne',log_mul (by norm_num) xp.ne'] at t
  apply u.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold denominator;linarith only [t,log_two_lt_d9]

lemma big_order (h : 8192 ≤ log (n:ℝ)) : 65536 ≤ n := by
  have s := exp_monotone h
  have p : 0 < (n:ℝ) := by
    by_contra! no
    rw [show (n:ℝ) = 0 by linarith [Nat.cast_nonneg (α:=ℝ) n],log_zero] at h;norm_num at h
  rw [exp_log p] at s
  have e : (2:ℝ)^16 ≤ exp 8192 := by
    rw [←log_le_iff_le_exp (by positivity),log_pow];push_cast;linarith [log_two_lt_d9]
  exact_mod_cast e.trans s

lemma target_upper (hn : 65536 ≤ n) : log (target (n+44):ℝ) ≤ log (n:ℝ)+2.21 := by
  have r : (target (n+44):ℝ) ≤ 9*n := by
    exact_mod_cast (show target (n+44) ≤ 9*n by
      have := principal_bound (show 65536 ≤ n+44 by omega)
      unfold target;omega)
  have p : 0 < target (n+44) := by unfold target;omega
  have t := log_le_log (by positivity) r
  rw [log_mul (by norm_num) (npos hn).ne'] at t
  have s := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/2^3)
  rw [log_div (by norm_num) (by norm_num),log_pow] at s
  push_cast at s;linarith [log_two_lt_d9]

theorem small_entry (h : 8192 ≤ log (n:ℝ)) (m : ℕ) (u : m < target (n+44)) :
    Entry (blockSize (log (n:ℝ))) m := by
  let k := blockSize (log (n:ℝ))
  have sz : 1024 ≤ k := (block_bounds h).1
  apply explicit_entry sz
  rw [explicit_iff]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u.le 2))
  have kp : 0 < k := by omega
  have p : 0 < target (n+44) := by omega
  rw [←Nat.cast_le (α:=ℝ)];push_cast
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  linarith only [target_upper (big_order h),block_pay h]

end
end BD.Optim.Fast
