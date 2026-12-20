import Proof.Minimum

/-! Inverting the size bounds without a continuous inverse function
for x log x. -/
namespace BD
open Real Asymptotics Filter
open scoped Topology
noncomputable section

variable {d n m : ℕ} {f : ℕ → ℕ}

lemma minimum_above (dn : 0 < d) (hn : 2 ≤ n) (le : d ≤ M n) :
    2 * log (d:ℝ) ≤ n * log (n:ℝ) + 10*n := by
  have t := log_le_log (by exact_mod_cast dn : (0:ℝ) < d)
    ((by exact_mod_cast le : (d:ℝ) ≤ M n).trans (binary_upper _))
  rw [H,log_div (signBound_pos (by omega)).ne' (by positivity),log_pow] at t
  have inc := sign_increment (by omega : 0 < n)
  rw [log_signBound (by omega : 0 < n)] at inc
  have p : (2:ℝ) ≤ n := by exact_mod_cast hn
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<n by linarith),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]

lemma minimum_below (hn : 1024 ≤ m) (lt : bStar m < d) :
    ((m+1:ℕ):ℝ)*log ((m+1:ℕ):ℝ) - 10*((m+1:ℕ):ℝ) ≤ 2 * log (d:ℝ) := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have mp : (0:ℝ) < m := by linarith
  have e : explicitSize m < d := by
    have t : ⌊explicitSize m⌋₊ < d := (explicit_endpoint hn).trans_lt lt
    exact lt_of_lt_of_le (Nat.lt_succ_floor _) (by exact_mod_cast t)
  have pos : 0 < explicitSize m := by unfold explicitSize; positivity
  have l := log_le_log pos e.le
  rw [explicitSize,log_mul (by positivity) (by positivity),log_rpow mp,
    log_rpow (by norm_num : (0:ℝ) < 2)] at l
  have i := sign_increment (by omega : 0 < m)
  rw [log_signBound (Nat.succ_pos m),log_signBound (by omega)] at i
  have j := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 2)) mp.le
  push_cast at i ⊢
  linarith [log_le_sub_one_of_pos mp]

lemma window_bounds (a : MinimalWindow f) (hn : 1025 ≤ f d) (hd : 0 < d) :
    (f d:ℝ) * log (f d:ℝ) - 10*f d ≤ 2*log (d:ℝ) ∧
    2*log (d:ℝ) ≤ (f d:ℝ) * log (f d:ℝ) + 10*f d := by
  refine ⟨?_,minimum_above hd (by omega) (a d).1⟩
  have t := minimum_below (by omega : 1024 ≤ f d - 1) ((a d).2 _ (by omega) (by omega))
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ f d)] at t

lemma invert_estimate {x y ε : ℝ} (p : 0 < x) (h : 20 ≤ log x)
    (lo : x*log x - 10*x ≤ 2*y) (hi : 2*y ≤ x*log x + 10*x)
    (t : 0 < ε) (sm : log (log x) ≤ ε/4 * log x) (big : 40/ε < log x) :
    |x / (2*y/log y) - 1| < ε := by
  have gy : x ≤ y := by nlinarith
  have yp : 0 < y := p.trans_le gy
  have ly := log_le_log p gy
  have lp : 0 < log x := by linarith
  have yp' : 0 < log y := by linarith
  have yb : y ≤ x*log x := by nlinarith
  have lg := log_le_log yp yb
  rw [log_mul p.ne' lp.ne'] at lg
  have e : 10 < ε/4 * log x := by
    rw [div_lt_iff₀ t] at big
    linarith
  have main : x*log x ≤ 2*(2*y) := by nlinarith
  have de : 10*x < ε/4 * log x * x := mul_lt_mul_of_pos_right e p
  have upper : x*log y - 2*y < ε*(2*y) := by
    linarith only [mul_le_mul_of_nonneg_left lg p.le,lo,de,
      mul_le_mul_of_nonneg_left sm p.le,mul_le_mul_of_nonneg_left main t.le]
  have lower : -(ε*(2*y)) < x*log y - 2*y := by
    linarith only [mul_le_mul_of_nonneg_left ly p.le,hi,de,
      mul_le_mul_of_nonneg_left main t.le,mul_pos t yp]
  rw [div_div_eq_mul_div,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem MinimalWindow.asymptotic (a : MinimalWindow f) :
    Tendsto (fun d : ℕ => (f d:ℝ) / (2 * log (d:ℝ) / log (log (d:ℝ)))) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε t
  have l := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp a.grows)
  have o := (Real.isLittleO_log_id_atTop.comp_tendsto l).def (show 0 < ε/4 by positivity)
  filter_upwards [a.grows.eventually_ge_atTop 1025,eventually_ge_atTop 1,
    l.eventually_ge_atTop 20,l.eventually_gt_atTop (40/ε),o] with d hn hd h b s
  change 20 ≤ log (f d:ℝ) at h
  have p : (0:ℝ) < f d := by exact_mod_cast (show 0 < f d by omega)
  obtain ⟨lo,hi⟩ := window_bounds a hn hd
  rw [Real.dist_eq]
  apply invert_estimate p h lo hi t _ b
  simp only [Function.comp_apply,id,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ log (f d:ℝ) by
    linarith)] at s
  exact le_trans (le_abs_self _) s

theorem least_asymptotic :
    Tendsto (fun d : ℕ => (leastMax d:ℝ) / (2 * log (d:ℝ) / log (log (d:ℝ)))) atTop (𝓝 1) ∧
    Tendsto (fun d : ℕ => (leastDet d:ℝ) / (2 * log (d:ℝ) / log (log (d:ℝ)))) atTop (𝓝 1) ∧
    Tendsto (fun d : ℕ => (leastEntry d:ℝ) / (2 * log (d:ℝ) / log (log (d:ℝ)))) atTop (𝓝 1) :=
  ⟨least_windows.1.asymptotic, least_windows.2.1.asymptotic, least_windows.2.2.asymptotic⟩

end
end BD

