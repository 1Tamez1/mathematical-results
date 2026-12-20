import Proof.TensorSchedule

/-! Literal logarithmic ceilings, the largest full order, and the total
number of unused positions after discarding all orders below eight. -/
namespace BD.Tensor
open Real Filter
open scoped Topology

variable {n : ℕ}

lemma real_clog (p : 0 < n) : Nat.clog 2 n = ⌈log (n:ℝ) / log 2⌉₊ := by
  apply eq_of_forall_ge_iff
  intro j
  rw [Nat.clog_le_iff_le_pow (by decide),Nat.ceil_le,div_le_iff₀
    (log_pos (by norm_num : (1:ℝ)<2)),←log_pow,log_le_log_iff (by positivity) (by positivity)]
  norm_cast

theorem ceilings (h : 32 ≤ n) :
    cutoff n = (n-3-2*⌈log ((n:ℝ)+1) / log 2⌉₊)/2 ∧
    bits n = ⌈log (first n:ℝ) / log 2⌉₊ ∧ bits n ≤ digitsNeeded n := by
  have p := room h
  have e := (reserve (show 0 < n by omega)).trans (real_clog (Nat.succ_pos n))
  push_cast at e
  have t := (choice p).2.2.1
  exact ⟨by rw [cutoff,e],real_clog (by omega),bit_budget p⟩

theorem selected (h : 32 ≤ n) : largestOrder n = largest (cutoff n) := by
  have p := room h
  obtain ⟨eq,g,_,_,best,_⟩ := choice p
  have one : 1 ≤ (cutoff n:ℝ) := by
    exact_mod_cast (show 1 ≤ cutoff n by have := capacity_eq n; omega)
  obtain ⟨a,b,c⟩ := largest_spec one
  rw [←eq]
  have z := (main_spec (m:=cutoff n) (by exact_mod_cast one)).2.1
  exact le_antisymm (c _ g (by rw [eq]; exact_mod_cast z))
    (best _ (by exact_mod_cast b) a)

theorem ratio :
    Tendsto (fun n : ℕ => (largestOrder n:ℝ) / cutoff n) atTop (𝓝 1) := by
  have u : Tendsto cutoff atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [capacity_grows.eventually_ge_atTop m] with n hn
    rw [capacity_eq] at hn
    omega
  apply (tensor_density.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp u)).congr'
  filter_upwards [eventually_ge_atTop 32] with n hn
  simp only [Function.comp_apply,selected hn]

theorem total (h : 32 ≤ n) :
    8*(radices n).sum+3+2*digitsNeeded n ≤ n ∧ n ≤ 8*(radices n).sum+18+2*digitsNeeded n := by
  have p := room h
  obtain ⟨lo,hi⟩ := sum_bounds p
  unfold capacity at lo hi p
  omega

theorem unused :
    (fun n : ℕ => (n:ℝ)/2-4*(radices n).sum) =O[atTop] (fun n => log (n:ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 22
  filter_upwards [eventually_ge_atTop 32] with n hn
  have h : 2 ≤ n := by omega
  obtain ⟨lo,hi⟩ := total hn
  have a : 8*((radices n).sum:ℝ) ≤ n := by
    exact_mod_cast (show 8*(radices n).sum ≤ n by omega)
  have b : (n:ℝ) ≤ 8*((radices n).sum:ℝ)+18+2*(digitsNeeded n:ℝ) := by exact_mod_cast hi
  have t := log_lower h
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith),Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  linarith only [b,digits_bound h,t]

end BD.Tensor
