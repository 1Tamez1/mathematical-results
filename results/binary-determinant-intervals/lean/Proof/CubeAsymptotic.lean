import Proof.CubeLoss
import Proof.Subpower

/-! A deterministic interval within O(n/log n) of the Hadamard bound in
logarithmic scale, without finding a maximizing matrix. -/
namespace BD.Cube
open Real Filter
noncomputable section

variable {n k r d : ℕ} {C : ℝ}

lemma Layout.comparison (b : Layout n k r) (s : Ready k) (p : 0 < d)
    (le : d+3 ≤ r) (pc : 0 < C) (h : (r:ℝ)-d ≤ 3+C*√(r:ℝ)) :
    (n:ℝ)/2*log n - n*log 2 - (28+4*C)*n/log n ≤ log (certificate k d (depth k)) := by
  have two : 2 ≤ n := by have := b.room s; omega
  have lo : (2:ℝ)^k*r ≤ n := by
    exact_mod_cast (show 2^k*r ≤ n by have := b.room s; omega)
  have hi : (n:ℝ) ≤ (2:ℝ)^k*((r:ℝ)+2) := by exact_mod_cast b.top.le
  have u : log (n:ℝ) ≤ 2*k := by
    simpa using log_power (by omega : 0 < n) (b.log_size s)
  have pk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := s.big; omega)
  obtain ⟨km,g⟩ := trimmed pk (by exact_mod_cast b.lower) (by positivity) lo hi pc h
  have dl : (2:ℝ)^k*d ≤ n :=
    (mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ r by exact_mod_cast (show d ≤ r by omega))
      (by positivity)).trans lo
  exact loss pk (by positivity) (by positivity) pc (by linarith [log_lower two])
    (log_pow 2 k) u dl km g (certified_log (b.shape s p (by omega)) s.tails)

lemma Layout.near (b : Layout n k r) (s : Ready k)
    (orders : ∀ a : ℕ, 0 < a → ∃ d : ℕ, HadamardOrder d ∧ 0 < d ∧ d ≤ a ∧
      (a:ℝ)-d ≤ C*(a:ℝ)^((1:ℝ)/2)) (pc : 0 < C) :
    ∃ d : ℕ, HadamardOrder d ∧ 0 < d ∧ d+3 ≤ r ∧ (r:ℝ)-d ≤ 3+C*√(r:ℝ) := by
  have u : 16 ≤ r := (Nat.pow_le_pow_left s.big 4).trans b.lower
  obtain ⟨d,o,p,le,h⟩ := orders (r-3) (by omega)
  refine ⟨d,o,p,by omega,?_⟩
  rw [←sqrt_eq_rpow,Nat.cast_sub (by omega : 3 ≤ r),Nat.cast_ofNat] at h
  linarith only [h,mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (by linarith : (r:ℝ)-3 ≤ r)) pc.le]

theorem certified_asymptotic :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∃ d : ℕ, HadamardOrder d ∧ 0 < d ∧ d+3 ≤ width n ∧
        certificate (level n) d (depth (level n)) ≤ bStar n ∧
        (n:ℝ)/2*log n - n*log 2 - K*n/log n ≤
          log (certificate (level n) d (depth (level n))) := by
  obtain ⟨C,p,orders⟩ := subpower_orders 1 (by decide)
  rw [show ((1+1:ℕ):ℝ) = 2 by norm_num] at orders
  refine ⟨28+4*C,by positivity,?_⟩
  filter_upwards [level_grows.eventually ready_eventually,eventually_gt_atTop 0] with n s pn
  have b := allocation pn
  obtain ⟨d,o,v,u,h⟩ := b.near s orders p
  exact ⟨d,o,v,u,b.certified s v o u,b.comparison s v u p h⟩

theorem deterministic_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ)/2*log n - n*log 2 - K*n/log n ≤ log (bStar n) := by
  obtain ⟨K,p,h⟩ := certified_asymptotic
  refine ⟨K,p,?_⟩
  filter_upwards [h] with n t
  obtain ⟨d,_,_,_,le,l⟩ := t
  exact l.trans (log_le_log (by unfold certificate; positivity) (by exact_mod_cast le))

theorem deterministic_hadamard :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, log (H n) - log (bStar n) ≤ K*n/log n := by
  obtain ⟨K,p,h⟩ := deterministic_bound
  refine ⟨K+3,by positivity,?_⟩
  filter_upwards [h,overhead_small (show (0:ℝ) < 1 by norm_num),
    eventually_ge_atTop 2] with n t a s
  have q := log_lower s
  have pos : 0 < log (n:ℝ) := by linarith
  have x := sign_increment (n:=n) (by omega)
  rw [log_signBound (by omega : 0 < n)] at x
  have y : log (n:ℝ)/2 + 1 ≤ 3*n/log n := by
    rw [le_div_iff₀ pos]
    nlinarith
  rw [H,log_div (signBound_pos (by omega)).ne' (by positivity),log_pow]
  rw [add_mul,add_div]
  linarith only [x,y,t]

end
end BD.Cube
