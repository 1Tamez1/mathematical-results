import Proof.Allocation

/-! Loss bounds. The parameter C is fixed before the order tends to infinity.
Keeping the whole dyadic remainder avoids an error of order r log n. -/
namespace BD
open Real Presentation.DetRange
noncomputable section

def leading (n : ℕ) := (n:ℝ)/2*log n - (3/2:ℝ)*n*log 2

lemma leading_eq {n : ℕ} (p : 0 < (n:ℝ)) : leading n = (n:ℝ)/2*log ((n:ℝ)/8) := by
  rw [leading,log_div p.ne' (by norm_num),show (8:ℝ) = 2^3 by norm_num,log_pow]
  push_cast
  ring

lemma budget_loss {n d r k : ℝ} (one : 1 ≤ n)
    (lo : 8*(d+r) ≤ n) (hi : n ≤ 8*(d+r)+10+2*k) :
    n/2 * log (n/8) ≤ 4*d*log (n/8)+4*r*log (n/8)+(k+5)*log n := by
  have h : log (n/8) ≤ log n := log_le_log (by linarith) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ n/2-4*d-4*r by linarith),
    mul_le_mul_of_nonneg_right hi (log_nonneg one)]

lemma main_loss {n d r k : ℝ} (p : 0 < n) (q : 0 < d)
    (hi : n ≤ 8*(d+r)+10+2*k) :
    4*d*log (n/8) ≤ 4*d*log d + 4*r+k+5 := by
  have t := log_le_sub_one_of_pos (by positivity : 0 < (n/8)/d)
  rw [log_div (by positivity) q.ne'] at t
  have v := mul_le_mul_of_nonneg_right t q.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ q.ne'] at v
  linarith

lemma rem_loss {n r T C : ℝ} (p : 0 < n) (r0 : 0 ≤ r) (s : r < T) (c : 1 ≤ C) :
    4*r*log (n/8) ≤ 4*r*log T + 4*r*C + n/(2*C) := by
  have t : 0 < T := by linarith
  have cp : 0 < C := by linarith
  have u := log_le_sub_one_of_pos (by positivity : 0 < (n/8)/(T*C))
  rw [log_div (by positivity) (by positivity),log_mul t.ne' cp.ne'] at u
  have v := log_le_sub_one_of_pos cp
  have a : log (n/8) ≤ log T+C+(n/8)/(T*C) := by linarith
  have b : 4*r*((n/8)/(T*C)) ≤ n/(2*C) := by
    field_simp
    nlinarith
  linarith only [b,mul_le_mul_of_nonneg_left a r0]

lemma quadratic_loss {x k : ℝ} (h : 1/2 ≤ x) (hk : k ≤ 4*x) (p : 0 ≤ k) :
    (k+7)*x + k^2 + k + 22 ≤ 150*x^2 := by
  nlinarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ 4*x+k by linarith)]

variable {n d r k l e : ℕ}

lemma Allocation.dyadic_loss (a : Allocation n d r k l e) :
    4*(r:ℝ)*log ((2:ℝ)^l) ≤ e*log 2 + 16*(r+1) + (k:ℝ)^2 := by
  have b : 4*l*r ≤ e + 16*(r+1) + k^2 := by
    have h := a.loss
    have u := a.power
    rw [sq]
    have := Nat.mul_le_mul a.levels a.levels
    omega
  have t : 4*(l:ℝ)*r ≤ e + 16*(r+1) + (k:ℝ)^2 := by exact_mod_cast b
  have hi : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [log_pow]
  linarith only [mul_le_mul_of_nonneg_right t (show 0 ≤ log 2 by linarith [log_two_lower]),
    mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 16*((r:ℝ)+1) + (k:ℝ)^2)]

lemma Allocation.volume_loss (a : Allocation n d r k l e) :
    4*(d:ℝ)*log d + e*log 2 ≤ log (guaranteed n) + 1 + 2*log n := by
  have h := a.main
  have z := a.large
  have p : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have tg : 0 < guaranteed n := by unfold guaranteed; omega
  have g : (volume (recipe n):ℝ) ≤ 2*guaranteed n := by
    exact_mod_cast (show volume (recipe n) ≤ 2*guaranteed n by unfold guaranteed; omega)
  have u := log_le_log (by exact_mod_cast (show 0 < volume (recipe n) by omega)) g
  rw [a.vol] at u
  push_cast at u
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    Nat.cast_sub (by omega : 2 ≤ 4*d),log_mul (by norm_num) (by positivity)] at u
  push_cast at u
  have dn : (d:ℝ) ≤ n := by exact_mod_cast (show d ≤ n by have := a.lower; omega)
  linarith [log_le_log p dn,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem Allocation.log_bound (a : Allocation n d r k l e) {C : ℝ} (hc : 1 ≤ C)
    (small : (r:ℝ)*C ≤ n/C) :
    leading n - log (guaranteed n) ≤ 25*(n/C) + 150*log (n:ℝ)^2 := by
  have two : 2 ≤ n := by have := a.lower; have := a.main; omega
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have dn : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by have := a.main; omega)
  have nl : 8*((d:ℝ)+r) ≤ n := by
    exact_mod_cast (show 8*(d+r) ≤ n by have := a.lower; omega)
  have nh : (n:ℝ) ≤ 8*(d+r)+10+2*k := by exact_mod_cast a.upper
  have np : 0 < (n:ℝ) := by linarith
  have t := budget_loss hn nl nh
  have u := main_loss np dn nh
  have v := rem_loss np (Nat.cast_nonneg r) (by exact_mod_cast a.rem :
    (r:ℝ) < 2^l) hc
  rw [show (n:ℝ)/(2*C) = n/C/2 by ring] at v
  have g : (r:ℝ) ≤ n/C := by
    linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) r)]
  rw [leading_eq np]
  linarith only [t,u,v,a.dyadic_loss,a.volume_loss,
    quadratic_loss (log_lower two) a.digits (Nat.cast_nonneg _),small,g,
    Nat.cast_nonneg (α:=ℝ) r]

end
end BD
