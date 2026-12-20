import Proof.CubeCertificate

/-! Separate the analytic loss at the inner order from the cost of
transferring and rounding the integer product. -/
namespace BD.Cube
open Real
noncomputable section

variable {n m d r k C a v : ℝ}

lemma trimmed (p : 1 ≤ k) (t : k^4 ≤ r) (pm : 0 < m)
    (lo : m*r ≤ n) (hi : n ≤ m*(r+2)) (pc : 0 < C) (h : r-d ≤ 3+C*√r) :
    k*m ≤ n ∧ k^2*(n-m*d) ≤ (5+C)*n := by
  have pk : 0 < k := by linarith
  have y : k^2 ≤ √r := le_sqrt_of_sq_le (by rw [←pow_mul]; exact t)
  have f : k^2 ≤ r := (pow_le_pow_right₀ p (by decide : 2 ≤ 4)).trans t
  have pr : 0 ≤ r := (sq_nonneg _).trans f
  have z : k^2*√r ≤ r := by
    apply (mul_le_mul_of_nonneg_right y (sqrt_nonneg _)).trans
    rw [←sq,sq_sqrt pr]
  constructor
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by nlinarith : k ≤ r) pm.le).trans lo
  have aux : k^2*(r+2-d) ≤ (5+C)*r := by
    linarith only [f,mul_le_mul_of_nonneg_left h (sq_nonneg k),
      mul_le_mul_of_nonneg_left z pc.le]
  linarith only [mul_le_mul_of_nonneg_left aux pm.le,
    mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ 5+C),
    mul_le_mul_of_nonneg_left hi (sq_nonneg k)]

lemma log_increment (p : 0 < a) (le : a ≤ n) (hk : 1 ≤ k) (u : log n ≤ 2*k) :
    n/2*log n ≤ a/2*log a + 2*k*(n-a) := by
  have pn := p.trans_le le
  have x := log_le_sub_one_of_pos (div_pos pn p)
  rw [log_div pn.ne' p.ne'] at x
  have y := mul_le_mul_of_nonneg_right x p.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ p.ne',one_mul] at y
  have q : log n + 1 ≤ 4*k := by linarith
  linarith only [y,mul_le_mul_of_nonneg_right q (sub_nonneg.mpr le)]

lemma weighted_loss {R : ℝ} (hk : 1 ≤ k) (pm : 0 < m) (pd : 0 < d) (pr : 0 < R)
    (log_m : log m = k * log 2) (u : log n ≤ 2*k)
    (a : m*d ≤ n) (b : R*m ≤ n) (c : R*k*(n-m*d) ≤ (5+C)*n)
    (gain : m*(d*(k/2-1)*log 2 + d/2*log d - 3*d/R) ≤ m*log 2 + v) :
    (n/2*log n - n*log 2 - v)*R ≤ (14+2*C)*n := by
  have pos := mul_pos pm pd
  have first := log_increment pos a hk u
  rw [log_mul pm.ne' pd.ne',log_m] at first
  have cmp := mul_le_mul_of_nonneg_right gain pr.le
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ pr.ne'] at cmp
  have el : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have l : R*m*log 2 ≤ n :=
    (mul_le_of_le_one_right (by positivity) el).trans b
  linarith only [cmp,mul_le_mul_of_nonneg_right first pr.le,c,l,a,
      mul_le_mul_of_nonneg_right a
        (mul_nonneg pr.le (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))]

lemma loss (hk : 1 ≤ k) (pm : 0 < m) (pd : 0 < d) (pc : 0 < C)
    (pn : 0 < log n) (log_m : log m = k * log 2) (u : log n ≤ 2*k)
    (a : m*d ≤ n) (b : k*m ≤ n) (c : k^2*(n-m*d) ≤ (5+C)*n)
    (gain : m*(d*(k/2-1)*log 2 + d/2*log d - 3*d/k) ≤ m*log 2 + v) :
    n/2*log n - n*log 2 - (28+4*C)*n/log n ≤ v := by
  have pk : 0 < k := by linarith
  have pos := mul_pos pm pd
  have z := weighted_loss hk pm pd pk log_m u a b (by simpa only [←sq] using c) gain
  have v1 : n/2*log n - n*log 2 - v ≤ (14+2*C)*n/k := (le_div_iff₀ pk).mpr z
  have np := pos.trans_le a
  have v2 : (14+2*C)*n/k ≤ (28+4*C)*n/log n := by
    rw [div_le_div_iff₀ pk pn]
    linarith only [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (14+2*C)*n)]
  linarith only [v1,v2]

end
end BD.Cube
