import Proof.FlipTests
import Proof.Tails
import Proof.LogBounds

/-! The exact parameters of the independent-flip argument. A single explicit cutoff
suffices for the estimates. -/
namespace BD.Flip
open Real Finset
open scoped Classical
noncomputable section

def C : ℕ := 1000000000
def L : ℕ := 200
def m (n : ℕ) := n/10000+1
def K (n : ℕ) := ⌈128*log (n:ℝ)⌉₊
def l (n : ℕ) := K n / 2
def clock (n : ℕ) := 1000000000 * log (n:ℝ)
def alpha (n : ℕ) := clock n / n

variable {n s v : ℕ}

lemma size (h : cutoff ≤ n) : 10^15 ≤ n := h
lemma log4 (h : cutoff ≤ n) : (4:ℝ) ≤ log n := by
  have b : (2:ℝ)^8 ≤ n := by exact_mod_cast (show 2^8 ≤ n by have := size h; omega)
  have := log_le_log (by positivity) b
  rw [log_pow] at this
  push_cast at this
  linarith [log_two_lower]
lemma real_pos (h : cutoff ≤ n) : 0 < (n:ℝ) := by
  exact_mod_cast (show 0 < n by have := size h; omega)

lemma fit (h : cutoff ≤ n) : 4000 * clock n ≤ (n:ℝ) := by
  unfold clock; linarith [log_at_scale h]
lemma clock_pos (h : cutoff ≤ n) : 0 < clock n := by unfold clock; linarith [log4 h]

lemma alpha_mul (h : cutoff ≤ n) : alpha n * n = clock n := div_mul_cancel₀ _ (real_pos h).ne'
lemma alpha_small (h : cutoff ≤ n) : 4000 * alpha n ≤ 1 := by
  rw [alpha,←mul_div_assoc,div_le_iff₀ (real_pos h),one_mul]
  exact fit h

def rate (h : cutoff ≤ n) : Rate where
  a := alpha n
  pos := (div_pos (clock_pos h) (real_pos h)).le
  half := by linarith [alpha_small h]

lemma step_size (h : cutoff ≤ n) :
    60 * log (n:ℝ) ≤ (l n : ℝ) ∧ (l n : ℝ) ≤ 128*log (n:ℝ)+1 ∧ l n+L ≤ K n := by
  have u := log4 h
  have lo : 128*log (n:ℝ) ≤ K n := Nat.le_ceil _
  have hi : (K n:ℝ) < 128*log (n:ℝ)+1 := Nat.ceil_lt_add_one (by linarith)
  have x : (K n:ℝ) ≤ 2*(l n:ℝ)+1 := by exact_mod_cast (show K n ≤ 2*l n+1 by unfold l; omega)
  have y : (l n:ℝ) ≤ K n := by exact_mod_cast (show l n ≤ K n by unfold l; omega)
  have lg : 400 ≤ K n := by exact_mod_cast (show (400:ℝ) ≤ K n by linarith)
  exact ⟨by linarith, by linarith, by unfold l L; omega⟩

lemma room (h : cutoff ≤ n) :
    m n + l n ≤ n/2 ∧ 0 < l n ∧ n/3 + m n ≤ n/2 ∧ 2*L ≤ m n := by
  obtain ⟨low,high,_⟩ := step_size h
  have b : 8*l n ≤ n := by
    exact_mod_cast (show 8*(l n:ℝ) ≤ n by linarith [log_at_scale h,log4 h])
  have p : 0 < l n := by exact_mod_cast (show 0 < (l n:ℝ) by linarith [log4 h])
  have := size h
  unfold m L
  omega

lemma choose_cost (h : cutoff ≤ n) (s : ℕ) :
    (n.choose s : ℝ) ≤ exp (s * log (n:ℝ)) := by
  rw [exp_nat_mul,exp_log (real_pos h)]
  exact_mod_cast Nat.choose_le_pow n s

lemma decay (r : Rate) (s : ℕ) :
    (1-r.a)^s ≤ exp (-(r.a*s)) := by
  apply (pow_to_exp (show 0 ≤ 1-r.a by linarith [r.half])
    (show 1-r.a ≤ exp (-r.a) by linarith [add_one_le_exp (-r.a)]) s).trans
  rw [exp_le_exp]; linarith

lemma one_tail (r : Rate) (s q : ℕ) :
    (allowance r 1 s)^q ≤ exp ((q:ℝ) * (-(min (r.a*s) 1)/4)) := by
  apply pow_to_exp (allowance_nn r _ _)
  have f := (decay r s).trans (exp_neg_linear (mul_nonneg r.pos (Nat.cast_nonneg _)))
  rw [allowance,pow_one]
  linarith only [f,add_one_le_exp (-(min (r.a*s) 1)/4)]

lemma short_cost (h : cutoff ≤ n) (hs : L ≤ s) (sm : s < m n)
    (vs : v ≤ s) :
    (n.choose s : ℝ) * ((n.choose v : ℝ) * (allowance (rate h) 1 s)^(n/3)) ≤
      exp (-8 * clock n) := by
  have big := size h
  unfold L at hs
  unfold m at sm
  have sn : s ≤ n := by omega
  have vn : v ≤ n := by omega
  have bn := pow_nonneg (allowance_nn (rate h) 1 s) (n/3)
  have tail := one_tail (rate h) s (n/3)
  have qp : (n:ℝ) ≤ 4*((n/3:ℕ):ℝ) := by exact_mod_cast (show n ≤ 4*(n/3) by omega)
  have sp : (200:ℝ) ≤ s := by exact_mod_cast hs
  have sv : (v:ℝ) ≤ s := by exact_mod_cast vs
  change _ ≤ exp (_ * (-(min (alpha n * s) 1)/4)) at tail
  rcases le_total (alpha n * s) 1 with e|e
  · rw [min_eq_left e] at tail
    have th : (allowance (rate h) 1 s)^(n/3) ≤ exp (-(clock n)*s/16) := by
      apply tail.trans
      rw [exp_le_exp,←alpha_mul h]
      nlinarith only [mul_le_mul_of_nonneg_right qp
        (mul_nonneg (show 0 ≤ alpha n from (rate h).pos) (Nat.cast_nonneg (α:=ℝ) s))]
    apply le_trans (times_exp (by positivity) (by positivity) (choose_cost h s)
      (times_exp (by positivity) bn (choose_cost h v) th))
    rw [exp_le_exp]
    have z : 0 ≤ log (n:ℝ) := by linarith [log4 h]
    unfold clock
    nlinarith only [mul_le_mul_of_nonneg_right sp z,mul_le_mul_of_nonneg_right sv z,z]
  rw [min_eq_right e] at tail
  have xs : (10000:ℝ)*s ≤ n := by exact_mod_cast (show 10000*s ≤ n by omega)
  apply le_trans (times_exp (by positivity) (by positivity) (choose_weight sn)
    (times_exp (by positivity) bn (choose_weight vn) tail))
  rw [exp_le_exp]
  linarith [fit h,clock_pos h]

lemma long_tail (h : cutoff ≤ n) :
    allowance (rate h) (l n) (m n) ≤ exp (-10 * log n) := by
  have x := log4 h
  have first : (1/2:ℝ)^(l n) ≤ exp (-20 * log n) := by
    apply (pow_to_exp (by norm_num : 0 ≤ (1/2:ℝ))
      (show (1/2:ℝ) ≤ exp (-1/2) by linarith [add_one_le_exp (-1/2)]) (l n)).trans
    rw [exp_le_exp]
    linarith [(step_size h).1]
  have next : (1-(rate h).a)^(m n) ≤ exp (-20 * log n) := by
    apply (decay (rate h) _).trans
    rw [exp_le_exp]
    have e : (n:ℝ) ≤ 10000*m n := by exact_mod_cast (show n ≤ 10000*m n by unfold m; omega)
    have r := mul_le_mul_of_nonneg_left e (show 0 ≤ alpha n from (rate h).pos)
    rw [alpha_mul h] at r
    change -(alpha n * m n) ≤ _
    unfold clock at r
    linarith
  have a : 0 ≤ 1-(rate h).a := by linarith [(rate h).half]
  have up : allowance (rate h) (l n) (m n) ≤ 2*exp (-20 * log n) := by
    rw [allowance]
    have := mul_nonneg (pow_nonneg a (m n)) (by positivity : 0 ≤ (1/2:ℝ)^(l n))
    linarith
  apply up.trans
  have h2 : (2:ℝ) ≤ exp (10 * log n) := two_exp.trans (exp_monotone (by linarith))
  rw [show -10 * log n = 10 * log n + -20 * log n by ring,exp_add]
  exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le

end
end BD.Flip
