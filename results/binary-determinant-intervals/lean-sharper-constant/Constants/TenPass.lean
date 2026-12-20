import Constants.TenRare

/-! Three independent checks on the same prefix at different support scales. -/
namespace BD.Optim.Ten
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n s v q : ℕ}

lemma later_price (h : 65536 ≤ n) {m d : ℕ} {a b c : ℝ} (pa : 0 < a) (ab : a ≤ exp b)
    (_u : a*(s:ℝ) ≤ n) (sn : s ≤ n)
    (dec : allowance (noise h) d m ≤ exp (-c))
    (ok : 2*((n:ℝ)/a+s*b) + 14.5*log n ≤ c*q) :
    (n.choose s : ℝ)*((n.choose s : ℝ)*(allowance (noise h) d m)^q) ≤ exp (-14.5*log (n:ℝ)) := by
  have cb := choose_bar sn pa ab
  have nn := pow_nonneg (allowance_nn (noise h) d m) q
  apply le_trans (times_exp (by positivity) (mul_nonneg (Nat.cast_nonneg _) nn) cb
    (times_exp (by positivity) nn cb (pow_to_exp (allowance_nn _ _ _) dec _)))
  rw [exp_le_exp];linarith only [ok]

lemma pass_two_cost (h : 65536 ≤ n) :
    (n.choose (n/8) : ℝ) * ((n.choose (n/8) : ℝ) *
      (allowance (noise h) 3 (firstPass n))^(52*n/100)) ≤ exp (-14.5*log (n:ℝ)) := by
  let r := noise h
  have v : 2.5 ≤ r.a*firstPass n := by
    have wh : (n:ℝ) ≤ 22*firstPass n := by
      exact_mod_cast (show n ≤ 22*firstPass n by unfold firstPass; omega)
    have z : r.a * n = 4.975 * log (n:ℝ) := noise_eq h
    linarith only [z,base_log h,mul_le_mul_of_nonneg_left wh r.pos]
  have x := base_log h
  have y : exp (-(r.a*firstPass n)) ≤ 1/12 := by
    rw [←log_le_log_iff (exp_pos _) (by norm_num),log_exp,one_div,log_inv]
    have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12^2/2^7)
    rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at e
    push_cast at e;linarith [log_two_lt_d9]
  have e : allowance r 3 (firstPass n) ≤ exp (-1.5) := by
    have small : (5/24:ℝ) ≤ exp (-1.5) := by
      rw [← log_le_iff_le_exp (by norm_num),show (5:ℝ)/24=(5/6)/2^2 by norm_num,
        log_div (by norm_num) (by norm_num),log_pow]
      push_cast;linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/6),log_two_gt_d9]
    apply le_trans _ small
    unfold allowance
    linarith only [(decay r _).trans y]
  have cb : (8:ℝ) ≤ exp 2.08 := by
    rw [←log_le_iff_le_exp (by norm_num),show (8:ℝ)=2^3 by norm_num,log_pow]
    push_cast;linarith [log_two_lt_d9]
  have up : 8*((n/8:ℕ):ℝ) ≤ n := by exact_mod_cast (show 8*(n/8) ≤ n by omega)
  have dn : 519*(n:ℝ) ≤ 1000*((52*n/100:ℕ):ℝ) := by
    exact_mod_cast (show 519*n ≤ 1000*(52*n/100) by omega)
  exact later_price h (by norm_num) cb up (by omega) e (by linarith [x5800 h])

lemma pass_three_cost (h : 65536 ≤ n) :
    (n.choose (n/3) : ℝ) * ((n.choose (n/3) : ℝ) *
      (allowance (noise h) 7 (secondPass n))^(315*n/1000)) ≤ exp (-14.5*log (n:ℝ)) := by
  let r := noise h
  have v : 6.8 ≤ r.a*secondPass n := by
    have wh : (n:ℝ) ≤ 8*secondPass n := by
      exact_mod_cast (show n ≤ 8*secondPass n by unfold secondPass; omega)
    have z : r.a * n = 4.975 * log (n:ℝ) := noise_eq h
    linarith only [z,base_log h,mul_le_mul_of_nonneg_left wh r.pos]
  have x := base_log h
  have y : exp (-(r.a*secondPass n)) ≤ 1/768 := by
    rw [←log_le_log_iff (exp_pos _) (by norm_num),log_exp,one_div,log_inv,
      show (768:ℝ) = (3/2)*2^9 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    push_cast
    linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)]
  have e : allowance r 7 (secondPass n) ≤ exp (-4.65) := by
    have small : (7/768:ℝ) ≤ exp (-4.65) := by
      rw [← log_le_iff_le_exp (by norm_num),show (7:ℝ)/768=(7/6)/2^7 by norm_num,
        log_div (by norm_num) (by norm_num),log_pow]
      push_cast;linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<7/6),log_two_gt_d9]
    apply le_trans _ small
    unfold allowance
    linarith only [(decay r _).trans y]
  have cb : (3:ℝ) ≤ exp 1.11 := by
    rw [←log_le_iff_le_exp (by norm_num)]
    have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3^2/2^3)
    rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at t
    push_cast at t;linarith [log_two_lt_d9]
  have up : 3*((n/3:ℕ):ℝ) ≤ n := by exact_mod_cast (show 3*(n/3) ≤ n by omega)
  have dn : 314*(n:ℝ) ≤ 1000*((315*n/1000:ℕ):ℝ) := by
    exact_mod_cast (show 314*n ≤ 1000*(315*n/1000) by omega)
  exact later_price h (by norm_num) cb up (by omega) e (by linarith [x5800 h])

end
end BD.Optim.Ten
