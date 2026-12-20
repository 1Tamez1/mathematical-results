import Constants.TenScale

/-! Intermediate and large supports up to one twenty-second of the dimension. -/
namespace BD.Optim.Ten
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n s v q : ℕ}

lemma single_dense (r : Rate) (s : ℕ) (u : 1.7 ≤ r.a*s) :
    single r s ≤ exp (-0.64) := by
  have e : (1-2*r.a)^s ≤ exp (-3.4) := by
    apply (pow_to_exp (sub_nonneg.mpr r.half)
      (show 1-2*r.a ≤ exp (-(2*r.a)) by linarith [add_one_le_exp (-(2*r.a))]) s).trans
    rw [exp_le_exp];linarith
  have l : exp (-3.4) ≤ 1/28 := by
    rw [exp_neg,←one_div]; exact one_div_le_one_div_of_le (by norm_num) twentyEight
  have z : (29:ℝ)/56 ≤ exp (-0.64) := by
    rw [← log_le_iff_le_exp (by norm_num),show (29:ℝ)/56=(29/28)/2 by norm_num,
      log_div (by norm_num) (by norm_num)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<29/28),log_two_gt_d9]
  unfold single;linarith

lemma middle (h : 65536 ≤ n) (vs : v ≤ s) (sn : 22*s ≤ n)
    (hq : 0.6*(n:ℝ) ≤ q) (hz : 0.3 ≤ (noise h).a*s) (hu : (noise h).a*s ≤ 1) :
    (n.choose s : ℝ)*((n.choose v : ℝ)*(single (noise h) s)^q) ≤ exp (-14.5*log (n:ℝ)) := by
  let r := noise h
  let x := log (n:ℝ)
  have xl : 11.09 ≤ x := base_log h
  have xp : 0 < x := by linarith
  have a : (17:ℝ)*x ≤ exp (0.48*x) := by
    rw [←log_le_iff_le_exp (by positivity),log_mul (by norm_num) xp.ne']
    have b := log_le_sub_one_of_pos (by norm_num : 0 < (17:ℝ)/16)
    rw [log_div (by norm_num) (by norm_num),show (16:ℝ)=2^4 by norm_num,log_pow] at b
    push_cast at b
    linarith [log_two_lt_d9,nested xl]
  have z : n/(17*x) ≤ (s:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < (17:ℝ)*x)).mpr
    have e : r.a * n = 4.975*x := noise_eq h
    linarith only [mul_le_mul_of_nonneg_right hz (npos h).le,
      congrArg (fun y : ℝ => y*s) e, mul_nonneg xp.le (Nat.cast_nonneg (α:=ℝ) s)]
  have l : 348 ≤ (s:ℝ) := by
    have p : 1160 * (noise h).a ≤ 1 := noise_small h
    linarith only [hz,mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (α:=ℝ) s)]
  have t := one_exp r s
  rw [min_eq_left hu] at t
  have bs := choose_bar (show s ≤ n by omega) (by positivity) a
  have bv := choose_bar (show v ≤ n by omega) (by positivity) a
  apply le_trans (times_exp (by positivity) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (single_nn _ _) _))
    bs (times_exp (by positivity) (pow_nonneg (single_nn _ _) _) bv
      (pow_to_exp (single_nn _ _) t _)))
  rw [exp_le_exp]
  have u : (v:ℝ) ≤ s := by exact_mod_cast vs
  have e : r.a*n = 4.975*x := noise_eq h
  have p := mul_le_mul_of_nonneg_right hq
    (mul_nonneg r.pos (Nat.cast_nonneg (α:=ℝ) s))
  linarith only [p,congrArg (fun y : ℝ => y*s) e,z,mul_le_mul_of_nonneg_right
    u xp.le,mul_le_mul_of_nonneg_right l xp.le,mul_le_mul_of_nonneg_right xl
      (Nat.cast_nonneg (α:=ℝ) s),xp]


lemma dense_cut (h : 65536 ≤ n) (vs : v ≤ s) (sn : 22*s ≤ n)
    (hq : 0.6*(n:ℝ) ≤ q) (hz : 1 ≤ (noise h).a*s) :
    (n.choose s : ℝ)*((n.choose v : ℝ)*(single (noise h) s)^q) ≤ exp (-14.5*log (n:ℝ)) := by
  let r := noise h
  have v' : (v:ℝ) ≤ s := by exact_mod_cast vs
  by_cases sm : 32*s ≤ n
  · have hs : 32*(s:ℝ) ≤ n := by exact_mod_cast sm
    have e : (32:ℝ) ≤ exp 3.47 := by
      rw [←log_le_iff_le_exp (by norm_num),show (32:ℝ)=2^5 by norm_num,log_pow]
      push_cast;linarith [log_two_lt_d9]
    have bs := choose_bar (show s ≤ n by omega) (by norm_num) e
    have bv := choose_bar (show v ≤ n by omega) (by norm_num) e
    apply le_trans (times_exp (by positivity) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (single_nn _ _) _))
      bs (times_exp (by positivity) (pow_nonneg (single_nn _ _) _) bv
        (pow_to_exp (single_nn _ _) (single_big r s hz) _)))
    rw [exp_le_exp]
    linarith [x5800 h,npos h]
  have hs : 22*(s:ℝ) ≤ n := by exact_mod_cast sn
  have lb : (n:ℝ) ≤ 32*s := by exact_mod_cast (show n ≤ 32*s by omega)
  have z : 1.7 ≤ (noise h).a*s := by
    linarith only [noise_eq h,base_log h,mul_le_mul_of_nonneg_left lb (noise h).pos]
  have e : (22:ℝ) ≤ exp 3.16 := by
    rw [←log_le_iff_le_exp (by norm_num),show (22:ℝ)=(11/16)*2^5 by norm_num,
      log_mul (by norm_num) (by norm_num),log_pow]
    push_cast;linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<11/16)]
  have bs := choose_bar (show s ≤ n by omega) (by norm_num) e
  have bv := choose_bar (show v ≤ n by omega) (by norm_num) e
  apply le_trans (times_exp (by positivity) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (single_nn _ _) _))
    bs (times_exp (by positivity) (pow_nonneg (single_nn _ _) _) bv
      (pow_to_exp (single_nn _ _) (single_dense r s z) _)))
  rw [exp_le_exp]
  linarith [x5800 h,npos h]

end
end BD.Optim.Ten
