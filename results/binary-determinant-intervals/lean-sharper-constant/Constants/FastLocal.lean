import Constants.FastScale
import Constants.Patterns

/-! Initial support test. A dictionary rather than a minor detector
pays for the case of exactly three coordinates. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n s v q : ℕ}

lemma small_term (h : 65536 ≤ n) (s : ℕ) :
    0 ≤ (noise h).a*s ∧ 720*((noise h).a*s) ≤ s :=
  ⟨mul_nonneg (noise h).pos (by positivity),by
    linarith only [mul_le_mul_of_nonneg_right (noise_small h) (Nat.cast_nonneg (α:=ℝ) s)]⟩

lemma triple_cost (h : 65536 ≤ n) :
    (n.choose 3:ℝ)*(2^(2^3:ℕ)*(single (noise h) 3)^n) ≤ exp (-20*log (n:ℝ)) := by
  let r := noise h
  have sm : 0 ≤ r.a*3 ∧ 720*(r.a*3) ≤ 3 := by simpa [r] using small_term h 3
  have e := single_taylor r 3 (c:=0.99) (by norm_num) (by push_cast;linarith)
    (by push_cast;nlinarith [sm.1,sm.2])
  have t : (2:ℝ)^(2^3:ℕ) ≤ exp (log (n:ℝ)/2) := by
    rw [←log_le_iff_le_exp (by positivity),log_pow]
    norm_num
    have z := log_le_log (by norm_num : (0:ℝ) < 2^16) (show (2:ℝ)^16 ≤ n by exact_mod_cast h)
    rw [log_pow] at z;push_cast at z;linarith
  apply le_trans (times_exp (by positivity) (mul_nonneg (by positivity)
    (pow_nonneg (single_nn _ _) _)) (choose_raw (by omega : 8192≤n) 3)
    (times_exp (by positivity) (pow_nonneg (single_nn _ _) _) t
      (pow_to_exp (single_nn _ _) e _)))
  rw [exp_le_exp];push_cast;unfold r
  linarith only [noise_eq h,base_log h]

lemma single_big (r : Rate) (s : ℕ) (u : 1 ≤ r.a*s) :
    single r s ≤ exp (-(1/2)) := by
  have e : (1-2*r.a)^s ≤ exp (-2) := by
    apply (pow_to_exp (sub_nonneg.mpr r.half)
      (show 1-2*r.a ≤ exp (-(2*r.a)) by linarith [add_one_le_exp (-(2*r.a))]) s).trans
    rw [exp_le_exp];linarith
  have l : exp (-2) ≤ 1/7 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have z : 4/7 ≤ exp (-(1/2)) := by
    rw [← log_le_iff_le_exp (by norm_num),show (4/7:ℝ)=(8/7)/2 by norm_num,
      log_div (by norm_num) (by norm_num)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8/7),log_two_gt_d9]
  unfold single;linarith

lemma twentyEight : (28:ℝ) ≤ exp 3.4 := by
  rw [←log_le_iff_le_exp (by norm_num),show (28:ℝ)=(7/8)*2^5 by norm_num,
    log_mul (by norm_num) (by norm_num),log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<7/8),log_two_lt_d9]

lemma short_linear (h : 65536 ≤ n) (vs : v ≤ s) {c : ℝ}
    (hc : 0 ≤ c) {b : ℝ} (hq : b*n ≤ q)
    (pay : 22 + 2*(s:ℝ) ≤ 8*b*c*s)
    (tail : single (noise h) s ≤ exp (-(c*((noise h).a*s)))) :
    (n.choose s : ℝ)*((n.choose v : ℝ)*(single (noise h) s)^q) ≤ exp (-22*log (n:ℝ)) := by
  let r := noise h
  apply le_trans (times_exp (by positivity) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (single_nn _ _) _))
    (choose_raw (by omega : 8192≤n) s) (times_exp (by positivity) (pow_nonneg (single_nn _ _) _) (choose_raw (by omega : 8192≤n) v)
      (pow_to_exp (single_nn _ _) tail _)))
  rw [exp_le_exp]
  have x : 0 ≤ log (n:ℝ) := by linarith [base_log h]
  have v' : (v:ℝ) ≤ s := by exact_mod_cast vs
  have p := mul_le_mul_of_nonneg_right hq
    (mul_nonneg hc (mul_nonneg (noise h).pos (Nat.cast_nonneg (α:=ℝ) s)))
  linarith only [p, mul_le_mul_of_nonneg_right v' x, mul_le_mul_of_nonneg_right pay x,
    congrArg (fun y : ℝ => b*c*s*y) (noise_eq h)]



lemma pass_one_cost (h : 65536 ≤ n) (hs : 4 ≤ s) (sm : s < firstPass n) (vs : v ≤ s)
    (hq : 0.66*(n:ℝ) ≤ q) (hl : s ≤ 12 → 0.96*(n:ℝ) ≤ q) :
    (n.choose s : ℝ)*((n.choose v : ℝ)*(single (noise h) s)^q) ≤ exp (-22*log (n:ℝ)) := by
  let r := noise h
  have a : 0 ≤ r.a*s ∧ 720*(r.a*s) ≤ s := small_term h s
  by_cases small : s ≤ 12
  · have l : (4:ℝ) ≤ s := by exact_mod_cast hs
    have u : (s:ℝ) ≤ 12 := by exact_mod_cast small
    by_cases four : s=4
    · have eq : (s:ℝ)=4 := by exact_mod_cast four
      exact short_linear h vs (by norm_num : (0:ℝ) ≤ 0.98) (hl small)
        (by linarith) (single_taylor r s (by norm_num) (by linarith) (by nlinarith [a.1,a.2]))
    have l' : (5:ℝ) ≤ s := by exact_mod_cast (show 5 ≤ s by omega)
    exact short_linear h vs (by norm_num : (0:ℝ) ≤ 0.94) (hl small)
      (by linarith) (single_taylor r s (by norm_num) (by linarith) (by nlinarith [a.1,a.2]))
  have lo : (13:ℝ) ≤ s := by exact_mod_cast (show 13 ≤ s by omega)
  rcases le_or_gt (s:ℝ) 64 with l|m
  · exact short_linear h vs (by norm_num : (0:ℝ) ≤ 0.8) hq
      (by linarith) (single_taylor r s (by norm_num) (by linarith) (by nlinarith [a.1,a.2]))
  rcases le_or_gt (s:ℝ) 200 with l|m'
  · exact short_linear h vs (by norm_num : (0:ℝ) ≤ 0.5) hq
      (by linarith) (single_taylor r s (by norm_num) (by linarith) (by nlinarith [a.1,a.2]))
  rcases le_total ((noise h).a*s) 1 with z|z
  · have t := one_exp (noise h) s
    rw [min_eq_left z] at t
    exact short_linear h vs (by norm_num : (0:ℝ) ≤ 2/5) hq (by linarith) t
  have t := single_big _ _ z
  unfold firstPass at sm
  have ub : 28*(s:ℝ) ≤ n := by exact_mod_cast (show 28*s ≤ n by omega)
  have v' : (v:ℝ) ≤ s := by exact_mod_cast vs
  have bs := choose_bar (show s ≤ n by omega) (by norm_num) twentyEight
  have bv := choose_bar (show v ≤ n by omega) (by norm_num) twentyEight
  apply le_trans (times_exp (by positivity) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (single_nn _ _) _))
    bs (times_exp (by positivity) (pow_nonneg (single_nn _ _) _) bv
      (pow_to_exp (single_nn _ _) t _)))
  rw [exp_le_exp]
  linarith [x5800 h,npos h]


end
end BD.Optim.Fast
