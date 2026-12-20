import Constants.FastOrder

/-! A logarithmic bound with a square root and an iterated logarithm. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m H : ℕ}

lemma bank_cost (hm : 65536 ≤ m) (hp : 0 < H) {C : ℝ} (cp : 0 < C)
    (hc : C*(H:ℝ)^2 ≤ (m:ℝ)*log (m:ℝ)) :
    (least H:ℝ) ≤ 0.881*(log (m:ℝ)+log (log (m:ℝ)) - log C)+3 := by
  have lp : 0 < log (m:ℝ) := by linarith [base_log hm]
  have e := log_le_log (by positivity) hc
  rw [log_mul cp.ne' (by positivity),log_pow,log_mul (npos hm).ne' lp.ne'] at e
  push_cast at e
  linarith only [e,power_bound hp]

lemma lift_cost (hm : 65536 ≤ m) :
    (least (liftHeight m):ℝ) ≤ 0.881*(log (m:ℝ)+log (log (m:ℝ)))+2.46 := by
  let z := (m:ℝ)*log (2*(m:ℝ))/2
  have p := npos hm
  have q : log (2*(m:ℝ)) = log 2 + log (m:ℝ) := log_mul (by norm_num) p.ne'
  have l := base_log hm
  have zz : 1 ≤ z := by
    have m0 : (65536:ℝ) ≤ m := by exact_mod_cast hm
    unfold z
    nlinarith [log_two_gt_d9]
  have g : 0 < liftHeight m := by
    apply Nat.floor_pos.mpr
    exact Real.one_le_sqrt.mpr zz
  have r : 1.86*(liftHeight m:ℝ)^2 ≤ (m:ℝ)*log (m:ℝ) := by
    have e : (liftHeight m:ℝ) ≤ √z := Nat.floor_le (by positivity)
    have t := pow_le_pow_left₀ (by positivity) e 2
    rw [sq_sqrt (by linarith : 0 ≤ z)] at t
    unfold z at t
    nlinarith only [t,mul_le_mul_of_nonneg_left l p.le,
      mul_le_mul_of_nonneg_left (show log (2*(m:ℝ)) ≤ 0.7+log (m:ℝ) by
        linarith [log_two_lt_d9]) p.le,p]
  have s := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/1.86)
  rw [log_div (by norm_num) (by norm_num)] at s
  linarith only [bank_cost hm g (by norm_num) r,s,log_two_gt_d9]

lemma pair_cost (hm : 65536 ≤ m) :
    (least (pairHeight m):ℝ) ≤ 0.881*(log (m:ℝ)+log (log (m:ℝ)))+1.47 := by
  have t := pow_le_pow_left₀ (by positivity)
    (show (pairHeight m:ℝ) ≤ spreadHeight m by exact_mod_cast pair_compare m) 2
  have r : 6*(pairHeight m:ℝ)^2 ≤ (m:ℝ)*log (m:ℝ) := by
    linarith only [t,spread_height_bound (show 8192 ≤ m by omega)]
  have g : 0 < pairHeight m := by unfold pairHeight;omega
  have s := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8/6)
  rw [log_div (by norm_num) (by norm_num),show (8:ℝ)=2^3 by norm_num,log_pow] at s
  push_cast at s
  linarith only [bank_cost hm g (by norm_num) r,s,log_two_gt_d9]

lemma nested {x : ℝ} (h : 11.09 ≤ x) : log x ≤ 0.22*x := by
  have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12^2/2^7)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at t
  push_cast at t
  have s := log_le_sub_one_of_pos (by linarith : 0 < x/12)
  rw [log_div (by linarith) (by norm_num)] at s
  linarith [log_two_lt_d9]

lemma near_log {x y : ℝ} (pos : 0 < x) (q : 0 < y) {c : ℝ}
    (small : y ≤ (1+c)*x) : log y ≤ log x + c := by
  have t := log_le_sub_one_of_pos (div_pos q pos)
  rw [log_div q.ne' pos.ne'] at t
  linarith only [t,(div_le_iff₀ pos).mpr small]

lemma near_both (h : 65536 ≤ n) (p : n ≤ m) (small : (m:ℝ) ≤ 1.01*n) :
    log (m:ℝ)+log (log (m:ℝ)) ≤ log (n:ℝ)+log (log (n:ℝ))+0.011 := by
  have t := near_log (npos h) (npos (h.trans p))
    (c:=0.01) (by linarith only [small])
  have l := base_log h
  have a := near_log (by linarith : 0 < log (n:ℝ))
    (by linarith [base_log (h.trans p)] : 0 < log (m:ℝ)) (c:=0.001) (by linarith)
  linarith

lemma principal_estimate (h : 65536 ≤ n) :
    (principal (n+44):ℝ) ≤ n+5.65*√(log (n:ℝ))+75.01 := by
  have hm : 65536 ≤ n+44 := by omega
  have a := near_log (npos h) (npos hm) (c:=0.001)
    (by push_cast;linarith [show (65536:ℝ) ≤ n by exact_mod_cast h])
  have lp := base_log h
  have g : 3.33 ≤ √(log (n:ℝ)) := by
    nlinarith only [lp,sqrt_nonneg (log (n:ℝ)),sq_sqrt (show 0 ≤ log (n:ℝ) by linarith)]
  have e : √(log (↑(n+44:ℕ):ℝ)) ≤ √(log (n:ℝ))+0.001 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by linarith [base_log hm]),add_sq,sq_sqrt (by linarith)]
    linarith
  have u := deficit_le hm
  rw [Nat.cast_add,Nat.cast_ofNat] at e u
  unfold principal;push_cast
  linarith only [u,e]

lemma frame_estimate (h : 65536 ≤ n) :
    (frameSize (n+44):ℝ) ≤ n+5.65*√(log (n:ℝ))+
      0.881*(log (n:ℝ)+log (log (n:ℝ)))+78.49 := by
  have s := principal_estimate h
  have t : n ≤ principal (n+44) := by unfold principal;omega
  have i : (principal (n+44):ℝ) ≤ 1.01*n := by
    linarith only [s,root_bound (base_log h),x5800 h,base_log h]
  have b := near_both h t i
  have f := lift_cost (h.trans t)
  unfold frameSize;rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [f,b,s]

theorem effective_order (h : 65536 ≤ n) :
    (order n:ℝ) ≤ n+2.643*(log (n:ℝ)+log (log (n:ℝ)))+5.65*√(log (n:ℝ))+83.5 := by
  have s := frame_estimate h
  have t : n ≤ frameSize (n+44) := by unfold frameSize principal;omega
  have i : (frameSize (n+44):ℝ) ≤ 1.01*n := by
    linarith only [s,root_bound (base_log h),x5800 h,base_log h,nested (base_log h)]
  have b := near_both h t i
  have f := pair_cost (h.trans t)
  unfold order;rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [f,b,s]

theorem log_cost (h : 65536 ≤ n) : order n ≤ n+added 12.46 n := by
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_add]
  have b : 12.46*log (n:ℝ) ≤ added 12.46 n := Nat.le_ceil _
  linarith only [effective_order h,root_bound (base_log h),base_log h,nested (base_log h),b]

theorem threshold (h : 65536 ≤ n) : Covers n (n+added 12.46 n) :=
  (effective h).pad (log_cost h)

end
end BD.Optim.Fast
