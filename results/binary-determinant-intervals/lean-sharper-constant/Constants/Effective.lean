import Constants.Fees

/-! A simple all-real upper bound accompanying the sharper integer formula. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

lemma deficit_cap (hm : 8192 ≤ m) : (deficit m:ℝ) ≤ 8.25*√(log (m:ℝ))+12 := by
  unfold deficit; push_cast
  linarith only [(dial_estimates hm).2.1]

lemma radical (hm : 8192 ≤ m) : 3*√(log (m:ℝ)) ≤ log (m:ℝ) := by
  have t := ln9 hm
  nlinarith only [t,sq_sqrt (show 0 ≤ log (m:ℝ) by linarith),sqrt_nonneg (log (m:ℝ))]

lemma box_fee (hm : 8192 ≤ m) : (fee (lastBox m):ℝ) ≤ 2.08*log (m:ℝ)+8.7 := by
  have t := principal_bound hm
  have u : (lastBox m:ℝ) ≤ 9*m := by
    exact_mod_cast (show lastBox m ≤ 9*m by unfold lastBox;omega)
  have p : 0 < lastBox m := by unfold lastBox;omega
  have r := log_le_log (by positivity) u
  rw [log_mul (by norm_num) (npos hm).ne'] at r
  have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8)
  rw [log_div (by norm_num) (by norm_num),show (8:ℝ)=2^3 by norm_num,log_pow] at l
  push_cast at l
  linarith only [fee_bound p,r,l,log_two_lt_d9]

lemma rect_cap (hm : 8192 ≤ m) :
    (rectSize m:ℝ) ≤ m+2.08*log (m:ℝ)+8.25*√(log (m:ℝ))+85.7 := by
  unfold rectSize principal;push_cast
  linarith only [deficit_cap hm,box_fee hm]

lemma gentle_fee (hm : 8192 ≤ m) :
    (fee (gentle m):ℝ) ≤ 2.08*log (m:ℝ)+2.62 := by
  have z : (8192:ℝ) ≤ m := by exact_mod_cast hm
  have a : 2*(gentle m:ℝ) ≤ rectSize m+2 := by
    exact_mod_cast (show 2*gentle m ≤ rectSize m+2 by unfold gentle;omega)
  have u : (gentle m:ℝ) ≤ 0.51*m := by
    linarith only [a,z,x900 hm,rect_cap hm,radical hm]
  have p : 0 < gentle m := by unfold gentle rectSize;omega
  have r := log_le_log (by positivity) u
  rw [log_mul (by norm_num) (npos hm).ne'] at r
  have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.51*2)
  rw [log_mul (by norm_num) (by norm_num)] at l
  linarith only [fee_bound p,r,l,log_two_gt_d9]

theorem centered_cap (hm : 8192 ≤ m) :
    (centeredSize m:ℝ) ≤ m+6.24*log (m:ℝ)+8.25*√(log (m:ℝ))+92 := by
  unfold centeredSize;push_cast
  linarith only [rect_cap hm,gentle_fee hm]

lemma start_log (hn : 8066 ≤ n) : log (↑(n+126:ℕ):ℝ) ≤ log (n:ℝ)+0.016 := by
  have h : (8066:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have v := log_le_sub_one_of_pos (div_pos (npos (show 8192 ≤ n+126 by omega)) p)
  rw [log_div (by positivity) p.ne'] at v
  have t : (↑(n+126:ℕ):ℝ)/n ≤ 1.016 := by rw [div_le_iff₀ p];push_cast;linarith
  linarith only [v,t]

theorem effective_order (hn : 8066 ≤ n) :
    (centeredSize (n+126):ℝ) ≤ n+6.24*log (n:ℝ)+8.25*√(log (n:ℝ))+219 := by
  have hm : 8192 ≤ n+126 := by omega
  have a := start_log hn
  have l := ln9 hm
  have g : 2.9 ≤ √(log (n:ℝ)) := by
    have low : 8.98 ≤ log (n:ℝ) := by linarith only [a,l]
    nlinarith only [low,sqrt_nonneg (log (n:ℝ)),sq_sqrt (show 0 ≤ log (n:ℝ) by linarith)]
  have e : √(log (↑(n+126:ℕ):ℝ)) ≤ √(log (n:ℝ))+0.003 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by linarith),add_sq,sq_sqrt (by linarith)]
    linarith
  have c := centered_cap hm
  rw [Nat.cast_add,Nat.cast_ofNat] at c a e
  linarith only [c,a,e]

theorem log_cost (hn : 8066 ≤ n) :
    centeredSize (n+126) ≤ n + added 33.3 n := by
  have hm : 8192 ≤ n+126 := by omega
  have h := centered_cap hm
  have s := radical hm
  have a := start_log hn
  have l := ln9 hm
  have b : 33.3*log (n:ℝ) ≤ added 33.3 n := Nat.le_ceil _
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_add]
  rw [Nat.cast_add,Nat.cast_ofNat] at h a s l
  linarith only [h,a,s,l,b]

theorem threshold8066 (hn : 8066 ≤ n) : Covers n (n + added 33.3 n) :=
  (effective hn).pad (log_cost hn)

end
end BD.Optim
