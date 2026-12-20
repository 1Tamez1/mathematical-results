import Constants.NineOrder

/-! A logarithmic bound uniform over all large orders. -/
namespace BD.Optim.Lift
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
open Ten

lemma principal_estimate (h : 65536 ≤ n) :
    (Ten.principal (n+grant n):ℝ) ≤ n+4.58*√(log (n:ℝ))+36.01+grant n := by
  have ug : (grant n:ℝ) ≤ 6 := by exact_mod_cast grant_le n
  have hm : 65536 ≤ n+grant n := by omega
  have a := near_log (Fast.npos h) (Fast.npos hm) (c:=0.001)
    (by push_cast;linarith [show (65536:ℝ) ≤ n by exact_mod_cast h])
  have lp := base_log h
  have g : 3.33 ≤ √(log (n:ℝ)) := by
    nlinarith only [lp,sqrt_nonneg (log (n:ℝ)),sq_sqrt (show 0 ≤ log (n:ℝ) by linarith)]
  have e : √(log (↑(n+grant n:ℕ):ℝ)) ≤ √(log (n:ℝ))+0.001 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by linarith [base_log hm]),add_sq,sq_sqrt (by linarith)]
    linarith
  have u := Ten.deficit_le hm
  rw [Nat.cast_add] at e u
  unfold Ten.principal;push_cast
  linarith only [u,e]

lemma frame_estimate (h : 65536 ≤ n) :
    (Ten.frameSize (n+grant n):ℝ) ≤ n+4.58*√(log (n:ℝ))+
      0.881*(log (n:ℝ)+log (log (n:ℝ)))+39.49+grant n := by
  have ug : (grant n:ℝ) ≤ 6 := by exact_mod_cast grant_le n
  have s := principal_estimate h
  have t : n ≤ Ten.principal (n+grant n) := by unfold Ten.principal;omega
  have i : (Ten.principal (n+grant n):ℝ) ≤ 1.01*n := by
    linarith only [s,ug,root_bound (base_log h),x5800 h,base_log h]
  have b := near_both h t i
  have f := lift_cost (h.trans t)
  unfold Ten.frameSize;rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [f,b,s]

theorem effective_order (h : 65536 ≤ n) :
    (order n:ℝ) ≤ n+2.643*(log (n:ℝ)+log (log (n:ℝ)))+4.58*√(log (n:ℝ))+44.5+grant n := by
  have ug : (grant n:ℝ) ≤ 6 := by exact_mod_cast grant_le n
  have s := frame_estimate h
  have t : n ≤ Ten.frameSize (n+grant n) := by unfold Ten.frameSize Ten.principal;omega
  have i : (Ten.frameSize (n+grant n):ℝ) ≤ 1.01*n := by
    linarith only [s,ug,root_bound (base_log h),x5800 h,base_log h,nested (base_log h)]
  have b := near_both h t i
  have f := pair_cost (h.trans t)
  unfold order;rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [f,b,s]

theorem log_cost (h : 65536 ≤ n) : order n ≤ n+added 9.16 n := by
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_add]
  have ug : (grant n:ℝ) ≤ 6 := by exact_mod_cast grant_le n
  have b : 9.16*log (n:ℝ) ≤ added 9.16 n := Nat.le_ceil _
  linarith only [ug,effective_order h,root_bound (base_log h),base_log h,nested (base_log h),b]

theorem threshold (h : 65536 ≤ n) : Covers n (n+added 9.16 n) :=
  (effective h).pad (log_cost h)

end
end BD.Optim.Lift
