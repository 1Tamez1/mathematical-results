import Constants.DriveOrder

/-! A logarithmic envelope without preliminary growth orders. -/
namespace BD.Optim.Drive
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

lemma principal_estimate (h : 65536 ≤ n) :
    (principal n:ℝ) ≤ n+4.58*√(log (n:ℝ))+29 := by
  unfold principal;push_cast;linarith only [Ten.deficit_le h]

lemma frame_estimate (h : 65536 ≤ n) :
    (frameSize n:ℝ) ≤ n+4.58*√(log (n:ℝ))+
      0.881*(log (n:ℝ)+log (log (n:ℝ)))+32.49 := by
  have s := principal_estimate h
  have t : n ≤ principal n := by unfold principal;omega
  have i : (principal n:ℝ) ≤ 1.01*n := by
    linarith only [s,root_bound (base_log h),x5800 h,base_log h]
  have b := near_both h t i
  have f := lift_cost (h.trans t)
  unfold frameSize;rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [f,b,s]

theorem effective_order (h : 65536 ≤ n) :
    (order n:ℝ) ≤ n+2.643*(log (n:ℝ)+log (log (n:ℝ)))+4.58*√(log (n:ℝ))+37.5 := by
  have s := frame_estimate h
  have t : n ≤ frameSize n := by unfold frameSize principal;omega
  have i : (frameSize n:ℝ) ≤ 1.01*n := by
    linarith only [s,root_bound (base_log h),x5800 h,base_log h,nested (base_log h)]
  have b := near_both h t i
  have f := pair_cost (h.trans t)
  unfold order;rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [f,b,s]


theorem large_shift (a : 1200001 ≤ n) : Covers n (n+added 7.304 n) := by
  have hn : 65536 ≤ n := by omega
  have l : 13.97 ≤ log (n:ℝ) := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ)<1200001)
      (by exact_mod_cast a : (1200001:ℝ) ≤ n))
    apply le_trans _ (Flex.low8_ok 162 (by decide : 0 < 1200001))
    norm_num [Flex.low8,Flex.lowlog]
  apply (effective (by omega : 420000 ≤ n)).pad
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_add]
  have b : 7.304*log (n:ℝ) ≤ added 7.304 n := Nat.le_ceil _
  linarith only [effective_order hn,root_bound (base_log hn),l,nested (base_log hn),b]

end
end BD.Optim.Drive
