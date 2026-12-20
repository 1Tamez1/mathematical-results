import Constants.TenCore

/-! The computable and continuous forms of the improved large-order bound. -/
namespace BD.Optim.Ten
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m : ℕ}

def frameSize (m : ℕ) := principal m + 1 + least (liftHeight (principal m))
def order (n : ℕ) := frameSize (n+27) + 2 + 2*least (pairHeight (frameSize (n+27)))

theorem effective (h : 65536 ≤ n) : Covers n (order n) := by
  obtain ⟨X,f,d,A,a,sz,det⟩ := core (by omega) (retain27 h)
  have p : 0 < principal (n+27) := by unfold principal;omega
  have u := one_column sz a.binary a.nz a.defic det (Fast.small_cost p) (least_ok _)
  exact u.shared (Fast.pair_charge (by omega)) (least_ok _)
lemma principal_estimate (h : 65536 ≤ n) :
    (principal (n+27):ℝ) ≤ n+4.58*√(log (n:ℝ))+63.01 := by
  have hm : 65536 ≤ n+27 := by omega
  have a := near_log (npos h) (npos hm) (c:=0.001)
    (by push_cast;linarith [show (65536:ℝ) ≤ n by exact_mod_cast h])
  have lp := base_log h
  have g : 3.33 ≤ √(log (n:ℝ)) := by
    nlinarith only [lp,sqrt_nonneg (log (n:ℝ)),sq_sqrt (show 0 ≤ log (n:ℝ) by linarith)]
  have e : √(log (↑(n+27:ℕ):ℝ)) ≤ √(log (n:ℝ))+0.001 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by linarith [base_log hm]),add_sq,sq_sqrt (by linarith)]
    linarith
  have u := deficit_le hm
  rw [Nat.cast_add,Nat.cast_ofNat] at e u
  unfold principal;push_cast
  linarith only [u,e]

lemma frame_estimate (h : 65536 ≤ n) :
    (frameSize (n+27):ℝ) ≤ n+4.58*√(log (n:ℝ))+
      0.881*(log (n:ℝ)+log (log (n:ℝ)))+66.49 := by
  have s := principal_estimate h
  have t : n ≤ principal (n+27) := by unfold principal;omega
  have i : (principal (n+27):ℝ) ≤ 1.01*n := by
    linarith only [s,root_bound (base_log h),x5800 h,base_log h]
  have b := near_both h t i
  have f := lift_cost (h.trans t)
  unfold frameSize;rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [f,b,s]

theorem effective_order (h : 65536 ≤ n) :
    (order n:ℝ) ≤ n+2.643*(log (n:ℝ)+log (log (n:ℝ)))+4.58*√(log (n:ℝ))+71.5 := by
  have s := frame_estimate h
  have t : n ≤ frameSize (n+27) := by unfold frameSize principal;omega
  have i : (frameSize (n+27):ℝ) ≤ 1.01*n := by
    linarith only [s,root_bound (base_log h),x5800 h,base_log h,nested (base_log h)]
  have b := near_both h t i
  have f := pair_cost (h.trans t)
  unfold order;rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [f,b,s]

theorem log_cost (h : 65536 ≤ n) : order n ≤ n+added 11.05 n := by
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_add]
  have b : 11.05*log (n:ℝ) ≤ added 11.05 n := Nat.le_ceil _
  linarith only [effective_order h,root_bound (base_log h),base_log h,nested (base_log h),b]

theorem threshold (h : 65536 ≤ n) : Covers n (n+added 11.05 n) :=
  (effective h).pad (log_cost h)

end
end BD.Optim.Ten
