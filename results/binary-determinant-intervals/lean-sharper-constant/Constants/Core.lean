import Constants.FrameCode

/-! A binary, determinant-retaining square of defect at most one.
The starting order is a free parameter. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

def principal (m : ℕ) := m + deficit m + 41

lemma principal_bound (hm : 8192 ≤ m) : 20*principal m ≤ 21*m := by
  have := (deficit_bounds hm).2
  unfold principal;omega

def Core (n m : ℕ) :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (A : Matrix X X ℤ),
    Tame A m 1 ∧ Fintype.card X ≤ principal m ∧ (M n:ℤ) ≤ |A.det|

def Retains (n m : ℕ) := (2:ℕ)^(deficit m)*m^42*M n ≤ M m

theorem core (hm : 8192 ≤ m) (ret : Retains n m) : Core n m := by
  obtain ⟨A,b,nz,df,dm,r,l⟩ := joint hm
  have inv : Aᵀ.det ≠ 0 := by rw [det_transpose];exact nz
  have s : Tame A m (deficit m) :=
    ⟨by simp,b,nz,⟨initial_distance b nz r,initial_distance (fun i j => b j i) inv l⟩,df⟩
  obtain ⟨Y,fi,de,B,h,c,sz⟩ := reduce hm s (Fintype.card_fin _)
  refine ⟨Y,fi,de,B,h,c,?_⟩
  have t : (2:ℤ)^(deficit m)*(m:ℤ)^42*(M n:ℤ) ≤ (M m:ℤ) := by
    unfold Retains at ret; exact_mod_cast ret
  have eq : 2*(m:ℤ)^42*(2^(deficit m-1)*|B.det|) =
      (2:ℤ)^deficit m*(m:ℤ)^42*|B.det| := by
    rw [show (2:ℤ)^deficit m = 2*2^(deficit m-1) by
      conv_lhs => rw [←Nat.sub_add_cancel (show 1 ≤ deficit m by have := (deficit_bounds hm).1;omega)]
      rw [pow_succ']]
    ring
  have u := t.trans (dm.trans (mul_le_mul_of_nonneg_left sz (by positivity)))
  rw [eq] at u
  have mp : 0 < (m:ℤ) := by omega
  exact le_of_mul_le_mul_left u (by positivity)

lemma deficit_logs (hm : 8192 ≤ m) :
    (deficit m:ℝ)*log 2 ≤ 2*log (m:ℝ) + 8.33 := by
  have lp := ln9 hm
  have y : 3*√(m:ℝ).log ≤ (m:ℝ).log := by
    nlinarith only [sq_sqrt (show 0 ≤ log (m:ℝ) by linarith),lp,sqrt_nonneg (m:ℝ).log]
  have z : (deficit m:ℝ) ≤ 8.25*√(m:ℝ).log + 12 := by
    unfold deficit; push_cast
    linarith only [(dial_estimates hm).2.1]
  linarith only [lp,y,z,mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (deficit m))]

lemma retain_param {r : ℕ} (hm : 8192 ≤ n+r)
    (pay : (deficit (n+r):ℝ)*log 2 + 42*log (↑(n+r:ℕ):ℝ) ≤
      r*(log (n+1:ℝ)/2 - 1.28)) : Retains n (n+r) := by
  have e : (0:ℝ)<↑(n+r:ℕ) := npos hm
  have t : (2:ℝ)^deficit (n+r)*(↑(n+r:ℕ):ℝ)^42*(M n:ℝ) ≤ M (n+r) := by
    apply growth_budget (by positivity)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    rw [show ((42:ℕ):ℝ) = 42 by norm_num]
    exact pay
  unfold Retains; exact_mod_cast t

theorem retain126 (hn : 8066 ≤ n) : Retains n (n+126) := by
  have hm : 8192 ≤ n+126 := by omega
  have r : log (↑(n+126:ℕ):ℝ) - log (n+1:ℝ) ≤ 0.016 := by
    rw [←log_div (npos hm).ne' (by positivity)]
    apply (log_le_sub_one_of_pos (by positivity)).trans
    have h : (8066:ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
    push_cast;linarith
  apply retain_param hm
  rw [show ((126:ℕ):ℝ) = 126 by norm_num]
  linarith only [r,ln9 hm,deficit_logs hm]

theorem finite_at {T L R H : ℕ} (hm : 8192 ≤ m) (ret : Retains n m)
    (ht : 8*(principal m+2) ≤ T) (bank : Codec T L)
    (round : Roundable (principal m+24+L) H) (endbank : Codec H R) :
    Covers n (principal m+24+L+1+2*R) := by
  obtain ⟨Y,fi,de,A,h,sz,det⟩ := core hm ret
  have hi := principal_bound hm
  have frame := finite_frame hm h (by omega) det (by omega) bank
  exact (frame.pad (by omega : Fintype.card Y+24+L ≤ principal m+24+L)).interval round endbank

end
end BD.Optim
