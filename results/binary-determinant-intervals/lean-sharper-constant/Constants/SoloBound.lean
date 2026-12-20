import Constants.SoloRate

/-! The leading binary cost and one sublogarithmic scalar. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k : ℕ} {x y : ℝ}
variable {H : ℕ}

def soloProfile (x : ℝ) :=
  (x+log x)/log 2 + 9.06*√x + 118 + 2*(x+2.21)/rate x

theorem solo_cost (h : 8192 ≤ log (n:ℝ)) :
    (soloOrder n (soloBlock (log (n:ℝ))):ℝ) ≤ n+soloProfile (log (n:ℝ)) := by
  let k := soloBlock (log (n:ℝ))
  have p := big_order h
  have pr := principal_estimate p
  have u : n ≤ soloSize n k := by unfold soloSize principal;omega
  have sz : (soloSize n k:ℝ) ≤ n+5.65*√(log (n:ℝ))+108.01+k := by
    unfold soloSize
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat];linarith
  have a : (k:ℝ) ≤ 2*log (n:ℝ) := (solo_bounds h).2.1
  have b : (k:ℝ) ≤ 2*(log (n:ℝ)+2.21)/rate (log (n:ℝ))+1 := (solo_bounds h).2.2
  have q : (soloSize n k:ℝ) ≤ 1.01*n := by
    linarith only [a,sz,root_bound (base_log p),h,x5800 p]
  change ((soloOrder n k):ℝ) ≤ _
  unfold soloOrder soloProfile
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [sz,b,pair_grid_cap h u q]

theorem explicit_solo (h : 8192 ≤ log (n:ℝ)) :
    Covers n (n+⌈soloProfile (log (n:ℝ))⌉₊) := by
  apply (via_one (big_order h) (tiny_entry h)).pad
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_add]
  exact (solo_cost h).trans (add_le_add le_rfl (Nat.le_ceil _))

lemma solo_ratio_param {Q a : ℝ} (h : 8192 ≤ x) (q : 1 ≤ Q) (scale : Q^2 ≤ x)
    (a0 : 0 < a) (al : a ≤ rate x) :
    soloProfile x ≤ x*((1/log 2) + (11/Q+118/Q^2) + 2*(1+2.21/Q^2)/a) := by
  have p : 0 < x := by linarith
  have qp : 0 < Q := by linarith
  have hp := sq_sqrt p.le
  have l : Q ≤ √x := le_of_sq_le_sq (by rwa [hp]) (sqrt_nonneg _)
  have k : √x ≤ x/Q := by
    rw [le_div_iff₀ qp];nlinarith only [hp,mul_le_mul_of_nonneg_left l (sqrt_nonneg x)]
  have g : 0 < log 2 := by linarith [log_two_gt_d9]
  have z : log x/log 2 ≤ 1.94*√x := by
    rw [div_le_iff₀ g];nlinarith only [root_log p,sqrt_nonneg x,
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (sqrt_nonneg x)]
  have eq : 1 ≤ x/Q^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have e : 2*(x+2.21)/rate x ≤ x*(2*(1+2.21/Q^2)/a) := by
    rw [←mul_div_assoc]
    apply (div_le_div_of_nonneg_left (by positivity) a0 al).trans
    apply div_le_div_of_nonneg_right _ a0.le
    simp only [div_eq_mul_inv] at eq ⊢
    linarith only [eq]
  unfold soloProfile;rw [add_div]
  simp only [div_eq_mul_inv] at e k z eq ⊢
  linarith only [k,z,eq,e]


lemma ratio_root (h : 8192 ≤ x) : log x ≤ 0.102*√x := by
  have p : 0 < x := by linarith
  have t := log_le_sub_one_of_pos (by positivity : 0 < √x/2^6)
  rw [log_div (by positivity) (by norm_num),log_pow,log_sqrt p.le] at t
  push_cast at t
  have lo : 90 ≤ √x := by nlinarith only [h,sq_sqrt p.le,sqrt_nonneg x]
  linarith only [t,lo,log_two_lt_d9]

lemma solo_limit (h : 8192 ≤ x) :
    soloProfile x ≤ x*(1/log 2 + 8/log x) := by
  have l := (light_log h).1
  have p : 0 < log x := by linarith
  have xp : 0 < x := by linarith
  have w : (√x)^2 ≤ x := (sq_sqrt xp.le).le
  have q : 1 ≤ √x := one_le_sqrt.mpr (by linarith)
  apply (solo_ratio_param h q w (a:=0.30*log x) (by positivity) (rate_bounds h).1).trans
  apply mul_le_mul_of_nonneg_left _ xp.le
  have u : 90 ≤ √x := by nlinarith only [sq_sqrt xp.le,h,sqrt_nonneg x]
  have e : 11/√x+118/(√x)^2 ≤ 1.3/log x := by
    apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1.3) p (ratio_root h))
    have r : 0 < √x := by linarith
    field_simp;linarith
  have f : 2*(1+2.21/(√x)^2)/(0.30 * log x) ≤ 6.7/log x := by
    rw [sq_sqrt xp.le]
    field_simp;linarith
  rw [show (8:ℝ)/log x=1.3/log x+6.7/log x by ring];linarith only [e,f]

theorem solo_shift {ε : ℝ} (p : 0 < ε) (h : 8192 ≤ log (n:ℝ))
    (q : 8/ε ≤ log (log (n:ℝ))) :
    Covers n (n+added (1/log 2+ε) n) := by
  apply (explicit_solo h).pad
  apply Nat.add_le_add_left
  apply Nat.ceil_mono
  apply (solo_limit h).trans
  rw [mul_comm (1/log 2+ε)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((div_le_iff₀ (by linarith [(light_log h).1] : 0 < log (log (n:ℝ)))).mpr
      (by rw [mul_comm];exact (div_le_iff₀ p).mp q))) (by linarith)

end
end BD.Optim.Fast
