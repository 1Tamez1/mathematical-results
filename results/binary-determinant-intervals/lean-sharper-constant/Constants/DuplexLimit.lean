import Constants.ScalePrice
import Constants.SoloBound

/-! The leading cost is the pair of row banks. The next term is a
single scale whose logarithm is half the input logarithm. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}
open Fast
variable {x : ℝ}

def profile (x : ℝ) :=
  (x+log x)/log 2 + 7.99*√x + 8.9*log x + 99 + (x+0.2)/rate x

theorem order_cost (h : 8192 ≤ log (n:ℝ)) :
    (order n (size (log (n:ℝ))):ℝ) ≤ n+profile (log (n:ℝ)) := by
  let k := size (log (n:ℝ))
  have p := big_order h
  have pr := Drive.principal_estimate p
  have u : n ≤ frame n k := by unfold frame Drive.principal;omega
  have sz : (frame n k:ℝ) ≤ n+4.58*√(log (n:ℝ))+89+k := by
    unfold frame
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat];linarith
  have a : (k:ℝ) ≤ 2*log (n:ℝ) := (size_bounds h).1
  have b : (k:ℝ) ≤ (log (n:ℝ)+0.2)/rate (log (n:ℝ))+8.9*log (log (n:ℝ))+2 :=
    (size_bounds h).2
  have q : (frame n k:ℝ) ≤ 1.01*n := by
    linarith only [a,sz,root_bound (base_log p),h,x5800 p]
  change ((order n k):ℝ) ≤ _
  unfold order profile
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [sz,b,pair_grid_cap h u q]

theorem explicit (h : 8192 ≤ log (n:ℝ)) :
    Covers n (n+⌈profile (log (n:ℝ))⌉₊) := by
  apply (effective (order_large h) (scalar h)).pad
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_add]
  exact (order_cost h).trans (add_le_add le_rfl (Nat.le_ceil _))

lemma ratio_param {Q a : ℝ} (h : 8192 ≤ x) (q : 1 ≤ Q) (scale : Q^2 ≤ x)
    (a0 : 0 < a) (al : a ≤ rate x) :
    profile x ≤ x*((1/log 2) + (9.05/Q+99/Q^2) + (1+0.2/Q^2)/a) := by
  have p : 0 < x := by linarith
  have qp : 0 < Q := by linarith
  have hp := sq_sqrt p.le
  have l : Q ≤ √x := le_of_sq_le_sq (by rwa [hp]) (sqrt_nonneg _)
  have k : √x ≤ x/Q := by
    rw [le_div_iff₀ qp];nlinarith only [hp,mul_le_mul_of_nonneg_left l (sqrt_nonneg x)]
  have g : 0 < log 2 := by linarith [log_two_gt_d9]
  have z : log x/log 2 ≤ 0.148*√x := by
    rw [div_le_iff₀ g];nlinarith only [ratio_root h,sqrt_nonneg x,
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (sqrt_nonneg x)]
  have eq : 1 ≤ x/Q^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have e : (x+0.2)/rate x ≤ x*((1+0.2/Q^2)/a) := by
    rw [←mul_div_assoc]
    apply (div_le_div_of_nonneg_left (by positivity) a0 al).trans
    apply div_le_div_of_nonneg_right _ a0.le
    simp only [div_eq_mul_inv] at eq ⊢
    linarith only [eq]
  unfold profile;rw [add_div]
  simp only [div_eq_mul_inv] at e k z eq ⊢
  linarith only [k,z,eq,e,ratio_root h,sqrt_nonneg x]


lemma ratio_limit (h : 8192 ≤ x) :
    profile x ≤ x*(1/log 2 + 2.71/log x) := by
  have l := (light_log h).1
  have p : 0 < log x := by linarith
  have xp : 0 < x := by linarith
  have w : (√x)^2 ≤ x := (sq_sqrt xp.le).le
  have q : 1 ≤ √x := one_le_sqrt.mpr (by linarith)
  apply (ratio_param h q w (a:=0.6*log x) (by positivity) (rate_le h).1).trans
  apply mul_le_mul_of_nonneg_left _ xp.le
  have u : 90 ≤ √x := by nlinarith only [sq_sqrt xp.le,h,sqrt_nonneg x]
  have e : 9.05/√x+99/(√x)^2 ≤ 1.04/log x := by
    apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1.04) p (ratio_root h))
    have r : 0 < √x := by linarith
    field_simp;linarith
  have f : (1+0.2/(√x)^2)/(0.6 * log x) ≤ 1.67/log x := by
    rw [sq_sqrt xp.le]
    field_simp;linarith
  rw [show (2.71:ℝ)/log x=1.04/log x+1.67/log x by ring];linarith only [e,f]

theorem shift {ε : ℝ} (p : 0 < ε) (h : 8192 ≤ log (n:ℝ))
    (q : 2.71/ε ≤ log (log (n:ℝ))) :
    Covers n (n+added (1/log 2+ε) n) := by
  apply (explicit h).pad
  apply Nat.add_le_add_left
  apply Nat.ceil_mono
  apply (ratio_limit h).trans
  rw [mul_comm (1/log 2+ε)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((div_le_iff₀ (by linarith [(light_log h).1] : 0 < log (log (n:ℝ)))).mpr
      (by rw [mul_comm];exact (div_le_iff₀ p).mp q))) (by linarith)

end
end BD.Optim.Duplex
