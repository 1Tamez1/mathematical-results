import Constants.Hoeffding

/-! Simultaneous two-sided discrepancy by independent rounding.
The number of constraints need not equal the number of variables. -/
namespace BD.Optim.Discrepancy
open Real Matrix Module Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]

def law (α : X → ℝ) := Flex.product (fun i => lottery (α i))
def error (α x : X → ℝ) (w : X → Bool) := ∑ i, err (α i) (w i)*x i

lemma sum_mgf (α x : X → ℝ) (t : ℝ) :
    (law α).E (fun w => exp (error α x w*t)) ≤ exp ((∑ i, x i ^ 2)*t^2/8) := by
  let f (i : X) (b : Bool) := (lottery (α i)).mass b * exp (err (α i) b*(x i*t))
  have eq : (law α).E (fun w => exp (error α x w*t)) =
      ∏ i, (lottery (α i)).E (fun b => exp (err (α i) b*(x i*t))) := by
    change _ = ∏ i, ∑ b, f i b
    rw [Fintype.prod_sum,Law.E]
    apply sum_congr rfl
    intro w _
    unfold f
    rw [prod_mul_distrib,←Real.exp_sum]
    change (∏ i, (lottery (α i)).mass (w i)) * exp _ = _
    congr 2
    rw [error,sum_mul]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [eq]
  apply (prod_le_prod (fun i _ => sum_nonneg (fun b _ =>
      mul_nonneg ((lottery (α i)).nn b) (exp_pos _).le))
    (fun i _ => integer_mgf (α i) (x i*t))).trans
  rw [←Real.exp_sum,sum_mul,Finset.sum_div]
  exact le_of_eq (by simp only [mul_pow])

lemma tail {S H : ℝ} (p : 0 < S) (u : 0 < H) (α x : X → ℝ)
    (bound : ∑ i, x i ^ 2 ≤ S) :
    (law α).prob (fun w => H ≤ error α x w) ≤ exp (-(2*H^2/S)) := by
  let t := 4*H / S
  have pos : 0 < t := by unfold t;positivity
  have k : exp (H*t)*(law α).prob (fun w => H ≤ error α x w) ≤
      (law α).E (fun w => exp (error α x w*t)) := by
    rw [Law.prob,←Law.factor]
    apply Law.mono
    intro w
    by_cases h : H ≤ error α x w
    · rw [flag_of _ h,mul_one]
      exact exp_monotone (mul_le_mul_of_nonneg_right h pos.le)
    rw [flag_not _ h,mul_zero]
    exact (exp_pos _).le
  apply le_of_mul_le_mul_left _ (exp_pos (H*t))
  apply (k.trans (sum_mgf α x t)).trans
  rw [←exp_add,exp_le_exp]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bound (sq_nonneg t))
    (by norm_num : (0:ℝ) ≤ 8)).trans
  unfold t;exact le_of_eq (by field_simp;ring)

lemma two_tails {S H : ℝ} (p : 0 < S) (u : 0 < H) (α x : X → ℝ)
    (bound : ∑ i, x i ^ 2 ≤ S) :
    (law α).prob (fun w => H ≤ |error α x w|) ≤ 2*exp (-(2*H^2/S)) := by
  let P (x : X → ℝ) (w : X → Bool) := H ≤ error α x w
  have e (w) : error α (-x) w = -error α x w := by simp [error, sum_neg_distrib]
  apply le_trans ((law α).prob_mono (Q:=fun w => P x w ∨ P (-x) w) ?_)
  · rw [two_mul]
    exact ((law α).or_le _ _).trans (add_le_add (tail p u α x bound)
      (tail p u α (-x) (by simpa)))
  intro w h
  unfold P;rw [e]
  rw [le_abs] at h;exact h

theorem simultaneous [Nonempty J] {S H : ℝ} (p : 0 < S) (u : 0 < H)
    (α : X → ℝ) (x : J → X → ℝ) (sq : ∀ j, ∑ i, x j i ^ 2 ≤ S)
    (cost : S*log (2*Fintype.card J:ℝ) < 2*H^2) :
    ∃ w, ∀ j, |error α (x j) w| < H := by
  let P (j : J) (w) := H ≤ |error α (x j) w|
  have t := (law α).index (g:=P) (a:=2*exp (-(2*H^2/S))) (fun j => two_tails p u α _ (sq j))
  have small : (Fintype.card J:ℝ)*(2*exp (-(2*H^2/S))) < 1 := by
    rw [←mul_assoc,mul_comm (Fintype.card J:ℝ),
      ←log_lt_log_iff (by positivity) (by norm_num),log_one,
      log_mul (by positivity) (exp_pos _).ne',log_exp]
    have r : log (2*Fintype.card J:ℝ) < 2*H^2/S := (lt_div_iff₀' p).mpr cost
    linarith
  by_contra! h
  have g : (law α).prob (fun w => ∃ j, P j w) = 1 := by
    have eq : (fun w => flag (∃ j, P j w)) = fun _ => (1:ℝ) := funext fun w => flag_of _ (h w)
    rw [Law.prob,eq,Law.const]
  rw [g] at t;exact small.not_ge t

end
end BD.Optim.Discrepancy
