import Constants.Balance

/-! A central event with probability of order one over the square root
of the number of bits, without a local limit approximation. -/
namespace BD.Optim.Discrepancy
open Real Matrix Module Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] {m H R : ℕ}

def center (α : X → ℝ) (w : X → Bool) := |deviation α w| ≤ 1

def moment (α : X → ℝ) := (law α).E fun w => |deviation α w|

lemma centered_second (α : X → ℝ) :
    (law α).E (fun w => deviation α w ^2) = var α := by
  simp only [sq,summation α (fun t => t),swap_effect,add_sub_cancel_left,Law.const,mul_one,var]

lemma centered_first (α : X → ℝ) : moment α ≤ 2*var α*(law α).prob (center α) := by
  let f (t : ℝ) := if t<0 then (-1:ℝ) else 1
  have cmp (t : ℝ) : f (t+1) - f t ≤ 2 * flag (|t| ≤ 1) ∧
      f (t+1) - f t ≤ 2 * flag (|t+1| ≤ 1) := by
    unfold f flag
    simp only [abs_le]
    split_ifs <;> constructor <;> grind
  have e (x : ℝ) : x*f x = |x| := by
    unfold f;split
    · rw [abs_of_neg (by assumption)];ring
    rw [abs_of_nonneg (by linarith)];ring
  have u := summation_le α f (fun t => 2 * flag (|t| ≤ 1)) cmp
  simp only [e,Law.factor] at u
  unfold moment center Law.prob
  linarith only [u]

lemma cubic_jump (t : ℝ) :
    (t+1)*|t+1| - t*|t| ≤ 2*|t|+1 ∧ (t+1)*|t+1| - t*|t| ≤ 2*|t+1|+1 := by
  have u : abs (|t+1|-|t|) ≤ 1 := by
    simpa using abs_abs_sub_abs_le (t+1) t
  have a : t*(|t+1|-|t|) ≤ |t| := (le_abs_self (t*(|t+1|-|t|))).trans (by
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg t) u)
  have b : (t+1)*(|t+1|-|t|) ≤ |t+1| := (le_abs_self ((t+1)*(|t+1|-|t|))).trans (by
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg (t+1)) u)
  constructor <;> linarith [(abs_le.mp u).1,(abs_le.mp u).2]

lemma centered_third (α : X → ℝ) :
    (law α).E (fun w => deviation α w * (deviation α w * |deviation α w|)) ≤
      var α * (2*moment α+1) := by
  have h := summation_le α (fun t => t*|t|) (fun t => 2*|t|+1) cubic_jump
  rw [Law.add,Law.factor,Law.const] at h;exact h

lemma center_lb (α : X → ℝ) (R : ℝ) :
    (2*R-1)*var α ≤ (R^2+2*var α)*moment α := by
  have bound (t : ℝ) : 2*R*t^2 ≤ R^2*|t| + t*(t*|t|) := by
    have e := mul_nonneg (abs_nonneg t) (sq_nonneg (R-|t|))
    rw [sub_sq,sq_abs] at e
    have q : R*|t|^2=R*t^2 := by rw [sq_abs]
    linarith only [e,q]
  have v := (law α).mono (fun w => bound (deviation α w))
  rw [Law.factor,centered_second,Law.add,Law.factor] at v
  unfold moment
  have p := centered_third α;unfold moment at p
  linarith only [v,p]

def Density (m R B : ℕ) := 0 < R ∧ 0 < B ∧ 2*R^2+m+B ≤ 2*R*B

lemma central {B : ℕ} (size : Fintype.card X ≤ m) (cost : Density m R B) (α : X → ℝ) :
    1 ≤ (B:ℝ)*(law α).prob (center α) := by
  obtain ⟨r,b,h⟩ := cost
  have hh : 2*(R:ℝ)^2 + m + B ≤ 2*R*(B:ℝ) := by exact_mod_cast h
  have p := (law α).prob_nonneg (center α)
  rcases le_or_gt (var α) 0 with z|z
  · have e : 1 ≤ moment α + (law α).prob (center α) := by
      unfold moment Law.prob
      rw [←Law.add,←(law α).const 1]
      apply Law.mono;intro w
      by_cases hw : center α w
      · rw [flag_of _ hw];linarith [abs_nonneg (deviation α w)]
      rw [flag_not _ hw,add_zero]
      exact le_of_not_ge hw
    have u := (centered_first α).trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) z) p)
    exact (show 1 ≤ (law α).prob (center α) by linarith).trans (le_mul_of_one_le_left p (by exact_mod_cast b))
  have k := (center_lb α R).trans (mul_le_mul_of_nonneg_left (centered_first α) (by positivity))
  have p' : 0 < 2*(R:ℝ)-1 := by linarith [show (1:ℝ) ≤ R by exact_mod_cast r]
  apply le_of_mul_le_mul_left _ (mul_pos p' z)
  have l : 2*(R:ℝ)^2 + 4*var α ≤ (2*R-1)*(B:ℝ) := by linarith [var_upper α size]
  linarith only [k,mul_le_mul_of_nonneg_right l (mul_nonneg z.le p)]

end
end BD.Optim.Discrepancy
