import Constants.TaperCost
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A logarithmic numerator in the rates considerably lowers the
cumulative determinant cost. Three antiderivatives suffice. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {c r x y : ℝ} {w k n t : ℕ}

def amount (c r x : ℝ) := c + log x - log r
def falling (c r x : ℝ) := amount c r x / x

lemma amount_ge (p : 0 < r) (l : r ≤ x) : c ≤ amount c r x :=
  by unfold amount; linarith only [log_le_log p l]

lemma decreases (hc : 1 ≤ c) (p : 0 < r) (l : r ≤ x) (le : x ≤ y) :
    falling c r y ≤ falling c r x := by
  have xp := p.trans_le l
  have yp := xp.trans_le le
  have u := log_le_sub_one_of_pos (div_pos yp xp)
  rw [log_div yp.ne' xp.ne'] at u
  have e := (le_div_iff₀ xp).mp (le_sub_iff_add_le.mp u)
  have f := mul_nonneg (sub_nonneg.mpr (hc.trans (amount_ge (c:=c) p l))) (sub_nonneg.mpr le)
  rw [falling,falling,div_le_div_iff₀ yp xp]
  unfold amount at *
  linarith only [e,f]

def potentialOne (c r x : ℝ) := amount c r x ^ 2 / 2
def quad (z : ℝ) := z^2 + 2*z + 2
def cubic (z : ℝ) := z^3/2 + 3*z^2/4 + 3*z/4 + 3/8
def potentialTwo (c r x : ℝ) := -quad (amount c r x) / x
def potentialThree (c r x : ℝ) := -cubic (amount c r x) / x^2

lemma amount_deriv (p : 0 < x) : HasDerivAt (amount c r) (1/x) x := by
  simpa only [amount,one_div] using ((Real.hasDerivAt_log p.ne').const_add c).sub_const (log r)

lemma deriv_one (p : 0 < x) :
    HasDerivAt (potentialOne c r) (falling c r x ^ 1) x := by
  convert ((amount_deriv (c:=c) (r:=r) p).pow 2).div_const 2 using 1
  unfold falling;norm_num;ring

lemma deriv_two (p : 0 < x) :
    HasDerivAt (potentialTwo c r) (falling c r x ^ 2) x := by
  have a := amount_deriv (c:=c) (r:=r) p
  have b := (((a.pow 2).add (a.const_mul 2)).add_const 2).neg
  convert b.div (hasDerivAt_id' x) p.ne' using 1
  unfold falling;norm_num;field_simp;ring

lemma deriv_three (p : 0 < x) :
    HasDerivAt (potentialThree c r) (falling c r x ^ 3) x := by
  have a := amount_deriv (c:=c) (r:=r) p
  have b := (((((a.pow 3).div_const 2).add (((a.pow 2).const_mul 3).div_const 4)).add
    ((a.const_mul 3).div_const 4)).add_const (3/8)).neg
  convert b.div ((hasDerivAt_id' x).pow 2) (by change x^2 ≠ 0;positivity) using 1
  unfold falling;norm_num;field_simp;ring

lemma falling_sum (h : t+1 ≤ n) (hc : 1 ≤ c) {U : ℝ → ℝ}
    (hu : ∀ x : ℝ, 0 < x → HasDerivAt U (falling c ↑(t+1:ℕ) x ^ k) x) :
    ∑ i ∈ range n, falling c ↑(t+1:ℕ) ↑(max (t+1) (i+1)) ^ k ≤
      (↑(t+1:ℕ):ℝ)*(c/↑(t+1:ℕ))^k+U n-U ↑(t+1:ℕ) := by
  induction n,h using Nat.le_induction with
  | base =>
    have e : ∑ i ∈ range (t+1), falling c ↑(t+1:ℕ) ↑(max (t+1) (i+1)) ^ k =
        ∑ _i ∈ range (t+1), (c/↑(t+1:ℕ):ℝ)^k := by
      apply sum_congr rfl
      intro i hi
      rw [max_eq_left (show i+1 ≤ t+1 from mem_range.mp hi),falling,amount,
        add_sub_cancel_right]
    rw [e,sum_const,nsmul_eq_mul,card_range,add_sub_cancel_right]
  | succ n h ih =>
    let r : ℝ := ↑(t+1:ℕ)
    have a : r ≤ n := by unfold r;exact_mod_cast h
    have rp : 0 < r := by unfold r;positivity
    have p := rp.trans_le a
    obtain ⟨y,hy,eq⟩ := exists_hasDerivAt_eq_slope U (fun x => falling c r x ^ k)
      (by linarith : (n:ℝ) < n+1)
      (fun x hx => (hu x (p.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hu x (p.trans hx.1))
    have cl := a.trans hy.1.le
    have nn := hc.trans (amount_ge (c:=c) rp (a.trans (by linarith : (n:ℝ) ≤ n+1)))
    have pn : 0 ≤ falling c r (n+1) := div_nonneg (by linarith) (by positivity)
    have cmp := pow_le_pow_left₀ pn (decreases hc rp cl hy.2.le) k
    rw [add_sub_cancel_left,div_one] at eq
    rw [eq] at cmp
    rw [sum_range_succ,max_eq_right (by omega : t+1 ≤ n+1)]
    rw [Nat.cast_succ (n:=n)]
    linarith only [ih,cmp]

end
end BD.Optim.Flex
