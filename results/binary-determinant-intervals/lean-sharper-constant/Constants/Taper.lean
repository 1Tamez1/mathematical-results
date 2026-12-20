import Constants.PivotTail

/-! Scale the individual flip rates inversely with the guaranteed
prefix codimension. The resulting determinant bill is harmonic. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n t : ℕ} {a b k : ℝ}

lemma harmonic_tail (h : t+1 ≤ n) :
    ∑ i ∈ range n, (1:ℝ)/↑(max (t+1) (i+1)) ≤ 1 + log (n:ℝ) - log (↑(t+1:ℕ):ℝ) := by
  induction n, h using Nat.le_induction with
  | base =>
    have e : ∑ i ∈ range (t+1), (1:ℝ)/↑(max (t+1) (i+1)) =
        ∑ _i ∈ range (t+1), 1/(↑(t+1:ℕ):ℝ) := by
      apply sum_congr rfl
      intro i hi
      rw [max_eq_left (show i+1 ≤ t+1 from mem_range.mp hi)]
    rw [e,sum_const,nsmul_eq_mul,card_range,mul_one_div,div_self (by positivity)]
    linarith
  | succ n h ih =>
    rw [sum_range_succ,max_eq_right (by omega : t+1 ≤ n+1)]
    have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have l := log_le_sub_one_of_pos (div_pos pn (by positivity : 0 < (↑(n+1:ℕ):ℝ)))
    rw [log_div pn.ne' (by positivity)] at l
    have e : (n:ℝ)/(↑(n+1:ℕ):ℝ) + 1/(↑(n+1:ℕ):ℝ) = 1 := by
      rw [←add_div,Nat.cast_add,Nat.cast_one,div_self (by positivity)]
    linarith only [e,l,ih]

lemma sum_width (h : t+1 ≤ n) :
    (∑ j : Fin n, 1/(width t j:ℝ)) ≤ 1 + log (n:ℝ) - log (↑(t+1:ℕ):ℝ) := by
  unfold width
  rw [Fin.sum_univ_eq_sum_range (fun j => (1:ℝ)/↑(max (t+1) (n-j))),←sum_range_reflect]
  apply le_trans _ (harmonic_tail h)
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  rw [show n - (n-1-i) = i+1 by have := mem_range.mp hi;omega]

structure RateBudget (b k : ℝ) : Prop where
  pos : 0 ≤ b
  cap : 2*b ≤ 1
  kp : 0 ≤ k
  ku : k ≤ 4
  cubic : 0 ≤ k-2-(2*k-k^2/2)*b-k^2*b^2

lemma one_drift (h : RateBudget b k) (p : 0 ≤ a) (l : a ≤ b) :
    exp (-(k*a)) ≤ 1-2*a := by
  have K := h.kp
  have m : 0 ≤ 2*k-k^2/2 := by nlinarith [h.ku]
  have low : 0 ≤ k-2-(2*k-k^2/2)*a-k^2*a^2 := by
    linarith only [h.cubic,mul_le_mul_of_nonneg_left l m,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p l 2) (sq_nonneg k)]
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg
    (mul_nonneg h.kp p)) (by linarith [h.cap] : 0 ≤ 1-2*a))
  linarith only [mul_nonneg p low]

def taper (n t : ℕ) {c : ℝ} (p : 0 ≤ c) (hb : c ≤ b * ↑(t+1:ℕ))
    (h : RateBudget b k) (j : Fin n) : Rate where
  a := c / width t j
  pos := by positivity
  half := by
    have w : (↑(t+1:ℕ):ℝ) ≤ width t j := by exact_mod_cast le_max_left _ _
    have pw : (0:ℝ) < width t j := lt_of_lt_of_le (by positivity) w
    have s : c/(width t j:ℝ) ≤ b := (div_le_iff₀ pw).mpr (hb.trans (mul_le_mul_of_nonneg_left w h.pos))
    linarith [h.cap]

lemma taper_cost {c : ℝ} (p : 0 ≤ c) (hb : c ≤ b * ↑(t+1:ℕ))
    (h : RateBudget b k) (j : Fin n) :
    (1-(taper n t p hb h j).a)^(width t j) ≤ exp (-c) := by
  let r := taper n t p hb h j
  have z : 0 ≤ 1-r.a := by linarith [r.half]
  have lo : 1-r.a ≤ exp (-r.a) := by linarith [add_one_le_exp (-r.a)]
  apply (pow_le_pow_left₀ z lo (width t j)).trans
  rw [←exp_nat_mul,exp_le_exp,mul_neg,neg_le_neg_iff]
  have pw : 0 < (width t j:ℝ) := by exact_mod_cast (show 0 < width t j by unfold width;omega)
  exact (mul_div_cancel₀ c pw.ne').symm.le

lemma taper_lower {c : ℝ} (p : 0 ≤ c) (hb : c ≤ b * ↑(t+1:ℕ))
    (h : RateBudget b k) (ht : t+1 ≤ n) {B : ℝ}
    (pay : k*c*(1+log (n:ℝ)-log (↑(t+1:ℕ):ℝ)) ≤ B) :
    exp (-B) ≤ ∏ i : Fin n, (1-2*(taper n t p hb h i).a) := by
  let r := taper n t p hb h
  have dr (j : Fin n) : exp (-(k*(r j).a)) ≤ 1-2*(r j).a := by
    have w : (↑(t+1:ℕ):ℝ) ≤ width t j := by exact_mod_cast le_max_left _ _
    have pw : (0:ℝ) < width t j := lt_of_lt_of_le (by positivity) w
    exact one_drift h (r j).pos ((div_le_iff₀ pw).mpr
      (hb.trans (mul_le_mul_of_nonneg_left w h.pos)))
  apply le_trans _ (prod_le_prod (fun j _ => (exp_pos _).le) (fun j _ => dr j))
  rw [←Real.exp_sum,exp_le_exp,sum_neg_distrib,neg_le_neg_iff]
  apply le_trans _ pay
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_width ht) (mul_nonneg h.kp p))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl (fun i _ => by simp only [r,taper];ring))

end
end BD.Optim.Flex
