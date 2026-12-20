import Constants.Series

/-! Price the taper by three sums. The last two telescope. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n t : ℕ} {a b k c : ℝ}

lemma main_power_sum (h : t+1 ≤ n) :
    (∑ i ∈ range n, (1/↑(max (t+1) (i+1)):ℝ)^2) + 1/n ≤ 2/(↑(t+1:ℕ):ℝ) ∧
    (∑ i ∈ range n, (1/↑(max (t+1) (i+1)):ℝ)^3) + 1/(2*(n:ℝ)^2) ≤
      3/(2*(↑(t+1:ℕ):ℝ)^2) := by
  induction n, h using Nat.le_induction with
  | base =>
    have e (k : ℕ) : (∑ i ∈ range (t+1), (1/↑(max (t+1) (i+1)):ℝ)^k) =
        (↑(t+1:ℕ):ℝ)*(1/(↑(t+1:ℕ):ℝ))^k := by
      trans ∑ _i ∈ range (t+1), (1/(↑(t+1:ℕ):ℝ))^k
      · apply sum_congr rfl
        intro i hi
        rw [max_eq_left (show i+1 ≤ t+1 from mem_range.mp hi)]
      rw [sum_const,nsmul_eq_mul,card_range]
    rw [e,e]
    constructor <;> apply le_of_eq <;> field_simp <;> ring
  | succ n h ih =>
    have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [sum_range_succ,sum_range_succ,max_eq_right (by omega : t+1 ≤ n+1)]
    rw [Nat.cast_add,Nat.cast_one]
    have a : (1/(n+1:ℝ))^2 + 1/(n+1:ℝ) ≤ 1/n := by
      field_simp;linarith
    have d : (1/(n+1:ℝ))^3 + 1/(2*(n+1:ℝ)^2) ≤ 1/(2*(n:ℝ)^2) := by
      field_simp;linarith
    exact ⟨by linarith only [ih.1,a],by linarith only [ih.2,d]⟩

lemma width_power (n t k : ℕ) :
    (∑ j : Fin n, (1/(width t j:ℝ))^k) =
      ∑ i ∈ range n, (1/↑(max (t+1) (i+1)):ℝ)^k := by
  unfold width
  rw [Fin.sum_univ_eq_sum_range (fun j => ((1:ℝ)/↑(max (t+1) (n-j)))^k),←sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  rw [show n - (n-1-i) = i+1 by have := mem_range.mp hi;omega]

lemma tail_power (h : t+1 ≤ n) :
    (∑ j : Fin n, (1/(width t j:ℝ))^2) ≤ 2/(↑(t+1:ℕ):ℝ) ∧
    (∑ j : Fin n, (1/(width t j:ℝ))^3) ≤ 3/(2*(↑(t+1:ℕ):ℝ)^2) := by
  rw [width_power,width_power]
  obtain ⟨u,v⟩ := main_power_sum h
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans u,
    (le_add_of_nonneg_right (by positivity)).trans v⟩

structure Setup (t : ℕ) (b c k : ℝ) : Prop where
  range : 0 < b
  cap : 2*b < 1
  cost : 0 ≤ c
  fit : c ≤ b*↑(t+1:ℕ)
  nonneg : 0 ≤ k
  start : 2-c/2 ≤ k
  finish : 2-c/2+(2-c/3)*b+factor3 b*b^2 ≤ k

lemma Setup.bound (h : Setup t b c k) (i : Fin n) : c/(width t i:ℝ) ≤ b := by
  have w : (↑(t+1:ℕ):ℝ) ≤ width t i := by exact_mod_cast le_max_left _ _
  exact (div_le_iff₀ (lt_of_lt_of_le (by positivity) w)).mpr
    (h.fit.trans (mul_le_mul_of_nonneg_left w h.range.le))

def Setup.rate (h : Setup t b c k) (i : Fin n) : Rate where
  a := c/(width t i:ℝ)
  pos := div_nonneg h.cost (by positivity)
  half := by linarith [h.bound i,h.cap]

lemma Setup.pos (h : Setup t b c k) (i : Fin n) : 0 < 1-2*(h.rate i).a := by
  unfold rate;dsimp;linarith [h.bound i,h.cap]

lemma coeff_nn (h : 2*b < 1) : 0 ≤ factor3 b := by
  unfold factor3;have := sub_pos.mpr h;positivity

lemma Setup.corr (h : Setup t b c k) (p : 0 ≤ a) (l : a ≤ b) :
    2-c/2+(2-c/3)*a+factor3 b*a^2 ≤ k := by
  apply le_of_mul_le_mul_left _ h.range
  have e := mul_nonneg (mul_nonneg (mul_nonneg (coeff_nn h.cap) h.range.le) p)
    (sub_nonneg.mpr l)
  linarith only [e,mul_le_mul_of_nonneg_left h.finish p,
    mul_le_mul_of_nonneg_left h.start (sub_nonneg.mpr l)]

lemma Setup.survival (h : Setup t b c k) (i : Fin n) :
    (1-(h.rate i).a)^width t i ≤ (1-2*(h.rate i).a)*exp (k*b-c) := by
  have w : (0:ℝ) < width t i := by exact_mod_cast (show 0 < width t i by unfold width;omega)
  exact pivot_drift (h.rate i).pos (h.bound i) h.cap (mul_div_cancel₀ _ w.ne')
    (h.corr (h.rate i).pos (h.bound i)) h.nonneg

def expense (c b R : ℝ) := 2*c*R + 4*c*b + factor3 b*(3/2)*c*b^2

lemma Setup.det (h : Setup t b c k) (size : t+1 ≤ n) :
    exp (-expense c b (1+log (n:ℝ)-log (↑(t+1:ℕ):ℝ))) ≤
      retained h.rate (univ : Finset (Fin n)) := by
  let r (i : Fin n) := (h.rate i).a
  have cpos := h.cost
  have fc := coeff_nn h.cap
  have bp := h.range
  have step (i : Fin n) : -log (1-2*r i) ≤ 2*c*(1/(width t i:ℝ)) +
      2*c^2*(1/(width t i:ℝ))^2 + factor3 b*c^3*(1/(width t i:ℝ))^3 := by
    apply (log_drift (h.rate i).pos (h.bound i) h.cap).trans
    unfold rate;dsimp;exact le_of_eq (by ring)
  rw [←log_le_log_iff (exp_pos _) (show 0 < retained h.rate (univ : Finset (Fin n)) from
    prod_pos fun i _ => h.pos i),log_exp,retained,log_prod _ _ (fun i _ => (h.pos i).ne')]
  rw [_root_.neg_le]
  rw [←sum_neg_distrib]
  apply (sum_le_sum (s:=univ) (fun i _ => step i)).trans
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
  obtain ⟨ss,ts⟩ := tail_power size
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (sum_width size)
    (by positivity : 0 ≤ 2*c)) (mul_le_mul_of_nonneg_left ss (by positivity)))
    (mul_le_mul_of_nonneg_left ts (by positivity))).trans
  have cv : c/(↑(t+1:ℕ):ℝ) ≤ b := (div_le_iff₀ (by positivity)).mpr h.fit
  have v := mul_le_mul_of_nonneg_left cv cpos
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cv 2)
    (mul_nonneg fc cpos)
  unfold expense
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,←inv_pow] at v w ⊢
  linarith only [v,w]

end
end BD.Optim.Flex
