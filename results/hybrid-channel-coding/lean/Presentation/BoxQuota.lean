import Presentation.BoxTune

/-! A common threshold for the two sums in the converse. Its value
depends only on the two dimensions. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {m n k r d e i j M B : ℕ} {R : ℕ → ℕ} {a : ℝ}

def coefficient (r k : ℕ) := (k+2:ℝ)^r * mult k

def quota (r k : ℕ) :=
  min (1/2 : ℝ) (1 / (4 * (k+1:ℝ) * factor (2*k) k * coefficient r k))

lemma mult_pos (k : ℕ) : 0 < mult k := by unfold mult; positivity

lemma coefficient_pos (r k : ℕ) : 0 < coefficient r k :=
  mul_pos (by positivity) (by exact_mod_cast mult_pos k)

lemma factor_pos (k : ℕ) : 0 < factor (2*k) k := by unfold factor; positivity

lemma quota_pos (r k : ℕ) : 0 < quota r k := by
  have := coefficient_pos r k
  have := factor_pos k
  unfold quota
  positivity

lemma quota_small (r k : ℕ) : quota r k ≤ 1/2 := min_le_left _ _

lemma rate_factor (r : ℕ) (u : i ≤ k) :
    (i+2:ℝ)^r * mult k ≤ coefficient r k :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right u 2) _) (by positivity)

lemma rate_factor' (r : ℕ) (u : i ≤ k) : (i+2:ℝ)^r ≤ coefficient r k :=
  (le_mul_of_one_le_right (by positivity) (by exact_mod_cast mult_pos k)).trans (rate_factor _ u)

lemma upper_bill {g : ℕ → ℝ}
    (h : ∀ i, i ≤ k → g i ≤ coefficient r k * quota r k) :
    (∑ i ∈ range (k+1), g i) ≤ (k+1:ℝ) * (coefficient r k * quota r k) := by
  refine (sum_le_sum (s:=range (k+1)) (fun i z => h i (Nat.le_of_lt_succ (mem_range.mp z)))).trans_eq ?_
  simp

lemma exceed {g b : ℕ → ℝ}
    (h : 1 ≤ factor (2*k) k * ((∑ i ∈ range (k+1), g i) + ∑ i ∈ range (k+1), b i))
    (u : ∀ i, i ≤ k → g i ≤ coefficient r k * quota r k) :
    ∃ j, j ≤ k ∧ coefficient r k * quota r k < b j := by
  by_contra! p
  have v := factor_pos k
  have t := coefficient_pos r k
  have z : quota r k ≤ 1 / (4 * (k+1:ℝ) * factor (2*k) k * coefficient r k) :=
    min_le_right _ _
  have x := (le_div_iff₀ (by positivity)).mp z
  have y := h.trans (mul_le_mul_of_nonneg_left (add_le_add (upper_bill u) (upper_bill p)) v.le)
  linarith

end
end Presentation.Mesh
