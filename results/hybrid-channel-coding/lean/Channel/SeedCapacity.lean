import Channel.SeedPolynomial

/-! The explicit schedule costs a dimension factor in the number
of banks. Its seed count is the same as for the greedy packing. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j : ℕ} {R K Y L ε δ p : ℝ}

noncomputable section

def allowance (r j : ℕ) := (coeff r j:ℝ) * hurdle r j

lemma allowance_one (a : j ≤ r) : 1 ≤ allowance r j :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast coeff_pos _ _) (hurdle_one a)

lemma seed_fits (a : j ≤ r) (v : 0 < p) (e : p ≤ 1) (w : hurdle r j ≤ p*S^j) :
    seedCount r j p ≤ S^j := by
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_pow]
  apply le_of_mul_le_mul_left _ v
  have h : (1:ℝ) ≤ r.choose j := by exact_mod_cast Nat.choose_pos a
  rw [mul_comm p (seedCount r j p:ℝ)]
  refine (seed_upper v e a).trans (le_trans ?_ w)
  unfold hurdle
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide)) (by norm_num)

theorem schedule_bound (i : 0 < j) (a : j ≤ r) (v : 0 < p) (e : p ≤ 1) (c : 1 ≤ L)
    (b : 0 ≤ Y) (u : Y ≤ 1) (t : Y^j ≤ L^j*p) :
    (banks r j (seedCount r j p):ℝ)*Y ≤ 2*allowance r j*L := by
  obtain ⟨S,_,g,h⟩ := spacing (hurdle_one a) v i c b u t
  have f := (radix_spec i (seed_positive v a)).2 S (seed_fits a v e g)
  have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr f) b
  rw [banks,Evaluation.width,Nat.cast_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (w.trans h) (Nat.cast_nonneg _)).trans ?_
  unfold allowance
  exact le_of_eq (by ring)

end

end Channel.Arithmetic
