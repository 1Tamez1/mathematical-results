import Proof.BitTable

/-! A fixed finite precision suffices. Reject incomplete words. The mass
of every complete flip mask is at least half the exact one. -/
namespace BD.Original
open Finset Real
open scoped Classical
noncomputable section

def precision (n : ℕ) := 2+3*digitsNeeded n
def fraction (n : ℕ) := 1 - 1/(2*(n:ℝ)^2)

variable {n : ℕ}

lemma fraction_nn (h : cutoff ≤ n) : 0 ≤ fraction n := by
  have p := Flip.real_pos h
  have z : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := Flip.size h; omega)
  rw [fraction,sub_nonneg,div_le_one (by positivity)]
  nlinarith

lemma half_product (h : cutoff ≤ n) : (1:ℝ)/2 ≤ (fraction n)^(n*n) := by
  have p := Flip.real_pos h
  have f := fraction_nn h
  unfold fraction at *
  rw [sub_eq_add_neg]
  apply le_trans _ (one_add_mul_le_pow (by linarith) (n*n))
  push_cast
  apply le_of_eq
  field_simp
  ring

lemma tiny (h : cutoff ≤ n) : pending n (precision n) ≤ 1/(2*(n:ℝ)^3) := by
  have p := Flip.real_pos h
  have r : (n:ℝ) ≤ 2^digitsNeeded n := by exact_mod_cast (digits_gt n).le
  apply (tail_bound h _).2.trans
  rw [precision,div_pow,one_pow,pow_add,Nat.mul_comm 3,pow_mul]
  calc
    _ = 1/(2*((2:ℝ)^digitsNeeded n)^3) := by ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le r _) (by norm_num))

lemma coin_floor (h : cutoff ≤ n) (b : Bool) :
    1/(n:ℝ) ≤ (Flip.coin (Flip.rate h)).mass b := by
  have q : 1 ≤ Flip.clock n := by unfold Flip.clock; linarith [Flip.log4 h]
  have low : 1/(n:ℝ) ≤ Flip.alpha n := div_le_div_of_nonneg_right q (by positivity)
  have both : 2*Flip.alpha n ≤ 1 := (Flip.rate h).half
  cases b
  · change 1/(n:ℝ) ≤ 1 - Flip.alpha n
    linarith
  exact low

lemma coin_relative (h : cutoff ≤ n) (b : Bool) :
    fraction n * (Flip.coin (Flip.rate h)).mass b ≤ prefixMass n (precision n) (some b) := by
  have p := Flip.real_pos h
  have loss : pending n (precision n) ≤ 1/(2*(n:ℝ)^2) * (Flip.coin (Flip.rate h)).mass b := by
    apply (tiny h).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (coin_floor h b) (by positivity))
    apply le_of_eq
    field_simp
  unfold fraction
  linarith only [loss,(accuracy h (precision n) b).2]

theorem mask_floor (h : cutoff ≤ n) (w : Flip.Table n) :
    1/2 * (Flip.model (Flip.rate h) n).mass w ≤ massAt n (precision n) w := by
  let μ := Flip.coin (Flip.rate h)
  apply (mul_le_mul_of_nonneg_right (half_product h) ((Flip.model (Flip.rate h) n).nn w)).trans
  change (fraction n)^(n*n) * (∏ i, ∏ j, μ.mass (w i j)) ≤ _
  rw [mass_product]
  have t : (fraction n)^(n*n) = ∏ _i : Fin n, ∏ _j : Fin n, fraction n := by
    simp [pow_mul]
  rw [t,←prod_mul_distrib]
  apply prod_le_prod
  · exact fun _ _ => mul_nonneg (prod_nonneg fun _ _ => fraction_nn h)
      (prod_nonneg fun _ _ => μ.nn _)
  intro i _
  rw [←prod_mul_distrib]
  exact prod_le_prod (fun _ _ => mul_nonneg (fraction_nn h) (μ.nn _))
    (fun j _ => coin_relative h (w i j))

theorem expectation_floor (h : cutoff ≤ n) (f : Flip.Table n → ℝ) (nn : ∀ w, 0 ≤ f w) :
    1/2 * (Flip.model (Flip.rate h) n).E f ≤ atDepth n (precision n) f := by
  rw [weighted,Law.E,mul_sum]
  apply sum_le_sum
  intro w _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mask_floor h w) (nn w)

end
end BD.Original
