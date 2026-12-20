import Channel.Rescale

/-! A constant-factor reduction of a positive exceptional probability
costs at most that factor to the power k. -/
namespace Channel
noncomputable section

variable {N L δ p q c : ℝ} {j k : ℕ}

lemma exposure_risk (l : 0 < L) (t : 0 < p) (u : 0 < q)
    (a : 1 ≤ c) (h : p ≤ c*q) (v : 0 < j) : exposure L q j ≤ c * exposure L p j := by
  have b := zero_le_one.trans a
  have w : (j:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast v)
  have f : p^(j:ℝ)⁻¹ ≤ c * q^(j:ℝ)⁻¹ := by
    refine (Real.rpow_le_rpow t.le h (by positivity : 0 ≤ (j:ℝ)⁻¹)).trans ?_
    rw [Real.mul_rpow b u.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le a w).trans_eq (Real.rpow_one c)) (by positivity)
  rw [exposure,exposure,mul_max_of_nonneg _ _ b,mul_one]
  refine max_le_max a ?_
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left f l.le).trans_eq (by ring)

lemma stage_risk (m : ℕ) (n : 0 ≤ N) (l : 0 < L) (d : 0 ≤ δ)
    (t : 0 < p) (u : 0 < q) (a : 1 ≤ c) (h : p ≤ c*q) (v : 0 < j) (w : j ≤ k) :
    stagePrice k m N L δ q j ≤ c^k * stagePrice k m N L δ p j := by
  have f : δ * exposure L q j ≤ c * (δ * exposure L p j) :=
    (mul_le_mul_of_nonneg_left (exposure_risk l t u a h v) d).trans_eq (by ring)
  have g := mul_nonneg d (exposure_pos L p j).le
  have e := pow_le_pow_left₀ (mul_nonneg d (exposure_pos L q j).le) f (k-j+1)
  rw [mul_pow c] at e
  have y := e.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ a (show k-j+1 ≤ k by omega)) (pow_nonneg g _))
  unfold stagePrice
  exact (mul_le_mul_of_nonneg_left y (pow_nonneg n _)).trans_eq (by ring)

lemma price_risk (k m : ℕ) (n : 0 ≤ N) (l : 0 < L) (d : 0 ≤ δ)
    (t : 0 < p) (u : 0 < q) (a : 1 ≤ c) (h : p ≤ c*q) :
    price k m N L δ q ≤ c^k * price k m N L δ p := by
  have v : 1 ≤ c^k := one_le_pow₀ a
  rw [price,price,mul_max_of_nonneg _ _ (zero_le_one.trans v)]
  refine max_le_max (le_mul_of_one_le_left (zero_le_one.trans (le_max_left _ _)) v) ?_
  rcases best_cases k m N L δ t.le with z|⟨j,f,b,_,z⟩
  · rw [z]
    exact (best_flat _ _ _ _ _ _).trans (le_mul_of_one_le_left (pow_nonneg n _) v)
  rw [z]
  exact (best_stage m N L δ f b u).trans (stage_risk m n l d t u a h f b)

theorem risk_stable (r k : ℕ) (n : 1 ≤ N) (l : 0 < L) (d : 0 ≤ δ)
    (t : 0 < p) (u : 0 < q) (a : 1 ≤ c) (h : p ≤ c*q) :
    riskPrice r k N L δ q ≤ c^k * riskPrice r k N L δ p := by
  by_cases z : k ≠ 0 ∧ δ ≠ 0 ∧ k < r
  · simp only [riskPrice,if_neg z.1,if_neg z.2.1,if_pos z.2.2]
    exact price_risk _ _ (zero_le_one.trans n) l d t u a h
  have e : riskPrice r k N L δ q = riskPrice r k N L δ p := by
    simp only [riskPrice,u.ne',t.ne',and_false,if_false]
    split_ifs <;> first | rfl | grind
  rw [e]
  exact le_mul_of_one_le_left (zero_le_one.trans (risk_one r k n L δ p)) (one_le_pow₀ a)

end
end Channel
