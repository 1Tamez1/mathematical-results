import Channel.SelectedPrice

/-! The actual alphabet of the returned design satisfies the sharp order
uniformly in all four real parameters, including risk zero. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

noncomputable section

def overheadFactor (k m : ℕ) :=
  max (Evaluation.expense k m) (∑ j ∈ range (k+1), fee k m j * (3^m*2^k+1))

lemma factor_ge (k m : ℕ) : Evaluation.expense k m ≤ overheadFactor k m :=
  le_max_left _ _

lemma factor_one (k m : ℕ) : 1 ≤ overheadFactor k m :=
  (Evaluation.expense_one k m).trans (factor_ge _ _)

lemma factor_stage (m : ℕ) (v : j ≤ k) :
    fee k m j * (3^m*2^k+1) ≤ overheadFactor k m := by
  refine le_trans ?_ (le_max_right _ _)
  exact single_le_sum (f:=fun i => fee k m i * (3^m*2^k+1))
    (fun i _ => mul_nonneg (fee_nonneg _ _ _) (by positivity)) (mem_range.mpr (by omega))

lemma scale_fee {N T : ℝ} (v : j ≤ k) (t : 1 ≤ T) (y : 1 ≤ R) (b : (n:ℝ)+1 ≤ 3*N)
    (g : N^m ≤ 2^k*T*R^(k-j+1))
    (d : (M:ℝ)*R^(k-j+1) ≤ fee k m j*((n+1:ℝ)^m + R^(k-j+1))) :
    (M:ℝ) ≤ overheadFactor k m*T := by
  have z := zero_lt_one.trans_le y
  have x := zero_lt_one.trans_le t
  have h := pow_le_pow_left₀ (by positivity) b m
  rw [mul_pow] at h
  have f := h.trans (mul_le_mul_of_nonneg_left g (by positivity))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < R^(k-j+1))
  refine d.trans ?_
  calc
    _ ≤ fee k m j * (3^m*(2^k*T*R^(k-j+1)) + T*R^(k-j+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add f (le_mul_of_one_le_left (by positivity) t))
        (fee_nonneg _ _ _)
    _ = fee k m j * (3^m*2^k + 1) * T * R^(k-j+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (factor_stage m v) x.le) (by positivity)

theorem selected_upper (k m : ℕ) (h : RangeOK L ε δ) (v : ε ≤ 1) (a : 0 ≤ p) (e : p ≤ 1) :
    (messages (levels ε) k m (planReal (levels ε) k m L δ p):ℝ) ≤
      overheadFactor k m * price k m (1/ε) L δ p := by
  let N := 1/ε
  let T := price k m N L δ p
  have d := h.positive
  have z : 0 < N := by unfold N; have := h.tolerance; positivity
  have b := level_control h.tolerance v
  obtain ⟨l,_,_⟩ := levels_bounds h.tolerance v
  have t : 1 ≤ T := price_one _ _ _ _ _ _
  have flat (c : (flatCount (levels ε) k m δ:ℝ) ≤ Evaluation.expense k m * T) :
      (messages (levels ε) k m (planReal (levels ε) k m L δ p):ℝ) ≤ overheadFactor k m*T :=
    (Nat.cast_le.mpr (plan_flat _ _ _ _ _ _)).trans (c.trans
      (mul_le_mul_of_nonneg_right (factor_ge _ _) (zero_le_one.trans t)))
  rcases le_total ε δ with w|w
  · exact flat ((projection_high k m h.tolerance v w).trans (mul_le_mul (expense_large k m)
      (price_volume _ _ _ _ _ _) (by unfold volumePrice; have := h.tolerance; positivity)
        (zero_le_one.trans (Evaluation.expense_one _ _))))
  have low (c : N^m ≤ 2^k*T) := flat (low_cost h.tolerance v d w c t)
  have c : best k m N L δ p ≤ T := le_max_right _ _
  rcases best_cases k m N L δ a with f|⟨j,i,o,y,f⟩
  · rw [f] at c
    exact low (c.trans (le_mul_of_one_le_left (zero_le_one.trans t) (one_le_pow₀ (by norm_num))))
  rw [f] at c
  let R := 1 / (2*(N*δ*exposure L p j))
  have x := exposure_pos L p j
  have g : 0 < R := by unfold R; positivity
  have q : N^m ≤ 2^k*T*R^(k-j+1) := (gain_identity k m i o z d L p).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (by positivity)) (by positivity))
  rcases le_total R 1 with r|r
  · exact low <| q.trans (mul_le_of_le_one_right
      (mul_nonneg (by positivity) (zero_le_one.trans t)) (pow_le_one₀ g.le r))
  have s := gain_constraints i z d (zero_lt_one.trans_le h.slope) y b.2.2.1 (rfl : R = _)
  exact scale_fee o t r b.2.2.2 q (selected_stage m i o l d h.slope y e r s.1 s.2)

end

end Channel.Arithmetic
