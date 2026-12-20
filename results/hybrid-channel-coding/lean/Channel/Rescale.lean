import Channel.TheoremOne

/-! Uniform control under constant-factor changes of accuracy. Every
power of the resolution has degree at most the source dimension. -/
namespace Channel
open Presentation.Mesh
open scoped Classical
noncomputable section

def Scalable (r : ℕ) (f : ℝ → ℝ) :=
  ∀ ⦃x y c⦄, 0 ≤ x → 0 ≤ y → 1 ≤ c → x ≤ c*y → f x ≤ c^r * f y

variable {r k m i j : ℕ} {a L δ p N : ℝ} {f g : ℝ → ℝ}

lemma Scalable.max (u : Scalable r f) (v : Scalable r g) :
    Scalable r (fun x => max (f x) (g x)) := by
  intro x y c hx hy hc e
  have p := zero_le_one.trans hc
  rw [mul_max_of_nonneg _ _ (by positivity)]
  exact max_le_max (u hx hy hc e) (v hx hy hc e)

lemma scale_power (h : i ≤ r) : Scalable r (fun x => x^i) := by
  intro x y c hx hy hc e
  refine (pow_le_pow_left₀ hx e i).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc h) (by positivity)

lemma scale_one (r : ℕ) : Scalable r (fun _ => 1) := by
  simpa only [pow_zero] using scale_power (Nat.zero_le r)

lemma scale_term (h : i ≤ r) (pa : 0 ≤ a) : Scalable r (fun x => x^i*a) := by
  intro x y c hx hy hc q
  exact (mul_le_mul_of_nonneg_right (scale_power h hx hy hc q) pa).trans_eq (mul_assoc _ _ _)

lemma floor_scalable (r k : ℕ) (d : 0 ≤ δ) : Scalable r (fun x => floorPrice r k x δ) :=
  (scale_one r).max (scale_term le_rfl (pow_nonneg d k))

theorem all_scalable (r k : ℕ) (l : 0 ≤ L) (d : 0 ≤ δ) :
    Scalable r (fun x => allPrice r k x L δ) := by
  refine ((floor_scalable r k d).max (scale_power (Nat.sub_le r k))).max ?_
  intro x y c hx hy hc q
  have f := scale_term (le_refl r) (pow_nonneg (div_nonneg d l) r) hx hy hc q
  simpa only [speedPrice,mul_div_assoc,mul_pow] using f

lemma stage_scalable (m : ℕ) (v : j ≤ k) (t : 0 < j) (d : 0 ≤ δ) (L p : ℝ) :
    Scalable (k+m) (fun x => stagePrice k m x L δ p j) :=
  scale_term (by omega) (pow_nonneg (mul_nonneg d (exposure_pos L p j).le) _)

lemma best_scalable (k m : ℕ) (L : ℝ) (d : 0 ≤ δ) (b : 0 ≤ p) :
    Scalable (k+m) (fun x => best k m x L δ p) := by
  intro x y c hx hy hc q
  dsimp only
  rcases best_cases k m y L δ b with e|⟨j,g,w,u,e⟩
  · rw [e]
    exact (best_flat _ _ _ _ _ _).trans (scale_power (Nat.le_add_left _ _) hx hy hc q)
  rw [e]
  exact (best_stage m x L δ g w u).trans (stage_scalable m w g d L p hx hy hc q)

lemma price_scalable (k m : ℕ) (L : ℝ) (d : 0 ≤ δ) (b : 0 ≤ p) :
    Scalable (k+m) (fun x => price k m x L δ p) :=
  (floor_scalable (k+m) k d).max (best_scalable k m L d b)

theorem risk_scalable (r k : ℕ) (l : 0 ≤ L) (d : 0 ≤ δ) (b : 0 ≤ p) :
    Scalable r (fun x => riskPrice r k x L δ p) := by
  by_cases z : k = 0
  · simp only [riskPrice,if_pos z]
    exact scale_power le_rfl
  by_cases v : δ = 0
  · simp only [riskPrice,if_neg z,if_pos v]
    by_cases q : k = 1 ∧ p = 0
    · simp only [if_pos q]; exact scale_power (Nat.sub_le _ _)
    simp only [if_neg q]; exact scale_one _
  simp only [riskPrice,if_neg z,if_neg v]
  rcases lt_or_ge k r with a|a
  · simp only [if_pos a]
    have w := price_scalable k (r-k) L d b
    rwa [Nat.add_sub_of_le a.le] at w
  simp only [if_neg (not_lt.mpr a)]
  exact all_scalable _ _ l d

lemma risk_one (r k : ℕ) (n : 1 ≤ N) (L δ p : ℝ) : 1 ≤ riskPrice r k N L δ p := by
  unfold riskPrice
  split_ifs
  · exact one_le_pow₀ n
  · exact one_le_pow₀ n
  · exact le_rfl
  · exact price_one _ _ _ _ _ _
  exact Fold.all_one _ _ _ _ _

end
end Channel

