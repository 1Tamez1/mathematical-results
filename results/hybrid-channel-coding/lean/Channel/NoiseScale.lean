import Channel.Rescale

/-! A uniform comparison for reducing the noise by a fixed factor. It
keeps the zero-noise price separate. -/
namespace Channel
open Presentation.Mesh
open scoped Classical
noncomputable section

variable {N L δ p c : ℝ} {j k m r : ℕ}

lemma scale_constant {a : ℝ} (t : 0 ≤ a) (r : ℕ) : Scalable r (fun _ => a) := by
  intro _ _ c _ _ h _
  exact le_mul_of_one_le_left t (one_le_pow₀ h)

lemma scale_noise_floor (r k : ℕ) (n : 0 ≤ N) :
    Scalable (r+k) (fun d => floorPrice r k N d) := by
  apply (scale_one _).max
  have g := scale_term (Nat.le_add_left k r) (pow_nonneg n r)
  unfold volumePrice
  simpa only [mul_comm (N^r)] using g

lemma scale_noise_all (r k : ℕ) (n : 0 ≤ N) (l : 0 ≤ L) :
    Scalable (r+k) (fun d => allPrice r k N L d) := by
  apply ((scale_noise_floor _ _ n).max (scale_constant (pow_nonneg n _) _)).max
  have g := scale_term (Nat.le_add_right r k) (pow_nonneg (div_nonneg n l) r)
  unfold speedPrice
  simpa only [mul_comm N,mul_div_assoc,mul_pow,div_pow] using g

lemma scale_noise_stage (m : ℕ) (n : 0 ≤ N) (a : 1 ≤ j) (v : j ≤ k) (L p : ℝ) :
    Scalable (k+m+k) (fun d => stagePrice k m N L d p j) := by
  let s := k-j+1
  have e : s ≤ k+m+k := by unfold s; omega
  have q := exposure_pos L p j
  have g := scale_term e (show 0 ≤ N^(m+s) * (exposure L p j)^s from by positivity)
  intro x y c hx hy hc h
  have t := g hx hy hc h
  simp only [stagePrice,mul_pow]
  unfold s at t
  convert t using 1 <;> ring

lemma scale_noise_best (k m : ℕ) (n : 0 ≤ N) (L : ℝ) (q : 0 ≤ p) :
    Scalable (k+m+k) (fun d => best k m N L d p) := by
  intro x y c hx hy hc h
  dsimp only
  rcases best_cases k m N L y q with e|⟨j,g,w,u,e⟩
  · rw [e]
    exact (best_flat _ _ _ _ _ _).trans (scale_constant (pow_nonneg n m) _ hx hy hc h)
  rw [e]
  exact (best_stage m N L x g w u).trans (scale_noise_stage m n g w L p hx hy hc h)

theorem risk_shrink (r k : ℕ) (n : 0 ≤ N) (l : 0 ≤ L) (d : 0 ≤ δ) (q : 0 ≤ p)
    (v : 1 ≤ c) :
    riskPrice r k N L δ p ≤ c^(r+k) * riskPrice r k N L (δ/c) p := by
  have cp := zero_lt_one.trans_le v
  have h : δ ≤ c * (δ/c) := (mul_div_cancel₀ _ cp.ne').symm.le
  have b := div_nonneg d cp.le
  by_cases z : k = 0
  · simp only [riskPrice,if_pos z]
    exact scale_constant (pow_nonneg n _) _ d b v h
  by_cases e : δ = 0
  · have g : 0 ≤ riskPrice r k N L 0 p := by
      rw [riskPrice,if_neg z,if_pos rfl]
      split <;> positivity
    rw [e,zero_div]
    exact le_mul_of_one_le_left g (one_le_pow₀ v)
  have f := div_ne_zero e cp.ne'
  simp only [riskPrice,if_neg z,if_neg f,if_neg e]
  rcases lt_or_ge k r with a|a
  · simp only [if_pos a]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a.le
    rw [add_tsub_cancel_left]
    exact ((scale_noise_floor (k+m) k n).max (scale_noise_best k m n L q)) d b v h
  simp only [if_neg (not_lt.mpr a)]
  exact scale_noise_all r k n l d b v h

end
end Channel
