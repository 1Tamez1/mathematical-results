import Channel.LiftScale

/-! Pricing the rational amplitude. There is a speed-limited branch
and a volume-limited branch. The minimum amplification is positive
even for coarse noise or for a single possible period. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

noncomputable section

def slopeLoss (r h : ℕ) := ((r:ℝ)+1)^r + 4^r * (cost r)^h

lemma slope_one (r h : ℕ) : 1 ≤ slopeLoss r h := by
  have := cost_pos r
  exact (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) r] : 1 ≤ (r:ℝ)+1)).trans
    (le_add_of_nonneg_right (by positivity))

lemma gain_speed (r h Q : ℕ) (L : ℝ) : (r+1:ℝ)*gain r h Q L ≤ L :=
  (le_div_iff₀' (by positivity : 0 < (r:ℝ)+1)).mp (min_le_left _ _)

lemma setup (r h : ℕ) (d : 0 < δ) (l : 1 ≤ L) :
    Setup r h ⌊gain r h (base r δ) L⌋₊ (base r δ) (gain r h (base r δ) L) L δ :=
  ⟨gain_pos _ _ _ l,base_pos _ _,d,le_rfl,
    gain_capacity _ _ (base_pos _ _) l,base_gap _ d,gain_speed _ _ _ _⟩

lemma gain_price (r h : ℕ) {N : ℝ} (z : 0 < N) (d : 0 < δ) (l : 1 ≤ L) :
    (N*δ/gain r h (base r δ) L)^r ≤ slopeLoss r h * allPrice r (r+h) N L δ := by
  let Q := base r δ
  let a := gain r h Q L
  have t := cost_pos r
  have q : 0 < Q := base_pos r δ
  have v : 0 < a := gain_pos _ _ _ l
  have f := zero_lt_one.trans_le l
  change (N*δ/a)^r ≤ _
  rcases Nat.eq_zero_or_pos r with g|g
  · rw [g,pow_zero]
    exact one_le_mul_of_one_le_of_one_le (slope_one _ _) (all_one _ _ _ _ _)
  rcases min_choice (L/((r:ℝ)+1)) (radixSize r (Q^h)/4:ℝ) with e|e
  · rw [show a = _ from e,div_div_eq_mul_div,
      show N*δ*(r+1:ℝ)/L = (r+1:ℝ)*(N*δ/L) by ring,mul_pow]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (le_max_right _ _) (by positivity) (zero_le_one.trans (slope_one _ _))
  have p := one_le_pow₀ (base_lower r d) (n:=h)
  have w : (Q:ℝ)^h ≤ (4*a)^r := by
    rw [show a = _ from e,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact_mod_cast (radix_spec g (pow_pos q h)).1
  calc
    _ ≤ (N*δ/a)^r * (cost r * δ * Q)^h := le_mul_of_one_le_right (by positivity) p
    _ ≤ (N*δ/a)^r * ((cost r * δ)^h * (4*a)^r) := by
      rw [mul_pow (cost r * δ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (by positivity)) (by positivity)
    _ = 4^r * cost r^h * volumePrice r (r+h) N δ := by
      rw [volumePrice,pow_add]
      simp only [mul_pow,div_pow]
      field_simp
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity)) (all_volume _ _ _ _ _)
      (by unfold volumePrice; positivity) (zero_le_one.trans (slope_one _ _))

end

end Channel.Unroll
