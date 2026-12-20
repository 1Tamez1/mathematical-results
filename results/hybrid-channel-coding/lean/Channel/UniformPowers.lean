import Channel.ExponentLimit

/-! The exponent of the all-points criterion, with the switches for
coarse noise and for k at least r. All comparisons include ties. -/
namespace Channel.Phases
open Filter Topology
noncomputable section

variable {N α ℓ p : ℝ} {k r : ℕ}

def fullValue (r k : ℕ) (α ℓ : ℝ) :=
  max (max (max 0 ((r:ℝ)-k*α)) ((r:ℝ)-k)) (r*(1-α-ℓ))

theorem full_power (r k : ℕ) (α ℓ : ℝ) (n : 1 ≤ N) :
    allPrice r k N (N^ℓ) (N^(-α)) = N^(fullValue r k α ℓ) := by
  have t := zero_lt_one.trans_le n
  have v : N^r * (N^(-α))^k = N^((r:ℝ)-k*α) := by
    rw [← Real.rpow_mul_natCast t.le,← Real.rpow_natCast N r,← Real.rpow_add t]
    congr 1
    ring
  have w : (N * N^(-α) / N^ℓ)^r = N^((r:ℝ)*(1-α-ℓ)) := by
    have q : N * N^(-α) / N^ℓ = N^((1:ℝ)-α-ℓ) := by
      rw [Real.rpow_sub t,sub_eq_add_neg,Real.rpow_add t,Real.rpow_one]
    rw [q,← Real.rpow_mul_natCast t.le,mul_comm (1-α-ℓ)]
  rw [formula_two r k n,fullValue,rpow_max n,rpow_max n,rpow_max n,Real.rpow_zero,v,w,
    Real.rpow_sub t (r:ℝ) (k:ℝ),Real.rpow_natCast,Real.rpow_natCast]

theorem compression_power (b : k ≤ r) (a : 0 ≤ α) (l : 0 ≤ ℓ) :
    fullValue r k α ℓ = max ((r:ℝ)-k) ((r:ℝ)-k*α) := by
  have t : (k:ℝ) ≤ r := by exact_mod_cast b
  have u := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) l
  have w := mul_le_mul_of_nonneg_right t a
  unfold fullValue
  apply le_antisymm
  · exact max_le (max_le (max_le ((sub_nonneg.mpr t).trans (le_max_left _ _))
      (le_max_right _ _)) (le_max_left _ _)) (le_max_of_le_right (by linarith))
  exact max_le ((le_max_right _ _).trans (le_max_left _ _))
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))

theorem expansion_power (b : r ≤ k) (α ℓ : ℝ) :
    fullValue r k α ℓ = max (max 0 ((r:ℝ)-k*α)) (r*(1-α-ℓ)) := by
  have t : (r:ℝ) ≤ k := by exact_mod_cast b
  rw [fullValue,max_eq_left ((sub_nonpos.mpr t).trans (le_max_left 0 ((r:ℝ)-k*α)))]

theorem expansion_switch (r k : ℕ) (α ℓ : ℝ) :
    (r:ℝ)*(1-α-ℓ) ≤ r-k*α ↔ ((k:ℝ)-r)*α ≤ r*ℓ := by
  constructor <;> intro t <;> linarith

theorem expansion_plateau (p : 0 < r) (b : r ≤ k) (α ℓ : ℝ) :
    fullValue r k α ℓ = 0 ↔ (r:ℝ) ≤ k*α ∧ 1 ≤ α+ℓ := by
  have t : 0 < (r:ℝ) := by exact_mod_cast p
  rw [expansion_power b, max_assoc, max_eq_left_iff,max_le_iff,sub_nonpos]
  apply and_congr_right
  intro _
  rw [← mul_zero (r:ℝ),mul_le_mul_iff_right₀ t]
  constructor <;> intro h <;> linarith

lemma path_ok (n : 1 ≤ N) (a : 0 ≤ α) (l : 0 ≤ ℓ) (u : 0 ≤ p) (e : p ≤ 1/2) :
    Admissible (N^ℓ) (1/N) (N^(-α)) p := by
  have t := zero_lt_one.trans_le n
  exact ⟨Real.one_le_rpow n l,by positivity,(one_div_le_one_div_of_le zero_lt_one n).trans
    (by norm_num),by positivity,Real.rpow_le_one_of_one_le_of_nonpos n (neg_nonpos.mpr a),u,e⟩

theorem all_limit (r k : ℕ) (a : 0 ≤ α) (l : 0 ≤ ℓ) :
    Tendsto (fun N : ℝ => Real.log (Mall r k (N^ℓ) (1/N) (N^(-α))) / Real.log N)
      atTop (𝓝 (fullValue r k α ℓ)) := by
  apply log_limit (A:=fun N : ℝ => AllPoints r k (N^ℓ) (1/N) (N^(-α))) (factor_one r k)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with N n
  have t := all_scales r k (path_ok n a l le_rfl (by norm_num))
  rwa [one_div_one_div,full_power r k α ℓ n] at t

theorem zero_or_expansion_limit (r k : ℕ) (a : 0 ≤ α) (l : 0 ≤ ℓ)
    {P : ℝ → ℝ} (p : ∀ᶠ N in atTop, 0 ≤ P N ∧ P N ≤ 1/2 ∧ (r ≤ k ∨ P N = 0)) :
    Tendsto (fun N : ℝ => Real.log (Mp r k (N^ℓ) (1/N) (N^(-α)) (P N)) / Real.log N)
      atTop (𝓝 (fullValue r k α ℓ)) := by
  apply log_limit (A:=fun N : ℝ => Worst r k (N^ℓ) (1/N) (N^(-α)) (P N)) (factor_one r k)
  filter_upwards [eventually_ge_atTop (1:ℝ),p] with N n v
  obtain ⟨u,e,g⟩ := v
  have o := path_ok n a l u e
  have t := (risk_scales r k o).1
  have q := zero_lt_one.trans_le n
  rwa [one_div_one_div,same_price r k n o.slope o.noise o.bounded
    (g.imp_right (fun z => ⟨z,by positivity⟩)),full_power r k α ℓ n] at t

theorem coarse_limit (m k : ℕ) (a : 0 ≤ α) (b : α ≤ 1) (l : 0 ≤ ℓ)
    {P : ℝ → ℝ} (p : ∀ᶠ N in atTop, 0 ≤ P N ∧ P N ≤ 1/2) :
    Tendsto (fun N : ℝ => Real.log (Mp (k+m) k (N^ℓ) (1/N) (N^(-α)) (P N)) / Real.log N)
      atTop (𝓝 ((m:ℝ) - k*(α-1))) := by
  apply log_limit (A:=fun N : ℝ => Worst (k+m) k (N^ℓ) (1/N) (N^(-α)) (P N)) (loss_one k m)
  filter_upwards [eventually_ge_atTop (1:ℝ),p] with N n v
  have z := zero_lt_one.trans_le n
  have d : 1/N ≤ N^(-α) := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith)
  have f := coarse_noise k m (path_ok n a l v.1 v.2) d
  have w : (-α) = -1-(α-1) := by ring
  rw [one_div_one_div] at f
  have g : N^(k+m) * (N^(-α))^k = N^((m:ℝ) - k*(α-1)) := by
    rw [w]
    exact volume_power k m (α-1) z
  rwa [g] at f

end
end Channel.Phases

