import Channel.Resolution

/-! Literal logarithmic exponents of the least integer alphabet sizes. -/
namespace Channel.Phases
open Filter Topology
noncomputable section

variable {N a D M u β ℓ : ℝ} {k m j : ℕ}

lemma log_squeeze (n : 1 < N) (d : 0 < D) (b : N^a ≤ D*M) (e : M ≤ D*N^a) :
    a - Real.log D / Real.log N ≤ Real.log M / Real.log N ∧
    Real.log M / Real.log N ≤ a + Real.log D / Real.log N := by
  have t := zero_lt_one.trans n
  have w := Real.log_pos n
  have z := Real.rpow_pos_of_pos t a
  have i : 0 < M := pos_of_mul_pos_right (z.trans_le b) d.le
  have x := Real.log_le_log z b
  have y := Real.log_le_log i e
  rw [Real.log_mul d.ne' i.ne',Real.log_rpow t] at x
  rw [Real.log_mul d.ne' z.ne',Real.log_rpow t] at y
  rw [le_div_iff₀ w,div_le_iff₀ w,sub_mul,add_mul,div_mul_cancel₀ _ w.ne']
  constructor <;> linarith

theorem log_limit {A : ℝ → ℕ → Prop} (d : 1 ≤ D)
    (w : ∀ᶠ N : ℝ in atTop, Order (A N) (N^a) D) :
    Tendsto (fun N => Real.log (minimum (A N)) / Real.log N) atTop (𝓝 a) := by
  have z := (tendsto_const_nhds (x:=Real.log D)).div_atTop Real.tendsto_log_atTop
  have p := (eventually_gt_atTop (1:ℝ)).and w
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun N : ℝ => a - Real.log D / Real.log N) atTop (𝓝 a) from
      by simpa using (tendsto_const_nhds (x:=a)).sub z)
    (show Tendsto (fun N : ℝ => a + Real.log D / Real.log N) atTop (𝓝 a) from
      by simpa using (tendsto_const_nhds (x:=a)).add z)
  · filter_upwards [p] with N h
    obtain ⟨_,b,e⟩ := h.2.minimum_bounds
    exact (log_squeeze h.1 (zero_lt_one.trans_le d) b e).1
  filter_upwards [p] with N h
  obtain ⟨_,b,e⟩ := h.2.minimum_bounds
  exact (log_squeeze h.1 (zero_lt_one.trans_le d) b e).2

theorem corollary_limit (m : ℕ) (v : 0 ≤ u) (y : 0 < β)
    (w : (k:ℝ)*u ≤ m) (h : Phase k u β j) :
    Tendsto (fun N : ℝ => Real.log (Mp (k+m) k 1 (1/N) (N^(-1-u)) (N^(-β))) / Real.log N)
      atTop (𝓝 (exponent k m u β j)) :=
  log_limit (A:=fun N : ℝ => Worst (k+m) k 1 (1/N) (N^(-1-u)) (N^(-β)))
    (loss_one k m) (phase_asymptotic m v y w h)

theorem varying_limit (m : ℕ) (v : 0 ≤ u) (l : 0 ≤ ℓ) (y : 0 < β)
    (h : Interval k u ℓ β j) :
    Tendsto (fun N : ℝ => Real.log (Mp (k+m) k (N^ℓ) (1/N) (N^(-1-u)) (N^(-β))) / Real.log N)
      atTop (𝓝 (max 0 (value k m u ℓ β j))) := by
  apply log_limit (A:=fun N : ℝ => Worst (k+m) k (N^ℓ) (1/N) (N^(-1-u)) (N^(-β))) (loss_one k m)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_neg_atTop y).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with N n s
  exact varying_sensitivity m n v l h (le_of_lt s)

end
end Channel.Phases

