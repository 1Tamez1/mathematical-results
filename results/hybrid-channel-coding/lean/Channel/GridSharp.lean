import Channel.GridOrder

/-! Sharp order of a sufficient resolution in the low-noise,
zero-failure regime. Coarser grids can miss an unbounded price. -/
namespace Channel.Regular
open Presentation.Mesh MeasureTheory
noncomputable section

variable {n r k m : ℕ} {a L ε δ z : ℝ}

theorem fine (r k : ℕ) (g : space n ≤ ε) (u : L*space n ≤ δ)
    (h : Admissible L ε δ z) (d : 0 < δ) :
    rate n r k L ε δ z = riskPrice r k (1/ε) L δ z := by
  have b : noise n L δ = δ := max_eq_left ((min_le_right _ _).trans u)
  have f := risk_one r k ((one_le_div h.acc).mpr h.coarse) L δ z
  rw [rate,b,tol,max_eq_left g,div_self d.ne',one_pow,mul_one,max_eq_right f]

lemma small_scale (k m : ℕ) (b : 0 < k) (v : 0 < m)
    (h : Admissible L ε δ 0) (d : 0 < δ) (e : ε ≤ z) (t : z ≤ 1)
    (f : δ ≤ z*ε) (w : δ ≤ z*(L*space n)) :
    rate n (k+m) k L ε δ 0 ≤ z*(1/ε)^m := by
  let a := noise n L δ
  let s := 1/tol n ε
  have pe := h.acc
  have pz := pe.trans_le e
  have q := (tol_bounds n h.coarse).1
  have ps : 0 ≤ s := (div_pos zero_lt_one q).le
  have pa : 0 < a := d.trans_le (le_max_left _ _)
  have c : s ≤ 1/ε := one_div_le_one_div_of_le pe (le_max_left _ _)
  have g : δ/a ≤ z := by
    rw [div_le_iff₀ pa]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) pz.le)
    rw [mul_min_of_nonneg _ _ pz.le,mul_one]
    exact le_min (f.trans (mul_le_of_le_one_right pz.le h.coarse)) w
  have t₁ : 1 ≤ z*(1/ε)^m := by
    have j : 1 ≤ 1/ε := (one_le_div pe).mpr h.coarse
    calc
      _ = ε*(1/ε) := by rw [mul_one_div,div_self pe.ne']
      _ ≤ z*(1/ε)^m := mul_le_mul e (le_self_pow₀ j v.ne') (by positivity) pz.le
  have t₂ : (δ/a)^k ≤ z := (pow_le_pow_left₀ (by positivity) g k).trans
    (pow_le_of_le_one pz.le t b.ne')
  have j : k < k+m := by omega
  have y : riskPrice (k+m) k s L a 0 =
      max (max 1 (s^m*(s*a)^k)) (s^m) := by
    rw [riskPrice,if_neg b.ne',if_neg pa.ne',if_pos j,add_tsub_cancel_left,price,
      floorPrice,volume_factor,best,if_pos rfl]
  change max 1 (riskPrice (k+m) k s L a 0 * (δ/a)^k) ≤ _
  rw [y,max_mul_of_nonneg _ _ (by positivity),max_mul_of_nonneg _ _ (by positivity),one_mul]
  have v₁ : s^m ≤ (1/ε)^m := pow_le_pow_left₀ ps c m
  have v₂ : (s*δ)^k ≤ z := by
    have i : s*δ ≤ z := (mul_le_mul_of_nonneg_right c d.le).trans (by
      rw [one_div,inv_mul_eq_div,div_le_iff₀ pe]; exact f)
    exact (pow_le_pow_left₀ (by positivity) i k).trans (pow_le_of_le_one pz.le t b.ne')
  rw [mul_assoc,← mul_pow,mul_assoc,mul_div_cancel₀ _ pa.ne']
  refine max_le t₁ (max_le (max_le (t₂.trans (t.trans t₁)) ?_) ?_) <;>
    rw [mul_comm] <;> exact mul_le_mul (by assumption) v₁ (by positivity) pz.le

/-- If the mesh is wider than δ/(z L), z small and the other displayed
hypotheses hold, an alphabet only O(z) times the worst-prior minimum
already suffices on this grid. The implicit factor is dimension-only. -/
theorem sparse (b : 0 < k) (v : 0 < m)
    (h : Admissible L ε δ 0) (d : 0 < δ) (e : ε ≤ z) (t : z ≤ 1)
    (f : δ ≤ z*ε) (w : δ ≤ z*(L*space n)) :
    ∃ D, Trial n (k+m) k L ε δ 0 D ∧ (D:ℝ) ≤
      (upperCost (k+m) k * factor (k+m) k) * z * Mp (k+m) k L ε δ 0 := by
  obtain ⟨D,g,q⟩ := upper n (k+m) k h d
  have x := (least_sizes (k+m) k h).1.2.1
  have j : k < k+m := by omega
  have y : (1/ε)^m ≤ factor (k+m) k * Mp (k+m) k L ε δ 0 := by
    refine le_trans ?_ x
    rw [riskPrice,if_neg b.ne',if_neg d.ne',if_pos j,add_tsub_cancel_left,price,
      best,if_pos rfl]
    exact le_max_right _ _
  have u := zero_le_one.trans (upper_one (k+m) k)
  have p := h.acc.le.trans e
  refine ⟨D,g,q.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left ((small_scale _ _ b v h d e t f w).trans
    (mul_le_mul_of_nonneg_left y p)) u).trans_eq ?_
  ring

end
end Channel.Regular
