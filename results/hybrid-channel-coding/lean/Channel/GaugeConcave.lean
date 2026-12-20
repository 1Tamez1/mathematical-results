import Channel.Gauge

/-! The infimum of lines has a monotone concave shape. We check both
endpoints by bounding its increments at every pair of arguments. -/
namespace Channel.Modulus.Gauge
open Set
open scoped Classical
noncomputable section

variable {ω : ℝ → ℝ} {a b c s t : ℝ}

lemma envelope_mono (w : Gauge ω) : MonotoneOn (envelope ω) (Icc 0 1) := by
  intro x hx y _ t
  exact envelope_ge (fun _ v => (w.envelope_le hx.1 v).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (w.slope_nonneg v))))

lemma envelope_concave (w : Gauge ω) : ConcaveOn ℝ (Icc 0 1) (envelope ω) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b u v e
  apply envelope_ge
  intro s q
  simp only [smul_eq_mul]
  have i := add_le_add (mul_le_mul_of_nonneg_left (w.envelope_le hx.1 q) u)
    (mul_le_mul_of_nonneg_left (w.envelope_le hy.1 q) v)
  refine i.trans_eq ?_
  unfold line
  linear_combination ω s * e

lemma chord (w : Gauge ω) (u : 0 ≤ a) (v : a ≤ b) (t : 0 < b) :
    envelope ω b * a ≤ envelope ω a * b := by
  rw [← div_le_iff₀ t]
  apply envelope_ge
  intro s q
  rw [div_le_iff₀ t]
  refine (mul_le_mul_of_nonneg_right (w.envelope_le t.le q) u).trans ?_
  unfold line
  linarith [mul_le_mul_of_nonneg_left v (w.nonneg ⟨q.1.le,q.2⟩)]

lemma subadd (w : Gauge ω) (u : 0 ≤ a) (v : 0 ≤ b) :
    envelope ω (a+b) ≤ envelope ω a + envelope ω b := by
  rcases (add_nonneg u v).eq_or_lt with h|h
  · rw [← h,w.envelope_zero]
    exact add_nonneg (w.envelope_nonneg u) (w.envelope_nonneg v)
  apply le_of_mul_le_mul_right _ h
  linarith [w.chord u (le_add_of_nonneg_right v) h,
    w.chord v (le_add_of_nonneg_left u) h]

lemma increment (w : Gauge ω) (u : a ∈ Icc (0:ℝ) 1) (v : b ∈ Icc (0:ℝ) 1) :
    dist (envelope ω a) (envelope ω b) ≤ envelope ω (dist a b) := by
  have t {x y : ℝ} (f : x ∈ Icc (0:ℝ) 1) (g : y ∈ Icc (0:ℝ) 1) (l : y ≤ x) :
      dist (envelope ω x) (envelope ω y) ≤ envelope ω (dist x y) := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l),
      abs_of_nonneg (sub_nonneg.mpr (w.envelope_mono g f l)),sub_le_iff_le_add]
    simpa only [sub_add_cancel] using w.subadd (sub_nonneg.mpr l) g.1
  rcases le_total b a with h|h
  · exact t u v h
  rw [dist_comm,dist_comm a]
  exact t v u h

lemma envelope_cont (w : Gauge ω) : ContinuousOn (envelope ω) (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx d e
  obtain ⟨t,ht,b⟩ := w.small _ (half_pos e)
  refine ⟨t,ht.1,?_⟩
  intro y hy k
  have u : dist y x ∈ Icc (0:ℝ) 1 := ⟨dist_nonneg,k.le.trans ht.2⟩
  refine ((w.increment hy hx).trans ((w.twice u).trans
    (mul_le_mul_of_nonneg_left (w.mono u ⟨ht.1.le,ht.2⟩ k.le) (by norm_num)))).trans_lt ?_
  linarith

theorem shape (w : Gauge ω) : Shape (normalized ω) := by
  unfold normalized
  rcases w.scale_nonneg.eq_or_lt with h|h
  · simp only [if_pos h.symm]
    exact ⟨rfl,fun _ _ _ _ e => e,continuousOn_id,concaveOn_id (convex_Icc _ _),fun _ _ => le_rfl⟩
  simp only [if_neg h.ne']
  refine ⟨by rw [w.envelope_zero,zero_div],
    fun _ u _ v t => div_le_div_of_nonneg_right (w.envelope_mono u v t) h.le,
    w.envelope_cont.div_const _,⟨convex_Icc _ _,?_⟩,?_⟩
  · intro x hx y hy a b u v e
    rw [smul_eq_mul,smul_eq_mul,← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (w.envelope_concave.2 hx hy u v e) h.le
  intro t ht
  exact (le_div_iff₀' h).mpr (w.floor_line ht.1)

end
end Channel.Modulus.Gauge
