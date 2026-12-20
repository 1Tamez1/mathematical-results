import Channel.GaugeChain

/-! The effective small-scale slope is the infimum over all shorter
lengths. This detects divergence without assuming that a finite limiting
slope exists in the other case. -/
namespace Channel.Modulus.Gauge
open Set Filter
open scoped Classical Topology
noncomputable section

variable {ω : ℝ → ℝ} {a b s t : ℝ}

def lowerSlope (ω : ℝ → ℝ) (t : ℝ) := sInf (slope ω '' Ioc (0:ℝ) t)

lemma lowerSlope_ge (p : 0 < t) (h : ∀ s ∈ Ioc (0:ℝ) t, a ≤ slope ω s) :
    a ≤ lowerSlope ω t := by
  refine le_csInf ⟨_,t,⟨p,le_rfl⟩,rfl⟩ ?_
  rintro _ ⟨s,v,rfl⟩
  exact h _ v

lemma lowerSlope_le (w : Gauge ω) (u : t ≤ 1) (v : s ∈ Ioc (0:ℝ) t) :
    lowerSlope ω t ≤ slope ω s := by
  refine csInf_le ⟨0,?_⟩ ⟨s,v,rfl⟩
  rintro _ ⟨a,e,rfl⟩
  exact w.slope_nonneg ⟨e.1,e.2.trans u⟩

theorem estimate (w : Gauge ω) (u : t ∈ Ioc (0:ℝ) 1) :
    t * lowerSlope ω t ≤ envelope ω t ∧ envelope ω t ≤ 2 * t * lowerSlope ω t := by
  have h := u.1
  constructor
  · apply envelope_ge
    intro s v
    rcases le_total s t with e|e
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (w.lowerSlope_le u.2 ⟨v.1,e⟩) h.le).trans
        (le_add_of_nonneg_left (w.nonneg ⟨v.1.le,v.2⟩))
    have q := (le_div_iff₀' h).mp (w.lowerSlope_le u.2 (show t ∈ Ioc (0:ℝ) t from ⟨h,le_rfl⟩))
    exact (q.trans (w.mono ⟨h.le,u.2⟩ ⟨v.1.le,v.2⟩ e)).trans
      (le_add_of_nonneg_right (mul_nonneg (w.slope_nonneg v) h.le))
  rw [← div_le_iff₀' (by positivity : 0 < 2*t)]
  apply lowerSlope_ge h
  intro s v
  have y : s ∈ Ioc (0:ℝ) 1 := ⟨v.1,v.2.trans u.2⟩
  have q : ω s ≤ slope ω s * t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left v.2 (w.slope_nonneg y))
    rw [slope,div_mul_cancel₀ _ v.1.ne']
  rw [div_le_iff₀' (by positivity : 0 < 2*t)]
  have g := w.envelope_le h.le y
  unfold line at g
  linarith

lemma steep_small (f : Steep ω) (b : ℝ) :
    ∃ t ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioc (0:ℝ) t, b ≤ slope ω s := by
  obtain ⟨d,h,q⟩ := Metric.mem_nhdsWithin_iff.mp (tendsto_atTop.mp f b)
  refine ⟨min 1 (d/2),⟨by positivity,min_le_left _ _⟩,?_⟩
  intro s v
  apply q
  refine ⟨Metric.mem_ball.mpr ?_,v.1⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos v.1]
  exact (v.2.trans (min_le_right _ _)).trans_lt (half_lt_self h)

theorem steep_pos (w : Gauge ω) (f : Steep ω) : 0 < scale ω := by
  obtain ⟨t,v,q⟩ := steep_small f 1
  have g := (one_le_div v.1).mp (q t ⟨v.1,le_rfl⟩)
  refine lt_min zero_lt_one (v.1.trans_le (bottom_ge ?_))
  intro s y
  rcases le_total s t with h|h
  · exact v.2.trans (q _ ⟨y.1,h⟩)
  exact (le_div_iff₀ y.1).mpr ((mul_le_of_le_one_right v.1.le y.2).trans
    (g.trans (w.mono ⟨v.1.le,v.2⟩ ⟨y.1.le,y.2⟩ h)))

theorem steep_iff (w : Gauge ω) (h : 0 < scale ω) :
    Steep (normalized ω) ↔ Steep ω := by
  constructor
  · intro j
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
      tendsto_atTop.mp j (2*b/scale ω)] with t v q
    rw [slope,normalized,if_neg h.ne',le_div_iff₀ v.1,div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right h] at q
    rw [slope,le_div_iff₀ v.1]
    have z := w.twice (show t ∈ Icc (0:ℝ) 1 from ⟨v.1.le,v.2⟩)
    linarith
  intro j
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨u,v,q⟩ := steep_small j (b * scale ω)
  filter_upwards [Ioc_mem_nhdsGT v.1] with t y
  have g := lowerSlope_ge y.1 (fun s a => q _ ⟨a.1,a.2.trans y.2⟩)
  have f := (mul_le_mul_of_nonneg_left g y.1.le).trans
    (w.estimate ⟨y.1,y.2.trans v.2⟩).1
  rw [slope,normalized,if_neg h.ne',le_div_iff₀ y.1,le_div_iff₀ h]
  linarith

theorem finite_iff (w : Gauge ω) (h : 0 < scale ω) :
    FiniteSlope (normalized ω) ↔ ¬ Steep ω := by
  rw [← w.steep_iff h]
  constructor
  · rintro ⟨l,v⟩ g
    exact not_tendsto_nhds_of_tendsto_atTop g _ v
  intro d
  exact (dichotomy w.shape).resolve_right d

end
end Channel.Modulus.Gauge
