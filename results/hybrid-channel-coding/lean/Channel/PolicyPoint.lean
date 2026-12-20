import Channel.PolicyRegular

/-! A positive vertical section contains a measurably chosen point.
First keep closed sections of positive measure and then descend through
shrinking balls. At no stage do we need to test an arbitrary projection. -/
namespace Channel.Selection
open MeasureTheory MeasurableSpace Set Filter Topology Hull TopologicalSpace
open scoped ENNReal Classical
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MetricSpace Y] [BorelSpace Y] {ρ : Measure Y} [IsFiniteMeasure ρ]
    {S T : Set (X × Y)}

def radius (n : ℕ) := (1/2:ℝ)^n

lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

lemma radius_zero : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem positive_panel (h : MeasurableSet S) (u : ∀ x, 0 < ρ (fiber S x)) :
    ∃ F, F ⊆ S ∧ Panel F ∧ ∀ x, 0 < ρ (fiber F x) := by
  let e (n) := ENNReal.ofReal (radius n)
  have z : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (ENNReal.tendsto_ofReal radius_zero)
  choose K c a t using fun i => inner ρ h (e i) (ENNReal.ofReal_pos.mpr (radius_pos i))
  have g (x) : ∃ n, 0 < ρ (fiber (K n) x) := by
    obtain ⟨i,w⟩ := (z.eventually (gt_mem_nhds (u x))).exists
    refine ⟨i,pos_iff_ne_zero.mpr fun b => w.not_ge ?_⟩
    have d : fiber S x ⊆ fiber (S \ K i) x ∪ fiber (K i) x :=
      fun y hy => or_iff_not_imp_right.mpr fun q => ⟨hy,q⟩
    have p := (measure_mono (μ:=ρ) d).trans (measure_union_le _ _)
    rw [b,add_zero] at p
    exact p.trans (t i x)
  have m := measurable_find g fun n =>
    measurableSet_lt measurable_const (measurable_measure_prodMk_left (a n).ms)
  exact ⟨_,fun p hp => c (Nat.find (g p.1)) hp,Panel.switch a m,
    fun x => Nat.find_spec (g x)⟩

variable [SecondCountableTopology Y] [Nonempty Y]

omit [BorelSpace Y] [IsFiniteMeasure ρ] in
lemma positive_ball {V : Set Y} (b : 0 < ρ V) (n : ℕ) :
    ∃ i, 0 < ρ (V ∩ Metric.ball (denseSeq Y i) (radius n)) := by
  by_contra! h
  have t : ρ (⋃ i, V ∩ Metric.ball (denseSeq Y i) (radius n)) = 0 :=
    measure_iUnion_null fun i => nonpos_iff_eq_zero.mp (h i)
  apply b.not_ge
  refine le_trans (measure_mono ?_) t.le
  intro y u
  obtain ⟨i,f⟩ := (denseRange_denseSeq Y).exists_dist_lt y (radius_pos n)
  exact mem_iUnion.mpr ⟨i,u,f⟩

def Active (ρ : Measure Y) (F : Set (X × Y)) (n : ℕ) (g : X → Y) :=
  Measurable g ∧ ∀ x, 0 < ρ (fiber F x ∩ Metric.ball (g x) (radius n))

omit [SecondCountableTopology Y] [Nonempty Y] in
lemma test (ρ : Measure Y) [IsFiniteMeasure ρ] (h : MeasurableSet S) (y : Y) (n : ℕ) :
    MeasurableSet {x | 0 < ρ (fiber S x ∩ Metric.ball y (radius n))} :=
  measurableSet_lt measurable_const (measurable_measure_prodMk_left
    (h.inter (measurable_snd Metric.isOpen_ball.measurableSet)))

lemma start (h : MeasurableSet S) (u : ∀ x, 0 < ρ (fiber S x)) : ∃ g, Active ρ S 0 g := by
  have ex (x) := positive_ball (u x) 0
  have m := measurable_find ex (fun _ => test ρ h _ _)
  have d : Measurable (denseSeq Y) := Measurable.of_discrete
  exact ⟨_,d.comp m,fun x => Nat.find_spec (ex x)⟩

lemma advance (h : MeasurableSet S) (n : ℕ) (a : {g // Active ρ S n g}) :
    ∃ b : {g // Active ρ S (n+1) g}, ∀ x, dist (a.val x) (b.val x) ≤ 2*radius n := by
  let P (x : X) (i : ℕ) :=
    0 < ρ (fiber S x ∩ Metric.ball (denseSeq Y i) (radius (n+1))) ∧
      dist (a.val x) (denseSeq Y i) ≤ 2*radius n
  have ex (x) : ∃ i, P x i := by
    obtain ⟨i,v⟩ := positive_ball (a.property.2 x) (n+1)
    refine ⟨i,v.trans_le (measure_mono fun _ t => ⟨t.1.1,t.2⟩),?_⟩
    obtain ⟨y,⟨_,e⟩,q⟩ := nonempty_of_measure_ne_zero v.ne'
    change dist y (a.val x) < radius n at e
    change dist y (denseSeq Y i) < radius (n+1) at q
    rw [dist_comm] at e
    have t : radius (n+1) = radius n*(1/2) := pow_succ _ _
    linarith [radius_pos n,dist_triangle (a.val x) y (denseSeq Y i)]
  have m (i) : MeasurableSet {x | P x i} :=
    (test ρ h _ _).inter (measurableSet_le (a.property.1.dist measurable_const) measurable_const)
  have d : Measurable (denseSeq Y) := Measurable.of_discrete
  exact ⟨⟨_,d.comp (measurable_find ex m),fun x => (Nat.find_spec (ex x)).1⟩,
    fun x => (Nat.find_spec (ex x)).2⟩

theorem choose_closed [CompleteSpace Y] (h : Panel S) (u : ∀ x, 0 < ρ (fiber S x)) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (x,f x) ∈ S := by
  let T (n) := {g // Active ρ S n g}
  obtain ⟨g,d⟩ := start h.ms u
  let s : ∀ n, T n := Nat.rec (motive:=T) ⟨g,d⟩ fun n a => (advance h.ms n a).choose
  let f (n x) := (s n).val x
  have c (x : X) : CauchySeq (fun n => f n x) :=
    cauchySeq_of_le_geometric (1/2) 2 (by norm_num) fun n => (advance h.ms n (s n)).choose_spec x
  choose v a using fun x => cauchySeq_tendsto_of_complete (c x)
  refine ⟨v,measurable_of_tendsto_metrizable (f:=f) (fun n => (s n).property.1)
    (tendsto_pi_nhds.mpr a),fun x => ?_⟩
  have e (n) : ∃ y ∈ fiber S x, dist (f n x) y ≤ radius n := by
    obtain ⟨y,r,w⟩ := nonempty_of_measure_ne_zero ((s n).property.2 x).ne'
    exact ⟨y,r,by rw [dist_comm]; exact (Metric.mem_ball.mp w).le⟩
  choose y w t using e
  have j : Tendsto (fun n => dist (f n x) (y n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds radius_zero
      (fun _ => dist_nonneg) t
  exact (h.closed x).mem_of_tendsto ((a x).congr_dist j) (Eventually.of_forall w)

end
end Channel.Selection
