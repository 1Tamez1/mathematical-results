import Channel.FixedEnds

/-! Construct a Borel point of a closed set from measurable tests
of meeting closed balls. Successive approximants move by a summable amount. -/
namespace Channel.Fixed
open MeasureTheory Presentation.Mesh Domain Topology Filter TopologicalSpace
open scoped Classical
noncomputable section

variable {A H : Type} [MeasurableSpace A] [MetricSpace H] [CompactSpace H]
    [Nonempty H] [MeasurableSpace H] [BorelSpace H] {V : A → Set H}

def scale (n : ℕ) : ℝ := (1/2:ℝ)^n

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma scale_limit : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def Meets (V : A → Set H) (c : H) (t : ℝ) :=
  {z | ∃ x ∈ V z, dist c x ≤ t}

def Approx (V : A → Set H) (n : ℕ) (g : A → H) :=
  Measurable g ∧ ∀ z, z ∈ Meets V (g z) (scale n)

omit [BorelSpace H] in
lemma first (b : ∀ c t, MeasurableSet (Meets V c t)) (u : ∀ z, (V z).Nonempty) :
    ∃ g, Approx V 0 g := by
  let P (z : A) (i : ℕ) := z ∈ Meets V (denseSeq H i) (scale 0)
  have ex (z : A) : ∃ i, P z i := by
    obtain ⟨x,h⟩ := u z
    obtain ⟨i,t⟩ := (denseRange_denseSeq H).exists_dist_lt x (scale_pos 0)
    exact ⟨i,x,h,by rw [dist_comm]; exact t.le⟩
  have n := measurable_find ex (fun _ => b _ _)
  have m : Measurable (denseSeq H) := Measurable.of_discrete
  exact ⟨_,m.comp n,fun z => Nat.find_spec (ex z)⟩

lemma advance (b : ∀ c t, MeasurableSet (Meets V c t)) (n : ℕ)
    (s : {g // Approx V n g}) :
    ∃ t : {g // Approx V (n+1) g}, ∀ z, dist (s.val z) (t.val z) ≤ 2*scale n := by
  let P (z : A) (i : ℕ) :=
    z ∈ Meets V (denseSeq H i) (scale (n+1)) ∧ dist (s.val z) (denseSeq H i) ≤ 2*scale n
  have ex (z : A) : ∃ i, P z i := by
    obtain ⟨x,h,e⟩ := s.property.2 z
    obtain ⟨i,t⟩ := (denseRange_denseSeq H).exists_dist_lt x (scale_pos (n+1))
    refine ⟨i,⟨x,h,by rw [dist_comm]; exact t.le⟩,(dist_triangle _ x _).trans ?_⟩
    have q : scale (n+1) = scale n*(1/2) := pow_succ _ _
    linarith [scale_pos n]
  have m (i : ℕ) : MeasurableSet {z | P z i} := (b _ _).inter
    (measurableSet_le (s.property.1.dist measurable_const) measurable_const)
  have d : Measurable (denseSeq H) := Measurable.of_discrete
  exact ⟨⟨_,d.comp (measurable_find ex m),fun z => (Nat.find_spec (ex z)).1⟩,
    fun z => (Nat.find_spec (ex z)).2⟩

theorem closed_choice (c : ∀ z, IsClosed (V z)) (b : ∀ x t, MeasurableSet (Meets V x t))
    (u : ∀ z, (V z).Nonempty) : ∃ g : A → H, Measurable g ∧ ∀ z, g z ∈ V z := by
  let T (n) := {g // Approx V n g}
  obtain ⟨g,d⟩ := first b u
  let s : ∀ n, T n := Nat.rec (motive:=T) ⟨g,d⟩ fun n a => (advance b n a).choose
  let f (n z) := (s n).val z
  have h (z : A) : CauchySeq (fun n => f n z) :=
    cauchySeq_of_le_geometric (1/2) 2 (by norm_num) fun n => (advance b n (s n)).choose_spec z
  choose v a using fun z => cauchySeq_tendsto_of_complete (h z)
  refine ⟨v,measurable_of_tendsto_metrizable (f:=f) (fun n => (s n).property.1)
    (tendsto_pi_nhds.mpr a),fun z => ?_⟩
  have e (n) : ∃ x ∈ V z, dist (f n z) x ≤ scale n := (s n).property.2 z
  choose x w t using e
  have j : Tendsto (fun n => dist (f n z) (x n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds scale_limit
      (fun _ => dist_nonneg) t
  exact (c z).mem_of_tendsto ((a z).congr_dist j) (Eventually.of_forall w)

end
end Channel.Fixed
