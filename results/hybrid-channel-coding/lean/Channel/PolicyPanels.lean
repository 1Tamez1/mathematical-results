import Channel.SectionLimit
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Uniform approximation of a Borel relation from inside by another
Borel relation with closed sections. Section bounds are simultaneous
at all parameter values, including those of prior measure zero. -/
namespace Channel.Selection
open MeasureTheory MeasurableSpace Set Filter Topology Hull
open scoped ENNReal Classical
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MetricSpace Y] [BorelSpace Y] {ρ : Measure Y} [IsFiniteMeasure ρ]
    {S T : Set (X × Y)}

structure Panel (S : Set (X × Y)) : Prop where
  ms : MeasurableSet S
  closed : ∀ x, IsClosed (fiber S x)

def Inner (ρ : Measure Y) (S : Set (X × Y)) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ F, F ⊆ S ∧ Panel F ∧ ∀ x, ρ (fiber (S \ F) x) ≤ ε

omit [BorelSpace Y] [IsFiniteMeasure ρ] in
lemma Panel.inner (h : Panel S) : Inner ρ S := by
  intro ε e
  exact ⟨S,Subset.rfl,h,fun x => by simp [fiber]⟩

omit [BorelSpace Y] in
lemma Panel.switch {F : ℕ → Set (X × Y)} {g : X → ℕ} (a : ∀ n, Panel (F n))
    (h : Measurable g) : Panel {z : X × Y | z ∈ F (g z.1)} := by
  refine ⟨?_,fun x => (a (g x)).closed x⟩
  have v : {z : X × Y | z ∈ F (g z.1)} =
      ⋃ i, (g ∘ Prod.fst) ⁻¹' ({i} : Set ℕ) ∩ F i := by
    ext z
    simp
  rw [v]
  exact MeasurableSet.iUnion fun i =>
    ((h.comp measurable_fst) (measurableSet_singleton i)).inter (a i).ms

omit [BorelSpace Y] in
lemma Panel.iInter {F : ℕ → Set (X × Y)} (a : ∀ n, Panel (F n)) : Panel (⋂ n,F n) := by
  refine ⟨MeasurableSet.iInter fun i => (a i).ms,fun x => ?_⟩
  rw [show fiber (⋂ n,F n) x = ⋂ n,fiber (F n) x by ext; simp [fiber]]
  exact isClosed_iInter (fun n => (a n).closed x)

omit [BorelSpace Y] in
lemma Panel.first {F : ℕ → Set (X × Y)} (a : ∀ n, Panel (F n)) (n : ℕ) :
    Panel (⋃ i ∈ Finset.range n,F i) := by
  refine ⟨MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (a i).ms,fun x => ?_⟩
  rw [show fiber (⋃ i ∈ Finset.range n,F i) x =
    ⋃ i ∈ Finset.range n,fiber (F i) x by ext; simp [fiber]]
  exact isClosed_biUnion_finset (fun i _ => (a i).closed x)

omit [BorelSpace Y] in
lemma Panel.union {F : ℕ → Set (X × Y)} (a : ∀ n, Panel (F n)) :
    Inner ρ (⋃ n,F n) := by
  intro ε e
  let V := (⋃ i,F i)
  let W (n : ℕ) := ⋃ i ∈ Finset.range n, F i
  have b (n) : Panel (W n) := Panel.first a n
  have v : MeasurableSet V := MeasurableSet.iUnion (fun i => (a i).ms)
  have ex (x : X) : ∃ n, ρ (fiber (V \ W n) x) < ε := by
    let D (n : ℕ) := fiber (V \ W n) x
    have d (n) : MeasurableSet (D n) := measurable_prodMk_left (v.diff (b n).ms)
    have t : Antitone D := by
      intro i j h y u
      refine ⟨u.1,fun k => u.2 ?_⟩
      obtain ⟨r,z⟩ := mem_iUnion.mp k
      obtain ⟨w,z⟩ := mem_iUnion.mp z
      exact mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨Finset.range_mono h w,z⟩⟩
    have l := tendsto_measure_iInter_atTop (μ:=ρ) (fun n => (d n).nullMeasurableSet)
      t ⟨0,measure_ne_top ρ _⟩
    have g : (⋂ n, D n) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y h
      obtain ⟨i,u⟩ := mem_iUnion.mp (mem_iInter.mp h 0).1
      exact (mem_iInter.mp h (i+1)).2 (mem_iUnion.mpr
        ⟨i,mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),u⟩⟩)
    rw [g,measure_empty] at l
    exact (l.eventually (gt_mem_nhds e)).exists
  have m := measurable_find ex fun n =>
    measurableSet_lt (measurable_measure_prodMk_left (v.diff (b n).ms)) measurable_const
  refine ⟨_,?_,Panel.switch b m,fun x => (Nat.find_spec (ex x)).le⟩
  intro z h
  obtain ⟨i,u⟩ := mem_iUnion.mp h
  obtain ⟨_,u⟩ := mem_iUnion.mp u
  exact mem_iUnion.mpr ⟨i,u⟩

end
end Channel.Selection
