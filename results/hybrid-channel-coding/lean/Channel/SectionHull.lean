import Channel.SectionLimit
import Channel.SectionCompact

/-! Borel supersets of analytic relations with a given vertical bound.
No exceptional horizontal parameter is needed. The limiting argument
uses a uniform reserve only until the last countable intersection. -/
namespace Channel.Hull
open MeasureTheory PiNat Filter Set
open scoped Classical Topology
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure Y} [IsFiniteMeasure ρ] {p q : ℝ} {S : Set (X × Y)}

lemma tree {f : Seq → X × Y} (h : ¬ Small ρ q (range f)) :
    ∃ w : Seq, ∀ n, ¬ Small ρ q (f '' box (res w n)) := by
  apply all_prefix (P:=fun a => ¬ Small ρ q (f '' box a))
  · simpa [box] using h
  intro a v
  by_contra! e
  apply v
  rw [box_split a,image_iUnion]
  exact Small.increasing (fun _ _ h => image_mono (box_mono a h)) e

section
variable [MetricSpace X] [MetricSpace Y] [OpensMeasurableSpace (X × Y)]
    {f : Seq → X × Y}

omit [IsFiniteMeasure ρ] [MetricSpace X] [MetricSpace Y] [OpensMeasurableSpace (X × Y)] in
lemma large_section (a : MeasurableSet S) (h : ¬ Small ρ q S) :
    ∃ x, q < ρ.real (fiber S x) := by
  by_contra! e
  exact h ⟨S,Subset.rfl,a,e⟩

omit [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace (X × Y)] in
lemma nested_often {A : ℕ → Set (X × Y)} {x : ℕ → X} {z : X} {y : Y}
    {φ : ℕ → ℕ} (a : Antitone A) (c : ∀ i, IsClosed (A i)) (g : StrictMono φ)
    (b : Tendsto (x ∘ φ) atTop (𝓝 z))
    (h : ∃ᶠ i in atTop, (x (φ i),y) ∈ A (φ i)) (n : ℕ) :
    (z,y) ∈ A n := by
  have t := b.prodMk_nhds (tendsto_const_nhds (x:=y))
  apply (c n).mem_of_frequently_of_tendsto _ t
  exact (h.and_eventually (g.tendsto_atTop.eventually (eventually_ge_atTop n))).mono
    fun _ e => a e.2 e.1

theorem range_small (hf : Continuous f) (z : 0 ≤ p)
    (b : ∀ x, ρ.real (fiber (range f) x) ≤ p) : Small ρ p (range f) := by
  apply Small.relax
  intro q h
  by_contra g
  obtain ⟨w,u⟩ := tree g
  let A := shell f w
  have c (i) : IsClosed (A i) := isClosed_closure
  have big (i : ℕ) : ∃ x, q < ρ.real (fiber (A i) x) := by
    refine large_section (c i).measurableSet ?_
    rintro ⟨B,hb,m,t⟩
    exact u i ⟨B,subset_closure.trans hb,m,t⟩
  choose x e using big
  have occ (i) : ∃ y, (x i,y) ∈ A i := by
    by_contra! t
    have d : fiber (A i) (x i) = ∅ := eq_empty_of_forall_notMem t
    have l := e i
    rw [d,measureReal_empty] at l
    exact l.not_ge (z.trans h.le)
  choose y r using occ
  obtain ⟨v,φ,k,t⟩ := shell_cluster (x:=fun i => (x i,y i)) (w:=w) hf r
  let V (i : ℕ) := fiber (A (φ i)) (x (φ i))
  have B (i) : MeasurableSet (V i) := measurable_prodMk_left (c _).measurableSet
  have J := often (ρ:=ρ) B (fun i => (e (φ i)).le)
  refine h.not_ge (le_trans J ((measureReal_mono ?_ (measure_ne_top ρ _)).trans (b (f v).1)))
  intro d hd
  exact shell_limit (w:=w) hf (nested_often (x:=x) (y:=d) (shell_anti f w) c k
    (continuous_fst.tendsto _ |>.comp t) hd)

theorem analytic_small (a : AnalyticSet S) (z : 0 ≤ p)
    (b : ∀ x, ρ.real (fiber S x) ≤ p) : Small ρ p S := by
  rw [AnalyticSet] at a
  rcases a with rfl|⟨f,h,rfl⟩
  · exact ⟨_,Subset.rfl,MeasurableSet.empty,b⟩
  exact range_small h z b

end

theorem projected [StandardBorelSpace X] [StandardBorelSpace Y]
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] {W : Set ((X × Y) × Z)}
    (v : MeasurableSet W) (w : S = Prod.fst '' W) (z : 0 ≤ p)
    (b : ∀ x, ρ.real (fiber S x) ≤ p) : Small ρ p S := by
  letI := upgradeStandardBorel X
  letI := upgradeStandardBorel Y
  letI := TopologicalSpace.metrizableSpaceMetric X
  letI := TopologicalSpace.metrizableSpaceMetric Y
  apply analytic_small _ z b
  rw [w]
  exact v.analyticSet_image measurable_fst

end
end Channel.Hull
