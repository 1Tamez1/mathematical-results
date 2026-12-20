import Channel.SectionHull
import Channel.Observers
import Channel.Randomized

/-! Pointwise correctness with the original seed distribution is
equivalent to one Borel failure certificate on the whole product.
This certificate precedes the source prior. No redesign or change in
the corruption radius, probability bound or alphabet is needed. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] {ρ : Measure Y} [IsFiniteMeasure ρ]
    {S : Set X} {good : Y → X → Prop} {p ε δ L : ℝ} {k r M : ℕ}

def ProductCertificate (S : Set X) (good : Y → X → Prop) (ρ : Measure Y) (p : ℝ) :=
  ∃ E : Set (X × Y), MeasurableSet E ∧
    (∀ x, ρ.real {y | (x,y) ∈ E} ≤ p) ∧
    ∀ x ∈ S, ∀ y, (x,y) ∉ E → good y x

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
lemma ProductCertificate.bound (e : ProductCertificate S good ρ p) :
    ∀ x ∈ S, ρ.real {y | ¬good y x} ≤ p := by
  obtain ⟨E,_,v,w⟩ := e
  intro x h
  exact (measureReal_mono (show {y | ¬good y x} ⊆ {y | (x,y) ∈ E} from
    fun y hy => by_contra fun t => hy (w x h y t))).trans (v x)

lemma product_iff {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {W : Set ((X × Y) × Z)} (v : MeasurableSet W)
    (w : {z : X × Y | z.1 ∈ S ∧ ¬ good z.2 z.1} = Prod.fst '' W) (q : 0 ≤ p) :
    (∀ x ∈ S, ρ.real {y | ¬ good y x} ≤ p) ↔ ProductCertificate S good ρ p := by
  refine ⟨fun h => ?_,ProductCertificate.bound⟩
  let A := {z : X × Y | z.1 ∈ S ∧ ¬good z.2 z.1}
  have j (x) : ρ.real (Hull.fiber A x) ≤ p := by
    by_cases b : x ∈ S
    · simpa only [Hull.fiber,A,Set.mem_setOf,b,true_and] using h x b
    simpa [Hull.fiber,A,b]
  obtain ⟨E,c,e,g⟩ := Hull.projected v w q j
  exact ⟨E,e,g,fun x b y a => by_contra fun u => a (c ⟨b,u⟩)⟩

theorem Observed.product (b : Observed S good k ε δ) (q : 0 ≤ p) :
    (∀ x ∈ S, ρ.real {y | ¬ good y x} ≤ p) ↔ ProductCertificate S good ρ p := by
  let f (z : X × Y) := b.signal z.swap
  let a (z : (X × Y) × Vec k) := b.error (z.1.swap,z.2)
  let W := {v : (X × Y) × Vec k | v.1.1 ∈ S ∧ dist (f v.1) v.2 ≤ δ ∧ ε < a v}
  have m : Measurable f := b.report.comp measurable_swap
  have t : Measurable a := b.check.comp ((measurable_swap.comp measurable_fst).prodMk measurable_snd)
  have e : MeasurableSet W :=
    ((measurable_fst.comp measurable_fst) b.input).inter
      ((measurableSet_le ((m.comp measurable_fst).dist measurable_snd) measurable_const).inter
        (measurableSet_lt measurable_const t))
  apply product_iff e _ q
  ext ⟨x,y⟩
  constructor
  · rintro ⟨u,h⟩
    rw [b.spec y x u] at h
    push_neg at h
    obtain ⟨z,a',t'⟩ := h
    exact ⟨((x,y),z),⟨u,a',t'⟩,rfl⟩
  rintro ⟨⟨⟨x',y'⟩,z⟩,⟨u,h,j⟩,e'⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
  exact ⟨u,fun w => j.not_ge ((b.spec _ _ u).mp w z h)⟩

theorem Joint.product {F : Y → RealCode r k M L} (b : Joint F)
    (u : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) :
    Actual F ρ ε δ p ↔
      ProductCertificate (unitBox r) (fun y x => (F y).Good ε δ x) ρ p :=
  product_iff (b.measurable_witness _ _) (bad_eq F u d) q

omit [StandardBorelSpace X] [StandardBorelSpace Y] [IsFiniteMeasure ρ] in
theorem ProductCertificate.select {ν : Measure X} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (g : ProductCertificate S good ρ p) :
    ∃ (y : Y) (B : Set X), MeasurableSet B ∧ ν.real B ≤ p ∧
      ∀ x ∈ S, x ∉ B → good y x := by
  obtain ⟨E,e,v,h⟩ := g
  obtain ⟨y,B,b,t,w⟩ := select_seed (μ:=ν) (ρ:=ρ) e.nullMeasurableSet
    (Filter.Eventually.of_forall v)
  exact ⟨y,B,b,t,fun x u c => h x u y fun r => c (w x r)⟩

end
end Channel
