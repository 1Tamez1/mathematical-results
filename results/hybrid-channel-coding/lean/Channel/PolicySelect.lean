import Channel.PolicyPoint

/-! Simultaneous selection under a probability law. Both the chosen
seed and its exceptional-set certificate are measurable in the prior. -/
namespace Channel.Selection
open MeasureTheory MeasurableSpace Set Filter Topology Hull
open scoped ENNReal Classical
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure Y} {S : Set (X × Y)}

theorem positive [StandardBorelSpace Y] [IsProbabilityMeasure ρ]
    (h : MeasurableSet S) (u : ∀ x, 0 < ρ (fiber S x)) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (x,f x) ∈ S := by
  letI := upgradeStandardBorel Y
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  haveI : Nonempty Y := (nonempty_of_measure_ne_zero
    (by simp : ρ univ ≠ 0)).to_subtype.map Subtype.val
  obtain ⟨F,c,a,t⟩ := positive_panel h u
  obtain ⟨f,m,g⟩ := choose_closed a t
  exact ⟨f,m,fun x => c (g x)⟩

theorem at_most_mean [StandardBorelSpace Y] [IsProbabilityMeasure ρ]
    {f : X × Y → ℝ} (h : Measurable f) (t : ∀ x, Integrable (fun y => f (x,y)) ρ) :
    ∃ g : X → Y, Measurable g ∧ ∀ x, f (x,g x) ≤ ∫ y,f (x,y) ∂ρ := by
  let J (x : X) := ∫ y,f (x,y) ∂ρ
  have m : Measurable J := h.stronglyMeasurable.integral_prod_right'.measurable
  let S := {z : X × Y | f z ≤ J z.1}
  have u (x) : 0 < ρ (fiber S x) := by
    refine pos_iff_ne_zero.mpr fun b => ?_
    obtain ⟨y,d,w⟩ := exists_notMem_null_le_integral (t x) b
    exact d w
  exact positive (measurableSet_le h (m.comp measurable_fst)) u

def risk (S : Set (X × Y)) (q : ProbabilityMeasure X × Y) :=
  q.1.toMeasure.real {x | (x,q.2) ∈ S}

theorem risk_meas (h : MeasurableSet S) : Measurable (risk S) := by
  let point (y : Y) : ProbabilityMeasure Y := ⟨Measure.dirac y,by infer_instance⟩
  have a : Measurable point := Measure.measurable_dirac.subtype_mk
  have v := ProbabilityMeasure.measurable_fun_prod (α:=X) (β:=Y)
  have w : Measurable (fun z : ProbabilityMeasure X × Y =>
      z.1.toMeasure.prod (Measure.dirac z.2)) :=
    v.comp (measurable_fst.prodMk (a.comp measurable_snd))
  have b := ((Measure.measurable_coe h).comp w).ennreal_toReal
  convert b using 1
  funext z
  simp only [risk,Measure.real,Function.comp_apply,Measure.prod_dirac,
    Measure.map_apply measurable_prodMk_right h]
  rfl

theorem costs [IsProbabilityMeasure ρ] (h : MeasurableSet S) (ν : ProbabilityMeasure X) :
    Integrable (fun y => risk S (ν,y)) ρ ∧
      (∫ y,risk S (ν,y) ∂ρ) = ∫ x,ρ.real (fiber S x) ∂ν.toMeasure := by
  let f := S.indicator (1 : X × Y → ℝ)
  have it : Integrable f (ν.toMeasure.prod ρ) := (integrable_const (1:ℝ)).indicator h
  have a : (fun y => risk S (ν,y)) = (fun y => ∫ x, f (x,y) ∂ν.toMeasure) := by
    funext y
    have m : MeasurableSet {x | (x,y) ∈ S} := measurable_prodMk_right h
    simpa only [f,indicator_apply,mem_setOf_eq,Pi.one_apply,risk] using
      (integral_indicator_one (μ:=ν.toMeasure) m).symm
  have b : (fun x => ρ.real (fiber S x)) = (fun x => ∫ y, f (x,y) ∂ρ) := by
    funext x
    have m : MeasurableSet (fiber S x) := measurable_prodMk_left h
    simpa only [f,indicator_apply,mem_setOf_eq,Pi.one_apply,fiber] using
      (integral_indicator_one (μ:=ρ) m).symm
  rw [a,b]
  exact ⟨it.integral_prod_right,(integral_prod_symm _ it).symm.trans (integral_prod _ it)⟩

/-- One selector for all priors. The bound is the actual mean cost
of the given relation, even when it depends on the prior. -/
theorem policy [StandardBorelSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (h : MeasurableSet S) :
    ∃ g : ProbabilityMeasure X → Y, Measurable g ∧
      ∀ ν : ProbabilityMeasure X, ν.toMeasure.real {x | (x,g ν) ∈ S} ≤ ∫ x,ρ.real (fiber S x) ∂ν.toMeasure := by
  obtain ⟨g,b,u⟩ := at_most_mean (risk_meas h) (fun ν => (costs (ρ:=ρ) h ν).1)
  exact ⟨g,b,fun ν => (u ν).trans_eq (costs (ρ:=ρ) h ν).2⟩

end
end Channel.Selection
