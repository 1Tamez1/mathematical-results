import Channel.AnalyticHull
import Channel.Problem
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Average

/-! Selection under arbitrary probability laws, even from a failure
relation measurable only in the completion of their product. -/
namespace Channel
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ρ : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {p : ℝ} {S : Set (X × Y)}

theorem select_seed (s : NullMeasurableSet S (μ.prod ρ))
    (h : ∀ᵐ x ∂μ, ρ.real {y | (x,y) ∈ S} ≤ p) :
    ∃ (y : Y) (E : Set X), MeasurableSet E ∧ μ.real E ≤ p ∧
      ∀ x, (x,y) ∈ S → x ∈ E := by
  obtain ⟨B,sub,b,e⟩ := s.exists_measurable_superset_ae_eq
  let f := B.indicator (1 : X × Y → ℝ)
  have it : Integrable f (μ.prod ρ) := (integrable_const (1:ℝ)).indicator b
  have t : ∀ᵐ x ∂μ, ∫ y, f (x,y) ∂ρ ≤ p := by
    filter_upwards [Measure.ae_ae_of_ae_prod e,h] with x a g
    have q : ∫ y, f (x,y) ∂ρ = ρ.real {y | (x,y) ∈ B} := by
      have m : MeasurableSet {y | (x,y) ∈ B} := measurable_prodMk_left b
      simpa only [f,indicator_apply,mem_setOf_eq,Pi.one_apply] using
        (integral_indicator_one (μ:=ρ) m)
    rw [q,measureReal_congr (show {y | (x,y) ∈ B} =ᵐ[ρ] {y | (x,y) ∈ S} from a)]
    exact g
  have bound := integral_mono_ae it.integral_prod_left (integrable_const p) t
  rw [← integral_prod _ it,integral_prod_symm _ it,integral_const,
    measureReal_univ_eq_one,one_smul] at bound
  obtain ⟨y,v⟩ := exists_le_integral it.integral_prod_right
  have m : MeasurableSet {x | (x,y) ∈ B} := measurable_prodMk_right b
  refine ⟨y,_,m,?_,fun _ a => sub a⟩
  rw [← integral_indicator_one m]
  simpa only [f,indicator_apply,mem_setOf_eq,Pi.one_apply] using v.trans bound

/-- Sufficient generality for a standard Borel public seed and an
arbitrary Borel relation witnessed by a noise vector. -/
lemma measurable_projection {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    [StandardBorelSpace X] {ν : Measure X} [IsFiniteMeasure ν] {A : Set (X × Z)}
    (m : MeasurableSet A) : NullMeasurableSet (Prod.fst '' A) ν := by
  letI := upgradeStandardBorel X
  exact Hull.analytic_measurable (m.analyticSet_image measurable_fst)

end
end Channel
