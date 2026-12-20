import Channel.SelectSeed

/-! A common measure-theoretic interface for scalar moduli and queries
with exact side values. The quantified witness is the actual reading. -/
namespace Channel
open MeasureTheory
open scoped Classical
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] {k : ℕ} {S : Set X}
    {ε δ p : ℝ} {ν : Measure X} {ρ : Measure Y}

theorem projected_failure {good : X → Prop} (s : MeasurableSet S)
    {f : X → Vec k} {a : X × Vec k → ℝ}
    (b : Measurable f) (c : Measurable a)
    (g : ∀ x ∈ S, good x ↔ ∀ z, dist (f x) z ≤ δ → a (x,z) ≤ ε)
    (μ : Measure X) [IsFiniteMeasure μ] :
    NullMeasurableSet {x | x ∈ S ∧ ¬good x} μ := by
  let W := {v : X × Vec k | v.1 ∈ S ∧ dist (f v.1) v.2 ≤ δ ∧ ε < a v}
  have e : {x | x ∈ S ∧ ¬good x} = Prod.fst '' W := by
    ext x
    constructor
    · rintro ⟨v,h⟩
      rw [g x v] at h
      push_neg at h
      obtain ⟨z,t,u⟩ := h
      exact ⟨(x,z),⟨v,t,u⟩,rfl⟩
    rintro ⟨⟨x,z⟩,⟨v,t,u⟩,rfl⟩
    exact ⟨v,fun w => u.not_ge ((g x v).mp w z t)⟩
  rw [e]
  apply measurable_projection
  exact (measurable_fst s).inter ((measurableSet_le ((b.comp measurable_fst).dist
    measurable_snd) measurable_const).inter (measurableSet_lt measurable_const c))

structure Observed (S : Set X) (good : Y → X → Prop) (k : ℕ) (ε δ : ℝ) where
  signal : Y × X → Vec k
  error : (Y × X) × Vec k → ℝ
  input : MeasurableSet S
  report : Measurable signal
  check : Measurable error
  spec : ∀ y, ∀ x ∈ S, good y x ↔
    ∀ z, dist (signal (y,x)) z ≤ δ → error ((y,x),z) ≤ ε

namespace Observed
variable {good : Y → X → Prop} (b : Observed S good k ε δ)
include b

omit [StandardBorelSpace X] in
theorem bad_draws (ρ : Measure Y) [IsFiniteMeasure ρ] (x : X) (u : x ∈ S) :
    NullMeasurableSet {y | ¬good y x} ρ := by
  have t := projected_failure (S:=Set.univ) (good:=fun y => good y x)
    MeasurableSet.univ (b.report.comp (measurable_id.prodMk (measurable_const (a:=x))))
    (b.check.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    (fun y _ => b.spec y x u) ρ
  simpa only [Set.mem_univ,true_and] using t

theorem bad_pairs (μ : Measure (X × Y)) [IsFiniteMeasure μ] :
    NullMeasurableSet {v : X × Y | v.1 ∈ S ∧ ¬ good v.2 v.1} μ := by
  apply projected_failure (S:=Prod.fst ⁻¹' S) (good:=fun v : X × Y => good v.2 v.1)
    (measurable_fst b.input) (b.report.comp measurable_swap)
    (b.check.comp ((measurable_swap.comp measurable_fst).prodMk measurable_snd))
    (fun v u => b.spec v.2 v.1 u) μ

theorem select [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (i : ∀ᵐ x ∂ν, x ∈ S) (t : ∀ x ∈ S, ρ.real {y | ¬ good y x} ≤ p) :
    ∃ (y : Y) (E : Set X), MeasurableSet E ∧ ν.real E ≤ p ∧
      ∀ x ∈ S, x ∉ E → good y x := by
  have a : ∀ᵐ x ∂ν, ρ.real {y | x ∈ S ∧ ¬good y x} ≤ p :=
    i.mono fun x hx => (measureReal_mono (fun _ q => q.2)).trans (t x hx)
  obtain ⟨y,E,e,v,g⟩ := select_seed (b.bad_pairs (ν.prod ρ)) a
  exact ⟨y,E,e,v,fun x hx w => by_contra fun q => w (g x ⟨hx,q⟩)⟩

end Observed
end
end Channel
