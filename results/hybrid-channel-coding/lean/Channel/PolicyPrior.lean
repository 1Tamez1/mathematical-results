import Channel.PolicySelect
import Channel.ReaderTest

/-! A single measurable rule for choosing an original seed for each
Borel prior. The probability-measure space carries the evaluation
sigma algebra. Good sets and all the resulting rules are joint. -/
namespace Channel
open MeasureTheory Set Hull
open scoped ENNReal Classical
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {ρ : Measure Y} {p ε δ L : ℝ}

theorem ProductCertificate.policy {X : Type} [MeasurableSpace X] {S : Set X}
    {good : Y → X → Prop} [StandardBorelSpace Y] [IsProbabilityMeasure ρ]
    (a : ProductCertificate S good ρ p) :
    ∃ (g : ProbabilityMeasure X → Y) (G : Set (ProbabilityMeasure X × X)),
      Measurable g ∧ MeasurableSet G ∧ ∀ ν : ProbabilityMeasure X,
        1-p ≤ ν.toMeasure.real (fiber G ν) ∧ ∀ x ∈ S, (ν,x) ∈ G → good (g ν) x := by
  obtain ⟨E,m,v,h⟩ := a
  obtain ⟨g,b,u⟩ := Selection.policy ρ m
  let G := {z : ProbabilityMeasure X × X | (z.2,g z.1) ∉ E}
  have j : MeasurableSet G := (measurable_snd.prodMk (b.comp measurable_fst)) m.compl
  refine ⟨g,G,b,j,fun ν => ⟨?_,fun x w z => h x w (g ν) z⟩⟩
  have t : (∫ x,ρ.real (fiber E x) ∂ν.toMeasure) ≤ p := by
    have d := integral_mono_of_nonneg (μ:=ν.toMeasure) (f:=fun x => ρ.real (fiber E x))
      (Filter.Eventually.of_forall (fun _ => measureReal_nonneg)) (integrable_const p)
      (Filter.Eventually.of_forall v)
    rwa [integral_const,measureReal_univ_eq_one,one_smul] at d
  change 1-p ≤ ν.toMeasure.real {x | (x,g ν) ∈ E}ᶜ
  have s : MeasurableSet {x | (x,g ν) ∈ E} := measurable_prodMk_right m
  rw [measureReal_compl s,measureReal_univ_eq_one]
  exact sub_le_sub_left ((u ν).trans t) _

namespace Domain
variable {r k M : ℕ} {F : Y → Code r k M L}

def UsesLaws (C : ProbabilityMeasure (X r) → Code r k M L) (ε δ p : ℝ) :=
  Coupled C ∧ ∃ G : Set (ProbabilityMeasure (X r) × X r), MeasurableSet G ∧
    ∀ ν : ProbabilityMeasure (X r), 1-p ≤ ν.toMeasure.real (fiber G ν) ∧
      ∀ x : X r, (ν,x) ∈ G → Good (C ν) ε δ x

lemma Coupled.change {A : Type} [MeasurableSpace A] {f : A → Y}
    (c : Coupled F) (m : Measurable f) : Coupled (fun a => F (f a)) :=
  ⟨c.signal.comp ((m.comp measurable_fst).prodMk measurable_snd),
    c.tag.comp ((m.comp measurable_fst).prodMk measurable_snd),
    c.decode.comp ((m.comp measurable_fst).prodMk measurable_snd)⟩

theorem Pointwise.policy [StandardBorelSpace Y] [IsProbabilityMeasure ρ] (c : Coupled F)
    (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) (h : Pointwise F ρ ε δ p) :
    ∃ g : ProbabilityMeasure (X r) → Y, Measurable g ∧
      UsesLaws (fun ν => F (g ν)) ε δ p := by
  obtain ⟨g,G,b,m,w⟩ := ((c.product l u d q).mp h).policy
  exact ⟨g,b,c.change b,G,m,fun ν => ⟨(w ν).1,fun x => (w ν).2 x (mem_univ _)⟩⟩

end Domain
end
end Channel
