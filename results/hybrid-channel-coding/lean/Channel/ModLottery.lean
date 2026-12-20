import Channel.Observers
import Channel.ModFamily
import Channel.FiniteSeed

/-! Public scalar modulus codes with jointly measurable rules. The
event in the definition is the literal failure on some admissible reading. -/
namespace Channel.Modulus
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {ρ : Measure Y} {r M P : ℕ}
    {ω : ℝ → ℝ} {ε δ p : ℝ} {F : Y → Code r M ω}

structure Joint (F : Y → Code r M ω) : Prop where
  analog : Measurable (fun v : Y × Vec r => (F v.1).analog (Query.clip v.2))
  tag : Measurable (fun v : Y × Vec r => (F v.1).digital v.2)
  decode : Measurable (fun v : Y × Fin M × Vec 1 => (F v.1).decode v.2.1 v.2.2)

def Actual (F : Y → Code r M ω) (ρ : Measure Y) (ε δ p : ℝ) :=
  ∀ x, Cube x → ρ.real {y | ¬ (F y).Good ε δ x} ≤ p

def Lottery (r : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) (M : ℕ) :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (ρ : Measure Y) (F : Y → Code r M ω),
    IsProbabilityMeasure ρ ∧ Joint F ∧ Actual F ρ ε δ p

def Joint.observation (b : Joint F) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    Observed (unitBox r) (fun y x => (F y).Good ε δ x) 1 ε δ where
  signal v := (F v.1).analog (Query.clip v.2)
  error v := dist v.1.2 ((F v.1.1).decode ((F v.1.1).digital v.1.2) v.2)
  input := box_measurable r
  report := b.analog
  check := (measurable_snd.comp measurable_fst).dist
    (b.decode.comp ((measurable_fst.comp measurable_fst).prodMk
      ((b.tag.comp measurable_fst).prodMk measurable_snd)))
  spec y x hx := by
    rw [clip_fixed hx]
    simp only [Code.Good,within_dist u,within_dist d]

lemma Joint.sections [StandardBorelSpace Y] (b : Joint F) (u : 0 ≤ ε) (d : 0 ≤ δ)
    (ρ : Measure Y) [IsFiniteMeasure ρ] (x : Vec r) (hx : Cube x) :
    NullMeasurableSet {y | ¬ (F y).Good ε δ x} ρ :=
  (b.observation u d).bad_draws ρ x hx

theorem Lottery.worst (u : 0 ≤ ε) (d : 0 ≤ δ) (g : Lottery r ω ε δ p M) :
    Worst r ω ε δ p M := by
  obtain ⟨Y,ms,std,ρ,F,pr,b,a⟩ := g
  intro ν prior
  haveI := prior.1
  obtain ⟨y,E,w,e,q⟩ := (b.observation u d).select (ν:=ν) (ρ:=ρ) prior.2 a
  exact ⟨F y,E,w,e,q⟩

lemma Joint.finite (s : Shape ω) (F : Fin P → Code r M ω) : Joint F := by
  refine ⟨?_,measurable_from_prod_countable_right (fun i => (F i).tag),
    measurable_from_prod_countable_right (fun i => (F i).table)⟩
  apply measurable_from_prod_countable_right
  intro i
  exact (((F i).control.continuous s).comp_continuous
    (show Continuous (Query.clip (r:=r)) by unfold Query.clip; fun_prop) Query.clip_cube).measurable

lemma Family.lottery (s : Shape ω) (g : Family r ω ε δ p M P) :
    Lottery r ω ε δ p M := by
  obtain ⟨v,F,E,_,q,h⟩ := g
  refine ⟨Fin P,inferInstance,inferInstance,coins P,F,coins_prob v,Joint.finite s F,?_⟩
  intro x hx
  rw [coins_real,div_le_iff₀ (by exact_mod_cast v : (0:ℝ) < P)]
  refine le_trans ?_ (h x hx)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have w : ¬ (F i).Good ε δ x := by
    simpa only [mem_filter,mem_univ,true_and,Set.mem_setOf_eq] using hi
  exact by_contra (fun e => w (q i x hx e))

end
end Channel.Modulus
