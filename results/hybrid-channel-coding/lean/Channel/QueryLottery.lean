import Channel.Observers
import Channel.PublicOrders
import Channel.TheoremEight

/-! Public codes on compact domains with exact side values. The joint
signal needs an extension only for specifying product measurability. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {ρ : Measure Y} {r d b m k M B : ℕ}
    {L ε δ p C : ℝ} {P : Problem d b m} {F : Y → Code P k M L}

structure Joint (F : Y → Code P k M L) : Prop where
  analog : ∃ f : Y × Vec d → Vec k, Measurable f ∧
    ∀ y, ∀ x ∈ P.domain, f (y,x) = (F y).analog x
  tag : Measurable (fun v : Y × Vec d => (F v.1).digital v.2)
  decode : Measurable
    (fun v : Y × Fin M × Vec b × Vec k => (F v.1).decode v.2.1 v.2.2.1 v.2.2.2)

def Actual (F : Y → Code P k M L) (ρ : Measure Y) (ε δ p : ℝ) :=
  ∀ x ∈ P.domain, ρ.real {y | ¬ (F y).Good ε δ x} ≤ p

def Lottery (P : Problem d b m) (k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (ρ : Measure Y) (F : Y → Code P k M L),
    IsProbabilityMeasure ρ ∧ Joint F ∧ Actual F ρ ε δ p

lemma Joint.observation (b : Joint F) (v : ContinuousOn P.value P.domain) (u : 0 ≤ δ) (ε : ℝ) :
    Nonempty (Observed P.domain (fun y x => (F y).Good ε δ x) k ε δ) := by
  obtain ⟨f,hm,hf⟩ := b.analog
  let V := P.domain.piecewise P.value (fun _ => 0)
  have e := P.compact.isClosed.measurableSet
  have t : Measurable V := v.measurable_piecewise continuousOn_const e
  have s := P.side.continuous_of_finiteDimensional.measurable
  refine ⟨⟨f,fun z => dist (V z.1.2)
    ((F z.1.1).decode ((F z.1.1).digital z.1.2) (P.side z.1.2) z.2),e,hm,?_,?_⟩⟩
  · have x : Measurable (fun z : (Y × Vec d) × Vec k => z.1.2) :=
      measurable_snd.comp measurable_fst
    exact (t.comp x).dist (b.decode.comp
      ((measurable_fst.comp measurable_fst).prodMk ((b.tag.comp measurable_fst).prodMk
        ((s.comp x).prodMk measurable_snd))))
  intro y x hx
  dsimp only
  rw [hf y x hx,show V x = P.value x from Set.piecewise_eq_of_mem _ _ _ hx]
  simp only [Code.Good,within_dist u]

theorem Joint.sections [StandardBorelSpace Y] (b : Joint F) (v : ContinuousOn P.value P.domain)
    (u : 0 ≤ δ) (ε : ℝ) (ρ : Measure Y) [IsFiniteMeasure ρ] (x : Vec d) (hx : x ∈ P.domain) :
    NullMeasurableSet {y | ¬ (F y).Good ε δ x} ρ :=
  (b.observation v u ε).some.bad_draws ρ x hx

theorem Lottery.worst (v : ContinuousOn P.value P.domain) (u : 0 ≤ δ)
    (g : Lottery P k L ε δ p M) : Worst P k L ε δ p M := by
  obtain ⟨Y,ms,std,ρ,F,pr,b,a⟩ := g
  intro ν prior
  haveI := prior.1
  obtain ⟨w⟩ := b.observation v u ε
  obtain ⟨y,E,m,e,q⟩ := w.select (ν:=ν) (ρ:=ρ) prior.2 a
  exact ⟨F y,E,m,e,q⟩

namespace Chart

variable (A : Chart P r B C) {G : Y → RealCode r k M L}

lemma joint (l : 0 ≤ L) (t : Channel.Joint G) :
    Joint (fun y => A.code (G y) l (t.legal y)) := by
  have z : Measurable (fun u : Y × Vec d => (u.1,A.feature u.2)) :=
    measurable_fst.prodMk (A.feature_meas.comp measurable_snd)
  refine ⟨⟨_,t.analog.comp z,fun y x h => ?_⟩,?_,?_⟩
  · change (G y).analog (clip (A.feature x)) = (G y).analog (A.feature x)
    rw [clip_fixed (A.mem x h)]
  · exact (show Measurable (join B M) from Measurable.of_discrete).comp
      ((A.index_meas.comp measurable_snd).prodMk (t.tag.comp z))
  have a : Measurable (fun v : Y × Fin (B*M) × Vec b × Vec k => (join B M).symm v.2.1) :=
    (show Measurable (join B M).symm from Measurable.of_discrete).comp
      (measurable_fst.comp measurable_snd)
  have w : Measurable (fun v : Y × Fin (B*M) × Vec b × Vec k => v.2.2) :=
    measurable_snd.comp measurable_snd
  exact A.combine_meas.comp (a.fst.prodMk (w.fst.prodMk
    (t.decode.comp (measurable_fst.prodMk (a.snd.prodMk w.snd)))))

include A in
theorem lottery (l : 0 ≤ L) (c : 0 < C) (u : 0 ≤ ε)
    (g : Channel.Lottery r k L (ε/C) δ p M) : Lottery P k L ε δ p (B*M) := by
  obtain ⟨Y,ms,std,ρ,F,pr,b,a⟩ := g
  refine ⟨Y,ms,std,ρ,_,pr,A.joint l b,?_⟩
  intro x hx
  refine le_trans (measureReal_mono ?_) (a _ (A.mem x hx))
  intro i hi h
  exact hi (A.good _ l _ c u hx h)

end Chart
end
end Channel.Query
