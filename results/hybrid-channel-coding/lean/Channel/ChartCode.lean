import Channel.Queries

/-! Composition with a common nonexpanding chart. The prior is pushed
through the feature before choosing the cube code. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {d s m r k M B : ℕ} {L ε δ p C : ℝ} {μ : Measure (Vec d)}
  {P : Problem d s m}

lemma prob_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} (z : IsProbabilityMeasure ν) {f : α → β} (q : Measurable f) :
    IsProbabilityMeasure (ν.map f) := by
  constructor
  rw [Measure.map_apply q MeasurableSet.univ,Set.preimage_univ,measure_univ]

lemma prob_event {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {f : α → β} (q : Measurable f) {E : Set β} (e : MeasurableSet E) :
    ν.real (f ⁻¹' E) = (ν.map f).real E := by
  rw [Measure.real,Measure.real,Measure.map_apply q e]

def join (B M : ℕ) : Fin B × Fin M ≃ Fin (B*M) := finProdFinEquiv

namespace Chart

variable (A : Chart P r B C) (F : RealCode r k M L)

lemma law (q : Prior P μ) : Channel.Prior (μ.map A.feature) := by
  refine ⟨prob_map q.1 A.feature_meas,?_⟩
  rw [ae_iff]
  change μ.map A.feature (unitBox r)ᶜ = 0
  rw [Measure.map_apply A.feature_meas (box_measurable r).compl]
  exact ae_iff.mp (q.2.mono fun x hx => A.mem x hx)

def decode (j : Fin (B*M)) (b : Vec s) (z : Vec k) :=
  let v := (join B M).symm j
  A.combine v.1 b (F.decode v.2 z)

lemma decode_borel (q : Legal F) :
    Measurable (fun z : Fin (B*M) × Vec s × Vec k => A.decode F z.1 z.2.1 z.2.2) := by
  have h : Measurable (fun z : Fin (B*M) × Vec s × Vec k => (join B M).symm z.1) :=
    (show Measurable (join B M).symm from Measurable.of_discrete).comp measurable_fst
  exact A.combine_meas.comp (h.fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (q.decode.comp (h.snd.prodMk (measurable_snd.comp measurable_snd)))))

def code (l : 0 ≤ L) (q : Legal F) : Code P k (B*M) L where
  analog x := F.analog (A.feature x)
  bounded x hx := F.bounded (A.mem x hx)
  speed x hx y hy := (analog_lipschitz F l).dist_le_mul _ (A.mem x hx) _ (A.mem y hy)
    |>.trans (mul_le_mul_of_nonneg_left (A.nonexp x hx y hy) l)
  digital x := join B M (A.index x,F.digital (A.feature x))
  decode := A.decode F
  tag := (show Measurable (join B M) from Measurable.of_discrete).comp
    (A.index_meas.prodMk (q.digital.comp A.feature_meas))
  table := A.decode_borel F q

lemma good (l : 0 ≤ L) (q : Legal F) (c : 0 < C) (u : 0 ≤ ε)
    {x : Vec d} (v : x ∈ P.domain) (g : F.Good (ε/C) δ (A.feature x)) :
    (A.code F l q).Good ε δ x := by
  intro z hz
  have h := (within_dist (div_nonneg u c.le)).mp (g _ hz)
  simp only [code,decode,Equiv.symm_apply_apply]
  exact (A.correct x v _).trans ((mul_le_mul_of_nonneg_left h c.le).trans_eq
    (mul_div_cancel₀ _ c.ne'))

include A

theorem all (l : 0 ≤ L) (c : 0 < C) (u : 0 ≤ ε)
    (w : Channel.AllPoints r k L (ε/C) δ M) : AllPoints P k L ε δ (B*M) := by
  obtain ⟨G,q,g⟩ := w
  exact ⟨A.code G l q,fun x v => A.good G l q c u v (g _ (A.mem x v))⟩

theorem worst (l : 0 ≤ L) (c : 0 < C) (u : 0 ≤ ε)
    (w : Channel.Worst r k L (ε/C) δ p M) : Worst P k L ε δ p (B*M) := by
  intro ν prior
  obtain ⟨G,q,E,b,z,g⟩ := w _ (A.law prior)
  exact ⟨A.code G l q,A.feature ⁻¹' E,A.feature_meas b,(prob_event A.feature_meas b).trans_le z,
    fun x v t => A.good G l q c u v (g _ (A.mem x v) t)⟩

end Chart
end
end Channel.Query

