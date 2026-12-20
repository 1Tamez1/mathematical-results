import Channel.PolicyOrders

/-! Simultaneous selection is also Borel for weak convergence of priors. -/
namespace Channel.Selection
open MeasureTheory MeasurableSpace Set Filter Topology
open scoped ENNReal Classical
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace Y]

theorem weak (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) ≤ borel (ProbabilityMeasure X) := by
  letI : MeasurableSpace (ProbabilityMeasure X) := borel (ProbabilityMeasure X)
  haveI : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  suffices Measurable (fun ν : ProbabilityMeasure X => ν.toMeasure) from this.comap_le
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
  intro F h
  change IsClosed F at h
  let b (n : ℕ) (μ : ProbabilityMeasure X) := ∫⁻ x, h.apprSeq n x ∂μ.toMeasure
  have v (n) : Continuous (b n) := by
    rw [continuous_iff_continuousAt]
    intro μ
    exact continuousAt_of_tendsto_nhds
      (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp tendsto_id (h.apprSeq n))
  exact measurable_of_tendsto_metrizable (fun n => (v n).measurable)
    (tendsto_pi_nhds.mpr fun μ => HasOuterApproxClosed.tendsto_lintegral_apprSeq h μ.toMeasure)

theorem weak_choice {f : ProbabilityMeasure X → Y} (h : Measurable f) :
    @Measurable _ _ (borel (ProbabilityMeasure X)) _ f :=
  h.mono (weak X) le_rfl

theorem weak_prod (X Z : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X × Z)) ≤
      borel (ProbabilityMeasure X × Z) := by
  letI : MeasurableSpace (ProbabilityMeasure X × Z) := borel (ProbabilityMeasure X × Z)
  have f : Measurable (@Prod.fst (ProbabilityMeasure X) Z) :=
    continuous_fst.borel_measurable.mono le_rfl (weak X)
  have g : Measurable (@Prod.snd (ProbabilityMeasure X) Z) :=
    continuous_snd.borel_measurable.mono le_rfl BorelSpace.measurable_eq.le
  intro S h
  exact f.prodMk g h

end
end Channel.Selection

namespace Channel.Domain
open MeasureTheory Set Presentation.Mesh Hull
noncomputable section

variable {r k M : ℕ} {Y : Type} [MeasurableSpace Y]
    {ρ : Measure Y} {L ε δ p : ℝ} {F : Y → Code r k M L}

theorem Pointwise.weak [StandardBorelSpace Y] [IsProbabilityMeasure ρ] (c : Coupled F)
    (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) (h : Pointwise F ρ ε δ p) :
    let A := ProbabilityMeasure (X r)
    ∃ (g : A → Y) (G : Set (A × X r)),
      @Measurable _ _ (borel A) _ g ∧
      @Measurable _ _ (borel (A × X r)) _ (fun z => (F (g z.1)).signal z.2) ∧
      @Measurable _ _ (borel (A × X r)) _ (fun z => (F (g z.1)).message z.2) ∧
      @Measurable _ _ (borel (A × Fin M × Vec k)) _ (fun z => (F (g z.1)).decoder z.2) ∧
      @MeasurableSet _ (borel (A × X r)) G ∧
      ∀ ν : ProbabilityMeasure (X r), 1-p ≤ ν.toMeasure.real (fiber G ν) ∧
        ∀ x : X r, (ν,x) ∈ G → Good (F (g ν)) ε δ x := by
  obtain ⟨g,b,j,G,m,w⟩ := h.policy c l u d q
  have v := Selection.weak_prod (X r) (X r)
  exact ⟨g,G,Selection.weak_choice b,j.signal.mono v le_rfl,j.tag.mono v le_rfl,
    j.decode.mono (Selection.weak_prod (X r) (Fin M × Vec k)) le_rfl,v _ m,w⟩

end
end Channel.Domain
