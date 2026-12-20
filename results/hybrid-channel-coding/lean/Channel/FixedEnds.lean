import Channel.TagChoice

/-! Changing only the finite message rule after seeing a prior has no
advantage. The same holds for randomness confined to that rule. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {r k m P M : ℕ} {L ε δ p : ℝ}

def FixedEnds (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ (f : X r → X k) (g : Fin M × Vec k → X r),
    ∀ ν : Measure (X r), IsProbabilityMeasure ν →
    ∃ (C : Code r k M L) (G : Set (X r)), C.signal = f ∧ C.decoder = g ∧
      MeasurableSet G ∧ 1-p ≤ ν.real G ∧ ∀ x ∈ G, Good C ε δ x

lemma retag (l : 0 ≤ L) (C : Code r k M L)
    (h : ∀ x, ∃ i, Usable (fun x => (C.signal x).val) id C.decoder ε δ i x) :
    ∃ C' : Code r k M L, C'.signal = C.signal ∧ C'.decoder = C.decoder ∧
      ∀ x, Good C' ε δ x := by
  haveI : StandardBorelSpace (X r) := (box_measurable r).standardBorel
  obtain ⟨t,m,w⟩ := choose_message (C.message (project 0)) MeasurableSet.univ
    measurable_id (C.report l) C.table (fun x _ => h x)
  exact ⟨{ C with message := t,tag := m },rfl,rfl,fun x => w x (Set.mem_univ _)⟩

theorem fixed_ends (l : 0 ≤ L) (q : 0 ≤ p) (e : p < 1) :
    FixedEnds r k L ε δ p M ↔ Everywhere r k L ε δ M := by
  constructor
  · rintro ⟨f,g,h⟩
    obtain ⟨C,_,s,z,_⟩ := h (volumeLaw r) inferInstance
    suffices w : ∀ x, ∃ i, Usable (fun x => (C.signal x).val) id C.decoder ε δ i x by
      obtain ⟨D,_,_,b⟩ := retag l C w
      exact ⟨D,b⟩
    intro x
    obtain ⟨D,G,a,b,m,u,v⟩ := h (Measure.dirac x) inferInstance
    have j : x ∈ G := by
      by_contra y
      rw [Measure.real,Measure.dirac_apply' _ m,Set.indicator_of_notMem y,ENNReal.toReal_zero] at u
      linarith
    refine ⟨D.message x,?_⟩
    rw [s,z,← a,← b]
    exact v x j
  rintro ⟨C,u⟩
  refine ⟨C.signal,C.decoder,fun ν h =>
    ⟨C,Set.univ,rfl,rfl,MeasurableSet.univ,?_,fun x _ => u x⟩⟩
  rw [measureReal_univ_eq_one]
  exact sub_le_self _ q

theorem messages_only {Y : Type} [MeasurableSpace Y]
    {ρ : Measure Y} [IsProbabilityMeasure ρ] {F : Y → Code r k M L}
    (l : 0 ≤ L) (e : p < 1) (w : Pointwise F ρ ε δ p)
    (s : ∀ a b, (F a).signal = (F b).signal) (t : ∀ a b, (F a).decoder = (F b).decoder)
    (a : Y) : ∃ C : Code r k M L, C.signal = (F a).signal ∧ C.decoder = (F a).decoder ∧
      ∀ x, Good C ε δ x := by
  apply retag l (F a)
  intro x
  have b : ∃ y, Good (F y) ε δ x := by
    by_contra! h
    have v := w x
    rw [show {y | ¬Good (F y) ε δ x} = Set.univ from Set.eq_univ_of_forall h,
      measureReal_univ_eq_one] at v
    exact e.not_ge v
  obtain ⟨y,h⟩ := b
  refine ⟨(F y).message x,?_⟩
  rw [s a y,t a y]
  exact h

end
end Channel.Domain
