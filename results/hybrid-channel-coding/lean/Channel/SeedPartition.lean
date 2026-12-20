import Channel.Prescribed

/-! A finite Borel partition into small sets and singletons. This lets
the same construction handle unequal atomic weights and mixed seed laws. -/
namespace Channel.Seed
open MeasureTheory TopologicalSpace Set
open scoped ENNReal Classical
noncomputable section

variable {ι : Type} [MeasurableSpace ι] {ρ : Measure ι} [IsProbabilityMeasure ρ]
    {a : ℝ}

def Light (ρ : Measure ι) (a : ℝ) (s : Set ι) :=
  ρ.real s ≤ a ∨ ∃ i, s ⊆ {i}

lemma Light.subset {s t : Set ι} (h : Light ρ a s) (v : t ⊆ s) : Light ρ a t := by
  rcases h with q|⟨y,h⟩
  · exact Or.inl ((measureReal_mono v).trans q)
  exact Or.inr ⟨y,v.trans h⟩

lemma capture {s : Set (Set ι)} (c : s.Countable)
    (h : ∀ x, ∃ U ∈ s, x ∈ U) (t : ∀ U ∈ s, MeasurableSet U) (v : 0 < a) :
    ∃ b : Finset s, ρ.real (⋃ i ∈ b, i.val)ᶜ ≤ a := by
  haveI := c.to_subtype
  let f (z : Finset s) := ⋃ i ∈ z, i.val
  have m : Monotone f := fun _ _ e => iUnion₂_mono' (fun i j => ⟨i,e j,Subset.rfl⟩)
  have w : (⋃ z, f z) = univ := by
    refine eq_univ_of_forall (fun x => ?_)
    obtain ⟨U,u,p⟩ := h x
    exact mem_iUnion.mpr ⟨{⟨U,u⟩},mem_iUnion₂.mpr ⟨⟨U,u⟩,by simp,p⟩⟩
  have b : ENNReal.ofReal (1-a) < ⨆ z, ρ (f z) := by
    rw [← m.measure_iUnion,w,measure_univ]
    exact ENNReal.ofReal_lt_one.mpr (by linarith)
  obtain ⟨z,g⟩ := lt_iSup_iff.mp b
  have b' : 1-a < ρ.real (f z) := by
    rcases le_or_gt 0 (1-a) with y|y
    · exact (ENNReal.ofReal_lt_iff_lt_toReal y (measure_ne_top ρ _)).mp g
    exact y.trans_le measureReal_nonneg
  have j : MeasurableSet (f z) := MeasurableSet.biUnion z.countable_toSet fun i _ =>
    t _ i.property
  refine ⟨z,?_⟩
  change ρ.real (f z)ᶜ ≤ a
  rw [measureReal_compl j,measureReal_univ_eq_one]
  linarith

lemma finite_partition [StandardBorelSpace ι] (ρ : Measure ι) [IsProbabilityMeasure ρ]
    (v : 0 < a) :
    ∃ P : ℕ, 0 < P ∧ ∃ f : ι → Fin P, Measurable f ∧ ∀ i, Light ρ a (f ⁻¹' {i}) := by
  letI := upgradeStandardBorel ι
  let A := {x : ι | 0 < ρ {x}}
  have ac : A.Countable := by
    simpa only [A,id_eq] using (Measure.countable_meas_level_set_pos (μ:=ρ)
      (measurable_id (α:=ι)))
  let s := {U ∈ countableBasis ι | ρ U < ENNReal.ofReal a} ∪ ((fun x => {x}) '' A)
  have c : s.Countable :=
    ((countable_countableBasis ι).mono (sep_subset _ _)).union (ac.image _)
  have g (x : ι) : ∃ U ∈ s, x ∈ U := by
    by_cases h : x ∈ A
    · exact ⟨{x},Or.inr ⟨x,h,rfl⟩,rfl⟩
    have e : ρ {x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
    obtain ⟨U,u,w,p⟩ := Set.exists_isOpen_lt_of_lt {x} (ENNReal.ofReal a)
      (by rw [e]; exact ENNReal.ofReal_pos.mpr v)
    obtain ⟨W,b,t,q⟩ := (isBasis_countableBasis ι).exists_subset_of_mem_open
      (singleton_subset_iff.mp u) w
    exact ⟨W,Or.inl ⟨b,(measure_mono q).trans_lt p⟩,t⟩
  have d (U) (w : U ∈ s) : MeasurableSet U ∧ Light ρ a U := by
    rcases w with ⟨b,y⟩|⟨x,_,rfl⟩
    · exact ⟨((isBasis_countableBasis ι).isOpen b).measurableSet,
        Or.inl ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ρ _)).mp y).le⟩
    exact ⟨measurableSet_singleton _,Or.inr ⟨x,Subset.rfl⟩⟩
  obtain ⟨b,y⟩ := capture (ρ:=ρ) c g (fun U w => (d U w).1) v
  let D : Option b → Set ι
    | none => (⋃ i ∈ b, i.val)ᶜ
    | some i => i.val.val
  have w : MeasurableSet (⋃ i ∈ b, i.val) :=
    MeasurableSet.biUnion b.countable_toSet fun i _ => (d _ i.property).1
  have q (i) : MeasurableSet (D i) ∧ Light ρ a (D i) := by
    cases i with
    | none => exact ⟨w.compl,Or.inl y⟩
    | some i => exact d _ i.val.property
  obtain ⟨f,z,m⟩ := Query.label_exists D (fun i => (q i).1)
  refine ⟨_,Fintype.card_pos,f,z,fun i => (q ((Fintype.equivFin _).symm i)).2.subset ?_⟩
  intro x hx
  have hx' : f x = i := hx
  rw [← hx']
  apply m
  by_cases t : x ∈ (⋃ i ∈ b, i.val)
  · obtain ⟨j,l,n⟩ := mem_iUnion₂.mp t
    exact ⟨some ⟨j,l⟩,n⟩
  exact ⟨none,t⟩

end
end Channel.Seed
