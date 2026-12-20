import Channel.PinReading

/-! Inside any interval one can choose a Borel copy of Baire space of
zero measure for a given finite law. This puts a non-Borel projection
inside a specified null certificate. -/
namespace Channel.Failure
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {a δ : ℝ}

open Hull

lemma null_embedding (u : 0 < a) (ν : Measure ℝ) [SFinite ν] :
    ∃ f : Seq → ℝ, MeasurableEmbedding f ∧ (∀ x, f x ∈ Icc 0 a) ∧ ν (range f) = 0 := by
  obtain ⟨g,e,v⟩ := embed_small u
  have nc : ¬ Countable (Seq × Seq) := by
    intro h
    have j : Function.Injective (fun w : Seq => (w,w)) :=
      fun _ _ z => congrArg Prod.fst z
    exact uncountable_seq j.countable
  let E := PolishSpace.measurableEquivOfNotCountable nc uncountable_seq
  let f (z w : Seq) := g (E (z,w))
  have b (z) : MeasurableEmbedding (f z) :=
    (e.comp E.measurableEmbedding).comp (MeasurableEmbedding.prodMk_left z
      (MeasurableEmbedding.id (α:=Seq)))
  have S := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=ν)
    (fun z => (b z).measurableSet_range) (by
      intro i j h
      rw [Function.onFun,disjoint_left]
      rintro _ ⟨w,rfl⟩ ⟨y,d⟩
      exact h (congrArg Prod.fst (E.injective (e.injective d.symm))))
  have t : ∃ z, ν (range (f z)) = 0 := by
    by_contra! h
    have c := S.mono (show (univ : Set Seq) ⊆ {z | 0 < ν (range (f z))}
      from fun i _ => pos_iff_ne_zero.mpr (h i))
    have h' := c.to_subtype
    exact uncountable_seq (show Function.Injective (fun i : Seq => (⟨i,mem_univ i⟩ : ↥(univ : Set Seq)))
      from fun _ _ d => congrArg Subtype.val d).countable
  obtain ⟨z,t⟩ := t
  exact ⟨f z,b z,fun w => v _,t⟩

theorem null_rectangle (u : 0 < a) (d : 0 < δ) (ν : Measure ℝ) [SFinite ν] :
    ∃ (T : Set (ℝ × ℝ)) (B : Set ℝ), MeasurableSet T ∧ MeasurableSet B ∧ ν B = 0 ∧
      (∀ z ∈ T, z.1 ∈ Icc 0 a ∧ z.2 ∈ Icc 0 δ) ∧ Prod.fst '' T ⊆ B ∧
      ¬ MeasurableSet (Prod.fst '' T) := by
  obtain ⟨D,c,h⟩ := non_borel
  obtain ⟨f,e,b,z⟩ := null_embedding u ν
  obtain ⟨g,t,v⟩ := embed_small d
  let T := Prod.map f g '' D
  refine ⟨T,range f,(e.prodMap t).measurableSet_image' c.measurableSet,
    e.measurableSet_range,z,?_,?_,fun m => ?_⟩
  · rintro _ ⟨⟨x,y⟩,_,rfl⟩
    exact ⟨b x,v y⟩
  · rintro _ ⟨_,⟨⟨x,y⟩,_,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
  have E : f ⁻¹' (Prod.fst '' T) = Prod.fst '' D := by
    ext x
    constructor
    · rintro ⟨_,⟨⟨y,z⟩,w,rfl⟩,t⟩
      exact ⟨(y,z),w,e.injective t⟩
    rintro ⟨⟨y,z⟩,w,rfl⟩
    exact ⟨_,⟨(y,z),w,rfl⟩,rfl⟩
  exact h (E ▸ e.measurable m)

end
end Channel.Failure
