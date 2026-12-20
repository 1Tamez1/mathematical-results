import Channel.FaceTest
import Channel.Observers

/-! Actual failure on the cube subtype. It is measurable after
completion at every prior. Its outer probability is exactly the least
mass of a Borel failure certificate for this same deterministic code. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {ε δ L p : ℝ} {M k r : ℕ} {ν : Measure (X r)}

def Code.misses (C : Code r k M L) (ε δ : ℝ) := {x | ¬ Good C ε δ x}

lemma Code.report (C : Code r k M L) (l : 0 ≤ L) :
    Measurable (fun x => (C.signal x).val) := by
  have t : LipschitzWith ⟨L,l⟩ C.signal := LipschitzWith.of_dist_le_mul C.speed
  exact measurable_subtype_coe.comp t.continuous.measurable

def Code.relation (C : Code r k M L) (ε δ : ℝ) : Set (X r × Vec k) :=
  {z | ‖z.2‖ ≤ δ ∧ ε < ‖(C.decoder (C.message z.1,(C.signal z.1).val+z.2)).val-z.1.val‖}

lemma Code.relation_borel (C : Code r k M L) (l : 0 ≤ L) (ε δ : ℝ) :
    MeasurableSet (C.relation ε δ) := by
  have t : Measurable (fun z : X r × Vec k =>
      (C.decoder (C.message z.1,(C.signal z.1).val+z.2)).val) :=
    measurable_subtype_coe.comp (C.table.comp ((C.tag.comp measurable_fst).prodMk
      (((C.report l).comp measurable_fst).add measurable_snd)))
  exact (measurableSet_le measurable_snd.norm measurable_const).inter
    (measurableSet_lt measurable_const (t.sub (measurable_subtype_coe.comp measurable_fst)).norm)

lemma Code.projected (C : Code r k M L) (ε δ : ℝ) :
    C.misses ε δ = Prod.fst '' C.relation ε δ := by
  ext x
  constructor
  · intro h
    change ¬ Good C ε δ x at h
    unfold Good at h
    push_neg at h
    obtain ⟨w,u,b⟩ := h
    exact ⟨(x,w),⟨u,b⟩,rfl⟩
  rintro ⟨⟨y,w⟩,⟨u,b⟩,rfl⟩
  exact fun g => b.not_ge (g w u)

theorem Code.completed (C : Code r k M L) (l : 0 ≤ L) (ε δ : ℝ)
    (ν : Measure (X r)) [IsFiniteMeasure ν] :
    NullMeasurableSet (C.misses ε δ) ν := by
  haveI : StandardBorelSpace (X r) := (box_measurable r).standardBorel
  rw [C.projected]
  exact measurable_projection (C.relation_borel l ε δ)

theorem Code.attained (C : Code r k M L) (ε δ : ℝ) (ν : Measure (X r)) [IsFiniteMeasure ν] :
    IsLeast {q | ∃ E, MeasurableSet E ∧ ν.real E = q ∧ ∀ x, x ∉ E → Good C ε δ x}
      (ν.real (C.misses ε δ)) := by
  refine ⟨⟨toMeasurable ν _,measurableSet_toMeasurable ν (C.misses ε δ),?_,?_⟩,?_⟩
  · rw [Measure.real,Measure.real,measure_toMeasurable]
  · exact fun x h => by_contra fun t => h (subset_toMeasurable ν _ t)
  rintro q ⟨E,_,rfl,u⟩
  exact measureReal_mono (fun x h => by_contra fun g => h (u x g))

theorem outer_iff [IsProbabilityMeasure ν] :
    Budget ν k L ε δ p M ↔ ∃ C : Code r k M L, ν.real (C.misses ε δ) ≤ p := by
  constructor
  · rintro ⟨C,G,b,h,g⟩
    refine ⟨C,le_trans (measureReal_mono (show C.misses ε δ ⊆ Gᶜ from
      fun x a t => a (g x t))) ?_⟩
    rw [measureReal_compl b,measureReal_univ_eq_one]
    linarith
  rintro ⟨C,w⟩
  obtain ⟨E,b,h,g⟩ := (C.attained ε δ ν).1
  refine ⟨C,Eᶜ,b.compl,?_,fun x t => g x t⟩
  rw [measureReal_compl b,measureReal_univ_eq_one,h]
  exact sub_le_sub_left w _

lemma Code.ambient (C : Code r k M L) (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    C.misses ε δ = Subtype.val ⁻¹' Failure.actual (C.extend l) ε δ := by
  ext x
  have t : (C.extend l).Good ε δ x.val ↔ Good C ε δ x := by
    rw [good_iff_add _ _ u d]
    simp only [Good,Code.extend,project_fix x.property]
  simp only [misses,Failure.actual,mem_preimage,mem_setOf,x.property,t,true_and]

theorem Code.small (C : Code r k M L) (l : 0 ≤ L) (u : 0 ≤ ε)
    (d : 0 < δ) (h : k ≤ 2) : MeasurableSet (C.misses ε δ) := by
  rw [C.ambient l u d.le]
  exact measurable_subtype_coe (Failure.low_dim h d l (C.legal l) ε)

lemma Code.zero (C : Code r k M L) (l : 0 ≤ L) (ε : ℝ) :
    MeasurableSet (C.misses ε 0) := by
  have t : Measurable (fun x => (C.decoder (C.message x,(C.signal x).val)).val) :=
    measurable_subtype_coe.comp (C.table.comp (C.tag.prodMk (C.report l)))
  have E : C.misses ε 0 = {x | ε < ‖(C.decoder (C.message x,(C.signal x).val)).val-x.val‖} := by
    ext x
    simp [misses,Good,norm_le_zero_iff]
  rw [E]
  exact measurableSet_lt measurable_const (t.sub measurable_subtype_coe).norm

end
end Channel.Domain
