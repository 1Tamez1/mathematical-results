import Channel.SelectSeed

/-! A closed subset of a pair of Baire spaces with a projection
which is not Borel. A sequence of natural numbers selects the basic
opens excluded from a closed set. Diagonalization rules out a Borel
domain for this relation. -/
namespace Channel.Failure
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

open TopologicalSpace Hull

abbrev Basis := ↥(countableBasis (Seq × Seq))

def avoids (i : Basis → ℕ) (c : Seq) (z : Seq × Seq) :=
  ∀ b : Basis, c (i b) = 0 ∨ z ∉ b.val

lemma avoid_code {i : Basis → ℕ} (e : Function.Injective i) {T : Set (Seq × Seq)}
    (v : IsClosed T) : ∃ c : Seq, ∀ z, avoids i c z ↔ z ∈ T := by
  let c (n : ℕ) := if ∃ b : Basis, i b = n ∧ b.val ⊆ Tᶜ then 1 else 0
  refine ⟨c,fun z => ⟨fun h => ?_,fun h b => ?_⟩⟩
  · by_contra g
    obtain ⟨s,u,w,q⟩ := (isBasis_countableBasis (Seq × Seq)).exists_subset_of_mem_open
      (show z ∈ Tᶜ from g) v.isOpen_compl
    let b : Basis := ⟨s,u⟩
    have t := (h b).resolve_right (not_not.mpr w)
    rw [show c (i b) = 1 from if_pos ⟨b,rfl,q⟩] at t
    contradiction
  by_cases a : z ∈ b.val
  · left
    refine if_neg ?_
    rintro ⟨t,f,g⟩
    rw [e f] at g
    exact g a h
  exact Or.inr a

def diagonal (i : Basis → ℕ) : Set (Seq × Seq) := {z | avoids i z.1 z}

lemma diagonal_closed (i : Basis → ℕ) : IsClosed (diagonal i) := by
  have E : diagonal i = ⋂ b : Basis, {z : Seq × Seq | z.1 (i b) = 0} ∪ b.valᶜ := by
    ext z
    simp [diagonal,avoids]
  rw [E]
  apply isClosed_iInter
  intro b
  exact (isClosed_eq ((continuous_apply _).comp continuous_fst) continuous_const).union
    ((isBasis_countableBasis _).isOpen b.property).isClosed_compl

lemma closed_projection {A : Set Seq} (v : MeasurableSet A) :
    ∃ T : Set (Seq × Seq), IsClosed T ∧ Prod.fst '' T = A := by
  have h := v.analyticSet
  rw [AnalyticSet] at h
  rcases h with rfl|⟨f,c,rfl⟩
  · exact ⟨∅,isClosed_empty,image_empty _⟩
  refine ⟨{z | z.1 = f z.2},isClosed_eq continuous_fst (c.comp continuous_snd),?_⟩
  ext x
  constructor
  · rintro ⟨⟨y,z⟩,q,rfl⟩
    exact ⟨z,Eq.symm q⟩
  rintro ⟨y,rfl⟩
  exact ⟨(f y,y),rfl,rfl⟩

theorem non_borel :
    ∃ D : Set (Seq × Seq), IsClosed D ∧ ¬ MeasurableSet (Prod.fst '' D) := by
  haveI : Countable Basis := (countable_countableBasis _).to_subtype
  obtain ⟨i,e⟩ := Countable.exists_injective_nat Basis
  refine ⟨diagonal i,diagonal_closed _,fun h => ?_⟩
  obtain ⟨T,g,t⟩ := closed_projection h.compl
  obtain ⟨c,a⟩ := avoid_code e g
  have E : c ∈ Prod.fst '' diagonal i ↔ c ∈ Prod.fst '' T := by
    constructor
    · rintro ⟨⟨x,y⟩,b,rfl⟩
      exact ⟨(x,y),(a _).mp b,rfl⟩
    rintro ⟨⟨x,y⟩,b,rfl⟩
    exact ⟨(x,y),(a _).mpr b,rfl⟩
  rw [t] at E
  exact iff_not_self E

lemma uncountable_seq : ¬ Countable Seq := by
  intro h
  obtain ⟨f,e⟩ := countable_iff_exists_surjective.mp h
  obtain ⟨n,t⟩ := e (fun j => f j j+1)
  have := congrFun t n
  exact (Nat.ne_of_lt (Nat.lt_succ_self _)) this

lemma embed_small {a : ℝ} (p : 0 < a) :
    ∃ f : Seq → ℝ, MeasurableEmbedding f ∧ ∀ x, f x ∈ Icc 0 a := by
  have v : ¬ Countable ↥(Icc (0:ℝ) a) := by
    intro w
    have q := (countable_coe_iff.mp w).measure_zero volume
    rw [Real.volume_Icc,sub_zero,ENNReal.ofReal_eq_zero] at q
    exact p.not_ge q
  let f := PolishSpace.measurableEquivOfNotCountable uncountable_seq v
  exact ⟨fun x => (f x).val,(MeasurableEmbedding.subtype_coe measurableSet_Icc).comp
    f.measurableEmbedding,fun x => (f x).property⟩

end
end Channel.Failure
