import Channel.LiteralFailure
import Channel.SectionCodes

/-! Public seeds on the cube subtypes. All three rules are jointly
Borel in the seed. The seed draw is tested against every corrupting
vector before taking probabilities, including at the boundary. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {ρ : Measure Y}
    {r k M P : ℕ} {L ε δ p : ℝ} {F : Y → Code r k M L}

structure Coupled (F : Y → Code r k M L) : Prop where
  signal : Measurable (fun z : Y × X r => (F z.1).signal z.2)
  tag : Measurable (fun z : Y × X r => (F z.1).message z.2)
  decode : Measurable (fun z : Y × Fin M × Vec k => (F z.1).decoder z.2)

def Pointwise (F : Y → Code r k M L) (ρ : Measure Y) (ε δ p : ℝ) :=
  ∀ x : X r, ρ.real {y | ¬ Good (F y) ε δ x} ≤ p

def PublicBudget (ρ : Measure Y) (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ F : Y → Code r k M L, Coupled F ∧ Pointwise F ρ ε δ p

lemma Coupled.extend (c : Coupled F) (l : 0 ≤ L) :
    Joint (fun y => (F y).extend l) := by
  refine ⟨?_,?_,measurable_subtype_coe.comp c.decode⟩
  · exact measurable_subtype_coe.comp (c.signal.comp (measurable_fst.prodMk
      (project_meas.comp (Query.clip_meas.comp measurable_snd))))
  exact c.tag.comp (measurable_fst.prodMk (project_meas.comp measurable_snd))

lemma coupled_inside {G : Y → RealCode r k M L} (c : Joint G) (l : 0 ≤ L) :
    Coupled (fun y => inside (G y) (c.legal _) l) := by
  have b : Measurable (fun z : Y × X r => (z.1,z.2.val)) :=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  refine ⟨?_,c.tag.comp b,project_meas.comp c.decode⟩
  have g : (fun z : Y × X r => (G z.1).analog (Query.clip z.2.val)) =
      (fun z : Y × X r => (G z.1).analog z.2.val) := by
    funext z
    rw [clip_fixed z.2.property]
  have h : Measurable (fun z : Y × X r => (G z.1).analog z.2.val) := g ▸ (c.analog.comp b)
  exact h.subtype_mk

omit [MeasurableSpace Y] in
lemma extended_good (C : Code r k M L) (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ)
    (x : X r) : (C.extend l).Good ε δ x.val ↔ Good C ε δ x := by
  rw [good_iff_add _ _ u d]
  simp only [Good,Code.extend,project_fix x.property]

theorem public_iff [IsFiniteMeasure ρ] (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    PublicBudget ρ r k L ε δ p M ↔ Seed.Budget ρ r k L ε δ p M := by
  constructor
  · rintro ⟨F,c,h⟩
    refine ⟨_,c.extend l,fun x g => ?_⟩
    have E (y : Y) := extended_good (F y) l u d ⟨x,g⟩
    simpa only [E] using h ⟨x,g⟩
  rintro ⟨G,c,h⟩
  refine ⟨_,coupled_inside c l,fun x => ?_⟩
  apply le_trans _ (h _ x.property)
  exact measureReal_mono (fun y b t => b (inside_good _ _ _ u d t))

theorem Coupled.product [StandardBorelSpace Y] [IsFiniteMeasure ρ]
    (c : Coupled F) (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) :
    Pointwise F ρ ε δ p ↔
      ProductCertificate univ (fun y x => Good (F y) ε δ x) ρ p := by
  refine ⟨fun h => ?_,fun b x => b.bound x (mem_univ _)⟩
  have v : Actual (fun y => (F y).extend l) ρ ε δ p := by
    intro x g
    have E (y : Y) := extended_good (F y) l u d ⟨x,g⟩
    simpa only [E] using h ⟨x,g⟩
  obtain ⟨E,b,s,g⟩ := ((c.extend l).product u d q).mp v
  refine ⟨(fun z : X r × Y => (z.1.val,z.2)) ⁻¹' E,
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd) b,
    fun x => s x.val,fun x _ y w => ?_⟩
  exact (extended_good _ l u d _).mp (g _ x.property y w)

theorem Pointwise.select [StandardBorelSpace Y] [IsProbabilityMeasure ρ]
    (c : Coupled F) (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p)
    (h : Pointwise F ρ ε δ p) (ν : Measure (X r)) [IsProbabilityMeasure ν] :
    ∃ (y : Y) (G : Set (X r)), MeasurableSet G ∧ 1-p ≤ ν.real G ∧
      ∀ x ∈ G, Good (F y) ε δ x := by
  obtain ⟨y,E,b,w,g⟩ := ProductCertificate.select (ν:=ν) ((c.product l u d q).mp h)
  refine ⟨y,Eᶜ,b.compl,?_,fun x v => g x (mem_univ _) v⟩
  rw [measureReal_compl b,measureReal_univ_eq_one]
  exact sub_le_sub_left w _

end
end Channel.Domain
