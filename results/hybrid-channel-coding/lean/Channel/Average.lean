import Channel.Problem

/-! Selection from a finite family by integration of Borel certificates.
The prior may have atoms and need not be absolutely continuous. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]
variable {μ : Measure α} {E : ι → Set α} {p : ℝ}

def hits (E : ι → Set α) (x : α) : ℝ :=
  (univ.filter (fun i => x ∈ E i)).card

omit [MeasurableSpace α] in
lemma hits_eq (E : ι → Set α) (x : α) :
    hits E x = ∑ i, (E i).indicator (1 : α → ℝ) x := by
  simp only [hits, Set.indicator_apply, Pi.one_apply, sum_boole]

lemma hits_int [IsFiniteMeasure μ] (h : ∀ i, MeasurableSet (E i)) :
    Integrable (hits E) μ ∧ ∫ x, hits E x ∂μ = ∑ i, μ.real (E i) := by
  have int : ∀ i ∈ (univ : Finset ι), Integrable ((E i).indicator (1 : α → ℝ)) μ :=
    fun i _ => (integrable_const (1 : ℝ)).indicator (h i)
  rw [show hits E = fun x => ∑ i, (E i).indicator (1 : α → ℝ) x from funext (hits_eq E)]
  refine ⟨integrable_finset_sum _ int,?_⟩
  rw [integral_finset_sum _ int]
  exact sum_congr rfl fun i _ => integral_indicator_one (h i)

lemma select_set [IsProbabilityMeasure μ] [Nonempty ι]
    (h : ∀ i, MeasurableSet (E i))
    (v : ∀ᵐ x ∂μ, hits E x ≤ p * Fintype.card ι) :
    ∃ i, μ.real (E i) ≤ p := by
  obtain ⟨a,b⟩ := hits_int (μ:=μ) h
  have d := integral_mono_ae a (integrable_const (p * Fintype.card ι)) v
  rw [b, integral_const,measureReal_univ_eq_one,one_smul] at d
  by_contra! h'
  have e := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h' i)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at e
  exact e.not_ge d

variable {r k M P : ℕ} {L ε δ : ℝ}

theorem Shared.worst (h : Shared r k L ε δ p M P) :
    Worst r k L ε δ p M := by
  obtain ⟨u,F,E,l,b,g,q⟩ := h
  intro ν law
  haveI := law.1
  haveI : Nonempty (Fin P) := ⟨⟨0,u⟩⟩
  obtain ⟨i,v⟩ := select_set (μ:=ν) (p:=p) b
    (law.2.mono fun x hx => by rw [Fintype.card_fin]; exact q x hx)
  exact ⟨F i,l i,E i,b i,v,g i⟩

end
end Channel
