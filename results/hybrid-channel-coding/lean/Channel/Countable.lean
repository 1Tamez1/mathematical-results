import Channel.Problem

/-! Borel inversion of a countable table of nonzero real labels. -/
namespace Channel
open MeasureTheory
open scoped Classical
noncomputable section

variable {ι α β : Type*} [Countable ι] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [Zero β]

def inverseTable (f : ι → α) (g : ι → β) (y : α) : β :=
  if h : ∃ i, f i = y then g (Classical.choose h) else 0

omit [Countable ι] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] in
lemma inverseTable_hit {f : ι → α} (g : ι → β) (h : Function.Injective f) (i : ι) :
    inverseTable f g (f i) = g i := by
  have e : ∃ j, f j = f i := ⟨i,rfl⟩
  rw [inverseTable,dif_pos e,h (Classical.choose_spec e)]

lemma inverseTable_borel (f : ι → α) (g : ι → β) : Measurable (inverseTable f g) := by
  intro U _
  have outside {x : α} (h : x ∉ Set.range f) : inverseTable f g x = 0 := by
    rw [inverseTable,dif_neg (show ¬ ∃ i, f i = x from h)]
  by_cases e : (0 : β) ∈ U
  · rw [← MeasurableSet.compl_iff]
    apply Set.Countable.measurableSet
    refine (Set.countable_range f).mono ?_
    intro x hx
    by_contra v
    exact hx (show inverseTable f g x ∈ U by rw [outside v]; exact e)
  apply Set.Countable.measurableSet
  refine (Set.countable_range f).mono ?_
  intro x hx
  by_contra v
  change inverseTable f g x ∈ U at hx
  rw [outside v] at hx
  exact e hx

def number (ι : Type*) [Countable ι] : ι → ℕ :=
  Classical.choose (Countable.exists_injective_nat ι)

def mark (i : ι) : ℝ := ((number ι i:ℝ)+1)⁻¹

lemma mark_pos (i : ι) : 0 < mark i := by unfold mark; positivity

lemma mark_le (i : ι) : mark i ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

lemma mark_inj : Function.Injective (mark (ι:=ι)) := by
  intro i j h
  rw [mark,mark,inv_inj,add_left_inj] at h
  exact (show Function.Injective (number ι) from
    Classical.choose_spec (Countable.exists_injective_nat ι)) (Nat.cast_injective h)

end
end Channel
