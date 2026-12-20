import Channel.Problem

/-! A finite median separator may be moved off any fixed null set.
If there is no balanced open gap, a single level carries many vertices. -/
namespace Channel.Scalar
open MeasureTheory Finset
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
variable {M : ℕ}

theorem finite_cut (f : α → ℝ) (Z : Set ℝ) (hz : volume Z = 0)
    (tie : ∀ t, (univ.filter (fun x => f x = t)).card ≤ M) :
    Fintype.card α ≤ 4*M ∨ ∃ t : ℝ, t ∉ Z ∧
      Fintype.card α ≤ 4*(univ.filter (fun x => f x < t)).card ∧
      Fintype.card α ≤ 2*(univ.filter (fun x => f x < t))ᶜ.card := by
  let T := Fintype.card α
  let below (v : ℝ) := univ.filter (fun x => f x < v)
  let upto (v : ℝ) := univ.filter (fun x => f x ≤ v)
  let H := univ.filter (fun i => T ≤ 2*(upto (f i)).card)
  have ex : H.Nonempty := by
    obtain ⟨i,hi,h⟩ := univ.exists_max_image f univ_nonempty
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    have e : upto (f i) = univ := filter_true_of_mem h
    rw [e,card_univ]
    unfold T
    omega
  obtain ⟨i,hi,h⟩ := H.exists_min_image f ex
  have b : T ≤ 2*(upto (f i)).card := (mem_filter.mp hi).2
  have c : (upto (f i)).card ≤ (below (f i)).card + M := by
    have f' : upto (f i) ⊆ below (f i) ∪ univ.filter (fun x => f x = f i) := by
      intro x hx
      rcases (mem_filter.mp hx).2.eq_or_lt with q|q
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,q⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,q⟩)
    exact ((card_le_card f').trans (card_union_le _ _)).trans (Nat.add_le_add_left (tie _) _)
  by_cases e : T ≤ 4*M
  · exact Or.inl e
  have lower : T ≤ 4*(below (f i)).card := by omega
  have bpos : (below (f i)).Nonempty := card_pos.mp (by omega)
  obtain ⟨j,hj,g⟩ := (below (f i)).exists_max_image f bpos
  have ji := (mem_filter.mp hj).2
  have w : 2*(upto (f j)).card < T := by
    by_contra! h'
    exact ji.not_ge (h j (mem_filter.mpr ⟨mem_univ _,h'⟩))
  have sub : below (f i) ⊆ upto (f j) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,g x hx⟩
  have up : T ≤ 2*(below (f i))ᶜ.card := by
    rw [card_compl]
    change T ≤ 2*(T-_)
    have := card_le_card sub
    omega
  have pick : ∃ t ∈ Set.Ioo (f j) (f i), t ∉ Z := by
    by_contra! a
    have d := measure_mono_null (show Set.Ioo (f j) (f i) ⊆ Z from fun x v => a x v) hz
    rw [Real.volume_Ioo] at d
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ji)).ne' d
  obtain ⟨t,⟨a,d⟩,s⟩ := pick
  have eq : below t = below (f i) := by
    apply Subset.antisymm
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans d⟩
    exact fun x hx => mem_filter.mpr ⟨mem_univ _,(g x hx).trans_lt a⟩
  exact Or.inr ⟨t,s,by change T ≤ 4*(below t).card; rwa [eq],
    by change T ≤ 2*(below t)ᶜ.card; rwa [eq]⟩

end
end Channel.Scalar
