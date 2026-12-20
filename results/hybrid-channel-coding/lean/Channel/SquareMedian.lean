import Channel.SquareCuts

/-! A cut with both sides above the separator quota, unless some
value already occurs q times. The chosen value avoids a given null set. -/
namespace Channel.Square
open Finset MeasureTheory
open scoped Classical
noncomputable section

variable {q : ℕ}

def underside (F : Site q → ℝ) (t : ℝ) := univ.filter fun i => F i < t

lemma no_gap (a b : ℝ) (u : a < b) (Z : Set ℝ) (z : volume Z = 0) :
    ∃ t ∈ Set.Ioo a b, t ∉ Z := by
  by_contra! h
  have d := measure_mono_null (show Set.Ioo a b ⊆ Z from fun x v => h x v) z
  rw [Real.volume_Ioo] at d
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr u)).ne' d

theorem median (b : 0 < q) (F : Site q → ℝ) (Z : Set ℝ) (z : volume Z = 0)
    (tie : ∀ t, (univ.filter fun x => F x = t).card < q) :
    ∃ t ∉ Z, ∀ D, Barrier (underside F t) D → q ≤ D.card := by
  haveI : NeZero q := ⟨b.ne'⟩
  let T := triangle q
  have num : (univ : Finset (Site q)).card = 2*T+q := by
    rw [show 2*T+q = q*q from double q]
    simp [Site]
  let U (v : ℝ) := univ.filter fun x => F x ≤ v
  let H := univ.filter fun i => T < (U (F i)).card
  have ex : H.Nonempty := by
    obtain ⟨i,hi,h⟩ := univ.exists_max_image F univ_nonempty
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    rw [show U (F i) = univ from filter_true_of_mem h,num]
    omega
  obtain ⟨i,hi,u⟩ := H.exists_min_image F ex
  have p := (mem_filter.mp hi).2
  have l : (underside F (F i)).card ≤ T := by
    by_contra! g
    obtain ⟨j,hj,t⟩ := (underside F (F i)).exists_max_image F (card_pos.mp (by omega))
    have s : underside F (F i) ⊆ U (F j) :=
      fun x v => mem_filter.mpr ⟨mem_univ _,t x v⟩
    exact (mem_filter.mp hj).2.not_ge (u _ (mem_filter.mpr
      ⟨mem_univ _,g.trans_le (card_le_card s)⟩))
  have a : (U (F i)).card < T+q := by
    have e : U (F i) ⊆ underside F (F i) ∪ univ.filter (fun x => F x = F i) := by
      intro x hx
      rcases (mem_filter.mp hx).2.lt_or_eq with g|g
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,g⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g⟩)
    exact lt_of_le_of_lt ((card_le_card e).trans (card_union_le _ _))
      (add_lt_add_of_le_of_lt l (tie _))
  have v : T < (U (F i))ᶜ.card := by
    rw [card_compl,← card_univ,num]
    omega
  obtain ⟨j,hj,w⟩ := (U (F i))ᶜ.exists_min_image F (card_pos.mp (by omega))
  have g : F i < F j := lt_of_not_ge fun e =>
    mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,e⟩)
  obtain ⟨t,⟨t₁,t₂⟩,s⟩ := no_gap _ _ g Z z
  have eq : underside F t = U (F i) := by
    ext x
    simp only [underside,U,mem_filter,mem_univ,true_and]
    exact ⟨fun h => by_contra fun y => t₂.not_ge
      ((w x (mem_compl.mpr (fun z => y (mem_filter.mp z).2))).trans h.le),
      fun h => h.trans_lt t₁⟩
  refine ⟨t,s,fun D e => ?_⟩
  rw [eq] at e
  exact le_of_not_gt fun h => (count e h).elim p.not_ge v.not_ge

end
end Channel.Square
