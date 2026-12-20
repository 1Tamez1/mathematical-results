import Channel.SmallSections

/-! Small balanced cuts with a vertex cover. Removing the cover
leaves two families separated by at least two edges. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Vertex n} {A B : Finset (Vertex n)}

def Fences (A B D : Finset (Vertex n)) :=
  ∀ x ∈ A, ∀ y ∈ B, Edge x y → x ∈ D ∨ y ∈ D

lemma Edge.comm (h : Edge x y) : Edge y x := by
  rintro ⟨i,j,e,r,s⟩
  exact h ⟨i,j,e,Bool.eq_not_iff.mpr (Bool.eq_not_iff.mp r).symm,
    Bool.eq_not_iff.mpr (Bool.eq_not_iff.mp s).symm⟩

lemma Fences.comm {D : Finset (Vertex n)} (h : Fences A B D) : Fences B A D :=
  fun _ p _ q e => (h _ q _ p e.comm).symm

lemma Fences.separated {D : Finset (Vertex n)} (h : Fences A B D) :
    Meet (A \ D) ((B \ D).image flip) := by
  intro x u w f
  obtain ⟨y,g,rfl⟩ := mem_image.mp f
  obtain ⟨i,j⟩ := mem_sdiff.mp u
  obtain ⟨k,l⟩ := mem_sdiff.mp g
  by_contra r
  exact (h _ i _ k r).elim j l

lemma part_size (A D : Finset (Vertex n)) :
    (A \ D).card + (Aᶜ \ D).card + D.card = 2^n := by
  have a : Disjoint (A \ D) (Aᶜ \ D) := by
    exact disjoint_left.mpr fun _ h q => mem_compl.mp (mem_sdiff.mp q).1 (mem_sdiff.mp h).1
  have b : (A \ D) ∪ (Aᶜ \ D) = Dᶜ := by
    ext x
    simp
    tauto
  rw [← card_union_of_disjoint a,b,card_compl,full]
  have z := card_le_univ D
  rw [full] at z
  omega

lemma left_size (A D : Finset (Vertex n)) :
    A.card ≤ (A \ D).card + D.card :=
  (card_sdiff_add_card_inter A D).symm.le.trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)

lemma Fences.four {S D : Finset (Vertex 4)} (h : Fences S Sᶜ D) (a : 6 ≤ S.card)
    (b : S.card ≤ 10) : 5 ≤ D.card := by
  have y := left_size S D
  have z := left_size Sᶜ D
  rw [card_compl,full] at z
  have w := part_size S D
  by_contra! p
  have f := four_sum h.separated (by omega)
    (by rw [card_image_of_injective _ flip_injective]; omega)
  rw [card_image_of_injective _ flip_injective] at f
  omega

lemma Fences.three {S D : Finset (Vertex 3)} (h : Fences S Sᶜ D) (a : S.card = 4)
    (b : D.card ≤ 3) :
    D.card = 3 ∧ (D ⊆ S ∨ D ⊆ Sᶜ) := by
  have y := left_size S D
  have z := left_size Sᶜ D
  have r : Sᶜ.card = 4 := by rw [card_compl,full,a]; decide
  have w := part_size S D
  have v := h.separated
  have d := three_pair v
  have e := three_pair v.comm
  rw [card_image_of_injective _ flip_injective] at d e
  have c := card_sdiff_add_card_inter S D
  have f := card_sdiff_add_card_inter Sᶜ D
  have q : 3 = D.card ∧ ((S ∩ D).card = 3 ∨ (Sᶜ ∩ D).card = 3) := by omega
  refine ⟨q.1.symm,?_⟩
  rcases q.2 with i|i
  · have g := eq_of_subset_of_card_le inter_subset_right (i.trans q.1).ge
    exact .inl (inter_eq_right.mp g)
  have g := eq_of_subset_of_card_le inter_subset_right (i.trans q.1).ge
  exact .inr (inter_eq_right.mp g)

end
end Channel.Harper
