import Channel.HalfCube

/-! The median cut of real-valued data on Boolean vertices.
Edges include singleton vertices. All ties are therefore charged
to the same finite vertex cover. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Vertex n} {A B : Finset (Vertex n)}

def Edge (x y : Vertex n) := ¬ Two x (flip y)

lemma Edge.same (x : Vertex n) : Edge x x := not_two_flip _

lemma Edge.ends (h : Edge x y) (g : ∀ i, z i = x i ∨ z i = y i) : z = x ∨ z = y := by
  by_contra! p
  obtain ⟨i,u⟩ := Function.ne_iff.mp p.1
  obtain ⟨j,v⟩ := Function.ne_iff.mp p.2
  have a := (g i).resolve_left u
  have b := (g j).resolve_right v
  have t : i ≠ j := by rintro rfl; exact v a
  exact h ⟨i,j,t,Bool.eq_not_iff.mpr (fun f => u (a.trans f.symm)),
    Bool.eq_not_iff.mpr (fun f => v (b.trans f))⟩

lemma threshold (v : Vertex n → ℝ) :
    ∃ t, 2*(univ.filter fun x => v x < t).card ≤ 2^n ∧
      2*(univ.filter fun x => t < v x).card ≤ 2^n := by
  have nn := Nat.zero_le (2^n)
  let L (a : ℝ) := univ.filter fun x => v x ≤ a
  let H := univ.filter fun x => 2^n ≤ 2*(L (v x)).card
  have e : H.Nonempty := by
    obtain ⟨x,u,t⟩ := univ.exists_max_image v univ_nonempty
    refine ⟨x,mem_filter.mpr ⟨u,?_⟩⟩
    rw [show L (v x) = univ from filter_true_of_mem t,card_univ,full]
    omega
  obtain ⟨x,u,t⟩ := H.exists_min_image v e
  have p := (mem_filter.mp u).2
  refine ⟨v x,?_,?_⟩
  · by_contra! h
    let B := univ.filter fun y => v y < v x
    obtain ⟨y,g,a⟩ := B.exists_max_image v (card_pos.mp (by dsimp only [B]; omega))
    have q : B ⊆ L (v y) := fun z b => mem_filter.mpr ⟨mem_univ _,a z b⟩
    exact (mem_filter.mp g).2.not_ge (t _ (mem_filter.mpr ⟨mem_univ _,
      h.le.trans (Nat.mul_le_mul_left 2 (card_le_card q))⟩))
  have g : (univ.filter fun y => v x < v y) = (L (v x))ᶜ := by
    ext y
    simp [L]
  rw [g,card_compl,full]
  omega

theorem median (z : 0 < n) (v : Vertex n → ℝ) :
    ∃ t, ∀ D : Finset (Vertex n),
    (∀ x y, Edge x y → v x ≤ t → t ≤ v y → x ∈ D ∨ y ∈ D) → center n ≤ D.card := by
  obtain ⟨t,a,b⟩ := threshold v
  refine ⟨t,fun D h => ?_⟩
  let A := (univ.filter fun x => v x < t) \ D
  let B := (univ.filter fun x => t < v x) \ D
  have p : 2*A.card ≤ 2^n :=
    (Nat.mul_le_mul_left 2 (card_le_card sdiff_subset)).trans a
  have q : 2*(B.image flip).card ≤ 2^n := by
    rw [card_image_of_injective _ flip_injective]
    exact (Nat.mul_le_mul_left 2 (card_le_card sdiff_subset)).trans b
  have m : Meet A (B.image flip) := by
    intro x u w f
    obtain ⟨y,g,rfl⟩ := mem_image.mp f
    obtain ⟨i,j⟩ := mem_sdiff.mp u
    obtain ⟨k,l⟩ := mem_sdiff.mp g
    by_contra r
    exact (h x y r (mem_filter.mp i).2.le (mem_filter.mp k).2.le).elim j l
  have o := balanced z m p q
  rw [card_image_of_injective _ flip_injective] at o
  have g : (A ∪ B) ∪ D = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases w : x ∈ D
    · exact mem_union_right _ w
    rcases lt_trichotomy (v x) t with r|r|r
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,r⟩,w⟩))
    · exact mem_union_right _ ((h x x (Edge.same _) r.le r.ge).elim id id)
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,r⟩,w⟩))
  have i := card_union_le (A ∪ B) D
  rw [g,card_univ,full] at i
  have j := card_union_le A B
  omega

end
end Channel.Harper
