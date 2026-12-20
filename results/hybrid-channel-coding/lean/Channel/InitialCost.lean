import Channel.Simplicial

/-! Prefix sets minimize every strictly increasing rank sum. A left
and a right prefix cannot contain opposite points if disjoint
opposite copies are possible at those sizes. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Vertex n} {A B : Finset (Vertex n)}

def cost (A : Finset (Vertex n)) := ∑ x ∈ A, rank x

lemma swap_cost (h : Earlier x y) (a : x ∉ A) (b : y ∈ A) :
    (insert x (A.erase y)).card = A.card ∧ cost (insert x (A.erase y)) < cost A := by
  have v : x ∉ A.erase y := fun w => a (mem_of_mem_erase w)
  rw [card_insert_of_notMem v,card_erase_add_one b,cost,cost,sum_insert v,
    ← add_sum_erase _ _ b]
  exact ⟨rfl,Nat.add_lt_add_right h.rank_lt _⟩

lemma Initial.cheaper (s : Initial A) (q : A.card = B.card)
    (f : Vertex n → ℕ) (g : ∀ ⦃x y⦄, Earlier x y → f x < f y) :
    (∑ x ∈ A, f x) ≤ ∑ y ∈ B, f y ∧
      ((∑ x ∈ A, f x) = ∑ y ∈ B, f y → A = B) := by
  by_cases e : A = B
  · subst B
    exact ⟨le_rfl,fun _ => rfl⟩
  have z : (A \ B).Nonempty :=
    sdiff_nonempty.mpr (fun u => e (eq_of_subset_of_card_le u q.ge))
  have w : (B \ A).Nonempty :=
    sdiff_nonempty.mpr (fun u => e (eq_of_subset_of_card_le u q.le).symm)
  obtain ⟨x,hx,u⟩ := (A \ B).exists_max_image f z
  obtain ⟨y,hy,v⟩ := (B \ A).exists_min_image f w
  have h : Earlier x y := by
    obtain ⟨i,j⟩ := mem_sdiff.mp hx
    obtain ⟨k,l⟩ := mem_sdiff.mp hy
    rcases Earlier.tri x y with h|rfl|h
    · exact h
    · exact (j k).elim
    exact (l (s h i)).elim
  have H := sum_le_card_nsmul _ _ _ u
  have G := card_nsmul_le_sum _ _ _ v
  have c := card_sdiff_add_card_inter A B
  have b := card_sdiff_add_card_inter B A
  rw [inter_comm] at b
  rw [smul_eq_mul] at H G
  have W := Nat.mul_lt_mul_of_pos_left (g h) (card_pos.mpr z)
  rw [show (B \ A).card = (A \ B).card by omega] at G
  have P := sum_sdiff (f:=f) (inter_subset_left (s₁:=A) (s₂:=B))
  have Q := sum_sdiff (f:=f) (inter_subset_right (s₁:=A) (s₂:=B))
  rw [sdiff_inter_self_left] at P
  rw [sdiff_inter_self_right] at Q
  have F := Nat.add_lt_add_right (H.trans_lt (W.trans_le G)) ((A ∩ B).sum f)
  rw [P,Q] at F
  exact ⟨F.le,fun h => (F.ne h).elim⟩

lemma Initial.one_meets {R S : Finset (Vertex n)} (a : Initial A) (b : Initial B)
    (c : A.card = R.card) (e : B.card = S.card)
    (g : ∀ x ∈ R, ∀ y ∈ S, ∃ i, x i = y i) :
    ∀ x ∈ A, ∀ y ∈ B, ∃ i, x i = y i := by
  have h : Disjoint R (S.image flip) := by
    apply disjoint_left.mpr
    rintro _ u v
    obtain ⟨z,o,rfl⟩ := mem_image.mp v
    obtain ⟨j,t⟩ := g _ u _ o
    simp [flip] at t
  have k := card_le_univ (R ∪ S.image flip)
  rw [card_union_of_disjoint h,card_image_of_injective _ flip_injective,← c,← e] at k
  intro x u y v
  by_contra! p
  have t : x = flip y := funext fun i => Bool.eq_not_iff.mpr (p i)
  have f : A ∪ B.image flip = univ := by
    apply eq_univ_of_forall
    intro w
    rcases Earlier.tri w x with o|rfl|o
    · exact mem_union_left _ (a o u)
    · exact mem_union_left _ u
    have q := o.flip_order
    rw [t,flip_flip] at q
    exact mem_union_right _ (mem_image.mpr ⟨_,b q v,flip_flip w⟩)
  have j := card_union_add_card_inter A (B.image flip)
  rw [f,card_univ,card_image_of_injective _ flip_injective] at j
  have r : 0 < (A ∩ B.image flip).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨u,mem_image.mpr ⟨_,v,t.symm⟩⟩⟩
  omega

end
end Channel.Harper
