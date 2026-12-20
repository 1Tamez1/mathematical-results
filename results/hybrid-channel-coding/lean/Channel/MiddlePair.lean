import Channel.Middle

/-! Pair edges between the two middle layers in odd dimension
by flipping all coordinates except a designated zero. The integral
count needs no matching selection. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Vertex n} {A B : Finset (Vertex n)}

def flags (A : Finset (Vertex n)) :=
  (A ×ˢ univ).filter fun z : Vertex n × Fin n => z.1 z.2 = false

def partner (z : Vertex n × Fin n) := (flip (turn z.1 z.2),z.2)

lemma partner_inv (z : Vertex n × Fin n) : partner (partner z) = z := by
  refine Prod.ext (funext fun j => ?_) rfl
  change flip (turn (flip (turn z.1 z.2)) z.2) j = _
  by_cases g : j = z.2
  · simp [g,flip]
  simp [flip,turn_else _ g]

lemma flags_size {d : ℕ} (e : n = 2*d+1) (u : A ⊆ level n d) :
    (flags A).card = A.card*(d+1) := by
  rw [flags,card_filter,sum_product]
  calc
    _ = ∑ _x ∈ A, (d+1) := by
      refine sum_congr rfl fun x h => ?_
      have t := (mem_filter.mp (u h)).2
      have g := wt_flip x
      rw [← card_filter,show (univ.filter fun i => x i = false) = zeros x from rfl,
        count_zeros]
      omega
    _ = _ := by simp

lemma Two.transFlip (a : Two x y) : Two (flip x) (flip y) := by
  obtain ⟨i,j,t,u,v⟩ := a
  exact ⟨i,j,t,by simp [flip,u],by simp [flip,v]⟩

lemma Meet.middle {d : ℕ} (h : Meet A B) (e : n = 2*d+1) :
    (A ∩ level n d).card ≤ (level n d \ B).card := by
  have t : ∀ z ∈ flags (A ∩ level n d), partner z ∈ flags (level n d \ B) := by
    rintro ⟨x,i⟩ a
    obtain ⟨a,p⟩ := mem_filter.mp a
    obtain ⟨v,u⟩ := mem_inter.mp (mem_product.mp a).1
    have q := (mem_filter.mp u).2
    change wt x = d at q
    have w := wt_turn x i
    change x i = false at p
    have f := wt_flip (turn x i)
    simp [p] at w
    have b : flip (turn x i) ∉ B := fun z =>
      not_two_turn x i (by simpa only [flip_flip] using (h _ v _ z).comm.transFlip)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,by dsimp only [partner]; omega⟩,b⟩,mem_univ _⟩,
      by simp [partner,flip,p]⟩
  have j := card_le_card_of_injOn partner (s:=flags (A ∩ level n d))
    (t:=flags (level n d \ B)) t
    (Function.LeftInverse.injective (show Function.LeftInverse (partner (n:=n)) partner
      from partner_inv)).injOn
  rw [flags_size e inter_subset_right,flags_size e sdiff_subset] at j
  exact Nat.le_of_mul_le_mul_right j (by omega)

lemma Meet.odd_count {d : ℕ} {S T : Finset (Vertex (2*d+1))} (m : Meet S T)
    (a : S ⊆ low d) (b : T ⊆ low d) :
    S.card + T.card + center (2*d+1) ≤ 2^(2*d+1) := by
  let L := level (2*d+1) d
  have c : L ⊆ low d := fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.le⟩
  have f : (S ∪ L).card ≤ (low d).card := card_le_card (union_subset a c)
  have g : (T ∪ L).card ≤ (low d).card := card_le_card (union_subset b c)
  have s := card_union_add_card_inter S L
  have t := card_union_add_card_inter T L
  have j : (S ∩ L).card ≤ (L \ T).card := m.middle rfl
  have u := card_sdiff_add_card_inter L T
  rw [inter_comm] at u
  have E : L.card = center (2*d+1) := by rw [center_odd]; exact count_level _ _
  have K := low_count d
  omega

end
end Channel.Harper
