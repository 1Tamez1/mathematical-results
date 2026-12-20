import Channel.ScalarCentral

/-! Sharp small sections from two witnesses in the simplicial order.
Each rank below involves at most sixteen vertices. -/
namespace Channel.Harper
open Finset

variable {n : ℕ} {x y : Vertex n} {A B : Finset (Vertex n)}

def index (x : Vertex n) :=
  (univ.filter fun y => wt y < wt x ∨ wt y = wt x ∧
    ∃ i, y i = true ∧ x i = false ∧ ∀ j, j < i → y j = x j).card

lemma index_eq (x : Vertex n) : index x = rank x := by
  unfold rank index
  congr 1
  ext
  simp only [mem_filter,Earlier,Leads]

lemma Initial.point (a : Initial A) (b : index x < A.card) : x ∈ A := by
  classical
  by_contra v
  rw [index_eq] at b
  apply b.not_ge
  apply card_le_card
  intro y u
  rcases Earlier.tri x y with t|t|t
  · exact (v (a t u)).elim
  · exact (v (t.symm ▸ u)).elim
  exact mem_filter.mpr ⟨mem_univ _,t⟩

lemma Meet.test (h : Meet A B) (p : index x < A.card) (q : index y < B.card) : Two x y := by
  obtain ⟨S,T,a,b,u,v,t⟩ := compression n _ _ h
  exact t _ (a.point (p.trans_eq u.symm)) _ (b.point (q.trans_eq v.symm))

lemma three_pair {S T : Finset (Vertex 3)} (h : Meet S T) (p : 2 ≤ S.card) :
    T.card ≤ 2 := by
  let x : Vertex 3 := ![true,false,false]
  let y : Vertex 3 := ![false,true,false]
  have u : index x = 1 := by unfold x; decide
  have v : index y = 2 := by unfold y; decide
  have g : ¬ Two x y := by unfold Two x y; decide
  exact le_of_not_gt fun q => g (h.test (by omega) (by omega))

lemma four_pair {S T : Finset (Vertex 4)} (h : Meet S T) (p : 2 ≤ S.card) :
    T.card ≤ 8 := by
  let x : Vertex 4 := ![true,false,false,false]
  let y : Vertex 4 := ![false,true,true,false]
  have u : index x = 1 := by unfold x; decide
  have v : index y = 8 := by unfold y; decide
  have g : ¬ Two x y := by unfold Two x y; decide
  exact le_of_not_gt fun q => g (h.test (by omega) (by omega))

lemma four_more {S T : Finset (Vertex 4)} (h : Meet S T) (p : 4 ≤ S.card) :
    T.card ≤ 5 := by
  let x : Vertex 4 := ![false,false,true,false]
  let y : Vertex 4 := ![true,true,false,false]
  have u : index x = 3 := by unfold x; decide
  have v : index y = 5 := by unfold y; decide
  have g : ¬ Two x y := by unfold Two x y; decide
  exact le_of_not_gt fun q => g (h.test (by omega) (by omega))

theorem four_sum {S T : Finset (Vertex 4)} (h : Meet S T) (p : 2 ≤ S.card)
    (q : 2 ≤ T.card) : S.card + T.card ≤ 11 := by
  have a := four_pair h p
  have b := four_pair h.comm q
  have u := four_more h
  have v := four_more h.comm
  omega

end Channel.Harper
