import Channel.SplitCost
import Channel.Toggle

/-! An inversion of a fully section-compressed family must be a
complementary pair. Putting the earlier element into the family
preserves the two-agreement condition with the other family. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Vertex n} {A B : Finset (Vertex n)}

lemma Aligned.force (a : Aligned A) (b : flip x ∈ A)
    (u : Earlier y (flip x)) (e : y ≠ x) : y ∈ A := by
  obtain ⟨i,t⟩ := Function.ne_iff.mp e
  exact a u b ⟨i,Bool.eq_not_iff.mpr t⟩

lemma turn_ne (x : Vertex n) (i : Fin n) : turn x i ≠ x := by
  intro e
  have t := congrFun e i
  simp at t

lemma pair_ne (x : Vertex n) {i j : Fin n} (b : j ≠ i) : turn (turn x i) j ≠ x := by
  intro e
  have t := congrFun e i
  rw [turn_else _ (Ne.symm b)] at t
  simp at t

lemma smaller_pair {i : Fin n} (t : x i = false) (q : Earlier x (flip x))
    (v : wt (flip x) ≤ wt x+1) (g : 3 ≤ n) :
    ∃ j, j ≠ i ∧ Earlier (turn (turn x i) j) (flip x) := by
  have k := wt_flip x
  rcases q with u|⟨u,l,a,b,f⟩
  · obtain ⟨j,h⟩ := find_bit (show 0 < wt x by omega)
    have m : j ≠ i := by rintro rfl; simp [h] at t
    exact ⟨j,m,Or.inl ((turn_pair t h).trans_lt u)⟩
  obtain ⟨j,p,h⟩ := find_other l (show 1 < wt x by omega)
  have m : j ≠ i := by rintro rfl; simp [h] at t
  have d : l ≠ i := by rintro rfl; simp [a] at t
  refine ⟨j,m,Or.inr ⟨(turn_pair t h).trans u,l,?_,b,fun s w => ?_⟩⟩
  · rwa [turn_else _ (Ne.symm p),turn_else _ d]
  have z := f s w
  simp [flip] at z

lemma Aligned.safe (a : Aligned A) (m : Meet A B) (q : Earlier x (flip x))
    (v : flip x ∈ A) (b : z ∈ B) : Two x z := by
  by_contra! h
  have c := m _ v _ b
  have t := wt_flip x
  rcases altered h with rfl|⟨i,rfl⟩
  · have g := c.ge_two
    by_cases f : 0 < wt x
    · obtain ⟨i,u⟩ := find_bit f
      exact not_two_turn x i (m _ (a.force v ((earlier_down u).trans q) (turn_ne x i)) _ b)
    let i : Fin n := ⟨0,by omega⟩
    have d := wt_turn x i
    have e : wt (turn x i) < wt (flip x) := by cases z : x i <;> simp [z] at d <;> omega
    exact not_two_turn x i (m _ (a.force v (Or.inl e) (turn_ne x i)) _ b)
  have g := c.ge_three
  by_cases f : x i = true
  · exact not_two_flip _ (m _ (a.force v ((earlier_down f).trans q) (turn_ne x i)) _ b)
  have u : x i = false := Bool.eq_false_iff.mpr f
  rcases lt_or_ge (wt x+1) (wt (flip x)) with s|s
  · have e := wt_turn x i
    simp [u] at e
    exact not_two_flip _ (m _ (a.force v (Or.inl (by omega)) (turn_ne x i)) _ b)
  obtain ⟨j,d,e⟩ := smaller_pair u q s g
  exact not_two_turn _ j (m _ (a.force v e (pair_ne x d)) _ b)

lemma Aligned.finish (a : Aligned A) (m : Meet A B)
    (v : ∀ S, S.card = A.card → Meet S B → cost A ≤ cost S) : Initial A := by
  intro x y q t
  by_contra g
  have b : y = flip x := funext fun i =>
    Bool.eq_not_iff.mpr (fun f => g (a q t ⟨i,f.symm⟩))
  subst y
  obtain ⟨w,u⟩ := swap_cost q g t
  refine u.not_ge (v _ w ?_)
  intro p h z c
  rcases mem_insert.mp h with rfl|p
  · exact a.safe m q t c
  exact m _ (mem_of_mem_erase p) _ c

end
end Channel.Harper
