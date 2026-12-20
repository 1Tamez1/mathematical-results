import Channel.ScalarSplit

/-! A three-vertex cover of the crossing edges of a bisection of the
three-cube must consist of the three leaves of a star on one side. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y : Vertex n}

def star (x : Vertex n) : Finset (Vertex n) := insert x (univ.image (turn x))

lemma star_count (x : Vertex n) : (star x).card = n+1 := by
  have v : Function.Injective (turn x) := by
    intro i j h
    by_contra e
    have t := congrFun h i
    rw [turn_here,turn_else _ e] at t
    simp at t
  have q : x ∉ univ.image (turn x) := by
    intro p
    obtain ⟨i,_,h⟩ := mem_image.mp p
    have t := congrFun h i
    simp only [turn_here] at t
    simp at t
  rw [star,card_insert_of_notMem q,card_image_of_injective _ v,card_univ,Fintype.card_fin]

lemma star_edge (h : y ∈ star x) : Edge x y := by
  rcases mem_insert.mp h with e|e
  · rw [e]; exact Edge.same _
  obtain ⟨i,_,rfl⟩ := mem_image.mp e
  exact Edge.comm (not_two_turn x i)

def Crossed (x a b : Vertex n) :=
  ∃ i j, x i ≠ a i ∧ a i = b i ∧ x j = a j ∧ a j = b j

lemma spoke {w z : Vertex 3} (p : z ∈ star w) (q : z ≠ w) :
    ∃ b ∉ star w, Edge z b ∧ Crossed w z b := by
  obtain ⟨i,_,u⟩ := mem_image.mp ((mem_insert.mp p).resolve_left q)
  subst z
  have a : ∀ i : Fin 3, ∃ j k, j ≠ i ∧ k ≠ i ∧ k ≠ j := by decide
  obtain ⟨j,k,v,e,f⟩ := a i
  refine ⟨turn (turn w i) j,?_,Edge.comm (not_two_turn _ _),i,k,
    by simp,by rw [turn_else _ v.symm],by rw [turn_else _ e],by rw [turn_else _ f]⟩
  intro t
  exact star_edge t ⟨i,j,v.symm,by simp [flip,turn_else _ v.symm],
    by simp [flip,turn_else _ v]⟩

lemma antipode (x : Vertex 3) : flip x ∉ star x :=
  fun p => star_edge p ⟨0,1,by decide,by simp,by simp⟩

variable {S D : Finset (Vertex 3)}

lemma Fences.star (w : Fences S Sᶜ D) (a : S.card = 4) (b : D.card ≤ 3) (g : D ⊆ S) :
    ∃ x ∈ S, x ∉ D ∧ S = Harper.star x := by
  obtain ⟨x,p⟩ := sdiff_nonempty.mpr (fun f => by have h := card_le_card f; omega :
    ¬ S ⊆ D)
  obtain ⟨v,u⟩ := mem_sdiff.mp p
  refine ⟨x,v,u,(eq_of_subset_of_card_le ?_ (by rw [star_count,a])).symm⟩
  intro y t
  by_contra e
  exact e (g ((w _ v _ (mem_compl.mpr e) (star_edge t)).resolve_left u))

end
end Channel.Harper
