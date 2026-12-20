import Channel.ComplementSwap

/-! A simultaneous compression proof of the Boolean vertex
isoperimetric inequality. The objective here is to preserve fixed
sizes and a gap of at least two edges between two sets. The second
family is complemented so that both can be compressed to the left. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Vertex n} {A B : Finset (Vertex n)}

def Prefixes (n : ℕ) := ∀ A B : Finset (Vertex n), Meet A B →
  ∃ S T : Finset (Vertex n), Initial S ∧ Initial T ∧
    S.card = A.card ∧ T.card = B.card ∧ Meet S T

def Best (A B : Finset (Vertex n)) :=
  ∀ C D : Finset (Vertex n), C.card = A.card → D.card = B.card →
    Meet C D → cost A + cost B ≤ cost C + cost D

lemma Best.comm (h : Best A B) : Best B A := by
  intro D C b a g
  simpa only [add_comm] using h _ _ a b g.comm

lemma reduced (h : Meet A B) :
    ∃ C D : Finset (Vertex n), C.card = A.card ∧ D.card = B.card ∧ Meet C D ∧ Best C D := by
  let W := (univ : Finset (Finset (Vertex n) × Finset (Vertex n))).filter fun P =>
    P.1.card = A.card ∧ P.2.card = B.card ∧ Meet P.1 P.2
  have t : (A,B) ∈ W := mem_filter.mpr ⟨mem_univ _,rfl,rfl,h⟩
  obtain ⟨⟨C,D⟩,v,w⟩ := W.exists_min_image (fun z => cost z.1 + cost z.2) ⟨_,t⟩
  obtain ⟨a,b,c⟩ := (mem_filter.mp v).2
  refine ⟨C,D,a,b,c,fun E F g j e => w (E,F) ?_⟩
  exact mem_filter.mpr ⟨mem_univ _,g.trans a,j.trans b,e⟩

lemma Best.aligned {C D : Finset (Vertex (n+1))} (b : Best C D) (e : Meet C D)
    (ih : Prefixes n) : Aligned C := by
  apply align
  intro i
  choose S U w using fun a => ih _ _ (e.opposite i a)
  let T (b : Bool) := U (!b)
  have f (a) : Initial (S a) := (w a).1
  have g (a) : Initial (T a) := (w (!a)).2.1
  have j (a) : (S a).card = (slab C i a).card := (w a).2.2.1
  have k (a) : (T a).card = (slab D i a).card := by
    simpa only [T,Bool.not_not] using (w (!a)).2.2.2.1
  have z : Meet (join i S) (join i T) :=
    e.joined f g j k (fun a => by simpa only [T,Bool.not_not] using (w a).2.2.2.2)
  have t := b _ _ (joined_size j) (joined_size k) z
  have p := (joined_cost g k).1
  have v := joined_cost f j
  exact v.2 (by omega)

lemma Best.initial (b : Best A B) (v : Meet A B) (u : Aligned A) : Initial A := by
  refine u.finish v (fun S a h => ?_)
  exact Nat.le_of_add_le_add_right (b _ _ a rfl h)

theorem compression (n : ℕ) : Prefixes n := by
  induction n with
  | zero =>
    intro A B h
    have e (D : Finset (Vertex 0)) : Initial D := fun {_ _} g _ =>
      (g.ne (Subsingleton.elim _ _)).elim
    exact ⟨A,B,e A,e B,rfl,rfl,h⟩
  | succ n ih =>
    intro A B h
    obtain ⟨C,D,c,d,v,w⟩ := reduced h
    exact ⟨C,D,w.initial v (w.aligned v ih),w.comm.initial v.comm
      (w.comm.aligned v.comm ih),c,d,v⟩

end
end Channel.Harper
