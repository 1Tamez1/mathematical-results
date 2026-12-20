import Channel.TwoMeet

/-! The rank sum separates across the two coordinate sections.
Repacking both sections by prefixes decreases it unless both sections
are already prefixes. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {S : Bool → Finset (Vertex n)} {i : Fin (n+1)}
    {A : Finset (Vertex (n+1))}

lemma decompose (i : Fin (n+1)) (A : Finset (Vertex (n+1))) (f : Vertex (n+1) → ℕ) :
    (∑ x ∈ A, f x) = ∑ b, ∑ y ∈ slab A i b, f (addBit i b y) := by
  let e : (Bool × Vertex n) ≃ Vertex (n+1) := Fin.insertNthEquiv (fun _ => Bool) i
  have t := Equiv.sum_comp e (fun x => if x ∈ A then f x else 0)
  rw [Fintype.sum_prod_type] at t
  have m : (∑ x, if x ∈ A then f x else 0) = ∑ x ∈ A, f x := by
    rw [← sum_filter]
    simp
  rw [← m,← t]
  simp only [slab,sum_filter]
  rfl

lemma cardinal (i : Fin (n+1)) (A : Finset (Vertex (n+1))) :
    A.card = ∑ b, (slab A i b).card := by
  simpa using decompose i A (fun _ => 1)

lemma joined_size (a : ∀ b, (S b).card = (slab A i b).card) :
    (join i S).card = A.card := by
  rw [cardinal i,cardinal i A]
  simp only [slab_join,a]

lemma joined_cost (h : ∀ b, Initial (S b)) (a : ∀ b, (S b).card = (slab A i b).card) :
    cost (join i S) ≤ cost A ∧
    (cost (join i S) = cost A → ∀ b, Initial (slab A i b)) := by
  have t (b) := (h b).cheaper (a b) (fun x => rank (addBit i b x))
    (fun _ _ g => (g.add i b).rank_lt)
  unfold cost
  rw [decompose i,decompose i A]
  simp only [slab_join]
  have z (b : Bool) (_ : b ∈ univ) := (t b).1
  refine ⟨sum_le_sum z,fun eq b => ?_⟩
  have v := (sum_eq_sum_iff_of_le z).mp eq b (mem_univ _)
  rw [← (t b).2 v]
  exact h b

def Aligned (A : Finset (Vertex n)) :=
  ∀ ⦃x y⦄, Earlier x y → y ∈ A → (∃ i, x i = y i) → x ∈ A

lemma align (a : ∀ i b, Initial (slab A i b)) : Aligned A := by
  rintro x y u v ⟨i,t⟩
  have f : cutBit i y ∈ slab A i (y i) := by simpa using v
  have g := mem_slab.mp (a i (y i) (u.cut t) f)
  rwa [← t,add_cut] at g

end
end Channel.Harper
