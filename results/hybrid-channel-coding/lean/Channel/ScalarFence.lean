import Channel.ScalarBinary
import Channel.Fences

/-! A scalar table is a cover of the crossing edges. A weak table
at an occupied value still bounds the entire tie multiplicity. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

variable {r M : ℕ} {exactly : Bool} {F : Node r 1 → ℝ}

open Harper

def key (x : Vertex r) : Node r 1 := fun i => if x i then 1 else 0

def mask (x : Node r 1) : Vertex r := fun i => decide (x i = 1)

@[simp] lemma mask_key (x : Vertex r) : mask (key x) = x := by
  ext i
  cases h : x i <;> simp [mask,key,h]

lemma edge_hit {x y : Vertex r} {a : Node r 1} (e : Edge x y)
    (w : Between (key x) (key y) a) : mask a = x ∨ mask a = y := by
  apply e.ends
  intro i
  by_cases q : x i = y i
  · have t : key x i = key y i := by simp [key,q]
    have z := w i
    rw [← t] at z
    left
    rw [← mask_key x] -- compare with the same bit of the rounded vertex
    exact congrArg (fun b => decide (b = (1:Fin 2))) z.same
  cases p : x i <;> cases b : y i <;> cases z : mask a i <;> simp_all

lemma Tests.tied (h : Tests exactly F M) (w : Vertex r) :
    (univ.filter fun x => F (key x) = F (key w)).card ≤ M := by
  obtain ⟨D,g⟩ := (h (key w)).1
  refine le_trans (card_le_card (t:=univ.image (mask ∘ D)) ?_)
    (card_image_le.trans (by simp))
  intro x u
  have v := (mem_filter.mp u).2
  obtain ⟨i,e⟩ := g (key x) (key x) v.le v.ge (Or.inr rfl)
  exact mem_image.mpr ⟨i,mem_univ _,by simp [e.same]⟩

lemma Tests.fence (h : Tests exactly F M) (w : Vertex r) :
    let S := univ.filter fun x => F (key x) ≤ F (key w)
    ∃ D, D.card ≤ M ∧ Fences S Sᶜ D := by
  intro S
  obtain ⟨D,g⟩ := (h (key w)).2
  refine ⟨univ.image (mask ∘ D),card_image_le.trans (by simp),?_⟩
  intro x u y v e
  have p := (mem_filter.mp u).2
  have q : F (key w) < F (key y) := lt_of_not_ge fun t =>
    mem_compl.mp v (mem_filter.mpr ⟨mem_univ _,t⟩)
  obtain ⟨i,j⟩ := g _ _ p q
  exact (edge_hit e j).imp (fun b => mem_image.mpr ⟨i,mem_univ _,b⟩)
    (fun b => mem_image.mpr ⟨i,mem_univ _,b⟩)

end
end Channel.ScalarPlan
