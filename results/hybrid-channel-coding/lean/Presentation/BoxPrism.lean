import Presentation.BoxNear

/-! Map an ordered tuple of vertices to a cubical chain by coning from
the head. Repeated vertices and zero chains are allowed throughout. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {v w : Point n r} {a b : Box n r}

def seed (b : Bit) : Co X := fun s => if s = [] then b else 0

lemma seed_cob (b : Bit) (s : List X) :
    cob (seed b) s = if s.length = 1 then b else 0 := by
  cases s with
  | nil => simp [cob]
  | cons x s =>
    have t : cone x (seed b) = (0 : Co X) := by ext; simp [cone,seed]
    rw [cob,t,cob_zero]
    simp [seed]

def prism : List (Point n r) → Box n r → Bit
  | [] => 0
  | x :: s => contract x (prism s) + if s = [] then atom (vert x) else 0

def simple (z : Box n r) : Co (Point n r) := fun s => prism s z

lemma cone_simple (x : Point n r) (z : Box n r) :
    cone x (simple z) = faces (pinH x 1) simple z + seed (atom (vert x) z) := by
  funext s
  rw [cone,simple,prism,Pi.add_apply,Pi.add_apply,faces_apply,seed]
  split <;> rfl

lemma contract_ne (t : Box n r → Bit) (h : contract v t b ≠ 0) :
    ∃ a ∈ pinH v 1 b, t a ≠ 0 := by
  by_contra! p
  exact h (sum_eq_zero p)

lemma prism_dim {s : List (Point n r)} (p : prism s b ≠ 0) :
    (grid n r).dim b + 1 = s.length := by
  induction s generalizing b with
  | nil => exact (p rfl).elim
  | cons x s ih =>
    rw [prism,Pi.add_apply] at p
    by_cases h : s = []
    · subst s
      have t : b = vert x := by
        by_contra v
        simp [prism,contract,act_empty,atom,Ne.symm v] at p
      rw [t,(grid n r).bottom (vertex_mem x)]
      rfl
    rw [if_neg h,Pi.zero_apply,add_zero] at p
    obtain ⟨a,u,v⟩ := contract_ne _ p
    rw [← (pin x).one u,ih v,List.length_cons]

lemma prism_total (s : List (Point n r)) :
    ∑ y ∈ (grid n r).base, prism s y = if s.length=1 then 1 else 0 := by
  split
  · next e =>
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp e
      simp [prism,contract,act_empty,atom,vertex_mem]
  next e =>
    apply sum_eq_zero
    intro z t
    by_contra v
    exact e ((prism_dim v).symm.trans (by rw [(grid n r).bottom t]))

lemma switch (a b c d : Bit) (p : a+b=c+d) : c+(b+d)=a := by
  rw [add_left_comm,← p,← add_assoc,add_comm b a,add_assoc,cancel,add_zero]

theorem prism_law (s : List (Point n r)) (z : Box n r) :
    cob (simple z) s = act (grid n r).up (prism s) z := by
  induction s generalizing z with
  | nil => simp [prism,cob,act_empty]
  | cons x s ih =>
    rw [cob,cone_simple,cob_add,cob_faces,Pi.add_apply,faces_apply,seed_cob]
    simp only [ih]
    rw [prism,act_plus]
    have t : act (grid n r).up (if s = [] then atom (vert x) else 0) z = 0 := by
      split
      · apply sum_eq_zero
        intro a h
        have u := (grid n r).rises h
        have b := (grid n r).bottom (vertex_mem x)
        simp [atom,show vert x ≠ a by intro c; rw [c] at b; omega]
      exact act_empty _ _
    rw [t,add_zero]
    apply switch
    have e := contraction x (prism s) z
    rw [prism_total] at e
    by_cases g : s.length = 1 <;> simpa [contract,act,simple,atom,g,eq_comm] using e

theorem simplex (n r : ℕ) : Sends (grid n r) simple := by
  constructor
  · intro y
    funext s
    rw [prism_law,faces_apply]
    rfl
  intro x
  exact prism_total [x]

end
end Presentation.Mesh
