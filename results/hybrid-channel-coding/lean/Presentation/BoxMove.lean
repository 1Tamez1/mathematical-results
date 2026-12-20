import Presentation.BoxOverlap

/-! A separate map in each degree. H i is a homotopy from P (i−1)
to P i, with homotopy at zero equal to zero. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {S : Cells Y} {F G : Y → Co X} {d k l : ℕ} {a b : ℝ}

variable {P H : ℕ → Y → Finset Y}

def act (M : Y → Finset Y) (f : Y → Bit) (y : Y) := ∑ z ∈ M y, f z

structure Motion (S : Cells Y) (P H : ℕ → Y → Finset Y) : Prop where
  start : ∀ y, P 0 y = {y}
  first : ∀ y, H 0 y = ∅
  commute : ∀ i f y, act S.up (act (P i) f) y = act (P i) (act S.up f) y
  path : ∀ i f y, act S.up (act (H (i+1)) f) y + act (H (i+1)) (act S.up f) y =
      act (P i) f y + act (P (i+1)) f y

def move (S : Cells Y) (P H : ℕ → Y → Finset Y) (F : Y → Co X) (y : Y) :=
  faces (P (S.dim y)) F y + cob (faces (H (S.dim y)) F y)

lemma pull_faces (K : Y → Finset Y) (p : Boundary S F) (y : Y) :
    cob (faces K F y) = faces K (faces S.up F) y := by
  rw [cob_faces]
  rw [show (fun z => cob (F z)) = faces S.up F from funext p]

lemma Motion.cob (h : Motion S P H) (p : Boundary S F) (i : ℕ) (y : Y) :
    Antipode.cob (faces (P i) F y) = faces S.up (faces (P i) F) y := by
  rw [pull_faces _ p]
  funext s
  simpa only [faces_apply,act] using (h.commute i (fun z => F z s) y).symm

lemma Motion.shift (h : Motion S P H) (p : Boundary S F) (i : ℕ) (y : Y) :
    faces S.up (faces (H (i+1)) F) y + Antipode.cob (faces (H (i+1)) F y) =
      faces (P i) F y + faces (P (i+1)) F y := by
  rw [pull_faces _ p]
  funext s
  simpa only [faces_apply,act,Pi.add_apply] using h.path i (fun z => F z s) y

lemma comp (f g : Co X) : f + (g + f) = g := by
  rw [add_left_comm,self_cancel,add_zero]

lemma Motion.valid (h : Motion S P H) (p : Boundary S F) :
    Boundary S (move S P H F) := by
  intro y
  let i := S.dim y
  have b : faces S.up (move S P H F) y =
      faces S.up (faces (P (i+1)) F) y +
        Antipode.cob (faces S.up (faces (H (i+1)) F) y) := by
    rw [cob_faces,faces,faces,faces,← sum_add_distrib]
    apply sum_congr rfl
    intro z t
    rw [move,S.rises t]
  have v := congrArg Antipode.cob (h.shift p i y)
  rw [cob_add,cob_twice,add_zero,cob_add] at v
  rw [b,v,← h.cob p,comp,move,cob_add,cob_twice,add_zero]

theorem Motion.sends (h : Motion S P H) (p : Sends S F) :
    Sends S (move S P H F) := by
  refine ⟨h.valid p.law,?_⟩
  intro x
  refine Eq.trans (sum_congr rfl ?_) (p.total x)
  intro y u
  simp [move,S.bottom u,faces,h.start,h.first,cob_zero]

end
end Presentation.Mesh
