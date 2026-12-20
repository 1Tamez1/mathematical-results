import Presentation.BoxFill

/-! Every fixed coordinate of a cell in a sample prism is inherited
from one of the sample points. Its index can depend on the coordinate. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {v w : Point n r} {a b : Box n r}

variable {s : List (Point n r)}

def Inherited : {r : ℕ} → List (Point n r) → Box n r → Prop
  | 0, _, _ => True
  | _+1, s, (a,i) =>
      Inherited (s.map Prod.fst) a ∧ ∀ x, i = node x → x ∈ s.map Prod.snd

lemma inherited_head (v : Point n r) (s : List (Point n r)) :
    Inherited (v::s) (vert v) := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases v with ⟨x,i⟩
    refine ⟨ih x (s.map Prod.fst),?_⟩
    simp [node]

lemma inherited_extend (t : a ∈ pinH v 1 b) (h : Inherited s a) :
    Inherited (v::s) b := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases v with ⟨w,z⟩
    rcases a with ⟨x,i⟩
    rcases b with ⟨y,j⟩
    rw [Inherited] at h
    rw [Inherited,List.map_cons,List.map_cons]
    rcases sweep_branches (P:=pinP w) (H:=pinH w) (Q:=along (collapse z))
      (K:=travel (collapse z)) t with p|p
    · obtain ⟨u,v⟩ := mem_product.mp p
      have e : i = j := by
        change i ∈ along (collapse z) 0 j at v
        rw [(pin_line z).start] at v
        exact mem_singleton.mp v
      subst j
      exact ⟨ih u h.1,fun a b => List.mem_cons_of_mem _ (h.2 a b)⟩
    obtain ⟨u,l⟩ := mem_product.mp p
    have e : y = vert w := ((pin w).finish.mp u).1
    subst y
    refine ⟨inherited_head _ _,?_⟩
    intro a e
    subst j
    change i ∈ travel (collapse z) 1 (node a) at l
    rcases i with c|c <;> simp [travel,active_mem,arc,node] at l

lemma prism_inherits (p : prism s b ≠ 0) : Inherited s b := by
  induction s generalizing b with
  | nil => exact (p rfl).elim
  | cons x s ih =>
    rw [prism,Pi.add_apply] at p
    by_cases h : s = []
    · subst s
      have t : b = vert x := by
        by_contra v
        simp [prism,contract,act_empty,atom,Ne.symm v] at p
      rw [t]
      exact inherited_head _ _
    rw [if_neg h,Pi.zero_apply,add_zero] at p
    obtain ⟨a,u,v⟩ := contract_ne _ p
    exact inherited_extend u (ih v)

lemma induced_ne {f : Point n r → Point m k} {z : Box m k}
    (p : induced f z s ≠ 0) :
    ∃ b, extend f b z ≠ 0 ∧ Inherited s b := by
  rw [induced_at] at p
  by_contra! h
  apply p
  refine sum_eq_zero fun y _ => ?_
  by_cases b : extend f y z = 0
  · rw [b,zero_mul]
  have v : prism s y = 0 := by
    by_contra w
    exact h y b (prism_inherits w)
  rw [v,mul_zero]

end
end Presentation.Mesh
