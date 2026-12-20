import Presentation.BoxContract

/-! The coning operation leaves each centered input box invariant.
Only a unit enlargement is needed when passing between incident cells. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {v w : Point n r} {a b : Box n r}

lemma Close.mono (h : Close d v w) (t : d ≤ e) : Close e v w := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases v with ⟨x,i⟩
    rcases w with ⟨y,j⟩
    rw [Close] at h
    refine ⟨ih h.1,?_⟩
    have := h.2
    unfold Gap at *
    omega

lemma left_touch {x y : PathCell n} (t : y ∈ touch x) :
    Gap 1 (atLeft x) (atLeft y) := by
  rcases x with i|i
  · obtain ⟨j,u,rfl⟩ := mem_image.mp t
    rcases neared.mp u with rfl|rfl <;> simp [Gap,atLeft]
    omega
  simp [touch] at t

lemma branches {Z : Type*} {T : Cells Z} {u v : Y × Z} (p : u ∈ both S T v) :
    u ∈ S.up v.1 ×ˢ {v.2} ∨ u ∈ {v.1} ×ˢ T.up v.2 := mem_union.mp p

lemma sweep_branches {Z : Type*}
    {P H : ℕ → Y → Finset Y} {Q K : ℕ → Z → Finset Z} {u v : Y × Z}
    (p : u ∈ sweepPair P H Q K 1 v) :
    u ∈ cross (H 1) (Q 0) v ∨ u ∈ cross (P 1) (K 1) v := mem_union.mp p

lemma close_face (t : b ∈ (grid n r).up a) : Close 1 (left a) (left b) := by
  induction r with
  | zero => simp [grid,point] at t
  | succ r ih =>
    rcases a with ⟨x,i⟩
    rcases b with ⟨y,j⟩
    rcases branches (S:=grid n r) (T:=line n) t with p|p
    · obtain ⟨h,z⟩ := mem_product.mp p
      have u : j = i := mem_singleton.mp z
      subst j
      exact ⟨ih h,Nat.le_succ _,Nat.le_succ _⟩
    obtain ⟨z,h⟩ := mem_product.mp p
    have u : y = x := mem_singleton.mp z
    subst y
    exact ⟨Close.self _ _,left_touch h⟩

lemma near_line {x y : PathCell n} {v : Fin (n+1)}
    (t : x ∈ travel (collapse v) 1 y) (a : Gap d v (atLeft x)) :
    Gap d v (atLeft y) := by
  rcases x with i|i <;> rcases y with j|j <;>
    simp [travel,active_mem,arc,collapse] at t
  unfold spanBit stepBit at t
  change Gap d v i at a
  change Gap d v j.castSucc
  simp only [Gap,Fin.coe_castSucc] at *
  split_ifs at t <;> first | omega | simp [cancel] at t

lemma near_pin (t : a ∈ pinH v 1 b) (h : Close d v (left a)) :
    Close d v (left b) := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases v with ⟨w,z⟩
    rcases a with ⟨x,i⟩
    rcases b with ⟨y,j⟩
    change Close d w (left x) ∧ Gap d z (atLeft i) at h
    rcases sweep_branches (P:=pinP w) (H:=pinH w) (Q:=along (collapse z))
      (K:=travel (collapse z)) t with p|p
    · obtain ⟨u,v⟩ := mem_product.mp p
      have e : i = j := by
        change i ∈ along (collapse z) 0 j at v
        rw [(pin_line z).start] at v
        exact mem_singleton.mp v
      subst j
      exact ⟨ih u h.1,h.2⟩
    obtain ⟨u,l⟩ := mem_product.mp p
    have e : y = vert w := ((pin w).finish.mp u).1
    subst y
    refine ⟨?_,near_line l h.2⟩
    rw [left_vertex]
    exact Close.self _ _

end
end Presentation.Mesh
