import Presentation.BoxSegment

/-! Sweeping arbitrary vertex positions on the line. The homotopy
identity reduces to the alternating sum of four cuts on each edge. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {n : ℕ}

variable {p q : Fin (n+1) → Fin (n+1)}

lemma arc_moves (p q : Fin (n+1) → Fin (n+1)) (f : PathCell n → Bit)
    (y : PathCell n) :
    act touch (act (active (arc p q)) f) y + act (active (arc p q)) (act touch f) y =
      act (active (route p)) f y + act (active (route q)) f y := by
  let V := asHom (active (arc p q))
  let D := asHom (touch (n:=n))
  refine by_atoms (D.comp V + V.comp D)
    (asHom (active (route p)) + asHom (active (route q))) ?_ f y
  intro z y
  change act touch (act (active (arc p q)) (atom z)) y +
      act (active (arc p q)) (act touch (atom z)) y =
      act (active (route p)) (atom z) y + act (active (route q)) (atom z) y
  rw [active_act,active_act]
  rcases z with i|j
  · rw [atom_node,act_empty,add_zero]
    rcases y with a|b
    · rw [touch_sum]
      simp only [active_act,arc,route,link,span_sum]
    simp [act,touch,route]
  rw [atom_link,act_plus,active_act,active_act]
  rcases y with a|b
  · rw [touch_sum]
    simp [active_act,route,arc,link]
  simp [act,touch,arc,route,spanBit]
  ac_rfl

lemma route_id (y : PathCell n) : active (route id) y = {y} := by
  ext z
  rw [active_mem,mem_singleton]
  rcases y with i|j <;> rcases z with k|l <;> simp [route,span_simple,atom]

lemma arc_same (p : Fin (n+1) → Fin (n+1)) (y : PathCell n) :
    active (arc p p) y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z
  rw [active_mem]
  rcases y with i|j <;> rcases z with k|l <;> simp [arc,spanBit,cancel]

def along (p : ℕ → Fin (n+1) → Fin (n+1)) (i : ℕ) := active (route (p i))

def travel (p : ℕ → Fin (n+1) → Fin (n+1)) (i : ℕ) :=
  active (arc (p (i-1)) (p i))

lemma on_line {p : ℕ → Fin (n+1) → Fin (n+1)} (a : p 0 = id) :
    Motion (line n) (along p) (travel p) := by
  refine ⟨?_,?_,fun i => route_commutes (p i),fun i => arc_moves (p i) (p (i+1))⟩
  · intro y
    rw [along,a,route_id]
  exact arc_same _

lemma line_steps (p : ℕ → Fin (n+1) → Fin (n+1)) :
    Steps (line n) (along p) (travel p) := by
  constructor
  · rintro i (a|b) (c|d) h <;> simp [along,active_mem,route,line] at *
  rintro i (a|b) (c|d) h <;> simp [travel,active_mem,arc,line] at *

end
end Presentation.Mesh
