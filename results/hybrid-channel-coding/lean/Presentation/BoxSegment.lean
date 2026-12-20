import Presentation.BoxColumn
import Mathlib.Data.Fintype.Sum

/-! The linear map of chains on the line induced by a vertex map,
and the linear sweep from one such map to another. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {n : ℕ}

variable {p q : Fin (n+1) → Fin (n+1)}

def route (p : Fin (n+1) → Fin (n+1)) : PathCell n → PathCell n → Bit
  | .inl y, .inl x => atom (p x) y
  | .inr j, .inr i => spanBit j (p i.castSucc) (p i.succ)
  | _, _ => 0

def arc (p q : Fin (n+1) → Fin (n+1)) : PathCell n → PathCell n → Bit
  | .inr j, .inl x => spanBit j (p x) (q x)
  | _, _ => 0

def active [Fintype Y] (a : Y → Y → Bit) (y : Y) := univ.filter (fun z => a y z ≠ 0)

lemma active_mem [Fintype Y] {a : Y → Y → Bit} {y z : Y} :
    z ∈ active a y ↔ a y z ≠ 0 := by simp [active]

lemma active_act [Fintype Y] (a : Y → Y → Bit) (z y : Y) :
    act (active a) (atom z) y = a y z := by
  rw [atom_act]
  rcases bit_options (a y z) with h|h <;> simp [active,h]

lemma atom_node (x : Fin (n+1)) : act touch (atom (node x)) = 0 := by
  funext y
  rcases y with i|j
  · rw [touch_sum]
    simp [atom,node,link]
  simp [act,touch]

lemma atom_link (j : Fin n) :
    act touch (atom (link j)) = atom (node j.castSucc) + atom (node j.succ) := by
  funext y
  rcases y with i|t
  · rw [atom_act]
    have b : link j ∈ touch (node i) ↔ j ∈ near i := by simp [touch,link]
    simp only [b,Pi.add_apply,endpoints,atom]
    simp [node]
    split_ifs <;> rfl
  simp [act,touch,atom,node]

lemma act_plus (M : Y → Finset Y) (f g : Y → Bit) (y : Y) :
    act M (f+g) y = act M f y + act M g y := by
  simp [act,sum_add_distrib]

lemma act_empty (M : Y → Finset Y) (y : Y) : act M 0 y = 0 := by
  simp [act]

lemma route_commutes (p : Fin (n+1) → Fin (n+1)) (f : PathCell n → Bit)
    (y : PathCell n) :
    act touch (act (active (route p)) f) y = act (active (route p)) (act touch f) y := by
  refine by_atoms ((asHom touch).comp (asHom (active (route p))))
    ((asHom (active (route p))).comp (asHom touch)) ?_ f y
  intro z y
  change act touch (act (active (route p)) (atom z)) y =
    act (active (route p)) (act touch (atom z)) y
  rcases z with i|j
  · rw [atom_node,act_empty]
    rcases y with a|b
    · rw [touch_sum]
      simp [active_act,route,link]
    simp [act,touch]
  rw [atom_link,act_plus,active_act,active_act]
  rcases y with a|b
  · rw [touch_sum]
    simp only [active_act,route,link,span_sum]
  simp [route,act,touch]

end
end Presentation.Mesh
