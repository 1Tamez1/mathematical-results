import Presentation.BoxCoordinates

/-! Collapse a cubical grid onto an arbitrary vertex, one coordinate at
a time. The homotopy is suitable both for filling and for localization. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {P H : ℕ → Y → Finset Y}

structure Pin (S : Cells Y) (P H : ℕ → Y → Finset Y) (v : Y) : Prop
  extends Motion S P H, Steps S P H where
  finish : ∀ {y z}, z ∈ P 1 y ↔ y = v ∧ z ∈ S.base

lemma Pin.pair {Z : Type*} {T : Cells Z} {Q K : ℕ → Z → Finset Z} {u : Y} {v : Z}
    (p : Pin S P H u) (q : Pin T Q K v) :
    Pin (S.prod T) (stack P Q) (sweepPair P H Q K) (u,v) := by
  refine ⟨p.toMotion.stack q.toMotion p.toSteps,p.toSteps.stack q.toSteps,?_⟩
  rintro ⟨y,z⟩ ⟨a,b⟩
  simp only [stack,cross,mem_product,p.finish,q.finish,Prod.mk.injEq,Cells.prod]
  tauto

def collapse (x : Fin (n+1)) (i : ℕ) (y : Fin (n+1)) := if i=0 then y else x

lemma pin_line (x : Fin (n+1)) :
    Pin (line n) (along (collapse x)) (travel (collapse x)) (node x) := by
  refine ⟨on_line (by ext y; simp [collapse]),line_steps _,?_⟩
  rintro (a|a) (b|b) <;> simp [along,active_mem,route,spanBit,cancel,atom,collapse,node,line,
    eq_comm]

def pinP : {r : ℕ} → Point n r → ℕ → Box n r → Finset (Box n r)
  | 0, _, _, y => {y}
  | _+1, (a,b), i, y => stack (pinP a) (along (collapse b)) i y

def pinH : {r : ℕ} → Point n r → ℕ → Box n r → Finset (Box n r)
  | 0, _, _, _ => ∅
  | _+1, (a,b), i, y =>
      sweepPair (pinP a) (pinH a) (along (collapse b)) (travel (collapse b)) i y

theorem pin (v : Point n r) : Pin (grid n r) (pinP v) (pinH v) (vert v) := by
  induction r with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · constructor <;> simp [pinP,pinH,grid,point,act,cancel]
    · constructor <;> simp [pinP,pinH,grid,point]
    rintro ⟨⟩ ⟨⟩
    simp [pinP,vert,grid,point]
  | succ r ih =>
    rcases v with ⟨a,b⟩
    exact (ih a).pair (pin_line b)

def contract (v : Point n r) (w : Box n r → Bit) := act (pinH v 1) w

theorem contraction (v : Point n r) (w : Box n r → Bit) (y : Box n r) :
    act (grid n r).up (contract v w) y + contract v (act (grid n r).up w) y =
      w y + if y = vert v then ∑ x ∈ (grid n r).base, w x else 0 := by
  have t := (pin v).path 0 w y
  have f : pinP v 1 y = if y = vert v then (grid n r).base else ∅ := by
    ext z
    rw [(pin v).finish]
    split <;> simp_all
  have g : act (pinP v 0) w y = w y := by rw [act,(pin v).start,sum_singleton]
  have z : act (pinP v 1) w y = if y = vert v then ∑ x ∈ (grid n r).base, w x else 0 := by
    rw [act,f]
    split <;> simp
  rw [g,z] at t
  exact t

end
end Presentation.Mesh
