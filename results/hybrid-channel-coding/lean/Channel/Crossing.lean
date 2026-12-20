import Channel.BoxFaces
import Channel.HullBox
import Presentation.BoxReal

/-! A relative Stokes identity. Integration means summation in parity
over the maximal elementary cubes. It factors into one interval per axis. -/
namespace Channel.Crossing
open Presentation.Mesh Presentation.Antipode Finset Channel.Overlap Channel.HullBox
open scoped Classical
noncomputable section

variable {n r k m : ℕ}

def total : {r : ℕ} → (Box n r → Bit) → Bit
  | 0, f => f ()
  | _+1, f => total (slice f (path 0 (Fin.last n)))

lemma total_zero (n r : ℕ) : total (0 : Box n r → Bit) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [total,show slice (0 : Box n (r+1) → Bit) (path 0 (Fin.last n)) = 0
      by funext a; simp [slice]]
    exact ih

lemma total_add (f g : Box n r → Bit) : total (f+g) = total f + total g := by
  induction r with
  | zero => rfl
  | succ r ih => rw [total,slice_add,ih,total,total]

def Edge (a : Box n r) :=
  ∃ i : Fin r, coord (left a) i = 0 ∨ coord (left a) i = Fin.last n

lemma edge_inherit {a : Box n r} (h : Edge a) (b : PathCell n) :
    Edge (r:=r+1) (a,b) := by
  obtain ⟨i,u⟩ := h
  exact ⟨i.succ,u⟩

lemma relative (f : Box n r → Bit) (h : ∀ a, Edge a → f a = 0) :
    total (dual (grid n r) f) = 0 := by
  induction r with
  | zero => exact dual_low (S:=grid n 0) (y:=()) rfl f
  | succ r ih =>
    have t : slice f (atom (node (Fin.last n))) = 0 := by
      funext a
      rw [slice_node]
      exact h _ ⟨0,Or.inr rfl⟩
    have e : slice f (atom (node 0)) = 0 := by
      funext a
      rw [slice_node]
      exact h _ ⟨0,Or.inl rfl⟩
    rw [total,dual_path,t,e,zero_add,add_zero]
    apply ih
    intro a u
    exact sum_eq_zero fun b _ => by rw [h _ (edge_inherit u b),zero_mul]

lemma boundary (f : Box n (r+1) → Bit)
    (side : ∀ a, Edge a → ∀ b, f (a,b) = 0)
    (bottom : ∀ a, f (a,node 0) = 0) :
    total (dual (grid n (r+1)) f) = total (fun a : Box n r => f (a,node (Fin.last n))) := by
  have t := relative (slice f (path 0 (Fin.last n))) (fun a u =>
    sum_eq_zero fun b _ => by rw [side a u b,zero_mul])
  have e : slice f (atom (node 0)) = 0 := by
    funext a
    rw [slice_node,bottom]
    rfl
  rw [total,dual_path,e,add_zero,total_add,t,zero_add]
  exact congrArg total (funext fun a => slice_node f _ a)

def top (F : Box n (r+1) → Box m k → Bit) (a : Box n r) := F (a,node (Fin.last n))

lemma top_chain {F : Box n (r+1) → Box m k → Bit} (h : Chain F) : Chain (top F) := by
  constructor
  · intro a
    funext y
    rw [top,h.commutes]
    have w := congrFun (dual_node (fun b => F b y) (Fin.last n)) a
    rw [slice_node,show slice (fun b => F b y) (atom (node (Fin.last n))) =
      fun b : Box n r => top F b y from funext (fun z => slice_node _ _ _)] at w
    exact w
  intro a
  simp only [top,h.total,baseBit,vertex_iff]
  change (if (grid n r).dim a + 0 = 0 then (1:Bit) else 0) = _
  rw [Nat.add_zero]

end
end Channel.Crossing
