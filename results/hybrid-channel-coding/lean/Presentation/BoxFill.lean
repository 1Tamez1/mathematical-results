import Presentation.BoxExtend

/-! Boundary preservation of the recursive extension. The input map is
arbitrary. Only the subsequent counting step needs a regularity bound. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {s : ℕ} {f : Point n r → Point m k} {a b : Box n r} {z : Box m k}

lemma edge_total (f : Point n r → Point m k) (a : Box n r) :
    ∑ y ∈ (grid m k).base, edgeSum (extend f) a y = 0 := by
  unfold edgeSum
  rw [dual_sum]
  simp only [extend_total]
  exact dual_base _ _

lemma edge_closed (f : Point n r → Point m k) (a : Box n r)
    (ih : ∀ b, a ∈ (grid n r).up b →
      act (grid m k).up (extend f b) = edgeSum (extend f) b) :
    act (grid m k).up (edgeSum (extend f) a) = 0 := by
  funext y
  rw [act]
  unfold edgeSum
  rw [dual_sum]
  refine Eq.trans (dual_ext ?_) (dual_twice _ (fun b => extend f b y) a)
  intro b g
  exact congrFun (ih b g) y

lemma grid_chain (f : Point n r → Point m k) (a : Box n r) :
    act (grid m k).up (extend f a) = edgeSum (extend f) a := by
  by_cases h : (grid n r).dim a = 0
  · funext y
    rw [edgeSum,dual_low h]
    apply sum_eq_zero
    intro z t
    by_contra v
    have := (extended_dim v).trans h
    have := (grid m k).rises t
    omega
  have v := edge_closed f a (fun b _ => grid_chain f b)
  rw [extend_high f h]
  funext y
  have c := contraction (f (left a)) (edgeSum (extend f) a) y
  rw [v,edge_total] at c
  simpa only [contract,act_empty,add_zero,ite_self] using c
termination_by (grid n r).dim a
decreasing_by have := (grid n r).rises (by assumption : a ∈ (grid n r).up b); omega

def multiply (a : Bit) (f : Co X) : Co X := fun s => a*f s

lemma cob_multiply (a : Bit) (f : Co X) : cob (multiply a f) = multiply a (cob f) := by
  rcases bit_options a with h|h
  · have g (t : Co X) : multiply a t = 0 := by ext; simp [multiply,h]
    rw [g,cob_zero,g]
  have g (t : Co X) : multiply a t = t := by ext; simp [multiply,h]
  rw [g,g]

def induced (f : Point n r → Point m k) (y : Box m k) : Co (Point n r) :=
  ∑ a, multiply (extend f a y) (simple a)

lemma induced_at (f : Point n r → Point m k) (y : Box m k) (s : List (Point n r)) :
    induced f y s = ∑ a, extend f a y * prism s a := sum_apply s _ _

lemma induced_law (f : Point n r → Point m k) : Boundary (grid m k) (induced f) := by
  intro y
  funext s
  rw [faces_apply]
  simp only [induced_at]
  rw [induced,cob_sum,sum_apply]
  simp only [cob_multiply,multiply,prism_law]
  rw [← dual_apply (grid n r) (fun b => extend f b y),sum_comm (s:=(grid m k).up y)]
  apply sum_congr rfl
  intro b _
  rw [← sum_mul]
  exact congrArg (· * prism s b) (congrFun (grid_chain f b) y).symm

theorem induced_sends (f : Point n r → Point m k) :
    Sends (grid m k) (induced f) := by
  refine ⟨induced_law _,?_⟩
  intro x
  simp only [induced_at]
  rw [sum_comm]
  simp only [← sum_mul,extend_total,baseBit,ite_mul,one_mul,zero_mul,← sum_filter]
  simpa using prism_total [x]

end
end Presentation.Mesh
