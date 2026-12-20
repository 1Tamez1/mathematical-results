import Channel.Prism
import Channel.Exchange

/-! Pullback of arbitrary cubical coefficient functions along the prism. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section
variable {n r m k : ℕ}

def pull (f : Box n r → Bit) : Co (Point n r) :=
  ∑ a, multiply (f a) (simple a)

lemma pull_at (f : Box n r → Bit) (s : List (Point n r)) :
    pull f s = ∑ a, f a * prism s a := sum_apply s _ _

lemma pull_vertex (f : Box n r → Bit) (x : Point n r) :
    pull f [x] = f (vert x) := by
  simp [pull_at,singleton_prism,atom]

def slice (f : Box n (r+1) → Bit) (g : PathCell n → Bit) (a : Box n r) : Bit :=
  ∑ b, f (a,b) * g b

lemma slice_node (f : Box n (r+1) → Bit) (w : V n) (a : Box n r) :
    slice f (atom (node w)) a = f (a,node w) := by
  simp [slice,atom]

lemma pull_tensor (f : Box n (r+1) → Bit) (g : PathCell n → Bit)
    (s : List (Point n r)) :
    (∑ a, f a * tensor (prism s) g a) = pull (slice f g) s := by
  rw [pull_at]
  change (∑ a : Box n r × PathCell n, f a * tensor (prism s) g a) = _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [slice,sum_mul]
  exact sum_congr rfl fun b _ => by simp only [tensor]; ring

theorem pull_split (f : Box n (r+1) → Bit) (s : List (Point n r × V n))
    (y z : Point n r) (v w : V n) :
    pull f (s ++ [(y,v),(z,w)]) =
      pull (slice f (atom (node w))) (s.map Prod.fst ++ [y,z]) +
      pull (slice f (path v w)) (s.map Prod.fst ++ [y]) := by
  simp only [pull_at f,prism_split,Pi.add_apply,mul_add,sum_add_distrib,pull_tensor]

/-- The two matrix identities used here are ordinary boundary commutation
and augmentation, including zero total in positive degrees. -/
structure Chain (F : Box n r → Box m k → Bit) : Prop where
  commutes : ∀ a, act (grid m k).up (F a) = edgeSum F a
  total : ∀ a, ∑ y ∈ (grid m k).base, F a y = baseBit (grid n r) a

def transfer (F : Box n r → Box m k → Bit) (y : Box m k) :=
  pull (fun a => F a y)

lemma Chain.boundary {F : Box n r → Box m k → Bit} (h : Chain F) :
    Boundary (grid m k) (transfer F) := by
  intro y
  funext s
  rw [faces_apply]
  simp only [transfer,pull_at]
  rw [pull,cob_sum,sum_apply]
  simp only [cob_multiply,multiply,prism_law]
  rw [← dual_apply (grid n r) (fun b => F b y),sum_comm (s:=(grid m k).up y)]
  apply sum_congr rfl
  intro b _
  rw [← sum_mul]
  exact congrArg (· * prism s b) (congrFun (h.commutes b) y).symm

theorem Chain.sends {F : Box n r → Box m k → Bit} (h : Chain F) :
    Sends (grid m k) (transfer F) := by
  refine ⟨h.boundary,?_⟩
  intro x
  simp only [transfer,pull_at]
  rw [sum_comm]
  simp only [← sum_mul,h.total,baseBit,ite_mul,one_mul,zero_mul,← sum_filter]
  simpa using prism_total [x]

theorem chain_extension (f : Point n r → Point m k) : Chain (extend f) :=
  ⟨grid_chain f,extend_total f⟩

end
end Channel.Overlap

