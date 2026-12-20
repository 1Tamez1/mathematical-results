import Channel.BoxMetric

/-! Pairing with product chains. In particular the coboundary on a
sampled interval uses its two endpoints, including coincident endpoints. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {n r : ℕ}

lemma path_boundary (v w : V n) :
    act (line n).up (path v w) = atom (node w) + atom (node v) := by
  funext b
  change act touch _ b = _
  cases b with
  | inl i =>
    rw [touch_sum]
    change (∑ j ∈ near i, spanBit j w v) = _
    rw [span_sum]
    by_cases hw : w = i <;> by_cases hv : v = i <;> simp [atom,node,hw,hv]
  | inr j => simp [act,touch,atom,node]

lemma tensor_boundary (a : Box n r → Bit) (b : PathCell n → Bit) :
    act (grid n (r+1)).up (tensor a b) =
      tensor (act (grid n r).up a) b + tensor a (act (line n).up b) := by
  funext z
  rcases z with ⟨x,y⟩
  change act (both (grid n r) (line n)) _ (x,y) = _
  rw [both_apply]
  simp only [tensor,Pi.add_apply,act,sum_mul,mul_sum]

lemma tensor_pay (f : Box n (r+1) → Bit) (a : Box n r → Bit) (b : PathCell n → Bit) :
    (∑ x, f x * tensor a b x) = ∑ x, slice f b x * a x := by
  change (∑ x : Box n r × PathCell n, f x * tensor a b x) = _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [slice,sum_mul]
  exact sum_congr rfl fun j _ => by simp only [tensor]; ring

lemma pay_atom (f : Box n (r+1) → Bit) (a : Box n r) (b : PathCell n → Bit) :
    (∑ x, f x * tensor (atom a) b x) = slice f b a := by
  rw [tensor_pay]
  simp [atom]

lemma dual_slice (f : Box n (r+1) → Bit) (g : PathCell n → Bit) :
    slice (dual (grid n (r+1)) f) g =
      dual (grid n r) (slice f g) + slice f (act (line n).up g) := by
  funext a
  rw [← pay_atom,dual_apply,tensor_boundary]
  simp only [Pi.add_apply,mul_add,sum_add_distrib,tensor_pay,dual_atom]
  simp [atom]

lemma dual_node (f : Box n (r+1) → Bit) (w : V n) :
    slice (dual (grid n (r+1)) f) (atom (node w)) =
      dual (grid n r) (slice f (atom (node w))) := by
  rw [dual_slice,show act (line n).up (atom (node w)) = 0 from atom_node w]
  have z : slice f 0 = 0 := by ext; simp [slice]
  rw [z,add_zero]

lemma dual_path (f : Box n (r+1) → Bit) (v w : V n) :
    slice (dual (grid n (r+1)) f) (path v w) =
      dual (grid n r) (slice f (path v w)) +
        (slice f (atom (node w)) + slice f (atom (node v))) := by
  rw [dual_slice,path_boundary,slice_sum]

lemma dual_bottom (f : Box n r → Bit) :
    boxNorm n r 0 (dual (grid n r) f) = 0 :=
  (box_zero_iff _ _).mpr fun _ e => dual_low e f

lemma dual_path_bound (f : Box n (r+1) → Bit) (v w : V n) (h : ℕ) :
    boxNorm n r h (slice (dual (grid n (r+1)) f) (path v w)) ≤
      boxNorm n r h (dual (grid n r) (slice f (path v w))) +
        (boxNorm n r h (slice f (atom (node w))) + boxNorm n r h (slice f (atom (node v)))) := by
  rw [dual_path]
  exact (box_triangle _ _ _).trans (add_le_add le_rfl (box_triangle _ _ _))

end
end Channel.Overlap
