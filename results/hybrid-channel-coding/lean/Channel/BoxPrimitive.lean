import Channel.BoxFaces

/-! The transpose of the axis-by-axis contraction and its slices. -/
namespace Channel.Overlap
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {n r : ℕ}

def primitive (f : Box n r → Bit) (z : Point n r) (a : Box n r) :=
  ∑ b, f b * contract z (atom a) b

lemma primitive_apply (f : Box n r → Bit) (z : Point n r) (g : Box n r → Bit) :
    (∑ a, primitive f z a * g a) = ∑ b, f b * contract z g b := by
  simp only [primitive,sum_mul,contract]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp [act,mul_sum,atom]

lemma primitive_law (f : Box n r → Bit) (z : Point n r) (a : Box n r) :
    dual (grid n r) (primitive f z) a + primitive (dual (grid n r) f) z a =
      f a + f (vert z) * baseBit (grid n r) a := by
  rw [dual_atom,primitive_apply,primitive,dual_apply,← sum_add_distrib]
  simp only [← mul_add]
  have t (y : Box n r) := (add_comm _ _).trans (contraction z (atom a) y)
  simp only [t,mul_add,sum_add_distrib]
  simp [atom,baseBit,mul_ite]

lemma primitive_fills (f : Box n r → Bit) (z : Point n r) {h : ℕ} (p : 0 < h)
    (c : ∀ a, (grid n r).dim a = h+1 → dual (grid n r) f a = 0)
    (b : Box n r) (e : (grid n r).dim b = h) :
    dual (grid n r) (primitive f z) b = f b := by
  have t := primitive_law f z b
  have v : primitive (dual (grid n r) f) z b = 0 := by
    apply sum_eq_zero
    intro a _
    by_cases q : contract z (atom b) a = 0
    · rw [q,mul_zero]
    obtain ⟨w,u,g⟩ := contract_ne _ q
    have d : b = w := by simpa [atom] using g
    subst w
    have dim := (pin z).one u
    rw [c a (by omega),zero_mul]
  have low : b ∉ (grid n r).base := fun u => p.ne' (e.symm.trans ((grid n r).bottom u))
  simpa only [v,baseBit,if_neg low,mul_zero,add_zero] using t

lemma sweeping_atom (x : Point n r) (u : V n) (a : Box n r) (g : PathCell n → Bit) :
    contract (r:=r+1) (x,u) (tensor (atom a) g) =
      tensor (contract x (atom a)) g +
        fun z => tensor (atom (vert x)) (act (travel (collapse u) 1) g) z *
          baseBit (grid n r) a := by
  funext z
  rcases z with ⟨b,c⟩
  rw [tensor_pin,Pi.add_apply]
  have e : (∑ i ∈ (grid n r).base, atom a i) = baseBit (grid n r) a := by
    simp [atom,baseBit]
  rw [e]
  simp only [tensor]
  ring

lemma slice_primitive (f : Box n (r+1) → Bit) (x : Point n r) (u : V n)
    (g : PathCell n → Bit) (a : Box n r) :
    slice (primitive f (r:=r+1) (x,u)) g a =
    primitive (slice f g) x a +
      slice f (act (travel (collapse u) 1) g) (vert x) * baseBit (grid n r) a := by
  rw [← pay_atom,primitive_apply,sweeping_atom]
  simp only [Pi.add_apply,mul_add,sum_add_distrib,← mul_assoc,← sum_mul]
  rw [tensor_pay,pay_atom]
  rfl

lemma sweep_path (f : Box n (r+1) → Bit) (x : Point n r) (u v w : V n) :
    slice (primitive f (r:=r+1) (x,u)) (path v w) = primitive (slice f (path v w)) x := by
  funext a
  rw [slice_primitive]
  simp [slice,kill_path]

lemma sweep_node (f : Box n (r+1) → Bit) (x : Point n r) (u w : V n) :
    slice (primitive f (r:=r+1) (x,u)) (atom (node w)) =
    primitive (slice f (atom (node w))) x +
      fun a => slice f (path u w) (vert x) * baseBit (grid n r) a := by
  funext a
  rw [slice_primitive,show act (travel (collapse u) 1) (atom (node w)) = path u w from
    funext (along_path _ _)]
  rfl

end
end Channel.Overlap
