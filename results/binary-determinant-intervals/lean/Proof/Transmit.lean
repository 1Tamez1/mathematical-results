import Proof.Pieces
import Proof.HadamardOrder

/-! Mix the columns of the signed array with a Sylvester matrix
and include all cyclic translates to obtain a Hadamard matrix. -/
namespace BD.Seq
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {q k : ℕ} [NeZero (4*q)]

omit [DecidableEq X] in
lemma sylvester (sz : Fintype.card X = 4^k) : Nonempty (Orthogonal X) := by
  have ha : Presentation.DetRange.Order (4^k) := by
    have := tensor_order (2*k) 0
    simpa [pow_mul] using this
  obtain ⟨Y,f,c,⟨H⟩⟩ := ha
  let e := Fintype.equivOfCardEq (sz.trans c.symm)
  refine ⟨⟨fun i j => H.H (e i) (e j),e.symm H.zero,?_,fun i j => H.sign _ _,?_⟩⟩
  · intro i; simp [H.constant]
  intro i j
  rw [e.sum_comp (fun y => H.H y (e i)*H.H y (e j)),H.dot,sz,c,e.injective.eq_iff]

def mix (H : Orthogonal X) (x : X → ℤ) (i : X) := ∑ j, H.H i j * x j

omit [DecidableEq X] in
lemma mix_sign (H : Orthogonal X) (x : X → ℤ) (h : Line x True) (i : X) :
    unitSign (mix H x i) := by
  obtain ⟨j,s,z⟩ := h.live trivial
  rw [mix,Fintype.sum_eq_single j (by intro l ne; rw [z l ne,mul_zero])]
  exact sign_mul (H.sign i j) s

omit [DecidableEq X] in
lemma mix_dot (H : Orthogonal X) (x y : X → ℤ) :
    (∑ i, mix H x i * mix H y i) = (Fintype.card X:ℤ)*∑ j, x j * y j := by
  unfold mix
  simp only [sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [mul_sum]
  rw [sum_comm]
  have u (l : X) : ∑ i, H.H i j * x j * (H.H i l * y l) =
      (if j=l then (Fintype.card X:ℤ) else 0) * (x j * y l) := by
    rw [←H.dot,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [u,ite_mul,zero_mul]
  simp

def transmit (H : Orthogonal X) (F : ArrayOn X (4*q)) :
    Matrix (X × ZMod (4*q)) (X × ZMod (4*q)) ℤ :=
  of fun r c => mix H (fun j => F c.1 j (r.2+c.2)) r.1

theorem transmit_sign (H : Orthogonal X) {F : ArrayOn X (4*q)}
    (d : Design F (bands q q) (spike q q)) : Sign (transmit H F) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  have line := d.line j (x+y)
  rw [eq_true (full_bands _)] at line
  exact mix_sign H _ line _

theorem transmit_dot (H : Orthogonal X) {F : ArrayOn X (4*q)}
    (d : Design F (bands q q) (spike q q)) (a b : X × ZMod (4*q)) :
    (∑ r, transmit H F r a * transmit H F r b) =
      if a=b then (Fintype.card (X × ZMod (4*q)):ℤ) else 0 := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [transmit,of_apply,mix_dot]
  rw [←mul_sum,sum_comm]
  have e (l : X) :
      ∑ t, F i l (t+x)*F j l (t+y) = corr (F i l) (F j l) (y-x) := by
    apply Fintype.sum_equiv (Equiv.addRight x) _ _
    intro t
    change _ = F i l (t+x)*F j l (t+x+(y-x))
    rw [show t+x+(y-x)=t+y by ring]
  simp_rw [e]
  rw [d.cross]
  by_cases a : i=j <;> by_cases b : x=y <;>
    simp [a,b,spike,Fintype.card_prod,ZMod.card,sub_eq_zero,eq_comm (a:=y)]

lemma order_from_dots {n : ℕ} (size : Fintype.card X = n) (A : Matrix X X ℤ) (s : Sign A)
    (dots : ∀ i j, (∑ r, A r i * A r j) = if i=j then (Fintype.card X:ℤ) else 0) :
    HadamardOrder n := by
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin n) = Fintype.card X by simp [size])
  refine ⟨of (fun i j => A (e i) (e j)),fun i j => s _ _,?_⟩
  ext i j
  calc
    _ = ∑ r, A r (e i) * A r (e j) := e.sum_comp (fun r => A r (e i) * A r (e j))
    _ = _ := by
      simp only [dots,size,e.injective.eq_iff,smul_apply,one_apply]
      split <;> simp

/-- Each complementary summand costs two powers of two. -/
theorem Pieces.hadamard (a : Pieces q k) : HadamardOrder (2^(2*k+2)*q) := by
  obtain ⟨X,f,g,F,sz,d⟩ := a.array le_rfl
  obtain ⟨H⟩ := sylvester sz
  apply order_from_dots _ _ (transmit_sign H d) (transmit_dot H d)
  rw [Fintype.card_prod,ZMod.card,sz,pow_add,pow_mul]
  ring

end
end BD.Seq
