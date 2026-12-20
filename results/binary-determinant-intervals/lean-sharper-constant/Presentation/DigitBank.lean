import Presentation.Inflate

/-! Generating all signed digits between two powers of two. Two new
variables, each the negative of a previous subset sum, double the range. -/
namespace Presentation.DetRange
open Matrix Finset
noncomputable section
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {u v s : ℤ}

def Covers (x : X → ℤ) (s : ℤ) :=
  ∃ w : X → ℤ, (∀ i, Bit (w i)) ∧ ∑ i, w i * x i = s

def RangeAt (X : Type) [Fintype X] [DecidableEq X] (u v : ℤ) :=
  ∃ (A : Matrix X X ℤ) (x : X → ℤ) (a : X),
    Binary A ∧ A.det = 1 ∧ A *ᵥ x = pick a ∧ ∀ t : ℤ, u ≤ t → t ≤ v → Covers x t

omit [DecidableEq X] in
lemma Covers.add {x : X → ℤ} (h : Covers x u) (s : ℤ) {t : ℤ} (tbit : Bit t) :
    Covers (Sum.elim x (fun _ : Unit => -s)) (u - t*s) := by
  obtain ⟨w,wb,wv⟩ := h
  refine ⟨Sum.elim w (fun _ => t),?_,?_⟩
  · rintro (i|i)
    · exact wb i
    exact tbit
  simp [Fintype.sum_sum_type,wv,sub_eq_add_neg]

lemma RangeAt.grow {g k : ℤ} (h : RangeAt X u v) (lo : u ≤ s) (hi : s ≤ v)
    (all : ∀ t : ℤ, g ≤ t → t ≤ k → (u ≤ t ∧ t ≤ v) ∨ (u ≤ t+s ∧ t+s ≤ v)) :
    RangeAt (X ⊕ Unit) g k := by
  obtain ⟨A,x,a,ab,det,act,c⟩ := h
  obtain ⟨w,wb,wv⟩ := c s lo hi
  let R : Matrix Unit X ℤ := of (fun _ j => w j)
  let y := Sum.elim x (fun _ : Unit => -s)
  refine ⟨fromBlocks A 0 R 1,y,Sum.inl a,
    binary_blocks ab binary_zero (fun _ j => wb j) binary_one,?_,?_,?_⟩
  · rw [det_fromBlocks_zero₁₂,det,det_one,one_mul]
  · unfold y
    rw [blocks_action,act,zero_mulVec,add_zero,one_mulVec,pick_left]
    have z : R *ᵥ x + (fun _ => -s) = 0 := by
      ext i
      change (∑ j, w j*x j) + -s = 0
      rw [wv,add_neg_cancel]
    rw [z]
  intro t t1 t2
  rcases all t t1 t2 with h|h
  · simpa only [zero_mul,sub_zero] using (c t h.1 h.2).add s zero_bit
  simpa only [one_mul,add_sub_cancel_right] using (c _ h.1 h.2).add s one_bit

lemma start : RangeAt Unit 0 1 := by
  refine ⟨1,fun _ => 1,(),binary_one,det_one,?_,?_⟩
  · rw [one_mulVec]; ext i; simp [pick]
  intro t p q
  exact ⟨fun _ => t,fun _ => by change t = 0 ∨ t = 1; omega,by simp⟩

lemma double_range (h : RangeAt X (-u) u) (pos : 0 ≤ u) :
    RangeAt ((X ⊕ Unit) ⊕ Unit) (-(u*2)) (u*2) := by
  have v : RangeAt (X ⊕ Unit) (-(u*2)) u := h.grow (s:=u) (by omega) le_rfl (by omega)
  exact v.grow (s:=-u) (by omega) (by omega) (by omega)

theorem bank (k : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X),
      Fintype.card X = 2+2*k ∧ RangeAt X (-(2^k)) (2^k) := by
  induction k with
  | zero =>
    refine ⟨Unit ⊕ Unit,inferInstance,inferInstance,by simp,?_⟩
    rw [pow_zero]
    exact start.grow (s:=1) zero_le_one le_rfl (by omega)
  | succ k ih =>
    obtain ⟨Y,f,d,sz,r⟩ := ih
    refine ⟨(Y ⊕ Unit) ⊕ Unit,inferInstance,inferInstance,?_,?_⟩
    · simp [sz]; omega
    rw [pow_succ]
    exact double_range r (by positivity)

end
end Presentation.DetRange
