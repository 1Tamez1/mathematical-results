import Presentation.Capacity

/-! A strengthened signed digit bank. The source equation is a unit row
and the exact total magnitude is the length of the covered interval. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

def mass (x : X → ℤ) := ∑ i, |x i|

lemma mass_sum (x : X → ℤ) (y : Y → ℤ) :
    mass (Sum.elim x y) = mass x + mass y := by
  simp [mass,Fintype.sum_sum_type]

lemma mass_neg (x : X → ℤ) : mass (-x) = mass x := by simp [mass]

lemma mass_action (A : Matrix Y X ℤ) (x : X → ℤ) :
    mass (A *ᵥ x) ≤ ∑ j, mass (A.col j) * |x j| := by
  unfold mass
  calc
    _ ≤ ∑ i, ∑ j, |A i j * x j| :=
      sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp [sum_mul,abs_mul]

variable [DecidableEq X] {u v s : ℤ}

def Digits (X : Type) [Fintype X] [DecidableEq X] (u v : ℤ) :=
  ∃ (A : Matrix X X ℤ) (x : X → ℤ) (a : X),
    Binary A ∧ A.det = 1 ∧ A *ᵥ x = pick a ∧ A a = pick a ∧ mass x = v-u ∧
    ∀ t : ℤ, u ≤ t → t ≤ v → Covers x t

lemma Digits.grow {g k : ℤ} (h : Digits X u v) (lo : u ≤ s) (hi : s ≤ v)
    (width : k-g = v-u+|s|)
    (all : ∀ t : ℤ, g ≤ t → t ≤ k → (u ≤ t ∧ t ≤ v) ∨ (u ≤ t+s ∧ t+s ≤ v)) :
    Digits (X ⊕ Unit) g k := by
  obtain ⟨A,x,a,ab,det,act,src,m,c⟩ := h
  obtain ⟨w,wb,wv⟩ := c s lo hi
  let R : Matrix Unit X ℤ := of (fun _ j => w j)
  let y := Sum.elim x (fun _ : Unit => -s)
  refine ⟨fromBlocks A 0 R 1,y,Sum.inl a,
    binary_blocks ab binary_zero (fun _ j => wb j) binary_one,?_,?_,?_,?_,?_⟩
  · rw [det_fromBlocks_zero₁₂,det,det_one,one_mul]
  · unfold y
    rw [blocks_action,act,zero_mulVec,add_zero,one_mulVec,pick_left]
    have z : R *ᵥ x + (fun _ => -s) = 0 := by
      ext i
      change (∑ j, w j*x j) + -s = 0
      rw [wv,add_neg_cancel]
    rw [z]
  · rw [pick_left]
    ext (j|j)
    · exact congrFun src j
    rfl
  · rw [mass_sum,m,width]
    simp [mass]
  intro t t1 t2
  rcases all t t1 t2 with h|h
  · simpa only [zero_mul,sub_zero] using (c t h.1 h.2).add s zero_bit
  simpa only [one_mul,add_sub_cancel_right] using (c _ h.1 h.2).add s one_bit

lemma digits_start : Digits Unit 0 1 := by
  refine ⟨1,fun _ => 1,(),binary_one,det_one,?_,?_,?_,?_⟩
  · rw [one_mulVec]; ext i; simp [pick]
  · ext i; simp [pick]
  · simp [mass]
  intro t p q
  exact ⟨fun _ => t,fun _ => by change t = 0 ∨ t = 1; omega,by simp⟩

lemma Digits.double (h : Digits X (-u) u) (pos : 0 ≤ u) :
    Digits ((X ⊕ Unit) ⊕ Unit) (-(u*2)) (u*2) := by
  have v : Digits (X ⊕ Unit) (-(u*2)) u :=
    h.grow (s:=u) (by omega) le_rfl (by rw [abs_of_nonneg pos]; ring) (by omega)
  exact v.grow (s:=-u) (by omega) (by omega) (by rw [abs_neg,abs_of_nonneg pos]; ring)
    (by omega)

theorem signed_bank (k : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X),
      Fintype.card X = 2+2*k ∧ Digits X (-(2^k)) (2^k) := by
  induction k with
  | zero =>
    refine ⟨Unit ⊕ Unit,inferInstance,inferInstance,by simp,?_⟩
    rw [pow_zero]
    exact digits_start.grow (s:=1) zero_le_one le_rfl (by norm_num) (by omega)
  | succ k ih =>
    obtain ⟨Y,f,d,sz,r⟩ := ih
    refine ⟨(Y ⊕ Unit) ⊕ Unit,inferInstance,inferInstance,?_,?_⟩
    · simp [sz]; omega
    rw [pow_succ]
    exact r.double (by positivity)

end
end BD
