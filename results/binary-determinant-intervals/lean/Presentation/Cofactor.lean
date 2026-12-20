import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Binary linear systems and a row replacement preserving a unit cofactor. -/
namespace Presentation.DetRange
open Matrix Finset
noncomputable section
open scoped Classical

variable {X Y Z W : Type}

def Bit (z : ℤ) := z = 0 ∨ z = 1

def Binary (A : Matrix X Y ℤ) := ∀ i j, Bit (A i j)

lemma zero_bit : Bit 0 := Or.inl rfl
lemma one_bit : Bit 1 := Or.inr rfl

lemma binary_zero : Binary (0 : Matrix X Y ℤ) := fun _ _ => zero_bit

lemma binary_one [DecidableEq X] : Binary (1 : Matrix X X ℤ) := by
  intro i j
  rw [one_apply]
  split <;> first | exact zero_bit | exact one_bit

lemma binary_blocks {A : Matrix X Y ℤ} {B : Matrix X Z ℤ} {C : Matrix W Y ℤ} {D : Matrix W Z ℤ}
    (a : Binary A) (b : Binary B) (c : Binary C) (d : Binary D) : Binary (fromBlocks A B C D) := by
  rintro (i|i) (j|j)
  · exact a i j
  · exact b i j
  · exact c i j
  exact d i j

def pick [DecidableEq X] (j : X) : X → ℤ := Pi.single j 1

lemma bit_pick [DecidableEq X] (i j : X) : Bit (pick i j) := by
  rw [pick,Pi.single_apply]
  split <;> first | exact one_bit | exact zero_bit

lemma blocks_action [Fintype X] [Fintype Y]
    (A : Matrix X X ℤ) (B : Matrix X Y ℤ) (C : Matrix Y X ℤ) (D : Matrix Y Y ℤ)
    (x : X → ℤ) (y : Y → ℤ) :
    (fromBlocks A B C D) *ᵥ (Sum.elim x y) =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  rw [fromBlocks_mulVec]
  rfl

lemma pick_right [DecidableEq X] [DecidableEq Y] (j : Y) :
    pick (Sum.inr j : X ⊕ Y) = Sum.elim (0:X → ℤ) (pick j) := by
  ext (i|i) <;> simp [pick,Pi.single_apply]

lemma pick_left [DecidableEq X] [DecidableEq Y] (j : X) :
    pick (Sum.inl j : X ⊕ Y) = Sum.elim (pick j) 0 := by
  ext (i|i) <;> simp [pick,Pi.single_apply]

variable [Fintype X] [DecidableEq X]

structure Witness (U : Matrix X X ℤ) (a z : X) (D : ℤ) : Prop where
  binary : Binary U
  det : U.det = 1
  entry : (U⁻¹) z a = D

theorem inverse_witness {U : Matrix X X ℤ} {a z : X} {D : ℤ} {w : X → ℤ}
    (b : Binary U) (d : U.det = 1) (u : U *ᵥ w = pick a) (v : w z = D) :
    Witness U a z D := by
  have inv := U.nonsing_inv_mul (show IsUnit U.det by rw [d]; exact isUnit_one)
  have h := congrArg (fun x => U⁻¹ *ᵥ x) u
  change U⁻¹ *ᵥ U *ᵥ w = U⁻¹ *ᵥ Pi.single a 1 at h
  rw [mulVec_mulVec,inv,one_mulVec,mulVec_single_one] at h
  exact ⟨b,d,(congrFun h z).symm.trans v⟩

theorem replace_value {U : Matrix X X ℤ} {a z : X} {D : ℤ}
    (h : Witness U a z D) : (U.updateRow a (pick z)).det = D := by
  have inv := U.nonsing_inv_mul (show IsUnit U.det by rw [h.det]; exact isUnit_one)
  have eq : (∑ k, (U⁻¹) z k • U k) = pick z := by
    ext j
    rw [Finset.sum_apply,pick,Pi.single_apply]
    have v := congrArg (fun B : Matrix X X ℤ => B z j) inv
    simpa [mul_apply,one_apply,eq_comm] using v
  rw [← eq,det_updateRow_sum,h.entry,h.det]
  simp

theorem replace_binary {U : Matrix X X ℤ} {a z : X} {D : ℤ}
    (h : Witness U a z D) : Binary (U.updateRow a (pick z)) := by
  intro i j
  by_cases e : i = a
  · subst i; simpa using bit_pick z j
  simpa [e] using h.binary i j

end
end Presentation.DetRange
