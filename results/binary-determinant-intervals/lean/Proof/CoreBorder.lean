import Proof.Core
import Proof.SignedTransfer

/-! A primitive one-column border from consecutive coprime determinants,
and a short completing row by integer rounding. -/
namespace BD.Core
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [DecidableEq X] {A : Matrix X X ℤ} {j : X} {t : ℕ}

abbrev tip {X : Type} : X ⊕ Unit := Sum.inr ()

def edge (A : Matrix X X ℤ) (j : X) : Matrix (X ⊕ Unit) (X ⊕ Unit) ℤ :=
  fromBlocks A (of (fun i _ => pick j i)) 0 1

lemma edge_row (A : Matrix X X ℤ) (j : X) : edge A j tip = pick tip := by
  ext (i|u) <;> simp [tip,edge,pick]

lemma edge_height (h : ∀ i j, |A i j| ≤ t) (tpos : 1 ≤ t) (j : X) :
    Limits (edge A j) tip t := by
  rintro (i|u) ne (a|v)
  · exact h _ _
  · change |pick j i| ≤ _
    exact (by simpa using digit_bound (bit_pick j i) 0 : |pick j i| ≤ 1).trans
      (by exact_mod_cast tpos)
  · exact (ne rfl).elim
  exact (ne rfl).elim

variable [Fintype X]

lemma edge_det (A : Matrix X X ℤ) (j : X) : (edge A j).det = A.det := by
  rw [edge,det_fromBlocks_zero₂₁,det_one,mul_one]

lemma edge_other (A : Matrix X X ℤ) (j : X) :
    cof (edge A j) tip (Sum.inl j) = -cof A j j := by
  let Z := (edge A j).updateRow tip (pick (Sum.inl j))
  let C : Matrix Unit X ℤ := of (fun _ => A j)
  have ne : (Sum.inl j : X ⊕ Unit) ≠ tip := by simp [tip]
  have e : Z.submatrix (Equiv.swap (Sum.inl j) tip) id =
      fromBlocks (A.updateRow j (pick j)) 0 C 1 := by
    ext (i|u) l
    · by_cases eq : i = j
      · subst i
        rw [submatrix_apply,Equiv.swap_apply_left]
        cases l <;> simp [Z,pick,tip,Pi.single_apply]
      have h : (Sum.inl i : X ⊕ Unit) ≠ Sum.inl j := by simpa
      have n : (Sum.inl i : X ⊕ Unit) ≠ tip := by simp [tip]
      rw [submatrix_apply,Equiv.swap_apply_of_ne_of_ne h n]
      cases l <;> simp [Z,edge,tip,pick,eq,Pi.single_apply]
    cases u
    rw [submatrix_apply,show Equiv.swap (Sum.inl j) tip (Sum.inr ()) = Sum.inl j
      from Equiv.swap_apply_right _ _]
    cases l <;> simp [Z,C,edge,tip,pick]
  have d := congrArg Matrix.det e
  rw [det_permute,Equiv.Perm.sign_swap ne,det_fromBlocks_zero₁₂,det_one,mul_one] at d
  change Z.det = -(A.updateRow j (pick j)).det
  simpa using (congrArg Neg.neg d)

lemma edge_primitive (A : Matrix X X ℤ) (j : X)
    (co : (cof A j j).natAbs.Coprime A.det.natAbs) : PrimitiveAt (edge A j) tip := by
  obtain ⟨x,y,h⟩ := Sieve.bezout co
  refine ⟨(-x) • pick (Sum.inl j) + y • pick tip,?_⟩
  rw [det_updateRow_add,det_updateRow_smul,det_updateRow_smul,
    show ((edge A j).updateRow tip (pick (Sum.inl j))).det = _ from edge_other A j,
    ←edge_row A j,updateRow_eq_self,edge_det,neg_mul_neg,mul_comm x,mul_comm y,h]

theorem complete_small (h : ∀ i j, |A i j| ≤ t) (fit : Fintype.card X+1 ≤ t)
    (nz : A.det ≠ 0) (co : (cof A j j).natAbs.Coprime A.det.natAbs) :
    ∃ u : X ⊕ Unit → ℤ, (∀ a, |u a| ≤ (t:ℤ)^2) ∧ ((edge A j).updateRow tip u).det = 1 := by
  obtain ⟨v,d⟩ := edge_primitive A j co
  let M := (edge A j).updateRow tip v
  have det : M.det = 1 := d
  have lim : Limits M tip t := by
    intro i hi l
    unfold M; rw [updateRow_ne hi]
    exact edge_height h (by omega) j i hi l
  have inv : pick tip = ∑ i, (M⁻¹) tip i • M i := by
    ext i
    have e := congrArg (fun N : Matrix (X ⊕ Unit) (X ⊕ Unit) ℤ => N tip i)
      (M.nonsing_inv_mul (by rw [det]; exact isUnit_one))
    simpa [mul_apply,pick,Pi.single_apply,one_apply,eq_comm] using e.symm
  have eq : A.det = M⁻¹ tip tip := by
    calc
      _ = (M.updateRow tip (pick tip)).det := by
        unfold M
        rw [updateRow_idem,←edge_row A j,updateRow_eq_self,edge_det]
      _ = _ := by rw [inv,det_updateRow_sum,det,smul_eq_mul,mul_one]
  have u : M⁻¹ tip tip ≠ 0 := eq ▸ nz
  have positive : |(1:ℤ)| ≤ 1 * |M⁻¹ tip tip| := by
    rw [one_mul,abs_one]; exact abs_pos.mpr u
  obtain ⟨z,b,_,dz⟩ := rounded_determinant det lim u positive
  unfold M at dz
  rw [updateRow_idem] at dz
  refine ⟨z,fun a => ?_,dz⟩
  have l := b a
  rw [Fintype.card_sum,Fintype.card_unit] at l
  push_cast at l
  have small : (Fintype.card X:ℤ)+1 ≤ t := by exact_mod_cast fit
  nlinarith [Nat.cast_nonneg (α:=ℤ) (Fintype.card X)]

end
end BD.Core
