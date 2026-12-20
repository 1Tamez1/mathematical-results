import Proof.Balanced

/-! Accounting for every coordinate in the lifted mixed-radix system. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
  [DecidableEq Y] [DecidableEq Z] {n D : ℕ}

lemma solve_column {A : Matrix X X ℤ} {x : X → ℤ} {a : X}
    (d : A.det = 1) (u : A *ᵥ x = pick a) : A⁻¹.col a = x := by
  have inv := A.nonsing_inv_mul (show IsUnit A.det by rw [d]; exact isUnit_one)
  have h := congrArg (fun y => A⁻¹ *ᵥ y) u
  change A⁻¹ *ᵥ A *ᵥ x = A⁻¹ *ᵥ Pi.single a 1 at h
  rw [mulVec_mulVec,inv,one_mulVec,mulVec_single_one] at h
  exact h.symm

omit [DecidableEq X] in
lemma add_solution {A : Matrix Y X ℤ} {C : Matrix X Y ℤ} {M : Matrix X X ℤ}
    {x : X → ℤ} {a : X} [DecidableEq X] (h : (M-C*A) *ᵥ x = pick a) :
    fromBlocks 1 A C M *ᵥ Sum.elim (-(A *ᵥ x)) x = pick (Sum.inr a) := by
  rw [blocks_action,one_mulVec,neg_add_cancel,mulVec_neg,mulVec_mulVec,neg_add_eq_sub,pick_right]
  rw [sub_mulVec] at h
  rw [h]

lemma lifted_solution (A : Matrix Y X ℤ) (B : Matrix Y Z ℤ) (U : Matrix Z X ℤ)
    (C : Matrix X Y ℤ) (M : Matrix X X ℤ) {x : X → ℤ} {a : X}
    (h : (M-C*(A-B*U)) *ᵥ x = pick a) :
    inflate A B U C M *ᵥ Sum.elim (-(U *ᵥ x)) (Sum.elim (-((A-B*U) *ᵥ x)) x) =
      pick (Sum.inr (Sum.inr a)) := by
  let y := -((A-B*U) *ᵥ x)
  have e : upper U Y *ᵥ (Sum.elim y x) = U *ᵥ x := by
    ext i
    simp [upper,mulVec,dotProduct,Fintype.sum_sum_type]
  rw [← e]
  apply add_solution
  rw [Presentation.DetRange.reduce]
  exact add_solution h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
lemma aux_cost {q : Fin n → ℕ} {F : Factor q Y Z} (h : Balanced F)
    (u : X → ℤ) (x : Fin (n+1) → ℕ) :
    let a := liftInput X n
    let w := Sum.elim u (fun i => (x i:ℤ))
    mass (liftCols F.U a *ᵥ w) + mass ((liftCols F.A a - F.B * liftCols F.U a) *ᵥ w)
      ≤ ∑ i : Fin n, (2*(q i:ℤ)+1)*x i.castSucc := by
  intro a w
  apply le_trans (add_le_add (mass_action _ _) (mass_action _ _))
  rw [← sum_add_distrib,Fintype.sum_sum_type,Fin.sum_univ_castSucc]
  have z (i : X ⊕ Fin (n+1)) (hi : a i = none) :
      mass ((liftCols F.U a).col i) = 0 ∧
      mass ((liftCols F.A a - F.B * liftCols F.U a).col i) = 0 := by
    simp [mass,liftCols,hi,mul_apply]
  have l (i : X) := z (Sum.inl i) rfl
  have r := z (Sum.inr (Fin.last n)) (by simp [a,liftInput,input])
  simp only [fun i => (l i).1,fun i => (l i).2,r.1,r.2,zero_mul,add_zero,sum_const_zero,
    zero_add]
  apply sum_le_sum
  intro i _
  have f : a (Sum.inr i.castSucc) = some i := by simp [a,liftInput,input]
  rw [←add_mul]
  have v : mass ((liftCols F.U a).col (.inr i.castSucc)) +
      mass ((liftCols F.A a - F.B * liftCols F.U a).col (.inr i.castSucc)) =
        2*(q i:ℤ)+1 := by
    simpa [mass,liftCols,f,mul_apply] using h i
  rw [v]
  simp [w]

lemma prefix_cost (q : Fin n → ℕ) (x d : Fin (n+1) → ℕ)
    (z : x 0 = 0) (v : x (Fin.last n) = D)
    (r : ∀ i : Fin n, x i.succ = q i * x i.castSucc + d i.succ)
    (p : ∀ i, 2 ≤ q i) :
    (∑ i : Fin n, (2*(q i:ℤ)+1)*x i.castSucc) + mass (fun i => (x i:ℤ)) ≤ 7*(D:ℤ) := by
  have base : ∑ i, (x i:ℤ) = ∑ i : Fin n, (x i.succ:ℤ) := by
    rw [Fin.sum_univ_succ,z,Nat.cast_zero,zero_add]
  have last : ∑ i, (x i:ℤ) = (∑ i : Fin n, (x i.castSucc:ℤ)) + D := by
    rw [Fin.sum_univ_castSucc,v]
  have radix (i : Fin n) : (q i:ℤ)*x i.castSucc ≤ x i.succ := by
    rw [r i]; push_cast; omega
  have growth : 2 * (∑ i : Fin n, (x i.castSucc:ℤ)) ≤ ∑ i : Fin n, (x i.succ:ℤ) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_right (by exact_mod_cast p i : (2:ℤ) ≤ q i)
        (Int.natCast_nonneg _)).trans (radix i)
  have aux : (∑ i : Fin n, (2*(q i:ℤ)+1)*x i.castSucc) ≤
      2 * (∑ i : Fin n, (x i.succ:ℤ)) + ∑ i : Fin n, (x i.castSucc:ℤ) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [radix i]
  simp only [mass,Int.abs_natCast]
  omega

end
end BD
