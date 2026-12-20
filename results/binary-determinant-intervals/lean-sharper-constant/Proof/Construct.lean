import Proof.Solution

/-! A source-preserving mixed radix theorem with a quantitative solution bound.
The predicate p records when every radix is at least two. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

def Constructed (N D k : ℕ) (p : Prop) :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X), Fintype.card X = N ∧
    ∃ (U : Matrix X X ℤ) (a z : X), Witness U a z D ∧ U a = pick a ∧ z ≠ a ∧
      (p → mass ((U⁻¹).col a) ≤ 7*(D:ℤ)+2^(k+1))

variable {n m k D : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {q : Fin n → ℕ} {p : Prop}

theorem construct {F : Factor q Y Z} (bal : Balanced F)
    (pos : ∀ i, 0 < q i) (bound : ∀ i, q i ≤ 2^k) (large : p → ∀ i, 2 ≤ q i)
    (hd : D < ∏ i, q i) :
    Constructed (Fintype.card Z + Fintype.card Y + (2+2*k) + (n+1)) D k p := by
  obtain ⟨X,f,h,size,A,u,a,bin,det,act,src,tot,c⟩ := signed_bank k
  obtain ⟨x,d,z,w,v,r⟩ := expansion q pos hd
  have valid (i : Fin (n+1)) : d i ≤ 2^k := by
    induction i using Fin.cases with
    | zero => rw [w]; exact Nat.zero_le _
    | succ i => exact (r i).1.le.trans (bound i)
  have pickers (i : Fin (n+1)) : Covers u (-(d i : ℤ)) := by
    have le : (d i : ℤ) ≤ 2^k := by exact_mod_cast valid i
    exact c _ (neg_le_neg le) (by linarith [Int.natCast_nonneg (d i)])
  choose rows bits val using pickers
  let R : Matrix (Fin (n+1)) X ℤ := of rows
  let M := fromBlocks A 0 R (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
  let t := liftInput X n
  let o := liftOutput X n
  let P := liftCols F.A t
  let Q := liftCols F.U t
  let C := (liftCols F.A o)ᵀ
  let U := inflate P F.B Q C M
  let s : Z ⊕ Y ⊕ X ⊕ Fin (n+1) := Sum.inr (Sum.inr (Sum.inl a))
  let j : Z ⊕ Y ⊕ X ⊕ Fin (n+1) := Sum.inr (Sum.inr (Sum.inr (Fin.last n)))
  let b := Sum.elim u (fun i => (x i:ℤ))
  let y := Sum.elim (-(Q *ᵥ b)) (Sum.elim (-((P-F.B*Q) *ᵥ b)) b)
  have red : M - C*(P-F.B*Q) = fromBlocks A 0 R (1 - carry q) := by
    rw [show C*(P-F.B*Q) = shift q t o from F.gram t o]
    exact reduce_shift A R q
  have de : U.det = 1 := by
    unfold U inflate
    rw [det_fromBlocks_one₁₁,Presentation.DetRange.reduce,det_fromBlocks_one₁₁,red,
        det_fromBlocks_zero₁₂,det,triangular,one_mul]
  have sol : U *ᵥ y = pick s := by
    apply lifted_solution
    rw [red]
    unfold b
    rw [blocks_action,act,zero_mulVec,add_zero,run q x d z w (fun i => (r i).2),pick_left]
    have zero : R *ᵥ u + (fun i => (d i : ℤ)) = 0 := by
      ext i
      change (∑ l, rows i l * u l) + d i = 0
      rw [val,neg_add_cancel]
    rw [zero]
  have ub : Binary U := inflate_binary (lift_bits F.bitsA t) F.bitsB (lift_bits F.bitsU t)
    (fun i l => lift_bits F.bitsA o l i) (binary_blocks bin binary_zero bits binary_one)
  have out : y j = D := congrArg (fun h : ℕ => (h:ℤ)) v
  refine ⟨_,inferInstance,inferInstance,?_,U,s,j,inverse_witness ub de sol out,?_,?_,?_⟩
  · simp [size,add_assoc]
  · unfold s
    rw [pick_right,pick_right,pick_left]
    ext (i|i|i|i)
    · rfl
    · simp [U,inflate,C,liftCols,o,liftOutput]
    · exact congrFun src i
    rfl
  · simp [s,j]
  intro hp
  rw [solve_column de sol]
  unfold y
  rw [mass_sum,mass_sum,mass_neg,mass_neg]
  have t1 : mass (Q *ᵥ b) + mass ((P-F.B*Q) *ᵥ b) ≤
      ∑ i : Fin n, (2*(q i:ℤ)+1)*x i.castSucc := aux_cost bal u x
  have t2 := prefix_cost q x d z v (fun i => (r i).2) (large hp)
  have t3 : mass b = (2:ℤ)^k - -(2^k) + mass (fun i => (x i:ℤ)) :=
    (mass_sum _ _).trans (by rw [tot])
  rw [pow_succ]
  linarith only [t1,t2,t3]

theorem Constructed.pad (r : Constructed n D k p) (le : n ≤ m) : Constructed m D k p := by
  obtain ⟨X,f,i,size,A,a,z,w,src,ne,bound⟩ := r
  let Y := Fin (m-n)
  let U := fromBlocks A (0 : Matrix X Y ℤ) 0 (1 : Matrix Y Y ℤ)
  have h : A *ᵥ ((A⁻¹).col a) = pick a := by
    rw [← mulVec_single_one,mulVec_mulVec,A.mul_nonsing_inv (by rw [w.det]; exact isUnit_one),
      one_mulVec]
    rfl
  have act : U *ᵥ Sum.elim ((A⁻¹).col a) 0 = pick (Sum.inl a) := by
    unfold U
    rw [blocks_action,h,zero_mulVec,zero_mulVec,add_zero,one_mulVec,add_zero,pick_left]
  have det : U.det = 1 := by unfold U; rw [det_fromBlocks_zero₁₂,w.det,det_one,mul_one]
  have c : Witness U (Sum.inl a) (Sum.inl z) D :=
    inverse_witness (binary_blocks w.binary binary_zero binary_zero binary_one) det act w.entry
  refine ⟨X ⊕ Y,inferInstance,inferInstance,?_,U,_,_,c,?_,by simpa using ne,?_⟩
  · simp only [Y,Fintype.card_sum,Fintype.card_fin]; omega
  · rw [pick_left]
    ext (j|j)
    · exact congrFun src j
    rfl
  intro hp
  rw [solve_column det act,mass_sum]
  simpa [mass] using bound hp

end
end BD
