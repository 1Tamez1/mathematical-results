import Presentation.Capacity

/-! A factor with negative diagonal inner products. A free direct
binary subdiagonal increases every effective radix by one. -/
namespace BD.Optim.Radix
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y Z I J : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {M : Matrix X X ℤ} {D : ℤ} {a z : X} {q : I → ℕ}

structure Reverse (q : I → ℕ) (Y Z : Type) [Fintype Y] [Fintype Z] where
  A : Matrix Y I ℤ
  B : Matrix Y Z ℤ
  U : Matrix Z I ℤ
  C : Matrix Y I ℤ
  bitsA : Binary A
  bitsB : Binary B
  bitsU : Binary U
  bitsC : Binary C
  dot : ∀ i j, (∑ y, C y i * (A y j - ∑ z, B y z * U z j)) =
    if i = j then -(q i : ℤ) else 0

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
lemma Reverse.gram (F : Reverse q Y Z) (u v : X → Option I) :
    (liftCols F.C v)ᵀ * (liftCols F.A u - F.B * liftCols F.U u) = -shift q u v := by
  ext i j
  cases e : v i <;> cases f : u j
  all_goals simp [shift,liftCols,mul_apply,e,f,F.dot,apply_ite Neg.neg]

theorem Reverse.encode (F : Reverse q Y Z) (u v : X → Option I)
    (mb : Binary M) (h : Drives (M+shift q u v) a z D) :
    ∃ U : Matrix (Z ⊕ Y ⊕ X) (Z ⊕ Y ⊕ X) ℤ,
      Witness U (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr z)) D := by
  rw [←sub_neg_eq_add,← F.gram u v] at h
  have t := inflate_drives _ _ _ _ _ h
  exact ⟨_,t.witness (inflate_binary (lift_bits F.bitsA u) F.bitsB (lift_bits F.bitsU u)
    (fun i j => lift_bits F.bitsC v j i) mb)⟩

def Reverse.take (F : Reverse q Y Z) (e : J ↪ I) : Reverse (q ∘ e) Y Z where
  A := of (fun i j => F.A i (e j))
  B := F.B
  U := of (fun i j => F.U i (e j))
  C := of (fun i j => F.C i (e j))
  bitsA := fun i j => F.bitsA i (e j)
  bitsB := F.bitsB
  bitsU := fun i j => F.bitsU i (e j)
  bitsC := fun i j => F.bitsC i (e j)
  dot i j := by simpa using F.dot (e i) (e j)

variable {Y' Z' : Type} [Fintype Y'] [Fintype Z'] {q' : J → ℕ}

def Reverse.append (F : Reverse q Y Z) (G : Reverse q' Y' Z') :
    Reverse (Sum.elim q q') (Y ⊕ Y') (Z ⊕ Z') where
  A := fromBlocks F.A 0 0 G.A
  B := fromBlocks F.B 0 0 G.B
  U := fromBlocks F.U 0 0 G.U
  C := fromBlocks F.C 0 0 G.C
  bitsA := binary_blocks F.bitsA binary_zero binary_zero G.bitsA
  bitsB := binary_blocks F.bitsB binary_zero binary_zero G.bitsB
  bitsU := binary_blocks F.bitsU binary_zero binary_zero G.bitsU
  bitsC := binary_blocks F.bitsC binary_zero binary_zero G.bitsC
  dot := by
    rintro (i|i) (j|j) <;> simp [Fintype.sum_sum_type,F.dot,G.dot]

end
end BD.Optim.Radix
