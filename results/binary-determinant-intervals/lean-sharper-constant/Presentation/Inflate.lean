import Presentation.Cofactor

/-! A binary Schur construction for many coupled integer multiplications.
The two determinant-preserving eliminations also transport a unit source
and the value of a specified output coordinate. -/
namespace Presentation.DetRange
open Matrix Finset
noncomputable section
open scoped Classical

variable {X Y Z I J : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {M : Matrix X X ℤ} {D : ℤ} {a z : X}

def Drives (M : Matrix X X ℤ) (a z : X) (D : ℤ) :=
  M.det = 1 ∧ ∃ x, M *ᵥ x = pick a ∧ x z = D

lemma Drives.witness (h : Drives M a z D) (b : Binary M) : Witness M a z D := by
  obtain ⟨v,x,u,e⟩ := h
  exact inverse_witness b v u e

lemma lift_system (A : Matrix Y X ℤ) (C : Matrix X Y ℤ) (M : Matrix X X ℤ)
    (h : Drives (M-C*A) a z D) :
    Drives (fromBlocks 1 A C M) (Sum.inr a) (Sum.inr z) D := by
  obtain ⟨t,x,src,val⟩ := h
  refine ⟨(det_fromBlocks_one₁₁ A C M).trans t,Sum.elim (-(A *ᵥ x)) x,?_,val⟩
  rw [blocks_action,one_mulVec,neg_add_cancel,mulVec_neg,mulVec_mulVec,neg_add_eq_sub,pick_right]
  rw [sub_mulVec] at src
  rw [src]

def upper (U : Matrix Z X ℤ) (Y : Type) : Matrix Z (Y ⊕ X) ℤ :=
  of (fun i j => Sum.elim (fun _ => 0) (U i) j)

def lower (B : Matrix Y Z ℤ) (X : Type) : Matrix (Y ⊕ X) Z ℤ :=
  of (fun i j => Sum.elim (fun h => B h j) (fun _ => 0) i)

def inflate (A : Matrix Y X ℤ) (B : Matrix Y Z ℤ) (U : Matrix Z X ℤ)
    (C : Matrix X Y ℤ) (M : Matrix X X ℤ) :=
  fromBlocks 1 (upper U Y) (lower B X) (fromBlocks 1 A C M)

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] in
lemma inflate_binary {A : Matrix Y X ℤ} {B : Matrix Y Z ℤ} {U : Matrix Z X ℤ}
    {C : Matrix X Y ℤ} (ab : Binary A) (bb : Binary B) (ub : Binary U)
    (cb : Binary C) (mb : Binary M) : Binary (inflate A B U C M) := by
  refine binary_blocks binary_one ?_ ?_ (binary_blocks binary_one ab cb mb)
  · rintro i (j|j)
    · exact zero_bit
    exact ub i j
  rintro (i|i) j
  · exact bb i j
  exact zero_bit

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Z] in
lemma reduce (A : Matrix Y X ℤ) (B : Matrix Y Z ℤ) (U : Matrix Z X ℤ)
    (C : Matrix X Y ℤ) (M : Matrix X X ℤ) :
    fromBlocks 1 A C M - lower B X * upper U Y = fromBlocks 1 (A-B*U) C M := by
  ext (i|i) (j|j) <;> simp [mul_apply,lower,upper]

theorem inflate_drives (A : Matrix Y X ℤ) (B : Matrix Y Z ℤ) (U : Matrix Z X ℤ)
    (C : Matrix X Y ℤ) (M : Matrix X X ℤ)
    (h : Drives (M-C*(A-B*U)) a z D) :
    Drives (inflate A B U C M) (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr z)) D := by
  apply lift_system
  rw [reduce]
  exact lift_system _ _ _ h

/-- Auxiliary binary columns implementing a diagonal family of multipliers. -/
structure Factor (q : I → ℕ) (Y Z : Type) [Fintype Y] [Fintype Z] where
  A : Matrix Y I ℤ
  B : Matrix Y Z ℤ
  U : Matrix Z I ℤ
  bitsA : Binary A
  bitsB : Binary B
  bitsU : Binary U
  dot : ∀ i j, (∑ y, A y i * (A y j - ∑ z, B y z * U z j)) =
    if i = j then (q i : ℤ) else 0

def liftCols (A : Matrix Y I ℤ) (u : X → Option I) : Matrix Y X ℤ :=
  of (fun y x => ((u x).map (A y)).getD 0)

def shift (q : I → ℕ) (u v : X → Option I) : Matrix X X ℤ :=
  of (fun i j => match v i, u j with
    | some a, some b => if a = b then (q a : ℤ) else 0
    | _,_ => 0)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
lemma lift_bits {A : Matrix Y I ℤ} (ab : Binary A) (u : X → Option I) :
    Binary (liftCols A u) := by
  intro i j
  cases h : u j with
  | none => simpa [liftCols,h] using zero_bit
  | some z => simpa [liftCols,h] using ab i z

variable {q : I → ℕ}

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
lemma Factor.gram (F : Factor q Y Z) (u v : X → Option I) :
    (liftCols F.A v)ᵀ * (liftCols F.A u - F.B * liftCols F.U u) = shift q u v := by
  ext i j
  cases e : v i <;> cases f : u j
  all_goals simp [shift,liftCols,mul_apply,e,f,F.dot]

theorem Factor.encode (F : Factor q Y Z) (u v : X → Option I)
    (mb : Binary M) (h : Drives (M-shift q u v) a z D) :
    ∃ U : Matrix (Z ⊕ Y ⊕ X) (Z ⊕ Y ⊕ X) ℤ,
      Witness U (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr z)) D := by
  rw [← F.gram u v] at h
  have t := inflate_drives _ _ _ _ _ h
  exact ⟨_,t.witness (inflate_binary (lift_bits F.bitsA u) F.bitsB (lift_bits F.bitsU u)
    (fun i j => lift_bits F.bitsA v j i) mb)⟩

def Factor.reindex (F : Factor q Y Z) (e : J ≃ I) : Factor (q ∘ e) Y Z where
  A := of (fun i j => F.A i (e j))
  B := F.B
  U := of (fun i j => F.U i (e j))
  bitsA := fun i j => F.bitsA i (e j)
  bitsB := F.bitsB
  bitsU := fun i j => F.bitsU i (e j)
  dot i j := by simpa using F.dot (e i) (e j)

variable {Y' Z' : Type} [Fintype Y'] [Fintype Z'] {q' : J → ℕ}

def Factor.append (F : Factor q Y Z) (G : Factor q' Y' Z') :
    Factor (Sum.elim q q') (Y ⊕ Y') (Z ⊕ Z') where
  A := fromBlocks F.A 0 0 G.A
  B := fromBlocks F.B 0 0 G.B
  U := fromBlocks F.U 0 0 G.U
  bitsA := binary_blocks F.bitsA binary_zero binary_zero G.bitsA
  bitsB := binary_blocks F.bitsB binary_zero binary_zero G.bitsB
  bitsU := binary_blocks F.bitsU binary_zero binary_zero G.bitsU
  dot := by
    rintro (i|i) (j|j) <;> simp [Fintype.sum_sum_type,F.dot,G.dot]

end
end Presentation.DetRange
