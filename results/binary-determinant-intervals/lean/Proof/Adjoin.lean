import Proof.Selection
import Presentation.Border

/-! A one-row, one-column enlargement. Both rank tests refer to the
old square, so the corner is free for retaining a real determinant. -/
namespace BD
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X Y I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype I] [DecidableEq I] {K : Type} [Field K]

def wide (A : Matrix I X ℤ) (C : Matrix I Y ℤ) : Matrix I (X ⊕ Y) ℤ :=
  of (fun i => Sum.elim (A i) (C i))

def rspace (K : Type) [Field K] (A : Matrix I X ℤ) := rows K A univ

lemma rdim (K : Type) [Field K] (A : Matrix I X ℤ) :
    finrank K (rspace K A) = (over K A).rank := (rank_over K A).symm

lemma row_in (K : Type) [Field K] (A : Matrix I X ℤ) (i : I) :
    vec K (A i) ∈ rspace K A := mem_rows (mem_univ _)

lemma col_width (K : Type) [Field K] (A : Matrix I X ℤ) :
    finrank K (rspace K Aᵀ) = (over K A).rank := by
  rw [rdim]
  exact rank_transpose (over K A)

lemma wide_columns (K : Type) [Field K] (A : Matrix I X ℤ) (C : Matrix I Y ℤ) :
    rspace K (wide A C)ᵀ = rspace K Aᵀ ⊔ rspace K Cᵀ := by
  apply le_antisymm
  · apply rows_le.mpr
    rintro (i|i) _
    · exact (show rspace K Aᵀ ≤ rspace K Aᵀ ⊔ rspace K Cᵀ from le_sup_left) (row_in _ _ i)
    exact (show rspace K Cᵀ ≤ rspace K Aᵀ ⊔ rspace K Cᵀ from le_sup_right) (row_in _ _ i)
  apply sup_le
  · exact rows_le.mpr fun i _ => row_in K (wide A C)ᵀ (Sum.inl i)
  exact rows_le.mpr fun i _ => row_in K (wide A C)ᵀ (Sum.inr i)

lemma wide_le (K : Type) [Field K] (A : Matrix I X ℤ) (C : Matrix I Y ℤ) :
    (over K A).rank ≤ (over K (wide A C)).rank := by
  rw [← col_width,← col_width K (wide A C),wide_columns]
  exact finrank_mono le_sup_left

lemma wide_lt (K : Type) [Field K] (A : Matrix I X ℤ) (C : Matrix I Y ℤ)
    (j : Y) (h : vec K (Cᵀ j) ∉ rspace K Aᵀ) :
    (over K A).rank < (over K (wide A C)).rank := by
  rw [← col_width,← col_width K (wide A C),wide_columns]
  apply finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge le_sup_left fun e => h ((le_sup_right.trans e) (row_in _ _ j))

def col1 (y : X → ℤ) : Matrix X Unit ℤ := of (fun i _ => y i)
def rim (x : X → ℤ) (a : ℤ) : X ⊕ Unit → ℤ := Sum.elim x (fun _ => a)
def adjoin (A : Matrix X X ℤ) (x y : X → ℤ) (a : ℤ) : Matrix (X ⊕ Unit) (X ⊕ Unit) ℤ :=
  of (Sum.elim (fun i => wide A (col1 y) i) (fun _ => rim x a))

variable (A : Matrix X X ℤ) (x y : X → ℤ) (a : ℤ)

lemma adjoin_rows :
    rspace K (adjoin A x y a) = grow (rspace K (wide A (col1 y))) (vec K (rim x a)) := by
  apply le_antisymm
  · apply rows_le.mpr
    rintro (i|i) _
    · exact le_grow _ _ (row_in K (wide A (col1 y)) i)
    exact mem_grow _ _
  apply grow_le.mpr
  exact ⟨rows_le.mpr (fun i _ => row_in K (adjoin A x y a) (Sum.inl i)),
    row_in K (adjoin A x y a) (Sum.inr ())⟩

lemma outside_wide {v : Y → ℤ} {C : Matrix X Y ℤ} (h : vec K x ∉ rspace K A) :
    vec K (Sum.elim x v) ∉ rspace K (wide A C) := by
  let L : ((X ⊕ Y) → K) →ₗ[K] (X → K) := LinearMap.funLeft K K Sum.inl
  have sub : rspace K (wide A C) ≤ (rspace K A).comap L :=
    rows_le.mpr (fun i _ => show L (vec K (wide A C i)) ∈ rspace K A from row_in K A i)
  exact fun e => h (sub e)

lemma rank_adjoin (K : Type) [Field K] :
    (over K A).rank ≤ (over K (adjoin A x y a)).rank := by
  rw [← rdim K (adjoin A x y a),adjoin_rows]
  apply le_trans (wide_le K A (col1 y))
  rw [← rdim]
  exact finrank_mono (le_grow _ _)

lemma rank_adjoin_two (hx : vec K x ∉ rspace K A) (hy : vec K y ∉ rspace K Aᵀ) :
    (over K A).rank + 2 ≤ (over K (adjoin A x y a)).rank := by
  have new : vec K (rim x a) ∉ rspace K (wide A (col1 y)) :=
    outside_wide A x (v:=fun _ => a) hx
  rw [← rdim K (adjoin A x y a),adjoin_rows,rank_grow new,rdim]
  exact Nat.succ_le_succ (wide_lt K A (col1 y) () hy)

lemma defect_adjoin (p : Nat.Primes) : defect (adjoin A x y a) p ≤ defect A p + 1 := by
  rw [defect,defect,Fintype.card_sum,Fintype.card_unit]
  have := rank_adjoin A x y a (PF p)
  omega

lemma defect_adjoin_two (p : Nat.Primes) (hx : vec (PF p) x ∉ rspace (PF p) A)
    (hy : vec (PF p) y ∉ rspace (PF p) Aᵀ) :
    defect (adjoin A x y a) p + 1 ≤ defect A p := by
  rw [defect,defect,Fintype.card_sum,Fintype.card_unit]
  have := rank_adjoin_two A x y a hx hy
  have := (over (PF p) (adjoin A x y a)).rank_le_card_width
  rw [Fintype.card_sum,Fintype.card_unit] at this
  omega

lemma plus_corner :
    (adjoin A x y 1).det = (adjoin A x y 0).det + A.det := by
  let i : X ⊕ Unit := Sum.inr ()
  let F := adjoin A x y 0
  have h : adjoin A x y 1 = F.updateRow i (F i + pick i) := by
    ext (u|u) (j|j) <;> simp [F,adjoin,rim,wide,i,pick]
  have e : F.updateRow i (pick i) = fromBlocks A (col1 y) 0 (1 : Matrix Unit Unit ℤ) := by
    ext (u|u) (j|j) <;> simp [F,adjoin,rim,wide,i,pick]
  rw [h,det_updateRow_add,updateRow_eq_self,e,det_fromBlocks_zero₂₁,det_one,mul_one]

lemma choose_corner : ∃ c : ℤ, Bit c ∧ |A.det| ≤ 2*|(adjoin A x y c).det| := by
  by_cases h : |A.det| ≤ 2*|(adjoin A x y 0).det|
  · exact ⟨0,zero_bit,h⟩
  refine ⟨1,one_bit,?_⟩
  rw [plus_corner]
  have e := abs_sub (adjoin A x y 0).det ((adjoin A x y 0).det + A.det)
  rw [sub_add_cancel_left,abs_neg] at e
  omega

end
end BD
