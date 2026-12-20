import Proof.Primitivity
import Proof.Step

/-! Finish a binary square using one more column than a
positive upper bound on the defect, followed by one fewer rows. The last identity placeholder selects the retained minor. -/
namespace BD
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {T k d : ℕ} [NeZero T]

def topSet (X Y : Type) [Fintype X] : Finset (X ⊕ Y) := univ.map Function.Embedding.inl
def botSet (X Y : Type) [Fintype Y] : Finset (X ⊕ Y) := univ.map Function.Embedding.inr

@[simp] lemma top_left (x : X) : Sum.inl x ∈ topSet X Y := by simp [topSet]
@[simp] lemma top_right (y : Y) : Sum.inr y ∉ topSet X Y := by simp [topSet]
@[simp] lemma bot_left (x : X) : Sum.inl x ∉ botSet X Y := by simp [botSet]
@[simp] lemma bot_right (y : Y) : Sum.inr y ∈ botSet X Y := by simp [botSet]
@[simp] lemma top_size : (topSet X Y).card = Fintype.card X := by simp [topSet]
@[simp] lemma bot_size : (botSet X Y).card = Fintype.card Y := by simp [botSet]

def start (A : Matrix X X ℤ) (C : Matrix X Y ℤ) : Matrix (X ⊕ Y) (X ⊕ Y) ℤ :=
  fromBlocks A C 0 1

lemma start_det (C : Matrix X Y ℤ) : (start A C).det = A.det := by
  rw [start,det_fromBlocks_zero₂₁,det_one,mul_one]

lemma start_bot (C : Matrix X Y ℤ) (i : X ⊕ Y) (hi : i ∈ botSet X Y) :
    start A C i = pick i := by
  rcases i with i|i
  · exact (bot_left _ hi).elim
  ext (j|j) <;> simp [start,pick,Pi.single_apply,one_apply,eq_comm]

lemma start_prim (C : Matrix X Y ℤ)
    (full : ∀ p : Nat.Primes, rspace (PF p) Aᵀ ⊔ rspace (PF p) Cᵀ = ⊤) :
    PrimRows (start A C) (topSet X Y) := by
  intro p
  have eq : rows (PF p) (start A C) (topSet X Y) = rspace (PF p) (wide A C) := by
    have e (i : X) : start A C (Sum.inl i) = wide A C i := by ext (j|j) <;> rfl
    apply le_antisymm <;> apply rows_le.mpr
    · rintro (i|i) hi
      · rw [e]; exact row_in _ _ _
      exact (top_right _ hi).elim
    intro i _
    rw [← e]; exact mem_rows (top_left i)
  rw [eq,rdim,← col_width,wide_columns,full p,finrank_top,finrank_pi,top_size]

lemma get_columns (b : Binary A) (nz : A.det ≠ 0) (deficit : deficiency A (d+1))
    (ht : 65536 ≤ T) (sz : 64*(Fintype.card X * Fintype.card X) ≤ T) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (C : Matrix X Y ℤ),
      Fintype.card Y = d+2 ∧ (∀ i j, |C i j| ≤ T) ∧ PrimRows (start A C) (topSet X Y) := by
  have list := (Nat.mul_le_mul_left 64 (binary_count b)).trans sz
  have dim (p : Nat.Primes) : Fintype.card X ≤ finrank (PF p) (rowTests Aᵀ p) + (d+1) := by
    rw [rowTests,col_width]
    have h := deficit p
    rw [defect] at h
    omega
  have covers (p) (hp : rowTests Aᵀ p ≠ ⊤) : p ∈ divisors A.det := by
    apply (mem_divisors nz).mpr
    apply defect_positive.mp
    have lt := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hp)
    rw [rowTests,col_width,finrank_top,finrank_pi] at lt
    exact Nat.sub_pos_of_lt lt
  obtain ⟨Y,_,_,C,c,hc,h⟩ := cover_columns (rowTests Aᵀ) ht _ list covers d dim
  exact ⟨Y,inferInstance,inferInstance,C,c,hc,start_prim _ h⟩

/-- All indices in E are exceptional for both rows and columns. One of
these rows is the unit placeholder. -/
theorem bounded_frame (b : Binary A) (nz : A.det ≠ 0) (deficit : deficiency A (d+1))
    (ht : 65536 ≤ T) (e : T = 2^k)
    (size : 64*((Fintype.card X+(d+2)+k)*(Fintype.card X+(d+2))) ≤ T) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y)
      (B : Matrix (X ⊕ Y) (X ⊕ Y) ℤ) (s : X ⊕ Y),
      Fintype.card Y = d+2 ∧ s ∈ botSet X Y ∧
      PrimitiveAt B s ∧ B s = pick s ∧ Border B (botSet X Y) (botSet X Y) k ∧
      B.det ≠ 0 ∧ |A.det| ≤ |B.det| ∧ ∀ i j, B (.inl i) (.inl j) = A i j := by
  have sm : 64*(Fintype.card X * Fintype.card X) ≤ T :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) size
  obtain ⟨Y,_,_,C,c,hc,prim⟩ := get_columns b nz deficit ht sm
  let Z := X ⊕ Y
  let E := botSet X Y
  let P := topSet X Y
  have cz : Fintype.card Z = Fintype.card X+(d+2) := by simp [Z,c]
  have ce : E.card = d+2 := (bot_size.trans c)
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < E.card by omega)
  have dis (i) (hi : i ∈ E) : i ∉ P := by
    rcases i with i|i
    · exact (bot_left _ hi).elim
    exact top_right _
  have ok : ∀ i j, |start A C i j| ≤ (2:ℤ)^k := by
    rintro (i|i) (j|j)
    · exact digit_bound (b _ _) k
    · exact (hc i j).trans (by exact_mod_cast e.le)
    · exact digit_bound zero_bit k
    exact digit_bound (binary_one _ _) k
  have big : 64*((Fintype.card Z+k)*Fintype.card Z) ≤ T := by rw [cz]; exact size
  have n0 : (start A C).det ≠ 0 := by rw [start_det]; exact nz
  obtain ⟨B,hB,bnz,det,hbd,same⟩ := fill prim n0 ok e ht big (E.erase s)
    (notMem_erase _ _) (dis _ hs) (start_bot C _ hs)
    (fun i hi => start_bot C i (mem_erase.mp hi).2) (fun i hi => dis i (mem_erase.mp hi).2)
  have ee : P ∪ E.erase s = univ.erase s := by
    ext i
    rcases i with i|i
    · have ne : Sum.inl i ≠ s := fun v => bot_left _ (v.symm ▸ hs)
      simp [P,E,ne]
    simp [P,E]
  change PrimRows B (P ∪ E.erase s) at hB
  rw [ee] at hB
  rw [start_det] at det
  have corner (i j : X) : B (.inl i) (.inl j) = A i j := by
    rw [same (.inl i) (fun u => bot_left _ (mem_erase.mp u).2)]
    rfl
  refine ⟨Y,inferInstance,inferInstance,B,s,c,hs,primitive_iff_completion.mp hB,
    (same s (notMem_erase _ _)).trans (start_bot _ _ hs),⟨hbd,?_⟩,bnz,det,corner⟩
  intro i j hi hj
  rw [same i (fun he => hi (mem_erase.mp he).2)]
  rcases i with i|i <;> rcases j with j|j
  · exact b i j
  · exact (hj (bot_right _)).elim
  · exact (hi (bot_right _)).elim
  exact (hi (bot_right _)).elim

end
end BD
