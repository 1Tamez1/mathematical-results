import Constants.HadamardNet

/-! Block expansion with an exact number of choices. -/
namespace BD.Optim.Minors
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s t : Finset X} {k n m : ℕ}

def chopped (A : Matrix X X ℤ) (s t : Finset X) : Matrix X X ℤ :=
  of (fun i j => if i ∈ s ↔ j ∈ t then A i j else 0)

lemma supported (nz : (chopped A s t).det ≠ 0) :
    ∃ σ : Equiv.Perm X, ∀ j, (σ j ∈ s ↔ j ∈ t) ∧ A (σ j) j ≠ 0 := by
  rw [det_apply] at nz
  obtain ⟨σ,_,h⟩ := exists_ne_zero_of_sum_ne_zero nz
  have p : ∏ i, chopped A s t (σ i) i ≠ 0 := fun u => h (by rw [u,smul_zero])
  refine ⟨σ,fun j => ?_⟩
  have d := prod_ne_zero_iff.mp p j (mem_univ _)
  simp only [chopped,of_apply] at d
  split_ifs at d with e
  · exact ⟨e,d⟩
  exact False.elim (d rfl)

lemma count (nz : (chopped A s t).det ≠ 0) : s.card = t.card := by
  obtain ⟨σ,h⟩ := supported nz
  have e : s = t.map σ.toEmbedding := by
    ext x;rw [mem_map]
    constructor
    · intro v
      exact ⟨σ.symm x,(h _).1.mp (by simpa),σ.apply_symm_apply _⟩
    rintro ⟨j,hj,rfl⟩
    exact (h j).1.mpr hj
  rw [e,card_map]

lemma expand (A : Matrix X X ℤ) (t : Finset X) :
    A.det = ∑ s ∈ univ.powersetCard t.card, (chopped A s t).det := by
  let v (i j : X) := if j ∈ t then A i j else 0
  let w (i j : X) := if j ∈ t then 0 else A i j
  have d : of (v+w) = A := by
    ext i j;simp [v,w];split <;> simp
  have c (s : Finset X) : of (s.piecewise v w) = chopped A s t := by
    ext i j
    by_cases h : i ∈ s <;> simp [chopped,h,v,w,Finset.piecewise] 
  let f := (detRowAlternating (n:=X) (R:=ℤ)).toMultilinearMap
  have q : (of (v+w)).det = ∑ s : Finset X, (of (s.piecewise v w)).det := f.map_add_univ v w
  simp only [c,d] at q
  rw [q]
  symm
  apply sum_subset (subset_univ _)
  intro s _ g
  by_contra h
  exact g (mem_powersetCard.mpr ⟨subset_univ _,count h⟩)


def take (s : Finset X) (h : s.card = k) : Fin k ≃ ↥s :=
  Fintype.equivOfCardEq (by simp [h])

def rest (s : Finset X) (h : Fintype.card X - s.card = m) : Fin m ≃ {i // i ∉ s} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl];simp [h])

def arrange (s : Finset X) (h : s.card = k) (p : Fintype.card X - s.card = m) :
    Fin k ⊕ Fin m ≃ X :=
  (Equiv.sumCongr (take s h) (rest s p)).trans (Equiv.sumCompl (fun i => i ∈ s))

lemma block (A : Matrix X X ℤ) (hs : s.card = k) (ht : t.card = k)
    (ps : Fintype.card X - s.card = m) (pt : Fintype.card X - t.card = m) :
    |(chopped A s t).det| =
      |(A.submatrix (fun i => (take s hs i).val) (fun j => (take t ht j).val)).det| *
      |(A.submatrix (fun i => (rest s ps i).val) (fun j => (rest t pt j).val)).det| := by
  let B := A.submatrix (fun i => (take s hs i).val) (fun j => (take t ht j).val)
  let C := A.submatrix (fun i => (rest s ps i).val) (fun j => (rest t pt j).val)
  have e : (chopped A s t).submatrix (arrange s hs ps) (arrange t ht pt) =
      fromBlocks B 0 0 C := by
    ext (i|i) (j|j) <;> simp [chopped,arrange,B,C,show ∀ l, (rest s ps l).val ∉ s from fun l => (rest s ps l).property,
      show ∀ l, (rest t pt l).val ∉ t from fun l => (rest t pt l).property]
  rw [←abs_det_submatrix_equiv_equiv (arrange s hs ps) (arrange t ht pt),e,
    det_fromBlocks_zero₂₁,abs_mul]

def volume (C : Matrix X (Fin k) ℤ) (s : Finset X) :=
  ((C * Cᵀ).submatrix (fun i : ↥s => (i:X)) (fun j : ↥s => (j:X))).det

lemma volume_eq (C : Matrix X (Fin k) ℤ) (hs : s.card = k) :
    volume C s = (C.submatrix (fun i => (take s hs i).val) id).det ^ 2 := by
  let D := C.submatrix (fun i => (take s hs i).val) id
  unfold volume
  rw [←det_submatrix_equiv_self (take s hs)]
  change (D * Dᵀ).det = D.det^2
  rw [det_mul,det_transpose,sq]


end
end BD.Optim.Minors
