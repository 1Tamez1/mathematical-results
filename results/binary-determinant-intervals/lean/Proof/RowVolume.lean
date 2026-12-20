import Proof.PivotRow
import Proof.GramBound
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Squared row volume and its exact growth upon adjoining a row.
The initial determinant is compared by removing unit placeholders. -/
namespace BD.Distance
open Finset Matrix Module Submodule
open scoped Classical
noncomputable section

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

def stack (M : Matrix I X ℝ) (x : X → ℝ) : Matrix (Unit ⊕ I) X ℝ :=
  of (Sum.elim (fun _ => x) M)

def vol2 (M : Matrix I X ℝ) := (M*Mᵀ).det

omit [DecidableEq X] in
lemma schur (M : Matrix I X ℝ) (x : X → ℝ) (pos : 0 < vol2 M) :
    ∃ a : I → ℝ, let y := a ᵥ* M
                 vol2 (stack M x) = vol2 M * ((x-y) ⬝ᵥ (x-y)) ∧
                 (x-y) ⬝ᵥ (x-y) ≤ x ⬝ᵥ x := by
  let G := M*Mᵀ
  let v := M *ᵥ x
  let a := G⁻¹ *ᵥ v
  let y := a ᵥ* M
  have inv : IsUnit G.det := isUnit_iff_ne_zero.mpr pos.ne'
  letI : Invertible G := G.invertibleOfIsUnitDet inv
  have proj : M *ᵥ y = v := by
    change M *ᵥ (a ᵥ* M) = v
    rw [←mulVec_transpose,mulVec_mulVec]
    change G *ᵥ (G⁻¹ *ᵥ v) = v
    rw [mulVec_mulVec,G.mul_nonsing_inv inv,one_mulVec]
  have orth : (x-y) ⬝ᵥ y = 0 := by
    rw [show y = Mᵀ *ᵥ a from (mulVec_transpose _ _).symm] at *
    rw [dotProduct_mulVec,vecMul_transpose,mulVec_sub,proj]
    change (v-v) ⬝ᵥ a = 0
    rw [sub_self,zero_dotProduct]
  have dot : x ⬝ᵥ y = v ⬝ᵥ a := by
    change x ⬝ᵥ a ᵥ* M = _
    rw [←mulVec_transpose,dotProduct_mulVec,vecMul_transpose]
  have res : (x-y) ⬝ᵥ (x-y) = x ⬝ᵥ x - v ⬝ᵥ a := by
    rw [dotProduct_sub,orth,sub_zero,sub_dotProduct,dotProduct_comm y x,dot]
  refine ⟨a,?_,?_⟩
  · let D := of fun (_ _ : Unit) => x ⬝ᵥ x
    let B := of fun (_ : Unit) (i : I) => v i
    let C := of fun (i : I) (_ : Unit) => v i
    have eq : stack M x * (stack M x)ᵀ = fromBlocks D B C G := by
      ext (i|i) (j|j)
      · rfl
      · exact dotProduct_comm x (M j)
      · rfl
      · rfl
    change vol2 (stack M x) = G.det * ((x-y) ⬝ᵥ (x-y))
    rw [vol2,eq,det_fromBlocks₂₂,invOf_eq_nonsing_inv,Matrix.mul_assoc,det_unique (D - B * (G⁻¹ * C)),
      sub_apply,res]
    rfl
  change (x-y) ⬝ᵥ (x-y) ≤ _
  rw [dotProduct_sub,orth,sub_zero,sub_dotProduct]
  have z : y ⬝ᵥ x = y ⬝ᵥ y := by
    rw [dotProduct_comm y x]
    exact sub_eq_zero.mp (by rw [←sub_dotProduct]; exact orth)
  rw [z]
  exact sub_le_self _ (dot_self_nonneg _)

def prefixMat (A : Matrix X X ℤ) (s : Finset X) : Matrix s X ℝ :=
  of (fun i => vec ℝ (A i.val))

def gram (A : Matrix X X ℤ) (s : Finset X) := vol2 (prefixMat A s)

variable {A B : Matrix X X ℤ} {s : Finset X} {i : X}

lemma gram_congr (h : ∀ i ∈ s, A i = B i) : gram A s = gram B s := by
  have eq : prefixMat A s = prefixMat B s := by ext i; simp [prefixMat,h i.val i.property]
  rw [gram,gram,eq]

omit [DecidableEq X] in
lemma vol2_relabel {J : Type} [Fintype J] [DecidableEq J] (M : Matrix I X ℝ) (e : J ≃ I) :
    vol2 (M.submatrix e id) = vol2 M := by
  have t : M.submatrix e id * (M.submatrix e id)ᵀ = (M*Mᵀ).submatrix e e := by
    ext i j; rfl
  rw [vol2,vol2,t,det_submatrix_equiv_self]

lemma gram_all (A : Matrix X X ℤ) : gram A univ = (A.det:ℝ)^2 := by
  let e : (univ : Finset X) ≃ X :=
    ⟨Subtype.val,fun x => ⟨x,mem_univ x⟩,fun _ => rfl,fun _ => rfl⟩
  have eq : prefixMat A univ = (over ℝ A).submatrix e id := rfl
  rw [gram,eq,vol2_relabel,vol2,det_mul,det_transpose,det_over,←sq]

def insertEquiv (hi : i ∉ s) : (Unit ⊕ s) ≃ (insert i s : Finset X) := by
  let f : (Unit ⊕ s) → (insert i s : Finset X) :=
    Sum.elim (fun _ => ⟨i,mem_insert_self _ _⟩)
      (fun j => ⟨j.val,mem_insert_of_mem j.property⟩)
  apply Equiv.ofBijective f
  constructor
  · rintro (a|a) (b|b) e
    · simp
    · exact (hi ((show i = b.val from congrArg Subtype.val e).symm ▸ b.property)).elim
    · exact (hi ((show a.val = i from congrArg Subtype.val e) ▸ a.property)).elim
    have q : a.val = b.val := congrArg (fun x : (insert i s : Finset X) => x.val) e
    exact congrArg Sum.inr (Subtype.ext q)
  rintro ⟨j,hj⟩
  rcases mem_insert.mp hj with rfl|u
  · exact ⟨Sum.inl (),rfl⟩
  exact ⟨Sum.inr ⟨j,u⟩,rfl⟩

lemma gram_insert (hi : i ∉ s) (h : 0 < gram A s) :
    ∃ y ∈ rows ℝ A s,
      let x := vec ℝ (A i)
      gram A (insert i s) = gram A s * ((x-y) ⬝ᵥ (x-y)) ∧
        (x-y) ⬝ᵥ (x-y) ≤ x ⬝ᵥ x := by
  obtain ⟨a,eq,le⟩ := schur (prefixMat A s) (vec ℝ (A i)) h
  have mem : a ᵥ* prefixMat A s ∈ rows ℝ A s := by
    rw [vecMul_eq_sum]
    exact sum_mem fun j _ => (rows ℝ A s).smul_mem _ (mem_rows j.property)
  refine ⟨_,mem,?_,le⟩
  have e : (prefixMat A (insert i s)).submatrix (insertEquiv hi) id =
      stack (prefixMat A s) (vec ℝ (A i)) := by ext (j|j) <;> rfl
  rw [gram,←vol2_relabel _ (insertEquiv hi),e,eq]
  rfl

lemma gram_positive (nz : A.det ≠ 0) (s : Finset X) : 0 < gram A s := by
  induction s using Finset.induction_on with
  | empty => simp [gram,vol2,Matrix.det_isEmpty]
  | @insert i s hi ih =>
    obtain ⟨y,hy,eq,_⟩ := gram_insert hi ih
    rw [eq]
    apply mul_pos ih
    apply lt_of_le_of_ne (dot_self_nonneg _)
    intro z
    have t := sub_eq_zero.mp (zero_of_dot_self z.symm)
    have u := dependent_row hi (A i) (t.symm ▸ hy)
    rw [updateRow_eq_self] at u
    exact nz (by exact_mod_cast u)

lemma gram_rank (pos : 0 < gram A s) : finrank ℝ (rows ℝ A s) = s.card := by
  let B : Matrix s X ℤ := of (fun i => A i.val)
  have sub : rows ℝ B univ ≤ rows ℝ A s := rows_le.mpr fun i _ => mem_rows i.property
  have rank := rank_mul_le_left (prefixMat A s) (prefixMat A s)ᵀ
  have eq := (det_iff_rank _).mp pos.ne'
  rw [eq,Fintype.card_coe] at rank
  change s.card ≤ (over ℝ B).rank at rank
  rw [rank_over] at rank
  exact le_antisymm (rows_rank_le _ _) (rank.trans (finrank_mono sub))

end
end BD.Distance
