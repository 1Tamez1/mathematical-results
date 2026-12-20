import Proof.CubeOrder

/-! Block determinant computation in the integral subset basis. -/
namespace BD.Cube
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {I X : Type} [Fintype I] [LinearOrder I] [Fintype X] [DecidableEq X]

def diagonalAt (A : Matrix (I × X) (I × X) ℤ) (i : I) := of fun a b => A (i,a) (i,b)

lemma upper (A : Matrix (I × X) (I × X) ℤ)
    (h : ∀ i j, j < i → ∀ a b, A (i,a) (j,b) = 0) :
    A.det = ∏ i, (diagonalAt A i).det := by
  have t : A.BlockTriangular Prod.fst := fun ⦃x y⦄ e => h x.1 y.1 e x.2 y.2
  rw [t.det_fintype]
  apply prod_congr rfl
  intro i _
  let f : X ≃ {x : I × X // x.1 = i} :=
    ⟨fun a => ⟨(i,a),rfl⟩,fun x => x.val.2,fun _ => rfl,by
      rintro ⟨⟨j,a⟩,e⟩
      change j = i at e
      subst j
      rfl⟩
  exact (det_submatrix_equiv_self f (A.toSquareBlock Prod.fst i)).symm

lemma lower (A : Matrix (I × X) (I × X) ℤ)
    (h : ∀ i j, i < j → ∀ a b, A (i,a) (j,b) = 0) :
    A.det = ∏ i, (diagonalAt A i).det := by
  rw [←det_transpose,upper _ (fun i j e a b => h j i e b a)]
  apply prod_congr rfl
  exact fun i _ => det_transpose (diagonalAt A i)

variable {k : ℕ}

abbrev ArraySq (k : ℕ) (X : Type) := Matrix (Masks k × X) (Masks k × X) ℤ

def transform (E : Listing k) (X : Type) [DecidableEq X] : ArraySq k X :=
  of (fun x y => if x.2 = y.2 then
    if E.e x.1 ⊆ E.e y.1 then parity (E.e y.1) (E.e x.1) else 0 else 0)

lemma transform_det (E : Listing k) (X : Type) [Fintype X] [DecidableEq X] :
    (transform E X).det = 1 := by
  have top (i j : Masks k) (lt : j < i) (a b : X) : transform E X (i,a) (j,b) = 0 := by
    have e : ¬ E.e i ⊆ E.e j := fun u => lt.not_ge (E.sorted u)
    simp [transform,e]
  have block (i : Masks k) : diagonalAt (transform E X) i = 1 := by
    ext a b
    simp [diagonalAt,transform,one_apply]
  rw [upper _ top]
  simp [block]

def line (E : Listing k) (A : ArraySq k X) (i : Masks k) (a b : X) (U : Sets k) :=
  A (i,a) (E.e.symm U,b)

lemma transformed (E : Listing k) (A : ArraySq k X) (i j : Masks k) (a b : X) :
    (A * transform E X) (i,a) (j,b) = coeff (E.e j) (line E A i a b) := by
  have ps : (E.e j).powerset = univ.filter (fun T => T ⊆ E.e j) := by ext; simp
  rw [mul_apply,Fintype.sum_prod_type,coeff,ps,sum_filter]
  apply Fintype.sum_equiv E.e
  intro p
  simp [line,transform,mul_ite,mul_comm]

lemma formula (E : Listing k) (A : ArraySq k X) (G : Masks k → Matrix X X ℤ)
    (zero : ∀ i j, i < j → ∀ a b, coeff (E.e j) (line E A i a b) = 0)
    (same : ∀ i a b, coeff (E.e i) (line E A i a b) = G i a b) :
    A.det = ∏ i, (G i).det := by
  have z (i j) (e : i < j) (a b) : (A * transform E X) (i,a) (j,b) = 0 := by
    rw [transformed]; exact zero i j e a b
  have h (i) : diagonalAt (A * transform E X) i = G i := by
    ext a b
    exact (transformed _ _ _ _ _ _).trans (same i a b)
  have d := lower (A * transform E X) z
  rw [det_mul,transform_det,mul_one] at d
  simpa only [h] using d

end
end BD.Cube
