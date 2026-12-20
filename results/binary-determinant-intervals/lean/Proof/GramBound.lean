import Proof.HadamardOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A direct proof of Hadamard's inequality. One lower triangular
multiplication performs a Gram pivot. -/
namespace BD
open Real Matrix Finset
noncomputable section

variable {n : ℕ} {X : Type} [Fintype X]

lemma pivot_det (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (nz : A 0 0 ≠ 0) :
    A.det = A 0 0 * (of fun i j : Fin n =>
      A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ).det := by
  let L : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    1 - of fun i j => if i ≠ 0 ∧ j = 0 then A i 0 / A 0 0 else 0
  have t : L.BlockTriangular OrderDual.toDual := by
    intro i j h
    change i < j at h
    have e : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) h).ne'
    simp [L,h.ne,e]
  have det : L.det = 1 := by
    rw [det_of_lowerTriangular _ t]
    exact prod_eq_one fun i _ => by simp [L]
  have left (i : Fin n) (j : Fin (n+1)) :
      (L*A) i.succ j = A i.succ j - A i.succ 0 / A 0 0 * A 0 j := by
    simp only [L,sub_mul,one_mul]
    simp [mul_apply,ite_mul]
  have eq : (L*A) 0 0 = A 0 0 := by
    simp only [L,sub_mul,one_mul]
    simp [mul_apply]
  have z (i : Fin n) : (L*A) i.succ 0 = 0 := by
    rw [left,div_mul_cancel₀ _ nz,sub_self]
  have sub : (L*A).submatrix Fin.succ Fin.succ = of fun i j : Fin n =>
      A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ := by
    ext i j; exact left i _
  calc
    _ = (L*A).det := by rw [det_mul,det,one_mul]
    _ = _ := by
      rw [det_succ_column_zero,Fin.sum_univ_succ]
      simp [z,eq,sub]

def innerMat (x : Fin n → X → ℝ) := of fun i j => x i ⬝ᵥ x j

lemma dot_self_nonneg (x : X → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma zero_of_dot_self {x : X → ℝ} (h : x ⬝ᵥ x = 0) : x = 0 := by
  have e := (sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ univ) => mul_self_nonneg (x i))).mp h
  exact funext fun i => mul_self_eq_zero.mp (e i (mem_univ i))

def removeProjection (u x : X → ℝ) := x - ((x ⬝ᵥ u)/(u ⬝ᵥ u)) • u

lemma remove_dot {u : X → ℝ} (h : u ⬝ᵥ u ≠ 0) (x y : X → ℝ) :
    removeProjection u x ⬝ᵥ removeProjection u y =
      x ⬝ᵥ y - (x ⬝ᵥ u)/(u ⬝ᵥ u) * (u ⬝ᵥ y) := by
  have z : removeProjection u x ⬝ᵥ u = 0 := by
    rw [removeProjection,sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ h,sub_self]
  unfold removeProjection at *
  rw [dotProduct_sub,dotProduct_smul,z,smul_zero,sub_zero,sub_dotProduct,
    smul_dotProduct,smul_eq_mul]

theorem gram_upper (x : Fin n → X → ℝ) :
    (innerMat x).det ≤ ∏ i, (x i ⬝ᵥ x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    rcases (dot_self_nonneg (x 0)).eq_or_lt with h|h
    · have z := zero_of_dot_self h.symm
      rw [det_eq_zero_of_row_eq_zero 0 (by intro j; simp [innerMat,z]),←h,zero_mul]
    let y := fun i : Fin n => removeProjection (x 0) (x i.succ)
    have pivot : (innerMat x).det = (x 0 ⬝ᵥ x 0) * (innerMat y).det := by
      rw [pivot_det _ h.ne']
      congr 2
      ext i j
      exact (remove_dot h.ne' (x i.succ) (x j.succ)).symm
    rw [pivot]
    apply mul_le_mul_of_nonneg_left _ h.le
    apply (ih y).trans
    apply prod_le_prod (fun i _ => dot_self_nonneg (y i))
    intro i _
    unfold y
    rw [remove_dot h.ne',dotProduct_comm (x 0) (x i.succ),div_mul_eq_mul_div]
    exact sub_le_self _ (div_nonneg (mul_self_nonneg _) h.le)

theorem hadamard_sq (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det^2 ≤ ∏ i, (A i ⬝ᵥ A i) := by
  have eq : innerMat A = A * Aᵀ := by ext; rfl
  have b := gram_upper A
  rwa [eq,det_mul,det_transpose,←sq] at b

theorem sign_upper_sq {A : Square n} (b : Sign A) : (A.det:ℝ)^2 ≤ (n:ℝ)^n := by
  let H := A.map (Int.castRingHom ℝ)
  have e : H.det = (A.det:ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have norm (i : Fin n) : H i ⬝ᵥ H i = (n:ℝ) := by
    have t (j : Fin n) : H i j * H i j = 1 := by
      rcases b i j with u|u <;> simp [H,u]
    simp [dotProduct,t]
  have z := hadamard_sq H
  simpa [e,norm] using z

end
end BD
