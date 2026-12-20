import Proof.Obstruction

/-! A gap below a Hadamard maximum. Project a nonorthogonal row off
another one before using the Gram inequality. -/
namespace BD
open Real Matrix Finset Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n N : ℕ}

lemma gram_square (A : Matrix X X ℝ) :
    A.det^2 ≤ ∏ i, (A i ⬝ᵥ A i) := by
  let e := Fintype.equivFin X
  have t := gram_upper (fun i => A (e.symm i))
  change (reindex e e (A * Aᵀ)).det ≤ _ at t
  rw [det_reindex_self,det_mul,det_transpose,←sq] at t
  exact t.trans_eq (e.symm.prod_comp (fun i => A i ⬝ᵥ A i))

lemma projection_bound (A : Matrix X X ℝ) (size : Fintype.card X = N)
    (norm : ∀ i, A i ⬝ᵥ A i = (N:ℝ)) {i j : X} (ne : i ≠ j) :
    A.det^2 * (N:ℝ)^2 ≤ ((N:ℝ)^2 - (A i ⬝ᵥ A j)^2) * (N:ℝ)^N := by
  have pos : 0 < N := by rw [←size]; exact Fintype.card_pos_iff.mpr ⟨i⟩
  have p : 0 < (N:ℝ) := by exact_mod_cast pos
  let B := A.updateRow i (removeProjection (A j) (A i))
  have det : B.det = A.det := by
    unfold B removeProjection
    rw [sub_eq_add_neg,← neg_smul,det_updateRow_add_smul_self _ ne]
  have bd := gram_square B
  have nz : A j ⬝ᵥ A j ≠ 0 := by rw [norm]; exact p.ne'
  have rest : ∏ l ∈ univ.erase i, (B l ⬝ᵥ B l) = (N:ℝ)^(N-1) := by
    calc
      _ = ∏ _l ∈ univ.erase i, (N:ℝ) := by
        apply prod_congr rfl
        intro l hl
        rw [show B l = A l from updateRow_ne (mem_erase.mp hl).1,norm]
      _ = _ := by simp [size]
  have at_i : B i = removeProjection (A j) (A i) := updateRow_self
  rw [det,←mul_prod_erase _ _ (mem_univ i),rest,at_i,remove_dot nz,norm,norm,
    dotProduct_comm (A j) (A i)] at bd
  apply (mul_le_mul_of_nonneg_right bd (sq_nonneg (N:ℝ))).trans_eq
  have eq : (N:ℝ)^N = (N:ℝ)^(N-1)*N := by
    rw [←pow_succ,Nat.sub_add_cancel pos]
  rw [eq]
  field_simp

omit [DecidableEq X] in
lemma sign_even_dot {S : Matrix X X ℤ} (b : Sign S) (size : Fintype.card X = N)
    (ev : 2 ∣ N) (i j : X) : (2:ℤ) ∣ S i ⬝ᵥ S j := by
  have z : (2:ℤ) ∣ ∑ k, (S i k * S j k - 1) := by
    apply dvd_sum
    intro k _
    rcases sign_mul (b i k) (b j k) with h|h <;> rw [h] <;> norm_num
  rw [sum_sub_distrib] at z
  have u : (2:ℤ) ∣ ∑ _k : X, (1:ℤ) := by
    simpa [size] using (show (2:ℤ) ∣ (N:ℤ) by exact_mod_cast ev)
  exact (dvd_sub_left u).mp z

def OrthRows (S : Matrix X X ℤ) (N : ℕ) :=
  ∀ i j, S i ⬝ᵥ S j = if i=j then (N:ℤ) else 0

theorem near_orthogonal {S : Matrix X X ℤ} (b : Sign S) (size : Fintype.card X = N)
    (ev : 2 ∣ N)
    (near : ((N:ℝ)^2-4)*(N:ℝ)^N < (S.det:ℝ)^2*(N:ℝ)^2) :
    OrthRows S N := by
  let A := S.map (Int.castRingHom ℝ)
  have dots (i j : X) : A i ⬝ᵥ A j = ((S i ⬝ᵥ S j : ℤ):ℝ) := by
    simp [A,dotProduct]
  have norm (i : X) : S i ⬝ᵥ S i = (N:ℤ) := by
    have e (k : X) : S i k * S i k = 1 := sign_sq (b i k)
    simp [dotProduct,e,size]
  intro i j
  split
  next eq => subst j; exact norm i
  next ne =>
    by_contra nz
    have h := sign_even_dot b size ev i j
    have abs : (2:ℤ) ≤ |S i ⬝ᵥ S j| := by
      rcases le_total 0 (S i ⬝ᵥ S j) with l|l
      · rw [abs_of_nonneg l]; omega
      rw [abs_of_nonpos l]; omega
    have e : (2:ℝ) ≤ |A i ⬝ᵥ A j| := by rw [dots]; exact_mod_cast abs
    have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) e 2
    rw [sq_abs] at u
    have d : A.det = (S.det:ℝ) := ((Int.castRingHom ℝ).map_det S).symm
    have up := projection_bound A size (fun l => by rw [dots,norm]; simp) ne
    rw [d] at up
    exact near.not_ge (up.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

lemma OrthRows.det_sq {S : Matrix X X ℤ} (h : OrthRows S N) (size : Fintype.card X = N) :
    (S.det:ℝ)^2 = (N:ℝ)^N := by
  have e : S * Sᵀ = (N:ℤ) • (1 : Matrix X X ℤ) := by
    ext i j
    change S i ⬝ᵥ S j = _
    rw [h i j,smul_apply,smul_eq_mul,one_apply,mul_ite,mul_zero,mul_one]
  have q := congrArg Matrix.det e
  rw [det_mul,det_transpose,det_smul,size,det_one,mul_one,←sq] at q
  exact_mod_cast q

end
end BD
