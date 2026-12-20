import Proof.FlipRank
import Proof.FlipMean
import Proof.Endpoints

/-! The original independent perturbation attains (9), with the
first-half short-support assertion and a polynomial success probability. -/
namespace BD
open Real Matrix Finset Presentation.DetRange
open scoped Classical
noncomputable section

theorem positive_maximizer (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : Square n, Binary A ∧ A.det = (M n:ℤ) := by
  obtain ⟨A,b,d⟩ := maximizer n
  have v : |A.det| = (M n:ℤ) := by rw [←d,Int.natCast_natAbs]
  rcases le_total 0 A.det with h|h
  · exact ⟨A,b,by rwa [abs_of_nonneg h] at v⟩
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  refine ⟨A.submatrix (Equiv.swap i j) id,fun i j => b _ _,?_⟩
  rw [det_permute,Equiv.Perm.sign_swap ne]
  simpa [abs_of_nonpos h] using v

namespace Flip
variable {n : ℕ} [NeZero n] {A : Square n}

omit [NeZero n] in
lemma retain (h : cutoff ≤ n) :
    exp (-3*clock n) ≤ (1-2*(rate h).a)^n := by
  have a : 0 ≤ alpha n := (rate h).pos
  have p := alpha_small h
  have k : exp (-(3*alpha n)) ≤ 1-2*alpha n := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    apply le_trans (b:=(3*alpha n+1)*(1-2*alpha n))
    · nlinarith
    rw [mul_comm (1-2*alpha n)]
    exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith)
  have e := pow_le_pow_left₀ (exp_pos _).le k n
  rw [←exp_nat_mul,show (n:ℝ) * -(3*alpha n) = -3*clock n by rw [←alpha_mul h]; ring] at e
  exact e

def success (B : Square n) :=
  FewShort B (half n) (m n) L ∧ B.det ≠ 0 ∧ deficiency B (K n+C) ∧
  exp (-3*clock n) / 2 * (M n:ℝ) ≤ signed B

omit [NeZero n] in
lemma tiny (h : cutoff ≤ n) : exp (-5*clock n) ≤ exp (-3*clock n) / 4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
  have four : (4:ℝ) ≤ exp (2*clock n) := by
    apply le_trans _ (add_one_le_exp _)
    unfold clock; linarith [log4 h]
  apply le_trans (mul_le_mul_of_nonneg_right four (exp_pos _).le)
  rw [←exp_add,exp_le_exp]; linarith

theorem success_probability (h : cutoff ≤ n) (b : Binary A) (d : A.det = (M n:ℤ)) :
    exp (-3*clock n) / 4 ≤ (model (rate h) n).prob (fun w => success (draw A w)) := by
  have mp : (0:ℝ) < M n := by exact_mod_cast one_le_M n
  have val : signed A = (M n:ℝ) := by simp [signed,d]
  have maxi (B : Square n) (bb : Binary B) : vol B ≤ signed A := by
    rw [val,vol]
    simpa only [Int.cast_natAbs,Int.cast_abs] using
      (show (B.det.natAbs:ℝ) ≤ M n by exact_mod_cast le_M bb)
  let μ := model (rate h) n
  let P (w : Table n) := bad (draw A w)
  let Q (w : Table n) := success (draw A w)
  let c := exp (-3*clock n)
  have cp : 0 < c := exp_pos _
  have pt (w : Table n) : signed (draw A w) ≤
      c/2*(M n:ℝ) + (M n:ℝ) * (flag (P w) + flag (Q w)) := by
    have top := (le_abs_self (signed (draw A w))).trans ((maxi _ (binary b w)).trans val.le)
    by_cases pa : P w
    · rw [flag_of _ pa]; nlinarith [flag_nn (Q w)]
    by_cases qa : Q w
    · rw [flag_of _ qa]; nlinarith [flag_nn (P w)]
    rw [flag_not _ pa,flag_not _ qa,add_zero,mul_zero,add_zero]
    by_cases nz : (draw A w).det = 0
    · rw [signed,nz,Int.cast_zero]; positivity
    apply le_of_not_ge
    intro hi
    exact qa ⟨by by_contra nf; exact pa (Or.inl nf),nz,
      by by_contra lack; exact pa (Or.inr ⟨nz,lack⟩),hi⟩
  have upper := μ.mono pt
  rw [μ.add,μ.const,μ.factor,μ.add] at upper
  have lower := signed_moment (rate h) b maxi
  rw [val] at lower
  have both := (mul_le_mul_of_nonneg_right (retain h) mp.le).trans (lower.trans upper)
  have u : c ≤ c/2 + (μ.prob P + μ.prob Q) := by
    apply le_of_mul_le_mul_right _ mp
    rw [add_mul,mul_comm (μ.prob P + μ.prob Q)]
    exact both
  have e : μ.prob P ≤ c/4 := (rare h b).trans (tiny h)
  change c/4 ≤ μ.prob Q
  linarith

/-- Equation (9), including the exact real noise scale and threshold.
The independent distribution also satisfies the lower bound above. -/
theorem nine (h : cutoff ≤ n) :
    ∃ B : Square n, Binary B ∧ B.det ≠ 0 ∧ FewShort B (half n) (m n) L ∧
      deficiency B (K n+C) ∧ exp (-3*clock n)/2 * (M n:ℝ) ≤ (B.det:ℝ) := by
  obtain ⟨A,b,d⟩ := positive_maximizer n (by have := size h; omega)
  have low := success_probability h b d
  have yes : ∃ w, success (draw A w) := by
    by_contra! no
    rw [Law.zero_prob _ no] at low
    exact (by positivity : 0 < exp (-3*clock n)/4).not_ge low
  obtain ⟨w,f,nz,defect,large⟩ := yes
  exact ⟨draw A w,binary b w,nz,f,defect,large⟩

end Flip
end
end BD
