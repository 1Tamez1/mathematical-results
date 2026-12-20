import Constants.Majority

/-! Exact central probabilities and a rational lower bound. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

def center (k : ℕ) := (Nat.centralBinom k:ℝ) / 4^k

lemma influence_eq (h : 0 < n) : influence n = center (n/2) := by
  rcases Nat.even_or_odd n with ⟨r,e⟩|⟨r,e⟩
  · have u : ∃ k, n=2*(k+1) := ⟨r-1,by omega⟩
    obtain ⟨k,rfl⟩ := u
    rw [influence,show 2*(k+1)-1=2*k+1 by omega,show (2*k+1)/2=k by omega,
      show 2*(k+1)/2=k+1 by omega,center,Nat.centralBinom,
      show 2*(k+1)=2*k+1+1 by omega, Nat.choose_succ_succ]
    have sam : (2*k+1).choose (k+1) = (2*k+1).choose k := by
      simpa only [show 2*k+1-k=k+1 by omega] using Nat.choose_symm (show k ≤ 2*k+1 by omega)
    rw [sam,voteMass,pow_succ,pow_mul,show (2:ℝ)^2=4 by norm_num,pow_succ (4:ℝ),
      Nat.cast_add]
    ring
  · have e' : n=2*r+1 := by omega
    rw [e',influence,Nat.add_sub_cancel,show (2*r)/2=r by omega,show (2*r+1)/2=r by omega,
      center,Nat.centralBinom,voteMass,pow_mul,show (2:ℝ)^2=4 by norm_num]

lemma center_step (k : ℕ) :
    (2*k:ℝ) * center k ^ 2 ≤ (2*↑(k+1:ℕ):ℝ) * center (k+1) ^ 2 := by
  have e : ((k:ℝ)+1)*Nat.centralBinom (k+1) =
      2*(2*(k:ℝ)+1)*Nat.centralBinom k := by exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold center
  rw [pow_succ (4:ℝ),Nat.cast_add,Nat.cast_one]
  field_simp
  have d := congrArg (fun x : ℝ => x^2) e
  dsimp at d
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
  nlinarith only [d,sq_nonneg (Nat.centralBinom k:ℝ)]

lemma center50 : (0.795:ℝ)^2 ≤ 2*(50:ℝ) * center 50 ^ 2 := by
  have c : Nat.centralBinom 50 = 100891344545564193334812497256 := by
    rw [Nat.centralBinom,Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  norm_num [center,c]

theorem influence_lower (h : 100 ≤ n) : 0.795 * √(n:ℝ) ≤ n * influence n := by
  have all (r : ℕ) (u : 50 ≤ r) : (0.795:ℝ)^2 ≤ 2*(r:ℝ)*center r^2 := by
    induction r,u using Nat.le_induction with
    | base => exact_mod_cast center50
    | succ k _ ih => exact ih.trans (center_step k)
  have f := (all (n/2) (by omega)).trans (mul_le_mul_of_nonneg_right
      (show 2*(↑(n/2:ℕ):ℝ) ≤ n by exact_mod_cast (show 2*(n/2) ≤ n by omega)) (sq_nonneg _))
  rw [influence_eq (by omega)]
  apply (sq_le_sq₀ (by positivity) (by unfold center;positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity),mul_pow]
  linarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) n)]

end
end BD.Optim
