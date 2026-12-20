import Constants.Nearby
import Constants.FastCore

/-! A uniform determinant lower bound from Paley orders, doubling and
the majority extension. The constant 1.45 is for twice the logarithm. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

lemma log_bin_bound (n : ℕ) :
    log (BD.H n) = ((n:ℝ)+1)/2 * log ((n:ℝ)+1) - n*log 2 := by
  rw [BD.H,log_div (signBound_pos (by omega)).ne' (by positivity),
    log_signBound (by omega),log_pow]
  push_cast;rfl

lemma elementary_growth {x : ℝ} (p : 100 ≤ x) :
    (x+1)*log (x+1) ≤ x*log x + log x + 1.01 := by
  have x0 : 0 < x := by linarith
  have u := log_le_sub_one_of_pos (by positivity : 0 < (x+1)/x)
  rw [log_div (by positivity) x0.ne'] at u
  have v : ((x+1)/x-1)*(x+1) ≤ 1.01 := by field_simp;linarith
  linarith only [v,mul_le_mul_of_nonneg_right u (show 0 ≤ x+1 by linarith)]

theorem gap_step (hn : 99 ≤ n) :
    log (BD.H (n+1)) - log (M (n+1)) ≤ log (BD.H n) - log (M n) + 0.75 := by
  have h : (100:ℝ) ≤ n+1 := by exact_mod_cast (show 100 ≤ n+1 by omega)
  rw [log_bin_bound,log_bin_bound,Nat.cast_succ]
  linarith only [Fast.growth_log hn,elementary_growth h,log_two_gt_d9]

theorem near_hadamard (o : HadamardOrder (m+1)) (p : 99 ≤ m) (l : m ≤ n) :
    log (BD.H n) - log (M n) ≤ 0.75*((n:ℝ)-m) := by
  induction n,l using Nat.le_induction with
  | base => simp [binary_attains o]
  | succ n le ih =>
    rw [Nat.cast_succ]
    linarith only [ih,gap_step (p.trans le)]

theorem net_lower (hn : 256 ≤ n) : log (BD.H n) - log (M n) ≤ 0.03*n := by
  obtain ⟨h,lo,ord,v⟩ := Radix.nearby (show 256 ≤ n+1 by omega)
  have he : h-1+1 = h := by omega
  have or' : HadamardOrder (h-1+1) := he.symm ▸ normalized_to_order ord
  apply (near_hadamard or' (by omega) (by omega : h-1 ≤ n)).trans
  have e : (24:ℝ)*n ≤ 25*↑(h-1:ℕ) := by exact_mod_cast (show 24*n ≤ 25*(h-1) by omega)
  linarith only [e]

theorem log_lower_M (hn : 256 ≤ n) :
    (n:ℝ)*(log (n:ℝ)-1.45) ≤ 2*log (M n:ℝ) := by
  have g := net_lower hn
  rw [log_bin_bound] at g
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have inc : log (n:ℝ) ≤ log ((n:ℝ)+1) := log_le_log p (by linarith)
  have pos := log_nonneg (by linarith : 1 ≤ (n:ℝ)+1)
  linarith only [g,p,pos,mul_le_mul_of_nonneg_left inc p.le,
    mul_le_mul_of_nonneg_left log_two_lt_d9.le p.le]

end
end BD.Optim
