import Constants.TaperCost
import Constants.Bands

/-! A logarithm-free interface for adaptive perturbation certificates.
The search need only supply integers and rationals. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n t : ℕ} {a b k c q z : ℝ}

theorem tilt_square (hn : 2 ≤ n) (size : t+1 ≤ n) (h : Setup t b c k) (p : 0 < q)
    (hz : 1 ≤ z) (atom : log q ≤ c-k*b) (risk : log (n:ℝ)+n*((z-1)/q) ≤ t*log z) :
    ∃ A : Square n, Binary A ∧ A.det ≠ 0 ∧ deficiency A t ∧
      exp (-expense c b (1+log (n:ℝ)-log (↑(t+1:ℕ):ℝ))) * (M n:ℝ)/2 ≤ vol A := by
  let u := (z-1)/q
  have ep : exp (k*b-c) ≤ 1/q := by
    rw [one_div,←exp_log p,←exp_neg,exp_le_exp];linarith
  have cost (i : Fin n) : (z-1)*(1-(h.rate i).a)^width t i ≤
      (1-2*(h.rate i).a)*(exp u-1) := by
    apply (mul_le_mul_of_nonneg_left ((h.survival i).trans
      (mul_le_mul_of_nonneg_left ep (h.pos i).le)) (sub_nonneg.mpr hz)).trans
    have d : u ≤ exp u - 1 := by linarith [add_one_le_exp u]
    rw [mul_left_comm,←mul_div_assoc,mul_one]
    exact mul_le_mul_of_nonneg_left d (h.pos i).le
  have bill : fund (n:=n) (fun _ => u) univ ≤ z^t := by
    have pn : (0:ℝ) < n := by positivity
    have zp : 0 < z := by linarith
    rw [fund,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
      ←log_le_log_iff (by positivity) (by positivity),log_mul pn.ne' (exp_pos _).ne',log_exp,log_pow]
    exact risk
  obtain ⟨A,bA,nz,df,big⟩ := adaptive hn hz h.rate h.pos (fun _ => u)
    (fun _ => div_nonneg (sub_nonneg.mpr hz) p.le) cost bill
  exact ⟨A,bA,nz,df,(div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.det size) (by positivity)) (by norm_num)).trans big⟩

def low8 (n i : ℕ) := lowlog (n^8) i / 8
def high8 (n i : ℕ) := highlog (n^8) i / 8

lemma low8_ok (i : ℕ) (h : 0 < n) : low8 n i ≤ log (n:ℝ) := by
  have u := lowlog_ok i (show 0 < n^8 by positivity)
  rw [Nat.cast_pow,log_pow] at u;unfold low8;push_cast at u;linarith
lemma high8_ok (i : ℕ) (h : 0 < n) : log (n:ℝ) ≤ high8 n i := by
  have u := highlog_ok i (show 0 < n^8 by positivity)
  rw [Nat.cast_pow,log_pow] at u;unfold high8;push_cast at u;linarith

def feeBound (n t i j : ℕ) (b c : ℝ) :=
  expense c b (1+high8 n i-low8 (t+1) j)

end
end BD.Optim.Flex
