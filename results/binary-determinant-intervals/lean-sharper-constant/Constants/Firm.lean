import Constants.StrongGrowth
import Constants.Price

/-! Finance the perturbation from a certified lower endpoint.
The lower bound W/1024 retains the additive term in each growth factor. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n lo hi g t i j l f r Q Z gain loss W cost H L K R : ℕ} {b c k : ℝ}

def Ready (lo W : ℕ) :=
  99 ≤ lo ∧ 0 < W ∧ (2*(W:ℝ)/1024-1)^2 ≤ 0.795^2*(lo+1:ℝ)

def floorRate (W l : ℕ) := low8 W l - 10*0.693148

lemma ready_step (u : Ready lo W) (hn : lo ≤ n) :
    log (M n) + floorRate W l ≤ log (M (n+1)) := by
  obtain ⟨hl,wp,w⟩ := u
  have cmp : (W:ℝ)/1024 ≤ (1+0.795*√(n+1:ℝ))/2 := by
    have d : 2*(W:ℝ)/1024-1 ≤ 0.795*√(n+1:ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (by positivity)]
      apply w.trans;gcongr
    linarith
  have a := M_pos n
  have d := log_le_log (by positivity) ((mul_le_mul_of_nonneg_left cmp a.le).trans
    (majority_growth (by omega)))
  rw [log_mul a.ne' (by positivity),log_div (by positivity) (by norm_num),
    show (1024:ℝ)=2^10 by norm_num,log_pow] at d
  unfold floorRate
  push_cast at d
  linarith [log_two_lt_d9,low8_ok l wp]

theorem ready_budget {x : ℝ} (u : Ready lo W) (a : lo ≤ n) (px : 0 < x)
    (pay : log x ≤ (g:ℝ)*floorRate W l) :
    x*(M n:ℝ) ≤ M (n+g) := by
  have d (k : ℕ) : log (M n)+k*floorRate W l ≤ log (M (n+k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [←Nat.add_assoc,Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact (add_le_add ih le_rfl).trans (ready_step u (by omega))
  have p := M_pos n
  rw [←log_le_log_iff (by positivity) (M_pos _),log_mul px.ne' p.ne']
  linarith only [pay,d g]

def Grant (lo hi g t i j l f r Q Z gain loss W : ℕ) (b c k : ℝ) :=
  Ready lo W ∧ t+1 ≤ lo+g ∧
  (0 < b ∧ 2*b < 1 ∧ 0 ≤ c ∧ c ≤ b*↑(t+1:ℕ) ∧ 0 ≤ k ∧ 2-c/2 ≤ k ∧
    2-c/2+(2-c/3)*b+factor3 b*b^2 ≤ k) ∧
  0 < Q ∧ 1 ≤ Z ∧ high8 Q f ≤ c-k*b ∧
  high8 (hi+g) i+↑(hi+g:ℕ)*(((Z:ℝ)-1)/Q) ≤ t*low8 Z r ∧
  feeBound (hi+g) t i j b c + (loss+1:ℝ)*0.693148 ≤
    g*floorRate W l + gain*0.693147

theorem grant_start (test : Grant lo hi g t i j l f r Q Z gain loss W b c k)
    (a : lo ≤ n) (h : n ≤ hi) :
    ∃ A : Square (n+g), Binary A ∧ A.det ≠ 0 ∧ deficiency A t ∧
      (2:ℤ)^loss*(M n:ℤ) ≤ 2^gain*|A.det| := by
  obtain ⟨hl,sz,⟨bp,bu,cp,cu,kp,ku,dr⟩,q0,z0,atom,risk,pay⟩ := test
  have hl0 := hl.1
  have setup : Setup t b c k := ⟨bp,bu,cp,cu,kp,ku,dr⟩
  have prev : (↑(n+g:ℕ):ℝ) ≤ ↑(hi+g:ℕ) := by exact_mod_cast (show n+g ≤ hi+g by omega)
  have p : 0 < n+g := by omega
  have u : log (↑(n+g:ℕ):ℝ) ≤ high8 (hi+g) i :=
    (log_le_log (by positivity) prev).trans (high8_ok i (by omega))
  have hz : (1:ℝ) ≤ Z := by exact_mod_cast z0
  have risk' : log (↑(n+g:ℕ):ℝ)+↑(n+g:ℕ)*(((Z:ℝ)-1)/Q) ≤ t*log (Z:ℝ) :=
    ((add_le_add u (mul_le_mul_of_nonneg_right prev
      (div_nonneg (sub_nonneg.mpr hz) (by positivity)))).trans risk).trans
        (mul_le_mul_of_nonneg_left (low8_ok r z0) (by positivity))
  obtain ⟨A,bA,nz,df,big⟩ := tilt_square (by omega) (by omega) setup (by positivity) hz
    ((high8_ok f q0).trans atom) risk'
  let B := expense c b (1+log (↑(n+g:ℕ):ℝ)-log (↑(t+1:ℕ):ℝ))
  have bill : B ≤ feeBound (hi+g) t i j b c := by
    unfold B feeBound expense
    gcongr
    exact low8_ok j (Nat.succ_pos t)
  have up : exp B*(2:ℝ)^(loss+1)/2^gain*(M n:ℝ) ≤ M (n+g) := by
    apply ready_budget (l:=l) hl a (by positivity)
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_exp,log_pow,log_pow,Nat.cast_add,Nat.cast_one]
    linarith only [pay,bill,
      mul_le_mul_of_nonneg_left (show log (2:ℝ) ≤ 0.693148 by linarith [log_two_lt_d9])
        (by positivity : 0 ≤ (loss+1:ℝ)),mul_le_mul_of_nonneg_left
          (show 0.693147 ≤ log (2:ℝ) by linarith [log_two_gt_d9])
            (Nat.cast_nonneg (α:=ℝ) gain)]
  have score := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left up (exp_pos (-B)).le) (by norm_num : (0:ℝ) ≤ 2)).trans big
  rw [pow_succ,exp_neg] at score
  have e : (2:ℝ)^loss*(M n:ℝ) ≤ 2^gain*|(A.det:ℝ)| := by
    apply (div_le_iff₀' (by positivity : (0:ℝ)<2^gain)).mp
    convert score using 1
    field_simp
  exact ⟨A,bA,nz,df,by exact_mod_cast e⟩

end
end BD.Optim.Flex
