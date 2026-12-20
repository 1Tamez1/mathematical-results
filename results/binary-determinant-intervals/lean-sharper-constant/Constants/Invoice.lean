import Constants.GradedCost
import Constants.Combine

/-! A rational test for the full adaptive construction. Q represents
Q/100 to avoid a lost integer at small orders. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n lo hi g t i j l f r Q Z gain loss W cost H L K R : ℕ} {b c k : ℝ}

def Invoice (lo hi g t i j l f r Q Z gain loss W : ℕ) (b c k : ℝ) :=
  Ready lo W ∧ t+1 ≤ lo+g ∧
  (0 < b ∧ 2*b < 1 ∧ 1 ≤ c ∧ c ≤ b*↑(t+1:ℕ) ∧ 0 ≤ k ∧ 2-c/2 ≤ k ∧
    2-c/2+(2-c/3)*b+factor3 b*b^2 ≤ k) ∧
  0 < Q ∧ 1 ≤ Z ∧ high8 Q f-low8 100 53 ≤ c-k*b ∧
  high8 (hi+g) i+(((Z:ℝ)-1)*floorWidth t/(Q/100:ℝ))*
    (1+high8 (hi+g) i-low8 (t+1) j) ≤ t*low8 Z r ∧
  energy t b c (high8 (hi+g) i-low8 (t+1) j) + (loss+1:ℝ)*0.693148 ≤
    g*floorRate W l + gain*0.693147

theorem investment (test : Invoice lo hi g t i j l f r Q Z gain loss W b c k)
    (a : lo ≤ n) (h : n ≤ hi) :
    ∃ A : Square (n+g), Binary A ∧ A.det ≠ 0 ∧ deficiency A t ∧
      (2:ℤ)^loss*(M n:ℤ) ≤ 2^gain*|A.det| := by
  obtain ⟨hl,sz,⟨bp,bu,cp,cu,kp,ku,dr⟩,q0,z0,atom,risk,pay⟩ := test
  have hl0 := hl.1
  have setup : Graded t b c k := ⟨⟨bp,bu,by linarith,cu,kp,ku,dr⟩,cp⟩
  have prev : (↑(n+g:ℕ):ℝ) ≤ ↑(hi+g:ℕ) := by exact_mod_cast (show n+g ≤ hi+g by omega)
  have p : 0 < n+g := by omega
  have u : log (↑(n+g:ℕ):ℝ) ≤ high8 (hi+g) i :=
    (log_le_log (by positivity) prev).trans (high8_ok i (by omega))
  have hz : (1:ℝ) ≤ Z := by exact_mod_cast z0
  have lw : low8 (t+1) j ≤ log (floorWidth t) := low8_ok _ (Nat.succ_pos t)
  have cost : 0 ≤ ((Z:ℝ)-1)*floorWidth t/(Q/100:ℝ) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hz) (floor_pos _).le) (by positivity)
  have risk' : log (↑(n+g:ℕ):ℝ)+((Z-1:ℝ)*floorWidth t/(Q/100:ℝ))*
      (1+log (↑(n+g:ℕ):ℝ)-log (floorWidth t)) ≤ t*log (Z:ℝ) :=
    ((add_le_add u (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl u) lw) cost)).trans
      risk).trans (mul_le_mul_of_nonneg_left (low8_ok r z0) (by positivity))
  have qa : log (Q/100:ℝ) ≤ c-k*b := by
    rw [log_div (by positivity) (by norm_num)]
    exact (sub_le_sub (high8_ok f q0) (by simpa using low8_ok 53 (show 0<100 by decide))).trans atom
  obtain ⟨A,bA,nz,df,big⟩ := graded_square (by omega) (by omega) setup (by positivity) hz qa risk'
  let B := energy t b c (log (↑(n+g:ℕ):ℝ)-log (floorWidth t))
  have bill : B ≤ energy t b c (high8 (hi+g) i-low8 (t+1) j) :=
    energy_le setup.cost (sub_nonneg.mpr (log_le_log (floor_pos _)
      (Nat.cast_le.mpr (by omega : t+1≤n+g)))) (sub_le_sub u lw)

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

theorem graded_band (test : Invoice lo hi g t i j l f r Q Z gain loss W b c k)
    (red : Route (hi+g+cost) t 1 cost gain loss)
    (h1 : Small (hi+g+cost) H) (cb : Codec H L)
    (h2 : Discrepancy.Modest (hi+g+cost+1+L) K) (rb : Codec K R)
    (a : lo ≤ n) (h : n ≤ hi) :
    Covers n (n + (g+cost+1+L+2+2*R)) := by
  exact financed (by have := test.1.1;omega) (investment test a h) red h1 cb h2 rb a h

end
end BD.Optim.Flex
