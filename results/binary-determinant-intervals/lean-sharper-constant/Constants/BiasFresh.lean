import Constants.Extract
import Constants.Bias

/-! Transfer the short-span estimate from fair bits by a density second moment. -/
namespace BD.Optim.Drive
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {s : ℕ}

lemma tilted_budget (h : 65536 ≤ n) (hs : 32*s ≤ n) :
    (41/25:ℝ)^n * ((n.choose s:ℝ) * cost n s) ≤ 1/1000000 := by
  have hn : (65536:ℝ) ≤ n := by exact_mod_cast h
  have lt : 32*(s:ℝ) ≤ n := by exact_mod_cast hs

  let d := n-(2*s+1)
  have lower : (n:ℝ) ≤ d+2*(s:ℝ)+1 := by exact_mod_cast (show n ≤ d+2*s+1 by unfold d;omega)
  have pl : (1+(n:ℝ))*(2*n*(2*n)+1) ≤ (n:ℝ)^4 := by
    have le : 1+(n:ℝ) ≤ 2*n := by linarith
    have le' : (2*(n:ℝ)*(2*n)+1) ≤ 5*n^2 := by nlinarith
    apply (mul_le_mul le le' (by positivity) (by positivity)).trans
    nlinarith only [mul_nonneg (show 0 ≤ (n:ℝ)-10 by linarith) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3)]
  have l : log (41/25) ≤ 0.495 := by
    have u := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (41/25)^7 / 2^5)
    rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at u
    push_cast at u
    linarith [log_two_lt_d9]
  have factor : (41/25:ℝ)^n ≤ exp ((n:ℝ)*0.495) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) ((log_le_iff_le_exp (by norm_num)).mp l) _
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000000),cost,smallPrice,←mul_assoc (1+(n:ℝ))]
  apply le_trans (mul_le_mul (mul_le_mul factor (mul_le_mul (choose_bar (n:=n) (s:=s)
    (by omega) (by norm_num) fortyEight)
    (mul_le_mul_of_nonneg_right pl (by positivity)) (by positivity) (exp_pos _).le)
    (by positivity) (exp_pos _).le)
    (show (1000000:ℝ) ≤ (n:ℝ)^2 by nlinarith) (by norm_num) (by positivity))
  have po (j : ℕ) : (n:ℝ)^j = exp (j*log (n:ℝ)) := by
    rw [exp_nat_mul,exp_log (Fast.npos h)]
  have po' : (1/2:ℝ)^d = exp ((d:ℝ)*(-log 2)) := by
    rw [exp_nat_mul,exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]
  rw [po 4,po 2,po']
  simp only [← exp_add,exp_le_one_iff]
  push_cast
  linarith only [hn,lt,lower,x5800 h,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) d)]

lemma fair_short (_hn : 65536 ≤ Fintype.card X) (hs : 32*s ≤ Fintype.card X)
    (b : Binary A) :
    pr (fun w => ¬Fresh A (s+1) (vecBit w)) ≤
      ((Fintype.card X).choose s:ℝ)*cost (Fintype.card X) s := by
  rw [Lift.bit_pr (fun v => ¬Fresh A (s+1) v)]
  have ha : 0 < (1:ℕ) := by decide
  have ht : (1+1)/2 ≤ 2^Fintype.card X := Nat.one_le_two_pow
  have bd : ∀ i j, |A i j| ≤ (2:ℤ)^Fintype.card X := fun i j => digit_bound (b i j) _
  let H (S : Finset X) (w : Seeds X 1) :=
    ∃ p : Nat.Primes, vec (PF p) (signal w) ∈ rows (PF p) Aᵀ S
  apply le_trans (pr_union_le (univ.powersetCard s) H _ ?_)
  · rw [card_powersetCard,card_univ]
  · intro w h
    unfold Fresh at h
    push Not at h
    obtain ⟨p,S,hS,e⟩ := h
    obtain ⟨U,hu,hun,hc⟩ := exists_subsuperset_card_eq (subset_univ S)
      (show S.card ≤ s by omega) (by rw [card_univ];omega)
    exact ⟨U,mem_powersetCard.mpr ⟨hun,hc⟩,p,rows_mono hu e⟩
  intro S h
  have e := (mem_powersetCard.mp h).2
  rw [← e]
  exact full_projection S Aᵀ ha ht (fun i j => bd j i) (by omega)


theorem biased_fresh {x : X → ℤ} (bx : ∀ i, Bit (x i)) (hn : 65536 ≤ n)
    (lo : n ≤ Fintype.card X) (b : Binary A) :
    tilted x (fun w => ¬Fresh A (protectedWidth n) (vecBit w)) ≤ 0.001 := by
  have h : 32*(n/32) ≤ Fintype.card X := by omega
  apply le_of_sq_le_sq _ (by norm_num)
  apply (tilted_cs bx _).trans
  apply (mul_le_mul_of_nonneg_left (fair_short (hn.trans lo) h b) (by positivity)).trans
  exact (tilted_budget (hn.trans lo) h).trans (by norm_num)

end
end BD.Optim.Drive
