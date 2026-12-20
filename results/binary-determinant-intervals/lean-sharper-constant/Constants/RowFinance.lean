import Constants.RowBlock
import Constants.AmpleBand

/-! Finance the entire exposure schedule with the certified growth
of the binary maximum and the two free gains at the last banks. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace DP
variable {a q w j k d t : ℕ} {v u : List ℕ}
variable {n lo hi g W j r code y gain loss F : ℕ}

lemma exact_grant (ready : Ready lo W) (a : lo ≤ n) (g : ℕ) :
    (M n:ℝ)*(W:ℝ)^g ≤ 1024^g*(M (n+g):ℝ) := by
  obtain ⟨hl,wp,w⟩ := ready
  have cmp (m : ℕ) (u : lo ≤ m) : (W:ℝ)/1024 ≤ (1+0.795*√(m+1:ℝ))/2 := by
    have d : 2*(W:ℝ)/1024-1 ≤ 0.795*√(m+1:ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (by positivity)]
      apply w.trans;gcongr
    linarith
  induction g with
  | zero => simp
  | succ k ih =>
    have step := (mul_le_mul_of_nonneg_left (cmp (n+k) (by omega)) (M_pos _).le).trans
      (majority_growth (by omega))
    rw [←Nat.add_assoc,pow_succ,pow_succ,←mul_assoc,mul_assoc ((1024:ℝ)^k)]
    apply (mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [step]) (by positivity)

theorem exact_pay {m d A B R Y L G : ℝ} (mpos : 0 ≤ m)
    (_apos : 0 ≤ A) (bpos : 0 < B) (rpos : 0 ≤ R) (ypos : 0 < Y) (gpos : 0 ≤ G)
    {m' : ℝ} (grant : m*A ≤ B*m') (charge : R*m' ≤ d*Y)
    (fin : L*B*Y ≤ A*R*G) : L*m ≤ G*d := by
  apply le_of_mul_le_mul_right _ (mul_pos bpos ypos)
  linarith only [mul_le_mul_of_nonneg_right fin mpos,
    mul_le_mul_of_nonneg_right grant (mul_nonneg rpos gpos),
    mul_le_mul_of_nonneg_right charge (mul_nonneg bpos.le gpos)]

def Paid (N g W F loss y r : ℕ) : Prop :=
  0 < r ∧ N*y < 2*cash ∧
    2^loss*1024^g*(saving*(2*cash)) ≤ W^g*(r*(2*cash-N*y))*F

instance (N g W F loss y r : ℕ) : Decidable (Paid N g W F loss y r) := by
  unfold Paid;infer_instance

theorem prepared (ready : Ready lo W) (e : replay t j code = (hi+g,y,r))
    (ok : Paid (hi+g) g W F loss y r) (a : lo ≤ n) (h : n ≤ hi) :
    ∃ B : Square (n+g), Binary B ∧ B.det ≠ 0 ∧ deficiency B t ∧
      (2:ℤ)^loss*(M n:ℤ) ≤ F*|B.det| := by
  have l := ready.1
  haveI : NeZero (n+g) := ⟨by omega⟩
  obtain ⟨B,hB,d,df,volb⟩ := certificate e ok.1 (n:=n+g) (by omega) ok.2.1
  let R := (r:ℝ)*(2*cash-(↑(hi+g:ℕ):ℝ)*y)
  let Y := (saving:ℝ)*(2*cash)
  have pay : (2:ℝ)^loss*1024^g*Y ≤ (W:ℝ)^g*R*F := by
    have raw := (Nat.cast_le (α:=ℝ)).mpr ok.2.2
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_sub ok.2.1.le,
      Nat.cast_mul,Nat.cast_mul] at raw
    exact raw
  have paid : R*(M (n+g):ℝ) ≤ vol B*Y := by unfold R Y;linarith only [volb]
  have lev : (↑(hi+g:ℕ):ℝ)*y < 2*(cash:ℝ) := by exact_mod_cast ok.2.1
  have u := exact_pay (M_pos n).le (by positivity) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr lev.le)) (show 0 < Y from mul_pos (Nat.cast_pos.mpr sp)
      (mul_pos (by norm_num : (0:ℝ)<2) cash_pos))
    (Nat.cast_nonneg F) (exact_grant ready a g) paid pay
  unfold vol at u
  exact ⟨B,hB,d,df,by exact_mod_cast u⟩

end DP
end
end BD.Optim.Flex
