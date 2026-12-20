import Constants.FastReduce
import Constants.Combine

/-! A binary, determinant-retaining square of defect at most one.
The starting order is a free parameter. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

def principal (m : ℕ) := m + deficit m + 17

lemma principal_bound (hm : 65536 ≤ m) : 20*principal m ≤ 21*m := by
  have := (deficit_bounds hm).2
  unfold principal;omega

def Core (n m : ℕ) :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (A : Matrix X X ℤ),
    Sound A m 1 ∧ Fintype.card X ≤ principal m ∧ (M n:ℤ) ≤ |A.det|

def Retains (n m : ℕ) := (2:ℕ)^(deficit m-16)*m^17*M n ≤ M m

theorem core (hm : 65536 ≤ m) (ret : Retains n m) : Core n m := by
  obtain ⟨A,b,nz,df,dm,r,l⟩ := joint hm
  have inv : Aᵀ.det ≠ 0 := by rw [det_transpose];exact nz
  have s : Sound A m (deficit m) :=
    ⟨by simp,b,nz,⟨initial_distance b nz r,initial_distance (fun i j => b j i) inv l⟩,df⟩
  obtain ⟨Y,fi,de,B,h,c,sz⟩ := reduce hm s (Fintype.card_fin _)
  refine ⟨Y,fi,de,B,h,c,?_⟩
  have t : (2:ℤ)^(deficit m-16)*(m:ℤ)^17*(M n:ℤ) ≤ (M m:ℤ) := by
    unfold Retains at ret; exact_mod_cast ret
  have eq : 2*(m:ℤ)^17*(2^(deficit m-17)*|B.det|) =
      (2:ℤ)^(deficit m-16)*(m:ℤ)^17*|B.det| := by
    rw [show (2:ℤ)^(deficit m-16) = 2*2^(deficit m-17) by
      conv_lhs => rw [show deficit m-16=deficit m-17+1 by have := (deficit_bounds hm).1;omega]
      rw [pow_succ']]
    ring
  have u := t.trans (dm.trans (mul_le_mul_of_nonneg_left sz (by positivity)))
  rw [eq] at u
  have mp : 0 < (m:ℤ) := by omega
  exact le_of_mul_le_mul_left u (by positivity)

lemma growth_log (hn : 99 ≤ n) :
    log (M n) + log (n+1:ℝ)/2 - 0.93 ≤ log (M (n+1)) := by
  have a : (0:ℝ) < M n := M_pos _
  have s : 0 < √((n:ℝ)+1) := by positivity
  have u : (M n:ℝ) * ((0.3975) * √((n:ℝ)+1)) ≤ M (n+1) :=
    (mul_le_mul_of_nonneg_left (by linarith : 0.3975 * √((n:ℝ)+1) ≤
      (1+0.795 * √((n:ℝ)+1))/2) a.le).trans (majority_growth hn)
  have h := log_le_log (by positivity) u
  rw [log_mul a.ne' (by positivity),log_mul (by norm_num) s.ne',log_sqrt (by positivity)] at h
  have z := log_nonneg (by norm_num : (1:ℝ) ≤ 0.3975^3*2^4)
  rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow] at z
  push_cast at z
  linarith [log_two_lt_d9]

theorem grow_by (hn : 99 ≤ n) (k : ℕ) :
    log (M n) + k * (log (n+1:ℝ)/2 - 0.93) ≤ log (M (n+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    have t := growth_log (n:=n+k) (by omega)
    have l : log (n+1:ℝ) ≤ log (↑(n+k:ℕ)+1:ℝ) :=
      log_le_log (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k])
    push_cast at *
    linarith

theorem growth_budget (hn : 99 ≤ n) {k : ℕ} {z : ℝ} (p : 0 < z)
    (budget : log z ≤ k * (log (n+1:ℝ)/2 - 0.93)) :
    z * (M n:ℝ) ≤ M (n+k) := by
  have nn := M_pos n
  apply (log_le_log_iff (by positivity) (M_pos _)).mp
  rw [log_mul p.ne' nn.ne']
  linarith [grow_by hn k]

lemma deficit_le (h : 65536 ≤ m) : (deficit m:ℝ) ≤ 5.65 * √(log (m:ℝ)) + 14 := by
  unfold deficit; push_cast
  linarith only [(dial_estimates h).2.1]

lemma root_bound {x : ℝ} (h : 11.09 ≤ x) : 3.33 * √x ≤ x := by
  have p := sq_sqrt (show 0 ≤ x by linarith)
  nlinarith only [p,h,sqrt_nonneg x]

theorem retain44 (hn : 65536 ≤ n) : Retains n (n+44) := by
  have hm : 65536 ≤ n+44 := by omega
  have r : log (↑(n+44:ℕ):ℝ) - log (n+1:ℝ) ≤ 0.001 := by
    rw [←log_div (npos hm).ne' (by positivity)]
    apply (log_le_sub_one_of_pos (by positivity)).trans
    have h : (65536:ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
    push_cast;linarith
  have e : (0:ℝ)<↑(n+44:ℕ) := npos hm
  have t : (2:ℝ)^(deficit (n+44)-16)*(↑(n+44:ℕ):ℝ)^17*(M n:ℝ) ≤ M (n+44) := by
    apply growth_budget (by omega) (by positivity)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    have cc := mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (deficit (n+44)-16))
    rw [Nat.cast_sub (show 16 ≤ deficit (n+44) by have := (deficit_bounds hm).1;omega)] at cc ⊢
    norm_num only [Nat.cast_ofNat] at cc ⊢
    linarith only [cc,r,base_log hm,root_bound (base_log hm),deficit_le hm]
  unfold Retains;exact_mod_cast t

end
end BD.Optim.Fast
