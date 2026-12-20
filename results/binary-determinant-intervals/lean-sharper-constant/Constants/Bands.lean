import Constants.PlainFrame

/-! A finite band of target orders is certified by inequalities of
rational numbers. Only the two ends of the band enter the checks. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {n t d e T L u v : ℕ}

def lowlog (n i : ℕ) := (i:ℝ)*0.693147 + 1 - (2:ℝ)^i/n
def highlog (n i : ℕ) := (i:ℝ)*0.693148 + (n:ℝ)/2^i - 1

lemma lowlog_ok (i : ℕ) (h : 0 < n) : lowlog n i ≤ log (n:ℝ) := by
  apply le_trans _ (log_from_pow (by positivity) i)
  unfold lowlog
  linarith only [mul_le_mul_of_nonneg_left (show 0.693147 ≤ log (2:ℝ) by
    linarith [log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) i)]

lemma highlog_ok (i : ℕ) (h : 0 < n) : log (n:ℝ) ≤ highlog n i := by
  have t := log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/2^i)
  rw [log_div (by positivity) (by positivity),log_pow] at t
  unfold highlog
  linarith only [t,mul_le_mul_of_nonneg_left (show log (2:ℝ) ≤ 0.693148 by
    linarith [log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) i)]

variable {lo hi g i j l z cost loss R H Q : ℕ} {b k c : ℝ}

def meanCost (hi g t i j : ℕ) (k c : ℝ) :=
  k*c*(1+highlog (hi+g) i-lowlog (t+1) j)

def BandOK (lo hi g t i j l z loss : ℕ) (b k c : ℝ) :=
  let B := meanCost hi g t i j k c
  2 ≤ lo ∧ t+1 ≤ lo+g ∧
  (0 ≤ b ∧ 2*b ≤ 1 ∧ 0 ≤ k ∧ k ≤ 4 ∧ 0 ≤ k-2-(2*k-k^2/2)*b-k^2*b^2) ∧
  0 ≤ c ∧ c ≤ b*↑(t+1:ℕ) ∧ 0 ≤ c-z*0.693148 ∧
  3*highlog (hi+g) i + 1.4 + (↑(hi+g:ℕ):ℝ)/2^z + B ≤ (c-z*0.693148)*t ∧
  B + (loss+1:ℝ)*0.693148 ≤ g*(lowlog (lo+1) l/2-1.28)

theorem band_start (test : BandOK lo hi g t i j l z loss b k c)
    (a : lo ≤ n) (h : n ≤ hi) :
    ∃ A : Square (n+g), Binary A ∧ A.det ≠ 0 ∧ deficiency A t ∧
      (2:ℤ)^loss*(M n:ℤ) ≤ |A.det| := by
  let B := meanCost hi g t i j k c
  let s := c-z*log 2
  obtain ⟨hl,sz,⟨bp,bu,kp,ku,dr⟩,cp,cu,sp,rs,gr⟩ := test
  have p : 0 < n+g := by omega
  have u : log (↑(n+g:ℕ):ℝ) ≤ highlog (hi+g) i :=
    (log_le_log (by positivity) (show (↑(n+g:ℕ):ℝ) ≤ ↑(hi+g:ℕ) by exact_mod_cast
      (show n+g ≤ hi+g by omega))).trans (highlog_ok i (by omega))
  have small : log (2:ℝ) ≤ 0.693148 := by linarith [log_two_lt_d9]
  have low : c-z*0.693148 ≤ s := sub_le_sub_left
    (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)) _
  have bill : k*c*(1+log (↑(n+g:ℕ):ℝ)-log (↑(t+1:ℕ):ℝ)) ≤ B :=
    mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl u)
      (lowlog_ok j (Nat.succ_pos t))) (mul_nonneg kp cp)
  have ex : exp (s-c) = 1/(2:ℝ)^z := by
    rw [show s-c= -(z*log 2) by unfold s;ring,exp_neg,exp_nat_mul,exp_log (by norm_num),one_div]
  have risk : 3*log (↑(n+g:ℕ):ℝ)+1.4+↑(n+g:ℕ)*exp (s-c)+B ≤ s*t := by
    rw [ex,←mul_div_assoc,mul_one]
    have v : (↑(n+g:ℕ):ℝ)/2^z ≤ (↑(hi+g:ℕ):ℝ)/2^z :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show n+g ≤ hi+g by omega)) (by positivity)
    linarith only [v,rs,u,mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α:=ℝ) t)]
  have sch : Schedule (n+g) t b k c s B :=
    ⟨by omega,⟨bp,bu,kp,ku,dr⟩,cp,cu,sp.trans low,bill,risk⟩
  have ll : lowlog (lo+1) l ≤ log (n+1:ℝ) :=
    (lowlog_ok l (by omega)).trans (log_le_log (by positivity)
      (by push_cast;gcongr))
  have grow : B+↑(loss+1:ℕ)*log 2 ≤ g*(log (n+1:ℝ)/2-1.28) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [gr,mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α:=ℝ) g),
      mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ (loss+1:ℝ))]
  have up : exp B*(2:ℝ)^(loss+1)*(M n:ℝ) ≤ M (n+g) := by
    apply growth_budget (by positivity)
    rw [log_mul (by positivity) (by positivity),log_exp,log_pow]; exact grow
  obtain ⟨A,ba,nz,r,large⟩ := tapered (by omega) sch
  have gain := (mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ exp (-B)/2)).trans large
  rw [pow_succ,exp_neg] at gain
  have result : (2:ℝ)^loss*(M n:ℝ) ≤ |(A.det:ℝ)| := by
    convert gain using 1
    field_simp
  exact ⟨A,ba,nz,r,by exact_mod_cast result⟩

theorem band_coverage (test : BandOK lo hi g t i j l z loss b k c)
    (red : Reduces (hi+g+cost) t 1 cost loss)
    (pt : 1 ≤ T) (ok : Allowed (hi+g+cost) T 2 99)
    (col : Codec (T/2) L) (row : Codec H R)
    (ht : 512 ≤ H) (sc : T/2 ≤ H) (room : 5*(hi+g+cost+2) ≤ H)
    (last : hi+g+cost+2+R+2*L+1 ≤ 2*Nat.fib Q) (a : lo ≤ n) (h : n ≤ hi) :
    Covers n (n + (g+cost+2+R+2*L+1+2*(Q+1))) := by
  obtain ⟨A,ba,nz,df,dm⟩ := band_start test a h
  obtain ⟨Y,fy,dy,B,bb,nb,db,sz,dB⟩ := red _ A (by rw [Fintype.card_fin];omega) ba nz df
  rw [Fintype.card_fin] at sz
  have det : (M n:ℤ) ≤ |B.det| := le_of_mul_le_mul_left (dm.trans dB) (by positivity)
  have F := basic_frame sz bb nb db det pt (ok.weaken (by omega)) col ht sc (by omega) row
  apply Covers.pad (F.interval (centered (H:=Nat.fib Q) (by omega)) (fib_codec le_rfl))
  omega

lemma to_log {c : ℝ} (p : 0 ≤ c) (a : 1 ≤ lo) (l : lo ≤ n)
    (pay : (d:ℝ) ≤ c*lowlog lo i) (h : Covers n (n+d)) : Covers n (n+added c n) := by
  apply h.pad
  apply Nat.add_le_add_left
  rw [←Nat.cast_le (α:=ℝ)]
  apply le_trans _ (Nat.le_ceil _)
  exact pay.trans (mul_le_mul_of_nonneg_left ((lowlog_ok i a).trans
    (log_le_log (by positivity) (by exact_mod_cast l))) p)

end
end BD.Optim.Flex
