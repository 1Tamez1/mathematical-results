import Constants.Minimal

/-! An effective bound from the eight-coordinate amplifier. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {H : ℕ}

lemma base94 : 8 ≤ 1.762*log (94:ℝ) := by
  have t := log_from_pow (a:=(94:ℝ)^2) (by norm_num) 13
  rw [log_pow] at t
  norm_num at t
  linarith [log_two_gt_d9]

lemma tier_fee {J L e : ℕ} (a : 2^e+1 ≤ H) (b : H ≤ J) (cd : Codec J L)
    (ch : 10*L ≤ 12*e+30) : (least H:ℝ) ≤ 1.762*log (↑(H-1:ℕ):ℝ)+3 := by
  have t := log_le_log (by positivity : 0 < (2:ℝ)^e)
    (show (2:ℝ)^e ≤ ↑(H-1:ℕ) by exact_mod_cast (show 2^e ≤ H-1 by omega))
  rw [log_pow] at t
  have h : (least H:ℝ) ≤ L := by exact_mod_cast least_le (cd.weaken b)
  have f : 10*(L:ℝ) ≤ 12*e+30 := by exact_mod_cast ch
  linarith only [t,h,f,Nat.cast_nonneg (α:=ℝ) e,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) e)]

lemma bound94 (p : 2 ≤ H) : (least H:ℝ) ≤ 1.762*log (↑(H-1:ℕ):ℝ)+3 := by
  induction H using Nat.strong_induction_on with
  | h H ih =>
    by_cases q : H ≤ 2
    · exact tier_fee (e:=0) (by omega) q (dense_codec (L:=3) (by decide) (by decide)) (by decide)
    by_cases q : H ≤ 4
    · exact tier_fee (e:=1) (by omega) q stage4 (by decide)
    by_cases q : H ≤ 8
    · exact tier_fee (e:=2) (by omega) q stage5 (by decide)
    by_cases q : H ≤ 16
    · exact tier_fee (e:=3) (by omega) q stage6 (by decide)
    by_cases q : H ≤ 32
    · exact tier_fee (e:=4) (by omega) q stage7 (by decide)
    by_cases q : H ≤ 64
    · exact tier_fee (e:=5) (by omega) q stage8 (by decide)
    by_cases q : H ≤ 94
    · exact tier_fee (e:=6) (by omega) q (growth8 (by decide) codec_one) (by decide)
    let j := (H-1)/94+1
    have a : 2 ≤ j := by unfold j;omega
    have i := ih j (by unfold j;omega) a
    have t := growth8 (by omega : 0<j) (least_ok j)
    have w : (least H:ℝ) ≤ least j+8 := by
      exact_mod_cast least_le (t.weaken (by unfold j;omega : H ≤ j*94))
    have c : (0:ℝ) < ↑(j-1:ℕ) := by exact_mod_cast (show 0<j-1 by omega)
    have e : (↑(j-1:ℕ):ℝ)*94 ≤ ↑(H-1:ℕ) := by
      exact_mod_cast (show (j-1)*94 ≤ H-1 by unfold j;omega)
    have r := log_le_log (by positivity) e
    rw [log_mul c.ne' (by norm_num)] at r
    linarith only [i,w,r,base94]

theorem power_bound (p : 0 < H) : (least H:ℝ) ≤ 1.762*log (H:ℝ)+3 := by
  by_cases q : H=1
  · subst H
    simpa using (show (least 1:ℝ) ≤ 3 by exact_mod_cast (least_le codec_one).trans (by decide : 1≤3))
  have a : 2 ≤ H := by omega
  have l := log_le_log (show (0:ℝ)<↑(H-1:ℕ) by exact_mod_cast (show 0<H-1 by omega))
    (show (↑(H-1:ℕ):ℝ) ≤ H by exact_mod_cast Nat.sub_le H 1)
  linarith only [l,bound94 a]

end
end BD.Optim
