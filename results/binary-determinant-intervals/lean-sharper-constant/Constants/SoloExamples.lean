import Constants.SoloBound

/-! Numerical instances with fully explicit very-large-order thresholds. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k : ℕ} {x y : ℝ}

def monoRate (B i : ℕ) := (B:ℝ)-4.86-(Flex.high8 (50*B-243) i - Flex.low8 50 45)

lemma small_rate {B i : ℕ} (p : 10 ≤ B) (h : (B:ℝ) ≤ log x) :
    monoRate B i ≤ rate x := by
  have b : (10:ℝ) ≤ B := by exact_mod_cast p
  have w : 0 < (B:ℝ)-4.86 := by linarith
  have v : 0 < log x-4.86 := by linarith
  have g : log ((B:ℝ)-4.86) ≤ Flex.high8 (50*B-243) i - Flex.low8 50 45 := by
    have e : (B:ℝ)-4.86 = (↑(50*B-243:ℕ):ℝ)/50 := by
      rw [Nat.cast_sub (by omega)];push_cast;ring
    rw [e,log_div (by exact_mod_cast (show 50*B-243 ≠ 0 by omega)) (by norm_num)]
    exact sub_le_sub (Flex.high8_ok i (by omega)) (by simpa using Flex.low8_ok 45 (show 0<50 by decide))
  have a := log_le_sub_one_of_pos (div_pos v w)
  rw [log_div v.ne' w.ne'] at a
  have f : (log x-4.86)/((B:ℝ)-4.86) ≤ 1+(log x-B) := by
    rw [div_le_iff₀ w];nlinarith
  unfold monoRate rate;linarith

def SoloAt (B i j : ℕ) (c : ℝ) :=
  10 ≤ B ∧ 7 ≤ j ∧ 2*j*0.693148 ≤ (B:ℝ) ∧
  0 < monoRate B i ∧
  1/0.693147 + (11/2^j+118/((2:ℝ)^j)^2) + 2*(1+2.21/((2:ℝ)^j)^2)/
    (monoRate B i) ≤ c

theorem at_solo {B i j : ℕ} {c : ℝ} (test : SoloAt B i j c) (pn : 2 ≤ n)
    (h : (B:ℝ) ≤ log (log (n:ℝ))) : Covers n (n+added c n) := by
  obtain ⟨p,q,z,hc,hb⟩ := test
  have pos : 0 < log (n:ℝ) := by linarith [log_lower pn]
  have r : 8192 ≤ ((2:ℝ)^j)^2 := by
    exact (by norm_num : (8192:ℝ) ≤ (2^7)^2).trans
      (pow_le_pow_left₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) q) _)
  have size : ((2:ℝ)^j)^2 ≤ log (n:ℝ) := by
    rw [←log_le_log_iff (by positivity) pos,log_pow,log_pow];push_cast
    linarith only [h,z,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) j)]
  have l := r.trans size
  apply (explicit_solo l).pad
  apply Nat.add_le_add_left
  apply Nat.ceil_mono
  have cost : monoRate B i ≤ rate (log (n:ℝ)) := small_rate p h
  apply (solo_ratio_param l (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) size hc cost).trans
  rw [mul_comm c]
  apply mul_le_mul_of_nonneg_left _ pos.le
  have cmp := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1)
    (by norm_num : (0:ℝ)<0.693147) (show (0.693147:ℝ)≤log 2 by linarith [log_two_gt_d9])
  linarith only [cmp,hb]

theorem solo10 (pn : 2 ≤ n) (h : 10 ≤ log (log (n:ℝ))) : Covers n (n+added 2.107 n) :=
  at_solo (B:=10) (i:=64) (j:=7)
    (by norm_num [SoloAt,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog]) pn
    (by simpa using h)

theorem solo11 (pn : 2 ≤ n) (h : 11 ≤ log (log (n:ℝ))) : Covers n (n+added 1.999 n) :=
  at_solo (B:=11) (i:=66) (j:=7)
    (by norm_num [SoloAt,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog]) pn
    (by simpa using h)

theorem solo12 (pn : 2 ≤ n) (h : 12 ≤ log (log (n:ℝ))) : Covers n (n+added 1.875 n) :=
  at_solo (B:=12) (i:=68) (j:=8)
    (by norm_num [SoloAt,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog]) pn
    (by simpa using h)

theorem solo15 (pn : 2 ≤ n) (h : 15 ≤ log (log (n:ℝ))) : Covers n (n+added 1.71 n) :=
  at_solo (B:=15) (i:=72) (j:=10)
    (by norm_num [SoloAt,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog]) pn
    (by simpa using h)

theorem solo20 (pn : 2 ≤ n) (h : 20 ≤ log (log (n:ℝ))) : Covers n (n+added 1.605 n) :=
  at_solo (B:=20) (i:=77) (j:=14)
    (by norm_num [SoloAt,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog]) pn
    (by simpa using h)

theorem solo25 (pn : 2 ≤ n) (h : 25 ≤ log (log (n:ℝ))) : Covers n (n+added 1.56 n) :=
  at_solo (B:=25) (i:=80) (j:=18)
    (by norm_num [SoloAt,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog]) pn
    (by simpa using h)

theorem solo30 (pn : 2 ≤ n) (h : 30 ≤ log (log (n:ℝ))) : Covers n (n+added 1.534 n) :=
  at_solo (B:=30) (i:=82) (j:=21)
    (by norm_num [SoloAt,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog]) pn
    (by simpa using h)

theorem solo35 (pn : 2 ≤ n) (h : 35 ≤ log (log (n:ℝ))) : Covers n (n+added 1.518 n) :=
  at_solo (B:=35) (i:=84) (j:=25)
    (by norm_num [SoloAt,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog]) pn
    (by simpa using h)

theorem solo44 (pn : 2 ≤ n) (h : 44 ≤ log (log (n:ℝ))) : Covers n (n+added 1.5 n) :=
  at_solo (B:=44) (i:=87) (j:=31)
    (by norm_num [SoloAt,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog]) pn
    (by simpa using h)

theorem solo80 (pn : 2 ≤ n) (h : 80 ≤ log (log (n:ℝ))) : Covers n (n+added 1.471 n) :=
  at_solo (B:=80) (i:=95) (j:=57)
    (by norm_num [SoloAt,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog]) pn
    (by simpa using h)

end
end BD.Optim.Fast
