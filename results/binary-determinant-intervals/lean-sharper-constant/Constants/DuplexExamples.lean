import Constants.DuplexLimit

namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}
open Fast
variable {x : ℝ}

def monoRate (B i : ℕ) := (B:ℝ)-1.45-(Flex.high8 (20*B-29) i - Flex.low8 20 35)

lemma small_rate {B i : ℕ} (p : 9 ≤ B) (h : (B:ℝ) ≤ log x) :
    monoRate B i ≤ rate x := by
  have b : (9:ℝ) ≤ B := by exact_mod_cast p
  have w : 0 < (B:ℝ)-1.45 := by linarith
  have v : 0 < log x-1.45 := by linarith
  have g : log ((B:ℝ)-1.45) ≤ Flex.high8 (20*B-29) i - Flex.low8 20 35 := by
    have e : (B:ℝ)-1.45 = (↑(20*B-29:ℕ):ℝ)/20 := by
      rw [Nat.cast_sub (by omega)];push_cast;ring
    rw [e,log_div (by exact_mod_cast (show 20*B-29 ≠ 0 by omega)) (by norm_num)]
    exact sub_le_sub (Flex.high8_ok i (by omega)) (by simpa using Flex.low8_ok 35 (show 0<20 by decide))
  have a := log_le_sub_one_of_pos (div_pos v w)
  rw [log_div v.ne' w.ne'] at a
  have f : (log x-1.45)/((B:ℝ)-1.45) ≤ 1+(log x-B) := by
    rw [div_le_iff₀ w];nlinarith
  unfold monoRate rate;linarith


def Table (B i Q j : ℕ) (c : ℝ) :=
  9 ≤ B ∧ 1 ≤ Q ∧ 2*Flex.high8 Q j ≤ (B:ℝ) ∧
  0 < monoRate B i ∧
  1/0.693147 + (9.05/Q+99/(Q:ℝ)^2) + (1+0.2/(Q:ℝ)^2)/
    (monoRate B i) ≤ c

theorem at_table {B i Q j : ℕ} {c : ℝ} (test : Table B i Q j c)
    (l : 8192 ≤ log (n:ℝ)) (h : (B:ℝ) ≤ log (log (n:ℝ))) :
    Covers n (n+added c n) := by
  obtain ⟨p,q,z,hc,hb⟩ := test
  have pos : 0 < log (n:ℝ) := by linarith
  have r : 1 ≤ (Q:ℝ) := by exact_mod_cast q
  have sz : (Q:ℝ)^2 ≤ log (n:ℝ) := by
    rw [←log_le_log_iff (by positivity) pos,log_pow];push_cast
    linarith only [h,z,Flex.high8_ok j q]
  apply (explicit l).pad
  apply Nat.add_le_add_left
  apply Nat.ceil_mono
  have cost : monoRate B i ≤ rate (log (n:ℝ)) := small_rate p h
  apply (ratio_param l r sz hc cost).trans
  rw [mul_comm c]
  apply mul_le_mul_of_nonneg_left _ pos.le
  have cmp := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1)
    (by norm_num : (0:ℝ)<0.693147) (show (0.693147:ℝ)≤log 2 by linarith [log_two_gt_d9])
  linarith only [cmp,hb]

lemma start_log (pn : 2 ≤ n) (h : 10 ≤ log (log (n:ℝ))) : 8192 ≤ log (n:ℝ) := by
  rw [show (8192:ℝ)=2^13 by norm_num,
    ←log_le_log_iff (by norm_num) (by linarith [log_lower pn] : 0<log (n:ℝ)),log_pow]
  push_cast
  linarith [log_two_lt_d9]

theorem scale9 (h : 8192 ≤ log (n:ℝ)) :
    Covers n (n+added 1.7366 n) :=
  at_table (B:=9) (i:=58) (Q:=90) (j:=52)
    (by norm_num [Table,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog])
    h (by simpa using (light_log h).1)

theorem scale10 (pn : 2 ≤ n) (h : 10 ≤ log (log (n:ℝ))) :
    Covers n (n+added 1.6658 n) :=
  at_table (B:=10) (i:=59) (Q:=146) (j:=58)
    (by norm_num [Table,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog])
    (start_log pn (by linarith)) (by simpa using h)

theorem scale11 (pn : 2 ≤ n) (h : 11 ≤ log (log (n:ℝ))) :
    Covers n (n+added 1.6193 n) :=
  at_table (B:=11) (i:=61) (Q:=241) (j:=63)
    (by norm_num [Table,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog])
    (start_log pn (by linarith)) (by simpa using h)

theorem scale12 (pn : 2 ≤ n) (h : 12 ≤ log (log (n:ℝ))) :
    Covers n (n+added 1.5883 n) :=
  at_table (B:=12) (i:=62) (Q:=398) (j:=69)
    (by norm_num [Table,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog])
    (start_log pn (by linarith)) (by simpa using h)

theorem scale15 (pn : 2 ≤ n) (h : 15 ≤ log (log (n:ℝ))) :
    Covers n (n+added 1.5393 n) :=
  at_table (B:=15) (i:=65) (Q:=1784) (j:=86)
    (by norm_num [Table,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog])
    (start_log pn (by linarith)) (by simpa using h)

theorem scale20 (pn : 2 ≤ n) (h : 20 ≤ log (log (n:ℝ))) :
    Covers n (n+added 1.5072 n) :=
  at_table (B:=20) (i:=68) (Q:=21740) (j:=115)
    (by norm_num [Table,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog])
    (start_log pn (by linarith)) (by simpa using h)

theorem scale22 (pn : 2 ≤ n) (h : 22 ≤ log (log (n:ℝ))) :
    Covers n (n+added 1.5 n) :=
  at_table (B:=22) (i:=69) (Q:=59095) (j:=127)
    (by norm_num [Table,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog])
    (start_log pn (by linarith)) (by simpa using h)

theorem scale25 (pn : 2 ≤ n) (h : 25 ≤ log (log (n:ℝ))) :
    Covers n (n+added 1.4918 n) :=
  at_table (B:=25) (i:=71) (Q:=264848) (j:=144)
    (by norm_num [Table,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog])
    (start_log pn (by linarith)) (by simpa using h)

theorem scale30 (pn : 2 ≤ n) (h : 30 ≤ log (log (n:ℝ))) :
    Covers n (n+added 1.4825 n) :=
  at_table (B:=30) (i:=73) (Q:=1186970) (j:=161)
    (by norm_num [Table,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog])
    (start_log pn (by linarith)) (by simpa using h)

theorem scale40 (pn : 2 ≤ n) (h : 40 ≤ log (log (n:ℝ))) :
    Covers n (n+added 1.4714 n) :=
  at_table (B:=40) (i:=77) (Q:=1186970) (j:=161)
    (by norm_num [Table,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog])
    (start_log pn (by linarith)) (by simpa using h)

theorem scale50 (pn : 2 ≤ n) (h : 50 ≤ log (log (n:ℝ))) :
    Covers n (n+added 1.4651 n) :=
  at_table (B:=50) (i:=79) (Q:=1186970) (j:=161)
    (by norm_num [Table,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog])
    (start_log pn (by linarith)) (by simpa using h)

theorem scale100 (pn : 2 ≤ n) (h : 100 ≤ log (log (n:ℝ))) :
    Covers n (n+added 1.4534 n) :=
  at_table (B:=100) (i:=88) (Q:=1186970) (j:=161)
    (by norm_num [Table,monoRate,Flex.high8,Flex.highlog,Flex.low8,Flex.lowlog])
    (start_log pn (by linarith)) (by simpa using h)

end
end BD.Optim.Duplex