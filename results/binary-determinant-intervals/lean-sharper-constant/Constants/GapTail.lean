import Constants.SignedGap
import Constants.DriveTable

/-! The factorial discount takes over once the shift is small enough.
Only a few precise order increments are needed here. -/
namespace BD.Optim.Minors
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s t : Finset X} {k n m : ℕ}

open Flex
variable {a i j : ℕ}

lemma bump (u : 10000 ≤ n) : log ((n:ℝ)+1) ≤ log n + 0.0001 := by
  have g : (10000:ℝ) ≤ n := by exact_mod_cast u
  have p : 0 < (n:ℝ) := by linarith
  have e := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [log_div (by positivity) p.ne'] at e
  have r : ((n:ℝ)+1)/n ≤ 1.0001 := by rw [div_le_iff₀ p];linarith
  linarith

lemma zone (base : 10000 ≤ a) (l : a ≤ n) (pos : 0 < k)
    (cnt : k + m = n) (fit : Covers m (m+k))
    (p : (k:ℝ) ≤ 11 * low8 a i)
    (u : (k:ℝ)*(low8 a i-0.193-low8 k j/2)-0.5 ≤ 5.5*(low8 a i)^2) :
    gap n ≤ 5.5*log (n:ℝ)^2 := by
  have h : M m ≤ bStar n := (fit.pad (by omega : m+k ≤ n)).endpoint
  have v := sum_cost (by omega) cnt h pos
  have r : low8 a i ≤ log (n:ℝ) :=
    (low8_ok i (show 0<a by omega)).trans (log_le_log (by exact_mod_cast (show 0<a by omega))
      (by exact_mod_cast l))
  have b : log ((n:ℝ)+1) - log 2 + 0.5 - log k/2 ≤ log n - 0.193 - low8 k j/2 := by
    linarith only [log_two_gt_d9,bump (base.trans l),low8_ok j pos]
  linarith only [v,u,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right p (sub_nonneg.mpr r),sq_nonneg (log (n:ℝ)-low8 a i)]

lemma growth25 {x : ℝ} (h : 25 ≤ x) : log x ≤ 0.13*x ∧ 5*√x ≤ x := by
  have p : 0 < x := by linarith
  have d := log_le_sub_one_of_pos (by positivity : 0 < x/25)
  rw [log_div p.ne' (by norm_num)] at d
  have b : log 25 ≤ 3.24 := by
    apply (high8_ok 37 (by decide : 0<25)).trans
    norm_num [high8,highlog]
  exact ⟨by linarith, by nlinarith only [h,sq_sqrt p.le,sqrt_nonneg x]⟩

set_option exponentiation.threshold 1024 in
lemma tail_log (l : 10^11 ≤ n) : 25 ≤ log (n:ℝ) := by
  apply le_trans _ (log_le_log (by norm_num : (0:ℝ)<10^11)
    (by exact_mod_cast l : (10:ℝ)^11 ≤ n))
  rw [←show (↑(10^11:ℕ):ℝ)=10^11 by norm_num]
  apply le_trans _ (low8_ok 292 (by decide : 0<10^11))
  norm_num [low8,lowlog]

theorem half_cost (l : 10^11 ≤ n) : (Drive.order n:ℝ) ≤ n+5.45*log (n:ℝ) := by
  obtain ⟨f,g⟩ := growth25 (tail_log l)
  linarith only [Drive.effective_order (show 65536 ≤ n by omega),f,g,tail_log l]

theorem tail (l : 10^12 ≤ n) : gap n ≤ 5.5*log (n:ℝ)^2 := by
  let k := added 5.45 n
  let m := n-k
  have x := tail_log (show 10^11 ≤ n by omega)
  have f : (k:ℝ) ≤ 5.45*log n+1 :=
    (Nat.ceil_lt_add_one (by linarith : 0≤5.45*log (n:ℝ))).le
  have q : k + 10^11 ≤ n := by
    rw [←Nat.cast_le (α:=ℝ),Nat.cast_add];push_cast
    have g : (10:ℝ)^12 ≤ n := by exact_mod_cast l
    linarith only [g,f,Fast.x5800 (show 65536≤n by omega)]
  have mm : 10^11 ≤ m := by unfold m;omega
  have h : Drive.order m ≤ n := by
    rw [←Nat.cast_le (α:=ℝ)]
    have r : (m:ℝ) + k = n := by exact_mod_cast (show m+k=n by unfold m;omega)
    have cost : 5.45*log (n:ℝ) ≤ k := Nat.le_ceil _
    have c := log_le_log (by exact_mod_cast (show 0<m by omega) : 0<(m:ℝ))
      (by exact_mod_cast (show m≤n by unfold m;omega) : (m:ℝ)≤n)
    linarith only [half_cost mm,c,r,cost]
  have z := ((Drive.effective (show 420000≤m by omega)).pad h).endpoint
  apply (crude_cost (by omega) (by unfold m;omega : k+m=n) z).trans
  nlinarith only [mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 5.5*log n by linarith)
    (show 0≤log (n:ℝ) by linarith)]

end
end BD.Optim.Minors
