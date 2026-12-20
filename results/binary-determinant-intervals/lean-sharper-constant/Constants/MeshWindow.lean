import Constants.SignedGap
import Constants.Stitch
import Constants.DriveTable
import Constants.MeshLow
import Constants.MeshHigh

/-! The finite range where nearby Hadamard orders give the best uniform bound. -/
namespace BD.Optim.Minors
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s t : Finset X} {k n m : ℕ}

lemma discount_low (a : 40 ≤ n) : added 8.9 n + 2 ≤ n := by
  have x := from40 a
  have g : (40:ℝ) ≤ n := by exact_mod_cast a
  have h := log_ratio (le_trans (by norm_num : (1:ℝ)≤3.68) (from40 (n:=40) (by decide)))
    a (by decide)
  have f : log (↑(40:ℕ):ℝ) ≤ 3.70 := by
    apply (Flex.high8_ok 43 (by decide : 0<40)).trans
    norm_num [Flex.high8,Flex.highlog]
  have c := Nat.ceil_lt_add_one (show 0≤8.9*log (n:ℝ) by linarith)
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_add,Nat.cast_ofNat,added]
  push_cast at h f
  linarith only [c,g,h,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) n)]

lemma discount_high (a : 65700 ≤ n) : added 7.304 n + 65536 ≤ n := by
  have x := from40 (show 40≤n by omega)
  have g : (65700:ℝ) ≤ n := by exact_mod_cast a
  have h := log_ratio (le_trans (by norm_num : (1:ℝ)≤3.68) (from40 (n:=65700) (by decide)))
    a (by decide)
  have f : log (↑(65700:ℕ):ℝ) ≤ 11.2 := by
    apply (Flex.high8_ok 128 (by decide : 0<65700)).trans
    norm_num [Flex.high8,Flex.highlog]
  have c := Nat.ceil_lt_add_one (show 0≤7.304*log (n:ℝ) by linarith)
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_add,Nat.cast_ofNat,added]
  push_cast at h f
  linarith only [c,g,h,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) n)]

lemma back {c : ℝ} (pos : 0 < c) (p : 2 ≤ m)
    (cnt : added c n + m = n) (o : Covers m (m+added c m)) : M m ≤ bStar n := by
  have l : added c m ≤ added c n := Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast
      (show m ≤ n by omega))) pos.le)
  exact (o.pad (by omega : m+added c m ≤ n)).endpoint

theorem finite_gap (p : 2 ≤ n) (r : n ≤ 550000) : gap n ≤ 5.5*log (n:ℝ)^2 := by
  by_cases sm : n < 40
  · exact direct p (by omega)
  have a : 40 ≤ n := by omega
  have g := from40 a
  by_cases hi : 65700 ≤ n
  · let m := n-added 7.304 n
    have d := discount_high hi
    have mm : 65536 ≤ m := by unfold m;omega
    have e : added 7.304 n + m = n := by unfold m;omega
    have ps : 0 < added 7.304 n := Nat.ceil_pos.mpr (by linarith)
    apply sub_shift a (by norm_num : (7:ℝ) ≤ 7.304) e rfl
      (back (by norm_num) (by omega) e (Drive.high_shift mm))
    apply (mesh_high m (by omega) (by omega)).trans
    rw [show (5.5:ℝ)-7.304/2=1.848 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg (by simp))
      (log_le_log (by positivity) (by exact_mod_cast (show m+1≤n by omega))) _) (by norm_num)
  let m := n-added 8.9 n
  have d := discount_low a
  have mm : 2 ≤ m := by unfold m;omega
  have e : added 8.9 n + m = n := by unfold m;omega
  have ps : 0 < added 8.9 n := Nat.ceil_pos.mpr (by linarith)
  apply sub_shift a (by norm_num : (7:ℝ) ≤ 8.9) e rfl
    (back (by norm_num) mm e (below_nine mm))
  by_cases low : m+1 < 160
  · have u := small_mesh.short (by omega : 1≤m+1) low
    push_cast at u
    nlinarith
  apply (mesh_low m (by omega) (by omega)).trans
  rw [show (5.5:ℝ)-8.9/2=1.05 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg (by simp))
    (log_le_log (by positivity) (by exact_mod_cast (show m+1≤n by omega))) _) (by norm_num)

end
end BD.Optim.Minors
