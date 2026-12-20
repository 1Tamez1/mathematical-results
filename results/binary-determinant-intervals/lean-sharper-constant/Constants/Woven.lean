import Constants.WovenRate1
import Constants.WovenRate2
import Constants.WovenRate3
import Constants.WovenRate4
import Constants.WovenSmall
import Constants.NineCaps

/-! Generated from integer certificates by scripts/knit.py. -/
namespace BD.Optim.Amplify.Woven
open Real Presentation.DetRange Flex
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem middle (a : 535 ≤ n) (h : n ≤ 65535) : Covers n (n+added 9.9 n) := by
  by_cases u : n ≤ 599
  · exact fit_log (lo:=535) (i:=73) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run535 (by omega) u)
  by_cases u : n ≤ 672
  · exact fit_log (lo:=600) (i:=74) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run600 (by omega) u)
  by_cases u : n ≤ 707
  · exact fit_log (lo:=673) (i:=75) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run673 (by omega) u)
  by_cases u : n ≤ 731
  · exact fit_log (lo:=708) (i:=76) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run708 (by omega) u)
  by_cases u : n ≤ 819
  · exact fit_log (lo:=732) (i:=76) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run732 (by omega) u)
  by_cases u : n ≤ 918
  · exact fit_log (lo:=820) (i:=77) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run820 (by omega) u)
  by_cases u : n ≤ 1029
  · exact fit_log (lo:=919) (i:=79) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run919 (by omega) u)
  by_cases u : n ≤ 1160
  · exact fit_log (lo:=1030) (i:=80) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run1030 (by omega) u)
  by_cases u : n ≤ 1344
  · exact fit_log (lo:=1161) (i:=81) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run1161 (by omega) u)
  by_cases u : n ≤ 1616
  · exact fit_log (lo:=1345) (i:=83) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run1345 (by omega) u)
  by_cases u : n ≤ 2048
  · exact fit_log (lo:=1617) (i:=85) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run1617 (by omega) u)
  by_cases u : n ≤ 2806
  · exact fit_log (lo:=2049) (i:=88) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run2049 (by omega) u)
  by_cases u : n ≤ 4351
  · exact fit_log (lo:=2807) (i:=92) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run2807 (by omega) u)
  by_cases u : n ≤ 6988
  · exact fit_log (lo:=4352) (i:=97) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run4352 (by omega) u)
  by_cases u : n ≤ 11601
  · exact fit_log (lo:=6989) (i:=102) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run6989 (by omega) u)
  by_cases u : n ≤ 23204
  · exact fit_log (lo:=11602) (i:=108) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run11602 (by omega) u)
  by_cases u : n ≤ 46410
  · exact fit_log (lo:=23205) (i:=116) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run23205 (by omega) u)
  exact fit_log (lo:=46411) (i:=124) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run46411 (by omega) h)

end
end BD.Optim.Amplify.Woven

namespace BD.Optim
open Real Presentation.DetRange

theorem decimal {n : ℕ} (h : 2 ≤ n) : Covers n (n+added 9.9 n) := by
  by_cases a : n ≤ 534
  · exact Radix.Woven.small h a
  by_cases b : n ≤ 65535
  · exact Amplify.Woven.middle (by omega) b
  apply (Lift.threshold (by omega : 65536 ≤ n)).pad
  apply Nat.add_le_add_left
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_right (by norm_num)
    (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))

end BD.Optim
