import Constants.StitchRate1
import Constants.StitchRate2
import Constants.StitchRate3
import Constants.StitchRate4
import Constants.StitchRate5
import Constants.StitchRate6
import Constants.StitchSmall
import Constants.LiftTable

/-! Generated from integer certificates by scripts/knit.py. -/
namespace BD.Optim.Amplify.Stitch
open Real Presentation.DetRange Flex
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem middle (a : 510 ≤ n) (h : n ≤ 65535) : Covers n (n+added 8.9 n) := by
  by_cases u : n ≤ 534
  · exact fit_log (lo:=510) (i:=72) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run510 (by omega) u)
  by_cases u : n ≤ 561
  · exact fit_log (lo:=535) (i:=73) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run535 (by omega) u)
  by_cases u : n ≤ 609
  · exact fit_log (lo:=562) (i:=73) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run562 (by omega) u)
  by_cases u : n ≤ 661
  · exact fit_log (lo:=610) (i:=74) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run610 (by omega) u)
  by_cases u : n ≤ 694
  · exact fit_log (lo:=662) (i:=75) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run662 (by omega) u)
  by_cases u : n ≤ 729
  · exact fit_log (lo:=695) (i:=76) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run695 (by omega) u)
  by_cases u : n ≤ 750
  · exact fit_log (lo:=730) (i:=76) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run730 (by omega) u)
  by_cases u : n ≤ 757
  · exact fit_log (lo:=751) (i:=76) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run751 (by omega) u)
  by_cases u : n ≤ 761
  · exact fit_log (lo:=758) (i:=77) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run758 (by omega) u)
  by_cases u : n ≤ 826
  · exact fit_log (lo:=762) (i:=77) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run762 (by omega) u)
  by_cases u : n ≤ 867
  · exact fit_log (lo:=827) (i:=78) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run827 (by omega) u)
  by_cases u : n ≤ 941
  · exact fit_log (lo:=868) (i:=78) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run868 (by omega) u)
  by_cases u : n ≤ 1022
  · exact fit_log (lo:=942) (i:=79) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run942 (by omega) u)
  by_cases u : n ≤ 1109
  · exact fit_log (lo:=1023) (i:=80) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run1023 (by omega) u)
  by_cases u : n ≤ 1204
  · exact fit_log (lo:=1110) (i:=81) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run1110 (by omega) u)
  by_cases u : n ≤ 1433
  · exact fit_log (lo:=1205) (i:=82) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run1205 (by omega) u)
  by_cases u : n ≤ 1706
  · exact fit_log (lo:=1434) (i:=84) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run1434 (by omega) u)
  by_cases u : n ≤ 2031
  · exact fit_log (lo:=1707) (i:=86) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run1707 (by omega) u)
  by_cases u : n ≤ 2418
  · exact fit_log (lo:=2032) (i:=88) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run2032 (by omega) u)
  by_cases u : n ≤ 2878
  · exact fit_log (lo:=2419) (i:=90) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run2419 (by omega) u)
  by_cases u : n ≤ 3426
  · exact fit_log (lo:=2879) (i:=92) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run2879 (by omega) u)
  by_cases u : n ≤ 4557
  · exact fit_log (lo:=3427) (i:=94) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run3427 (by omega) u)
  by_cases u : n ≤ 6062
  · exact fit_log (lo:=4558) (i:=97) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run4558 (by omega) u)
  by_cases u : n ≤ 8063
  · exact fit_log (lo:=6063) (i:=101) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run6063 (by omega) u)
  by_cases u : n ≤ 10725
  · exact fit_log (lo:=8064) (i:=104) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run8064 (by omega) u)
  by_cases u : n ≤ 14265
  · exact fit_log (lo:=10726) (i:=107) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run10726 (by omega) u)
  by_cases u : n ≤ 18973
  · exact fit_log (lo:=14266) (i:=110) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run14266 (by omega) u)
  by_cases u : n ≤ 29409
  · exact fit_log (lo:=18974) (i:=114) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run18974 (by omega) u)
  by_cases u : n ≤ 45585
  · exact fit_log (lo:=29410) (i:=119) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run29410 (by omega) u)
  exact fit_log (lo:=45586) (i:=124) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (run45586 (by omega) h)

end
end BD.Optim.Amplify.Stitch

namespace BD.Optim
open Real Presentation.DetRange

theorem below_nine {n : ℕ} (h : 2 ≤ n) : Covers n (n+added 8.9 n) := by
  by_cases a : n ≤ 509
  · exact Radix.Stitch.small h a
  by_cases b : n ≤ 65535
  · exact Amplify.Stitch.middle (by omega) b
  apply (Lift.high_shift (by omega : 65536 ≤ n)).pad
  apply Nat.add_le_add_left
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_right (by norm_num)
    (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))

end BD.Optim
