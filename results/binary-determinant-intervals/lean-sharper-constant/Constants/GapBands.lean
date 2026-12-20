import Constants.GapTail
import Constants.MeshWindow

/-! Generated from the integer tests in scripts/gaptable.py. -/
namespace BD.Optim.Minors
open Drive Real Presentation.DetRange Amplify Fast Discrepancy Flex
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
variable {n : ℕ}

theorem ticket550001 (a : 65536 ≤ n) (h : n ≤ 880000) : Covers n (n+89) := by
  exact upper_band (d:=17) (j:=158) (S:=60) (K:=1540)
    (U:=1600) (V:=1600) (L:=14) (R:=14) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 880045 1600; exact Discrepancy.tight_price (i:=249) (R:=662) (B:=1328) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth6 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 880060 1540; exact Discrepancy.tight_price (i:=249) (R:=662) (B:=1328) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth6 (H:=64) (L:=8) (by decide) stage8)

theorem ticket880001 (a : 65536 ≤ n) (h : n ≤ 950000) : Covers n (n+91) := by
  exact upper_band (d:=17) (j:=159) (S:=290) (K:=1311)
    (U:=3072) (V:=1600) (L:=15) (R:=14) (δ:=2) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 950045 3072; exact Discrepancy.tight_price (i:=250) (R:=688) (B:=1380) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 950061 1311; exact priced_round (i:=167) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth6 (H:=64) (L:=8) (by decide) stage8)

theorem ticket950001 (a : 65536 ≤ n) (h : n ≤ 1200000) : Covers n (n+92) := by
  exact upper_band (d:=18) (j:=162) (S:=115) (K:=1486)
    (U:=3072) (V:=1600) (L:=15) (R:=14) (δ:=2) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 1200046 3072; exact Discrepancy.tight_price (i:=254) (R:=773) (B:=1551) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 1200062 1486; exact priced_round (i:=170) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth6 (H:=64) (L:=8) (by decide) stage8)

theorem ticket1200001 (a : 65536 ≤ n) (h : n ≤ 2500000) : Covers n (n+93) := by
  exact upper_band (d:=18) (j:=170) (S:=383) (K:=2689)
    (U:=3072) (V:=3072) (L:=15) (R:=15) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 2500046 3072; exact Discrepancy.tight_price (i:=267) (R:=1117) (B:=2238) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 2500062 2689; exact Discrepancy.tight_price (i:=267) (R:=1117) (B:=2238) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth7 (H:=64) (L:=8) (by decide) stage8)

theorem ticket2500001 (a : 65536 ≤ n) (h : n ≤ 5000000) : Covers n (n+96) := by
  exact upper_band (d:=18) (j:=178) (S:=2129) (K:=3887)
    (U:=6016) (V:=6016) (L:=16) (R:=16) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 5000046 6016; exact Discrepancy.tight_price (i:=279) (R:=1580) (B:=3164) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 5000063 3887; exact Discrepancy.tight_price (i:=279) (R:=1580) (B:=3164) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=64) (L:=8) (by decide) stage8)

theorem ticket5000001 (a : 65536 ≤ n) (h : n ≤ 10000000) : Covers n (n+97) := by
  exact upper_band (d:=19) (j:=186) (S:=402) (K:=5614)
    (U:=6016) (V:=6016) (L:=16) (R:=16) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 10000047 6016; exact Discrepancy.tight_price (i:=291) (R:=2235) (B:=4474) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 10000064 5614; exact Discrepancy.tight_price (i:=291) (R:=2235) (B:=4474) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=64) (L:=8) (by decide) stage8)

theorem ticket10000001 (a : 65536 ≤ n) (h : n ≤ 40000000) : Covers n (n+104) := by
  exact upper_band (d:=20) (j:=202) (S:=605) (K:=11683)
    (U:=12288) (V:=12288) (L:=18) (R:=18) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 40000048 12288; exact Discrepancy.tight_price (i:=315) (R:=4471) (B:=8946) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth7 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8))
    (Close.plain (by change Discrepancy.Tight 40000067 11683; exact Discrepancy.tight_price (i:=315) (R:=4471) (B:=8946) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth7 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8))

theorem ticket40000001 (a : 65536 ≤ n) (h : n ≤ 100000000) : Covers n (n+107) := by
  exact upper_band (d:=20) (j:=213) (S:=5133) (K:=18931)
    (U:=24064) (V:=24064) (L:=19) (R:=19) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 100000048 24064; exact Discrepancy.tight_price (i:=331) (R:=7070) (B:=14144) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8))
    (Close.plain (by change Discrepancy.Tight 100000068 18931; exact Discrepancy.tight_price (i:=331) (R:=7070) (B:=14144) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8))

theorem ticket100000001 (a : 65536 ≤ n) (h : n ≤ 1000000000) : Covers n (n+114) := by
  exact upper_band (d:=21) (j:=239) (S:=14838) (K:=63370)
    (U:=78208) (V:=78208) (L:=21) (R:=21) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 1000000049 78208; exact Discrepancy.tight_price (i:=371) (R:=22359) (B:=44723) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=832) (L:=13) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8))
    (Close.plain (by change Discrepancy.Tight 1000000071 63370; exact Discrepancy.tight_price (i:=371) (R:=22359) (B:=44723) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=832) (L:=13) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8))

theorem ticket1000000001 (a : 65536 ≤ n) (h : n ≤ 10000000000) : Covers n (n+121) := by
  exact upper_band (d:=22) (j:=266) (S:=77870) (K:=210898)
    (U:=288768) (V:=288768) (L:=23) (R:=23) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 10000000050 288768; exact Discrepancy.tight_price (i:=411) (R:=70709) (B:=141423) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=3072) (L:=15) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8))
    (Close.plain (by change Discrepancy.Tight 10000000074 210898; exact Discrepancy.tight_price (i:=411) (R:=70709) (B:=141423) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=3072) (L:=15) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8))

theorem ticket10000000001 (a : 65536 ≤ n) (h : n ≤ 1000000000000) : Covers n (n+138) := by
  exact upper_band (d:=25) (j:=319) (S:=380379) (K:=1881638)
    (U:=3958528) (V:=2262016) (L:=28) (R:=27) (δ:=2) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 1000000000053 3958528; exact Discrepancy.tight_price (i:=490) (R:=707105) (B:=1414215) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=42112) (L:=20) (by decide) (growth8 (H:=448) (L:=12) (by decide) (growth4 (H:=64) (L:=8) (by decide) stage8)))
    (Close.share (by change Modest 1000000000082 1881638; exact priced_round (i:=327) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=24064) (L:=19) (by decide) (growth8 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8)))


theorem gap_bound (h : 2 ≤ n) : gap n ≤ 5.5*log (n:ℝ)^2 := by
  by_cases r : n ≤ 550000
  · exact finite_gap h r
  by_cases w : n ≤ 880000
  · apply zone (m:=n-89) (k:=89) (a:=550001) (i:=153) (j:=52)
      (by decide) (by omega) (by decide) (by omega) (ticket550001 (by omega) (by omega))
      (by norm_num [low8,lowlog]) (by norm_num [low8,lowlog])
  by_cases w : n ≤ 950000
  · apply zone (m:=n-91) (k:=91) (a:=880001) (i:=158) (j:=52)
      (by decide) (by omega) (by decide) (by omega) (ticket880001 (by omega) (by omega))
      (by norm_num [low8,lowlog]) (by norm_num [low8,lowlog])
  by_cases w : n ≤ 1200000
  · apply zone (m:=n-92) (k:=92) (a:=950001) (i:=159) (j:=52)
      (by decide) (by omega) (by decide) (by omega) (ticket950001 (by omega) (by omega))
      (by norm_num [low8,lowlog]) (by norm_num [low8,lowlog])
  by_cases w : n ≤ 2500000
  · apply zone (m:=n-93) (k:=93) (a:=1200001) (i:=162) (j:=52)
      (by decide) (by omega) (by decide) (by omega) (ticket1200001 (by omega) (by omega))
      (by norm_num [low8,lowlog]) (by norm_num [low8,lowlog])
  by_cases w : n ≤ 5000000
  · apply zone (m:=n-96) (k:=96) (a:=2500001) (i:=170) (j:=53)
      (by decide) (by omega) (by decide) (by omega) (ticket2500001 (by omega) (by omega))
      (by norm_num [low8,lowlog]) (by norm_num [low8,lowlog])
  by_cases w : n ≤ 10000000
  · apply zone (m:=n-97) (k:=97) (a:=5000001) (i:=178) (j:=53)
      (by decide) (by omega) (by decide) (by omega) (ticket5000001 (by omega) (by omega))
      (by norm_num [low8,lowlog]) (by norm_num [low8,lowlog])
  by_cases w : n ≤ 40000000
  · apply zone (m:=n-104) (k:=104) (a:=10000001) (i:=186) (j:=54)
      (by decide) (by omega) (by decide) (by omega) (ticket10000001 (by omega) (by omega))
      (by norm_num [low8,lowlog]) (by norm_num [low8,lowlog])
  by_cases w : n ≤ 100000000
  · apply zone (m:=n-107) (k:=107) (a:=40000001) (i:=202) (j:=54)
      (by decide) (by omega) (by decide) (by omega) (ticket40000001 (by omega) (by omega))
      (by norm_num [low8,lowlog]) (by norm_num [low8,lowlog])
  by_cases w : n ≤ 1000000000
  · apply zone (m:=n-114) (k:=114) (a:=100000001) (i:=213) (j:=55)
      (by decide) (by omega) (by decide) (by omega) (ticket100000001 (by omega) (by omega))
      (by norm_num [low8,lowlog]) (by norm_num [low8,lowlog])
  by_cases w : n ≤ 10000000000
  · apply zone (m:=n-121) (k:=121) (a:=1000000001) (i:=239) (j:=55)
      (by decide) (by omega) (by decide) (by omega) (ticket1000000001 (by omega) (by omega))
      (by norm_num [low8,lowlog]) (by norm_num [low8,lowlog])
  by_cases w : n ≤ 1000000000000
  · apply zone (m:=n-138) (k:=138) (a:=10000000001) (i:=266) (j:=57)
      (by decide) (by omega) (by decide) (by omega) (ticket10000000001 (by omega) (by omega))
      (by norm_num [low8,lowlog]) (by norm_num [low8,lowlog])
  exact tail (by omega)

end
end BD.Optim.Minors
