import Constants.DriveBound

/-! Generated from the integer tests in scripts/drivetable.py. -/
namespace BD.Optim.Drive
open Real Presentation.DetRange Amplify Fast Discrepancy Flex
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
variable {n : ℕ}

theorem part65536 (a : 65536 ≤ n) (h : n ≤ 80000) : Covers n (n+82) := by
  exact upper_band (d:=16) (j:=130) (S:=24) (K:=424)
    (U:=448) (V:=448) (L:=12) (R:=12) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 80044 448; exact Discrepancy.tight_price (i:=208) (R:=199) (B:=402) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth4 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 80057 424; exact Discrepancy.tight_price (i:=208) (R:=199) (B:=402) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth4 (H:=64) (L:=8) (by decide) stage8)

theorem part80001 (a : 80001 ≤ n) (h : n ≤ 88000) : Covers n (n+83) := by
  exact upper_band (d:=16) (j:=131) (S:=83) (K:=366)
    (U:=448) (V:=448) (L:=12) (R:=12) (δ:=2) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 88044 448; exact Discrepancy.tight_price (i:=209) (R:=208) (B:=421) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth4 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 88057 366; exact priced_round (i:=139) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth4 (H:=64) (L:=8) (by decide) stage8)

theorem part88001 (a : 88001 ≤ n) (h : n ≤ 120000) : Covers n (n+84) := by
  exact upper_band (d:=16) (j:=135) (S:=17) (K:=432)
    (U:=832) (V:=448) (L:=13) (R:=12) (δ:=2) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 120044 832; exact Discrepancy.tight_price (i:=215) (R:=244) (B:=491) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 120058 432; exact priced_round (i:=143) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth4 (H:=64) (L:=8) (by decide) stage8)

theorem part120001 (a : 120001 ≤ n) (h : n ≤ 170000) : Covers n (n+85) := by
  exact upper_band (d:=16) (j:=139) (S:=195) (K:=637)
    (U:=832) (V:=832) (L:=13) (R:=13) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 170044 832; exact Discrepancy.tight_price (i:=221) (R:=290) (B:=585) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 170058 637; exact Discrepancy.tight_price (i:=221) (R:=290) (B:=585) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth5 (H:=64) (L:=8) (by decide) stage8)

theorem part170001 (a : 170001 ≤ n) (h : n ≤ 250000) : Covers n (n+86) := by
  exact upper_band (d:=17) (j:=143) (S:=48) (K:=784)
    (U:=832) (V:=832) (L:=13) (R:=13) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 250045 832; exact Discrepancy.tight_price (i:=227) (R:=352) (B:=709) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 250059 784; exact Discrepancy.tight_price (i:=227) (R:=352) (B:=709) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth5 (H:=64) (L:=8) (by decide) stage8)

theorem part250001 (a : 250001 ≤ n) (h : n ≤ 345000) : Covers n (n+88) := by
  exact upper_band (d:=17) (j:=147) (S:=70) (K:=763)
    (U:=1600) (V:=832) (L:=14) (R:=13) (δ:=2) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 345045 1600; exact Discrepancy.tight_price (i:=233) (R:=414) (B:=832) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth6 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 345060 763; exact priced_round (i:=155) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth5 (H:=64) (L:=8) (by decide) stage8)

theorem part345001 (a : 345001 ≤ n) (h : n ≤ 550000) : Covers n (n+89) := by
  exact upper_band (d:=17) (j:=153) (S:=402) (K:=1198)
    (U:=1600) (V:=1600) (L:=14) (R:=14) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 550045 1600; exact Discrepancy.tight_price (i:=241) (R:=523) (B:=1050) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth6 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 550060 1198; exact Discrepancy.tight_price (i:=241) (R:=523) (B:=1050) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth6 (H:=64) (L:=8) (by decide) stage8)

theorem part550001 (a : 550001 ≤ n) (h : n ≤ 880000) : Covers n (n+89) := by
  exact upper_band (d:=17) (j:=158) (S:=60) (K:=1540)
    (U:=1600) (V:=1600) (L:=14) (R:=14) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 880045 1600; exact Discrepancy.tight_price (i:=249) (R:=662) (B:=1328) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth6 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 880060 1540; exact Discrepancy.tight_price (i:=249) (R:=662) (B:=1328) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth6 (H:=64) (L:=8) (by decide) stage8)

theorem part880001 (a : 880001 ≤ n) (h : n ≤ 1200000) : Covers n (n+92) := by
  exact upper_band (d:=18) (j:=162) (S:=115) (K:=1486)
    (U:=3072) (V:=1600) (L:=15) (R:=14) (δ:=2) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 1200046 3072; exact Discrepancy.tight_price (i:=254) (R:=773) (B:=1551) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 1200062 1486; exact priced_round (i:=170) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth6 (H:=64) (L:=8) (by decide) stage8)

theorem part1200001 (a : 1200001 ≤ n) (h : n ≤ 2500000) : Covers n (n+93) := by
  exact upper_band (d:=18) (j:=170) (S:=383) (K:=2689)
    (U:=3072) (V:=3072) (L:=15) (R:=15) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 2500046 3072; exact Discrepancy.tight_price (i:=267) (R:=1117) (B:=2238) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 2500062 2689; exact Discrepancy.tight_price (i:=267) (R:=1117) (B:=2238) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth7 (H:=64) (L:=8) (by decide) stage8)

theorem part2500001 (a : 2500001 ≤ n) (h : n ≤ 5000000) : Covers n (n+96) := by
  exact upper_band (d:=18) (j:=178) (S:=2129) (K:=3887)
    (U:=6016) (V:=6016) (L:=16) (R:=16) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 5000046 6016; exact Discrepancy.tight_price (i:=279) (R:=1580) (B:=3164) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 5000063 3887; exact Discrepancy.tight_price (i:=279) (R:=1580) (B:=3164) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=64) (L:=8) (by decide) stage8)

theorem part5000001 (a : 5000001 ≤ n) (h : n ≤ 10000000) : Covers n (n+97) := by
  exact upper_band (d:=19) (j:=186) (S:=402) (K:=5614)
    (U:=6016) (V:=6016) (L:=16) (R:=16) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 10000047 6016; exact Discrepancy.tight_price (i:=291) (R:=2235) (B:=4474) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 10000064 5614; exact Discrepancy.tight_price (i:=291) (R:=2235) (B:=4474) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=64) (L:=8) (by decide) stage8)

theorem part10000001 (a : 10000001 ≤ n) (h : n ≤ 100000000) : Covers n (n+107) := by
  exact upper_band (d:=20) (j:=213) (S:=5133) (K:=18931)
    (U:=24064) (V:=24064) (L:=19) (R:=19) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 100000048 24064; exact Discrepancy.tight_price (i:=331) (R:=7070) (B:=14144) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8))
    (Close.plain (by change Discrepancy.Tight 100000068 18931; exact Discrepancy.tight_price (i:=331) (R:=7070) (B:=14144) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8))

theorem part100000001 (a : 100000001 ≤ n) (h : n ≤ 1000000000) : Covers n (n+114) := by
  exact upper_band (d:=21) (j:=239) (S:=14838) (K:=63370)
    (U:=78208) (V:=78208) (L:=21) (R:=21) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 1000000049 78208; exact Discrepancy.tight_price (i:=371) (R:=22359) (B:=44723) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=832) (L:=13) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8))
    (Close.plain (by change Discrepancy.Tight 1000000071 63370; exact Discrepancy.tight_price (i:=371) (R:=22359) (B:=44723) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=832) (L:=13) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8))

theorem part1000000001 (a : 1000000001 ≤ n) (h : n ≤ 10000000000) : Covers n (n+121) := by
  exact upper_band (d:=22) (j:=266) (S:=77870) (K:=210898)
    (U:=288768) (V:=288768) (L:=23) (R:=23) (δ:=1) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 10000000050 288768; exact Discrepancy.tight_price (i:=411) (R:=70709) (B:=141423) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=3072) (L:=15) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8))
    (Close.plain (by change Discrepancy.Tight 10000000074 210898; exact Discrepancy.tight_price (i:=411) (R:=70709) (B:=141423) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=3072) (L:=15) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8))

theorem part10000000001 (a : 10000000001 ≤ n) (h : n ≤ 1000000000000) : Covers n (n+138) := by
  exact upper_band (d:=25) (j:=319) (S:=380379) (K:=1881638)
    (U:=3958528) (V:=2262016) (L:=28) (R:=27) (δ:=2) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 1000000000053 3958528; exact Discrepancy.tight_price (i:=490) (R:=707105) (B:=1414215) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=42112) (L:=20) (by decide) (growth8 (H:=448) (L:=12) (by decide) (growth4 (H:=64) (L:=8) (by decide) stage8)))
    (Close.share (by change Modest 1000000000082 1881638; exact priced_round (i:=327) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=24064) (L:=19) (by decide) (growth8 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8)))

theorem part1000000000001 (a : 1000000000001 ≤ n) (h : n ≤ 1000000000000000) : Covers n (n+158) := by
  exact upper_band (d:=27) (j:=399) (S:=11708753) (K:=66366144)
    (U:=108576768) (V:=78074896) (L:=34) (R:=33) (δ:=2) (by omega) h (by decide)
    (by norm_num [high8,highlog]) (credit14 (by omega) (by decide))
    (by change Discrepancy.Tight 1000000000000055 108576768; exact Discrepancy.tight_price (i:=610) (R:=22360678) (B:=44721361) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=1155072) (L:=26) (by decide) (growth8 (H:=12288) (L:=18) (by decide) (growth7 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8))))
    (Close.share (by change Modest 1000000000000090 66366144; exact priced_round (i:=407) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=830584) (L:=25) (by decide) (growth8 (H:=8836) (L:=17) (by decide) (growth8 (H:=94) (L:=9) (by decide) (growth8 (H:=1) (L:=1) (by decide) codec_one))))


theorem high_shift (a : 65536 ≤ n) : Covers n (n+added 7.304 n) := by
  by_cases u : n ≤ 80000
  · exact fit_log (lo:=65536) (i:=128) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part65536 (by omega) u)
  by_cases u : n ≤ 88000
  · exact fit_log (lo:=80001) (i:=130) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part80001 (by omega) u)
  by_cases u : n ≤ 120000
  · exact fit_log (lo:=88001) (i:=131) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part88001 (by omega) u)
  by_cases u : n ≤ 170000
  · exact fit_log (lo:=120001) (i:=135) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part120001 (by omega) u)
  by_cases u : n ≤ 250000
  · exact fit_log (lo:=170001) (i:=139) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part170001 (by omega) u)
  by_cases u : n ≤ 345000
  · exact fit_log (lo:=250001) (i:=143) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part250001 (by omega) u)
  by_cases u : n ≤ 550000
  · exact fit_log (lo:=345001) (i:=147) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part345001 (by omega) u)
  by_cases u : n ≤ 880000
  · exact fit_log (lo:=550001) (i:=153) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part550001 (by omega) u)
  by_cases u : n ≤ 1200000
  · exact fit_log (lo:=880001) (i:=158) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part880001 (by omega) u)
  exact large_shift (by omega)

end
end BD.Optim.Drive
