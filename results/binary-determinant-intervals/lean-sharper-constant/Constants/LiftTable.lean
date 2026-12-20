import Constants.LiftCap

/-! Generated from the integer tests in scripts/lifttable.py. -/
namespace BD.Optim.Lift
open Real Presentation.DetRange Amplify Fast Discrepancy Flex
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
variable {n : ℕ}

theorem part65536 (a : 65536 ≤ n) (h : n ≤ 87300) : Covers n (n+95) := by
  exact upper_band (d:=16) (j:=131) (k:=139) (S:=3) (K:=445)
    (U:=448) (V:=448) (L:=12) (R:=12) (δ:=1) grant6 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 87357 448; exact Discrepancy.tight_price (i:=209) (R:=208) (B:=419) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth4 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 87370 445; exact Discrepancy.tight_price (i:=209) (R:=208) (B:=420) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth4 (H:=64) (L:=8) (by decide) stage8)

theorem part87301 (a : 87301 ≤ n) (h : n ≤ 88000) : Covers n (n+96) := by
  exact upper_band (d:=16) (j:=131) (k:=139) (S:=83) (K:=366)
    (U:=448) (V:=448) (L:=12) (R:=12) (δ:=2) grant6 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 88057 448; exact Discrepancy.tight_price (i:=209) (R:=208) (B:=421) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth4 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 88070 366; exact priced_round (i:=139) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth4 (H:=64) (L:=8) (by decide) stage8)

theorem part88001 (a : 88001 ≤ n) (h : n ≤ 99680) : Covers n (n+97) := by
  exact upper_band (d:=16) (j:=133) (k:=141) (S:=58) (K:=391)
    (U:=832) (V:=448) (L:=13) (R:=12) (δ:=2) grant6 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 99737 832; exact Discrepancy.tight_price (i:=211) (R:=222) (B:=448) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 99751 391; exact priced_round (i:=141) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth4 (H:=64) (L:=8) (by decide) stage8)

theorem part99681 (a : 99681 ≤ n) (h : n ≤ 120000) : Covers n (n+96) := by
  exact upper_band (d:=16) (j:=135) (k:=143) (S:=17) (K:=432)
    (U:=832) (V:=448) (L:=13) (R:=12) (δ:=2) grant5 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 120056 832; exact Discrepancy.tight_price (i:=215) (R:=244) (B:=492) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 120070 432; exact priced_round (i:=143) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth4 (H:=64) (L:=8) (by decide) stage8)

theorem part120001 (a : 120001 ≤ n) (h : n ≤ 192000) : Covers n (n+97) := by
  exact upper_band (d:=16) (j:=140) (k:=148) (S:=151) (K:=681)
    (U:=832) (V:=832) (L:=13) (R:=13) (δ:=1) grant5 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 192056 832; exact Discrepancy.tight_price (i:=223) (R:=308) (B:=621) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 192070 681; exact Discrepancy.tight_price (i:=223) (R:=308) (B:=621) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth5 (H:=64) (L:=8) (by decide) stage8)

theorem part192001 (a : 192001 ≤ n) (h : n ≤ 199742) : Covers n (n+98) := by
  exact upper_band (d:=17) (j:=141) (k:=149) (S:=137) (K:=695)
    (U:=832) (V:=832) (L:=13) (R:=13) (δ:=1) grant5 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 199799 832; exact Discrepancy.tight_price (i:=223) (R:=315) (B:=634) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 199813 695; exact Discrepancy.tight_price (i:=223) (R:=315) (B:=634) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth5 (H:=64) (L:=8) (by decide) stage8)

theorem part199743 (a : 199743 ≤ n) (h : n ≤ 270000) : Covers n (n+97) := by
  exact upper_band (d:=17) (j:=144) (k:=152) (S:=14) (K:=818)
    (U:=832) (V:=832) (L:=13) (R:=13) (δ:=1) grant4 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 270056 832; exact Discrepancy.tight_price (i:=229) (R:=366) (B:=736) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 270070 818; exact Discrepancy.tight_price (i:=229) (R:=366) (B:=736) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth5 (H:=64) (L:=8) (by decide) stage8)

theorem part270001 (a : 270001 ≤ n) (h : n ≤ 300000) : Covers n (n+99) := by
  exact upper_band (d:=17) (j:=146) (k:=154) (S:=125) (K:=708)
    (U:=1600) (V:=832) (L:=14) (R:=13) (δ:=2) grant4 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 300056 1600; exact Discrepancy.tight_price (i:=230) (R:=386) (B:=776) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth6 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 300071 708; exact priced_round (i:=154) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth5 (H:=64) (L:=8) (by decide) stage8)

theorem part300001 (a : 300001 ≤ n) (h : n ≤ 366062) : Covers n (n+99) := by
  exact upper_band (d:=17) (j:=148) (k:=156) (S:=46) (K:=787)
    (U:=1600) (V:=832) (L:=14) (R:=13) (δ:=2) grant4 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 366118 1600; exact Discrepancy.tight_price (i:=234) (R:=426) (B:=857) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth6 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 366133 787; exact priced_round (i:=156) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth5 (H:=64) (L:=8) (by decide) stage8)

theorem part366063 (a : 366063 ≤ n) (h : n ≤ 600000) : Covers n (n+99) := by
  exact upper_band (d:=17) (j:=154) (k:=162) (S:=345) (K:=1255)
    (U:=1600) (V:=1600) (L:=14) (R:=14) (δ:=1) grant3 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 600055 1600; exact Discrepancy.tight_price (i:=242) (R:=546) (B:=1097) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth6 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 600070 1255; exact Discrepancy.tight_price (i:=242) (R:=546) (B:=1097) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth6 (H:=64) (L:=8) (by decide) stage8)

theorem part600001 (a : 600001 ≤ n) (h : n ≤ 962602) : Covers n (n+102) := by
  exact upper_band (d:=18) (j:=159) (k:=167) (S:=280) (K:=1321)
    (U:=3072) (V:=1600) (L:=15) (R:=14) (δ:=2) grant3 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 962658 3072; exact Discrepancy.tight_price (i:=251) (R:=692) (B:=1389) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 962674 1321; exact priced_round (i:=167) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth6 (H:=64) (L:=8) (by decide) stage8)

theorem part962603 (a : 962603 ≤ n) (h : n ≤ 1100000) : Covers n (n+101) := by
  exact upper_band (d:=18) (j:=161) (k:=169) (S:=183) (K:=1418)
    (U:=3072) (V:=1600) (L:=15) (R:=14) (δ:=2) grant2 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 1100055 3072; exact Discrepancy.tight_price (i:=253) (R:=740) (B:=1485) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8)
    (Close.share (by change Modest 1100071 1418; exact priced_round (i:=169) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth6 (H:=64) (L:=8) (by decide) stage8)

theorem part1100001 (a : 1100001 ≤ n) (h : n ≤ 1795599) : Covers n (n+102) := by
  exact upper_band (d:=18) (j:=166) (k:=174) (S:=817) (K:=2255)
    (U:=3072) (V:=3072) (L:=15) (R:=15) (δ:=1) grant2 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 1795654 3072; exact Discrepancy.tight_price (i:=261) (R:=946) (B:=1897) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 1795670 2255; exact Discrepancy.tight_price (i:=261) (R:=946) (B:=1897) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth7 (H:=64) (L:=8) (by decide) stage8)

theorem part1795600 (a : 1795600 ≤ n) (h : n ≤ 2500000) : Covers n (n+101) := by
  exact upper_band (d:=18) (j:=170) (k:=178) (S:=383) (K:=2689)
    (U:=3072) (V:=3072) (L:=15) (R:=15) (δ:=1) grant1 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 2500054 3072; exact Discrepancy.tight_price (i:=267) (R:=1117) (B:=2238) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 2500070 2689; exact Discrepancy.tight_price (i:=267) (R:=1117) (B:=2238) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth7 (H:=64) (L:=8) (by decide) stage8)

theorem part2500001 (a : 2500001 ≤ n) (h : n ≤ 5118871) : Covers n (n+105) := by
  exact upper_band (d:=19) (j:=178) (k:=186) (S:=2079) (K:=3937)
    (U:=6016) (V:=6016) (L:=16) (R:=16) (δ:=1) grant1 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 5118926 6016; exact Discrepancy.tight_price (i:=279) (R:=1598) (B:=3201) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 5118943 3937; exact Discrepancy.tight_price (i:=279) (R:=1598) (B:=3201) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=64) (L:=8) (by decide) stage8)

theorem part5118872 (a : 5118872 ≤ n) (h : n ≤ 10000000) : Covers n (n+104) := by
  exact upper_band (d:=19) (j:=186) (k:=194) (S:=402) (K:=5614)
    (U:=6016) (V:=6016) (L:=16) (R:=16) (δ:=1) grant0 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 10000054 6016; exact Discrepancy.tight_price (i:=291) (R:=2235) (B:=4474) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=64) (L:=8) (by decide) stage8)
    (Close.plain (by change Discrepancy.Tight 10000071 5614; exact Discrepancy.tight_price (i:=291) (R:=2235) (B:=4474) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=64) (L:=8) (by decide) stage8)

theorem part10000001 (a : 10000001 ≤ n) (h : n ≤ 100000000) : Covers n (n+114) := by
  exact upper_band (d:=20) (j:=213) (k:=221) (S:=5133) (K:=18931)
    (U:=24064) (V:=24064) (L:=19) (R:=19) (δ:=1) grant0 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 100000055 24064; exact Discrepancy.tight_price (i:=331) (R:=7070) (B:=14144) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8))
    (Close.plain (by change Discrepancy.Tight 100000075 18931; exact Discrepancy.tight_price (i:=331) (R:=7070) (B:=14144) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8))

theorem part100000001 (a : 100000001 ≤ n) (h : n ≤ 1000000000) : Covers n (n+121) := by
  exact upper_band (d:=21) (j:=239) (k:=247) (S:=14838) (K:=63370)
    (U:=78208) (V:=78208) (L:=21) (R:=21) (δ:=1) grant0 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 1000000056 78208; exact Discrepancy.tight_price (i:=371) (R:=22359) (B:=44723) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=832) (L:=13) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8))
    (Close.plain (by change Discrepancy.Tight 1000000078 63370; exact Discrepancy.tight_price (i:=371) (R:=22359) (B:=44723) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=832) (L:=13) (by decide) (growth5 (H:=64) (L:=8) (by decide) stage8))

theorem part1000000001 (a : 1000000001 ≤ n) (h : n ≤ 10000000000) : Covers n (n+128) := by
  exact upper_band (d:=22) (j:=266) (k:=274) (S:=77870) (K:=210898)
    (U:=288768) (V:=288768) (L:=23) (R:=23) (δ:=1) grant0 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 10000000057 288768; exact Discrepancy.tight_price (i:=411) (R:=70709) (B:=141423) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=3072) (L:=15) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8))
    (Close.plain (by change Discrepancy.Tight 10000000081 210898; exact Discrepancy.tight_price (i:=411) (R:=70709) (B:=141423) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=3072) (L:=15) (by decide) (growth7 (H:=64) (L:=8) (by decide) stage8))

theorem part10000000001 (a : 10000000001 ≤ n) (h : n ≤ 1000000000000) : Covers n (n+145) := by
  exact upper_band (d:=25) (j:=319) (k:=327) (S:=380379) (K:=1881638)
    (U:=3958528) (V:=2262016) (L:=28) (R:=27) (δ:=2) grant0 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 1000000000060 3958528; exact Discrepancy.tight_price (i:=490) (R:=707105) (B:=1414215) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=42112) (L:=20) (by decide) (growth8 (H:=448) (L:=12) (by decide) (growth4 (H:=64) (L:=8) (by decide) stage8)))
    (Close.share (by change Modest 1000000000089 1881638; exact priced_round (i:=327) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=24064) (L:=19) (by decide) (growth8 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8)))

theorem part1000000000001 (a : 1000000000001 ≤ n) (h : n ≤ 1000000000000000) : Covers n (n+165) := by
  exact upper_band (d:=27) (j:=399) (k:=407) (S:=11708753) (K:=66366144)
    (U:=108576768) (V:=78074896) (L:=34) (R:=33) (δ:=2) grant0 (by omega) h (by decide)
    (by norm_num [high8,highlog]) (by norm_num [high8,highlog])
    (by change Discrepancy.Tight 1000000000000062 108576768; exact Discrepancy.tight_price (i:=610) (R:=22360678) (B:=44721361) (by decide) (by unfold Discrepancy.Density;decide) (by norm_num [high8,highlog])) (by decide) (growth8 (H:=1155072) (L:=26) (by decide) (growth8 (H:=12288) (L:=18) (by decide) (growth7 (H:=256) (L:=11) (by decide) (growth3 (H:=64) (L:=8) (by decide) stage8))))
    (Close.share (by change Modest 1000000000000097 66366144; exact priced_round (i:=407) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide)) (growth8 (H:=830584) (L:=25) (by decide) (growth8 (H:=8836) (L:=17) (by decide) (growth8 (H:=94) (L:=9) (by decide) (growth8 (H:=1) (L:=1) (by decide) codec_one))))


theorem large_shift (a : 300001 ≤ n) : Covers n (n+added 8.48 n) := by
  have hn : 65536 ≤ n := by omega
  have l : 12.59 ≤ log (n:ℝ) := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ)<300001)
      (by exact_mod_cast a : (300001:ℝ) ≤ n))
    apply le_trans _ (low8_ok 146 (by decide : 0 < 300001))
    norm_num [low8,lowlog]
  have ug : (grant n:ℝ) ≤ 4 := by unfold grant; split_ifs <;> norm_num <;> omega
  apply (effective hn).pad
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_add]
  have b : 8.48*log (n:ℝ) ≤ added 8.48 n := Nat.le_ceil _
  linarith only [ug,effective_order hn,root_bound (base_log hn),l,nested (base_log hn),b]

theorem high_shift (a : 65536 ≤ n) : Covers n (n+added 8.48 n) := by
  by_cases u : n ≤ 87300
  · exact fit_log (lo:=65536) (i:=128) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part65536 (by omega) u)
  by_cases u : n ≤ 88000
  · exact fit_log (lo:=87301) (i:=131) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part87301 (by omega) u)
  by_cases u : n ≤ 99680
  · exact fit_log (lo:=88001) (i:=131) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part88001 (by omega) u)
  by_cases u : n ≤ 120000
  · exact fit_log (lo:=99681) (i:=133) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part99681 (by omega) u)
  by_cases u : n ≤ 192000
  · exact fit_log (lo:=120001) (i:=135) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part120001 (by omega) u)
  by_cases u : n ≤ 199742
  · exact fit_log (lo:=192001) (i:=140) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part192001 (by omega) u)
  by_cases u : n ≤ 270000
  · exact fit_log (lo:=199743) (i:=141) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part199743 (by omega) u)
  by_cases u : n ≤ 300000
  · exact fit_log (lo:=270001) (i:=144) (by norm_num) (by decide) (by omega)
      (by norm_num [low8,lowlog]) (part270001 (by omega) u)
  exact large_shift (by omega)

end
end BD.Optim.Lift
