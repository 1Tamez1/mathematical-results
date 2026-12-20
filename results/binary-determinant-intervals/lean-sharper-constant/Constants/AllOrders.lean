import Constants.Certify

/-! Generated from scripts/certify.py. Every inequality is checked in Lean. -/
namespace BD.Optim.Flex
open Real Presentation.DetRange
open scoped Classical
noncomputable section

set_option maxHeartbeats 600000
variable {n : ℕ}

theorem radix7 : Covers 7 20 := by
  apply short_radices (k:=1) [2]
  · intro q h
    simp at h
    rcases h with rfl
    · exact ⟨⟨1,0,by decide⟩,by decide⟩
  · decide +kernel
  · decide +kernel

theorem radix48 : Covers 48 72 := by
  apply short_radices (k:=3) [8]
  · intro q h
    simp at h
    rcases h with rfl
    · exact ⟨⟨3,0,by decide⟩,by decide⟩
  · decide +kernel
  · decide +kernel

theorem radix112 : Covers 112 169 := by
  apply short_radices (k:=4) [4, 16]
  · intro q h
    simp at h
    rcases h with rfl|rfl
    · exact ⟨⟨2,0,by decide⟩,by decide⟩
    · exact ⟨⟨4,0,by decide⟩,by decide⟩
  · decide +kernel
  · decide +kernel

theorem radix217 : Covers 217 268 := by
  apply short_radices (k:=5) [32]
  · intro q h
    simp at h
    rcases h with rfl
    · exact ⟨⟨5,0,by decide⟩,by decide⟩
  · decide +kernel
  · decide +kernel

theorem radix283 : Covers 283 395 := by
  apply short_radices (k:=5) [16, 32]
  · intro q h
    simp at h
    rcases h with rfl|rfl
    · exact ⟨⟨4,0,by decide⟩,by decide⟩
    · exact ⟨⟨5,0,by decide⟩,by decide⟩
  · decide +kernel
  · decide +kernel

theorem radix354 : Covers 354 461 := by
  apply short_radices (k:=6) [8, 48]
  · intro q h
    simp at h
    rcases h with rfl|rfl
    · exact ⟨⟨3,0,by decide⟩,by decide⟩
    · exact ⟨⟨4,0,by decide⟩,by decide⟩
  · decide +kernel
  · decide +kernel

theorem radix448 : Covers 448 541 := by
  apply short_radices (k:=6) [2, 64]
  · intro q h
    simp at h
    rcases h with rfl|rfl
    · exact ⟨⟨1,0,by decide⟩,by decide⟩
    · exact ⟨⟨6,0,by decide⟩,by decide⟩
  · decide +kernel
  · decide +kernel

theorem band449 (a : 449 ≤ n) (b : n ≤ 606) : Covers n (n + 202) := by
  have test : BandOK 449 606 46 38 9 5 9 4 37 0.15 2.42 5.84 := by
    norm_num [BandOK,meanCost,lowlog,highlog]
  have red : Reduces 735 38 1 83 37 := by
    have h2 := tier (e:=0) (r:=1) (L:=9) (by decide : 1 ≤ 45)
      (by unfold Allowed; decide +kernel : Allowed 735 45 2 74)
      (Or.inr (odd_codec (d:=4) (by decide) (by decide))) (by decide) 1
    have h3 := tier (e:=1) (r:=2) (L:=5) (by decide : 1 ≤ 9)
      (by unfold Allowed; decide +kernel : Allowed 735 9 3 74)
      (Or.inr (odd_codec (d:=2) (by decide) (by decide))) (by decide) 1
    have h4 := tier (e:=2) (r:=3) (L:=3) (by decide : 1 ≤ 5)
      (by unfold Allowed; decide +kernel : Allowed 735 5 4 74)
      (Or.inr (odd_codec (d:=1) (by decide) (by decide))) (by decide) 2
    have h6 := tier (e:=4) (r:=5) (L:=1) (by decide : 1 ≤ 3)
      (by unfold Allowed; decide +kernel : Allowed 735 3 6 74)
      (Or.inr (odd_codec (d:=0) (by decide) (by decide))) (by decide) 3
    have h9 := binary_tier (n:=735) (e:=7) (by decide) 30
    exact (h9.comp (h6.comp (h4.comp (h3.comp h2))))
  exact band_coverage test (cost:=83) red (T:=45) (L:=9) (H:=3685) (R:=20) (Q:=15)
    (by decide) (by unfold Allowed; decide +kernel : Allowed 735 45 2 99)
    (odd_codec (d:=4) (by decide) (by decide)) (fib_codec (n:=19) (by decide))
    (by decide) (by decide) (by decide) (by decide) a b

theorem band607 (a : 607 ≤ n) (b : n ≤ 749) : Covers n (n + 212) := by
  have test : BandOK 607 749 45 40 10 5 9 4 39 0.15 2.42 6.02 := by
    norm_num [BandOK,meanCost,lowlog,highlog]
  have red : Reduces 887 40 1 93 39 := by
    have h2 := tier (e:=0) (r:=1) (L:=9) (by decide : 1 ≤ 45)
      (by unfold Allowed; decide +kernel : Allowed 887 45 2 74)
      (Or.inr (odd_codec (d:=4) (by decide) (by decide))) (by decide) 1
    have h3 := tier (e:=1) (r:=2) (L:=6) (by decide : 1 ≤ 11)
      (by unfold Allowed; decide +kernel : Allowed 887 11 3 74)
      (Or.inr (fib_codec (n:=5) (by decide))) (by decide) 1
    have h4 := tier (e:=2) (r:=3) (L:=5) (by decide : 1 ≤ 9)
      (by unfold Allowed; decide +kernel : Allowed 887 9 4 74)
      (Or.inr (odd_codec (d:=2) (by decide) (by decide))) (by decide) 1
    have h5 := tier (e:=3) (r:=4) (L:=3) (by decide : 1 ≤ 5)
      (by unfold Allowed; decide +kernel : Allowed 887 5 5 74)
      (Or.inr (odd_codec (d:=1) (by decide) (by decide))) (by decide) 1
    have h6 := tier (e:=4) (r:=5) (L:=1) (by decide : 1 ≤ 3)
      (by unfold Allowed; decide +kernel : Allowed 887 3 6 74)
      (Or.inr (odd_codec (d:=0) (by decide) (by decide))) (by decide) 4
    have h10 := binary_tier (n:=887) (e:=8) (by decide) 31
    exact (h10.comp (h6.comp (h5.comp (h4.comp (h3.comp h2)))))
  exact band_coverage test (cost:=93) red (T:=45) (L:=9) (H:=4445) (R:=21) (Q:=15)
    (by decide) (by unfold Allowed; decide +kernel : Allowed 887 45 2 99)
    (odd_codec (d:=4) (by decide) (by decide)) (fib_codec (n:=20) (by decide))
    (by decide) (by decide) (by decide) (by decide) a b

theorem band750 (a : 750 ≤ n) (b : n ≤ 838) : Covers n (n + 216) := by
  have test : BandOK 750 838 46 39 10 5 10 5 38 0.16 2.46 6.4 := by
    norm_num [BandOK,meanCost,lowlog,highlog]
  have red : Reduces 980 39 1 96 38 := by
    have h2 := tier (e:=0) (r:=1) (L:=9) (by decide : 1 ≤ 45)
      (by unfold Allowed; decide +kernel : Allowed 980 45 2 74)
      (Or.inr (odd_codec (d:=4) (by decide) (by decide))) (by decide) 1
    have h3 := tier (e:=1) (r:=2) (L:=6) (by decide : 1 ≤ 11)
      (by unfold Allowed; decide +kernel : Allowed 980 11 3 74)
      (Or.inr (fib_codec (n:=5) (by decide))) (by decide) 1
    have h4 := tier (e:=2) (r:=3) (L:=5) (by decide : 1 ≤ 9)
      (by unfold Allowed; decide +kernel : Allowed 980 9 4 74)
      (Or.inr (odd_codec (d:=2) (by decide) (by decide))) (by decide) 1
    have h5 := tier (e:=3) (r:=4) (L:=3) (by decide : 1 ≤ 5)
      (by unfold Allowed; decide +kernel : Allowed 980 5 5 74)
      (Or.inr (odd_codec (d:=1) (by decide) (by decide))) (by decide) 2
    have h7 := tier (e:=5) (r:=6) (L:=1) (by decide : 1 ≤ 3)
      (by unfold Allowed; decide +kernel : Allowed 980 3 7 74)
      (Or.inr (odd_codec (d:=0) (by decide) (by decide))) (by decide) 3
    have h10 := binary_tier (n:=980) (e:=8) (by decide) 30
    exact (h10.comp (h7.comp (h5.comp (h4.comp (h3.comp h2)))))
  exact band_coverage test (cost:=96) red (T:=45) (L:=9) (H:=4910) (R:=21) (Q:=15)
    (by decide) (by unfold Allowed; decide +kernel : Allowed 980 45 2 99)
    (odd_codec (d:=4) (by decide) (by decide)) (fib_codec (n:=20) (by decide))
    (by decide) (by decide) (by decide) (by decide) a b

theorem band839 (a : 839 ≤ n) (b : n ≤ 1055) : Covers n (n + 223) := by
  have test : BandOK 839 1055 46 42 10 5 10 5 41 0.15 2.42 6.4 := by
    norm_num [BandOK,meanCost,lowlog,highlog]
  have red : Reduces 1202 42 1 101 41 := by
    have h2 := tier (e:=0) (r:=1) (L:=10) (by decide : 1 ≤ 69)
      (by unfold Allowed; decide +kernel : Allowed 1202 69 2 74)
      (Or.inr (fib_codec (n:=9) (by decide))) (by decide) 1
    have h3 := tier (e:=1) (r:=2) (L:=6) (by decide : 1 ≤ 11)
      (by unfold Allowed; decide +kernel : Allowed 1202 11 3 74)
      (Or.inr (fib_codec (n:=5) (by decide))) (by decide) 1
    have h4 := tier (e:=2) (r:=3) (L:=5) (by decide : 1 ≤ 9)
      (by unfold Allowed; decide +kernel : Allowed 1202 9 4 74)
      (Or.inr (odd_codec (d:=2) (by decide) (by decide))) (by decide) 1
    have h5 := tier (e:=3) (r:=4) (L:=3) (by decide : 1 ≤ 5)
      (by unfold Allowed; decide +kernel : Allowed 1202 5 5 74)
      (Or.inr (odd_codec (d:=1) (by decide) (by decide))) (by decide) 2
    have h7 := tier (e:=5) (r:=6) (L:=1) (by decide : 1 ≤ 3)
      (by unfold Allowed; decide +kernel : Allowed 1202 3 7 74)
      (Or.inr (odd_codec (d:=0) (by decide) (by decide))) (by decide) 3
    have h10 := binary_tier (n:=1202) (e:=8) (by decide) 33
    exact (h10.comp (h7.comp (h5.comp (h4.comp (h3.comp h2)))))
  exact band_coverage test (cost:=101) red (T:=45) (L:=9) (H:=6020) (R:=21) (Q:=16)
    (by decide) (by unfold Allowed; decide +kernel : Allowed 1202 45 2 99)
    (odd_codec (d:=4) (by decide) (by decide)) (fib_codec (n:=20) (by decide))
    (by decide) (by decide) (by decide) (by decide) a b

theorem band1056 (a : 1056 ≤ n) (b : n ≤ 1362) : Covers n (n + 230) := by
  have test : BandOK 1056 1362 47 45 10 6 10 5 44 0.15 2.42 6.57 := by
    norm_num [BandOK,meanCost,lowlog,highlog]
  have red : Reduces 1515 45 1 106 44 := by
    have h2 := tier (e:=0) (r:=1) (L:=10) (by decide : 1 ≤ 69)
      (by unfold Allowed; decide +kernel : Allowed 1515 69 2 74)
      (Or.inr (fib_codec (n:=9) (by decide))) (by decide) 1
    have h3 := tier (e:=1) (r:=2) (L:=7) (by decide : 1 ≤ 19)
      (by unfold Allowed; decide +kernel : Allowed 1515 19 3 74)
      (Or.inr (odd_codec (d:=3) (by decide) (by decide))) (by decide) 1
    have h4 := tier (e:=2) (r:=3) (L:=5) (by decide : 1 ≤ 9)
      (by unfold Allowed; decide +kernel : Allowed 1515 9 4 74)
      (Or.inr (odd_codec (d:=2) (by decide) (by decide))) (by decide) 1
    have h5 := tier (e:=3) (r:=4) (L:=3) (by decide : 1 ≤ 5)
      (by unfold Allowed; decide +kernel : Allowed 1515 5 5 74)
      (Or.inr (odd_codec (d:=1) (by decide) (by decide))) (by decide) 2
    have h7 := tier (e:=5) (r:=6) (L:=1) (by decide : 1 ≤ 3)
      (by unfold Allowed; decide +kernel : Allowed 1515 3 7 74)
      (Or.inr (odd_codec (d:=0) (by decide) (by decide))) (by decide) 3
    have h10 := binary_tier (n:=1515) (e:=8) (by decide) 36
    exact (h10.comp (h7.comp (h5.comp (h4.comp (h3.comp h2)))))
  exact band_coverage test (cost:=106) red (T:=45) (L:=9) (H:=7585) (R:=22) (Q:=16)
    (by decide) (by unfold Allowed; decide +kernel : Allowed 1515 45 2 99)
    (odd_codec (d:=4) (by decide) (by decide)) (fib_codec (n:=21) (by decide))
    (by decide) (by decide) (by decide) (by decide) a b

theorem band1363 (a : 1363 ≤ n) (b : n ≤ 1858) : Covers n (n + 239) := by
  have test : BandOK 1363 1858 49 46 11 6 10 5 45 0.15 2.42 7.05 := by
    norm_num [BandOK,meanCost,lowlog,highlog]
  have red : Reduces 2016 46 1 109 45 := by
    have h2 := tier (e:=0) (r:=1) (L:=10) (by decide : 1 ≤ 69)
      (by unfold Allowed; decide +kernel : Allowed 2016 69 2 74)
      (Or.inr (fib_codec (n:=9) (by decide))) (by decide) 1
    have h3 := tier (e:=1) (r:=2) (L:=7) (by decide : 1 ≤ 19)
      (by unfold Allowed; decide +kernel : Allowed 2016 19 3 74)
      (Or.inr (odd_codec (d:=3) (by decide) (by decide))) (by decide) 1
    have h4 := tier (e:=2) (r:=3) (L:=5) (by decide : 1 ≤ 9)
      (by unfold Allowed; decide +kernel : Allowed 2016 9 4 74)
      (Or.inr (odd_codec (d:=2) (by decide) (by decide))) (by decide) 1
    have h5 := tier (e:=3) (r:=4) (L:=3) (by decide : 1 ≤ 5)
      (by unfold Allowed; decide +kernel : Allowed 2016 5 5 74)
      (Or.inr (odd_codec (d:=1) (by decide) (by decide))) (by decide) 2
    have h7 := tier (e:=5) (r:=6) (L:=1) (by decide : 1 ≤ 3)
      (by unfold Allowed; decide +kernel : Allowed 2016 3 7 74)
      (Or.inr (odd_codec (d:=0) (by decide) (by decide))) (by decide) 4
    have h11 := binary_tier (n:=2016) (e:=9) (by decide) 36
    exact (h11.comp (h7.comp (h5.comp (h4.comp (h3.comp h2)))))
  exact band_coverage test (cost:=109) red (T:=69) (L:=10) (H:=10090) (R:=22) (Q:=17)
    (by decide) (by unfold Allowed; decide +kernel : Allowed 2016 69 2 99)
    (fib_codec (n:=9) (by decide)) (fib_codec (n:=21) (by decide))
    (by decide) (by decide) (by decide) (by decide) a b

theorem band1859 (a : 1859 ≤ n) (b : n ≤ 2816) : Covers n (n + 248) := by
  have test : BandOK 1859 2816 50 51 11 6 11 6 50 0.14 2.39 7.28 := by
    norm_num [BandOK,meanCost,lowlog,highlog]
  have red : Reduces 2982 51 1 116 50 := by
    have h2 := tier (e:=0) (r:=1) (L:=11) (by decide : 1 ≤ 113)
      (by unfold Allowed; decide +kernel : Allowed 2982 113 2 74)
      (Or.inr (odd_codec (d:=5) (by decide) (by decide))) (by decide) 1
    have h3 := tier (e:=1) (r:=2) (L:=7) (by decide : 1 ≤ 19)
      (by unfold Allowed; decide +kernel : Allowed 2982 19 3 74)
      (Or.inr (odd_codec (d:=3) (by decide) (by decide))) (by decide) 1
    have h4 := tier (e:=2) (r:=3) (L:=5) (by decide : 1 ≤ 9)
      (by unfold Allowed; decide +kernel : Allowed 2982 9 4 74)
      (Or.inr (odd_codec (d:=2) (by decide) (by decide))) (by decide) 1
    have h5 := tier (e:=3) (r:=4) (L:=3) (by decide : 1 ≤ 5)
      (by unfold Allowed; decide +kernel : Allowed 2982 5 5 74)
      (Or.inr (odd_codec (d:=1) (by decide) (by decide))) (by decide) 2
    have h7 := tier (e:=5) (r:=6) (L:=1) (by decide : 1 ≤ 3)
      (by unfold Allowed; decide +kernel : Allowed 2982 3 7 74)
      (Or.inr (odd_codec (d:=0) (by decide) (by decide))) (by decide) 4
    have h11 := binary_tier (n:=2982) (e:=9) (by decide) 41
    exact (h11.comp (h7.comp (h5.comp (h4.comp (h3.comp h2)))))
  exact band_coverage test (cost:=116) red (T:=69) (L:=10) (H:=14920) (R:=23) (Q:=17)
    (by decide) (by unfold Allowed; decide +kernel : Allowed 2982 69 2 99)
    (fib_codec (n:=9) (by decide)) (fib_codec (n:=22) (by decide))
    (by decide) (by decide) (by decide) (by decide) a b

theorem band2817 (a : 2817 ≤ n) (b : n ≤ 3905) : Covers n (n + 259) := by
  have test : BandOK 2817 3905 53 50 12 6 11 6 49 0.16 2.46 8.06 := by
    norm_num [BandOK,meanCost,lowlog,highlog]
  have red : Reduces 4079 50 1 121 49 := by
    have h2 := tier (e:=0) (r:=1) (L:=11) (by decide : 1 ≤ 113)
      (by unfold Allowed; decide +kernel : Allowed 4079 113 2 74)
      (Or.inr (odd_codec (d:=5) (by decide) (by decide))) (by decide) 1
    have h3 := tier (e:=1) (r:=2) (L:=7) (by decide : 1 ≤ 19)
      (by unfold Allowed; decide +kernel : Allowed 4079 19 3 74)
      (Or.inr (odd_codec (d:=3) (by decide) (by decide))) (by decide) 1
    have h4 := tier (e:=2) (r:=3) (L:=5) (by decide : 1 ≤ 9)
      (by unfold Allowed; decide +kernel : Allowed 4079 9 4 74)
      (Or.inr (odd_codec (d:=2) (by decide) (by decide))) (by decide) 1
    have h5 := tier (e:=3) (r:=4) (L:=3) (by decide : 1 ≤ 5)
      (by unfold Allowed; decide +kernel : Allowed 4079 5 5 74)
      (Or.inr (odd_codec (d:=1) (by decide) (by decide))) (by decide) 3
    have h8 := tier (e:=6) (r:=7) (L:=1) (by decide : 1 ≤ 3)
      (by unfold Allowed; decide +kernel : Allowed 4079 3 8 74)
      (Or.inr (odd_codec (d:=0) (by decide) (by decide))) (by decide) 4
    have h12 := binary_tier (n:=4079) (e:=10) (by decide) 39
    exact (h12.comp (h8.comp (h5.comp (h4.comp (h3.comp h2)))))
  exact band_coverage test (cost:=121) red (T:=69) (L:=10) (H:=20405) (R:=24) (Q:=18)
    (by decide) (by unfold Allowed; decide +kernel : Allowed 4079 69 2 99)
    (fib_codec (n:=9) (by decide)) (fib_codec (n:=23) (by decide))
    (by decide) (by decide) (by decide) (by decide) a b

theorem band3906 (a : 3906 ≤ n) (b : n ≤ 5878) : Covers n (n + 274) := by
  have test : BandOK 3906 5878 54 55 13 6 12 7 54 0.15 2.42 8.29 := by
    norm_num [BandOK,meanCost,lowlog,highlog]
  have red : Reduces 6062 55 1 130 54 := by
    have h2 := tier (e:=0) (r:=1) (L:=11) (by decide : 1 ≤ 113)
      (by unfold Allowed; decide +kernel : Allowed 6062 113 2 74)
      (Or.inr (odd_codec (d:=5) (by decide) (by decide))) (by decide) 1
    have h3 := tier (e:=1) (r:=2) (L:=7) (by decide : 1 ≤ 19)
      (by unfold Allowed; decide +kernel : Allowed 6062 19 3 74)
      (Or.inr (odd_codec (d:=3) (by decide) (by decide))) (by decide) 1
    have h4 := tier (e:=2) (r:=3) (L:=5) (by decide : 1 ≤ 9)
      (by unfold Allowed; decide +kernel : Allowed 6062 9 4 74)
      (Or.inr (odd_codec (d:=2) (by decide) (by decide))) (by decide) 2
    have h6 := tier (e:=4) (r:=5) (L:=3) (by decide : 1 ≤ 5)
      (by unfold Allowed; decide +kernel : Allowed 6062 5 6 74)
      (Or.inr (odd_codec (d:=1) (by decide) (by decide))) (by decide) 2
    have h8 := tier (e:=6) (r:=7) (L:=1) (by decide : 1 ≤ 3)
      (by unfold Allowed; decide +kernel : Allowed 6062 3 8 74)
      (Or.inr (odd_codec (d:=0) (by decide) (by decide))) (by decide) 4
    have h12 := binary_tier (n:=6062) (e:=10) (by decide) 44
    exact (h12.comp (h8.comp (h6.comp (h4.comp (h3.comp h2)))))
  exact band_coverage test (cost:=130) red (T:=113) (L:=11) (H:=30320) (R:=25) (Q:=19)
    (by decide) (by unfold Allowed; decide +kernel : Allowed 6062 113 2 99)
    (odd_codec (d:=5) (by decide) (by decide)) (fib_codec (n:=24) (by decide))
    (by decide) (by decide) (by decide) (by decide) a b

theorem band5879 (a : 5879 ≤ n) (b : n ≤ 8065) : Covers n (n + 284) := by
  have test : BandOK 5879 8065 56 55 13 6 13 7 54 0.16 2.46 8.91 := by
    norm_num [BandOK,meanCost,lowlog,highlog]
  have red : Reduces 8259 55 1 138 54 := by
    have h2 := tier (e:=0) (r:=1) (L:=12) (by decide : 1 ≤ 179)
      (by unfold Allowed; decide +kernel : Allowed 8259 179 2 74)
      (Or.inr (fib_codec (n:=11) (by decide))) (by decide) 1
    have h3 := tier (e:=1) (r:=2) (L:=8) (by decide : 1 ≤ 27)
      (by unfold Allowed; decide +kernel : Allowed 8259 27 3 74)
      (Or.inr (fib_codec (n:=7) (by decide))) (by decide) 1
    have h4 := tier (e:=2) (r:=3) (L:=6) (by decide : 1 ≤ 11)
      (by unfold Allowed; decide +kernel : Allowed 8259 11 4 74)
      (Or.inr (fib_codec (n:=5) (by decide))) (by decide) 1
    have h5 := tier (e:=3) (r:=4) (L:=5) (by decide : 1 ≤ 9)
      (by unfold Allowed; decide +kernel : Allowed 8259 9 5 74)
      (Or.inr (odd_codec (d:=2) (by decide) (by decide))) (by decide) 1
    have h6 := tier (e:=4) (r:=5) (L:=3) (by decide : 1 ≤ 5)
      (by unfold Allowed; decide +kernel : Allowed 8259 5 6 74)
      (Or.inr (odd_codec (d:=1) (by decide) (by decide))) (by decide) 2
    have h8 := tier (e:=6) (r:=7) (L:=1) (by decide : 1 ≤ 3)
      (by unfold Allowed; decide +kernel : Allowed 8259 3 8 74)
      (Or.inr (odd_codec (d:=0) (by decide) (by decide))) (by decide) 5
    have h13 := binary_tier (n:=8259) (e:=11) (by decide) 43
    exact (h13.comp (h8.comp (h6.comp (h5.comp (h4.comp (h3.comp h2))))))
  exact band_coverage test (cost:=138) red (T:=113) (L:=11) (H:=41305) (R:=25) (Q:=19)
    (by decide) (by unfold Allowed; decide +kernel : Allowed 8259 113 2 99)
    (odd_codec (d:=5) (by decide) (by decide)) (fib_codec (n:=24) (by decide))
    (by decide) (by decide) (by decide) (by decide) a b

theorem all_orders (h : 2 ≤ n) : Covers n (n + added 33.3 n) := by
  by_cases u7 : n ≤ 7
  · exact log_pad (i:=1) (lo:=2) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (radix7.restrict u7)
  by_cases u48 : n ≤ 48
  · exact log_pad (i:=3) (lo:=8) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (radix48.restrict u48)
  by_cases u112 : n ≤ 112
  · exact log_pad (i:=6) (lo:=49) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (radix112.restrict u112)
  by_cases u217 : n ≤ 217
  · exact log_pad (i:=7) (lo:=113) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (radix217.restrict u217)
  by_cases u283 : n ≤ 283
  · exact log_pad (i:=8) (lo:=218) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (radix283.restrict u283)
  by_cases u354 : n ≤ 354
  · exact log_pad (i:=8) (lo:=284) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (radix354.restrict u354)
  by_cases u448 : n ≤ 448
  · exact log_pad (i:=8) (lo:=355) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (radix448.restrict u448)
  by_cases u606 : n ≤ 606
  · exact to_log (i:=9) (lo:=449) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (band449 (by omega) u606)
  by_cases u749 : n ≤ 749
  · exact to_log (i:=9) (lo:=607) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (band607 (by omega) u749)
  by_cases u838 : n ≤ 838
  · exact to_log (i:=10) (lo:=750) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (band750 (by omega) u838)
  by_cases u1055 : n ≤ 1055
  · exact to_log (i:=10) (lo:=839) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (band839 (by omega) u1055)
  by_cases u1362 : n ≤ 1362
  · exact to_log (i:=10) (lo:=1056) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (band1056 (by omega) u1362)
  by_cases u1858 : n ≤ 1858
  · exact to_log (i:=10) (lo:=1363) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (band1363 (by omega) u1858)
  by_cases u2816 : n ≤ 2816
  · exact to_log (i:=11) (lo:=1859) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (band1859 (by omega) u2816)
  by_cases u3905 : n ≤ 3905
  · exact to_log (i:=11) (lo:=2817) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (band2817 (by omega) u3905)
  by_cases u5878 : n ≤ 5878
  · exact to_log (i:=12) (lo:=3906) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (band3906 (by omega) u5878)
  by_cases u8065 : n ≤ 8065
  · exact to_log (i:=13) (lo:=5879) (by norm_num) (by decide) (by omega)
      (by norm_num [lowlog]) (band5879 (by omega) u8065)
  exact threshold8066 (by omega)

end
end BD.Optim.Flex
