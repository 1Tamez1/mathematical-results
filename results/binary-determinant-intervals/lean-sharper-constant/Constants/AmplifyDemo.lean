import Constants.AmplifyBand

/-! Generated from integer certificates by scripts/amplify.py. -/
namespace BD.Optim.Amplify.Demo
open Real Presentation.DetRange Flex
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem offer1000 (a : 1000 ≤ n) (h : n ≤ 1000) : Covers n (n+68) := by
  let l := List.replicate 6 bits ++ ([⟨3,2,1,0⟩,⟨4,4,2,0⟩,⟨18,60,5,6⟩] : List Rule)
  have path : Flex.Path 60 l := by
    refine path_pref (by decide) 6 ?_
    refine path_cons (H:=1) (by decide) codec_one ?_
    refine path_skew (H:=1) (by decide) skew2 ?_
    refine path_skew (H:=8) (by decide) skew5 ?_
    simp [Flex.Path]
  let s : List ℕ := [19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19]
  have ready : Ready 1000 13390 := by norm_num [Ready]
  have dp : DP.replay 17 101 0x251b000023e1000022be000021af000020b100001fc400001ee600001e1400001d4f00001c9500001be400001b3d00001a9f00001a0900001979000018f10000186f000017f20000177b000017090000169c00001633000015cf0000156e00001511000014b7000014610000140e000013be0000137000001325000012dd000012970000125300001211000111d100011158000110e5000110790001101200010fb100010f5500010efd00010eaa00020e5b00020dea00020d8200020d1f00020cc300020c6c00030c1a00030bb400030b5500030afc00030aa900040a5b00040a01000409ad0004095f00050916000508c50005087900060833000607e8000707a20007075800070714000806d600080694000906580009061b000a05e2000b05a9000b0570000c053b000d0507000d04d3000e04a4000f0475001004480011041c001203f1001303c8001403a00015037a001603550018033300190310001b02ef001c02cf001e02b1001f0294002102780023025d002502430027022a00290213002c01fc002e01e6003101d1002c01bc = (1000,4791142349487,81111903023045943430555636994997090693633662961683234958601962741566088120247754426742502487420470305601919455060383018594801190922495157) := by decide +kernel
  have paid : DP.Paid 1000 0 13390 22601458691648033124 (total Rule.loss l) 4791142349487 81111903023045943430555636994997090693633662961683234958601962741566088120247754426742502487420470305601919455060383018594801190922495157 := by
    unfold l;decide +kernel
  have amp : Solvent 1041 60 l s 17 13390 22601458691648033124 (32*(2*64)*2^total Rule.bonus l) := by
    unfold l s;decide +kernel
  exact band (S:=32) (g:=0) (t:=17) (hi:=1000) ready path (by decide)
    (by unfold s l;decide) dp paid amp (H:=63) (L:=8) (K:=33) (R:=8) (U:=64) (V:=64)
    (by change Small 1041 63; exact short_price (i:=88) (by decide) (by norm_num [high8,highlog])) (by decide) stage8
    (by change Discrepancy.Modest 1050 33; exact priced_round (i:=88) (by decide) (by decide) (by norm_num [high8,highlog])) (by decide) stage8 a h

end
end BD.Optim.Amplify.Demo
