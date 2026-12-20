import Constants.Boosters

/-! Small unimodular blocks verified by integer inverses. -/
namespace BD.Optim
open Matrix Presentation.DetRange
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem stage4 : Codec 4 4 := by
  apply start_layer (D:=Matrix.of ![![0,1,1,0],
    ![1,0,1,0],
    ![1,1,0,1],
    ![0,1,0,1]])
    (E:=Matrix.of ![![0,0,1,-1],
    ![1,-1,1,-1],
    ![0,1,-1,1],
    ![-1,1,-1,2]])
    (x:=![-1,-2,2,3])
  unfold LayerTest Bit
  decide +kernel

theorem stage5 : Codec 8 5 := by
  apply start_layer (D:=Matrix.of ![![1,1,0,1,0],
    ![0,0,1,1,0],
    ![0,1,1,0,1],
    ![1,0,1,0,1],
    ![1,1,0,0,1]])
    (E:=Matrix.of ![![1,-1,0,1,-1],
    ![1,-1,1,0,-1],
    ![1,-1,1,1,-2],
    ![-1,2,-1,-1,2],
    ![-2,2,-1,-1,3]])
    (x:=![-2,-2,-3,4,5])
  unfold LayerTest Bit
  decide +kernel

theorem stage6 : Codec 16 6 := by
  apply start_layer (D:=Matrix.of ![![0,1,1,0,1,0],
    ![1,0,0,1,1,0],
    ![0,0,1,1,0,1],
    ![0,1,0,1,0,1],
    ![1,1,1,0,0,1],
    ![1,1,1,1,1,1]])
    (E:=Matrix.of ![![0,1,0,0,1,-1],
    ![1,1,0,1,1,-2],
    ![1,1,1,0,1,-2],
    ![1,2,1,1,1,-3],
    ![-1,-2,-1,-1,-2,4],
    ![-2,-3,-1,-1,-2,5]])
    (x:=![2,4,4,6,-7,-9])
  unfold LayerTest Bit
  decide +kernel

theorem stage7 : Codec 32 7 := by
  apply start_layer (D:=Matrix.of ![![0,1,1,1,0,1,0],
    ![0,0,0,0,1,1,0],
    ![1,0,0,1,0,1,0],
    ![0,1,0,1,1,0,1],
    ![1,1,1,0,1,0,1],
    ![0,0,1,1,0,0,1],
    ![1,0,1,1,1,1,1]])
    (E:=Matrix.of ![![0,-1,0,0,0,-1,1],
    ![0,1,1,0,1,1,-2],
    ![1,-2,-2,0,-1,-2,3],
    ![1,-3,-2,1,-2,-3,4],
    ![1,-3,-3,1,-2,-4,5],
    ![-1,4,3,-1,2,4,-5],
    ![-2,5,4,-1,3,6,-7]])
    (x:=![-2,4,-7,-10,-12,13,18])
  unfold LayerTest Bit
  decide +kernel

theorem stage8 : Codec 64 8 := by
  apply start_layer (D:=Matrix.of ![![0,0,1,1,0,1,1,0],
    ![1,1,1,0,0,0,0,0],
    ![1,1,0,0,0,1,1,0],
    ![1,0,1,1,1,0,1,0],
    ![1,1,0,0,1,0,1,0],
    ![0,0,1,0,1,1,0,1],
    ![1,0,0,1,0,1,0,1],
    ![0,1,0,1,1,0,0,1]])
    (E:=Matrix.of ![![-1,0,1,1,-1,0,0,0],
    ![-1,0,2,1,-2,0,-1,1],
    ![2,1,-3,-2,3,0,1,-1],
    ![-3,-1,5,4,-6,0,-2,2],
    ![-6,-2,9,7,-10,1,-4,3],
    ![-6,-2,10,7,-11,1,-4,3],
    ![8,2,-12,-9,14,-1,5,-4],
    ![10,3,-16,-12,18,-1,7,-5]])
    (x:=![-2,-4,7,-12,-22,-23,29,38])
  unfold LayerTest Bit
  decide +kernel

theorem growth3 : Amplifies 4 3 := by
  apply power_layer (D:=Matrix.of ![![0,1,1],
    ![1,0,1],
    ![1,1,1]])
    (E:=Matrix.of ![![-1,0,1],
    ![0,-1,1],
    ![1,1,-1]])
    (x:=![2,2,-3])
  unfold LayerTest Bit
  decide +kernel

theorem growth4 : Amplifies 7 4 := by
  apply power_layer (D:=Matrix.of ![![1,1,0,0],
    ![0,1,1,0],
    ![1,0,1,1],
    ![0,0,1,1]])
    (E:=Matrix.of ![![0,0,1,-1],
    ![1,0,-1,1],
    ![-1,1,1,-1],
    ![1,-1,-1,2]])
    (x:=![-2,3,-4,5])
  unfold LayerTest Bit
  decide +kernel

theorem growth5 : Amplifies 13 5 := by
  apply power_layer (D:=Matrix.of ![![1,0,1,1,0],
    ![0,0,1,1,0],
    ![1,1,0,1,0],
    ![0,1,1,0,1],
    ![1,0,1,0,1]])
    (E:=Matrix.of ![![1,-1,0,0,0],
    ![1,-1,0,1,-1],
    ![2,-1,-1,1,-1],
    ![-2,2,1,-1,1],
    ![-3,2,1,-1,2]])
    (x:=![-2,-4,-6,7,9])
  unfold LayerTest Bit
  decide +kernel

theorem growth6 : Amplifies 25 6 := by
  apply power_layer (D:=Matrix.of ![![1,1,1,0,1,0],
    ![0,1,1,0,1,0],
    ![1,0,1,1,0,0],
    ![0,1,1,1,0,0],
    ![1,1,0,1,1,1],
    ![0,0,1,1,1,1]])
    (E:=Matrix.of ![![1,-1,0,0,0,0],
    ![1,-1,-1,1,0,0],
    ![2,-2,-1,1,-1,1],
    ![-3,3,2,-1,1,-1],
    ![-3,4,2,-2,1,-1],
    ![4,-5,-3,2,-1,2]])
    (x:=![2,4,8,-11,-13,17])
  unfold LayerTest Bit
  decide +kernel

theorem growth7 : Amplifies 48 7 := by
  apply power_layer (D:=Matrix.of ![![1,0,0,1,1,0,1],
    ![0,1,0,1,1,0,1],
    ![0,0,1,1,0,1,1],
    ![1,1,0,1,0,1,1],
    ![1,1,1,0,1,1,1],
    ![0,1,1,0,1,1,1],
    ![1,1,1,1,0,0,0]])
    (E:=Matrix.of ![![0,0,0,0,1,-1,0],
    ![-1,1,0,0,1,-1,0],
    ![-1,1,1,-1,2,-2,0],
    ![2,-2,-1,1,-4,4,1],
    ![3,-3,-2,1,-5,6,1],
    ![3,-4,-2,2,-6,7,1],
    ![-4,5,3,-2,8,-9,-2]])
    (x:=![-2,-4,-8,15,21,25,-33])
  unfold LayerTest Bit
  decide +kernel

theorem growth8 : Amplifies 94 8 := by
  apply power_layer (D:=Matrix.of ![![0,0,1,1,0,1,0,1],
    ![1,1,0,1,0,1,0,1],
    ![1,1,1,0,0,0,1,1],
    ![0,0,0,1,0,0,1,1],
    ![1,0,0,0,1,1,1,1],
    ![0,1,0,0,1,1,1,1],
    ![0,1,1,1,1,0,0,0],
    ![1,1,1,1,1,0,0,0]])
    (E:=Matrix.of ![![0,0,0,0,0,0,-1,1],
    ![0,0,0,0,-1,1,-1,1],
    ![1,-1,0,0,-1,1,-2,2],
    ![1,-1,-1,1,-2,2,-4,4],
    ![-2,2,1,-1,4,-4,8,-7],
    ![3,-3,-2,1,-5,6,-11,10],
    ![3,-4,-2,2,-6,7,-13,12],
    ![-4,5,3,-2,8,-9,17,-16]])
    (x:=![2,4,8,16,-29,41,49,-64])
  unfold LayerTest Bit
  decide +kernel

end
end BD.Optim
