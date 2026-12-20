import Constants.NineFinance

/-! A piecewise growth grant down to zero. -/
namespace BD.Optim.Lift
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
open Flex

lemma grant6 : Capacity 65536 256 102 6 5 128 := by norm_num [Capacity,Ready,low8,lowlog]

lemma grant5 : Capacity 99681 315 126 5 5 133 := by norm_num [Capacity,Ready,low8,lowlog]

lemma grant4 : Capacity 199743 446 178 4 6 141 := by norm_num [Capacity,Ready,low8,lowlog]

lemma grant3 : Capacity 366063 605 241 3 6 148 := by norm_num [Capacity,Ready,low8,lowlog]

lemma grant2 : Capacity 962603 981 390 2 7 159 := by norm_num [Capacity,Ready,low8,lowlog]

lemma grant1 : Capacity 1795600 1340 533 1 7 166 := by norm_num [Capacity,Ready,low8,lowlog]

lemma grant0 : Capacity 5118872 2262 899 0 8 178 := by norm_num [Capacity,Ready,low8,lowlog]

def grant (n : ℕ) :=
  if 5118872 ≤ n then 0 else
  if 1795600 ≤ n then 1 else
  if 962603 ≤ n then 2 else
  if 366063 ≤ n then 3 else
  if 199743 ≤ n then 4 else
  if 99681 ≤ n then 5 else 6

lemma budget (hn : 65536 ≤ n) : Budget n (n+grant n) (2*liftBank (n+grant n)) := by
  unfold grant
  split
  · exact financed grant0 (by assumption)
  split
  · exact financed grant1 (by assumption)
  split
  · exact financed grant2 (by assumption)
  split
  · exact financed grant3 (by assumption)
  split
  · exact financed grant4 (by assumption)
  split
  · exact financed grant5 (by assumption)
  exact financed grant6 hn

lemma grant_le (n : ℕ) : grant n ≤ 6 := by unfold grant;split_ifs <;> decide

def order (n : ℕ) :=
  Ten.frameSize (n+grant n) + 2 + 2*least (pairHeight (Ten.frameSize (n+grant n)))

theorem effective (hn : 65536 ≤ n) : Covers n (order n) := by
  let m := n+grant n
  have sm : 65536 ≤ m := by unfold m;omega
  have pm : 65536 ≤ Ten.principal m := by unfold Ten.principal;omega
  have ph : 1 ≤ liftBank m := (show 1 ≤ 2*256 by decide).trans (height_low pm (by omega))
  obtain ⟨Y,fy,dy,B,hb,sz,det⟩ := lifted sm (budget hn)
  have pay : (M n:ℤ) ≤ 2*(liftBank m:ℤ)*|B.det| := by
    push_cast at det;exact det
  have step : Ample (M n) (Ten.frameSize m) :=
    full_gain sz hb.binary hb.nz hb.defic pay ph (small_cost (by omega)) (least_ok _)
  have p : 0 < Ten.frameSize m := by unfold Ten.frameSize;omega
  exact step.use (W:=1) (by simp) (pair_charge p) le_rfl (least_ok _)

end
end BD.Optim.Lift
