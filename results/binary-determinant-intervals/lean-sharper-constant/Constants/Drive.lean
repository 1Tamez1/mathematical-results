import Constants.BiasCode
import Constants.BiasFresh
import Constants.BiasRow
import Constants.NineStep
import Constants.PaidBorder

/-! A rank-reducing binary step gaining at least 0.25 times the square root
of the original order in determinant, down through the step to defect nine. -/
namespace BD.Optim.Drive
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

open Lift (forbidden active_size sum_risk good_column fair_nine new_distance new_rank)

theorem tilted_nine (hn : 65536 ≤ n) (lo : n ≤ Fintype.card X)
    (hi : 20*Fintype.card X ≤ 21*n) (b : Binary A) (nz : A.det ≠ 0)
    (dist : Robust A (protectedWidth n)) (x : X → ℤ) (bx : ∀ i, Bit (x i)) :
    tilted x (forbidden A n) ≤ 0.029 := by
  have r := Fast.aggregate hn (active_size hi b) 7 (by unfold tailLoss;positivity) (tail_scale hn)
  apply (sum_risk nz n (rho_nn x)).trans
  refine le_trans (add_le_add (biased_fresh bx hn lo (A:=Aᵀ) (fun i j => b j i)) (le_trans ?_ r)) ?_
  · apply sum_le_sum
    intro p hp
    exact tilted_hit bx dist p (mem_filter.mp hp).2 (by decide)
      (by omega : 0 < n/1728) (by unfold protectedWidth;omega)
  norm_num [Fast.mass,quad]

def factor (n : ℕ) := 0.25*√(n:ℝ)

lemma factor_bound (hn : 65536 ≤ n) : 64 ≤ factor n := by
  have u : 256 ≤ √(n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr
    (by exact_mod_cast hn)
  unfold factor;linarith

lemma gain_bound (h : n ≤ m) : factor n ≤ 0.77*(0.82*growth m) := by
  have s : √(n:ℝ) ≤ √((m:ℝ)+1) := sqrt_le_sqrt (by exact_mod_cast (show n ≤ m+1 by omega))
  unfold factor growth
  linarith only [s,sqrt_nonneg (n:ℝ)]

theorem step (hn : 65536 ≤ n) (hi : 20*Fintype.card X ≤ 21*n)
    (s : Sound A n (d+1)) (h : 9 ≤ d) :
    ∃ B : Matrix (X ⊕ Unit) (X ⊕ Unit) ℤ, Sound B n d ∧
      factor n * volume A ≤ volume B := by
  have nt : Aᵀ.det ≠ 0 := by rw [det_transpose];exact s.nz
  have bad := fair_nine hn s.low hi (A:=Aᵀ) (fun i j => s.binary j i) nt s.dist.2
  obtain ⟨x,fx,hx⟩ := good_column s.binary s.nz (by have := s.low;omega) bad
  let F := linearBorder A (vecBit x)
  have pos : 0 < value F := lt_of_lt_of_le
    (mul_pos (by norm_num) (mul_pos (by unfold growth;positivity) (Amplify.volume_pos s.nz))) hx
  obtain ⟨y,z,fy,bz,hy⟩ := good_row F pos (tilted_nine hn s.low hi s.binary s.nz s.dist.1)
  let B := adjoin A (vecBit y) (vecBit x) z
  have rise : factor n * volume A ≤ volume B := by
    apply le_trans (mul_le_mul_of_nonneg_right (gain_bound s.low) (Amplify.volume_pos s.nz).le)
    rw [mul_assoc,mul_assoc]
    apply (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 0.77)).trans
    unfold F at hy;rw [eval_rim] at hy;exact hy
  have bb : Binary B := by
    rintro (i|u) (j|v)
    · exact s.binary i j
    · change Bit (vecBit x i);simp [vecBit,token,Bit]
    · change Bit (vecBit y j);simp [vecBit,token,Bit]
    exact bz
  have nb : B.det ≠ 0 := volume_nz ((mul_pos
    (lt_of_lt_of_le (by norm_num) (factor_bound hn)) (Amplify.volume_pos s.nz)).trans_le rise)
  exact ⟨B,⟨s.low.trans (by simp),bb,nb,new_distance s.dist fx fy z,new_rank s.defic h fx fy z⟩,rise⟩

end
end BD.Optim.Drive
