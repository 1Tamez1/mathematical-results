import Constants.Nine
import Constants.PaidBorder

/-! A rank-reducing binary step gaining at least 0.0745 times the square root
of the original order in determinant, down through the step to defect nine. -/
namespace BD.Optim.Lift
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

def factor (n : ℕ) := 0.0745*√(n:ℝ)

lemma factor_bound (hn : 65536 ≤ n) : 19 ≤ factor n := by
  have u : 256 ≤ √(n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr
    (by exact_mod_cast hn)
  unfold factor;linarith

lemma gain_bound (h : n ≤ m) : factor n ≤ 0.23*(0.82*growth m) := by
  have s : √(n:ℝ) ≤ √((m:ℝ)+1) := sqrt_le_sqrt (by exact_mod_cast (show n ≤ m+1 by omega))
  unfold factor growth
  linarith only [s,sqrt_nonneg (n:ℝ)]

lemma new_rank (df : deficiency A (d+1)) (h : 9 ≤ d) {x y : X → Bool}
    (fx : ¬ forbidden Aᵀ n x) (fy : ¬ forbidden A n y) (z : ℤ) :
    deficiency (adjoin A (vecBit y) (vecBit x) z) d := by
  intro p
  by_cases e : 9 ≤ defect A p
  · have u := defect_adjoin_two A (vecBit y) (vecBit x) z p
      (fun a => fy (.inr ⟨p,e,a⟩))
      (fun a => fx (.inr ⟨p,by rw [defect_transpose];exact e,a⟩))
    have := df p;omega
  have := defect_adjoin A (vecBit y) (vecBit x) z p;omega

lemma new_distance (dist : Strong A (protectedWidth n)) {x y : X → Bool}
    (fx : ¬ forbidden Aᵀ n x) (fy : ¬ forbidden A n y) (z : ℤ) :
    Strong (adjoin A (vecBit y) (vecBit x) z) (protectedWidth n) := by
  have a : Fresh Aᵀᵀ (protectedWidth n) (vecBit x) := of_not_not fun h => fx (.inl h)
  have b : Fresh Aᵀ (protectedWidth n) (vecBit y) := of_not_not fun h => fy (.inl h)
  rw [transpose_transpose] at a
  refine ⟨robust_extend dist.1 a _ _,?_⟩
  rw [transpose_extend];exact robust_extend dist.2 b _ _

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
    apply (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 0.23)).trans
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
end BD.Optim.Lift
