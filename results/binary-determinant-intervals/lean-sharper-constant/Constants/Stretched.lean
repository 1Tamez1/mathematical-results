import Constants.Margin
import Constants.Invoice

/-! Simultaneous amplification by translating the CRT column
and using the residual range of the two rounding banks. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
open Discrepancy
theorem Frame.stretched {D W H K' L : ℕ} (frame : Frame D m)
    (bound : M n ≤ W*D) (cost : Modest m H)
    (spare : H+W ≤ K'+1) (bank : Codec K' L) : Covers n (m+2+2*L) := by
  obtain ⟨Y,fi,de,B,i,j,sz,b,pr,dt⟩ := frame
  obtain ⟨U,det,bits,e⟩ := completion_data (j:=j) pr b
  rw [←e] at dt
  have cmp : (M n:ℤ) ≤ W*|U⁻¹ j i| :=
    (show (M n:ℤ) ≤ W*(D:ℤ) by exact_mod_cast bound).trans
      (mul_le_mul_of_nonneg_left dt (by positivity))
  have pos : 0 < (M n:ℤ) := by exact_mod_cast M_pos n
  have nz : U⁻¹ j i ≠ 0 := by intro h;rw [h,abs_zero,mul_zero] at cmp;omega
  have dn : (offset U).det = 1 := by rw [offset,det_fromBlocks_zero₁₂,det,det_one,one_mul]
  obtain ⟨p,hp,pb⟩ := shorten_more det nz (W:=W) (d:=1) (by rw [abs_one];omega) bits sz cost
  intro d hd
  obtain ⟨q,hq,qb⟩ := shorten_more det nz (W:=W) (d:=d)
    (by rw [Int.abs_natCast];omega) bits sz cost
  apply packed_drives (final_labels (bit_out bits) bank
    (fun j => (pb j).trans (by omega)) (fun j => (qb j).trans (by omega))) (aug_drives dn hp hq)
  rw [Fintype.card_sum,Fintype.card_unit,two_cost,Fintype.card_sum,Fintype.card_unit];omega

end
end BD.Optim

namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {m lo hi n g t i j l f r Q Z gain loss W cost H L K R P S U V : ℕ} {b c k : ℝ}

theorem reinvest (pn : 2 ≤ lo)
    (start : ∃ A : Square (n+g), Binary A ∧ A.det ≠ 0 ∧ deficiency A t ∧
      (2:ℤ)^loss*(M n:ℤ) ≤ 2^(gain+P+S)*|A.det|)
    (red : Route (hi+g+cost) t 1 cost gain loss)
    (h1 : Small (hi+g+cost) H) (credit : P = 0 ∧ H ≤ U ∨ H+2^P ≤ U) (cb : Codec U L)
    (h2 : Discrepancy.Modest (hi+g+cost+1+L) K) (rest : K+2^S ≤ V+1) (rb : Codec V R)
    (a : lo ≤ n) (h : n ≤ hi) :
    Covers n (n + (g+cost+1+L+2+2*R)) := by
  obtain ⟨A,ba,nz,df,dm⟩ := start
  obtain ⟨Y,fy,dy,B,bb,nb,db,sz,dB⟩ := red _ A (by rw [Fintype.card_fin];omega) ba nz df
  rw [Fintype.card_fin] at sz
  let D := 2^P*B.det.natAbs
  have det : (D:ℤ) ≤ 2^P*|B.det| := by simp [D]
  have pay : M n ≤ 2^S*D := by
    have e : (M n:ℤ) ≤ 2^S*(D:ℤ) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℤ)^loss)
      rw [pow_add,pow_add] at dm
      exact dm.trans ((show 2^gain*2^P*2^S*|A.det| = 2^S*2^P*(2^gain*|A.det|) by ring).le.trans
        ((mul_le_mul_of_nonneg_left dB (by positivity)).trans (by simp [D]; ring_nf;exact le_rfl)))
    exact_mod_cast e
  have st : Small (n+g+cost) H := by
    have tl : n+g+cost ≤ hi+g+cost := by omega
    have u : (0:ℝ) < ↑(n+g+cost:ℕ) := by exact_mod_cast (show 0<n+g+cost by omega)
    refine ⟨by omega,lt_of_le_of_lt ?_ h1.2⟩
    gcongr; apply log_nonneg;exact_mod_cast (show 1 ≤ 2*(n+g+cost) by omega)
  have rt : Discrepancy.Modest (n+g+cost+1+L) K := by
    have tl : n+g+cost+1+L ≤ hi+g+cost+1+L := by omega
    refine ⟨by omega,h2.2.1,lt_of_le_of_lt ?_ h2.2.2⟩
    have l0 : 0 ≤ log (2*((↑(hi+g+cost+1+L:ℕ):ℝ)+1)) := log_nonneg
      (by linarith [Nat.cast_nonneg (α:=ℝ) (hi+g+cost+1+L)])
    have l1 : 0 ≤ log (2*((↑(n+g+cost+1+L:ℕ):ℝ)+1)) := log_nonneg
      (by linarith [Nat.cast_nonneg (α:=ℝ) (n+g+cost+1+L)])
    gcongr
  exact ((leveraged sz bb nb db det st credit cb).stretched pay rt rest rb).pad (by omega)

theorem top_band (test : Invoice lo hi g t i j l f r Q Z (gain+P+S) loss W b c k)
    (red : Route (hi+g+cost) t 1 cost gain loss)
    (h1 : Small (hi+g+cost) H) (credit : P = 0 ∧ H ≤ U ∨ H+2^P ≤ U) (cb : Codec U L)
    (h2 : Discrepancy.Modest (hi+g+cost+1+L) K) (rest : K+2^S ≤ V+1) (rb : Codec V R)
    (a : lo ≤ n) (h : n ≤ hi) :
    Covers n (n + (g+cost+1+L+2+2*R)) := by
  exact reinvest (by have := test.1.1;omega) (investment test a h) red h1 credit cb h2 rest rb a h

end
end BD.Optim.Flex
