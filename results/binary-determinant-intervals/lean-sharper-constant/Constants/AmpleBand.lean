import Constants.Amplified

/-! The two ends of the CRT bank pay for losses in preparing the square. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
open Discrepancy
variable {H L : ℕ}

theorem full_gain {D : ℕ} (size : Fintype.card X ≤ m) (b : Binary A) (nz : A.det ≠ 0)
    (df : deficiency A 1) (big : (D:ℤ) ≤ 2*H*|A.det|) (one : 1 ≤ H) (h : Small m H) (code : Codec H L) :
    Ample D (m+1+L) := by
  obtain ⟨y,hy⟩ := crt_lift nz
  obtain ⟨x,bx⟩ := short_coset size b nz y h
  let v := y-translateRow Aᵀ x
  let B := BD.start A (col1 v)
  have pr := start_prim (col1 v) ((hy.shift x).full nz df)
  let j : X ⊕ Unit := Sum.inr ()
  have e : topSet X Unit = univ.erase j := by
    ext (i|u) <;> simp [j]
  rw [e] at pr
  have dt : (D:ℤ) ≤ 2*H*|cof B j j| := by
    have a : B j = pick j := start_bot (col1 v) _ (bot_right _)
    rw [cof,←a,updateRow_eq_self,start_det]
    exact big
  have hp : (1:ℤ) ≤ H := by exact_mod_cast one
  apply (bank_gain (primitive_iff_completion.mp pr) _ _ code dt).pad
  · rw [Fintype.card_sum,Fintype.card_unit];omega
  · rintro (i|u)
    · exact bx i
    exact (by change |(1 : Matrix Unit Unit ℤ) u ()| ≤ _;simp [hp])
  rintro (i|u) (l|w) t
  · exact b _ _
  · exact (t (by cases w;rfl)).elim
  · exact zero_bit
  exact binary_one u w

end
end BD.Optim

namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {m lo hi n g t i j l f r Q Z gain loss W cost H L K R P S U V : ℕ} {b c k : ℝ}

theorem apply_gains (pn : 2 ≤ lo)
    (start : ∃ A : Square (n+g), Binary A ∧ A.det ≠ 0 ∧ deficiency A t ∧
      (2:ℤ)^loss*(M n:ℤ) ≤ 2^(gain+P)*|A.det|)
    (red : Route (hi+g+cost) t 1 cost gain loss)
    (h1 : Small (hi+g+cost) H) (credit : 1 ≤ U ∧ H ≤ U) (cb : Codec U L)
    (h2 : Discrepancy.Modest (hi+g+cost+1+L) K) (rest : K+S ≤ V+1 ∧ 2^P ≤ S*(2*U)) (rb : Codec V R)
    (a : lo ≤ n) (h : n ≤ hi) :
    Covers n (n + (g+cost+1+L+2+2*R)) := by
  obtain ⟨A,ba,nz,df,dm⟩ := start
  obtain ⟨Y,fy,dy,B,bb,nb,db,sz,dB⟩ := red _ A (by rw [Fintype.card_fin];omega) ba nz df
  rw [Fintype.card_fin] at sz
  let D := 2*U*B.det.natAbs
  have det : (D:ℤ) ≤ 2*U*|B.det| := by simp [D]
  have pay : M n ≤ S*D := by
    have e : (M n:ℤ) ≤ S*(D:ℤ) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℤ)^loss)
      rw [pow_add,mul_comm (2^gain),mul_assoc] at dm
      have t : (2:ℤ)^P ≤ S*(2*U:ℤ) := by exact_mod_cast rest.2
      apply dm.trans
      apply (mul_le_mul t dB (by positivity) (by positivity)).trans
      simp [D];ring_nf;exact le_rfl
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
  have st' : Small (n+g+cost) U := by
    refine ⟨st.1,st.2.trans_le ?_⟩
    gcongr; exact credit.2
  exact ((full_gain sz bb nb db det credit.1 st' cb).use pay rt rest.1 rb).pad (by omega)

theorem bank_band (test : Invoice lo hi g t i j l f r Q Z (gain+P) loss W b c k)
    (red : Route (hi+g+cost) t 1 cost gain loss)
    (h1 : Small (hi+g+cost) H) (credit : 1 ≤ U ∧ H ≤ U) (cb : Codec U L)
    (h2 : Discrepancy.Modest (hi+g+cost+1+L) K) (rest : K+S ≤ V+1 ∧ 2^P ≤ S*(2*U)) (rb : Codec V R)
    (a : lo ≤ n) (h : n ≤ hi) :
    Covers n (n + (g+cost+1+L+2+2*R)) := by
  exact apply_gains (by have := test.1.1;omega) (investment test a h) red h1 credit cb h2 rest rb a h

end
end BD.Optim.Flex
