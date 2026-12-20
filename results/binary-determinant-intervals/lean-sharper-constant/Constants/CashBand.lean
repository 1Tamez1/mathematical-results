import Constants.RowFinance

/-! The exact credit factor from the two selectors and the spare height. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {m lo hi n g t i j l f r Q Z gain loss W cost H L K R P S U V : ℕ} {b c k : ℝ}

theorem apply_cash (pn : 2 ≤ lo)
    (start : ∃ A : Square (n+g), Binary A ∧ A.det ≠ 0 ∧ deficiency A t ∧
      (2:ℤ)^loss*(M n:ℤ) ≤ (S:ℤ)*(2*U)*2^gain*|A.det|)
    (red : Route (hi+g+cost) t 1 cost gain loss)
    (h1 : Small (hi+g+cost) H) (credit : 1 ≤ U ∧ H ≤ U) (cb : Codec U L)
    (h2 : Discrepancy.Modest (hi+g+cost+1+L) K) (rest : K+S ≤ V+1) (rb : Codec V R)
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
      apply dm.trans
      rw [mul_assoc]
      apply (mul_le_mul_of_nonneg_left dB (by positivity : 0 ≤ (S:ℤ)*(2*U))).trans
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
  exact ((full_gain sz bb nb db det credit.1 st' cb).use pay rt rest rb).pad (by omega)

theorem account_band {code y q blocks : ℕ} (test : Ready lo W)
    (e : DP.replay t blocks code = (hi+g,y,q))
    (ok : DP.Paid (hi+g) g W (S*(2*U)*2^gain) loss y q)
    (red : Route (hi+g+cost) t 1 cost gain loss)
    (h1 : Small (hi+g+cost) H) (credit : 1 ≤ U ∧ H ≤ U) (cb : Codec U L)
    (h2 : Discrepancy.Modest (hi+g+cost+1+L) K) (rest : K+S ≤ V+1) (rb : Codec V R)
    (a : lo ≤ n) (h : n ≤ hi) :
    Covers n (n + (g+cost+1+L+2+2*R)) := by
  have start := DP.prepared test e ok a h
  push_cast at start
  exact apply_cash (by have := test.1;omega) start
    red h1 credit cb h2 rest rb a h

end
end BD.Optim.Flex
