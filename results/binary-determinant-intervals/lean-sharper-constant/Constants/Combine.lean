import Constants.Firm
import Constants.Compact
import Constants.PathExample

/-! End-to-end certificate from one adaptive grant, one priced path,
and three signed banks, two of which have the same size. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {m lo hi n g t i j l f r Q Z gain loss W cost H L K R : ℕ} {b c k : ℝ}

lemma short_price (hm : 0 < m) (t : (m:ℝ)*high8 (2*m) i < 2*(H+1:ℝ)^2) :
    Small m H := by
  have l := high8_ok i (show 0 < 2*m by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at l
  exact ⟨hm,(mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)).trans_lt t⟩

theorem financed (pn : 2 ≤ lo)
    (start : ∃ A : Square (n+g), Binary A ∧ A.det ≠ 0 ∧ deficiency A t ∧
      (2:ℤ)^loss*(M n:ℤ) ≤ 2^gain*|A.det|)
    (red : Route (hi+g+cost) t 1 cost gain loss)
    (h1 : Small (hi+g+cost) H) (cb : Codec H L)
    (h2 : Discrepancy.Modest (hi+g+cost+1+L) K) (rb : Codec K R)
    (a : lo ≤ n) (h : n ≤ hi) :
    Covers n (n + (g+cost+1+L+2+2*R)) := by
  obtain ⟨A,ba,nz,df,dm⟩ := start
  obtain ⟨Y,fy,dy,B,bb,nb,db,sz,dB⟩ := red _ A (by rw [Fintype.card_fin];omega) ba nz df
  rw [Fintype.card_fin] at sz
  have det : (M n:ℤ) ≤ |B.det| := le_of_mul_le_mul_left (dm.trans dB) (by positivity)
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
  exact ((one_column sz bb nb db det st cb).shared rt rb).pad (by omega)

theorem linear_band (test : Grant lo hi g t i j l f r Q Z gain loss W b c k)
    (red : Route (hi+g+cost) t 1 cost gain loss)
    (h1 : Small (hi+g+cost) H) (cb : Codec H L)
    (h2 : Discrepancy.Modest (hi+g+cost+1+L) K) (rb : Codec K R)
    (a : lo ≤ n) (h : n ≤ hi) :
    Covers n (n + (g+cost+1+L+2+2*R)) := by
  exact financed (by have := test.1.1;omega) (grant_start test a h) red h1 cb h2 rb a h

lemma fit_log {d : ℕ} (p : 0 ≤ c) (a : 1 ≤ lo) (l : lo ≤ n)
    (pay : (d:ℝ)-1 < c*low8 lo i) (h : Covers n (n+d)) : Covers n (n+added c n) := by
  apply h.pad
  apply Nat.add_le_add_left
  have e := pay.trans_le ((mul_le_mul_of_nonneg_left ((low8_ok i a).trans
    (log_le_log (by positivity) (show (lo:ℝ) ≤ n by exact_mod_cast l))) p).trans
    (Nat.le_ceil _))
  change (d:ℝ)-1 < (added c n:ℝ) at e
  have t : d < added c n + 1 := by exact_mod_cast (sub_lt_iff_lt_add.mp e)
  omega

end
end BD.Optim.Flex
