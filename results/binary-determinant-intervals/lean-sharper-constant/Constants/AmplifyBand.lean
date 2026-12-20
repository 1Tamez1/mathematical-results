import Constants.AmplifyPay

/-! From a packed finite schedule to every determinant and inverse entry. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {N C : ℕ} {l : List Rule} {r : Rate}
variable {F : Table} {a b c t y i : ℕ} {s : List ℕ}
variable {lo hi g W P S U V L R H K code blocks q : ℕ}

lemma ready_growth (h : Ready lo W) (u : lo ≤ n) : (W:ℝ)/1024 ≤ growth n := by
  have d : 2*(W:ℝ)/1024-1 ≤ 0.795*√(n+1:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    apply h.2.2.trans;gcongr
  unfold growth;linarith

theorem clear (pn : 2 ≤ n) (h : n ≤ hi) (b : Binary A) (nz : A.det ≠ 0)
    (df : deficiency A 1) (sz : Fintype.card X ≤ n+g)
    (pay : (M n:ℤ) ≤ S*(2*U)*|A.det|)
    (h1 : Small (hi+g) H) (credit : 1 ≤ U ∧ H ≤ U) (cb : Codec U L)
    (h2 : Discrepancy.Modest (hi+g+1+L) K) (rest : K+S ≤ V+1) (rb : Codec V R) :
    Covers n (n + (g+1+L+2+2*R)) := by
  let D := 2*U*A.det.natAbs
  have det : (D:ℤ) ≤ 2*U*|A.det| := by simp [D]
  have pay : M n ≤ S*D := by
    have e : (M n:ℤ) ≤ S*(D:ℤ) := by
      apply pay.trans
      simp [D,mul_assoc]
    exact_mod_cast e
  have st : Small (n+g) H := by
    have tl : n+g ≤ hi+g := by omega
    have u : (0:ℝ) < ↑(n+g:ℕ) := by exact_mod_cast (show 0<n+g by omega)
    refine ⟨by omega,lt_of_le_of_lt ?_ h1.2⟩
    gcongr; apply log_nonneg;exact_mod_cast (show 1 ≤ 2*(n+g) by omega)
  have rt : Discrepancy.Modest (n+g+1+L) K := by
    have tl : n+g+1+L ≤ hi+g+1+L := by omega
    refine ⟨by omega,h2.2.1,lt_of_le_of_lt ?_ h2.2.2⟩
    have l0 : 0 ≤ log (2*((↑(hi+g+1+L:ℕ):ℝ)+1)) := log_nonneg
      (by linarith [Nat.cast_nonneg (α:=ℝ) (hi+g+1+L)])
    have l1 : 0 ≤ log (2*((↑(n+g+1+L:ℕ):ℝ)+1)) := log_nonneg
      (by linarith [Nat.cast_nonneg (α:=ℝ) (n+g+1+L)])
    gcongr
  have st' : Small (n+g) U := by
    refine ⟨st.1,st.2.trans_le ?_⟩
    gcongr; exact credit.2
  exact ((full_gain sz b nz df det credit.1 st' cb).use pay rt rest rb).pad (by omega)


theorem succeed (ready : Ready lo W) (p : Path C l) (ht : 1 ≤ t)
    (size : hi+g+s.length+total Rule.cost l ≤ N)
    (e : DP.replay t blocks code = (hi+g,y,q))
    (ok : DP.Paid (hi+g) g W P (total Rule.loss l) y q)
    (credit : Solvent N C l s t W P (S*(2*U)*2^total Rule.bonus l))
    (a : lo ≤ n) (h : n ≤ hi) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Fintype.card Y ≤ n+(g+s.length+total Rule.cost l) ∧ Binary B ∧ B.det ≠ 0 ∧
        deficiency B 1 ∧ (M n:ℤ) ≤ S*(2*U)*|B.det| := by
  have hl := ready.1
  obtain ⟨A,ba,na,da,va⟩ := DP.prepared ready e ok a h
  obtain ⟨Z,fz,dz,Q,sz,bz,nz,worth,vq⟩ := amplified_start p ht credit ba na da
    (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];omega)
    ready.2.1 (ready_growth ready (by rw [Fintype.card_fin];omega))
  rw [Fintype.card_fin] at sz
  obtain ⟨Y,fy,dy,B,bb,nb,db,sb,vb⟩ := run_path p le_rfl bz nz (by omega) worth
  refine ⟨Y,fy,dy,B,by omega,bb,nb,db,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℤ)^total Rule.loss l)
  push_cast at vq
  apply (va.trans vq).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left vb (by positivity : 0 ≤ (S:ℤ)*(2*U))).trans
  exact le_of_eq (by ring)

theorem band (ready : Ready lo W) (p : Path C l) (ht : 1 ≤ t)
    (size : hi+g+s.length+total Rule.cost l ≤ N)
    (e : DP.replay t blocks code = (hi+g,y,q))
    (ok : DP.Paid (hi+g) g W P (total Rule.loss l) y q)
    (credit : Solvent N C l s t W P (S*(2*U)*2^total Rule.bonus l))
    (h1 : Small (hi+(g+s.length+total Rule.cost l)) H)
    (bank : 1 ≤ U ∧ H ≤ U) (cb : Codec U L)
    (h2 : Discrepancy.Modest (hi+(g+s.length+total Rule.cost l)+1+L) K)
    (rest : K+S ≤ V+1) (rb : Codec V R)
    (a : lo ≤ n) (h : n ≤ hi) :
    Covers n (n + (g+s.length+total Rule.cost l+1+L+2+2*R)) := by
  obtain ⟨Y,fy,dy,B,sz,bb,nb,db,pay⟩ := succeed ready p ht size e ok credit a h
  exact clear (by have := ready.1;omega) h bb nb db sz pay h1 bank cb h2 rest rb

end
end BD.Optim.Amplify
