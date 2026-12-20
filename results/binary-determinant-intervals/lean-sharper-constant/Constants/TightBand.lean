import Constants.AmplifyBand
import Constants.TightFrame

/-! The two rows can share an offset pivot, or be rounded without it.
The single column always uses the centered law here. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {N C : ℕ} {l : List Rule} {r : Rate}
variable {F : Table} {a b c t y i : ℕ} {s : List ℕ}
open Discrepancy
variable {lo hi g W P S U V L R H K code blocks q δ : ℕ}

lemma shrink {j : ℕ} (a : 0 < j) (b : j ≤ m) (p : Tight m H) : Tight j H := by
  obtain ⟨r,B,pm,⟨rp,bp,d⟩,t⟩ := p
  refine ⟨r,B,a,⟨rp,bp,by omega⟩,lt_of_le_of_lt ?_ t⟩
  have v : 0 ≤ log (2*(j:ℝ)*B) := log_nonneg
    (by exact_mod_cast (show 1 ≤ 2*j*B from Nat.succ_le_of_lt (by positivity)))
  gcongr

inductive Close (m K S V : ℕ) : ℕ → Prop where
  | plain (c : Tight m K) (pay : K+S ≤ V) : Close m K S V 1
  | share (c : Modest m K) (pay : K+S ≤ V+1) : Close m K S V 2

lemma close_rows {D : ℕ} (f : Ample D m) (a : 0 < m) (b : m ≤ hi)
    (pay : M n ≤ S*D) (test : Close hi K S V δ) (rb : Codec V R) :
    Covers n (m+δ+2*R) := by
  cases test with
  | plain c p => exact tight_use f pay (shrink a b c) p rb
  | share c p =>
    have t : Modest m K := by
      refine ⟨a,c.2.1,lt_of_le_of_lt ?_ c.2.2⟩
      have l1 : 0 ≤ log (2*((m:ℝ)+1)) := log_nonneg
        (by linarith [Nat.cast_nonneg (α:=ℝ) m])
      have l0 : 0 ≤ log (2*((hi:ℝ)+1)) := log_nonneg
        (by linarith [Nat.cast_nonneg (α:=ℝ) hi])
      gcongr
    exact f.use pay t p rb

theorem clear_tight (pn : 2 ≤ n) (h : n ≤ hi) (b : Binary A) (nz : A.det ≠ 0)
    (df : deficiency A 1) (sz : Fintype.card X ≤ n+g)
    (pay : (M n:ℤ) ≤ S*(2*U)*|A.det|)
    (h1 : Tight (hi+g) U) (credit : 1 ≤ U) (cb : Codec U L)
    (h2 : Close (hi+g+1+L) K S V δ) (rb : Codec V R) :
    Covers n (n + (g+1+L+δ+2*R)) := by
  let D := 2*U*A.det.natAbs
  have det : (D:ℤ) ≤ 2*U*|A.det| := by simp [D]
  have pay : M n ≤ S*D := by
    have e : (M n:ℤ) ≤ S*(D:ℤ) := by
      apply pay.trans
      simp [D,mul_assoc]
    exact_mod_cast e
  have st : Tight (n+g) U := shrink (by omega) (by omega) h1
  exact (close_rows (tight_gain sz b nz df det credit st cb) (by omega)
    (by omega : n+g+1+L ≤ hi+g+1+L) pay h2 rb).pad (by omega)

theorem tight_band (ready : Ready lo W) (p : Path C l) (ht : 1 ≤ t)
    (size : hi+g+s.length+total Rule.cost l ≤ N)
    (e : DP.replay t blocks code = (hi+g,y,q))
    (ok : DP.Paid (hi+g) g W P (total Rule.loss l) y q)
    (credit : Solvent N C l s t W P (S*(2*U)*2^total Rule.bonus l))
    (h1 : Tight (hi+(g+s.length+total Rule.cost l)) U)
    (bank : 1 ≤ U) (cb : Codec U L)
    (h2 : Close (hi+(g+s.length+total Rule.cost l)+1+L) K S V δ)
    (rb : Codec V R)
    (a : lo ≤ n) (h : n ≤ hi) :
    Covers n (n + (g+s.length+total Rule.cost l+1+L+δ+2*R)) := by
  obtain ⟨Y,fy,dy,B,sz,bb,nb,db,pay⟩ := succeed ready p ht size e ok credit a h
  exact clear_tight (by have := ready.1;omega) h bb nb db sz pay h1 bank cb h2 rb

end
end BD.Optim.Amplify
