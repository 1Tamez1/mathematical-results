import Constants.CompactEnd
import Constants.NineReduce
import Constants.AmpleBand

/-! An earlier pruning pass cuts the final extension to ten places. -/
namespace BD.Optim.Drive
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

open Lift (enough)
def principal (n : ℕ) := n+Ten.deficit n+10

theorem descent {t : ℕ} (hn : 65536 ≤ n) (hi : 20*(Fintype.card X+t) ≤ 21*n)
    (s : Sound A n (9+t)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Sound B n 9 ∧ Fintype.card Y ≤ Fintype.card X + t ∧
        factor n ^ t * volume A ≤ volume B := by
  induction t generalizing X with
  | zero => exact ⟨X,inferInstance,inferInstance,A,s,le_rfl,by simp⟩
  | succ t ih =>
    obtain ⟨Q,hq,gq⟩ := step (d:=9+t) hn (by omega) s (by omega)
    obtain ⟨Y,fy,dy,B,hb,sz,gb⟩ := ih (by rw [Fintype.card_sum,Fintype.card_unit];omega) hq
    rw [Fintype.card_sum,Fintype.card_unit] at sz
    refine ⟨Y,fy,dy,B,hb,by omega,?_⟩
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left gq (by unfold factor;positivity)).trans gb

open Lift (times)

theorem reduced (hn : 65536 ≤ n) (s : Sound A n (Ten.deficit n)) (hx : Fintype.card X = n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Sound B n 1 ∧ Fintype.card Y ≤ principal n ∧
        factor n ^ times n * volume A ≤ 8*volume B := by
  have gd := enough hn
  have hd := (Ten.deficit_bounds hn).2
  have gt : 9 + times n = Ten.deficit n := by unfold times;omega
  have ss : Sound A n (9+times n) := gt.symm ▸ s
  obtain ⟨X9,fi9,de9,B9,h9,c9,q9⟩ := descent hn (by omega) ss
  obtain ⟨X3,fi3,de3,B3,h3,c3,q3⟩ := Fast.high (t:=6) hn (by omega) h9
  obtain ⟨X2,fi2,de2,B2,h2,c2,q2⟩ := Fast.boost hn (e:=1) (by omega) h3 (by decide)
    (by decide) (Fast.band3 hn) codec_one (by decide) (by decide) (G:=1) (by decide)

  obtain ⟨C,hc,rem,q⟩ := Sieve.cull hn (by omega) h2
  obtain ⟨X1,fi1,de1,B1,h1,c1,q1⟩ := Sieve.finish hn
    (by rw [Fintype.card_sum,Fintype.card_unit];omega) hc rem
  rw [Fintype.card_sum,Fintype.card_unit] at c1
  refine ⟨X1,fi1,de1,B1,h1,by unfold principal;omega,?_⟩
  have cmp : |B9.det| ≤ 8*|B1.det| := by linarith only [q3,q2,q,q1]
  apply q9.trans
  unfold Amplify.volume;exact_mod_cast cmp

def Budget (n u : ℕ) := 16 * (n:ℝ)^10 ≤ factor n ^ times n * u

theorem lifted {u : ℕ} (hn : 65536 ≤ n) (ret : Budget n u) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (A : Matrix X X ℤ),
      Sound A n 1 ∧ Fintype.card X ≤ principal n ∧ (M n:ℤ) ≤ u*|A.det| := by
  obtain ⟨A,b,nz,df,dm,r,l⟩ := Ten.joint hn
  have inv : Aᵀ.det ≠ 0 := by rw [det_transpose];exact nz
  have s : Sound A n (Ten.deficit n) :=
    ⟨by simp,b,nz,⟨initial_distance b nz r,initial_distance (fun i j => b j i) inv l⟩,df⟩
  obtain ⟨Y,fi,de,B,h,c,sz⟩ := reduced hn s (Fintype.card_fin _)
  refine ⟨Y,fi,de,B,h,c,?_⟩
  have ma : (M n:ℝ) ≤ 2*(n:ℝ)^10*volume A := by unfold Amplify.volume;exact_mod_cast dm
  have e : (M n:ℝ) ≤ (u:ℝ)*volume B := by
    unfold Budget at ret
    linarith only [ma,mul_le_mul_of_nonneg_right ret (Amplify.volume_pos nz).le,
      mul_le_mul_of_nonneg_left sz (Nat.cast_nonneg (α:=ℝ) u)]
  unfold Amplify.volume at e
  exact_mod_cast e

end
end BD.Optim.Drive
