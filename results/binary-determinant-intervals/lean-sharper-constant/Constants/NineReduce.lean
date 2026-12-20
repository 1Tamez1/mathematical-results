import Constants.NineStep
import Constants.AmpleBand

/-! Amplify up to defect nine, then use six ordinary bits and the two
small-ball steps already quantified for the shorter suffix. -/
namespace BD.Optim.Lift
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

lemma enough (hn : 65536 ≤ n) : 34 ≤ Ten.deficit n := by
  have b := Fast.base_log hn
  have w : 3.33 ≤ √(log (n:ℝ)) :=
    (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have e : (9:ℝ) < Ten.dial n := by linarith [(Ten.dial_estimates hn).1]
  have z : 9 < Ten.dial n := by exact_mod_cast e
  unfold Ten.deficit;omega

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

def times (n : ℕ) := Ten.deficit n - 9

theorem reduced (hn : 65536 ≤ n) (s : Sound A n (Ten.deficit n)) (hx : Fintype.card X = n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Sound B n 1 ∧ Fintype.card Y ≤ Ten.principal n ∧
        256 * factor n ^ times n * volume A ≤ volume B := by
  have gd := enough hn
  have hd := (Ten.deficit_bounds hn).2
  have gt : 9 + times n = Ten.deficit n := by unfold times;omega
  have ss : Sound A n (9+times n) := gt.symm ▸ s
  obtain ⟨X9,fi9,de9,B9,h9,c9,q9⟩ := descent hn (by omega) ss
  obtain ⟨X3,fi3,de3,B3,h3,c3,q3⟩ := Fast.high (t:=6) hn (by omega) h9
  obtain ⟨X2,fi2,de2,B2,h2,c2,q2⟩ := Fast.boost hn (e:=1) (by omega) h3 (by decide)
    (by decide) (Fast.band3 hn) codec_one (by decide) (by decide) (G:=1) (by decide)
  obtain ⟨X1,fi1,de1,B1,h1,c1,q1⟩ := Fast.boost hn (e:=0) (by omega) h2 (by decide)
    (by decide) (Fast.band2 hn) stage8 (by decide) (by decide) (G:=13) (by decide)
  refine ⟨X1,fi1,de1,B1,h1,by unfold Ten.principal;omega,?_⟩
  have q : (256:ℤ)*|B9.det| ≤ |B1.det| := by linarith only [q3,q2,q1]
  have v : 256 * volume B9 ≤ volume B1 := by unfold Amplify.volume;exact_mod_cast q
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left q9 (by norm_num : (0:ℝ)≤256)).trans v

def Budget (n m : ℕ) (u : ℕ) := (m:ℝ)^10 * (M n:ℝ) ≤
  128 * factor m ^ times m * u * (M m:ℝ)

theorem lifted {u : ℕ} (hm : 65536 ≤ m) (ret : Budget n m u) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (A : Matrix X X ℤ),
      Sound A m 1 ∧ Fintype.card X ≤ Ten.principal m ∧ (M n:ℤ) ≤ u*|A.det| := by
  obtain ⟨A,b,nz,df,dm,r,l⟩ := Ten.joint hm
  have inv : Aᵀ.det ≠ 0 := by rw [det_transpose];exact nz
  have s : Sound A m (Ten.deficit m) :=
    ⟨by simp,b,nz,⟨initial_distance b nz r,initial_distance (fun i j => b j i) inv l⟩,df⟩
  obtain ⟨Y,fi,de,B,h,c,sz⟩ := reduced hm s (Fintype.card_fin _)
  refine ⟨Y,fi,de,B,h,c,?_⟩
  have ma : (M m:ℝ) ≤ 2*(m:ℝ)^10*volume A := by unfold Amplify.volume;exact_mod_cast dm
  have e : (M n:ℝ) ≤ (u:ℝ)*volume B := by
    have mp := Fast.npos hm
    apply le_of_mul_le_mul_left _ (pow_pos mp 10)
    apply ret.trans
    have pos : 0 ≤ factor m := by unfold factor;positivity
    apply (mul_le_mul_of_nonneg_left ma
      (by positivity : 0 ≤ 128*factor m ^ times m*(u:ℝ))).trans
    linarith only [mul_le_mul_of_nonneg_left sz (by positivity : 0 ≤ (m:ℝ)^10*(u:ℝ))]
  unfold Amplify.volume at e
  exact_mod_cast e

end
end BD.Optim.Lift
