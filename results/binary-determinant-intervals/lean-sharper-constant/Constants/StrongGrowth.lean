import Constants.MajorityBound

/-! A sharper one-step gain. The sign-border implementation follows
the module Proof.SignGrowth. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

theorem majority_column (A : RealSquare n) (s : ∀ i j, A i j ^ 2 = 1)
    (u : IsUnit A.det) (hn : 100 ≤ n) :
    ∃ w : Fin n → Bool, 0.795 * √(n:ℝ) ≤ ∑ i, |A⁻¹ i ⬝ᵥ (spin ∘ w)| := by
  let f := fun w : Fin n → Bool => ∑ i, |A⁻¹ i ⬝ᵥ (spin ∘ w)|
  obtain ⟨w,_,best⟩ := exists_max_image univ f univ_nonempty
  have cmp (i : Fin n) : influence n ≤ 𝔼 w : Fin n → Bool, |A⁻¹ i ⬝ᵥ (spin ∘ w)| := by
    let v := fun j => decide (A j i = 1)
    have t : spin ∘ v = fun j => A j i := by
      ext j
      rcases sq_eq_one_iff.mp (s j i) with e|e <;> norm_num [v,spin,e]
    have eq : A⁻¹ i ⬝ᵥ (spin ∘ v) = 1 := by
      rw [t]
      change (A⁻¹ * A) i i = _
      rw [A.nonsing_inv_mul u,one_apply_eq]
    simpa only [eq,mul_one,Fintype.card_fin] using majorant v (A⁻¹ i)
  refine ⟨w,le_trans ?_ (expect_le univ_nonempty best)⟩
  unfold f
  rw [expect_sum_comm]
  apply le_trans _ (sum_le_sum (s:=univ) (fun i _ => cmp i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact influence_lower hn

theorem grow_majority {A : Square n} (s : Sign A) (p : A.det ≠ 0) (hn : 100 ≤ n) :
    (A.det.natAbs:ℝ) * (1 + 0.795 * √(n:ℝ)) ≤ signMax (n+1) := by
  let H := A.map (Int.castRingHom ℝ)
  have he : H.det = (A.det:ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have u : IsUnit H.det := isUnit_iff_ne_zero.mpr (by rw [he]; exact_mod_cast p)
  have b (i j : Fin n) : H i j ^ 2 = 1 := by
    rcases s i j with h|h <;> simp [H,h]
  obtain ⟨w,hw⟩ := majority_column H b u (by exact_mod_cast hn)
  let x := spin ∘ w
  let y := H⁻¹ *ᵥ x
  let B : Matrix (Fin n) Unit ℤ := of fun i _ => if w i then 1 else -1
  let C : Matrix Unit (Fin n) ℤ := of fun _ i => signInt (y i)
  let D : Matrix Unit Unit ℤ := of fun _ _ => -1
  let T := fromBlocks A B C D
  have st : Sign T := by
    rintro (i|i) (j|j)
    · exact s i j
    · simp [T,B]
    · exact int_sign _
    exact Or.inr rfl
  have eq : |(T.det:ℝ)| = |H.det| * (1 + ∑ i, |y i|) := by
    have et : (T.det:ℝ) = (T.map (Int.castRingHom ℝ)).det := (Int.castRingHom ℝ).map_det T
    rw [et]
    unfold T
    rw [fromBlocks_map]
    have eb : B.map (Int.castRingHom ℝ) = of (fun i (_ : Unit) => x i) := by
      ext i j; simp [B,x,spin]
    have ed : D.map (Int.castRingHom ℝ) = of (fun (_ _ : Unit) => (-1:ℝ)) := by
      ext; simp [D]
    rw [eb,ed]
    exact schur_gain H u x
  have t := sign_transport (n:=n+1) st (by simp)
  have bound : |(T.det:ℝ)| ≤ signMax (n+1) := by
    rw [← Int.cast_abs,← Int.cast_natAbs]; exact_mod_cast t
  rw [Int.cast_natAbs,Int.cast_abs,←he]
  rw [eq] at bound
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (abs_nonneg _)) bound

theorem majority_sign_growth (hn : 100 ≤ n) :
    (signMax n:ℝ) * (1 + 0.795 * √(n:ℝ)) ≤ signMax (n+1) := by
  obtain ⟨A,s,m⟩ := sign_maximizer n
  have nz : A.det ≠ 0 := by
    intro h
    have v := signMax_pos (n:=n) (by omega)
    rw [←m,h] at v
    exact (lt_irrefl _ v)
  rw [←m]
  exact grow_majority s nz hn

lemma majority_growth (h : 99 ≤ n) :
    (M n:ℝ) * ((1+0.795 * √((n:ℝ)+1))/2) ≤ M (n+1) := by
  have t := majority_sign_growth (n:=n+1) (by omega)
  rw [sign_binary,sign_binary,pow_succ] at t
  push_cast at t
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n*2)
  convert t using 1
  ring


end
end BD.Optim
