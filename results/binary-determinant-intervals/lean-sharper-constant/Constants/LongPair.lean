import Constants.SecondFresh

/-! Two small columns, fresh jointly and primitive with the old square. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

set_option maxHeartbeats 650000 in
theorem protected_columns (hn : 8192 ≤ n) (h : Tame A n 1)
    (hi : 20*Fintype.card X ≤ 21*n) :
    ∃ C : Matrix X Bool ℤ, (∀ i j, |C i j| ≤ 40) ∧
      Fresh A (firstWidth n) (Cᵀ true) ∧ Along A (Cᵀ true) (firstWidth n) (Cᵀ false) ∧
      PrimRows (BD.start A C) (topSet X Bool) := by
  let S := divisors A.det
  let bad (p) (z : Seeds X 80 × Seeds X 80) := loses Aᵀ p z.1 ∧ loses Aᵀ p z.2
  let k := 40*(n/48)
  let y := 1/√(3*k+1:ℝ)
  have pay : pr (fun z => ∃ p ∈ S, bad p z) ≤ 0.97 := by
    have ry : √(n:ℝ)*y ≤ 0.64 := by
      apply ray_scale (by norm_num)
      have t : 10000*(n:ℝ) ≤ 4096*(3*(k:ℝ)+1) := by
        exact_mod_cast (show 10000*n ≤ 4096*(3*k+1) by unfold k; omega)
      linarith
    have sum := aggregate hn (tame_count hn h hi) 0 (show 0 ≤ y by unfold y; positivity) ry
    apply le_trans _ (show mass 0 0.64 ≤ 0.97 by norm_num [mass,quad])
    apply le_trans _ sum
    apply (pr_union S bad (fun _ x => x)).trans
    apply sum_le_sum
    intro p hp
    have d : 1 ≤ defect Aᵀ p := by rw [defect_transpose];exact missing_prime p hp h.nz
    unfold bad
    rw [pr_both]
    apply pow_le_pow_left₀ (pr_nn _)
    simpa only [pow_one] using robust_hit (a:=80) (k:=k) h.dist.2 p d (by decide) (by omega : 0 < n/48)
      (by unfold firstWidth;omega) (by unfold k;omega)
  have lo := h.low
  have pow : (80+1)/2 ≤ 2^Fintype.card X := by
    exact (by decide : (80+1)/2 ≤ 2^6).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have bd (i j) := digit_bound (h.binary i j) (Fintype.card X)
  let rare (z : Seeds X 80 × Seeds X 80) :=
    ¬Fresh A (firstWidth n) (signal z.1) ∨ ¬Along A (signal z.1) (firstWidth n) (signal z.2)
  have pay' : pr rare ≤ 1/4096 + 1/4096 := by
    apply (pr_or (fun z : Seeds X 80 × Seeds X 80 => ¬Fresh A (firstWidth n) (signal z.1))
      (fun z => ¬Along A (signal z.1) (firstWidth n) (signal z.2))).trans
    apply add_le_add
    · rw [pr,avg_prod]
      simp only [Fintype.expect_const]
      exact fresh_bound (A:=A) (a:=80) (s:=n/48) (by omega) (by omega) (by decide) pow bd
    rw [pr,avg_prod]
    apply expect_le univ_nonempty
    intro w _
    have by' (i : X) : |signal w i| ≤ (2:ℤ)^Fintype.card X :=
      (digit_limits _).trans (by exact_mod_cast pow)
    exact along_bound (A:=A) (y:=signal w) (a:=80) (s:=n/48) by' (by omega) (by omega) (by decide) pow bd
  obtain ⟨z,ok⟩ := pr_exists (lt_of_le_of_lt ((pr_or _ _).trans (add_le_add pay pay')) (by norm_num))
  let C : Matrix X Bool ℤ := of (fun i j => if j then signal z.1 i else signal z.2 i)
  have pair : ¬rare z := fun e => ok (.inr e)
  unfold rare at pair
  push Not at pair
  refine ⟨C,?_,pair.1,pair.2,start_prim _ ?_⟩
  · intro i j
    cases j
    · exact digit_limits (z.2 i)
    exact digit_limits (z.1 i)
  intro p
  let V := rspace (PF p) Aᵀ
  let W := V ⊔ rspace (PF p) Cᵀ
  by_contra ne
  have top := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (show W ≠ ⊤ from ne))
  rw [finrank_top,finrank_pi] at top
  have sm : finrank (PF p) V ≤ finrank (PF p) W := finrank_mono le_sup_left
  have eq : finrank (PF p) V = (over (PF p) A).rank := col_width _ _
  have low := h.defic p
  unfold defect at low
  have dv : p ∈ S :=
    (mem_divisors h.nz).mpr (defect_positive.mp (by unfold defect;omega))
  have sub : W ≤ V := (Submodule.eq_of_le_of_finrank_le
    (show V ≤ W from le_sup_left) (by omega)).symm.le
  have sub' : rspace (PF p) Cᵀ ≤ V := le_sup_right.trans sub
  exact ok (.inl ⟨p,dv,sub' (row_in _ Cᵀ true),sub' (row_in _ Cᵀ false)⟩)

end
end BD.Optim
