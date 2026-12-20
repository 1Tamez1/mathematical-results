import Constants.FrameAxes

/-! Two short columns suffice after reduction to defect one. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

lemma tame_count (hn : 8192 ≤ n) (h : Tame A n d)
    (hi : 20*Fintype.card X ≤ 21*n) : 25*(divisors A.det).card ≤ 21*n := by
  have := binary_divisors h.binary ((by omega : 4096 ≤ n).trans h.low)
  omega

lemma ray_scale {k : ℕ} {t : ℝ} (t0 : 0 < t) (hn : (n:ℝ) ≤ t^2*(3*k+1)) :
    √(n:ℝ)*(1/√(3*k+1:ℝ)) ≤ t := by
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact le_of_sq_le_sq (by rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]; exact hn)
    (by positivity)

lemma missing_prime (p : Nat.Primes) : p ∈ divisors A.det → A.det ≠ 0 → 0 < defect A p :=
  fun hp nz => defect_positive.mpr ((mem_divisors nz).mp hp)

theorem short_columns (hn : 8192 ≤ n) (h : Tame A n 1)
    (hi : 20*Fintype.card X ≤ 21*n) :
    ∃ C : Matrix X Bool ℤ, (∀ i j, |C i j| ≤ 40) ∧
      PrimRows (BD.start A C) (topSet X Bool) := by
  let S := divisors A.det
  let bad (p) (z : Seeds X 80 × Seeds X 80) := loses Aᵀ p z.1 ∧ loses Aᵀ p z.2
  let k := 40*(n/48)
  let y := 1/√(3*k+1:ℝ)
  have pay : pr (fun z => ∃ p ∈ S, bad p z) < 1 := by
    have ry : √(n:ℝ)*y ≤ 0.64 := by
      apply ray_scale (by norm_num)
      have t : 10000*(n:ℝ) ≤ 4096*(3*(k:ℝ)+1) := by
        exact_mod_cast (show 10000*n ≤ 4096*(3*k+1) by unfold k; omega)
      linarith
    have sum := aggregate hn (tame_count hn h hi) 0 (show 0 ≤ y by unfold y; positivity) ry
    apply lt_of_le_of_lt _ (show mass 0 0.64 < 1 by norm_num [mass,quad])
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
  obtain ⟨z,ok⟩ := pr_exists pay
  let C : Matrix X Bool ℤ := of (fun i j => if j then signal z.1 i else signal z.2 i)
  refine ⟨C,?_,start_prim _ ?_⟩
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
  exact ok ⟨p,dv,sub' (row_in _ Cᵀ true),sub' (row_in _ Cᵀ false)⟩

end
end BD.Optim
