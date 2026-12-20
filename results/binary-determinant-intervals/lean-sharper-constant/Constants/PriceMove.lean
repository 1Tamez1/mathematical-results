import Constants.Levy

/-! Average over the two lines and then the available corners.
Each move is chosen before any later move, using its backward price. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {d e T L Z G J N C R : ℕ}
variable {r : Rule} {l : List Rule}

def tollAt (r : Rule) (R : ℕ) (l : List Rule) (p : ℕ) := (up r p (back p R l).1).2

lemma reserve_step (r : Rule) (N C R : ℕ) (l : List Rule) :
    reserve N C R (r::l) = reserve N C R l + levy N C (tollAt r R l) :=
  levy_add (fun p => (back p R l).2) (tollAt r R l) N C

theorem pair_mean (b : Binary A) (nz : A.det ≠ 0) (h : Priced C r) (s : Path C l) (hr : 1 ≤ R)
    (p : Nat.Primes) (pd : 0 < defect A p)
    {f : Seed X r → Fin r.Z → ℤ} (sc : ∀ w, Scatters (f w)) :
    (𝔼 w, 𝔼 i,
      (panel (min p.val C) R l (defect (move A (r:=r) w (f w i)) p) : ℝ)) ≤
      (↑(panel (min p.val C) R (r::l) (defect A p) + tollAt r R l (min p.val C):ℕ):ℝ) := by
  haveI : NeZero r.T := ⟨h.1.Tpos.ne'⟩
  haveI : NeZero r.Z := ⟨h.1.Zpos.ne'⟩
  let k := min p.val C
  let d := defect A p
  let W := (back k R l).1
  let V (t : ℕ) : ℝ := panel k R l t
  have vw : ValidRow W := back_valid hr (fun j hj => (s j hj).1) _
  have mv : Monotone V := fun i j ij => Nat.cast_le.mpr (vw.mono ij)
  have left : pr (clash r.T A p) ≤ value r.T k d ^ d :=
    value_clash b nz p le_rfl (min_le_left _ _) (cap_risk p h.2.1)
  have right : pr (clash r.T Aᵀ p) ≤ value r.T k d ^ d :=
    value_clash (A:=Aᵀ) (fun i j => b j i) (by rwa [det_transpose]) p
      (defect_transpose _ _).ge (min_le_left _ _) (cap_risk p h.2.1)
  apply (expect_le_expect (s:=univ) (fun w _ =>
    corner_avg (A:=A) (r:=r) w p (sc w) V mv)).trans
  rw [mix_expect,←cap_risk p h.2.2]
  apply (mix_bound (pr_nn _) (pr_nn _) (risk_nonneg _ _) left right
    (pow_le_one₀ (value_nn _ _ _) (value_le h.1.Tpos))
    (mv (Nat.sub_le d 1)) (mv (Nat.le_succ d))).trans
  have u := transition_upper (p:=k) (d:=d) (l:=atLevel W (d-1)) h.1
    (vw.mono (Nat.le_succ d))
  apply u.trans
  exact Nat.cast_le.mpr (vw.pay h.1 k pd)

lemma minimum_avg {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]
    (f : Ω → I → ℕ) (n : ℕ) (bound : (𝔼 w, 𝔼 i, (f w i:ℝ)) ≤ n) :
    ∃ w i, f w i ≤ n := by
  by_contra! h
  have lo : (↑(n+1:ℕ):ℝ) ≤ 𝔼 w, 𝔼 i, (f w i:ℝ) := by
    apply le_expect univ_nonempty
    intro w _
    exact le_expect univ_nonempty (fun i _ => by exact_mod_cast (h w i))
  have := Nat.cast_le (α:=ℝ) |>.mp (lo.trans bound)
  omega

theorem path_choice (h : Priced C r) (s : Path C l) (hr : 1 ≤ R)
    (b : Binary A) (nz : A.det ≠ 0) (size : Fintype.card X ≤ N)
    {f : Seed X r → Fin r.Z → ℤ} (sc : ∀ w, Scatters (f w)) :
    ∃ w i, (∑ p ∈ divisors A.det,
        panel (min p.val C) R l (defect (move A (r:=r) w (f w i)) p)) ≤
      exposure A C R (r::l) + levy N C (tollAt r R l) := by
  haveI : NeZero r.T := ⟨h.1.Tpos.ne'⟩
  haveI : NeZero r.Z := ⟨h.1.Zpos.ne'⟩
  apply minimum_avg (fun w i => ∑ p ∈ divisors A.det,
    panel (min p.val C) R l (defect (move A (r:=r) w (f w i)) p))
  simp only [Nat.cast_sum,expect_sum_comm]
  apply (sum_le_sum (s:=divisors A.det)
    (fun p hp => pair_mean b nz h s hr p (defect_positive.mpr ((mem_divisors nz).mp hp)) sc)).trans
  rw [←Nat.cast_sum,Nat.cast_le,sum_add_distrib]
  exact Nat.add_le_add_left (levy_ok (divisors A.det) N C ((divisor_half b).trans size)
    (tollAt r R l)) _

end
end BD.Optim.Flex
