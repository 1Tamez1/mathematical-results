import Constants.TiltedFresh
import Constants.TiltedRow

/-! Simultaneous avoidance at every prime of defect at least nine. -/
namespace BD.Optim.Lift
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

def forbidden (A : Matrix X X ℤ) (n : ℕ) (w : X → Bool) :=
  ¬Fresh Aᵀ (protectedWidth n) (vecBit w) ∨ ∃ p : Nat.Primes, 9 ≤ defect A p ∧
    vec (PF p) (vecBit w) ∈ rspace (PF p) A

def active (A : Matrix X X ℤ) := (divisors A.det).filter (fun p => 9 ≤ defect A p)

lemma active_size (hi : 20*Fintype.card X ≤ 21*n) (b : Binary A) :
    40*(active A).card ≤ 21*n := by
  have t := Flex.divisor_half b
  have u : (active A).card ≤ (divisors A.det).card := card_filter_le _ _
  omega

lemma sum_risk (nz : A.det ≠ 0) (n : ℕ) {wgt : (X → Bool) → ℝ}
    (pos : ∀ w, 0 ≤ wgt w) :
    (𝔼 w, wgt w * flag (forbidden A n w)) ≤
      (𝔼 w, wgt w * flag (¬Fresh Aᵀ (protectedWidth n) (vecBit w))) +
      ∑ p ∈ active A, 𝔼 w, wgt w * flag (vec (PF p) (vecBit w) ∈ rspace (PF p) A) := by
  rw [←expect_sum_comm,←expect_add_distrib]
  apply expect_le_expect
  intro w _
  rw [←mul_sum,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (pos w)
  by_cases f : forbidden A n w
  · rcases f with old|⟨p,hp,h⟩
    · exact (flag_mono (fun _ => old)).trans (le_add_of_nonneg_right
        (sum_nonneg fun _ _ => flag_nn _))
    apply le_add_of_nonneg_of_le (flag_nn _)
    have mem : p ∈ active A := mem_filter.mpr
      ⟨(mem_divisors nz).mpr (defect_positive.mp (by omega)),hp⟩
    exact (flag_mono (fun _ => h)).trans (single_le_sum
      (f:=fun p => flag (vec (PF p) (vecBit w) ∈ rspace (PF p) A)) (fun _ _ => flag_nn _) mem)
  rw [flag_not _ f]
  exact add_nonneg (flag_nn _) (sum_nonneg fun _ _ => flag_nn _)

theorem tilted_nine (hn : 65536 ≤ n) (lo : n ≤ Fintype.card X)
    (hi : 20*Fintype.card X ≤ 21*n) (b : Binary A) (nz : A.det ≠ 0)
    (dist : Robust A (protectedWidth n)) (x : X → ℤ) (bx : ∀ i, Bit (x i)) :
    tilted x (forbidden A n) ≤ 0.016 := by
  have r := Fast.aggregate hn (active_size hi b) 7 (by unfold tailLoss;positivity) (tail_scale hn)
  apply (sum_risk nz n (rho_nn x)).trans
  refine le_trans (add_le_add (biased_fresh bx hn lo (A:=Aᵀ) (fun i j => b j i)) (le_trans ?_ r)) ?_
  · apply sum_le_sum
    intro p hp
    exact tilted_hit bx dist p (mem_filter.mp hp).2 (by decide)
      (by omega : 0 < n/1152) (by unfold protectedWidth;omega)
  norm_num [Fast.mass,quad]

theorem fair_nine (hn : 65536 ≤ n) (lo : n ≤ Fintype.card X)
    (hi : 20*Fintype.card X ≤ 21*n) (b : Binary A) (nz : A.det ≠ 0)
    (dist : Robust A (protectedWidth n)) : pr (forbidden A n) ≤ 0.01 := by
  have r := Fast.aggregate hn (active_size hi b) (T:=14) (y:=1/√(3*↑(n/576:ℕ)+1:ℝ))
    7 (by positivity) (by
      rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
      exact_mod_cast (show n ≤ 14^2*(3*(n/576)+1) by omega))
  have a := sum_risk nz n (wgt:=fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at a
  apply a.trans
  have fresh : pr (fun w => ¬Fresh Aᵀ (protectedWidth n) (vecBit w)) ≤ 1/4096 := by
    rw [bit_pr (fun v => ¬Fresh Aᵀ (protectedWidth n) v)]
    exact Fast.fresh_bits hn lo (by decide : 0 < 1) (by decide) (fun i j => b j i)
  refine le_trans (add_le_add fresh (le_trans ?_ r)) ?_
  · apply sum_le_sum
    intro p hp
    change pr (fun w => vec (PF p) (vecBit w) ∈ rspace (PF p) A) ≤ _
    rw [bit_pr (fun v => vec (PF p) v ∈ rspace (PF p) A)]
    exact robust_hit dist p (mem_filter.mp hp).2 (by decide)
      (by omega : 0 < 2*(n/576)) (by unfold protectedWidth;omega) (by simp)
  norm_num [Fast.mass,quad]

end
end BD.Optim.Lift
