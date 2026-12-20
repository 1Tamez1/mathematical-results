import Constants.Blend

/-! Selection without independence between primes. Only their separate
expected prices, weighted by the local determinant, enter this inequality. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

variable {Ω I : Type} [Fintype Ω] (μ : Law Ω) (D : Ω → ℝ)

def flat (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  mass _ := (Fintype.card Ω : ℝ)⁻¹
  nn _ := by positivity
  total := by simp [Fintype.card_ne_zero]

lemma flat_eq [Nonempty Ω] (f : Ω → ℝ) : (flat Ω).E f = 𝔼 w, f w := by
  simp only [Law.E,flat,Fintype.expect_eq_sum_div_card,←mul_sum,div_eq_inv_mul]

lemma price_bound (P : Ω → Prop) {l h u : ℝ} (m : l ≤ h)
    (rare : μ.E (fun w => D w * flag (P w)) ≤ u * μ.E D) :
    μ.E (fun w => D w * (if P w then h else l)) ≤ μ.E D * blend u l h := by
  have eq (w : Ω) : D w * (if P w then h else l) =
      l * D w + (h-l) * (D w * flag (P w)) := by
    by_cases hw : P w <;> simp [hw,flag] <;> ring
  simp_rw [eq]
  rw [μ.add,μ.factor,μ.factor]
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left rare (sub_nonneg.mpr m)]

lemma weighted_choice [Nonempty Ω] (S : Finset I) (P : I → Ω → ℝ) (L : I → ℝ) (U : ℝ)
    (bound : ∀ i ∈ S, μ.E (fun w => D w * P i w) ≤ μ.E D * L i) :
    ∃ w, μ.E D * (U-∑ i ∈ S, L i) ≤ D w * (U-∑ i ∈ S, P i w) := by
  let score w := D w * (U-∑ i ∈ S, P i w)
  obtain ⟨w,_,best⟩ := exists_max_image univ score univ_nonempty
  refine ⟨w,le_trans ?_ ((μ.mono (f:=score) (g:=fun _ => score w)
    (fun z => best z (mem_univ _))).trans (μ.const _).le)⟩
  let F (i : I) (w : Ω) := D w * P i w
  have h : μ.E (fun w => ∑ i ∈ S, F i w) ≤ μ.E D * ∑ i ∈ S, L i := by
    rw [law_sum μ S F,mul_sum]
    exact sum_le_sum bound
  have eq : μ.E score + μ.E (fun w => ∑ i ∈ S, F i w) = U * μ.E D := by
    rw [←μ.add,←μ.factor]
    congr 1
    ext z
    unfold score F
    rw [←mul_sum];ring
  linarith only [h,eq]

lemma payoff_positive {x y z : ℝ} (hx : 0 ≤ x) (h : 0 < x * (y-z)) :
    0 < x ∧ z < y := by
  rcases mul_pos_iff.mp h with e|e
  · exact ⟨e.1,sub_pos.mp e.2⟩
  exact False.elim (hx.not_gt e.1)

end
end BD.Optim.Amplify
