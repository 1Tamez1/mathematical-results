import Constants.Tilted

/-! A biased bit is a mixture of a fair bit and a point mass. -/
namespace BD.Optim.Lift
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {p : ℕ} [Fact p.Prime] {x : X → ℤ}

def tailRay (v : ZMod p) := 1/4 + 3/4*ray v
lemma tailRay_nn (v : ZMod p) : 0 ≤ tailRay v := by
  unfold tailRay;linarith [ray_nn v]

lemma tailRay_le (v : ZMod p) : tailRay v ≤ 1 := by
  unfold tailRay;linarith [ray_le v]

lemma one_tilt {t : ℤ} (b : Bit t) (v : ZMod p) :
    ‖𝔼 w, (likelihood t w:ℂ) * phase ((token w:ZMod p)*v)‖ ≤ tailRay v := by
  have e : (𝔼 w, (likelihood t w:ℂ) * phase ((token w:ZMod p)*v)) =
      (1/4:ℂ)*phase ((t:ZMod p)*v) + 3/4*((1+phase v)/2) := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
    rcases b with h|h <;> norm_num [h,likelihood,token] <;> ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,phase_norm,tailRay,ray]
  norm_num

lemma tilted_product (b : ∀ i, Bit (x i)) (v : X → ZMod p) :
    ‖𝔼 w, (rho x w:ℂ) * phase (vec (ZMod p) (vecBit w) ⬝ᵥ v)‖ ≤ ∏ i, tailRay (v i) := by
  simp only [dotProduct,vec,vecBit,phase_sum,rho,Complex.ofReal_prod,←prod_mul_distrib]
  rw [phase_product (fun i w => (likelihood (x i) w:ℂ)*phase ((token w:ZMod p)*v i)),
    norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => one_tilt (b i) _

lemma power_compare {t : ℝ} (p : 0 ≤ t) (u : t ≤ 1) (k : ℕ) :
    (1/4+3/4*t)^(4*k) ≤ t^(2*k)+(1/3:ℝ)^(4*k) := by
  rcases le_total t (1/9) with h|h
  · exact (pow_le_pow_left₀ (by positivity) (show 1/4+3/4*t ≤ 1/3 by linarith) _).trans
      (le_add_of_nonneg_left (pow_nonneg p _))
  have a : (1/4+3/4*t)^2 ≤ t := by nlinarith
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [show 4*k = 2*(2*k) by omega,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) a _

lemma tilt_moment (k : ℕ) :
    (𝔼 v : ZMod p, tailRay v ^ (4*k)) ≤ 1/(p:ℝ) + (1/√(3*k+1:ℝ) + (1/3:ℝ)^(4*k)) := by
  apply (expect_le_expect (s:=univ) (fun v _ => power_compare (ray_nn v) (ray_le v) k)).trans
  rw [expect_add_distrib,Fintype.expect_const,←add_assoc]
  exact add_le_add (ray_bound k) le_rfl

end
end BD.Optim.Lift
