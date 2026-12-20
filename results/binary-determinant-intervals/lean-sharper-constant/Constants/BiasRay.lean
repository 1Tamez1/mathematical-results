import Constants.Bias

/-! The exact modulus of the characteristic function at flip rate one tenth. -/
namespace BD.Optim.Drive
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped ComplexConjugate Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {p : ℕ} [Fact p.Prime] {x : X → ℤ}


def tailRay (v : ZMod p) := √(16/25+9/25*ray v^2)
lemma tailRay_nn (v : ZMod p) : 0 ≤ tailRay v := sqrt_nonneg _

lemma tailRay_le (v : ZMod p) : tailRay v ≤ 1 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨zero_le_one,by nlinarith [ray_le v,ray_nn v]⟩

lemma one_tilt {t : ℤ} (b : Bit t) (v : ZMod p) :
    ‖𝔼 w, (likelihood t w:ℂ) * phase ((token w:ZMod p)*v)‖ ≤ tailRay v := by
  apply le_of_eq
  apply (sq_eq_sq₀ (norm_nonneg _) (tailRay_nn v)).mp
  rw [tailRay,sq_sqrt (by positivity)]
  apply Complex.ofReal_injective
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_pow,ray_square]
  have id : phase v * phase (-v) = 1 := by rw [←phase_add,add_neg_cancel,phase_zero]
  have c : conj (phase v) = phase (-v) := by
    apply mul_left_cancel₀ (show phase v ≠ 0 by intro h; rw [h,zero_mul] at id; exact zero_ne_one id)
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,id]; norm_num
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
  rcases b with h|h <;> norm_num [h,likelihood,token,c,map_ofNat]
  · linear_combination ((-17-9*phase v)/100)*id
  linear_combination ((63-9*phase v)/100)*id

lemma tilted_product (b : ∀ i, Bit (x i)) (v : X → ZMod p) :
    ‖𝔼 w, (rho x w:ℂ) * phase (vec (ZMod p) (vecBit w) ⬝ᵥ v)‖ ≤ ∏ i, tailRay (v i) := by
  simp only [dotProduct,vec,vecBit,phase_sum,rho,Complex.ofReal_prod,←prod_mul_distrib]
  rw [phase_product (fun i w => (likelihood (x i) w:ℂ)*phase ((token w:ZMod p)*v i)),
    norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => one_tilt (b i) _


lemma power_compare {t : ℝ} (p : 0 ≤ t) (u : t ≤ 1) (k : ℕ) :
    (√(16/25+9/25*t^2))^(6*k) ≤ t^(2*k)+(4/5:ℝ)^k := by
  let a := 16/25+9/25*t^2
  rw [show 6*k = 2*(3*k) by omega,pow_mul,sq_sqrt (by positivity),pow_mul,pow_mul]
  have pos : 0 ≤ a := by unfold a;positivity
  rcases le_total (t^2) (4/5) with h|h
  · have cmp : a ≤ 116/125 := by unfold a;linarith
    apply le_add_of_nonneg_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ pos cmp 3).trans (by norm_num)) _
  have low : 116/125 ≤ a := by unfold a;linarith
  have cmp : 1 ≤ 9/25*(1+a+a^2) := by nlinarith
  have hi : t^2 ≤ 1 := by nlinarith
  have e : a^3 ≤ t^2 := by
    have q := mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr hi)
    unfold a at *
    linarith
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) e _) (by positivity)

lemma tilt_moment (k : ℕ) :
    (𝔼 v : ZMod p, tailRay v ^ (6*k)) ≤ 1/(p:ℝ) + (1/√(3*k+1:ℝ) + (4/5:ℝ)^k) := by
  apply (expect_le_expect (s:=univ) (fun v _ => power_compare (ray_nn v) (ray_le v) k)).trans
  rw [expect_add_distrib,Fintype.expect_const,←add_assoc]
  exact add_le_add (ray_bound k) le_rfl

end
end BD.Optim.Drive
