import Constants.GoodColumn

/-! Leave the corner fixed. Each old bit is flipped with probability 1/10.
The density relative to counting measure is a product. -/
namespace BD.Optim.Drive
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

def likelihood (x : ℤ) (b : Bool) : ℝ := if token b = x then 9/5 else 1/5

def rho (x : X → ℤ) (w : X → Bool) := ∏ i, likelihood (x i) (w i)

lemma rho_nn (x : X → ℤ) (w : X → Bool) : 0 ≤ rho x w := by
  apply prod_nonneg;intro i _;unfold likelihood;split <;> norm_num

def tilted (x : X → ℤ) (P : (X → Bool) → Prop) := 𝔼 w, rho x w * flag (P w)

lemma tilted_le {x : X → ℤ} {P Q : (X → Bool) → Prop} (h : ∀ w, P w → Q w) :
    tilted x P ≤ tilted x Q := expect_le_expect fun w _ =>
  mul_le_mul_of_nonneg_left (flag_mono (h w)) (rho_nn _ _)

lemma prob2 (f : Bool → ℝ) : (𝔼 b, f b) = (f true + f false)/2 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool];simp

lemma ik {x : ℤ} (b : Bit x) : (𝔼 w, likelihood x w) = 1 := by
  rw [prob2];rcases b with h|h <;> norm_num [h,likelihood,token]

lemma rho_one {x : X → ℤ} (b : ∀ i, Bit (x i)) : (𝔼 w, rho x w) = 1 := by
  unfold rho
  rw [independent_product (fun i w => likelihood (x i) w)]
  exact prod_eq_one fun i _ => ik (b i)

lemma rho_two {x : X → ℤ} (b : ∀ i, Bit (x i)) :
    (𝔼 w, rho x w ^ 2) = (41/25:ℝ)^Fintype.card X := by
  simp only [rho,←Finset.prod_pow]
  rw [independent_product (fun i w => likelihood (x i) w ^ 2)]
  have t (i : X) : (𝔼 w, likelihood (x i) w ^ 2) = 41/25 := by
    rw [prob2];rcases b i with h|h <;> norm_num [h,likelihood,token]
  simp only [t,prod_const,card_univ]

lemma tilted_cs {x : X → ℤ} (b : ∀ i, Bit (x i)) (P : (X → Bool) → Prop) :
    (tilted x P)^2 ≤ (41/25:ℝ)^Fintype.card X * pr P := by
  simpa only [abs_of_nonneg (rho_nn _ _),rho_two b,tilted] using Lift.cauchy_event (rho x) P

lemma rho_bit {x : X → ℤ} (b : ∀ i, Bit (x i)) (j : X) :
    (𝔼 w, rho x w * (vecBit w j:ℝ)) = 9/10*(x j:ℝ)+1/10*(1-(x j:ℝ)) := by
  let f (i : X) (w : Bool) := likelihood (x i) w * (if i=j then (token w:ℝ) else 1)
  have e (w : X → Bool) : rho x w * (vecBit w j:ℝ) = ∏ i, f i (w i) := by
    unfold f;rw [prod_mul_distrib];simp [rho,vecBit]
  simp_rw [e]
  rw [independent_product f,prod_eq_single j]
  · rw [prob2]
    rcases b j with h|h <;> norm_num [f,likelihood,token,h]
  · intro i _ ne
    simpa [f,ne] using ik (b i)
  simp

end
end BD.Optim.Drive
