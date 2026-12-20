import Proof.PivotTest
import Proof.Rademacher
import Proof.GramBound

/-! The exact acceptance lower bound for distance conditioning in Appendix B.
Squared Euclidean distance is expressed pointwise for all members of the span. -/
namespace BD.Distance
open Finset Matrix Module Submodule Real
open scoped Classical BigOperators
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def reflect (X : Type) : (X → Bool) ≃ (X → Bool) where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv w := funext (fun i => Bool.not_not (w i))
  right_inv w := funext (fun i => Bool.not_not (w i))

lemma sign_pair (v : X → ℝ) (g : ℝ → ℝ) (a : ℝ) :
    (𝔼 w, (g (a+signedSum v univ w) + g (a-signedSum v univ w))) =
       2 * (𝔼 w, g (a+signedSum v univ w)) := by
  have e (w : X → Bool) : signedSum v univ (reflect X w) = -signedSum v univ w := by
    rw [signedSum,signedSum,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    change v i * spin (!(w i)) = -(v i * spin (w i))
    cases w i <;> simp [spin]
  rw [expect_add_distrib,two_mul]
  congr 1
  apply Fintype.expect_equiv (reflect X)
  intro w
  rw [e,sub_eq_add_neg]

theorem shifted_moments (v : X → ℝ) (a : ℝ) :
    let b := a^2 + ∑ i, v i^2
    (𝔼 w, (a+signedSum v univ w)^2) = b ∧
    (𝔼 w, (a+signedSum v univ w)^4) ≤ 3*b^2 := by
  have u := sign_pair v (fun z => z^2) a
  have t := sign_pair v (fun z => z^4) a
  have f (x : ℝ) : (a+x)^2+(a-x)^2 = 2*a^2 + 2*x^2 := by ring
  have g (x : ℝ) : (a+x)^4+(a-x)^4 = 2*a^4 + 12*a^2*x^2 + 2*x^4 := by ring
  obtain ⟨l,h⟩ := signed_moments v univ
  simp only [f,g,expect_add_distrib,←mul_expect,Fintype.expect_const,l] at u t
  dsimp only
  constructor
  · linarith only [u]
  linarith only [t,h,show 0 ≤ a^4 by positivity]

lemma positive_mass {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (b : ℝ)
    (hb : 0 < b) (two : (𝔼 w, f w ^ 2) = b) (four : (𝔼 w, f w ^ 4) ≤ 3*b^2) :
    1/12 ≤ pr (fun w => b/2 ≤ f w^2) := by
  have h (w) : 12*b*f w^2 ≤
      6*b^2 + 36*b^2*flag (b/2 ≤ f w^2) + f w^4 := by
    by_cases hw : b/2 ≤ f w^2
    · rw [flag_of _ hw]; nlinarith only [sq_nonneg (f w^2-6*b),sq_nonneg b]
    rw [flag_not _ hw]
    nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hw) hb.le,
      show 0 ≤ f w^4 by positivity]
  have d := expect_le_expect (s:=univ) (fun w _ => h w)
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,←mul_expect,←mul_expect,two] at d
  rw [pr]
  apply le_of_mul_le_mul_left _ (show 0 < 36*b^2 by positivity)
  linarith only [d,four]

def far (V : Submodule ℝ (X → ℝ)) (w : X → Bool) :=
  ∀ y ∈ V, 1/16 ≤ ∑ i, (vec ℝ (Fair.bitrow w) i-y i)^2

omit [DecidableEq X] in
lemma doubled (v : X → ℝ) (w : X → Bool) :
    (∑ i, v i) + signedSum v univ w = 2*(vec ℝ (Fair.bitrow w) ⬝ᵥ v) := by
  rw [signedSum,←sum_add_distrib,dotProduct,mul_sum]
  apply sum_congr rfl
  intro i _
  cases h : w i <;> simp [spin,vec,Fair.bitrow,h]
  ring

theorem distance_probability (V : Submodule ℝ (X → ℝ)) (lt : finrank ℝ V < Fintype.card X) :
    (1:ℝ)/12 ≤ pr (far V) := by
  obtain ⟨U,sz,t⟩ := Fair.annihilator V
  have ex : ∃ v ∈ U, v ≠ 0 := by
    by_contra! no
    have e : U = ⊥ := le_bot_iff.mp (fun v hv => by rw [no v hv]; exact zero_mem _)
    rw [e,finrank_bot] at sz
    omega
  obtain ⟨v,hv,nz⟩ := ex
  have pos : 0 < ∑ i, v i^2 := by
    simp_rw [sq]
    exact lt_of_le_of_ne (dot_self_nonneg v) (fun e => nz (zero_of_dot_self e.symm))
  let a := ∑ i, v i
  obtain ⟨lo,hi⟩ := shifted_moments v a
  apply (positive_mass _ _ (by positivity) lo hi).trans
  apply pr_mono
  intro w e y hy
  have eq : y ⬝ᵥ v = 0 := t v hv hy
  change ((∑ i, v i)^2 + ∑ i, v i^2)/2 ≤ ((∑ i, v i) + signedSum v univ w)^2 at e
  rw [doubled] at e
  let x := vec ℝ (Fair.bitrow w)
  have bd := sum_mul_sq_le_sq_mul_sq univ (x-y) v
  change ((x-y) ⬝ᵥ v)^2 ≤ _ at bd
  rw [sub_dotProduct,eq,sub_zero] at bd
  apply le_of_mul_le_mul_right _ pos
  change 1/16*(∑ i, v i^2) ≤ (∑ i, ((x-y) i)^2) * ∑ i, v i^2
  change _ ≤ (2*(x ⬝ᵥ v))^2 at e
  linarith only [e,bd,sq_nonneg (∑ i, v i),pos]

end
end BD.Distance
