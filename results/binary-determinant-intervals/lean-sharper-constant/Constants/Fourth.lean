import Constants.BorderMean
import Constants.TenOrder

/-! A fourth moment bound with the constant term allowed in the bit form. -/
namespace BD.Optim.Lift
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

def reverseBit (i : X) (w : X → Bool) := Function.update w i (!w i)

lemma rev_invol (i : X) : Function.Involutive (reverseBit i) := by
  intro w
  simp [reverseBit]

lemma exchange (i : X) (f : (X → Bool) → ℝ) :
    (𝔼 w, f (reverseBit i w)) = 𝔼 w, f w :=
  Fintype.expect_equiv ⟨reverseBit i,reverseBit i,rev_invol i,rev_invol i⟩ _ _ (fun _ => rfl)

def formsum (c : ℝ) (u : X → ℝ) (s : Finset X) (w : X → Bool) :=
  c + ∑ i ∈ s, u i * (token (w i):ℝ)

lemma even_pair {i : X} {s : Finset X} (hi : i ∉ s) (c : ℝ) (u : X → ℝ)
    (w : X → Bool) (k : ℕ) :
    (formsum c u (insert i s) w)^k + (formsum c u (insert i s) (reverseBit i w))^k =
    (formsum (c+u i/2) u s w - u i/2)^k + (formsum (c+u i/2) u s w + u i/2)^k := by
  have rest : (∑ j ∈ s, u j * (token (reverseBit i w j):ℝ)) =
      ∑ j ∈ s, u j * (token (w j):ℝ) := by
    refine sum_congr rfl fun j hj => ?_
    rw [reverseBit,Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
  unfold formsum;rw [sum_insert hi,sum_insert hi,rest]
  have e : reverseBit i w i = !w i := Function.update_self _ _ _
  rw [e];cases w i <;> simp [token] <;> ring

lemma fourth_sum (u : X → ℝ) (s : Finset X) (c : ℝ) :
    (𝔼 w, (formsum c u s w)^4) ≤ 3*(𝔼 w, (formsum c u s w)^2)^2 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp [formsum];nlinarith [sq_nonneg (c^2)]
  | @insert i s hi ih =>
    let f := formsum c u (insert i s)
    let g := formsum (c+u i/2) u s
    let x := u i/2
    have e (k : ℕ) (H : ℝ → ℝ)
        (eq : ∀ t, (t-x)^k+(t+x)^k = 2*H t) :
        (𝔼 w, f w ^ k) = 𝔼 w, H (g w) := by
      have hh : (𝔼 w, f w ^ k) + (𝔼 w, f w ^ k) = 2 * 𝔼 w, H (g w) := by
        conv_lhs => rhs; rw [←exchange i]
        rw [←expect_add_distrib,mul_expect]
        apply expect_congr rfl
        intro w _
        exact (even_pair hi c u w k).trans (eq _)
      linarith
    have a := e 2 (fun t => t^2+x^2) (fun _ => by ring)
    have b := e 4 (fun t => t^4+(6*x^2)*t^2+x^4) (fun _ => by ring)
    rw [expect_add_distrib,Fintype.expect_const] at a
    rw [expect_add_distrib,expect_add_distrib,←mul_expect,Fintype.expect_const] at b
    change (𝔼 w, (f w)^4) ≤ 3*(𝔼 w, (f w)^2)^2
    rw [a,b]
    have v : (𝔼 w, (g w)^4) ≤ 3*(𝔼 w, (g w)^2)^2 := ih _
    linarith only [v,sq_nonneg (x^2)]

theorem fourth {f : (X → Bool) → ℝ} (hf : Form f) :
    (𝔼 w, f w^4) ≤ 3*(𝔼 w, f w^2)^2 := by
  obtain ⟨c,u,h⟩ := hf
  have e : f = formsum c u univ := funext h
  rw [e];exact fourth_sum _ _ _

end
end BD.Optim.Lift
