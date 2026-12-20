import Presentation.Gram
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Quadratic characters yield both kinds of Paley matrix.
The core calculation is a change of variable in a finite sum. -/
namespace BD.Optim.Radix
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma correlation (odd : ringChar F ≠ 2) {i j : F} (ne : i ≠ j) :
    (∑ x : F, quadraticChar F (x-i)*quadraticChar F (x-j)) = -1 := by
  let f (x : F) := 1 + (j-i) * (x-j)⁻¹
  have inj : Function.Injective f := by
    intro x y e
    unfold f at e
    exact sub_left_inj.mp (inv_injective (mul_left_cancel₀ (sub_ne_zero.mpr ne.symm)
      (add_left_cancel e)))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have tr (x : F) : quadraticChar F (e x) =
      quadraticChar F (x-i)*quadraticChar F (x-j) + (if x=j then 1 else 0) := by
    change quadraticChar F (f x) = _
    by_cases h : x=j
    · simp [f,h]
    have t : f x * (x-j) = x-i := by
      unfold f;rw [add_mul,mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr h)]
      ring
    rw [if_neg h,add_zero,←t,map_mul,mul_assoc,←pow_two,
      quadraticChar_sq_one (sub_ne_zero.mpr h),mul_one]
  have r := e.sum_comp (quadraticChar F)
  simp only [tr,sum_add_distrib,quadraticChar_sum_zero odd] at r
  simpa using (eq_neg_of_add_eq_zero_left (by simpa using r :
    (∑ x : F, quadraticChar F (x-i)*quadraticChar F (x-j)) + 1 = 0))

def conference (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Option F → Option F → ℤ
  | none, none => 0
  | some _, none => 1
  | none, some _ => quadraticChar F (-1)
  | some x, some y => quadraticChar F (x-y)

lemma conf_sym (i j : Option F) :
    conference F j i = quadraticChar F (-1) * conference F i j := by
  cases i <;> cases j <;> simp only [conference,mul_zero,mul_one]
  · rw [←pow_two,quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]
  rw [←map_mul,neg_one_mul,neg_sub]

lemma conf_eq (i : Option F) : conference F i i = 0 := by
  cases i <;> simp [conference]

lemma conf_sign {i j : Option F} (ne : i ≠ j) :
    conference F i j = 1 ∨ conference F i j = -1 := by
  cases i <;> cases j
  · contradiction
  · exact quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero)
  · exact Or.inl rfl
  exact quadraticChar_dichotomy (sub_ne_zero.mpr (fun h => ne (by rw [h])))

lemma conf_zero (odd : ringChar F ≠ 2) (j : F) :
    (∑ x : F, quadraticChar F (x-j)) = 0 := by
  exact ((Equiv.subRight j).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero odd)

lemma conf_dot (odd : ringChar F ≠ 2) (i j : Option F) :
    (∑ r, conference F r i * conference F r j) =
      if i=j then (Fintype.card F:ℤ) else 0 := by
  by_cases eq : i = j
  · subst j
    have u (r : Option F) :
        conference F r i * conference F r i = 1 - if r=i then 1 else 0 := by
      by_cases ne : r=i
      · simp [ne,conf_eq]
      rcases conf_sign ne with h|h <;> simp [h,ne]
    simp [u,sum_sub_distrib]
  rw [if_neg eq]
  cases i with
  | none =>
    cases j with
    | none => contradiction
    | some j => simp [Fintype.sum_option,conference];exact conf_zero odd _
  | some i =>
    cases j with
    | none => simp [Fintype.sum_option,conference];exact conf_zero odd _
    | some j =>
      have ne : i ≠ j := by simpa using eq
      rw [Fintype.sum_option]
      simp only [conference,correlation odd ne,←pow_two,
        quadraticChar_sq_one (F:=F) (neg_ne_zero.mpr one_ne_zero),add_neg_cancel]

end
end BD.Optim.Radix
