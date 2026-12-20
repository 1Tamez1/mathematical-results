import Constants.Conference

/-! Turn skew and symmetric conference matrices into orthogonal
sign columns. Row normalization costs no order. -/
namespace BD.Optim.Radix
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X F : Type} [Fintype X] [DecidableEq X] [Field F] [Fintype F] [DecidableEq F]

lemma order_of (f : X → X → ℤ) (i : X)
    (sgn : ∀ a b, f a b = 1 ∨ f a b = -1)
    (prod : ∀ a b, ∑ r, f r a*f r b = if a=b then (Fintype.card X:ℤ) else 0) :
    Order (Fintype.card X) := by
  refine ⟨X,inferInstance,rfl,⟨⟨fun a b => f a i * f a b, i,?_,?_,?_⟩⟩⟩
  · intro j;rcases sgn j i with u|u <;> simp [u]
  · intro a b;rcases sgn a i with u|u <;> rcases sgn a b with v|v <;> simp [u,v]
  intro a b
  refine Eq.trans ?_ ((prod a b).trans (by by_cases h : a=b <;> simp [h]))
  exact sum_congr rfl fun r _ => by rcases sgn r i with u|u <;> simp [u]

def side (s : ℤ) (i j : Option F) := conference F i j + if i=j then s else 0

lemma side_dot (odd : ringChar F ≠ 2) (s t : ℤ) (i j : Option F) :
    (∑ r, side s r i * side t r j) =
      (if i=j then (Fintype.card F:ℤ)+s*t else 0) +
        conference F j i * t + s * conference F i j := by
  simp only [side,add_mul,mul_add,sum_add_distrib,conf_dot odd]
  simp [mul_ite,ite_mul]
  by_cases e : i=j <;> simp [e,Ne.symm] <;> ring

lemma side_sign {s : ℤ} (h : s=1 ∨ s= -1) (i j : Option F) :
    side s i j = 1 ∨ side s i j = -1 := by
  by_cases e : i=j
  · simpa [side,e,conf_eq] using h
  simpa [side,e] using conf_sign e

theorem paley_odd (odd : ringChar F ≠ 2) (sz : Fintype.card F % 4 = 3) :
    Order (Fintype.card F + 1) := by
  have neg : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (fun h => FiniteField.isSquare_neg_one_iff.mp h sz)
  rw [←Fintype.card_option]
  apply order_of (side 1) (none : Option F) (side_sign (Or.inl rfl))
  intro i j
  rw [side_dot odd,conf_sym i j,neg,Fintype.card_option]
  split <;> push_cast <;> ring

def doubled (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Option F ⊕ Option F → Option F ⊕ Option F → ℤ
  | .inl x, .inl y => side 1 x y
  | .inl x, .inr y => side (-1) x y
  | .inr x, .inl y => side (-1) x y
  | .inr x, .inr y => -side 1 x y

lemma doubled_sign (i j : Option F ⊕ Option F) :
    doubled F i j = 1 ∨ doubled F i j = -1 := by
  cases i <;> cases j
  · exact side_sign (Or.inl rfl) _ _
  · exact side_sign (Or.inr rfl) _ _
  · exact side_sign (Or.inr rfl) _ _
  next x y => rcases side_sign (s:=1) (Or.inl rfl) x y with u|u <;> simp [doubled,u]

theorem paley_even (odd : ringChar F ≠ 2) (sz : Fintype.card F % 4 ≠ 3) :
    Order (2*(Fintype.card F + 1)) := by
  have pos : quadraticChar F (-1) = 1 := (quadraticChar_one_iff_isSquare
    (neg_ne_zero.mpr one_ne_zero)).mpr (FiniteField.isSquare_neg_one_iff.mpr sz)
  rw [two_mul,←Fintype.card_option,←Fintype.card_sum]
  apply order_of (doubled F) (Sum.inl none) doubled_sign
  rintro (i|i) (j|j)
  all_goals
    simp only [Fintype.sum_sum_type,doubled,neg_mul,mul_neg,neg_neg,sum_neg_distrib,
      side_dot odd,Fintype.card_sum,Fintype.card_option,Nat.cast_add,Nat.cast_one]
    rw [conf_sym i j,pos]
    by_cases h : i=j <;> simp [h] <;> ring

variable {p : ℕ}

theorem prime_first (hp : Nat.Prime p) (e : p%4 = 3) : Order (p+1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have odd : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];omega
  simpa only [ZMod.card] using paley_odd odd (by rw [ZMod.card];exact e)

theorem prime_second (hp : Nat.Prime p) (e : p%4 = 1) : Order (2*(p+1)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have odd : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];omega
  simpa only [ZMod.card] using paley_even odd (by rw [ZMod.card];omega)

end
end BD.Optim.Radix
