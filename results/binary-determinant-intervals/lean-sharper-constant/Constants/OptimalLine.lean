import Constants.WeightedPivot

/-! Locally maximizing a new binary row. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

lemma drift [Nonempty X] (r : Rate) (x : X → ℤ) (F : (X → ℤ) →+ ℝ) :
    ((coin r).iid (X)).E (fun w => F (trial x w)) =
      (1-2*r.a)*F x + r.a*F 1 := by
  let G (i : X) (w : X → Bool) := F (Pi.single i (trial x w i))
  have eq (w : X → Bool) : F (trial x w) = ∑ i, G i w := by
    unfold G; rw [←map_sum,sum_coord]
  have at_i (i : X) :
      ((coin r).iid (X)).E (G i) =
        (1-2*r.a)*F (Pi.single i (x i)) + r.a*F (Pi.single i 1) := by
    rw [(coin r).resample i]
    have q : (Pi.single i (x i) : X → ℤ) + Pi.single i (1-x i) = Pi.single i 1 := by
      ext j; by_cases e : j = i <;> simp [Pi.single_apply,e]
    simp only [coin_E,G,trial,masked,notMem_empty,↓reduceIte,Function.update_self,
      Bool.false_eq_true,←map_add,q,Law.const]
  simp_rw [eq]
  rw [E_sum _ G]
  simp_rw [at_i]
  rw [sum_add_distrib,←mul_sum,←mul_sum,←map_sum,←map_sum,sum_coord]
  rw [show (∑ i : X, Pi.single i (1:ℤ)) = (1:X → ℤ) from sum_coord 1]

theorem line_best (F : (X → ℤ) →+ ℝ) :
    ∃ x, (∀ j, Bit (x j)) ∧ ∀ y, (∀ j, Bit (y j)) → |F y| ≤ |F x| := by
  let row (w : X → Bool) (j : X) : ℤ := if w j then 1 else 0
  obtain ⟨w,_,best⟩ := exists_max_image univ (fun w => |F (row w)|) univ_nonempty
  refine ⟨row w,fun j => ?_,fun y by' => ?_⟩
  · unfold row;split
    · exact one_bit
    exact zero_bit
  let v (j) := decide (y j=1)
  have e : y = row v := by
    ext j; rcases by' j with h|h <;> simp [h,row,v]
  rw [e];exact best v (mem_univ _)

theorem line_paid [Nonempty X] (r : Rate) (F : (X → ℤ) →+ ℝ)
    (x : X → ℤ) (b : ∀ j, Bit (x j))
    (best : ∀ y, (∀ j, Bit (y j)) → |F y| ≤ |F x|) :
    (1-2*r.a)*|F x| ≤ ((coin r).iid (X)).E (fun w => |F (trial x w)|) := by
  have cmp : |F (1-x)| ≤ |F x| := best _ (by
    intro j;rcases b j with h|h <;> simp [Bit,h])
  let μ := (coin r).iid (X)
  have lo (G : (X → ℤ) →+ ℝ) (u : |G (1-x)| ≤ G x) :
      (1-2*r.a)*G x ≤ μ.E (fun w => |G (trial x w)|) := by
    apply le_trans _ (μ.mono (f:=fun w => G (trial x w)) (fun w => le_abs_self _))
    rw [drift r]
    apply le_add_of_nonneg_right
    apply mul_nonneg r.pos
    rw [map_sub] at u
    linarith [(abs_le.mp u).1]
  rcases le_total 0 (F x) with h|h
  · rw [abs_of_nonneg h] at cmp ⊢
    exact lo F cmp
  rw [abs_of_nonpos h] at cmp ⊢
  simpa only [AddMonoidHom.neg_apply,abs_neg] using
    lo (-F) (by simpa only [AddMonoidHom.neg_apply,abs_neg])


def best (F : (X → ℤ) →+ ℝ) : X → ℤ := Classical.choose (line_best F)
def value (F : (X → ℤ) →+ ℝ) : ℝ := |F (best F)|

lemma best_bits (F : (X → ℤ) →+ ℝ) : ∀ i, Bit (best F i) :=
  (Classical.choose_spec (line_best F)).1

lemma optimal (F : (X → ℤ) →+ ℝ) (x : X → ℤ) (b : ∀ i, Bit (x i)) :
    |F x| ≤ value F := (Classical.choose_spec (line_best F)).2 x b

lemma eval_line (F : (X → ℤ) →+ ℝ) (y : X → ℤ) :
    F y = ∑ i, F (pick i) * (y i:ℝ) := by
  have t : y = ∑ i, y i • pick i := by
    ext j;simp [Finset.sum_apply,pick,Pi.single_apply]
  conv_lhs => rw [t,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_zsmul,zsmul_eq_mul,mul_comm]

lemma absolute_line (F : (X → ℤ) →+ ℝ) :
    (∑ i, |F (pick i)|)+|F 1| ≤ 2*value F := by
  let u (i : X) : ℤ := if 0 ≤ F (pick i) then 1 else 0
  let v (i : X) : ℤ := if 0 ≤ F (pick i) then 0 else 1
  have hu : ∀ i, Bit (u i) := by intro i;unfold u;split <;> simp [Bit]
  have hv : ∀ i, Bit (v i) := by intro i;unfold v;split <;> simp [Bit]
  have t : ∑ i, |F (pick i)| = F u - F v := by
    rw [eval_line F u,eval_line F v,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : 0 ≤ F (pick i)
    · simp [u,v,h,abs_of_nonneg h]
    simp [u,v,h,abs_of_neg (not_le.mp h)]
  have l : F 1 = F u + F v := by
    rw [←map_add,show (1 : X → ℤ)=u+v by ext i;by_cases b : 0 ≤ F (pick i) <;> simp [u,v,b]]
  rw [t,l]
  have x := abs_le.mp (optimal F u hu)
  have y := abs_le.mp (optimal F v hv)
  rcases le_total 0 (F u + F v) with e|e
  · rw [abs_of_nonneg e];linarith
  rw [abs_of_nonpos e];linarith

lemma rim_form (F : (X ⊕ Unit → ℤ) →+ ℝ) (z : ℤ) :
    Form (fun w : X → Bool => F (rim (vecBit w) z)) := by
  refine ⟨F (pick (.inr ())) * (z:ℝ),fun i => F (pick (.inl i)),fun w => ?_⟩
  dsimp only
  rw [eval_line,Fintype.sum_sum_type,Fintype.sum_unique (ι:=Unit),add_comm]
  rfl

end
end BD.Optim.Amplify
