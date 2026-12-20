import Constants.BorderMean

/-! A rank test on the old coordinates of the chosen row. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

def liftOld (K X : Type) [Field K] : (X → K) →ₗ[K] (X ⊕ Unit → K) where
  toFun x := Sum.elim x (fun _ => 0)
  map_add' x y := by ext (i|i) <;> simp
  map_smul' c x := by ext (i|i) <;> simp

lemma old_test (r : Rate) (x : X ⊕ Unit → ℤ) (b : ∀ i, Bit (x i))
    (V : Submodule K (X → K)) (d : ℕ) (size : finrank K V+d ≤ Fintype.card X) :
    ((coin r).iid (X ⊕ Unit)).prob
        (fun w => vec K (trial x w ∘ Sum.inl) ∈ V) ≤ (1-r.a)^d := by
  let L := liftOld K X
  let e : X ⊕ Unit → K := axis K (.inr ())
  let W := grow (V.map L) e
  have dim : finrank K W + d ≤ Fintype.card (X ⊕ Unit) := by
    rw [Fintype.card_sum,Fintype.card_unit]
    have := rank_grow_le (V.map L) e
    have := Submodule.finrank_map_le L V
    unfold W;omega
  apply le_trans _ (biased_pivots r x b W d dim)
  apply Law.prob_mono
  intro w hw
  let v := vec K (trial x w ∘ Sum.inl)
  have eq : vec K (trial x w) = L v + (trial x w (.inr ()):K) • e := by
    ext (i|i) <;> simp [e,axis,v,L,liftOld,vec]
  rw [eq]
  exact W.add_mem (le_grow _ _ (show L v ∈ V.map L from ⟨v,hw,rfl⟩))
    (W.smul_mem _ (mem_grow _ _))

def secondRisk (r : Rate) (d : ℕ) := min 1 ((1-r.a)^d/(1-2*r.a))

lemma second_nn (r : Rate) (d : ℕ) : 0 ≤ secondRisk r d := by
  have := r.half
  exact le_min zero_le_one (div_nonneg (pow_nonneg (by linarith) _) (by linarith))

lemma second_le (r : Rate) (d : ℕ) : secondRisk r d ≤ 1 := min_le_left _ _

def rowVol (F : (X ⊕ Unit → ℤ) →+ ℝ) (w : X ⊕ Unit → Bool) :=
  |F (trial (best F) w)|

theorem row_risk (r : Rate) (hr : 2*r.a < 1)
    (F : (X ⊕ Unit → ℤ) →+ ℝ) (V : Submodule K (X → K))
    (d : ℕ) (size : finrank K V+d ≤ Fintype.card X) :
    ((coin r).iid (X ⊕ Unit)).E (fun w => rowVol F w *
        flag (vec K (trial (best F) w ∘ Sum.inl) ∈ V)) ≤
      secondRisk r d * ((coin r).iid (X ⊕ Unit)).E (rowVol F) := by
  let μ := (coin r).iid (X ⊕ Unit)
  let P (w) := vec K (trial (best F) w ∘ Sum.inl) ∈ V
  have av : (1-2*r.a)*value F ≤ μ.E (rowVol F) :=
    line_paid r F _ (best_bits F) (optimal F)
  have hl : 0 ≤ value F := abs_nonneg _
  have hh : 0 < 1-2*r.a := by linarith
  have hμ : 0 ≤ μ.E (rowVol F) := (mul_nonneg hh.le hl).trans av
  unfold secondRisk
  rw [min_mul_of_nonneg _ _ hμ,one_mul]
  apply le_min
  · exact μ.mono (fun w => mul_le_of_le_one_right (abs_nonneg _) (flag_le _))
  calc
    _ ≤ μ.E (fun w => value F * flag (P w)) :=
      μ.mono fun w => mul_le_mul_of_nonneg_right
        (optimal F _ (trial_bit (best_bits F) w)) (flag_nn _)
    _ = value F * μ.prob P := μ.factor _ _
    _ ≤ value F * (1-r.a)^d := mul_le_mul_of_nonneg_left (old_test r _ (best_bits F) V d size) hl
    _ = (1-r.a)^d/(1-2*r.a) * ((1-2*r.a)*value F) := by rw [←mul_assoc,div_mul_cancel₀ _ hh.ne',mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left av (div_nonneg (pow_nonneg (by linarith) d) hh.le)

end
end BD.Optim.Amplify
