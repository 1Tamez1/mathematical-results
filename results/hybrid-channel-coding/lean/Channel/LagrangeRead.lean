import Channel.PolyPacket

/-! Evaluate the interpolant at the digit base in exact rational
arithmetic, using all surviving channels. The interpolation identity
is verified from the elementary polynomial root bound. -/
namespace Channel.Evaluation
open Presentation.Mesh Finset

variable {k : ℕ} {V : Finset (Fin k)}

open Polynomial

def node (j : Fin k) : ℚ := (j.val+1 : ℕ)

def numerator (V : Finset (Fin k)) (j : Fin k) (t : ℚ) : ℚ :=
  ∏ i ∈ V.erase j, (t-node i)

def predict (V : Finset (Fin k)) (g : Fin k → ℚ) (t : ℚ) : ℚ :=
  ∑ j ∈ V, g j / numerator V j (node j) * numerator V j t

lemma node_inj : Function.Injective (node (k:=k)) := by
  intro i j e
  exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R:=ℚ) e))

lemma factor_ne (V : Finset (Fin k)) (j : Fin k) : numerator V j (node j) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i h
  exact sub_ne_zero.mpr fun f => (mem_erase.mp h).1 (node_inj f.symm)

lemma node_value (g : Fin k → ℚ) {i : Fin k} (h : i ∈ V) :
    predict V g (node i) = g i := by
  rw [predict,sum_eq_single_of_mem i h]
  · exact div_mul_cancel₀ _ (factor_ne _ _)
  intro j _ v
  have t : numerator V j (node i) = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨v.symm,h⟩) (sub_self _)
  rw [t,mul_zero]

noncomputable section

def interpolant (V : Finset (Fin k)) (g : Fin k → ℚ) : ℚ[X] :=
  ∑ j ∈ V, C (g j / numerator V j (node j)) * ∏ i ∈ V.erase j, (X-C (node i))

lemma interpolant_eval (V : Finset (Fin k)) (g : Fin k → ℚ) (t : ℚ) :
    (interpolant V g).eval t = predict V g t := by
  rw [interpolant,eval_finset_sum,predict]
  simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_X,numerator]

lemma interpolant_degree (g : Fin k → ℚ) (v : 0 < V.card) :
    (interpolant V g).natDegree < V.card := by
  refine lt_of_le_of_lt (b:=V.card-1) ?_ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i h
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le (V.erase i) (fun j => X-C (node j))).trans ?_)
  simp [card_erase_of_mem h]

theorem predict_eq {P : ℚ[X]} (g : Fin k → ℚ) (r : P.natDegree < V.card)
    (w : ∀ i ∈ V, g i = P.eval (node i)) (t : ℚ) :
    predict V g t = P.eval t := by
  rw [← interpolant_eval]
  suffices interpolant V g = P by rw [this]
  by_contra f
  let Q := interpolant V g-P
  have b : Q ≠ 0 := sub_ne_zero.mpr f
  have v : V.image node ⊆ Q.roots.toFinset := by
    intro x h
    obtain ⟨i,u,rfl⟩ := mem_image.mp h
    rw [Multiset.mem_toFinset,mem_roots b]
    change eval (node i) (interpolant V g - P) = 0
    rw [eval_sub,interpolant_eval,node_value g u,w i u,sub_self]
  have z := (card_le_card v).trans (Q.roots.toFinset_card_le.trans Q.card_roots')
  rw [card_image_of_injective _ node_inj] at z
  exact z.not_gt ((natDegree_sub_le _ _).trans_lt
    (max_lt (interpolant_degree g (Nat.zero_lt_of_lt r)) r))

end
end Channel.Evaluation
