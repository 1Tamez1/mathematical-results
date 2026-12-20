import Channel.Carries

/-! Integer interpolation on any set of sufficiently many surviving
channels. We use only the root bound for a polynomial over the integers. -/
namespace Channel.Evaluation
open Finset Polynomial
open scoped Classical
noncomputable section

variable {B s k t m n : ℕ}

def poly (B s m : ℕ) : ℤ[X] :=
  ∑ i ∈ range s, C (digit B m i : ℤ) * X^i

lemma degree_bound (B m : ℕ) (h : 0 < s) : (poly B s m).natDegree < s := by
  apply lt_of_le_of_lt (b:=s-1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hi; omega)

lemma evaluate (B s m t : ℕ) :
    eval (t:ℤ) (poly B s m) = (sample B s m t : ℤ) := by
  rw [poly,eval_finset_sum,sample]
  simp only [eval_mul,eval_C,eval_pow,eval_X,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

lemma read_digit (B s m : ℕ) {i : ℕ} (u : i < s) :
    (poly B s m).coeff i = (digit B m i : ℤ) := by
  rw [poly,finset_sum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq,if_pos (mem_range.mpr u)]

theorem recover (V : Finset (Fin k)) (z : s ≤ V.card) (g : m/B^s = n/B^s)
    (e : ∀ l ∈ V, sample B s m (l.val+1) = sample B s n (l.val+1)) : m = n := by
  apply number _ _ g
  intro i hi
  have q : 0 < s := by omega
  have t : poly B s m = poly B s n := by
    by_contra f
    let P := poly B s m - poly B s n
    have b : P ≠ 0 := sub_ne_zero.mpr f
    let x (l : Fin k) := ((l.val+1:ℕ):ℤ)
    have j : Function.Injective x := fun a b v =>
      Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R:=ℤ) v))
    have v : V.image x ⊆ P.roots.toFinset := by
      intro a ha
      obtain ⟨l,u,rfl⟩ := mem_image.mp ha
      rw [Multiset.mem_toFinset,mem_roots b]
      change eval ((l.val+1:ℕ):ℤ) (poly B s m - poly B s n) = 0
      rw [eval_sub,evaluate,evaluate,e l u,sub_self]
    have w := (card_le_card v).trans (P.roots.toFinset_card_le.trans P.card_roots')
    rw [card_image_of_injective _ j] at w
    exact (not_lt_of_ge (z.trans w)) ((natDegree_sub_le _ _).trans_lt
      (max_lt (degree_bound B m q) (degree_bound B n q)))
  apply Nat.cast_injective (R:=ℤ)
  rw [← read_digit B s m hi,t,read_digit _ _ _ hi]

end
end Channel.Evaluation
