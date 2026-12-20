import Channel.LagrangeRead

/-! Interpolation at the base recovers the digits without expanding the coefficients. -/
namespace Channel.Evaluation
open Presentation.Mesh Finset

variable {B s k : ℕ} {V : Finset (Fin k)}

open Polynomial

lemma base_sample (B s t : ℕ) : sample B s t B = t % B^s := by
  induction s with
  | zero => simp [sample,Nat.mod_one]
  | succ s ih =>
    rw [sample,sum_range_succ,← sample,ih,pow_succ,Nat.mod_mul,digit,mul_comm (t / B^s % B)]

lemma eval_rat (B s t d : ℕ) :
    eval (d:ℚ) ((poly B s t).map (Int.castRingHom ℚ)) = (sample B s t d:ℚ) := by
  let f := Int.castRingHom ℚ
  have g : (d:ℚ) = f (d:ℤ) := by simp [f]
  rw [g,eval_map,eval₂_at_apply,evaluate]
  simp

theorem predict_base {t : ℕ} (a : 0 < s) (g : Fin k → ℚ) (w : s ≤ V.card)
    (u : ∀ l ∈ V, g l = (sample B s t (l.val+1):ℚ)) :
    predict V g B = (t%B^s:ℕ) := by
  let P := (poly B s t).map (Int.castRingHom ℚ)
  have f : P.natDegree < V.card :=
    natDegree_map_le.trans_lt ((degree_bound B t a).trans_le w)
  rw [predict_eq g f (fun i z => (u _ z).trans (eval_rat B s t (i.val+1)).symm)]
  unfold P
  rw [eval_rat,base_sample]

end Channel.Evaluation
