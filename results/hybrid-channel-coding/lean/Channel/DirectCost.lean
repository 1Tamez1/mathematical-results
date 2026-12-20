import Channel.Orientations
import Mathlib.Data.Nat.Choose.Bounds
import Channel.DirectOverlap

/-! The orientation count absorbs the different constants in the two
proofs. Thus the literal finite encoder bound follows also by a wholly
cubical route, with the same quota for selecting dyadic scales. -/
namespace Channel.Cubical
open Presentation.Mesh Channel.Overlap Finset
noncomputable section

variable {n r m k d h M u : ℕ} {R : ℕ → ℕ}

lemma choose_room (r i : ℕ) :
    (1+(r:ℝ)*(1/2)) * r.choose i ≤ (i+2:ℝ)^r := by
  have t := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2 by norm_num) r
  rcases Nat.eq_zero_or_pos i with z|z
  · subst i
    simpa using t.trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (1:ℝ)+1/2 ≤ 2) r)
  calc
    _ ≤ ((1:ℝ)+1/2)^r * 2^r := mul_le_mul t (by exact_mod_cast Nat.choose_le_two_pow r i)
      (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num)
        (by linarith [show (1:ℝ) ≤ i by exact_mod_cast z]) _

lemma allowance_room (r k : ℕ) :
    allowance r k ≤ ((k:ℝ)+2)^2 * (1+(r:ℝ)*(1/2)) := by
  apply sub_nonneg.mp
  rw [allowance,show ((k:ℝ)+2)^2 * (1+(r:ℝ)*(1/2)) - (1+2*r*(k+1)) =
    k^2 + 4*(k:ℝ) + 3 + (r:ℝ)*k^2/2 by ring]
  positivity

lemma orient_rate (r k i : ℕ) :
    constant r k * facesCost n r i d ≤ Presentation.Mesh.factor (2*k) k * rate n r d i := by
  have v := mul_le_mul_of_nonneg_right (allowance_room r k)
    (Nat.cast_nonneg (α:=ℝ) (r.choose i))
  rw [mul_assoc] at v
  have e := v.trans (mul_le_mul_of_nonneg_left (choose_room r i) (sq_nonneg _))
  have p := mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ ((↑(2*k:ℕ):ℝ)+1)^k)
  calc
    _ = (((↑(2*k:ℕ):ℝ)+1)^k * (allowance r k * r.choose i)) * width n d ^ (r-i) := by
        rw [constant,facesCost]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right p (pow_nonneg (width_pos n d).le (r-i))).trans_eq
      (by rw [Presentation.Mesh.factor,rate]; ring)

lemma fee_le (r k i : ℕ) {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    constant r k * (x * facesCost n r i d * y) ≤
      Presentation.Mesh.factor (2*k) k * (x * rate n r d i * y) := by
  calc
    _ = x * (constant r k * facesCost n r i d) * y := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (orient_rate _ _ _) a) b).trans_eq (by ring)

theorem direct_converse (A : Encoder n r m k d M) (s : Scales R u) (p : 0 < u) :
    1 ≤ Presentation.Mesh.factor (2*k) k * (uniformCost k (standard n r d M) R +
      errorCost m k (sparseCost n r k A.bad.card) R) := by
  have b := direct (chain_extension A.send) (orientation_boxes A)
    (fun _ => mul_nonneg (by positivity) (faces_nonneg _ _ _ _))
    (fun _ => mul_nonneg (by positivity) (faces_nonneg _ _ _ _)) (degree_fees A) s p
  apply b.trans
  rw [mul_add,mul_add]
  apply add_le_add
  · unfold uniformCost
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun i _ => fee_le r k i (Nat.cast_nonneg _) (by positivity)
  unfold errorCost
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun i _ => fee_le r k i (Nat.cast_nonneg _)
    (show 0 ≤ discount m R i by rw [discount]; split <;> positivity)

end
end Channel.Cubical
