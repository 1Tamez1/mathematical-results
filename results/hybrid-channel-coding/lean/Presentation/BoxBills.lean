import Presentation.BoxQuota

/-! Uniform summands are absorbed by the dyadic tuning. Hence one
exceptional summand must exceed a positive dimensional constant. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {m n k r d e i j M B : ℕ} {R : ℕ → ℕ} {a : ℝ}

lemma standard_identity (h : k ≤ r) (u : i ≤ k) :
    standard n r d M i * (R (i+1):ℝ)^(k-i) =
    (i+2:ℝ)^r * (loadRatio n r k d M * (width n d * R (i+1))^(k-i)) := by
  rw [standard,rate,loadRatio,mul_pow,show r-i = (r-k)+(k-i) by omega,pow_add]
  ring

lemma sparse_identity (h : i ≤ r) :
    sparseCost n r k B i =
    ((i+2:ℝ)^r * mult k) * (fraction n r B * ((n+1:ℕ):ℝ)^i) := by
  have v : fraction n r B * ((n+1:ℕ):ℝ)^i =
      B * width n 0 ^ (r-i) := by
    have t : (((n+1:ℕ):ℝ)^i) ≠ 0 := by positivity
    rw [fraction,width,div_mul_eq_mul_div,div_pow,← mul_div_assoc,div_eq_div_iff
      (by positivity) (by positivity),mul_assoc,← pow_add,add_tsub_cancel_of_le h]
    simp
  rw [sparseCost,rate,Nat.cast_mul,v]
  ring

lemma absorbed (h : k ≤ r)
    (t : Tuned k (width n d) (loadRatio n r k d M) (quota r k) R)
    (i : ℕ) (u : i ≤ k) :
    standard n r d M i * (R (i+1):ℝ)^(k-i) ≤ coefficient r k * quota r k := by
  rw [standard_identity h u]
  exact (mul_le_mul_of_nonneg_left (t.caps _ u) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (rate_factor' r u) (quota_pos r k).le)

lemma required (h : k ≤ r)
    (p : 0 < R j) (u : j ≤ k)
    (v : coefficient r k * quota r k <
      sparseCost n r k B j * discount m R j) :
    (j = 0 ∨ R j ≤ m) ∧ quota r k * (R j:ℝ)^j < fraction n r B * ((n+1:ℕ):ℝ)^j := by
  have t := quota_pos r k
  have b := coefficient_pos r k
  have a : ¬ (m < R j ∧ 0 < j) := by
    intro z
    rw [discount,if_pos z,mul_zero] at v
    exact (mul_pos b t).not_gt v
  refine ⟨by omega,?_⟩
  rw [discount,if_neg a,← div_eq_mul_inv,lt_div_iff₀ (by positivity),mul_assoc,
    sparse_identity (u.trans h)] at v
  have q : 0 ≤ fraction n r B := by unfold fraction; positivity
  exact lt_of_mul_lt_mul_left (v.trans_le
    (mul_le_mul_of_nonneg_right (rate_factor r u) (by positivity))) b.le

end
end Presentation.Mesh
