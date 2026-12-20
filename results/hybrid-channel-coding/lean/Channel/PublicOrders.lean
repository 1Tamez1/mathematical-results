import Channel.SharedBounds
import Channel.Diffuse

/-! A single public design, with standard Borel randomness and the
literal per-point probability of success against the closed noise ball. -/
namespace Channel
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r k : ℕ} {L ε δ p : ℝ}

theorem lottery_one (r : ℕ) (u : 0 < ε) (v : ε ≤ 1) (l : 1 ≤ L) (q : 0 ≤ p) (e : p ≤ 1)
    (b : r ≤ k ∨ 2 ≤ k ∨ 1 ≤ k ∧ 0 < p) :
    Lottery r k L ε 0 p 1 := by
  rcases b with b|b|⟨b,t⟩
  · exact (identity_noiseless b l u.le).lottery (zero_le_one.trans l) q
  · simpa only [Nat.add_sub_of_le b] using
      (Ray.diffuse r u v l q).pad (k-2) (zero_le_one.trans l)
  obtain ⟨_,f,_⟩ := Ray.finite_scalar r u v l t e
  simpa only [Nat.add_sub_of_le b] using
    (f.lottery (zero_le_one.trans l)).pad (k-1) (zero_le_one.trans l)

theorem public_orders (r k : ℕ) (h : Admissible L ε δ p) :
    Order (Lottery r k L ε δ p) (riskPrice r k (1/ε) L δ p) (smallCost r k) := by
  refine ⟨fun M v => ((risk_scales r k h).1.1 M
    (v.worst h.acc.le h.noise)).trans (mul_le_mul_of_nonneg_right
      (small_factor _ _) (by positivity)),?_⟩
  by_cases b : 0 < δ ∨ 0 < p ∨ k ≤ 1 ∨ r ≤ k
  · obtain ⟨A,_,g,_,q⟩ := finite_upper r k h b
    exact ⟨A,g.lottery (zero_le_one.trans h.slope),q⟩
  push_neg at b
  have t := le_antisymm b.1 h.noise
  refine ⟨1,?_,?_⟩
  · rw [t]
    exact lottery_one r h.acc h.coarse h.slope h.risk
      (h.half.trans (by norm_num)) (Or.inr (Or.inl b.2.2.1))
  rw [Nat.cast_one]
  exact one_le_mul_of_one_le_of_one_le (small_one _ _)
    (risk_one r k ((one_le_div h.acc).mpr h.coarse) L δ p)

end
end Channel
