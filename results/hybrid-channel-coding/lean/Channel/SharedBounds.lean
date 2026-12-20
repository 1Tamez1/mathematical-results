import Channel.SeedSpacing

/-! Short seeds in every regime where the finite-seed and general
public orders agree. At p = 0 every atom of a successful seed law must
give an all-points design. -/
namespace Channel
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r k M : ℕ} {L ε δ p T D : ℝ}

def smallCost (r k : ℕ) := max (factor r k) (r+1:ℝ)

lemma small_factor (r k : ℕ) : factor r k ≤ smallCost r k := le_max_left _ _
lemma small_one (r k : ℕ) : 1 ≤ smallCost r k := (factor_one r k).trans (small_factor r k)

lemma Bought.grow (b : Bought r k L ε δ p D T) (t : 0 ≤ T) {E : ℝ} (g : D ≤ E) :
    Bought r k L ε δ p E T := by
  obtain ⟨A,P,c,z,a⟩ := b
  exact ⟨A,P,c,z.trans g,a.trans (mul_le_mul_of_nonneg_right g t)⟩

lemma all_bought (o : Order (AllPoints r k L ε δ) T D) (a : 0 ≤ p) (e : p ≤ 1) (u : 1 ≤ D) :
    Bought r k L ε δ p D T := by
  obtain ⟨A,f,w⟩ := o.2
  exact ⟨A,1,f.shared a,by simpa using e.trans u,w⟩

theorem finite_upper (r k : ℕ) (h : Admissible L ε δ p)
    (b : 0 < δ ∨ 0 < p ∨ k ≤ 1 ∨ r ≤ k) :
    Bought r k L ε δ p (smallCost r k) (riskPrice r k (1/ε) L δ p) := by
  have v := h.acc
  have q := h.risk
  have e : p ≤ 1 := h.half.trans (by norm_num)
  have f := small_factor r k
  by_cases z : k = 0
  · subst k
    simp only [riskPrice]
    have w := (no_channels r δ h.slope h.acc h.coarse q h.half).2
    exact all_bought (w.grow (by positivity) ((fact_box r 0).trans f)) q e (small_one _ _)
  rw [riskPrice,if_neg z]
  rcases h.noise.eq_or_lt with d|d
  · subst δ
    rw [if_pos rfl]
    by_cases c : k = 1 ∧ p = 0
    · rw [if_pos c]
      obtain ⟨rfl,rfl⟩ := c
      have u := all_scales r 1 h
      rcases le_total 1 r with a|a
      · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
        rw [zero_price 1 m h.acc h.coarse h.slope] at u
        rw [add_tsub_cancel_left]
        exact (all_bought u q e (factor_one _ _)).grow (by positivity) f
      rw [zero_expansion a (by positivity) h.slope] at u
      rw [Nat.sub_eq_zero_of_le a,pow_zero]
      exact (all_bought u q e (factor_one _ _)).grow zero_le_one f
    rw [if_neg c]
    rcases q.eq_or_lt with s|s
    · have a : r ≤ k := by
        rcases b with b|b|b|b
        · exact (lt_irrefl _ b).elim
        · exact (s.not_lt b).elim
        · exact (c ⟨by omega,s.symm⟩).elim
        exact b
      exact ⟨1,1,(identity_noiseless a h.slope h.acc.le).shared q,
        by simpa using e.trans (small_one r k),by simpa using small_one r k⟩
    obtain ⟨P,g,cost⟩ := Ray.finite_scalar r h.acc h.coarse h.slope s e
    have pad : Shared r k L ε 0 p 1 P := by
      simpa only [Nat.add_sub_of_le (show 1 ≤ k by omega)] using
        g.pad (k-1) (zero_le_one.trans h.slope)
    exact ⟨1,P,pad,cost.trans (le_max_right _ _),by simpa using small_one r k⟩
  rw [if_neg d.ne']
  rcases lt_or_ge k r with a|a
  · rw [if_pos a]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a.le
    rw [add_tsub_cancel_left]
    have g := fact_loss (k+m) k
    rw [add_tsub_cancel_left] at g
    exact (upper k m ⟨h.slope,h.acc,d,h.bounded⟩ h.coarse q e).grow
      (zero_le_one.trans (price_one _ _ _ _ _ _)) (g.trans f)
  rw [if_neg (not_lt.mpr a)]
  exact (all_bought (all_scales r k h) q e (factor_one _ _)).grow
    (zero_le_one.trans (Fold.all_one _ _ _ _ _)) f

theorem finite_orders (r k : ℕ) (h : Admissible L ε δ p)
    (b : 0 < δ ∨ 0 < p ∨ k ≤ 1 ∨ r ≤ k) :
    Order (fun M => ∃ P, Shared r k L ε δ p M P ∧ p*P ≤ smallCost r k)
      (riskPrice r k (1/ε) L δ p) (smallCost r k) := by
  obtain ⟨A,P,c,v,t⟩ := finite_upper r k h b
  refine ⟨?_,A,⟨P,c,v⟩,t⟩
  rintro M ⟨_,w,_⟩
  exact ((risk_scales r k h).1.1 M w.worst).trans
    (mul_le_mul_of_nonneg_right (small_factor _ _) (by positivity))

theorem finite_zero_iff :
    (∃ P, Shared r k L ε δ 0 M P) ↔ AllPoints r k L ε δ M := by
  constructor
  · rintro ⟨_,h⟩
    exact h.all_of_small (by simp)
  exact fun g => ⟨1,g.shared le_rfl⟩

end
end Channel
