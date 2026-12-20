import Channel.Scale

/-! End-to-end statement for all dimensions, noise and exceptional
probabilities. Normalized volume witnesses every lower bound for the
worst-prior minimum. The explicit constant is fixed before any real parameter. -/
namespace Channel
open Presentation.Mesh MeasureTheory
noncomputable section

variable {L ε δ p : ℝ}

theorem risk_scales (r k : ℕ) (h : Admissible L ε δ p) :
    Order (Worst r k L ε δ p) (riskPrice r k (1/ε) L δ p) (factor r k) ∧
    Order (UniformBudget r k L ε δ p) (riskPrice r k (1/ε) L δ p) (factor r k) := by
  have u := h.acc
  have v := h.coarse
  have l := h.slope
  have a := h.risk
  have e := h.half
  unfold riskPrice
  by_cases z : k = 0
  · subst k
    simp only [if_true]
    exact ⟨(no_channels r δ l u v a e).1.grow (by positivity) (fact_box r 0),
      (uniform_no_channels r h).grow (by positivity) (fact_box r 0)⟩
  rw [if_neg z]
  rcases h.noise.eq_or_lt with d|d
  · subst δ
    rw [if_pos rfl]
    by_cases q : k = 1 ∧ p = 0
    · rw [if_pos q]
      obtain ⟨rfl,rfl⟩ := q
      rcases Nat.eq_zero_or_pos r with b|b
      · subst r
        simp only [Nat.zero_sub,pow_zero]
        exact worst_uniform_single ((no_input _ _ _ l).worst le_rfl)
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le b
      rw [add_tsub_cancel_left]
      have f := fact_scalar (1+m) 1
      rw [add_tsub_cancel_left] at f
      have t := scalar_zero m u v l
      exact ⟨t.1.grow (by positivity) f,t.2.grow (by positivity) f⟩
    rw [if_neg q]
    have b : r ≤ k ∨ 2 ≤ k ∨ 1 ≤ k ∧ 0 < p := by
      by_cases w : k = 1
      · exact Or.inr (Or.inr ⟨by omega,lt_of_le_of_ne a (fun g => q ⟨w,g.symm⟩)⟩)
      exact Or.inr (Or.inl (by omega))
    exact worst_uniform_single (noiseless_one r u v l a b).1
  rw [if_neg d.ne']
  have ok : RangeOK L ε δ := ⟨l,u,d,h.bounded⟩
  rcases lt_or_ge k r with b|b
  · rw [if_pos b]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le b.le
    rw [add_tsub_cancel_left]
    have f := fact_loss (k+m) k
    rw [add_tsub_cancel_left] at f
    have t := zero_le_one.trans (price_one k m (1/ε) L δ p)
    exact ⟨(positive k m ok v a e).grow t f,(positive_uniform k m ok v a e).grow t f⟩
  rw [if_neg (not_lt.mpr b)]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le b
  have f := fact_expand r (r+m)
  rw [add_tsub_cancel_left] at f
  have t := zero_le_one.trans (Fold.all_one r (r+m) (1/ε) L δ)
  have g := expansion r m ok v a e
  exact ⟨g.1.grow t f,g.2.2.grow t f⟩

theorem theorem_one (r k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ L ε δ p : ℝ, Admissible L ε δ p →
      Order (AllPoints r k L ε δ) (allPrice r k (1/ε) L δ) D ∧
      Order (Worst r k L ε δ p) (riskPrice r k (1/ε) L δ p) D ∧
      Order (UniformBudget r k L ε δ p) (riskPrice r k (1/ε) L δ p) D :=
  ⟨factor r k,factor_one _ _,fun _ _ _ _ h => ⟨all_scales r k h,risk_scales r k h⟩⟩

/-- Least alphabet version, with a bound on every passing code under uniform volume. -/
theorem least_sizes (r k : ℕ) (h : Admissible L ε δ p) :
    let D := factor r k
    let T := riskPrice r k (1/ε) L δ p
    let U := allPrice r k (1/ε) L δ
    (Worst r k L ε δ p (Mp r k L ε δ p) ∧ T ≤ D * Mp r k L ε δ p ∧
      (Mp r k L ε δ p:ℝ) ≤ D*T) ∧
    (AllPoints r k L ε δ (Mall r k L ε δ) ∧ U ≤ D * Mall r k L ε δ ∧
      (Mall r k L ε δ:ℝ) ≤ D*U) ∧
    ∀ M (C : RealCode r k M L), Pass C (uniform r) ε δ p → T ≤ D*M :=
  ⟨(risk_scales r k h).1.minimum_bounds,(all_scales r k h).minimum_bounds,
    fun M F g => (risk_scales r k h).2.1 M ⟨F,g⟩⟩

/-- The nondegenerate exceptional formula, with the original r,k indexing.
The Finset minimum contains exactly the all-points tail term and A_j. -/
theorem exceptional_price {r k : ℕ} (a : 0 < k) (b : k < r) (d : 0 < δ) (q : 0 < p)
    (N : ℝ) :
    riskPrice r k N L δ p =
      max (max 1 (N^r * δ^k))
        ((insert (N^(r-k)) ((Finset.Icc 1 k).image
          (fun j => N^(r-j+1) * (δ * max 1 (1/(L*p^(1/(j:ℝ)))))^(k-j+1)))).min'
            ⟨_,Finset.mem_insert_self _ _⟩) := by
  rw [riskPrice,if_neg a.ne',if_neg d.ne',if_pos b,price,floorPrice,volumePrice,
    Nat.add_sub_of_le b.le,best,if_neg q.ne']
  have e : offers k (r-k) N L δ p = insert (N^(r-k)) ((Finset.Icc 1 k).image
      (fun j => N^(r-j+1) * (δ * max 1 (1/(L*p^(1/(j:ℝ)))))^(k-j+1))) := by
    unfold offers
    congr 1
    apply Finset.image_congr
    intro j hj
    rw [stage_formula (Finset.mem_Icc.mp hj).2,Nat.add_sub_of_le b.le]
  simp only [e]

end
end Channel
