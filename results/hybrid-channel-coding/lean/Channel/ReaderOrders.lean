import Channel.ReaderZero

/-! A hidden seed and a decoder fixed before the prior suffice at
all scales. Finite support still has the all-points price at risk zero. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {r k m P M : ℕ} {L ε δ p : ℝ}

theorem private_short (r k : ℕ) (h : Admissible L ε δ p) :
    ReaderOffer r k L ε δ p (if p = 0 then allPrice r k (1/ε) L δ
      else riskPrice r k (1/ε) L δ p) := by
  rcases h.risk.eq_or_lt with q|q
  · rw [if_pos q.symm]
    exact reader_all r k h
  rw [if_neg q.ne']
  rcases h.noise.eq_or_lt with d|d
  · subst δ
    rcases Nat.eq_zero_or_pos k with z|z
    · subst k
      exact reader_plain r h
    obtain ⟨P,t,g,w⟩ := private_finite_one r z h q
    refine ⟨1,P,t,g,fun v => (q.ne' v).elim,
      w.trans ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
    simpa [riskPrice,z.ne',q.ne'] using reader_one r k
  exact reader_positive r k h d q

lemma private_upper (r k : ℕ) (h : Admissible L ε δ p) :
    ∃ M, Private r k L ε δ p M ∧ (M:ℝ) ≤ readerCost r k * riskPrice r k (1/ε) L δ p := by
  by_cases z : δ = 0 ∧ 2 ≤ k
  · obtain ⟨rfl,z⟩ := z
    refine ⟨1,⟨ℝ,inferInstance,inferInstance,Ray.shiftLaw,Ray.shift_prob,
      private_diffuse_one r z h⟩,?_⟩
    simpa [riskPrice,show k ≠ 0 by omega,show k ≠ 1 by omega] using reader_one r k
  obtain ⟨M,P,b,g,_,_,w⟩ := private_short r k h
  refine ⟨M,(show PrivateFinite r k L ε δ p M from ⟨P,b,g⟩).privateCode,?_⟩
  rcases h.risk.eq_or_lt with q|q
  · rw [if_pos q.symm] at w
    have n := (one_le_div h.acc).mpr h.coarse
    rcases h.noise.eq_or_lt with d|d
    · subst δ
      rcases Nat.eq_zero_or_pos k with t|t
      · subst k
        rw [riskPrice,if_pos rfl,← no_output_price r n h.slope h.noise h.bounded]
        exact w
      have e : k = 1 := by
        have := mt (And.intro (rfl : (0:ℝ)=0)) z
        omega
      subst k
      rw [riskPrice,if_neg one_ne_zero,if_pos rfl,if_pos ⟨rfl,q.symm⟩]
      rcases le_total 1 r with a|a
      · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
        rw [zero_price 1 m h.acc h.coarse h.slope] at w
        rwa [add_tsub_cancel_left]
      rw [zero_expansion a (zero_le_one.trans n) h.slope] at w
      rwa [Nat.sub_eq_zero_of_le a,pow_zero]
    rw [same_price r k n h.slope h.noise h.bounded (Or.inr ⟨q.symm,d⟩)]
    exact w
  rwa [if_neg q.ne'] at w

lemma private_lower (r k : ℕ) (h : Admissible L ε δ p)
    (w : FixedReader r k L ε δ p M) :
    riskPrice r k (1/ε) L δ p ≤ readerCost r k*M := by
  have v := (every_law_iff (zero_le_one.trans h.slope) h.acc.le h.noise).mp w.everyLaw
  exact ((risk_scales r k h).1.1 M v).trans
    (mul_le_mul_of_nonneg_right (reader_factor r k) (by positivity))

theorem receiver (r k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ L ε δ p : ℝ, Admissible L ε δ p →
      let T := riskPrice r k (1/ε) L δ p
      let S := if p = 0 then allPrice r k (1/ε) L δ else T
      Order (FixedReader r k L ε δ p) T D ∧ Order (Private r k L ε δ p) T D ∧
        Order (PrivateFinite r k L ε δ p) S D ∧
        ∃ M P, 0 < P ∧ PrivateWith (coins P) r k L ε δ p M ∧ (p = 0 → P = 1) ∧
          p*P ≤ D ∧ (M:ℝ) ≤ D*S := by
  refine ⟨readerCost r k,reader_one _ _,?_⟩
  intro L ε δ p h
  have l := zero_le_one.trans h.slope
  have f {A} (c : Private r k L ε δ p A) := c.fixed l h.acc.le h.noise h.risk
  obtain ⟨M,b,g⟩ := private_upper r k h
  obtain ⟨N,P,t,w,_,_,v⟩ := private_short r k h
  refine ⟨⟨fun _ a => private_lower r k h a,M,f b,g⟩,
    ⟨fun _ a => private_lower r k h (f a),M,b,g⟩,⟨?_,N,⟨P,t,w⟩,v⟩,private_short r k h⟩
  intro A a
  split
  next q =>
    subst p
    have e := (private_zero l h.acc.le h.noise).mp a
    have u := (everywhere_iff l h.acc.le h.noise).mp e
    exact ((all_scales r k h).1 A u).trans
      (mul_le_mul_of_nonneg_right (reader_factor r k) (by positivity))
  exact private_lower r k h (f a.privateCode)

end
end Channel.Domain
