import Channel.Entropy

/-! Noiseless separation of the all-points and prior criteria.
No fixed prior can witness a diverging all-points lower bound in this
range. Even a countable public seed cannot attain the diffuse order. -/
namespace Channel
open Presentation.Mesh MeasureTheory
noncomputable section

variable {r k M : ℕ} {L ε δ p : ℝ}

theorem finite_public_zero :
    FinitePublic r k L ε δ 0 M ↔ AllPoints r k L ε δ M := by
  constructor
  · rintro ⟨P,v,F,b,q⟩
    exact ⟨F ⟨0,v⟩,b _,q.all (by simp) _⟩
  exact fun a => (a.shared le_rfl).finite_public

theorem finite_size_zero (r k : ℕ) (L ε δ : ℝ) :
    Mpub r k L ε δ 0 = Mall r k L ε δ := by
  have t : FinitePublic r k L ε δ 0 = AllPoints r k L ε δ :=
    funext fun _ => propext finite_public_zero
  rw [Mpub,t,Mall]

theorem public_size_one (r : ℕ) (u : 0 < ε) (v : ε ≤ 1) (l : 1 ≤ L) (q : 0 ≤ p) (e : p ≤ 1)
    (b : r ≤ k ∨ 2 ≤ k ∨ 1 ≤ k ∧ 0 < p) :
    Mlot r k L ε 0 p = 1 :=
  single_message (lottery_one r u v l q e b) (fun _ z => (z.worst u.le le_rfl).one)

theorem tail_all (r k : ℕ) (u : 0 < ε) (v : ε ≤ 1) (l : 1 ≤ L) (δ : ℝ)
    (d : 0 ≤ δ) (e : δ ≤ 1) :
    (1/ε)^(r-k) ≤ factor r k * Mall r k L ε δ := by
  have h : Admissible L ε δ 0 := ⟨l,u,v,d,e,le_rfl,by norm_num⟩
  exact ((le_max_right _ _).trans (le_max_left _ _)).trans (least_sizes r k h).2.1.2.1

theorem uniform_gap (a : 2 ≤ k) (b : k < r) (l : 1 ≤ L) (W : ℝ) (w : 1 ≤ W)
    (u : 0 < ε) (v : ε < 1 / (factor r k * W)) :
    Worst r k L ε 0 0 1 ∧ UniformBudget r k L ε 0 0 1 ∧
      Mp r k L ε 0 0 = 1 ∧ Mlot r k L ε 0 0 = 1 ∧
      Mpub r k L ε 0 0 = Mall r k L ε 0 ∧ W < Mall r k L ε 0 := by
  have h := factor_one r k
  have t := zero_lt_one.trans_le h
  have f := one_le_mul_of_one_le_of_one_le h w
  have g : factor r k * W < 1/ε := by
    rw [lt_div_iff₀ u,mul_comm]
    exact (lt_div_iff₀ (zero_lt_one.trans_le f)).mp v
  have y : 1 ≤ 1/ε := f.trans g.le
  have e := (one_le_div u).mp y
  obtain ⟨q,M⟩ := noiseless_one (k:=k) r u e l le_rfl (Or.inr (Or.inl a))
  refine ⟨q,q _ (uniform_prior r),M,public_size_one r u e l le_rfl zero_le_one
    (Or.inr (Or.inl a)),finite_size_zero _ _ _ _ _,?_⟩
  have z : 1/ε ≤ (1/ε)^(r-k) := by
    simpa using pow_le_pow_right₀ y (show 1 ≤ r-k by omega)
  exact lt_of_mul_lt_mul_left (g.trans_le (z.trans (tail_all r k u e l 0 le_rfl zero_le_one))) t.le

theorem countable_obstruction {Ω : Type} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {F : Ω → RealCode r k M L} (b : Joint F) (z : Actual F ρ ε δ 0) :
    Mall r k L ε δ ≤ M := min_le_code (countable_zero b z)

end
end Channel
