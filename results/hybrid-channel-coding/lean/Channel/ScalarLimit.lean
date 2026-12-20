import Channel.ScalarWeighted
import Channel.ScalarTagless

/-! A one-symbol threshold and a least seed support, with no restriction
on how the public probabilities are allocated. The lower noise comparison
uses just normalized input volume. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {m P : ℕ} {ε p δ L : ℝ} {ω : ℝ → ℝ}

lemma support (s : Shape ω) (z : 0 < m) (a : 0 < P) (u : 0 < ε) (e : ε ≤ 1)
    (o : 0 ≤ δ) (v : δ ≤ 1) (q : 0 ≤ p) (h : p ≤ 1/2)
    (f : constant m < 1/ε) (g : Weighted (1+m) ω ε δ p P 1) :
    (m:ℝ) ≤ p*P ∧ δ ≤ constant m * threshold m ω ε p := by
  apply from_fee s z u e o q h f
  simpa using (weighted s m a u e o v q h).1 1 g

lemma volume (s : Shape ω) (z : 0 < m) (u : 0 < ε) (e : ε ≤ 1) (o : 0 ≤ δ)
    (v : δ ≤ 1) (q : 0 ≤ p) (h : p ≤ 1/2) (f : factor m < 1/ε)
    (g : Uniform (1+m) ω ε δ p 1) :
    δ ≤ factor m * threshold m ω ε p := by
  apply from_rate s z u e o q h (factor_ge _) f
  rcases o.eq_or_lt with y|y
  · subst δ
    simpa [rate,stage] using factor_ge m
  simpa using (positive s m u e y v q h).2.1 1 g

theorem least_support (s : Shape ω) (z : 0 < m) (u : 0 < ε) (e : ε ≤ 1)
    (o : 0 ≤ δ) (v : δ ≤ 1) (q : 0 < p) (h : p ≤ 1/2) (f : constant m < 1/ε)
    (w : 4*overhead m*δ ≤ threshold m ω ε p) :
    IsLeast {P : ℕ | 0 < P ∧ Weighted (1+m) ω ε δ p P 1} ⌈(m:ℝ)/p⌉₊ ∧
    Family (1+m) ω ε δ p 1 ⌈(m:ℝ)/p⌉₊ := by
  have a : 0 < ⌈(m:ℝ)/p⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have t := sufficient s z a u e o q.le h ((div_le_iff₀' q).mp (Nat.le_ceil _)) w
  refine ⟨⟨⟨a,unweight (certified t)⟩,?_⟩,t⟩
  rintro P ⟨b,g⟩
  exact Nat.ceil_le.mpr ((div_le_iff₀' q).mpr (support s z b u e o v q.le h f g).1)

lemma linear_scale (m : ℕ) (u : 0 < ε) :
    threshold m (linear L) ε p = ε^(1+m) * min 1 (L*p) := by
  rw [threshold,mul_min_of_nonneg _ _ (by positivity),mul_one,linear,pow_add,pow_one]
  congr 1
  ring

theorem lip_least (z : 0 < m) (h : Admissible L ε δ p) (q : 0 < p)
    (f : constant m < 1/ε) (w : 4*overhead m*δ ≤ ε^(1+m)*min 1 (L*p)) :
    IsLeast {P : ℕ | 0 < P ∧ ∃ ρ : Measure (Fin P), IsProbabilityMeasure ρ ∧
      Seed.Budget ρ (1+m) 1 L ε δ p 1} ⌈(m:ℝ)/p⌉₊ ∧
    Shared (1+m) 1 L ε δ p 1 ⌈(m:ℝ)/p⌉₊ := by
  rw [← linear_scale m h.acc] at w
  obtain ⟨b,y⟩ := least_support (linear_shape h.slope) z h.acc h.coarse h.noise
    h.bounded q h.half f w
  have t := shared (zero_le_one.trans h.slope) y
  refine ⟨⟨⟨t.1,coins _,coins_prob t.1,Seed.of_shared t (zero_le_one.trans h.slope)⟩,?_⟩,t⟩
  rintro P ⟨a,ρ,e,F,j,u⟩
  exact b.2 ⟨a,ρ,fun i => convert (F i) (j.legal i) (recover (F i)),e,u⟩

end
end Channel.Modulus.Seeded
