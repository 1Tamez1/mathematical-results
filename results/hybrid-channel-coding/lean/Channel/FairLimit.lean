import Channel.FairRays
import Channel.SeedThreshold

/-! Noiseless prescribed randomness for at least two channels,
including mixed laws with no finite set of mass greater than p. -/
namespace Channel.Seed
open MeasureTheory
open scoped Classical
noncomputable section

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {r k m : ℕ} {L ε p A : ℝ}

theorem finite_or_one (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (r : ℕ) (o : 2 ≤ k) (u : 0 < ε) (e : ε ≤ 1) (l : 1 ≤ L) (q : 0 ≤ p) :
    (∃ b, Critical ρ p b ∧
      Order (Budget ρ r k L ε 0 p) ((1/ε)^(r-(b+1)*k)) (factor r k)) ∨
    ((∀ T : Finset Y, ρ.real T ≤ p) ∧ Domain.PrivateWith ρ r k L ε 0 p 1 ∧
      size ρ r k L ε 0 p = 1) := by
  by_cases a : ∃ T : Finset Y, p < ρ.real T
  · obtain ⟨b,w⟩ := critical_of_finite q a
    exact Or.inl ⟨b,w,w.noiseless r (by omega) u e l⟩
  push_neg at a
  have v := Domain.rays_law ρ o l u e q (r:=r) (fun T _ => a T)
  have f := (Domain.public_iff (zero_le_one.trans l) u.le le_rfl).mp v.public
  refine Or.inr ⟨a,v,le_antisymm (min_le_code f) ?_⟩
  have z : Budget ρ r k L ε 0 p (size ρ r k L ε 0 p) := min_spec ⟨1,f⟩
  obtain ⟨G,_,_⟩ := z
  obtain ⟨y,_⟩ := (ae_of_all ρ (fun _ => True.intro)).exists
  exact_mod_cast code_one (G y)

theorem prescribed_iff (o : 2 ≤ k) (u : 0 < ε) (e : ε ≤ 1) (l : 1 ≤ L)
    (w : loss r*A < 1/ε) (j : (k:ℝ) ≤ A) (q : 0 ≤ p) :
    Affordable ρ r k m L ε 0 p A ↔
      ∀ T : Finset Y, T.card ≤ required r k m → ρ.real T ≤ p := by
  have kpos : 0 < k := by omega
  refine ⟨fun f => f.cap kpos u e (zero_le_one.trans l) le_rfl w q,fun v => ?_⟩
  rcases finite_or_one ρ r o u e l q with ⟨b,c,_⟩|⟨_,f,_⟩
  · have y : required r k m ≤ b := by
      obtain ⟨T,a,z⟩ := c.witness
      exact Nat.le_of_not_gt fun t => z.not_ge (v T (by omega))
    obtain ⟨P,z,f,t,s⟩ := c.compress
    obtain ⟨M,B,C⟩ := Family.cost z kpos u e l (noise_spec r b z kpos u e).1.le
    exact ⟨_,B.recode (zero_le_one.trans l) t s,C.trans
      (mul_le_mul j (pow_le_pow_right₀ ((one_le_div u).mpr e) ((required_iff kpos).mp y))
        (by positivity) ((Nat.cast_nonneg _).trans j))⟩
  refine ⟨1,(Domain.public_iff (zero_le_one.trans l) u.le le_rfl).mp f.public,?_⟩
  rw [Nat.cast_one]
  exact one_le_mul_of_one_le_of_one_le ((show (1:ℝ) ≤ k by exact_mod_cast kpos).trans j)
    (one_le_pow₀ ((one_le_div u).mpr e))

end
end Channel.Seed
