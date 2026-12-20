import Channel.FairPrice
import Channel.FairRays

/-! A bound on single-seed masses suffices at every noise level.
The source is a supplied law. The decoder is independent of the seed. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {r k M : ℕ} {L ε δ p : ℝ}

def lightCost (r k : ℕ) := readerCost r k * 2^k

lemma light_reader (r k : ℕ) : readerCost r k ≤ lightCost r k :=
  le_mul_of_one_le_right (zero_le_one.trans (reader_one r k)) (one_le_pow₀ (by norm_num))

lemma light_one (r k : ℕ) : 1 ≤ lightCost r k :=
  (reader_one _ _).trans (light_reader r k)

lemma light_zero (ρ : Measure Y) [IsProbabilityMeasure ρ] (r k : ℕ)
    (h : Admissible L ε δ 0) (a : ∀ y, ρ.real {y} ≤ 0) :
    ∃ M, PrivateWith ρ r k L ε δ 0 M ∧ (M:ℝ) ≤ lightCost r k * riskPrice r k (1/ε) L δ 0 := by
  by_cases z : δ = 0 ∧ 2 ≤ k
  · obtain ⟨rfl,z⟩ := z
    refine ⟨1,rays_atomless ρ r z h a,?_⟩
    simpa [riskPrice,show k ≠ 0 by omega,show k ≠ 1 by omega] using light_one r k
  have b : 0 < δ ∨ 0 < (0:ℝ) ∨ k ≤ 1 ∨ r ≤ k := by
    rcases h.noise.eq_or_lt with q|q
    · exact Or.inr (Or.inr (Or.inl (by have := mt (And.intro q.symm) z; omega)))
    exact Or.inl q
  obtain ⟨M,P,w,_,g⟩ := finite_upper r k h b
  have l := zero_le_one.trans h.slope
  have t := (everywhere_iff l h.acc.le h.noise).mpr (w.all_of_small (by simp))
  have v : smallCost r k ≤ readerCost r k := le_max_left _ _
  exact ⟨M,t.privateWith l h.risk _,g.trans (mul_le_mul_of_nonneg_right
    (v.trans (light_reader _ _)) (zero_le_one.trans
      (risk_one r k ((one_le_div h.acc).mpr h.coarse) L δ 0)))⟩

lemma light_upper (ρ : Measure Y) [IsProbabilityMeasure ρ] (r k : ℕ)
    (h : Admissible L ε δ p) (a : ∀ y, ρ.real {y} ≤ p/seedCap r k) :
    ∃ M, PrivateWith ρ r k L ε δ p M ∧ (M:ℝ) ≤ lightCost r k * riskPrice r k (1/ε) L δ p := by
  rcases h.risk.eq_or_lt with t|t
  · subst p
    exact light_zero ρ r k h (by simpa using a)
  have f : Admissible L ε δ (p/2) := ⟨h.slope,h.acc,h.coarse,h.noise,h.bounded,
    (half_pos t).le,(half_le_self t.le).trans h.half⟩
  obtain ⟨M,P,_,v,w,g⟩ := private_menu r k f (half_pos t)
  have e := risk_stable r k ((one_le_div h.acc).mpr h.coarse)
    (zero_lt_one.trans_le h.slope) h.noise t (half_pos t) (by norm_num : (1:ℝ) ≤ 2) (by linarith)
  refine ⟨M,w.recode ρ v t (h.half.trans (by norm_num)) a,?_⟩
  rw [lightCost,mul_assoc]
  exact g.trans (mul_le_mul_of_nonneg_left e (zero_le_one.trans (reader_one r k)))

lemma PublicBudget.test (w : PublicBudget ρ r k L ε δ p M) (h : Admissible L ε δ p) :
    Worst r k L ε δ p M := by
  obtain ⟨F,c,g⟩ := w
  have l := zero_le_one.trans h.slope
  apply (every_law_iff l h.acc.le h.noise).mp
  intro ν b
  obtain ⟨y,G,e,v⟩ := g.select c l h.acc.le h.noise h.risk ν
  exact ⟨F y,G,e,v⟩

theorem light_sources (r k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
      (ρ : Measure Y) [IsProbabilityMeasure ρ], ∀ L ε δ p, Admissible L ε δ p →
      (∀ y, ρ.real {y} ≤ p/seedCap r k) →
      let T := riskPrice r k (1/ε) L δ p
      Order (PublicBudget ρ r k L ε δ p) T D ∧ Order (PrivateWith ρ r k L ε δ p) T D := by
  refine ⟨lightCost r k,light_one _ _,?_⟩
  intro Y ms sy ρ pr L ε δ p h a
  obtain ⟨M,c,v⟩ := light_upper ρ r k h a
  have t (B) (w : PublicBudget ρ r k L ε δ p B) :=
    ((risk_scales r k h).1.1 B (w.test h)).trans (mul_le_mul_of_nonneg_right
      ((reader_factor _ _).trans (light_reader _ _)) (by positivity))
  exact ⟨⟨t,M,c.public,v⟩,⟨fun B w => t B w.public,M,c,v⟩⟩

theorem light_test (ρ : Measure Y) [IsProbabilityMeasure ρ] (r k : ℕ)
    (h : Admissible L ε δ p) (d : 0 < δ) (a : ∀ y, ρ.real {y} ≤ p/seedCap r k) :
    let G := MG r k L ε δ p
    let B := Mp r k L ε δ p
    let D := lightCost r k * factor r k
    G ≤ B ∧ (∀ M, PublicBudget ρ r k L ε δ p M → B ≤ M) ∧
      ∃ M, PrivateWith ρ r k L ε δ p M ∧ (M:ℝ) ≤ D*G := by
  obtain ⟨M,c,v⟩ := light_upper ρ r k h a
  have w := (test_scales r k h d).1 _ (test_attained _ _ h)
  refine ⟨test_le_worst _ _ h,fun _ y => min_le_code (y.test h),M,c,?_⟩
  rw [mul_assoc]
  exact v.trans (mul_le_mul_of_nonneg_left w (zero_le_one.trans (light_one r k)))

end
end Channel.Domain
