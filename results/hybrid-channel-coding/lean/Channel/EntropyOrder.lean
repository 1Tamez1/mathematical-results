import Channel.UniformGap

/-! Sharp discrete seed cost for all channels with positive allowed
failure. The seed space may be uncountable with a discrete law. -/
namespace Channel
open MeasureTheory Presentation.Mesh Filter
open scoped ENNReal
noncomputable section

variable {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] {ρ : Measure Y}
    [IsProbabilityMeasure ρ] {r k M : ℕ} {L ε δ p : ℝ} {F : Y → RealCode r k M L}

def DiscreteSeed {Z : Type} [MeasurableSpace Z] (ν : Measure Z) :=
  ∃ S : Set Z, S.Countable ∧ ∀ᵐ z ∂ν, z ∈ S

lemma DiscreteSeed.total (t : DiscreteSeed ρ) : (∑' i, ρ {i}) = 1 := by
  obtain ⟨S,h,e⟩ := t
  haveI := h.to_subtype
  have z : ρ Sᶜ = 0 := ae_iff.mp e
  have m : Function.support (fun i => ρ {i}) ⊆ S := by
    intro i u
    by_contra v
    exact u (measure_mono_null (Set.singleton_subset_iff.mpr v) z)
  have q : Pairwise (fun i j : S => Disjoint ({(i:Y)} : Set Y) {j.val}) :=
    fun _ _ n => Set.disjoint_singleton.mpr (fun f => n (Subtype.ext f))
  have w := measure_iUnion (μ:=ρ) (f:=fun i : S => {(i:Y)}) q (fun i => measurableSet_singleton i.val)
  have a : (⋃ i : S, ({(i:Y)} : Set Y)) = S := by ext; simp
  rw [← tsum_subtype_eq_of_support_subset m,← w,a]
  exact (prob_compl_eq_zero_iff h.measurableSet).mp z

lemma DiscreteSeed.obstruction (t : DiscreteSeed ρ) (b : Joint F) (z : Actual F ρ ε δ 0) :
    AllPoints r k L ε δ M := by
  by_contra h
  have e (i : Y) : ρ {i} = 0 := by
    by_contra n
    exact (ENNReal.toReal_pos n (measure_ne_top ρ _)).not_ge (Lottery.atom b z h i)
  have := t.total
  simp [e] at this

lemma DiscreteSeed.lower (t : DiscreteSeed ρ) (b : Joint F) (z : Actual F ρ ε δ p)
    (h : ¬AllPoints r k L ε δ M) (q : 0 < p) : ENNReal.ofReal (bits p⁻¹) ≤ entropy ρ := by
  calc
    _ = ∑' i, ENNReal.ofReal (bits p⁻¹) * ρ {i} := by
      rw [ENNReal.tsum_mul_left,t.total,mul_one]
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro i
      by_cases v : ρ {i} = 0
      · simp [v]
      have a : 0 < ρ.real {i} := ENNReal.toReal_pos v (measure_ne_top ρ _)
      have e : p⁻¹ ≤ (ρ.real {i})⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le a (Lottery.atom b z h i)
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (bits_mono (by positivity) e)) bot_le

def seedCost (r k : ℕ) := smallCost r k * factor r k

lemma seed_one (r k : ℕ) : 1 ≤ seedCost r k :=
  one_le_mul_of_one_le_of_one_le (small_one _ _) (factor_one _ _)

def Tight (r k : ℕ) (L ε δ p : ℝ) :=
  let D := seedCost r k
  let B := D * Mp r k L ε δ p
  (∀ (M : ℕ), (M:ℝ) ≤ B → ¬AllPoints r k L ε δ M) ∧
  ∃ A P, Shared r k L ε δ p A P ∧ (A:ℝ) ≤ B ∧ 1 ≤ p*P ∧ p*P ≤ D ∧
    ENNReal.ofReal (bits p⁻¹) ≤ entropy (coins P) ∧
    entropy (coins P) ≤ ENNReal.ofReal (bits p⁻¹ + bits D)

theorem Tight.lower (t : Tight r k L ε δ p) (q : 0 < p)
    (u : (M:ℝ) ≤ seedCost r k * Mp r k L ε δ p)
    (a : DiscreteSeed ρ) (b : Joint F) (z : Actual F ρ ε δ p) :
    ENNReal.ofReal (bits p⁻¹) ≤ entropy ρ := a.lower b z (t.1 _ u) q

theorem tight_of_gap (h : Admissible L ε δ p) (q : 0 < p)
    (g : seedCost r k * Mp r k L ε δ p < Mall r k L ε δ) :
    Tight r k L ε δ p := by
  have w (M : ℕ) (u : (M:ℝ) ≤ seedCost r k * Mp r k L ε δ p) :
      ¬AllPoints r k L ε δ M :=
    fun v => g.not_ge ((Nat.cast_le.mpr (show Mall r k L ε δ ≤ M from min_le_code v)).trans u)
  obtain ⟨A,P,c,b,t⟩ := finite_upper r k h (Or.inr (Or.inl q))
  have e := zero_le_one.trans (small_one r k)
  have z := t.trans (mul_le_mul_of_nonneg_left (least_sizes r k h).1.2.1 e)
  rw [← mul_assoc,← seedCost] at z
  have j := necessary_seeds c (w _ z)
  have d : p*P ≤ seedCost r k := b.trans (le_mul_of_one_le_right e (factor_one r k))
  refine ⟨w,A,P,c,z,j,d,?_,?_⟩
  · rw [coins_entropy c.1]
    have v : p⁻¹ ≤ (P:ℝ) := by rwa [← one_div,div_le_iff₀' q]
    exact ENNReal.ofReal_le_ofReal (bits_mono (by positivity) v)
  rw [coins_entropy c.1]
  exact ENNReal.ofReal_le_ofReal (log_seed_bound c.1 q d)

theorem entropy_along {ι : Type} {f : Filter ι} {L ε δ p : ι → ℝ}
    (h : ∀ᶠ i in f, Admissible (L i) (ε i) (δ i) (p i) ∧ 0 < p i)
    (g : Tendsto (fun i => (Mall r k (L i) (ε i) (δ i):ℝ) /
        Mp r k (L i) (ε i) (δ i) (p i)) f atTop) :
    ∀ᶠ i in f, Tight r k (L i) (ε i) (δ i) (p i) := by
  filter_upwards [h,g.eventually (eventually_gt_atTop (seedCost r k))] with i t v
  have a := zero_lt_one.trans_le (least_sizes r k t.1).1.1.one
  exact tight_of_gap t.1 t.2 ((lt_div_iff₀ a).mp v)

end
end Channel
