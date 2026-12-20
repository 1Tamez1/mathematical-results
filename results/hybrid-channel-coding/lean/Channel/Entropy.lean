import Channel.TestMinimum
import Channel.PublicOrders

/-! Shannon entropy of a discrete public seed. A successful design
below the all-points budget has no atom heavier than the error budget.
The lower bound allows countably many seeds and infinite entropy. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {r k m M P : ℕ} {L ε δ p D : ℝ} {F : Ω → RealCode r k M L}

def bits (x : ℝ) := Real.log x / Real.log 2

def entropy {Y : Type} [MeasurableSpace Y] (ν : Measure Y) :=
  ∑' y : Y, ENNReal.ofReal (bits (ν.real {y})⁻¹) * ν {y}

lemma atom_sum (ρ : Measure Ω) [IsProbabilityMeasure ρ] : (∑' y, ρ {y}) = 1 := by
  have d : Pairwise (fun i j : Ω => Disjoint ({i} : Set Ω) {j}) :=
    fun _ _ h => Set.disjoint_singleton.mpr h
  have w := measure_iUnion (μ:=ρ) (f:=fun i => {i}) d (fun i => measurableSet_singleton i)
  have e : (⋃ i : Ω, ({i} : Set Ω)) = Set.univ := by ext; simp
  rw [← w,e,measure_univ]

lemma bits_mono {x y : ℝ} (u : 0 < x) (q : x ≤ y) : bits x ≤ bits y :=
  div_le_div_of_nonneg_right (Real.log_le_log u q) (Real.log_nonneg (by norm_num))

lemma entropy_lower (b : Joint F) (g : Actual F ρ ε δ p) (h : ¬AllPoints r k L ε δ M)
    (q : 0 < p) : ENNReal.ofReal (bits p⁻¹) ≤ entropy ρ := by
  have v := Lottery.atom b g h
  calc
    _ = ∑' i, ENNReal.ofReal (bits p⁻¹) * ρ {i} := by
      rw [ENNReal.tsum_mul_left,atom_sum,mul_one]
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro i
      by_cases z : ρ {i} = 0
      · simp [z]
      have a : 0 < ρ.real {i} := ENNReal.toReal_pos z (measure_ne_top ρ _)
      have le : p⁻¹ ≤ (ρ.real {i})⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le a (v i)
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (bits_mono (by positivity) le)) bot_le

lemma countable_zero (b : Joint F) (g : Actual F ρ ε δ 0) : AllPoints r k L ε δ M := by
  by_contra h
  have q (t : Ω) : ρ {t} = 0 := by
    by_contra f
    exact (ENNReal.toReal_pos f (measure_ne_top ρ _)).not_ge (Lottery.atom b g h t)
  have := atom_sum ρ
  simp [q] at this

lemma coins_atom (t : Fin P) : (coins P).real {t} = (P:ℝ)⁻¹ := by
  have e (E : Set (Fin P)) (h : E = {t}) : univ.filter (fun i => i ∈ E) = {t} := by
    ext; simp [h]
  rw [coins_real,e _ rfl,card_singleton,Nat.cast_one,one_div]

lemma coins_entropy (u : 0 < P) : entropy (coins P) = ENNReal.ofReal (bits P) := by
  haveI := coins_prob u
  simp only [entropy,coins_atom,inv_inv,ENNReal.tsum_mul_left,atom_sum,mul_one]

lemma log_seed_bound (u : 0 < P) (q : 0 < p) (c : p * P ≤ D) :
    bits P ≤ bits p⁻¹ + bits D := by
  have f : 0 < D := (by positivity : 0 < p * P).trans_le c
  have v : (P:ℝ) ≤ p⁻¹*D := (le_inv_mul_iff₀ q).mpr c
  refine (bits_mono (by positivity) v).trans_eq ?_
  rw [bits,bits,bits,Real.log_mul (by positivity) f.ne',add_div]

theorem short_entropy (k m : ℕ) (h : Admissible L ε δ p) (d : 0 < δ) (q : 0 < p) :
    let D := comparison k m
    ∃ A P, Shared (k+m) k L ε δ p A P ∧ (A:ℝ) ≤ D*Mp (k+m) k L ε δ p ∧
      p*P ≤ D ∧ entropy (coins P) ≤ ENNReal.ofReal (bits p⁻¹ + bits D) := by
  obtain ⟨g,_,_,_,A,P,s,b,w,_⟩ := theorem_ten k m h d
  have t := zero_le_one.trans (fixed_comparison k m).one
  refine ⟨A,P,s,w.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr g) t),b,?_⟩
  rw [coins_entropy s.1]
  exact ENNReal.ofReal_le_ofReal (log_seed_bound s.1 q b)

theorem necessary_seeds (s : Shared r k L ε δ p M P) (h : ¬AllPoints r k L ε δ M) :
    1 ≤ p*P := le_of_not_gt (fun z => h (s.all_of_small z))

/-- Where a constant multiple of the optimal budget still cannot buy
uniform correctness, the discrete entropy bounds match to an additive
dimension-only constant. -/
theorem sharp_entropy (k m : ℕ) (h : Admissible L ε δ p) (d : 0 < δ) (q : 0 < p)
    (gap : comparison k m * Mp (k+m) k L ε δ p < Mall (k+m) k L ε δ) :
    let D := comparison k m
    ∃ A P, Shared (k+m) k L ε δ p A P ∧ (A:ℝ) ≤ D*Mp (k+m) k L ε δ p ∧
      1 ≤ p*P ∧ p*P ≤ D ∧ ENNReal.ofReal (bits p⁻¹) ≤ entropy (coins P) ∧
        entropy (coins P) ≤ ENNReal.ofReal (bits p⁻¹ + bits D) := by
  obtain ⟨A,P,c,b,t,e⟩ := short_entropy k m h d q
  have v : ¬AllPoints (k+m) k L ε δ A := by
    intro w
    have le : Mall (k+m) k L ε δ ≤ A := min_le_code w
    exact gap.not_ge ((Nat.cast_le.mpr le).trans b)
  refine ⟨A,P,c,b,necessary_seeds c v,t,?_,e⟩
  rw [coins_entropy c.1]
  have z : p⁻¹ ≤ P := by
    rw [← one_div,div_le_iff₀' q]
    exact necessary_seeds c v
  exact ENNReal.ofReal_le_ofReal (bits_mono (by positivity) z)

end
end Channel
