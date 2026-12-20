import Channel.Staircase

/-! The exceptional levels are covered by 2^n intervals of length d_n
for every n. Away from this null set and zero, only countably many
positive heights have to be distinguished. -/
namespace Channel.Modulus
open MeasureTheory Filter Finset
open scoped Classical Topology ENNReal
noncomputable section

def palette : Set ℝ :=
  Set.range (fun p : ℕ × ℕ => (p.1:ℝ) * weight p.2) ∩ Set.Ioi 0

lemma palette_countable : palette.Countable := (Set.countable_range _).mono Set.inter_subset_left

namespace Lengths

variable {ω : ℝ → ℝ} (A : Lengths ω) {x : ℝ}

def cover (n : ℕ) := ⋃ w : Word n, Set.Ioo (A.start n w) (A.finish n w)
def dust := ({0} : Set ℝ) ∪ ⋂ n, A.cover n

lemma dust_borel : MeasurableSet A.dust := by
  refine (measurableSet_singleton _).union (MeasurableSet.iInter fun n => ?_)
  exact MeasurableSet.iUnion fun w => measurableSet_Ioo

lemma volume_cover (n : ℕ) : volume (A.cover n) ≤ ENNReal.ofReal ((2:ℝ)^n * A.d n) := by
  refine (measure_iUnion_fintype_le volume (fun w : Word n =>
    Set.Ioo (A.start n w) (A.finish n w))).trans_eq ?_
  simp only [Real.volume_Ioo,finish,add_sub_cancel_left,sum_const,card_univ,word_size,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^n),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]

variable (s : Shape ω)
include s

theorem dust_null (g : Steep ω) : volume A.dust = 0 := by
  refine measure_union_null (measure_singleton _) (nonpos_iff_eq_zero.mp ?_)
  have v := ENNReal.tendsto_ofReal (A.small_total s g)
  rw [ENNReal.ofReal_zero] at v
  exact ge_of_tendsto v (Eventually.of_forall fun n =>
    (measure_mono (Set.iInter_subset A.cover n)).trans (A.volume_cover n))

lemma level_on_gap (q : 0 ≤ x) (h : x ∉ A.dust) : A.stairs x ∈ palette := by
  rw [dust,Set.mem_union,Set.mem_singleton_iff,Set.mem_iInter,not_or] at h
  obtain ⟨n,e⟩ := not_forall.mp h.2
  have g : A.begun n x ⊆ A.ended n x := by
    intro w v
    exact mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun t =>
      e (Set.mem_iUnion.mpr ⟨w,(mem_filter.mp v).2,t⟩)⟩
  have v : A.stairs x = A.lower n x := le_antisymm
    ((A.below_upper s x n).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card g)) (weight_pos _).le)) (A.above x n)
  exact ⟨⟨⟨(A.ended n x).card,n⟩,v.symm⟩,A.positive s (q.lt_of_ne (Ne.symm h.1))⟩

end Lengths
end
end Channel.Modulus

