import Channel.Waist
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! A lower bound on Hausdorff content using all countable covers,
and therefore on the Hausdorff measure, with the same fiber throughout. -/
namespace Channel.Waist
open Presentation.Mesh MeasureTheory Filter Topology Finset
open scoped ENNReal Classical
noncomputable section

variable {r k m : ℕ} {f : Vec r → Vec k} {y : Vec k}

def sectionAt (f : Vec r → Vec k) (y : Vec k) := unitBox r ∩ f ⁻¹' {y}

lemma geometric_budget {d : ℝ} (p : 0 < d) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∀ S : Finset ℕ, ∑ i ∈ S, a i ≤ d := by
  have t := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (d/2)
  refine ⟨_,fun i => ?_,fun S => (t.summable.sum_le_tsum S (fun _ _ => by positivity)).trans_eq ?_⟩
  · positivity
  rw [t.tsum_eq]
  ring

lemma inflate_diam (v : 0 < m) (t : Set (Vec r)) {a : ℝ} (p : 0 < a)
    (u : EMetric.diam t ≠ ⊤) :
    ∃ (c : Vec r) (ρ : ℝ), Metric.diam t ^ m + a = ρ ^ m ∧
      ∀ x ∈ t, dist x c < ρ := by
  have w : ∃ c : Vec r, ∀ x ∈ t, dist x c ≤ Metric.diam t := by
    rcases t.eq_empty_or_nonempty with z|⟨c,h⟩
    · exact ⟨0,by simp [z]⟩
    exact ⟨c,fun x hx => Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr u) hx h⟩
  obtain ⟨c,b⟩ := w
  have q : 0 ≤ Metric.diam t := Metric.diam_nonneg
  let ρ := (Metric.diam t ^ m + a)^((m:ℝ)⁻¹)
  have e : ρ ^ m = Metric.diam t ^ m + a := Real.rpow_inv_natCast_pow (by positivity) v.ne'
  refine ⟨c,ρ,e.symm,fun x hx => (b x hx).trans_lt ?_⟩
  apply (pow_lt_pow_iff_left₀ q (by unfold ρ; positivity) v.ne').mp
  rw [e]
  exact lt_add_of_pos_right _ p

theorem Large.finite_bill (h : Large f y) (e : ContinuousOn f (unitBox r)) (v : k < r)
    (t : ℕ → Set (Vec r)) (cov : sectionAt f y ⊆ ⋃ n, t n) (b : ∀ i, EMetric.diam (t i) ≠ ⊤)
    {d : ℝ} (p : 0 < d) :
    ∃ S : Finset ℕ, 1 / constant r k ≤ (∑ i ∈ S, Metric.diam (t i) ^ (r-k)) + d := by
  obtain ⟨a,pos,small⟩ := geometric_budget p
  choose c ρ power inside using fun i => inflate_diam (Nat.sub_pos_of_lt v) (t i) (pos i) (b i)
  have q (x) (vx : Cube x) (fy : f x = y) : ∃ i, dist x (c i) < ρ i := by
    obtain ⟨i,u⟩ := Set.mem_iUnion.mp (cov (show x ∈ sectionAt f y from ⟨vx,fy⟩))
    exact ⟨i,inside i x u⟩
  obtain ⟨S,w⟩ := h.open_cover e c ρ q
  refine ⟨S,((div_le_iff₀' (constant_pos _ _)).mpr w).trans ?_⟩
  simp only [← power,sum_add_distrib]
  exact add_le_add le_rfl (small S)

theorem Large.countable_cover (h : Large f y) (e : ContinuousOn f (unitBox r)) (v : k < r)
    (t : ℕ → Set (Vec r)) (cov : sectionAt f y ⊆ ⋃ n, t n) :
    ENNReal.ofReal (1 / constant r k) ≤ ∑' i, EMetric.diam (t i) ^ (r-k) := by
  let g (i : ℕ) := EMetric.diam (t i) ^ (r-k)
  by_cases z : ∑' i, g i = ⊤
  · change _ ≤ ∑' i, g i
    rw [z]
    exact le_top
  have b (i : ℕ) : EMetric.diam (t i) ≠ ⊤ := by
    intro w
    have q := ENNReal.sum_le_tsum (f:=g) {i}
    apply z
    apply top_unique
    simpa [g,w,ENNReal.top_pow (Nat.sub_pos_of_lt v).ne'] using q
  apply ENNReal.ofReal_le_of_le_toReal
  apply le_of_forall_pos_le_add
  intro d p
  obtain ⟨S,u⟩ := h.finite_bill e v t cov b p
  have a : ENNReal.ofReal (∑ i ∈ S, Metric.diam (t i) ^ (r-k)) ≤ ∑' i, g i := by
    have m (i) : 0 ≤ Metric.diam (t i) := Metric.diam_nonneg
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg (m i) _)]
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (f:=g) S)
    apply sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_pow (m i)]
    unfold Metric.diam g
    rw [ENNReal.ofReal_toReal (b i)]
  have l := ENNReal.toReal_mono z a
  rw [ENNReal.toReal_ofReal (sum_nonneg (fun _ _ => pow_nonneg Metric.diam_nonneg _))] at l
  exact u.trans (add_le_add l le_rfl)

theorem Large.hausdorff (h : Large f y) (e : ContinuousOn f (unitBox r)) (v : k < r) :
    ENNReal.ofReal (1 / constant r k) ≤ μH[((r-k:ℕ):ℝ)] (sectionAt f y) := by
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup_of_le 1 (le_iSup_of_le one_pos (le_iInf fun t =>
    le_iInf fun cov => le_iInf fun _ => ?_))
  refine (h.countable_cover e v t cov).trans (ENNReal.tsum_le_tsum fun i => ?_)
  rw [ENNReal.rpow_natCast]
  rcases (t i).eq_empty_or_nonempty with a|a
  · rw [a,EMetric.diam_empty,zero_pow (Nat.sub_pos_of_lt v).ne']
    exact zero_le _
  exact le_iSup_of_le a le_rfl

theorem hausdorff_waist (e : ContinuousOn f (unitBox r)) (v : k < r) :
    ∃ y ∈ f '' unitBox r, Large f y ∧
      ENNReal.ofReal (1 / constant r k) ≤ μH[((r-k:ℕ):ℝ)] (sectionAt f y) := by
  obtain ⟨y,g,h⟩ := waist e
  exact ⟨y,g,h,h.hausdorff e v⟩

end
end Channel.Waist

