import Channel.Tiles
import Mathlib.MeasureTheory.Function.Floor

/-! Exact transport between a discrete grid law and its half-open cells.
No point of a boundary is used in place of a robustness margin. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical ENNReal
noncomputable section

variable {n r : ℕ} {E : Set (Vec r)} {x : Vec r}

def pixel (n : ℕ) (x : Vec r) : Vec r :=
  fun i => (⌊((n+1:ℕ):ℝ)*x i⌋₊:ℝ) / (n+1:ℕ)

def tiled (n : ℕ) (E : Set (Vec r)) := ⋃ i ∈ missed n E, tile i

lemma pixel_borel (n r : ℕ) : Measurable (pixel (r:=r) n) :=
  measurable_pi_lambda _ fun i =>
    ((show Measurable (Nat.cast : ℕ → ℝ) from Measurable.of_discrete).comp
      ((show Measurable (fun x : Vec r => x i) from measurable_pi_apply i).const_mul
        ((n+1:ℕ):ℝ)).nat_floor).div_const _

lemma tiled_borel (n : ℕ) (E : Set (Vec r)) : MeasurableSet (tiled n E) :=
  MeasurableSet.biUnion (missed n E).countable_toSet fun i _ => tile_borel i

lemma tile_mass (i : Point n r) :
    (uniform r).real (tile i) = (1/(n+1:ℕ):ℝ)^r := by
  have b := pulls_measure MeasurableSet.univ i
  simp only [pulls,Set.preimage_univ,Set.univ_inter,Measure.real,Measure.restrict_apply_univ,
    little_volume, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1/(n+1:ℕ):ℝ)^r)] at b
  exact b.symm

lemma tiled_mass (n : ℕ) (e : MeasurableSet E) :
    (uniform r).real (tiled n E) = (grid n r).real E := by
  haveI := (uniform_prior r).1
  have d : (↑(missed n E) : Set (Point n r)).PairwiseDisjoint tile := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ a b => ne (tile_unique a b)
  rw [tiled,measureReal_biUnion_finset d (fun i _ => tile_borel i),grid_rate n e]
  simp only [tile_mass,sum_const,nsmul_eq_mul,fraction,div_pow,one_pow,mul_one_div]

lemma pixel_hit {i : Point n r} (a : x ∈ tile i) : pixel n x = sample i := by
  have t := little_mem.mp (show x - sample i ∈ little n r from a)
  ext j
  have b := t j
  simp only [Pi.sub_apply,sample] at b
  have p : 0 < ((n+1:ℕ):ℝ) := by positivity
  have w : ⌊((n+1:ℕ):ℝ)*x j⌋₊ = (coord i j).val := by
    have h : 0 ≤ x j := (show 0 ≤ ((coord i j).val:ℝ) / (n+1:ℕ) from by positivity).trans
      (sub_nonneg.mp b.1)
    apply (Nat.floor_eq_iff (mul_nonneg p.le h)).mpr
    constructor
    · rw [mul_comm]
      exact (div_le_iff₀ p).mp (by linarith [b.1])
    rw [mul_comm,← lt_div_iff₀ p,add_div]
    linarith [b.2]
  simp only [pixel,w,sample]

lemma tiled_close (h : x ∈ tiled n E) :
    Cube (pixel n x) ∧ pixel n x ∈ E ∧ dist x (pixel n x) ≤ 1/(n+1:ℕ) := by
  obtain ⟨i,u,v⟩ := Set.mem_iUnion₂.mp h
  rw [pixel_hit v]
  refine ⟨sample_cube i,(mem_filter.mp u).2,(within_dist (by positivity)).mp fun j => ?_⟩
  have e := little_mem.mp (show x - sample i ∈ little n r from v) j
  rw [Pi.sub_apply] at e
  constructor <;> linarith [e.1,e.2]

lemma tiled_failure (n : ℕ) (e : MeasurableSet E) :
    (uniform r).real (tiled n Eᶜ)ᶜ = (grid n r).real E := by
  haveI := (uniform_prior r).1
  haveI := (grid_prior n r).1
  rw [measureReal_compl (tiled_borel _ _),tiled_mass n e.compl,
    measureReal_compl e,measureReal_univ_eq_one,measureReal_univ_eq_one]
  ring

end
end Channel
