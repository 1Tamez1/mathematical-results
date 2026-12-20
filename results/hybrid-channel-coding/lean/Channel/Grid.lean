import Channel.Problem

/-! The finite test distribution as a Borel probability measure. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical ENNReal
noncomputable section

variable {n r k M : ℕ} {L ε δ p : ℝ}

def grid (n r : ℕ) : Measure (Vec r) :=
  (((n+1:ℕ) : ℝ≥0∞)^r)⁻¹ • Measure.sum (fun i : Point n r => Measure.dirac (sample i))

def missed (n : ℕ) (E : Set (Vec r)) : Finset (Point n r) :=
  univ.filter (fun i => sample i ∈ E)

lemma grid_eval (n : ℕ) {E : Set (Vec r)} (h : MeasurableSet E) :
    grid n r E = (((n+1:ℕ) : ℝ≥0∞)^r)⁻¹ * (missed n E).card := by
  rw [grid,Measure.smul_apply,smul_eq_mul,Measure.sum_apply_of_countable,
    tsum_fintype]
  simp only [Measure.dirac_apply' _ h,Set.indicator_apply,Pi.one_apply,missed,sum_boole]

lemma grid_prior (n r : ℕ) : Prior (grid n r) := by
  constructor
  · constructor
    rw [grid_eval _ MeasurableSet.univ]
    simp only [missed,Set.mem_univ,filter_true,card_univ,point_count,Nat.cast_pow]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  rw [ae_iff]
  change grid n r (unitBox r)ᶜ = 0
  rw [grid_eval _ (box_measurable r).compl]
  simp [missed,unitBox,sample_cube]

lemma grid_rate (n : ℕ) {E : Set (Vec r)} (h : MeasurableSet E) :
    (grid n r).real E = fraction n r (missed n E).card := by
  rw [Measure.real,grid_eval _ h,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    fraction,div_eq_inv_mul]

lemma Pass.grid_reliable {C : RealCode r k M L} (h : Pass C (grid n r) ε δ p) :
    C.Reliable n ε δ p := by
  obtain ⟨_,E,hE,hp,q⟩ := h
  rw [grid_rate _ hE] at hp
  refine ⟨missed n E,hp,fun i hi => q _ (sample_cube i) ?_⟩
  exact fun v => hi (mem_filter.mpr ⟨mem_univ _,v⟩)

theorem Worst.reliable (n : ℕ) (h : Worst r k L ε δ p M) :
    ∃ C : RealCode r k M L, C.Reliable n ε δ p := by
  obtain ⟨C,c⟩ := h _ (grid_prior n r)
  exact ⟨C,c.grid_reliable⟩

end
end Channel
