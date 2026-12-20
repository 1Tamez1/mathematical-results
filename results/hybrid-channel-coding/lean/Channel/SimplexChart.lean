import Channel.Probability

/-! A probability-valued decoder. Clamp the tail estimates, then reduce
their sum to one if necessary before filling the missing coordinate. -/
namespace Channel.Simplex
open Presentation.Mesh MeasureTheory Query
open scoped Classical
noncomputable section

variable {r : ℕ}

def contract (y : Vec r) : Vec r := fun i => y i / max 1 (total y)
def restore (z : Vec r) := complete (contract (clip z))

lemma contract_total (y : Vec r) : total (contract y) = total y / max 1 (total y) :=
  by simp only [total,contract,Finset.sum_div]

lemma contract_in {y : Vec r} (v : Cube y) : complete (contract y) ∈ probabilities r := by
  have p := zero_lt_one.trans_le (le_max_left (1:ℝ) (total y))
  apply complete_in
  · intro j
    exact ⟨div_nonneg (v j).1 p.le,(div_le_one p).mpr ((v j).2.trans (le_max_left _ _))⟩
  rw [contract_total]
  exact (div_le_one p).mpr (le_max_right _ _)

lemma restore_in (z : Vec r) : restore z ∈ probabilities r :=
  contract_in (clip_cube z)

lemma contract_cont (r : ℕ) : Continuous (contract (r:=r)) := by
  refine continuous_pi fun i => (continuous_apply i).div
    (continuous_const.max (total_cont _)) fun x => ?_
  exact (zero_lt_one.trans_le (le_max_left _ _)).ne'

lemma restore_borel (r : ℕ) : Measurable (restore (r:=r)) :=
  (complete_cont _).measurable.comp ((contract_cont _).measurable.comp clip_meas)

lemma contract_near {x : Vec (r+1)} (hx : x ∈ probabilities r)
    {y : Vec r} (v : Cube y) :
    dist x (complete (contract y)) ≤ (r+1:ℝ) * dist (tail x) y := by
  have q := tail_total hx
  have t := abs_le.mp (total_dist (tail x) y)
  have g : 0 ≤ dist (tail x) y := dist_nonneg
  have b : 0 ≤ (r:ℝ) * dist (tail x) y := by positivity
  rw [dist_pi_le_iff (by positivity)]
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [complete,Fin.cons_zero,Real.dist_eq,contract_total]
    have eq := completed hx
    apply abs_le.mpr
    rcases le_total (total y) 1 with a|a
    · rw [max_eq_left a,div_one]
      constructor <;> linarith
    rw [max_eq_right a,div_self (zero_lt_one.trans_le a).ne']
    constructor <;> linarith
  simp only [complete,Fin.cons_succ]
  refine (dist_triangle _ (y i) _).trans ((add_le_add (dist_le_pi_dist (tail x) y i)
    (show dist (y i) (contract y i) ≤ (r:ℝ) * dist (tail x) y from ?_)).trans_eq (by ring))
  rcases le_total (total y) 1 with a|a
  · rw [contract,max_eq_left a,div_one,dist_self]
    exact b
  have p := zero_lt_one.trans_le a
  rw [contract,max_eq_right a,Real.dist_eq,abs_of_nonneg
    (sub_nonneg.mpr (div_le_self (v i).1 a))]
  have e : y i - y i / total y = y i / total y * (total y - 1) := by
    rw [mul_sub,mul_one,div_mul_cancel₀ _ p.ne']
  rw [e]
  exact (mul_le_of_le_one_left (by linarith) ((div_le_one p).mpr ((v i).2.trans a))).trans
    (by linarith)

def chart (r : ℕ) : Chart (task r) r 1 (r+1) where
  feature := tail
  index := fun _ => 0
  combine := fun _ _ z => restore z
  mem _ h := tail_cube h
  nonexp x _ y _ := tail_le x y
  correct _ hx z := (contract_near hx (clip_cube z)).trans
    (mul_le_mul_of_nonneg_left ((clip_near (tail_cube hx) z).trans (min_le_right _ _))
      (by positivity))
  feature_meas := (show Continuous (tail (r:=r)) by unfold tail; fun_prop).measurable
  index_meas := measurable_const
  combine_meas := (restore_borel r).comp (measurable_snd.comp measurable_snd)

end
end Channel.Simplex
