import Channel.Expansion

/-! A shifted grid with no source mass on any wall. One common scalar
shift is enough. Its distance function is a minimum of triangular waves. -/
namespace Channel.Ray
open Presentation.Mesh MeasureTheory Finset Fold
open scoped Classical
noncomputable section

variable {r n : ℕ} {a t ε : ℝ} {μ : Measure (Vec r)} {x y : Vec r}

abbrev Label (r : ℕ) := Fin r → ℤ

def phaseAt (n : ℕ) (a : ℝ) (x : Vec r) (i : Fin r) : ℝ := n * x i + a
def label (n : ℕ) (a : ℝ) (x : Vec r) : Label r := fun i => ⌊phaseAt n a x i⌋
def corner (n : ℕ) (a : ℝ) (z : Label r) : Vec r := fun i => ((z i:ℝ)-a)/n

lemma corner_close (a : ℝ) (x : Vec r) (z : 0 < n) (u : 1 ≤ n*ε) :
    Within ε x (corner n a (label n a x)) := by
  intro i
  have v := Int.floor_le (phaseAt n a x i)
  have w := Int.lt_floor_add_one (phaseAt n a x i)
  unfold corner label phaseAt at *
  constructor <;> apply le_of_mul_le_mul_right _ (show (0:ℝ)<n by positivity) <;>
    rw [add_mul] <;> simp only [div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] <;> linarith

def avoids (μ : Measure (Vec r)) (n : ℕ) (a : ℝ) :=
  ∀ (i : Fin r) (j : ℤ), μ {x | (j:ℝ) - n*x i = a} = 0

theorem shift (μ : Measure (Vec r)) [IsFiniteMeasure μ] (n : ℕ) :
    ∃ a : ℝ, avoids μ n a := by
  let S (i : Fin r) (j : ℤ) := {a : ℝ | 0 < μ {x | (j:ℝ) - n*x i = a}}
  have count (i : Fin r) (j : ℤ) : (S i j).Countable := by
    have g : Measurable (fun x : Vec r => (j:ℝ) - n*x i) :=
      measurable_const.sub ((measurable_pi_apply i).const_mul _)
    exact Measure.countable_meas_level_set_pos g
  have c := Set.countable_iUnion (fun i => Set.countable_iUnion (count i))
  have b : ∃ a : ℝ, a ∉ ⋃ i, ⋃ j, S i j := by
    by_contra! h
    have e : (Set.univ : Set ℝ).Countable := c.mono fun a _ => h a
    have v := (e.mono (Set.subset_univ (Set.Icc (0:ℝ) 1))).measure_zero volume
    simp at v
  obtain ⟨a,h⟩ := b
  exact ⟨a,fun i j => nonpos_iff_eq_zero.mp (not_lt.mp fun t => h
    (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,t⟩⟩))⟩

variable [Nonempty (Fin r)]

def gap (n : ℕ) (a : ℝ) (x : Vec r) (i : Fin r) :=
  wave (phaseAt n a x i) / n

def nearest (n : ℕ) (a : ℝ) (x : Vec r) :=
  Classical.choose (univ.exists_min_image (gap n a x) univ_nonempty)

def height (n : ℕ) (a : ℝ) (x : Vec r) := gap n a x (nearest n a x)

lemma height_le (n : ℕ) (a : ℝ) (x : Vec r) (i : Fin r) :
    height n a x ≤ gap n a x i :=
  (Classical.choose_spec (univ.exists_min_image (gap n a x) univ_nonempty)).2 i (mem_univ _)

lemma height_box (u : 0 < n) (a : ℝ) (x : Vec r) :
    0 ≤ height n a x ∧ height n a x ≤ 1 := by
  unfold height gap
  exact ⟨div_nonneg (wave_box _).1 (by positivity),
    (div_le_one (by positivity : (0:ℝ) < n)).mpr ((wave_box _).2.trans (by exact_mod_cast u))⟩

lemma height_move (u : 0 < n) (a : ℝ) (w : Within t x y) :
    height n a x ≤ height n a y + t := by
  let i := nearest n a y
  have e := w i
  have z : (0:ℝ) < n := by positivity
  have h : phaseAt n a x i ≤ phaseAt n a y i + n*t := by
    unfold phaseAt
    linarith [mul_le_mul_of_nonneg_left e.1 z.le]
  have h' : phaseAt n a y i ≤ phaseAt n a x i + n*t := by
    unfold phaseAt
    linarith [mul_le_mul_of_nonneg_left e.2 z.le]
  refine (height_le n a x i).trans ?_
  change wave _ / (n:ℝ) ≤ wave (phaseAt n a y i) / n + t
  rw [div_le_iff₀ z,add_mul,div_mul_cancel₀ _ z.ne']
  linarith [wave_move h h']

lemma height_continuous (u : 0 < n) (a : ℝ) : Continuous (height (r:=r) n a) := by
  suffices LipschitzWith 1 (height (r:=r) n a) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  have w : Within (dist x y) x y := (within_dist dist_nonneg).mpr le_rfl
  have v : Within (dist x y) y x := fun i => (w i).symm
  constructor <;> linarith [height_move u a w,height_move u a v]

lemma height_across (u : 0 < n) (w : Within t x y)
    (e : label n a x ≠ label n a y) : height n a x ≤ t := by
  obtain ⟨i,f⟩ := Function.ne_iff.mp e
  change ⌊phaseAt n a x i⌋ ≠ ⌊phaseAt n a y i⌋ at f
  refine (height_le n a x i).trans ?_
  have z : (0:ℝ) < n := by positivity
  rw [gap,div_le_iff₀ z]
  have h : phaseAt n a x i ≤ phaseAt n a y i + n*t := by
    unfold phaseAt
    linarith [mul_le_mul_of_nonneg_left (w i).1 z.le]
  have h' : phaseAt n a y i ≤ phaseAt n a x i + n*t := by
    unfold phaseAt
    linarith [mul_le_mul_of_nonneg_left (w i).2 z.le]
  rcases lt_or_gt_of_ne f with b|b
  · have c : (⌊phaseAt n a x i⌋:ℝ)+1 ≤ ⌊phaseAt n a y i⌋ := by exact_mod_cast b
    apply min_le_of_right_le
    linarith [Int.floor_le (phaseAt n a y i),Int.fract_add_floor (phaseAt n a x i)]
  have c : (⌊phaseAt n a y i⌋:ℝ)+1 ≤ ⌊phaseAt n a x i⌋ := by exact_mod_cast b
  apply min_le_of_left_le
  linarith [Int.lt_floor_add_one (phaseAt n a y i),Int.fract_add_floor (phaseAt n a x i)]

lemma no_walls (u : 0 < n) (b : avoids μ n a) : μ {x | height n a x ≤ 0} = 0 := by
  let W (i : Fin r) (j : ℤ) := {x : Vec r | (j:ℝ)-n*x i = a}
  have z : μ (⋃ i, ⋃ j, W i j) = 0 :=
    measure_iUnion_null (fun i => measure_iUnion_null (b i))
  refine measure_mono_null ?_ z
  intro x hx
  let i := nearest n a x
  let y := phaseAt n a x i
  change wave y / (n:ℝ) ≤ 0 at hx
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),zero_mul,wave,min_le_iff] at hx
  have f := hx.resolve_right (by linarith [Int.fract_lt_one y])
  refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨⌊y⌋,?_⟩⟩
  change (⌊y⌋:ℝ)-n*x i = a
  have e : (⌊y⌋:ℝ) = y := by linarith [Int.fract_nonneg y,Int.fract_add_floor y]
  rw [e]
  unfold y phaseAt
  ring

end
end Channel.Ray
