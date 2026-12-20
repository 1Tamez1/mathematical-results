import Channel.QuarterMeasure

/-! A single shared coefficient interpolates between the last two
coordinates. Clipping moves the interface in one half-cell without
changing the decoder or making any exception on a fixed wall. -/
namespace Channel.Quarter
open MeasureTheory Presentation.Mesh Finset Channel.ScalarPlan
open scoped Classical
noncomputable section

variable {t : ℝ} {x : Vec 3}

def average (t : ℝ) (x : Vec 3) := (1-mix t)*x 1 + mix t*x 2

def bottom (x : Vec 3) := min (1/2) (max (x 2) (min (x 1) (1-x 0)))

def top (x : Vec 3) := max (1/2) (min (x 1) (max (x 2) (x 0)))

def signal (t : ℝ) (x : Vec 3) := max (bottom x) (min (top x) (average t x))

lemma in_range (t : ℝ) (h : Cube x) : 0 ≤ signal t x ∧ signal t x ≤ 1 := by
  refine ⟨le_max_of_le_left (le_min (by norm_num) (le_max_of_le_left (h _).1)),?_⟩
  exact max_le (min_le_of_left_le (by norm_num))
    (min_le_of_left_le (max_le (by norm_num) (min_le_of_left_le (h _).2)))

lemma smooth (t : ℝ) {y : Vec 3} {d : ℝ} (p : 0 ≤ d) (q : Within d x y) :
    signal t x ≤ signal t y + d := by
  have b : (1:ℝ)/2 ≤ 1/2+d := by linarith
  have m : average t x ≤ average t y+d := by
    obtain ⟨u,v⟩ := mix_range t
    unfold average
    linarith [mul_le_mul_of_nonneg_left (q 1).1 (sub_nonneg.mpr v),
      mul_le_mul_of_nonneg_left (q 2).1 u]
  simp only [signal,bottom,top,← max_add_add_right,← min_add_add_right]
  exact max_le_max (min_le_min b (max_le_max (q 2).1
    (min_le_min (q 1).1 (by linarith [(q 0).2]))))
    (min_le_min (max_le_max b (min_le_min (q 1).1 (max_le_max (q 2).1 (q 0).1))) m)

lemma joint_signal : Measurable (fun z : ℝ × Vec 3 => signal z.1 z.2) := by
  unfold signal bottom top average mix
  fun_prop

lemma below : signal t x < 1/2 ↔ x 2 < 1/2 ∧
    (x 1 < 1/2 ∨ 1/2 < x 0) ∧ average t x < 1/2 := by
  have e : 1-x 0 < 1/2 ↔ 1/2 < x 0 := by constructor <;> intro <;> linarith
  simp only [signal,bottom,top,max_lt_iff,min_lt_iff,e,lt_self_iff_false,
    false_or,false_and,and_assoc]

lemma above : 1/2 < signal t x ↔ 1/2 < x 1 ∧
    (1/2 < x 2 ∨ 1/2 < x 0) ∧ 1/2 < average t x := by
  simp only [signal,bottom,top,lt_min_iff,lt_max_iff,lt_self_iff_false,
    false_or,false_and,and_assoc]

def Reg (t : ℝ) (x : Vec 3) := x 1 = x 2 ∨ average t x ≠ 1/2

lemma regular (x : Vec 3) : ∀ᵐ t ∂Ray.shiftLaw, Reg t x := by
  let a := (1/2-x 1)/(x 2-x 1)
  have w : ∀ᵐ t : ℝ ∂volume, t ≠ a := by
    rw [ae_iff]
    simp
  have d : ∀ᵐ t ∂Ray.shiftLaw, t ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  filter_upwards [d,ae_restrict_of_ae w] with t b g
  by_cases z : x 1 = x 2
  · exact Or.inl z
  refine Or.inr fun r => g ?_
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm z))).mpr
  rw [average,mix_eq b] at r
  linarith

end
end Channel.Quarter
