import Channel.Boundary

/-! A triangular wave on the line. The scale here is dist(t, ℤ),
so the range is contained in the unit interval without a factor of two. -/
namespace Channel.Fold
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

def wave (x : ℝ) := min (Int.fract x) (1 - Int.fract x)
def side (x : ℝ) : Fin 2 := if Int.fract x ≤ 1 - Int.fract x then 0 else 1

lemma wave_box (x : ℝ) : 0 ≤ wave x ∧ wave x ≤ 1 :=
  ⟨le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le),
    min_le_of_left_le (Int.fract_lt_one _).le⟩

lemma wave_move {x y t : ℝ} (v : x ≤ y+t) (w : y ≤ x+t) :
    wave x ≤ wave y + t := by
  rcases lt_trichotomy ⌊x⌋ ⌊y⌋ with h|h|h
  · have a : (⌊x⌋:ℝ)+1 ≤ ⌊y⌋ := by exact_mod_cast h
    have e : wave x ≤ 1 - Int.fract x := min_le_right _ _
    linarith [(wave_box y).1,Int.floor_le y,Int.fract_add_floor x]
  · have e := Int.fract_add_floor x
    rw [h] at e
    unfold wave
    rw [← min_add_add_right]
    apply min_le_min <;> linarith [Int.fract_add_floor y]
  have a : (⌊y⌋:ℝ)+1 ≤ ⌊x⌋ := by exact_mod_cast h
  have e : wave x ≤ Int.fract x := min_le_left _ _
  linarith [(wave_box y).1,Int.lt_floor_add_one y,Int.fract_add_floor x]

lemma side_borel : Measurable side := by
  have t : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  exact Measurable.ite (measurableSet_le t (measurable_const.sub t))
    measurable_const measurable_const

lemma unfold_side {x y t : ℝ} (b : side x = side y)
    (w : wave x < wave y + t ∧ wave y < wave x + t) :
    |Int.fract x - Int.fract y| < t := by
  unfold side at b
  unfold wave at w
  split at b <;> rename_i u <;> split at b <;> rename_i v
  · rw [min_eq_left u,min_eq_left v] at w
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · contradiction
  · contradiction
  rw [min_eq_right (not_le.mp u).le,min_eq_right (not_le.mp v).le] at w
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

variable {r n q : ℕ} {a t : ℝ}

def coeff (n q i : ℕ) : ℝ := (((n+1)^i % q:ℕ):ℝ)/q

lemma coeff_range (n i : ℕ) (u : 0 < q) :
    0 ≤ coeff n q i ∧ coeff n q i ≤ 1 := by
  unfold coeff
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (Nat.mod_lt ((n+1)^i) u).le

def mix (n q : ℕ) (x : Vec r) := ∑ i, coeff n q i.val * x i

lemma mix_borel (n q r : ℕ) : Measurable (mix (r:=r) n q) := by
  unfold mix
  exact Finset.measurable_sum _ fun i _ =>
    (show Measurable (fun x : Vec r => x i) from measurable_pi_apply i).const_mul _

lemma mix_diff (n : ℕ) (u : 0 < q) {x y : Vec r} (v : 0 ≤ t)
    (w : ∀ i, |x i - y i| ≤ t) : |mix n q x - mix n q y| ≤ (r:ℝ)*t := by
  rw [mix,mix,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin r, t := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,abs_of_nonneg (coeff_range n i.val u).1]
      exact (mul_le_mul_of_nonneg_left (w i) (coeff_range n _ u).1).trans
        (mul_le_of_le_one_left v (coeff_range n _ u).2)
    _ = _ := by simp

lemma wave_abs {x y : ℝ} (v : |x - y| ≤ t) :
    wave x ≤ wave y + t ∧ wave y ≤ wave x + t := by
  obtain ⟨b,c⟩ := abs_le.mp v
  exact ⟨wave_move (by linarith) (by linarith), wave_move (by linarith) (by linarith)⟩

end
end Channel.Fold
