import Channel.Selector

/-! Keeping one last bin in reserve ensures that even a shifted
terminal digit is in range. The input map is a measurable contraction. -/
namespace Channel.Minimal
open Presentation.Mesh MeasureTheory
noncomputable section

variable {n r : ℕ} {t ε : ℝ} {x y : Vec r}

def guard (n : ℕ) (x : Vec r) : Vec r := fun i => min (x i) (1-1/n)

lemma guard_borel (n r : ℕ) : Measurable (guard (r:=r) n) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i).min measurable_const

lemma guard_cube (p : 0 < n) (v : Cube x) : Cube (guard n x) := by
  have b : 1 ≤ (n:ℝ) := by exact_mod_cast p
  have q : 1/(n:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr b
  exact fun i => ⟨le_min (v i).1 (by linarith),min_le_of_left_le (v i).2⟩

lemma guard_motion (n : ℕ) (p : 0 ≤ t) (v : Within t x y) :
    Within t (guard n x) (guard n y) := by
  intro i
  simp only [guard,← min_add_add_right]
  exact ⟨min_le_min (v i).1 (le_add_of_nonneg_right p),
    min_le_min (v i).2 (le_add_of_nonneg_right p)⟩

lemma guard_bin (p : 0 < n) (v : Cube x) (i : Fin r) : coarse n (guard n x) i < n := by
  have q : 0 < (n:ℝ) := by exact_mod_cast p
  have h := mul_le_mul_of_nonneg_left (show guard n x i ≤ 1-1/n from min_le_right _ _) q.le
  rw [mul_sub,mul_one,mul_one_div_cancel q.ne'] at h
  exact (Nat.cast_lt (α:=ℝ)).mp ((bin_start n (guard_cube p v i).1).trans_lt (by linarith))

lemma guard_dist (p : 0 < n) (v : Cube x) (w : Cube y)
    (b : 10 ≤ (n:ℝ)*ε) (i : Fin r)
    (f : coarse n (guard n x) i < coarse n (guard n y) i + 9) :
    x i ≤ y i+ε := by
  have q : 0 < (n:ℝ) := by exact_mod_cast p
  have e : (n:ℝ)*x i ≤ (n:ℝ)*guard n x i+1 := by
    rw [guard]
    rcases min_choice (x i) (1-1/(n:ℝ)) with g|g
    · rw [g]; linarith
    rw [g,mul_sub,mul_one,mul_one_div_cancel q.ne']
    linarith [mul_le_of_le_one_right q.le (v i).2]
  have u := Nat.cast_le (α:=ℝ) |>.mpr
    (show bin n (guard n x i) ≤ bin n (guard n y i) + 8 from Nat.le_of_lt_succ f)
  rw [Nat.cast_add,Nat.cast_ofNat] at u
  have a : guard n y i ≤ y i := min_le_left _ _
  apply le_of_mul_le_mul_left _ q
  linarith [bin_end n (guard n x i),bin_start n (guard_cube p w i).1,
    mul_le_mul_of_nonneg_left a q.le]

end
end Channel.Minimal
