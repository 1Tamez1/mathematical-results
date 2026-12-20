import Channel.LiftCorrect

/-! Use the ceiling r-th root of Q^h and divide by four. This is
exactly computable with the same bisection as the seed schedule. A
nonpositive real floor for the phase denominator is replaced by one. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

section

variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

def base (r : ℕ) (δ : α) : ℕ :=
  max 1 ⌊2 / (16*((r:α)+1)*δ)⌋₊

def gain (r h Q : ℕ) (L : α) : α :=
  min (L/((r:α)+1)) (radixSize r (Q^h)/4)

end

lemma base_pos (r : ℕ) (δ : ℝ) : 0 < base r δ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma base_over (r : ℕ) (d : ℚ) : base r (d:ℝ) = base r d := by
  rw [base,base,← floor_over]
  push_cast
  rfl

lemma gain_over (r h Q : ℕ) (l : ℚ) : gain r h Q (l:ℝ) = ((gain r h Q l:ℚ):ℝ) := by
  rw [gain,gain,Rat.cast_min]
  push_cast
  rfl

lemma base_gap (r : ℕ) (d : 0 < δ) :
    base r δ = 1 ∨ (base r δ:ℝ) * ((r+1:ℝ)*(4*δ)) < 1 := by
  let D := 16*((r:ℝ)+1)*δ
  have b : 0 < D := by unfold D; positivity
  rcases max_choice 1 ⌊2/D⌋₊ with t|t
  · exact Or.inl t
  right
  have w : (base r δ:ℝ) ≤ 2/D := by
    rw [show base r δ = _ from t]
    exact Nat.floor_le (by positivity)
  have f := (le_div_iff₀ b).mp w
  unfold D at f
  linarith

lemma base_lower (r : ℕ) (d : 0 < δ) : 1 ≤ cost r * δ * base r δ := by
  have c := cost_pos r
  have f : 2 / (cost r * δ) < (base r δ:ℝ)+1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add (by exact_mod_cast
      (show ⌊2/(cost r*δ)⌋₊ ≤ base r δ from le_max_right _ _)) le_rfl)
  have t : (1:ℝ) ≤ base r δ := by exact_mod_cast base_pos r δ
  have b := (div_lt_iff₀ (by positivity : 0 < cost r*δ)).mp f
  linarith [mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ cost r*δ)]

lemma gain_pos (r h Q : ℕ) (l : 1 ≤ L) : 0 < gain r h Q L := by
  have f := zero_lt_one.trans_le l
  have v := radix_pos r (Q^h)
  unfold gain
  positivity

theorem gain_capacity (r h : ℕ) (o : 0 < Q) (l : 1 ≤ L) :
    (⌊gain r h Q L⌋₊ + 1)^r ≤ Q^h := by
  let D := radixSize r (Q^h)
  have t : 0 < D := radix_pos _ _
  have w : gain r h Q L ≤ (D:ℝ)/4 := min_le_right _ _
  by_cases f : D = 1
  · rw [f,Nat.cast_one] at w
    rw [Nat.floor_eq_zero.mpr (by linarith : gain r h Q L < 1),zero_add,one_pow]
    exact pow_pos o _
  have g : 0 < r := by
    by_contra! e
    exact f (by simp [D,radixSize,show r=0 by omega])
  have b : (2:ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by omega)
  have e : gain r h Q L < ((D-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith
  have z := (Nat.floor_lt (gain_pos r h Q l).le).mpr e
  apply le_of_lt
  by_contra! y
  have a : D ≤ ⌊gain r h Q L⌋₊ + 1 := (radix_spec g (pow_pos o h)).2 _ y
  omega

end Channel.Unroll
