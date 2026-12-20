import Channel.LiftPrice

/-! A single implementation for real and rational data. The rational
bound includes the same tags and works for all real disturbances on
all real inputs after the canonical interpretation. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

section

variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

def turns (n r h : ℕ) (L δ : α) : ℕ :=
  ⌊4 * (δ / gain r h (base r δ) L) * n⌋₊

def code (n r h u : ℕ) (L δ : α) : Machine r (r+h) (size r h u) 1 α :=
  let Q := base r δ
  let a := gain r h Q L
  device n r h ⌊a⌋₊ Q u a δ

end

lemma turns_over (n r h : ℕ) (l d : ℚ) :
    turns n r h (l:ℝ) (d:ℝ) = turns n r h l d := by
  rw [turns,turns,base_over,gain_over,← floor_over]
  push_cast
  rfl

theorem code_refines (n r h u : ℕ) (l d : ℚ) :
    Refines (code n r h u l d) (code n r h u (l:ℝ) (d:ℝ)) := by
  simp only [code,base_over,gain_over,floor_over]
  exact refines _ _ _ _ _ _ _ _

theorem sound (r h : ℕ) (l : 1 ≤ L) (d : 0 < δ) (z : 0 < n) (v : 1 ≤ n*ε) :
    Sound (code n r h (turns n r h L δ) L δ) L ε δ 0 := (setup r h d l).sound z v

noncomputable section

def loss (r h : ℕ) :=
  max (expansionLoss r h) (2^(r+h) * 10^r * slopeLoss r h)

lemma loss_one (r h : ℕ) : 1 ≤ loss r h :=
  (expansion_one _ _).trans (le_max_left _ _)

lemma upper (r h : ℕ) (d : 0 < δ) (l : 1 ≤ L) (u : 0 < ε) (v : ε ≤ 1) :
    (size r h (turns (levels ε) r h L δ):ℝ) ≤ loss r h * allPrice r (r+h) (1/ε) L δ := by
  let N := 1/ε
  let a := gain r h (base r δ) L
  let X := N*δ/a
  let T := allPrice r (r+h) N L δ
  have n : 0 < N := by unfold N; positivity
  have t : 0 < a := gain_pos _ _ _ l
  have m : (period (levels ε) (δ/a):ℝ) ≤ 8*X+2 := by
    have e : (levels ε:ℝ) ≤ 2*N := (level_control u v).2.2.1
    have z := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ δ/a)
    have f := period_upper (levels ε) (show 0 ≤ δ/a by positivity)
    unfold X
    rw [mul_div_assoc]
    linarith
  have y : (period (levels ε) (δ/a):ℝ)^r ≤ 10^r * (slopeLoss r h * T) := by
    rcases le_total X 1 with q|q
    · exact (pow_le_pow_left₀ (by positivity) (show (period (levels ε) (δ/a):ℝ) ≤ 10 by linarith) r).trans
        (le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le (slope_one r h) (all_one _ _ _ _ _)))
    have e : (period (levels ε) (δ/a):ℝ) ≤ 10*X := by linarith
    refine (pow_le_pow_left₀ (by positivity) e r).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (gain_price _ _ n d l) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (zero_le_one.trans (all_one _ _ _ _ _)))
  rw [size,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left y (by positivity)

end

end Channel.Unroll
