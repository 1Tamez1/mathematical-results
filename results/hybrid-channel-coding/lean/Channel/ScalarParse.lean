import Channel.ScalarAddress

/-! An integer residue resolves all ambiguity left by the reading.
At scaled noise at most one quarter the guard between successive grid
labels suffices without even that residue. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {d n : ℕ} {a D ε K δ : ℝ} {x y : Vec (d+1)}

def symbols (D : ℝ) : ℕ := if 4*D ≤ 1 then 1 else ⌊2*D⌋₊+3

lemma symbols_pos (D : ℝ) : 0 < symbols D := by
  unfold symbols
  split <;> omega

lemma symbols_cost (u : 0 ≤ D) : (symbols D:ℝ) ≤ 1 + 10*D := by
  unfold symbols
  split
  · push_cast
    linarith
  push_cast
  linarith [Nat.floor_le (by positivity : 0 ≤ 2*D)]

lemma lock {i j : ℕ} {u v : ℝ} (p : 0 < n) (t : 0 ≤ u) (b : v ≤ 1)
    (w : 2*((n:ℝ)+1)*(i:ℝ) + n*u ≤ 2*((n:ℝ)+1)*(j:ℝ) + n*v + 1) : i ≤ j := by
  by_contra! h
  have g : (j:ℝ)+1 ≤ i := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 2*((n:ℝ)+1)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) t,
    mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) n) b,
    show (0:ℝ)<n by positivity]

lemma small_change (z : 0 < n) (g : 1 ≤ n*ε) (v : 0 ≤ a) (h : a < 1)
    (u : Cube x) (b : Cube y)
    (w : level n a x ≤ level n a y + 1) (w' : level n a y ≤ level n a x + 1) :
    Within ε x y := by
  have t := le_antisymm (lock z (u 0).1 (b 0).2 w) (lock z (b 0).1 (u 0).2 w')
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [level,t] at w w'
    constructor <;> apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)) <;> linarith
  | succ i =>
    exact ⟨head_gap z g v h u b t i,head_gap z g v h b u t.symm i⟩

lemma serial_gap (u : Cube x) (b : Cube y) (t : 1 < 4*D)
    (w : level n a x ≤ level n a y + (2*D+1/4)) :
    serial n a x < serial n a y + symbols D := by
  rw [symbols,if_neg t.not_ge]
  suffices (serial n a x:ℝ) < (serial n a y:ℝ)+((⌊2*D⌋₊:ℝ)+3) by exact_mod_cast this
  linarith [(level_bracket n a u).1,(level_bracket n a b).2,Nat.lt_floor_add_one (2*D)]

lemma parse (z : 0 < n) (g : 1 ≤ n*ε) (v : 0 ≤ a) (h : a < 1)
    (u : Cube x) (b : Cube y)
    (e : serial n a x % symbols D = serial n a y % symbols D)
    (w : level n a x ≤ level n a y + (2*D+1/4))
    (w' : level n a y ≤ level n a x + (2*D+1/4)) : Within ε x y := by
  apply small_change z g v h u b
  all_goals
    rcases le_or_gt (4*D) 1 with t|t
    · linarith
    have q := mod_close e (serial_gap u b t w) (serial_gap b u t w')
    obtain ⟨q₁,q₂⟩ := level_bracket n a u
    rw [q] at q₁ q₂
    linarith [(level_bracket n a b).1,(level_bracket n a b).2]

lemma reading_step {u v : ℝ} {a b : Vec 1} (h : 0 < K)
    (w : u / K ≤ a 0 + δ) (g : b 0 ≤ v / K + δ)
    (e : reading (1/(4*K)) a = reading (1/(4*K)) b) :
    u ≤ v + (2*(δ*K)+1/4) := by
  have t : 0 < 1/(4*K) := by positivity
  have f := (reading_range t a 0).2
  rw [e] at f
  have q : u/K ≤ v/K + (2*δ + 1/(4*K)) := by
    linarith [(reading_range t b 0).1]
  rw [div_le_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne',add_mul,
    show 1/(4*K)*K=1/4 by field_simp] at q
  linarith

end
end Channel.Modulus.Seeded
