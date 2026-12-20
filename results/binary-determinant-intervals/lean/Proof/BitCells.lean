import Proof.LogApprox

/-! A rational decision procedure for a dyadic cell of a fair binary
expansion. At each depth at most two cells can still be undecided. -/
namespace BD.Original
open Finset Real

def left (n l : ℕ) := ⌊(2:ℚ)^l * lower n l⌋₊
def right (n l : ℕ) := min (2^l) ⌈(2:ℚ)^l * upper n l⌉₊
def cell (n l j : ℕ) : Option Bool :=
  if j < left n l then some true else if j < right n l then none else some false

variable {n : ℕ}

lemma lower_nn (h : cutoff ≤ n) (l : ℕ) : 0 ≤ lower n l := by
  exact_mod_cast (brackets h l).1

lemma upper_nn (h : cutoff ≤ n) (l : ℕ) : 0 ≤ upper n l :=
  add_nonneg (lower_nn h l) (by positivity)

theorem window (h : cutoff ≤ n) (l : ℕ) :
    left n l ≤ right n l ∧ right n l ≤ 2^l ∧ right n l ≤ left n l + 2 ∧
    (left n l:ℝ) ≤ 2^l * Flip.alpha n ∧ 2^l * Flip.alpha n ≤ (right n l:ℝ) := by
  obtain ⟨_,bound,cover⟩ := brackets h l
  have floor := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (2:ℚ)^l) (lower_nn h l))
  have floor' := Nat.lt_floor_add_one ((2:ℚ)^l * lower n l)
  have ceil := Nat.le_ceil ((2:ℚ)^l * upper n l)
  have ceil' := Nat.ceil_lt_add_one (mul_nonneg (by positivity : 0 ≤ (2:ℚ)^l) (upper_nn h l))
  have lo : (left n l:ℝ) ≤ 2^l * (lower n l:ℝ) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr floor
    push_cast at q
    exact q
  have hi : 2^l * Flip.alpha n ≤ (right n l:ℝ) := by
    rw [right,Nat.cast_min,Nat.cast_pow,Nat.cast_ofNat]
    refine le_min (mul_le_of_le_one_right (by positivity) ?_) ?_
    · linarith [Flip.alpha_small h]
    apply (mul_le_mul_of_nonneg_left cover (by positivity : (0:ℝ) ≤ 2^l)).trans
    have q := (Rat.cast_le (K:=ℝ)).mpr ceil
    push_cast at q
    exact q
  have front := lo.trans (mul_le_mul_of_nonneg_left bound (by positivity))
  refine ⟨by exact_mod_cast front.trans hi,min_le_left _ _,?_,front,hi⟩
  apply le_trans (min_le_right _ _)
  have w : (2:ℚ)^l * upper n l ≤ (2:ℚ)^l * lower n l + 1 := by
    rw [upper,mul_add,←mul_pow]
    exact add_le_add le_rfl (pow_le_one₀ (by norm_num) (by norm_num))
  have gap : (⌈(2:ℚ)^l * upper n l⌉₊:ℚ) < (left n l:ℚ)+3 := by
    unfold left
    linarith
  have gap' : ⌈(2:ℚ)^l * upper n l⌉₊ < left n l+3 := by exact_mod_cast gap
  omega

lemma left_step (h : cutoff ≤ n) (l : ℕ) : 2 * left n l ≤ left n (l+1) := by
  apply Nat.le_floor
  push_cast
  have lo : (left n l:ℚ) ≤ (2:ℚ)^l*lower n l :=
    Nat.floor_le (mul_nonneg (by positivity) (lower_nn h l))
  rw [pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (lo.trans (mul_le_mul_of_nonneg_left (lower_step h _) (by positivity))) (by norm_num)

lemma right_step (h : cutoff ≤ n) (l : ℕ) : right n (l+1) ≤ 2 * right n l := by
  unfold right
  rcases le_total (2^l) ⌈(2:ℚ)^l * upper n l⌉₊ with u|u
  · rw [min_eq_left u,←pow_succ']
    exact min_le_left _ _
  rw [min_eq_right u]
  apply le_trans (min_le_right _ _)
  rw [Nat.ceil_le]
  push_cast
  rw [pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (upper_step h _) (by positivity)).trans (Nat.le_ceil _)) (by norm_num)

theorem stable (h : cutoff ≤ n) (l j b : ℕ) (u : b < 2) {v : Bool}
    (a : cell n l j = some v) : cell n (l+1) (2*j+b) = some v := by
  have lo := left_step h l
  have hi := right_step h l
  have ord := (window h (l+1)).1
  unfold cell at *
  split at a
  · rwa [if_pos (by omega)]
  split at a
  · contradiction
  rwa [if_neg (by omega),if_neg (by omega)]

end BD.Original
