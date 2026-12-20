import Proof.Hadamard
import Proof.SignGrowth
import Proof.Gap

/-! The distance from the binary Hadamard bound is controlled by the
distance down to any positive Hadamard order. No existence theorem about
the distribution of Hadamard matrices is used here. -/
namespace BD
open Real Matrix
noncomputable section

variable {n h : ℕ}

lemma sign_increment (hn : 0 < n) :
    log (signBound (n+1)) ≤ log (signBound n) + log (n:ℝ)/2 + 1 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have o : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [log_signBound (by omega),log_signBound hn,Nat.cast_add,Nat.cast_one]
  have z := log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+1)/n)
  rw [log_div (by positivity) p.ne'] at z
  have t := mul_le_mul_of_nonneg_right z (show 0 ≤ (n:ℝ)+1 by positivity)
  have r : (((n:ℝ)+1)/n-1)*(n+1) ≤ 2 := by
    field_simp
    linarith
  linarith

lemma sign_gain (hn : 0 < n) :
    log (signMax n) + log (n:ℝ)/2 - 1 ≤ log (signMax (n+1)) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have m : 0 < (signMax n:ℝ) := by exact_mod_cast signMax_pos hn
  have b : (signMax n:ℝ) * (9/16 * √(n:ℝ)) ≤ signMax (n+1) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) m.le).trans (sign_growth hn)
  have u := log_le_log (by positivity) b
  rw [log_mul m.ne' (by positivity),log_mul (by norm_num) (by positivity),log_sqrt p.le] at u
  have c := log_le_sub_one_of_pos (by norm_num : 0 < ((9:ℝ)/16)⁻¹)
  rw [log_inv] at c
  norm_num at c
  linarith

lemma signGap_step (hn : 0 < n) : signGap (n+1) ≤ signGap n + 2 := by
  unfold signGap
  linarith [sign_increment hn,sign_gain hn]

theorem signGap_distance (o : HadamardOrder h) (p : 0 < h) (le : h ≤ n) :
    signGap n ≤ 2*((n:ℝ)-h) := by
  induction n,le using Nat.le_induction with
  | base => simp [signGap,hadamard_attains o]
  | succ n le ih =>
    have step := signGap_step (n:=n) (by omega)
    rw [Nat.cast_add,Nat.cast_one]
    linarith

theorem distance_bound (hn : 2 ≤ n) (o : HadamardOrder h) (p : 0 < h) (le : h ≤ n+1) :
    0 ≤ log (H n) - log (bStar n) ∧
    log (H n) - log (bStar n) ≤ 2*((n:ℝ)+1-h) + gapConstant*log (n:ℝ)^2 := by
  have u := signGap_distance o p le
  rw [←signGap_eq,Nat.cast_add,Nat.cast_one] at u
  have t := log_le_log (M_pos n) (binary_upper n)
  obtain ⟨x,y,z⟩ := log_gaps hn
  constructor <;> linarith

theorem hadamard_gap (hn : 2 ≤ n) (o : HadamardOrder (n+1)) :
    0 ≤ log (H n) - log (bStar n) ∧
    log (H n) - log (bStar n) ≤ gapConstant*log (n:ℝ)^2 := by
  simpa using distance_bound hn o (by omega) le_rfl

end
end BD
