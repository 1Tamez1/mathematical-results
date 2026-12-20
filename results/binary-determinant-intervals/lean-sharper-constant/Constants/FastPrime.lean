import Constants.FastJoint
import Constants.Half

/-! Charges at the new scale, using at most half the order in primes. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

lemma harmonic_scale (hn : 65536 ≤ n) : 1 + log (n:ℝ) ≤ 0.048*√(n:ℝ) := by
  have hp := npos hn
  have lo : 256 ≤ √(n:ℝ) := by
    have h : (65536:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_sqrt hp.le,sqrt_nonneg (n:ℝ)]
  have l := log_le_sub_one_of_pos
    (div_pos (sqrt_pos_of_pos hp) (by norm_num : (0:ℝ)<2^8))
  rw [log_div (by positivity) (by norm_num),log_pow,log_sqrt hp.le] at l
  push_cast at l
  linarith [log_two_lt_d9]

def mass (e : ℕ) (T : ℝ) :=
  quad (T/256) e * 0.472 + (e+2:ℝ)*(T/256)^e*0.048*T + (T/256)^e*0.525*T^2

theorem aggregate (hn : 65536 ≤ n) {S : Finset Nat.Primes} (hs : 40*S.card ≤ 21*n)
    {T y : ℝ} (e : ℕ) (hy : 0 ≤ y) (ht : √(n:ℝ)*y ≤ T) :
    ∑ p ∈ S, (invp p+y)^(e+2) ≤ mass e T := by
  have sn := sqrt_nonneg (n:ℝ)
  have th := (mul_nonneg sn hy).trans ht
  have lo : 256 ≤ √(n:ℝ) := by
    have h : (65536:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_sqrt (npos hn).le]
  have hu : y ≤ T/256 := by nlinarith only [lo,hy,ht]
  apply (sum_le_sum (s:=S) (fun p _ => quad_step (invp_pos p).le (invp_half p) hy hu e)).trans
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul]
  have hsum := (harmonic_bound (by omega : 8192≤n) S (by omega)).trans (harmonic_scale hn)
  have s : (S.card:ℝ) ≤ 0.525*n := by
    have : 40*(S.card:ℝ) ≤ 21*n := by exact_mod_cast hs
    linarith
  unfold mass
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (prime_squares S) (quad_pos (by positivity) _)) ?_) ?_
  · apply (mul_le_mul_of_nonneg_left hsum (by positivity :
      0 ≤ (e+2:ℝ)*(T/256)^e*y)).trans
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity :
      0 ≤ (e+2:ℝ)*(T/256)^e*0.048)]
  have e' := pow_le_pow_left₀ (mul_nonneg sn hy) ht 2
  rw [mul_pow,sq_sqrt (npos hn).le] at e'
  apply (mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ (T/256)^e*y^2)).trans
  linarith only [mul_le_mul_of_nonneg_left e' (by positivity : 0 ≤ (T/256)^e*0.525)]

end
end BD.Optim.Fast
