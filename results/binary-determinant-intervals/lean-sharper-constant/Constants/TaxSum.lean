import Constants.Tax

/-! Average all primes from the old matrix together with the new primes
up to n². The final larger divisors contribute at most 1/n. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
open Fast Flex
variable {q : Nat.Primes}

def watch (A : Matrix X X ℤ) (n : ℕ) := divisors A.det ∪ below (n^2)

lemma cubic (hn : 2^26 ≤ n) : n+n^2 ≤ n^3 := by
  nlinarith only [show n ≤ n^2 by nlinarith,
    Nat.mul_le_mul_right (n^2) (show 2 ≤ n by omega)]

lemma watch_size (hn : 2^26 ≤ n) (hi : 20*Fintype.card X ≤ 21*n) (b : Binary A) :
    (watch A n).card ≤ n^3 := by
  have t : (below (n^2)).card ≤ n^2 := by
    rw [below,card_subtype]
    apply (card_filter_le _ _).trans
    rw [Nat.card_Ico]; omega
  apply le_trans (card_union_le _ _) (le_trans _ (cubic hn))
  have := divisor_half b;omega

lemma log_size (hn : 2^26 ≤ n) : 1 + log ((n^3:ℕ):ℝ) ≤ 0.007*√(n:ℝ) := by
  have hp := Fast.npos (by omega : 65536 ≤ n)
  have l : 8192 ≤ √(n:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hn)
  have g := log_le_sub_one_of_pos (by positivity : 0 < √(n:ℝ)/2^13)
  rw [log_div (by positivity) (by norm_num),log_pow,log_sqrt hp.le] at g
  rw [Nat.cast_pow,log_pow]
  push_cast at g ⊢
  linarith only [g,l,log_two_lt_d9]

lemma base_total (hn : 2^26 ≤ n) (hi : 20*Fintype.card X ≤ 21*n) (b : Binary A) :
    ∑ p ∈ watch A n, basePrice n p ≤ 0.953 := by
  have sz := cubic hn
  have v := (harmonic_bound (by omega : 8192 ≤ n^3) (watch A n) (watch_size hn hi b)).trans
    (log_size hn)
  unfold basePrice
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have z : 0 ≤ err n := by unfold err;positivity
  linarith only [mul_le_mul_of_nonneg_left v z,prime_squares (watch A n),
    err_bound (by omega : 65536 ≤ n)]

lemma corner_total (hn : 65536 ≤ n) (hi : 20*Fintype.card X ≤ 21*n) (b : Binary A) :
    ∑ p ∈ divisors A.det, (1/256)*(invp p+err n)^2 ≤ 0.003 := by
  have cap : 40*(divisors A.det).card ≤ 21*n := by have := divisor_half b;omega
  rw [←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (Fast.aggregate hn cap 0
    (by unfold err;positivity) (err_bound hn)) (by norm_num : (0:ℝ) ≤ 1/256))
  norm_num [Fast.mass,quad]

theorem total (hn : 2^26 ≤ n) (hi : 20*Fintype.card X ≤ 21*n) (s : Fast.Sound A n 1) :
    (𝔼 w, 𝔼 i, ∑ p ∈ watch A n, tax A n p w i) ≤ 0.956 := by
  have h : 65536 ≤ n := by omega
  let V := divisors A.det
  let W := watch A n
  let extra (p : Nat.Primes) := if p ∈ V then (1/256)*(invp p+err n)^2 else 0
  have one (p : Nat.Primes) :
      (𝔼 w, 𝔼 i, tax A n p w i) ≤ basePrice n p + extra p := by
    unfold extra;split
    next yes => exact old_bill h s (missing_prime _ yes s.nz)
    next no =>
      rw [add_zero]
      exact new_bill h s (Nat.eq_zero_of_not_pos
        (fun e => no ((mem_divisors s.nz).mpr (defect_positive.mp e))))
  have e : W.filter (fun p => p ∈ V) = V := by ext; simp [W,watch,V];tauto
  simp_rw [expect_sum_comm]
  apply (sum_le_sum (s:=W) (fun p _ => one p)).trans
  unfold extra
  rw [sum_add_distrib,←sum_filter,e]
  exact (add_le_add (base_total hn hi s.binary) (corner_total h hi s.binary)).trans (by norm_num)

end
end BD.Optim.Duplex
