import Constants.CompactInterval
import Constants.Paley
import Constants.Combine

/-! A direct transfer from any finite mixed-radix estimate.
Orders may be padded at the small end and restricted at the large end. -/
namespace BD.Optim.Radix
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open Flex

variable {n m k lo hi i : ℕ} {c : ℝ}

theorem radix_cover (L : List (ℕ × ℕ)) (valid : ∀ d ∈ L, Fits k d)
    (budget : size L+k+2 ≤ m)
    (test : (n+1)^(n+1) < ((Nat.fib k+1)*volumeAt L)^2 * 2^(2*n)) : Covers n m := by
  intro t ht
  apply improved_interval L valid budget
  by_contra! h
  exact (not_le_of_gt test) ((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (h.trans ht) 2)).trans (normalized_squared _))

theorem fill (p : 0 ≤ c) (a : 1 ≤ lo) (l : lo ≤ n) (h : n ≤ hi)
    (pay : (m:ℝ)-1 < lo + c*low8 lo i) (r : Covers hi m) :
    Covers n (n+added c n) := by
  apply (r.restrict h).pad
  have v := pay.trans_le (add_le_add (show (lo:ℝ) ≤ n by exact_mod_cast l)
    ((mul_le_mul_of_nonneg_left ((low8_ok i a).trans
      (Real.log_le_log (by positivity) (show (lo:ℝ) ≤ n by exact_mod_cast l))) p).trans
        (Nat.le_ceil _)))
  change (m:ℝ)-1 < n+(added c n:ℝ) at v
  have t : m < n+added c n+1 := by exact_mod_cast sub_lt_iff_lt_add.mp v
  omega

theorem reach (h : Covers hi m) (l : lo ≤ n) (u : n ≤ hi) {d : ℕ}
    (c : m ≤ lo+d) : Covers n (n+d) :=
  (h.restrict u).pad (by omega)

end
end BD.Optim.Radix
