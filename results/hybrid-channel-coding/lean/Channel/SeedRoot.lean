import Channel.PolyOrders

/-! For P,j positive compute the smallest integer D with P ≤ D^j.
The recursive calls halve the width of the search interval. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j : ℕ} {R K Y L ε δ p : ℝ}

def bisect (j P a w : ℕ) : ℕ :=
  if w ≤ 1 then a+w else
    if P ≤ (a+w/2)^j then bisect j P a (w/2)
    else bisect j P (a+w/2) (w-w/2)
termination_by w
decreasing_by all_goals omega

lemma bisect_spec (a w : ℕ) (l : a^j < P) (h : P ≤ (a+w)^j) :
    P ≤ (bisect j P a w)^j ∧ ∀ t : ℕ, P ≤ t^j → bisect j P a w ≤ t := by
  induction w using Nat.strong_induction_on generalizing a with
  | h w ih =>
    rw [bisect]
    split_ifs with g v
    · refine ⟨h,fun t y => ?_⟩
      have u : a < t := by
        by_contra! e
        exact l.not_ge (y.trans (Nat.pow_le_pow_left e j))
      omega
    · exact ih _ (by omega) a l v
    · have e : a+w/2+(w-w/2) = a+w := by omega
      exact ih _ (by omega) _ (lt_of_not_ge v) (by rwa [e])

def radixSize (j P : ℕ) := if j = 0 ∨ P = 0 then 1 else bisect j P 0 P

theorem radix_spec (g : 0 < j) (u : 0 < P) :
    P ≤ (radixSize j P)^j ∧ ∀ t : ℕ, P ≤ t^j → radixSize j P ≤ t := by
  rw [radixSize,if_neg (by omega)]
  apply bisect_spec
  · rwa [zero_pow g.ne']
  rw [zero_add]
  simpa only [pow_one] using Nat.pow_le_pow_right u (show 1 ≤ j from g)

lemma radix_pos (j P : ℕ) : 0 < radixSize j P := by
  by_cases f : j = 0 ∨ P = 0
  · rw [radixSize,if_pos f]; decide
  have g : 0 < j := by omega
  have h := (radix_spec g (show 0 < P by omega)).1
  by_contra! t
  rw [show radixSize j P = 0 by omega,zero_pow g.ne'] at h
  omega

end Channel.Arithmetic
