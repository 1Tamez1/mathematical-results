import Constants.ScalarSize

/-! Explicit bounds on both of the signed final rows. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k : ℕ} {x y : ℝ}
variable {H : ℕ}

lemma side_size (p : 0 < k) : (side k:ℝ) ≤ √(k:ℝ)+1 := by
  have g : 1 ≤ √(k:ℝ) := one_le_sqrt.mpr (by exact_mod_cast p)
  unfold side;rw [Nat.cast_max,Nat.cast_ofNat]
  exact max_le (by linarith) (Nat.ceil_lt_add_one (sqrt_nonneg _)).le

lemma grid_cap (p : 0 < H) : (least H:ℝ) ≤ digits H+2*√(digits H:ℝ)+3 := by
  have a : (least H:ℝ) ≤ gridCost H := by exact_mod_cast (count_scale p).2
  unfold gridCost at a;push_cast at a
  linarith only [a,side_size (show 0 < digits H by unfold digits;omega)]

lemma bit_count (p : 0 < H) :
    (digits H:ℝ)*log 2 ≤ log (H:ℝ)+log 2 := by
  have t : 0 < log 2 := by linarith [log_two_gt_d9]
  have z : 0 ≤ log (H:ℝ) := log_nonneg (by exact_mod_cast p)
  unfold digits;push_cast
  linarith only [(le_div_iff₀ t).mp (Nat.floor_le (div_nonneg z t.le))]

lemma pair_count (p : 65536 ≤ n) (u : n ≤ m) (q : (m:ℝ) ≤ 1.01*n) :
    2*(digits (pairHeight m):ℝ)*log 2 ≤ log (n:ℝ)+log (log (n:ℝ)) := by
  have pm : 65536 ≤ m := p.trans u
  have t := pow_le_pow_left₀ (by positivity)
    (show (pairHeight m:ℝ) ≤ spreadHeight m by exact_mod_cast pair_compare m) 2
  have r : 6*(pairHeight m:ℝ)^2 ≤ (m:ℝ)*log (m:ℝ) := by
    linarith only [t,spread_height_bound (show 8192 ≤ m by omega)]
  have g : 0 < pairHeight m := by unfold pairHeight;omega
  have e := log_le_log (by positivity) r
  rw [log_mul (by norm_num) (by positivity),log_pow,
    log_mul (npos pm).ne' (by linarith [base_log pm])] at e
  have s := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8/6)
  rw [log_div (by norm_num) (by norm_num),show (8:ℝ)=2^3 by norm_num,log_pow] at s
  push_cast at s e
  linarith only [e,s,bit_count g,near_both p u q,log_two_gt_d9]

lemma pair_grid_cap (h : 8192 ≤ log (n:ℝ)) (u : n ≤ m) (q : (m:ℝ) ≤ 1.01*n) :
    2*(least (pairHeight m):ℝ) ≤ (log (n:ℝ)+log (log (n:ℝ)))/log 2 + 3.41*√(log (n:ℝ))+6 := by
  have w := pair_count (big_order h) u q
  have g : 0 < pairHeight m := by unfold pairHeight;omega
  have s : 4*√(digits (pairHeight m):ℝ) ≤ 3.41*√(log (n:ℝ)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by linarith)]
    linarith only [w,(light_log h).2,h,
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (digits (pairHeight m)))]
  linarith only [s,grid_cap g,(le_div_iff₀ (show 0 < log 2 by linarith [log_two_gt_d9])).mpr w]

def profile (x : ℝ) :=
  (x+log x)/log 2 + 9.06*√x + 108 + 4*(x+2.21)/denominator x

theorem two_cost (h : 8192 ≤ log (n:ℝ)) :
    (twoOrder n (blockSize (log (n:ℝ))):ℝ) ≤ n+profile (log (n:ℝ)) := by
  let k := blockSize (log (n:ℝ))
  have p := big_order h
  have pr := principal_estimate p
  have u : n ≤ squareFrame n k := by unfold squareFrame principal;omega
  have sz : (squareFrame n k:ℝ) ≤ n+5.65*√(log (n:ℝ))+97.01+2*k := by
    unfold squareFrame
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat];linarith
  have a : (k:ℝ) ≤ 2*log (n:ℝ) := (block_bounds h).2.1
  have b : (k:ℝ) ≤ 2*(log (n:ℝ)+2.21)/denominator (log (n:ℝ))+1 := (block_bounds h).2.2
  have q : (squareFrame n k:ℝ) ≤ 1.01*n := by
    linarith only [a,sz,root_bound (base_log p),h,x5800 p]
  change ((twoOrder n k):ℝ) ≤ _
  unfold twoOrder profile
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [show 4*(log (n:ℝ)+2.21)/denominator (log (n:ℝ)) =
    2*(2*(log (n:ℝ)+2.21)/denominator (log (n:ℝ))) by ring]
  linarith only [sz,b,pair_grid_cap h u q]

theorem refined (h : 8192 ≤ log (n:ℝ)) :
    Covers n (n+⌈profile (log (n:ℝ))⌉₊) := by
  apply (via_two (big_order h) (small_entry h)).pad
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_add]
  exact (two_cost h).trans (add_le_add le_rfl (Nat.le_ceil _))

end
end BD.Optim.Fast
