import Constants.Middle
import Constants.Early
import Constants.FastCaps

/-! A first complete combination of the three constructions. -/
namespace BD.Optim
open Real Presentation.DetRange

theorem every {n : ℕ} (h : 2 ≤ n) : Covers n (n+added 14.6 n) := by
  by_cases a : n ≤ 594
  · exact Radix.Early.small h a
  by_cases b : n ≤ 65535
  · exact Flex.middle (by omega) b
  apply (Fast.threshold (show 65536 ≤ n by omega)).pad
  exact Nat.add_le_add_left (Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (by norm_num) (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))) _

end BD.Optim
