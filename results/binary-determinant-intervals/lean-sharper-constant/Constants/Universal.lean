import Constants.Finite
import Constants.Short
import Constants.FastCaps

/-! A uniform logarithmic shift at every integer order from two. -/
namespace BD.Optim
open Real Presentation.DetRange

theorem universal {n : ℕ} (h : 2 ≤ n) : Covers n (n+added 12.46 n) := by
  by_cases a : n ≤ 450
  · exact Radix.Short.small h a
  by_cases b : n ≤ 65535
  · exact Flex.Finite.middle (by omega) b
  exact Fast.threshold (by omega)

end BD.Optim
