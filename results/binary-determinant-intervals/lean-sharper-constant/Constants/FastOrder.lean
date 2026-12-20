import Constants.FastCore
import Constants.PowerCost

/-! Explicit all-integer overhead with three rounded lines. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m : ℕ}

def liftHeight (m : ℕ) := ⌊√((m:ℝ)*log (2*(m:ℝ))/2)⌋₊
def pairHeight (m : ℕ) := ⌊√((m:ℝ)*log (2*(m+1:ℝ))/8)+1/2⌋₊+1
def frameSize (m : ℕ) := principal m + 1 + least (liftHeight (principal m))
def order (n : ℕ) := frameSize (n+44) + 2 + 2*least (pairHeight (frameSize (n+44)))

lemma small_cost (h : 0 < m) : Small m (liftHeight m) := by
  have p : (1:ℝ) ≤ m := by exact_mod_cast h
  have l := log_nonneg (by linarith : 1 ≤ 2*(m:ℝ))
  let z := (m:ℝ)*log (2*(m:ℝ))/2
  have v := Nat.lt_floor_add_one (√z)
  have e := pow_lt_pow_left₀ v (sqrt_nonneg z) (by decide : (2:ℕ) ≠ 0)
  rw [sq_sqrt (by unfold z;positivity)] at e
  refine ⟨h,?_⟩
  change _ < 2*(↑⌊√z⌋₊+1:ℝ)^2
  unfold z at *;linarith only [e]

lemma pair_charge (p : 0 < m) : Discrepancy.Modest m (pairHeight m) := by
  refine ⟨p,Nat.succ_pos _,?_⟩
  let z := (m:ℝ)*log (2*(m+1:ℝ))/8
  have l := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m] : (1:ℝ) ≤ 2*(m+1:ℝ))
  have g : 0 ≤ z := by unfold z;positivity
  have t : 2*√z < 2*(pairHeight m:ℝ)-1 := by
    change 2*√z < 2*(↑(⌊√z+1/2⌋₊+1:ℕ):ℝ)-1
    push_cast;linarith [Nat.lt_floor_add_one (√z+1/2)]
  have w := pow_lt_pow_left₀ t (by positivity) (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,sq_sqrt g] at w
  unfold z at w;linarith

lemma pair_compare (m : ℕ) : pairHeight m ≤ spreadHeight m := by
  unfold pairHeight spreadHeight
  generalize √((m:ℝ)*log (2*(m+1:ℝ))/8) = z
  have h : (0:ℝ) ≤ ↑⌈z⌉₊ := by positivity
  by_cases p : 0 ≤ z+1/2
  · have u := Nat.floor_le p
    have t : ⌊z+1/2⌋₊ < ⌈z⌉₊+1 := by
      exact_mod_cast (show (↑⌊z+1/2⌋₊:ℝ) < ↑⌈z⌉₊+1 by linarith [Nat.le_ceil z])
    omega
  rw [Nat.floor_of_nonpos (by linarith : z+1/2 ≤ 0)];omega

theorem effective (h : 65536 ≤ n) : Covers n (order n) := by
  obtain ⟨X,f,d,A,a,sz,det⟩ := core (by omega) (retain44 h)
  have p : 0 < principal (n+44) := by unfold principal;omega
  have u := one_column sz a.binary a.nz a.defic det (small_cost p) (least_ok _)
  exact u.shared (pair_charge (by omega)) (least_ok _)

end
end BD.Optim.Fast
