import Constants.Rectangle

/-! The two digit scales cut the nonuniform error from 1/√n to 0.011/n. -/
namespace BD.Optim.Duplex
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k a b i j p H : ℕ}

def radius (n : ℕ) := ⌈√(n:ℝ)⌉₊
def times (n : ℕ) := 131072*(n/32)
def bill (n p : ℕ) := 1.014/(p:ℝ) + 0.011/(n:ℝ)

lemma radius_le (hn : 10^6 ≤ n) : (radius n:ℝ) ≤ 1.1*√(n:ℝ) := by
  have t : 1000 ≤ √(n:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hn)
  unfold radius
  linarith [Nat.ceil_lt_add_one (sqrt_nonneg (n:ℝ))]

lemma radius_pos (hn : 10^6 ≤ n) : 0 < radius n := by
  unfold radius;apply Nat.ceil_pos.mpr
  have := show 0 < n by omega
  positivity

lemma prime_tax {P H Q D r : ℝ} (p : 0 < P) (lo : 1000 ≤ r)
    (hl : r ≤ H) (hu : H ≤ 1.1*r) (qp : 0 ≤ Q) (q : Q ≤ 1/(100*r))
    (d : D ≤ 160*r) :
    ((D/H+1)*Q + (1+H*Q))/P + (1/H+Q)*Q ≤ 1.014/P + 0.011/r^2 := by
  have rp : 0 < r := by linarith
  have hp := rp.trans_le hl
  have f : D/H ≤ 160 := (div_le_iff₀ hp).mpr (by linarith)
  have e : (D/H+1)*Q + (1+H*Q) ≤ 1.014 := by
    have g : (100*r)*Q ≤ 1 := by rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp q
    linarith only [mul_le_mul_of_nonneg_right f qp, mul_le_mul_of_nonneg_right hu qp,
      g,mul_le_mul_of_nonneg_right lo qp]
  apply add_le_add (div_le_div_of_nonneg_right e p.le)
  apply (mul_le_mul (add_le_add (one_div_le_one_div_of_le rp hl) q) q qp (by positivity)).trans
  field_simp;norm_num

lemma normalized {p H t k : ℕ} (hp : 0 < p) (hH : 0 < H) :
    joint p H t k / (4^k:ℝ)^2 ≤
      let Q := peak k/4^k
      let D := second k/4^k
      ((D/H+1)*Q + (1+H*Q))/p + (1/(H:ℝ)+Q)*Q := by
  apply (div_le_div_of_nonneg_right (mix_bound hp hH k) (by positivity)).trans
  rw [two_axes]
  dsimp;apply le_of_eq;field_simp

theorem cost (hn : 10^6 ≤ n) (hp : 0 < p) (t : ℕ) :
    joint p (radius n) t (times n) / (4^(times n):ℝ)^2 ≤ bill n p := by
  let k := times n
  let r := √(n:ℝ)
  have lo : 1000 ≤ r := le_sqrt_of_sq_le (by exact_mod_cast hn)
  have q : peak k/4^k ≤ 1/(100*r) := by
    apply (central_div k).trans
    apply one_div_le_one_div_of_le (by linarith : 0 < 100*r)
    apply le_sqrt_of_sq_le
    unfold r
    rw [mul_pow,sq_sqrt (by positivity)]
    exact_mod_cast (show 100^2*n ≤ 3*k+1 by unfold k times;omega)
  have d : second k/4^k ≤ 160*r := by
    rw [div_le_iff₀ (by positivity)]
    apply square_cost (by linarith)
    unfold r
    rw [mul_pow,sq_sqrt (by positivity)]
    exact_mod_cast (show 6*k+1 ≤ 160^2*n by unfold k times;omega)
  have a := prime_tax (by positivity : 0 < (p:ℝ)) lo (Nat.le_ceil r) (radius_le hn)
    (by unfold peak;positivity) q d
  rw [show r^2 = (n:ℝ) from sq_sqrt (by positivity)] at a
  exact (normalized hp (radius_pos hn)).trans a

end
end BD.Optim.Duplex
