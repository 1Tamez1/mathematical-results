import Proof.PowerSpace

/-! The shorter coprime search fits the new schedule. The entire loss
from small subsets and the adjustment of large layers is at most 3md/R. -/
namespace BD.Cube.Power
open Real
noncomputable section

variable {n h k r d : ℕ}

lemma Plan.count (b : Plan n h k r) (le : d ≤ r) :
    (min d k+k)*d+1 ≤ 2^(53*h) := by
  have E := Nat.mul_le_mul (show min d k+k ≤ 2*k by omega) (le.trans b.upper)
  have f : 8*k < 2^h := by
    have := b.small
    have := b.kbig
    omega
  apply Nat.succ_le_of_lt
  calc
    _ ≤ _ := E
    _ = (8*k)*(2^h)^52 := by ring
    _ < (2^h)*(2^h)^52 := Nat.mul_lt_mul_of_pos_right f (by positivity)
    _ = 2^(53*h) := by rw [←pow_succ',←pow_mul,mul_comm h 53]

theorem Plan.shape (b : Plan n h k r) (p : 0 < d) (le : d ≤ r) : Shape k d (53*h) := by
  have hh := b.large
  have tail := b.many
  have short := Sieve.linear_search (53*h)
  exact ⟨by omega,p,by omega,b.count le,by omega⟩

lemma Plan.acc (b : Plan n h k r) : (2^h)^50 + 1 ≤ 2^(53*h) := by
  rw [←pow_mul]
  have := b.large
  exact Nat.pow_lt_pow_right (by decide) (by omega)

lemma Plan.tail (b : Plan n h k r) :
    (k:ℝ)*(9/10:ℝ)^k ≤ 1/(((2^h)^50:ℕ):ℝ) := by
  have low : 7*(h*51) ≤ k := by have := b.many; omega
  have ks : (k:ℝ) ≤ (2:ℝ)^h := by
    have := b.small
    exact_mod_cast (show k ≤ 2^h by omega)
  have q : (9/10:ℝ)^k ≤ (1/2:ℝ)^(h*51) := by
    apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num) low).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  apply (mul_le_mul ks q (by positivity) (by positivity)).trans_eq
  push_cast
  rw [div_pow,one_pow,pow_mul,pow_succ ((2:ℝ)^h) 50]
  field_simp

lemma Plan.certified (b : Plan n h k r) (p : 0 < d) (o : HadamardOrder d) (fit : d+3 ≤ r) :
    certificate k d (53*h) ≤ bStar n := by
  apply Cube.certified (z:=r-(d+3)) (bits:=2*k) (b.shape p (by omega)) o
  · rw [Nat.add_sub_of_le fit]; exact b.room
  rw [Nat.add_sub_of_le fit]; exact b.bank

theorem Plan.gain (b : Plan n h k r) (p : 0 < d) (le : d ≤ r) :
    (2:ℝ)^k * (d*(k/2-1:ℝ)*log 2 + d/2*log d - 3*d/((2:ℝ)^h)^50) ≤
      (2:ℝ)^k * log 2 + log (certificate k d (53*h):ℝ) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    certified_log_at (b.shape p le) (by positivity) b.acc b.tail

end
end BD.Cube.Power
