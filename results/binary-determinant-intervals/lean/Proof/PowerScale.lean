import Proof.PowerLoss
import Proof.GreedyOrder

/-! Conversion from the integer dimensions to a uniform real power of n. -/
namespace BD.Cube.Power
open Real
noncomputable section

variable {n h k r d : ℕ} {C : ℝ}

lemma Plan.n_pos (b : Plan n h k r) : 0 < n :=
  lt_of_lt_of_le (by positivity) b.bottom

lemma Plan.kbound (b : Plan n h k r) :
    1 ≤ (k:ℝ) ∧ (k:ℝ) ≤ (2:ℝ)^h ∧ log (n:ℝ) ≤ 2*k := by
  have a : 1 ≤ k := le_trans (by decide) b.kbig
  have f : k ≤ 2^h := by have := b.small; omega
  exact ⟨by exact_mod_cast a,by exact_mod_cast f,by simpa using log_power b.n_pos b.log_size⟩

lemma Plan.relative (b : Plan n h k r) : (n:ℝ)^((1:ℝ)/200) ≤ 2^50*((2:ℝ)^h)^50 := by
  apply le_of_pow_le_pow_left₀ (by decide : (200:ℕ) ≠ 0) (by positivity)
  have e : ((n:ℝ)^((1:ℝ)/200))^200 = (n:ℝ) := by
    rw [←rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  rw [e,←mul_pow,←pow_succ',←pow_mul,←pow_mul,mul_comm (h+1) (50*200)]
  exact_mod_cast b.limit

lemma Plan.comparison (b : Plan n h k r) (p : 0 < d)
    (le : d+3 ≤ r) (pc : 0 < C) (a : (r:ℝ)-d ≤ 3+C*(r:ℝ)^((1:ℝ)/52)) :
    ((n:ℝ)/2*log n - n*log 2 - log (certificate k d (53*h):ℝ))*((2:ℝ)^h)^50 ≤
      (14+2*C)*n := by
  obtain ⟨hk,kw,u⟩ := b.kbound
  have lo : (2:ℝ)^k*r ≤ n := by exact_mod_cast (show 2^k*r ≤ n by have := b.room; omega)
  have hi : (n:ℝ) ≤ (2:ℝ)^k*((r:ℝ)+2) := by exact_mod_cast b.top.le
  exact scaled_error hk kw (by exact_mod_cast b.lower) (by positivity) (by positivity)
    pc (by exact_mod_cast (show d ≤ r by omega)) lo hi a (log_pow 2 k) u (b.gain p (by omega))

lemma Plan.near (b : Plan n h k r)
    (orders : ∀ a : ℕ, 0 < a → (a:ℝ)-Seq.nearest a ≤ C*(a:ℝ)^((1:ℝ)/52))
    (pc : 0 < C) :
    let d := Seq.nearest (r-3)
    HadamardOrder d ∧ 0 < d ∧ d+3 ≤ r ∧ (r:ℝ)-d ≤ 3+C*(r:ℝ)^((1:ℝ)/52) := by
  have hr := b.wide
  have pr : 0 < r-3 := by omega
  obtain ⟨o,p,le⟩ := Seq.nearest_spec pr
  have a := orders (r-3) pr
  refine ⟨o,p,by omega,?_⟩
  have t := mul_le_mul_of_nonneg_left (rpow_le_rpow
    (Nat.cast_nonneg (α:=ℝ) (r-3))
    (Nat.cast_le.mpr (Nat.sub_le r 3)) (by norm_num : (0:ℝ) ≤ 1/52)) pc.le
  rw [Nat.cast_sub (by omega : 3 ≤ r),Nat.cast_ofNat] at t
  rw [Nat.cast_sub (by omega : 3 ≤ r),Nat.cast_ofNat] at a
  linarith only [a,t]

lemma Plan.hadamard_error (b : Plan n h k r) :
    (log (H n) - ((n:ℝ)/2*log n - n*log 2))*((2:ℝ)^h)^50 ≤ 2*n := by
  obtain ⟨hk,kw,u⟩ := b.kbound
  have x := sign_increment b.n_pos
  rw [log_signBound b.n_pos] at x
  have q : log (H n) - ((n:ℝ)/2*log n - n*log 2) ≤ 2*((2:ℝ)^h) := by
    rw [H,log_div (signBound_pos (by omega)).ne' (by positivity),log_pow]
    linarith only [x,hk,kw,u]
  have low : ((2:ℝ)^h)^51 ≤ (r:ℝ) := by
    apply (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by decide : 51 ≤ 52)).trans
    exact_mod_cast b.lower
  have le : (r:ℝ) ≤ n := by
    exact_mod_cast ((Nat.le_mul_of_pos_left r (by positivity : 0 < 2^k)).trans
      (show 2^k*r ≤ n by have := b.room; omega))
  apply (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ ((2:ℝ)^h)^50)).trans
  rw [mul_assoc,←pow_succ']
  exact mul_le_mul_of_nonneg_left (low.trans le) (by norm_num)

end
end BD.Cube.Power
