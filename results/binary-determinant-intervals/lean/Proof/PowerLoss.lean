import Proof.PowerGain
import Proof.CubeLoss

/-! The two losses come from unused inner coordinates and from
perturbing and multiplying the large cofactors. -/
namespace BD.Cube.Power
open Real
noncomputable section

variable {W k n r m d C v : ℝ}

lemma root_room (hw : 1 ≤ W) (p : W^52 ≤ r) :
    W^51 * r^((1:ℝ)/52) ≤ r := by
  have wp : 0 < W := by linarith
  have rp : 0 < r := (by positivity : 0 < W^52).trans_le p
  apply le_of_pow_le_pow_left₀ (by decide : (52:ℕ) ≠ 0) rp.le
  have e : (r^((1:ℝ)/52))^52 = r := by
    rw [←rpow_mul_natCast rp.le]
    norm_num
  rw [mul_pow,e,←pow_mul,mul_comm 51 52,pow_mul,pow_succ r 51]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) p _) rp.le

lemma unused (hk : 1 ≤ k) (kw : k ≤ W) (low : W^52 ≤ r)
    (pm : 0 < m) (pc : 0 < C) (le : d ≤ r) (lo : m*r ≤ n) (hi : n ≤ m*(r+2))
    (near : r-d ≤ 3+C*r^((1:ℝ)/52)) :
    W^50*m ≤ n ∧ W^50*k*(n-m*d) ≤ (5+C)*n := by
  have hw := hk.trans kw
  have wp : 0 < W := by linarith
  have first := (pow_le_pow_right₀ hw (by decide : 50 ≤ 52)).trans low
  have second := (pow_le_pow_right₀ hw (by decide : 51 ≤ 52)).trans low
  constructor
  · rw [mul_comm]; exact (mul_le_mul_of_nonneg_left first pm.le).trans lo
  have base : W^51*(r+2-d) ≤ (5+C)*r := by
    linarith only [second,mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ W^51),
      mul_le_mul_of_nonneg_left (root_room hw low) pc.le]
  have z : W^50*k ≤ W^51 := by
    rw [pow_succ W 50]
    exact mul_le_mul_of_nonneg_left kw (by positivity)
  have pd := (mul_le_mul_of_nonneg_left le pm.le).trans lo
  apply (mul_le_mul_of_nonneg_right z (sub_nonneg.mpr pd)).trans
  linarith only [mul_le_mul_of_nonneg_left base pm.le,
    mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ 5+C),
    mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ W^51)]

lemma scaled_error (hk : 1 ≤ k) (kw : k ≤ W) (low : W^52 ≤ r)
    (pm : 0 < m) (pd : 0 < d) (pc : 0 < C) (le : d ≤ r)
    (lo : m*r ≤ n) (hi : n ≤ m*(r+2)) (near : r-d ≤ 3+C*r^((1:ℝ)/52))
    (log_m : log m = k * log 2) (u : log n ≤ 2*k)
    (gain : m*(d*(k/2-1)*log 2 + d/2*log d - 3*d/W^50) ≤ m*log 2 + v) :
    (n/2*log n - n*log 2 - v)*W^50 ≤ (14+2*C)*n := by
  obtain ⟨b,c⟩ := unused hk kw low pm pc le lo hi near
  have pw : 0 < W := by linarith
  exact weighted_loss hk pm pd (by positivity) log_m u
    ((mul_le_mul_of_nonneg_left le pm.le).trans lo) b c gain

lemma convert_error {K R x : ℝ} (p : 0 < n) (pk : 0 < K)
    (a : n^((1:ℝ)/200) ≤ 2^50*R) (b : x*R ≤ K*n) :
    x ≤ (2^50*K)*n^((199:ℝ)/200) := by
  have f : (199:ℝ)/200 = 1 - 1/200 := by norm_num
  rw [f,rpow_sub p,rpow_one,←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases z : 0 ≤ x
  · apply (mul_le_mul_of_nonneg_left a z).trans
    linarith only [mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 2^50)]
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge z) (by positivity)) (by positivity)

end
end BD.Cube.Power
