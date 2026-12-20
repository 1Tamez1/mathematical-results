import Proof.Signs

/-! The sign and binary Hadamard bounds and equality at Hadamard orders. -/
namespace BD
open Real Matrix
noncomputable section

def signBound (n : ℕ) := (n:ℝ)^((n:ℝ)/2)
def H (n : ℕ) := signBound (n+1)/(2:ℝ)^n
def signGap (n : ℕ) := log (signBound n) - log (signMax n)

variable {n : ℕ}

lemma signBound_sq (n : ℕ) : signBound n ^ 2 = (n:ℝ)^n := by
  rw [signBound,← rpow_mul_natCast (Nat.cast_nonneg n)]
  push_cast
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),rpow_natCast]

lemma signBound_pos (hn : 0 < n) : 0 < signBound n := by unfold signBound; positivity
lemma H_pos (n : ℕ) : 0 < H n := div_pos (signBound_pos (by omega)) (by positivity)

theorem sign_upper (n : ℕ) : (signMax n:ℝ) ≤ signBound n := by
  obtain ⟨A,s,m⟩ := sign_maximizer n
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (by unfold signBound; positivity)).mp
  rw [signBound_sq,←m,Int.cast_natAbs,Int.cast_abs,sq_abs]
  exact sign_upper_sq s

theorem hadamard_attains (o : HadamardOrder n) : (signMax n:ℝ) = signBound n := by
  apply le_antisymm (sign_upper n)
  obtain ⟨A,s,e⟩ := o
  have det := congrArg Matrix.det e
  rw [det_mul,det_transpose,det_smul,Fintype.card_fin,det_one,mul_one,←sq] at det
  apply le_trans _ (show (A.det.natAbs:ℝ) ≤ signMax n by exact_mod_cast le_signMax s)
  apply (sq_le_sq₀ (by unfold signBound; positivity) (Nat.cast_nonneg _)).mp
  rw [signBound_sq,Int.cast_natAbs,Int.cast_abs,sq_abs]
  exact (by exact_mod_cast det.symm : (n:ℝ)^n = (A.det:ℝ)^2).le

theorem binary_upper (n : ℕ) : (M n:ℝ) ≤ H n := by
  have t := sign_upper (n+1)
  rw [sign_binary,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm] at t
  exact (le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr t

theorem binary_attains (o : HadamardOrder (n+1)) : (M n:ℝ) = H n := by
  have t := hadamard_attains o
  rw [sign_binary,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm] at t
  exact (eq_div_iff (by positivity : (2:ℝ)^n ≠ 0)).mpr t

lemma log_signBound (hn : 0 < n) : log (signBound n) = (n:ℝ)/2 * log n :=
  log_rpow (by exact_mod_cast hn) _

lemma signGap_eq (n : ℕ) : log (H n) - log (M n) = signGap (n+1) := by
  have p := signBound_pos (Nat.succ_pos n)
  have q : 0 < (M n:ℝ) := by exact_mod_cast one_le_M n
  rw [H,log_div p.ne' (by positivity),signGap,sign_binary,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,log_mul (by positivity) q.ne']
  ring

end
end BD
