import Proof.SignGrowth
import Proof.Hadamard

/-! A same-order obstruction. Every determinant-one inverse entry is a
minor of one lower order, whose absolute maximum is strictly smaller
than the current maximum from binary order three onwards. -/
namespace BD
open Real Matrix Presentation.DetRange
noncomputable section

variable {n : ℕ} {D : ℤ}

theorem Entry.minor_bound (h : Entry (n+1) D) : D.natAbs ≤ M n := by
  obtain ⟨U,s,j,b,_,_,_,v⟩ := h
  change (U.updateRow s (Pi.single j 1)).det = _ at v
  rw [← adjugate_apply,adjugate_fin_succ_eq_det_submatrix] at v
  have t := le_M (A:=U.submatrix s.succAbove j.succAbove) (fun _ _ => b _ _)
  rw [← v]
  simpa [Int.natAbs_mul,Int.natAbs_pow] using t

theorem bStar_le_previous (hn : 1 ≤ n) : bStar (n+1) ≤ M n := by
  simpa using (realized_iff.mp (star_spec (n:=n+1) (by omega) le_rfl)).minor_bound

lemma binary_upper_sq (n : ℕ) : (2^n * M n)^2 ≤ (n+1)^(n+1) := by
  rw [← sign_binary]
  have z := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (sign_upper (n+1)) 2
  rw [signBound_sq] at z
  exact_mod_cast z

theorem M_two : M 2 = 1 := by
  have u := binary_upper_sq 2
  have e := one_le_M 2
  norm_num at u
  nlinarith

theorem M_three : M 3 = 2 := by
  let A : Square 3 := of fun i j => if i=j then (0:ℤ) else 1
  have b : Binary A := by
    intro i j
    simp only [A,of_apply]
    split <;> first | exact zero_bit | exact one_bit
  have d : A.det = 2 := by rw [det_fin_three]; simp [A]
  have q := le_M b
  rw [d] at q
  have u := binary_upper_sq 3
  norm_num at u q
  nlinarith

theorem M_strict (hn : 2 ≤ n) : M n < M (n+1) := by
  rcases eq_or_lt_of_le hn with h | h
  · subst n; rw [M_two,show 2+1=3 by rfl,M_three]; decide
  have sq : (2:ℝ) ≤ √((n+1:ℕ):ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    exact_mod_cast (show 4 ≤ n+1 by omega)
  have improve : 2 * signMax (n+1) < signMax (n+1+1) := by
    have hpos : (0:ℝ) < signMax (n+1) := by exact_mod_cast signMax_pos (Nat.succ_pos n)
    have z := mul_lt_mul_of_pos_left
      (show (2:ℝ) < 1 + 9/16 * √((n+1:ℕ):ℝ) by linarith) hpos
    rw [mul_comm] at z
    exact_mod_cast z.trans_le (sign_growth (Nat.succ_pos n))
  rw [sign_binary,sign_binary,pow_succ',←mul_assoc] at improve
  exact lt_of_mul_lt_mul_left improve (by omega)

theorem no_same_order (hn : 3 ≤ n) : ¬ Entry n (M n) := by
  obtain _|n := n
  · omega
  intro h
  have u : M (n+1) ≤ M n := by simpa using h.minor_bound
  exact (M_strict (by omega : 2 ≤ n)).not_ge u

theorem bStar_strict (hn : 3 ≤ n) : bStar n < M n := by
  obtain _|n := n
  · omega
  exact (bStar_le_previous (by omega)).trans_lt (M_strict (by omega))

theorem bStar_three : bStar 3 = 1 := by
  have s := bStar_strict (by decide : 3 ≤ 3)
  rw [M_three] at s
  have := one_le_bStar (by decide : 2 ≤ 3)
  omega

end
end BD

