import Proof.FairSquare
import Proof.DistanceProbability

/-! The final square, with the stated order, integer prime ranks,
the literal distance condition and its 4^k volume loss. -/
namespace BD.Distance
open BD.Fair
open Finset Matrix Module Submodule Real Presentation.DetRange
open scoped Classical
noncomputable section

lemma four_exp : (4:ℝ) ≤ exp 2 := by
  have t := pow_to_exp (by norm_num) two_exp 2
  norm_num at t
  exact t

def exponent : ℕ := 13000000001

variable {n : ℕ}

lemma polynomial (h : cutoff ≤ n) :
    2 * exp (3*Flip.clock n) * (4:ℝ)^(width n) ≤ (n:ℝ)^exponent := by
  have p := Flip.real_pos h
  have u := times_exp (by norm_num) (exp_pos (3*Flip.clock n)).le two_exp le_rfl
  apply (times_exp (by positivity) (by positivity) u
    (pow_to_exp (by norm_num) four_exp (width n))).trans
  rw [←exp_log (by positivity : 0 < (n:ℝ)^exponent),
    log_pow,exp_le_exp]
  have e : (exponent:ℝ) = 13000000001 := by norm_num [exponent]
  rw [e]
  unfold Flip.clock
  linarith [width_log h,Flip.log4 h]

theorem twelve (h : threshold ≤ n) :
    ∃ G : Square (n+width n), Binary G ∧ G.det ≠ 0 ∧
      (∀ p : Nat.Primes, n+width n ≤ (G.map (Int.castRingHom (ZMod p.val))).rank + 240) ∧
      M n ≤ n^exponent * G.det.natAbs :=
  from_rows (b:=4) h (by simpa only [Int.cast_ofNat] using polynomial (threshold_ge.trans h))
    (fun {_} => conditioned_rows (regime h))

end
end BD.Distance
