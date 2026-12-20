import Proof.DistanceSquare
import Proof.FairTransfer
import Proof.TrialCost

/-! Parameters for an end-to-end sampler with the independent flip law and
the real distance test. Use either the real ceiling or a bit-length rule. -/
namespace BD.Original
open Finset Matrix Real Presentation.DetRange
open scoped Classical
noncomputable section

def integerWidth (n : ℕ) := 16*(128*digitsNeeded n+Flip.C+1)

structure Plan (n k : ℕ) : Prop where
  size : Fair.threshold ≤ n
  many : Fair.width n ≤ k
  paid : (k:ℝ) ≤ 5000000000 * log n
  range : Fair.RangeOK n k (Fair.fourth n)

variable {n k : ℕ}

theorem exact_plan (h : Fair.threshold ≤ n) : Plan n (Fair.width n) :=
  ⟨h,le_rfl,Fair.width_log (Fair.threshold_ge.trans h),Fair.regime h⟩

theorem integer_plan (h : Fair.threshold ≤ n) : Plan n (integerWidth n) := by
  have hn := Fair.threshold_ge.trans h
  have big := Flip.size hn
  have below : log (n:ℝ) ≤ digitsNeeded n := by
    have l := log_le_log (Flip.real_pos hn)
      (by exact_mod_cast (digits_gt n).le : (n:ℝ) ≤ 2^digitsNeeded n)
    rw [log_pow] at l
    exact l.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))
  have a : Flip.K n ≤ 128*digitsNeeded n := by
    rw [Flip.K,Nat.ceil_le]
    push_cast
    linarith
  have b : Fair.width n ≤ integerWidth n := by unfold Fair.width integerWidth; omega
  have c : (integerWidth n:ℝ) ≤ 5000000000 * log n := by
    unfold integerWidth Flip.C
    push_cast
    linarith [digits_bound (show 2 ≤ n by omega),Flip.log4 hn]
  have small : integerWidth n ≤ n := by
    rw [←Nat.cast_le (α:=ℝ)]
    linarith [log_at_scale hn,Flip.log4 hn]
  have lg : Fair.cutoffPower ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) h
  unfold Fair.cutoffPower at lg
  have low : 2^(Nat.log 2 n/4) ≤ Fair.fourth n := by
    apply Fair.le_fourth
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self _ (by omega))
  have upper : integerWidth n ≤ 2^28*(Nat.log 2 n/4+1) := by
    unfold integerWidth digitsNeeded Flip.C
    omega
  have r := Fair.regime h
  exact ⟨h,b,c,r.positive.trans_le b,small,
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 2)).trans
      ((Fair.exponential (by omega)).trans low),r.low,r.high⟩

lemma Plan.initial (p : Plan n k) : cutoff ≤ n := Fair.threshold_ge.trans p.size

lemma Plan.power (p : Plan n k) :
    2 * exp (3*Flip.clock n) * (4:ℝ)^k ≤ (n:ℝ)^Distance.exponent := by
  have pos := Flip.real_pos p.initial
  have u := times_exp (by norm_num) (exp_pos (3*Flip.clock n)).le two_exp le_rfl
  apply (times_exp (by positivity) (by positivity) u
    (pow_to_exp (by norm_num) Distance.four_exp k)).trans
  rw [←exp_log (by positivity : 0 < (n:ℝ)^Distance.exponent),log_pow,exp_le_exp]
  have e : (Distance.exponent:ℝ) = 13000000001 := by norm_num [Distance.exponent]
  rw [e]
  unfold Flip.clock
  linarith [p.paid,Flip.log4 p.initial]

lemma Plan.gain [NeZero n] (p : Plan n k) {B : Square n} (s : Flip.success B)
    {G : Fair.Pad (Fin n) k} (loss : |B.det| ≤ 4^k * |G.det|) :
    (M n:ℤ) ≤ (n:ℤ)^Distance.exponent * |G.det| := by
  have back : (M n:ℝ) ≤ 2 * exp (3*Flip.clock n) * (B.det:ℝ) := by
    have ret : exp (-3*Flip.clock n) / 2 * (M n:ℝ) ≤ (B.det:ℝ) := s.2.2.2
    rw [neg_mul,exp_neg] at ret
    have pos := exp_pos (3*Flip.clock n)
    field_simp at ret
    nlinarith
  have lg := (Int.cast_le (R:=ℝ)).mpr ((le_abs_self B.det).trans loss)
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_abs] at lg
  have bnd := back.trans (mul_le_mul_of_nonneg_left lg (by positivity))
  rw [←mul_assoc] at bnd
  rw [←Int.cast_le (R:=ℝ),Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_natCast,Int.cast_abs]
  exact bnd.trans (mul_le_mul_of_nonneg_right p.power (abs_nonneg _))

end
end BD.Original
