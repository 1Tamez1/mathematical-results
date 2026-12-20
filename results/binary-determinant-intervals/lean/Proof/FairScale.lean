import Proof.PivotLarge

/-! Fully explicit fourth-root cutoff for the supplementary reduction. -/
namespace BD.Fair
open Finset Matrix Module Submodule Real
open scoped Classical
noncomputable section

def cutoffPower : ℕ := 360

def threshold : ℕ := 2^cutoffPower

def fourth (n : ℕ) := Nat.findGreatest (fun j => j^4 ≤ n) n

variable {n a : ℕ}

lemma threshold_ge : cutoff ≤ threshold := by
  rw [threshold]
  exact (show cutoff ≤ 2^50 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide))

lemma fourth_le (n : ℕ) : (fourth n)^4 ≤ n :=
  Nat.findGreatest_spec (P:=fun j => j^4 ≤ n) (Nat.zero_le n) (by simp)

lemma le_fourth (h : a^4 ≤ n) : a ≤ fourth n := by
  apply Nat.le_findGreatest (P:=fun j => j^4 ≤ n) _ h
  by_cases z : a=0
  · simp [z]
  simpa only [pow_one] using
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero z) (show 1 ≤ 4 by decide)).trans h

lemma fourth_lt (n : ℕ) : n < (fourth n+1)^4 := by
  by_contra! h
  exact Nat.not_succ_le_self _ (le_fourth h)

lemma exponential (ha : 90 ≤ a) : 1000000*(2^28*(a+1))^2 ≤ 2^a := by
  induction a,ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ 2 a]
    have q : (a+1+1)^2 ≤ (a+1)^2*2 := by nlinarith
    rw [mul_pow] at ih ⊢
    nlinarith only [ih,q]

lemma scale_width (h : threshold ≤ n) :
    width n ≤ 2^28*(Nat.log 2 n/4+1) := by
  have hn := threshold_ge.trans h
  have a : cutoffPower ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) h
  unfold cutoffPower at a
  let d := Nat.log 2 n/4
  have big : (90:ℝ) ≤ d := by exact_mod_cast (show 90 ≤ d by unfold d; omega)
  have bd : n ≤ 2^(4*(d+1)) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold d; omega))
  have b := log_le_log (Flip.real_pos hn) (by exact_mod_cast bd : (n:ℝ) ≤ 2^(4*(d+1)))
  rw [log_pow] at b
  push_cast at b
  have logtwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have l : log n ≤ 4*((d:ℝ)+1) := b.trans (mul_le_of_le_one_right (by positivity) logtwo)
  have u := Nat.ceil_lt_add_one (show 0 ≤ 128*log (n:ℝ) by linarith [Flip.log4 hn])
  change width n ≤ 2^28*(d+1)
  rw [←Nat.cast_le (α:=ℝ)]
  unfold width Flip.K Flip.C
  push_cast
  linarith

theorem regime (h : threshold ≤ n) : RangeOK n (width n) (fourth n) := by
  have hn := threshold_ge.trans h
  have a : cutoffPower ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) h
  unfold cutoffPower at a
  have low : 2^(Nat.log 2 n/4) ≤ fourth n := by
    apply le_fourth
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self _ (by have := Flip.size hn; omega))
  refine ⟨by unfold width; omega,width_le hn,?_,fourth_le _,?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (scale_width h) 2)).trans
      ((exponential (by omega)).trans low)
  have pos : 0 < fourth n := (by positivity : 0 < 2^(Nat.log 2 n/4)).trans_le low
  exact (fourth_lt n).le.trans (Nat.pow_le_pow_left (by omega) _)

end
end BD.Fair
