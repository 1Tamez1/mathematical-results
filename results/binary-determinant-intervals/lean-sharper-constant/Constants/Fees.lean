import Constants.Core

/-! Computing the signed bank cost with integers only, with a separate
log upper bound for analytic comparisons. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

lemma fib_power (n : ℕ) : (1.618:ℝ)^n ≤ Nat.fib (n+2) := by
  have p (k : ℕ) (u : (1.618:ℝ)^k ≤ Nat.fib (k+2))
      (v : (1.618:ℝ)^(k+1) ≤ Nat.fib (k+1+2)) :
      (1.618:ℝ)^(k+2) ≤ Nat.fib (k+2+2) := by
    rw [Nat.fib_add_two,Nat.cast_add,pow_add]
    apply (mul_le_mul_of_nonneg_left (show (1.618:ℝ)^2 ≤ 1+1.618 by norm_num)
      (by positivity : 0 ≤ (1.618:ℝ)^k)).trans
    rw [mul_add,mul_one,← pow_succ]
    exact add_le_add u v
  have both (k : ℕ) : (1.618:ℝ)^k ≤ Nat.fib (k+2) ∧
      (1.618:ℝ)^(k+1) ≤ Nat.fib (k+1+2) := by
    induction k with
    | zero => norm_num [show Nat.fib 3 = 2 by decide]
    | succ k ih => exact ⟨ih.2,p k ih.1 ih.2⟩
  exact (both n).1

lemma log_ratio_fib : 1 ≤ 2.08*log (1.618:ℝ) := by
  have l := log_from_pow (a:=(1.618:ℝ)^13) (by norm_num) 9
  rw [log_pow] at l
  norm_num at l
  linarith [log_two_gt_d9]

lemma fib_suffices (H : ℕ) : H ≤ Nat.fib (added 2.08 H+2) := by
  by_cases z : H = 0
  · rw [z];omega
  rw [←Nat.cast_le (α:=ℝ)]
  apply le_trans _ (fib_power _)
  have p : 0 < (H:ℝ) := by positivity
  apply (log_le_log_iff p (by positivity)).mp
  rw [log_pow]
  have u : 2.08*log (H:ℝ) ≤ added 2.08 H := Nat.le_ceil _
  have s := mul_le_mul_of_nonneg_left log_ratio_fib (Nat.cast_nonneg (α:=ℝ) (added 2.08 H))
  linarith only [s,u]

theorem fib_size_exists (H : ℕ) : ∃ k, H ≤ Nat.fib k := ⟨_,fib_suffices H⟩

def fee (H : ℕ) := Nat.find (fib_size_exists H) + 1

lemma fee_bank (H : ℕ) : Codec H (fee H) := fib_codec (Nat.find_spec (fib_size_exists H))

lemma fee_le {H k : ℕ} (u : H ≤ Nat.fib k) : fee H ≤ k+1 :=
  Nat.succ_le_succ (Nat.find_min' _ u)

lemma fee_le_log (H : ℕ) : fee H ≤ added 2.08 H + 3 := fee_le (fib_suffices _)

lemma fee_bound {H : ℕ} (h : 0 < H) : (fee H:ℝ) ≤ 2.08*log (H:ℝ)+4 := by
  have gt := Nat.ceil_lt_add_one
    (show (0:ℝ) ≤ 2.08*log (H:ℝ) from mul_nonneg (by norm_num)
      (log_nonneg (by exact_mod_cast h)))
  have le : (fee H:ℝ) ≤ added 2.08 H+3 := by exact_mod_cast fee_le_log H
  unfold added at le
  linarith

def lastBox (m : ℕ) := 8*(principal m+2)
def rectSize (m : ℕ) := principal m + 24 + fee (lastBox m)
def gentle (m : ℕ) := (rectSize m+2)/2
def centeredSize (m : ℕ) := rectSize m + 1 + 2*fee (gentle m)

/-- Completely integer postprocessing of the perturbation bound. -/
theorem first_transfer (hm : 8192 ≤ m) (ret : Retains n m) :
    Covers n (centeredSize m) :=
  finite_at hm ret (le_refl (lastBox m)) (fee_bank _) (centered
    (show rectSize m+1 ≤ 2*gentle m by unfold gentle;omega)) (fee_bank _)

theorem effective (hn : 8066 ≤ n) : Covers n (centeredSize (n+126)) :=
  first_transfer (by omega) (retain126 hn)

end
end BD.Optim
