import Constants.DriveReduce
import Constants.LiftCap

/-! No grant is needed. A fixed amount of the last amplitude suffices at the
lower end, and from 420000 the perturbation pays for itself. -/
namespace BD.Optim.Drive
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
open Lift (times)
open Flex Discrepancy
variable {lo hi u b t L R U V K S δ : ℕ}

theorem credit (hn : 65536 ≤ n) (bu : 16*b^2 ≤ n) (sz : 20+t ≤ times n)
    (test : 2^44 ≤ b^t*u) : Budget n u := by
  have f : (b:ℝ) ≤ factor n := by
    have le : 4*(b:ℝ) ≤ √(n:ℝ) := le_sqrt_of_sq_le (by
      rw [mul_pow];exact_mod_cast bu)
    unfold factor;linarith
  have q : factor n ^ 20 = (0.25:ℝ)^20 * (n:ℝ)^10 := by
    unfold factor;rw [mul_pow,show (20:ℕ)=2*10 by decide,pow_mul (√(n:ℝ)),sq_sqrt (by positivity)]
  have fac : 1 ≤ factor n := by linarith [factor_bound hn]
  have v := pow_le_pow_right₀ fac sz
  rw [pow_add,q] at v
  have value : (2:ℝ)^44 ≤ (b:ℝ)^t*u := by exact_mod_cast test
  unfold Budget
  apply le_trans _ (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg _))
  rw [mul_assoc]
  have bound := value.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) f t)
    (Nat.cast_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left bound (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 10)]

lemma credit14 (hn : 65536 ≤ n) (h : 16384 ≤ u) : Budget n u := by
  have z : 25 ≤ times n := Lift.forecast Lift.grant6 hn
  exact credit hn (b:=64) (t:=5) (by omega) z (by norm_num;omega)

lemma credit0 (hn : 420000 ≤ n) : Budget n 1 :=
  credit (by omega) (b:=162) (t:=6) (by omega)
    (Lift.forecast Lift.grant4 (by omega)) (by decide)

theorem upper_band (a : 65536 ≤ n) (h : n ≤ hi) (l : 6 ≤ d)
    (test : (4.58:ℝ)^2*high8 hi j ≤ (d:ℝ)^2)
    (pay : Budget n (S*(2*U)))
    (h1 : Tight (hi+(d+28)) U) (bank : 1 ≤ U) (cb : Codec U L)
    (h2 : Close (hi+(d+28)+1+L) K S V δ) (rb : Codec V R) :
    Covers n (n + (d+28+1+L+δ+2*R)) := by
  have df := Lift.deficit_small a h l test
  have small : principal n ≤ n+(d+28) := by unfold principal;omega
  obtain ⟨Y,fy,dy,B,hb,sz,det⟩ := lifted a pay
  push_cast at det
  exact clear_tight (by omega) h hb.binary hb.nz hb.defic (sz.trans small) det
    h1 bank cb h2 rb

def frameSize (n : ℕ) := principal n + 1 + least (liftHeight (principal n))
def order (n : ℕ) := frameSize n + 2 + 2*least (pairHeight (frameSize n))

theorem effective (h : 420000 ≤ n) : Covers n (order n) := by
  obtain ⟨X,f,d,A,a,sz,det⟩ := lifted (by omega) (credit0 h)
  have p : 0 < principal n := by unfold principal;omega
  norm_num at det
  have u := one_column sz a.binary a.nz a.defic det (Fast.small_cost p) (least_ok _)
  exact u.shared (Fast.pair_charge (by omega)) (least_ok _)

end
end BD.Optim.Drive
