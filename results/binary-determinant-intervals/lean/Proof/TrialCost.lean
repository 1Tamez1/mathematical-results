import Proof.TrialAccept
import Proof.Retry
import Proof.Allocation
import Proof.Signed

/-! An integral schedule and an explicit polynomial bound on the
expected number of independent trials, given a maximizing matrix. -/
namespace BD.Trial
open Finset Matrix Real Filter Presentation.DetRange
open scoped Classical
noncomputable section

def ticks (n : ℕ) := 1000000 * digitsNeeded n
def attempts (n : ℕ) := (n:ℝ)^1000000000

variable {n t : ℕ}

lemma ticks_le (h : 2 ≤ n) : (ticks n:ℝ) ≤ 4000000 * log n := by
  rw [ticks,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [digits_bound h]

lemma schedule (h : 10^15 ≤ n) : Scale n (ticks n) := by
  have hn : 2 ≤ n := by omega
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · unfold ticks digitsNeeded; omega
  · rw [←Nat.cast_le (α:=ℝ)]
    push_cast
    linarith [ticks_le hn,log_at_scale h,log_lower hn]
  rw [← log_le_iff_le_exp p]
  have low := log_le_log p (by exact_mod_cast (digits_gt n).le : (n:ℝ) ≤ (2:ℝ)^digitsNeeded n)
  rw [log_pow] at low
  rw [ticks,Nat.cast_mul,Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    (Nat.cast_nonneg (α:=ℝ) (digitsNeeded n))]

lemma trial_floor (p : 0 < t) :
    exp (-230*t) ≤ exp (-2*t)/2 * rate^(48*t+8) := by
  have u : exp (-1) ≤ (1:ℝ)/2 := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) two_exp
  have w : exp (-4) ≤ rate := by
    have e := pow_le_pow_left₀ (exp_pos _).le u 4
    rw [←exp_nat_mul] at e
    norm_num [rate] at e ⊢
    exact e
  have ht : (1:ℝ) ≤ t := by exact_mod_cast p
  have x : exp (-230*t) ≤ exp (-2*t) * exp (-1) * exp (-4)^(48*t+8) := by
    rw [←exp_nat_mul,←exp_add,←exp_add,exp_le_exp]
    push_cast
    linarith
  apply x.trans
  rw [div_eq_mul_one_div]
  exact mul_le_mul (mul_le_mul_of_nonneg_left u (exp_pos _).le)
    (pow_le_pow_left₀ (exp_pos _).le w _) (by positivity) (by positivity)

lemma polynomial (h : 2 ≤ n) : 1/attempts n ≤ exp (-230*ticks n) := by
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have f : attempts n = exp (((1000000000:ℕ):ℝ)*log n) := by
    rw [exp_nat_mul,exp_log pos]
    rfl
  rw [f,one_div,←exp_neg,exp_le_exp]
  push_cast
  linarith [ticks_le h,log_lower h]

lemma tick_room (h : 2 ≤ n) : 9300*ticks n + 1 ≤ ⌈40000000000 * log (n:ℝ)⌉₊ := by
  rw [←Nat.cast_le (α:=ℝ)]
  apply le_trans _ (Nat.le_ceil _)
  push_cast
  linarith [ticks_le h,log_lower h]

theorem signed {R : Report} {A : Square n} (h : 10^15 ≤ n) (ok : Accept A (ticks n) R)
    {D : ℤ} (u : |D| ≤ |A.det|) : Entry (n + ⌈40000000000 * log (n:ℝ)⌉₊) D := by
  have dn : D.natAbs ≤ A.det.natAbs := by
    rw [←Int.ofNat_le,Int.natCast_natAbs,Int.natCast_natAbs]; exact u
  have v := realized_iff.mp (sound (schedule h) ok dn)
  have room := tick_room (n:=n) (by omega)
  by_cases p : 0 ≤ D
  · rw [Int.natCast_natAbs,abs_of_nonneg p] at v
    exact v.pad (by omega)
  rw [Int.natCast_natAbs,abs_of_neg (by omega : D < 0)] at v
  simpa only [neg_neg] using v.negSucc.pad (m:=n + ⌈40000000000 * log (n:ℝ)⌉₊) (by omega)

variable [NeZero n] {A : Square n}

theorem count (E : Policy) (h : 10^15 ≤ n) (b : Binary A) (e : A.det.natAbs = M n) :
    let μ := run E b (ticks n)
    let ok := Accept A (ticks n)
    1/(n:ℝ)^1000000000 ≤ μ.prob ok ∧
    (∀ m, μ.misses ok m = (1-μ.prob ok)^m) ∧
    Tendsto (μ.misses ok) atTop (nhds 0) ∧
    (∑' m, μ.misses ok m) ≤ (n:ℝ)^1000000000 := by
  let μ := run E b (ticks n)
  let ok := Accept A (ticks n)
  have s := schedule h
  have p : 0 < attempts n := by unfold attempts; positivity
  have q : 1/attempts n ≤ μ.prob ok :=
    (polynomial (by omega)).trans ((trial_floor (by have := s.tall; omega)).trans
      (run_bound E s b e))
  exact ⟨q,μ.misses_eq ok,μ.no_stall ok ((one_div_pos.mpr p).trans_le q),
    μ.expected_bound ok p q⟩

/-- A concrete trial. The input absolute determinant stands in for
the maximum in all the acceptance tests. -/
theorem sampled (h : 10^15 ≤ n) (b : Binary A) (e : A.det.natAbs = M n) :
    let μ := run schur b (ticks n)
    let ok := Accept A (ticks n)
    (∀ R, ok R → ∀ D : ℤ, |D| ≤ (M n:ℤ) → Entry (n + ⌈40000000000 * log (n:ℝ)⌉₊) D) ∧
    1/(n:ℝ)^1000000000 ≤ μ.prob ok ∧
    (∀ m, μ.misses ok m = (1-μ.prob ok)^m) ∧
    Tendsto (μ.misses ok) atTop (nhds 0) ∧
    (∑' m, μ.misses ok m) ≤ (n:ℝ)^1000000000 := by
  refine ⟨?_,count schur h b e⟩
  intro R ok D le
  apply signed h ok
  rwa [←e,Int.natCast_natAbs] at le

end
end BD.Trial
