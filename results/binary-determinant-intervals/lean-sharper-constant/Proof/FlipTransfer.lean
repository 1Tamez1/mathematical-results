import Proof.FlipConclusion
import Proof.Interval

/-! A second complete path to Theorem A. This one starts
with independent entry flips at the rate stated in the paper.
The weighted extension replaces its Fourier argument. -/
namespace BD.Flip
open Real Matrix Presentation.DetRange
open scoped Classical
noncomputable section

def budget (n : ℕ) := 1000000000 + ⌈clock n⌉₊
variable {n d : ℕ}

lemma log_bound (h : cutoff ≤ n) : 20000000000000 * log n ≤ (n:ℝ) := by
  have b : log (10:ℝ) ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have t := pow_to_exp (show 0 ≤ (1/2:ℝ)+1 by norm_num) (add_one_le_exp (1/2)) 6
    norm_num at t
    linarith
  have l : (10:ℝ)^15 ≤ n := by exact_mod_cast h
  have p := real_pos h
  have u := log_le_sub_one_of_pos (div_pos p (by positivity : 0 < (10:ℝ)^15))
  rw [log_div p.ne' (by norm_num),log_pow] at u
  push_cast at u
  linarith

lemma budget_ge (n : ℕ) : 1000000000 + clock n ≤ (budget n:ℝ) := by
  unfold budget; push_cast; linarith [Nat.le_ceil (clock n)]

lemma budget_upper (h : cutoff ≤ n) : (budget n : ℝ) ≤ 2000000000 * log n := by
  have u := Nat.ceil_lt_add_one (clock_pos h).le
  unfold budget
  push_cast
  unfold clock at *
  linarith [log4 h]

lemma valid (h : cutoff ≤ n) : Scale n (budget n) := by
  constructor
  · unfold budget; omega
  · rw [← Nat.cast_le (α:=ℝ)]
    push_cast
    linarith [budget_upper h,log_bound h]
  rw [← log_le_iff_le_exp (real_pos h)]
  have g := budget_ge n
  unfold clock at g
  linarith [log4 h]

lemma enough (h : cutoff ≤ n) : K n + C ≤ 4 * budget n := by
  have u := Nat.ceil_lt_add_one (show 0 ≤ 128*log (n:ℝ) by linarith [log4 h])
  have g := budget_ge n
  unfold clock at g
  rw [← Nat.cast_le (α:=ℝ),K,C]
  push_cast
  linarith [log4 h]

lemma amplify (n : ℕ) : 2 * exp (3*clock n) ≤ (2:ℝ)^(6*budget n) := by
  apply le_trans _ (exp_le_two _)
  apply le_trans (mul_le_mul_of_nonneg_right two_exp (exp_pos _).le)
  rw [←exp_add,exp_le_exp]
  push_cast; linarith [budget_ge n]

lemma transfer (h : cutoff ≤ n) (hd : d ≤ M n) : Realized (n+10000*budget n) d := by
  haveI : NeZero n := ⟨by have := size h; omega⟩
  obtain ⟨B,bb,nB,_,defB,keep⟩ := nine h
  have def4 : deficiency B (4*budget n) := fun p => (defB p).trans (enough h)
  obtain ⟨Y,fy,dy,G,sz,bG,nG,loss,df⟩ := reduce_deficiency (valid h) bb nB def4 (Fintype.card_fin _)
  apply finish_transfer (valid h) sz bG nG df
  have v : (d:ℤ) ≤ 2^(6*budget n) * |B.det| := by
    have q : (d:ℝ) ≤ (M n:ℝ) := by exact_mod_cast hd
    rw [neg_mul,exp_neg] at keep
    have p : 0 < exp (3*clock n) := exp_pos _
    have lb : (M n:ℝ) ≤ 2 * exp (3*clock n) * (B.det:ℝ) := by
      field_simp at keep
      nlinarith
    have up := q.trans (lb.trans (mul_le_mul (amplify n) (le_abs_self (B.det:ℝ))
      (by have := one_le_M n; by_contra! neg; nlinarith [Nat.cast_nonneg (α:=ℝ) (M n)])
      (by positivity)))
    exact_mod_cast up
  apply v.trans
  apply le_trans (mul_le_mul_of_nonneg_left loss (by positivity))
  rw [←mul_assoc,←pow_add,show 6*budget n + 24*budget n = 30*budget n by omega]

theorem all_orders (h : 2 ≤ n) (hd : d ≤ M n) :
    Realized (n + added transferConstant n) d := by
  rcases le_total cutoff n with hlarge|hsmall
  · apply (transfer hlarge hd).pad
    apply Nat.add_le_add_left
    rw [←Nat.cast_le (α:=ℝ),added]
    push_cast
    apply le_trans _ (Nat.le_ceil _)
    unfold transferConstant
    linarith [budget_upper hlarge,log4 hlarge]
  have base := transfer (n:=cutoff) le_rfl (hd.trans (M_mono hsmall))
  have floor : 2*cutoff ≤ added transferConstant n := by
    rw [←Nat.cast_le (α:=ℝ),added]
    apply le_trans _ (Nat.le_ceil _)
    norm_num [cutoff,transferConstant]
    linarith [log_lower h]
  apply base.pad
  have := (valid (n:=cutoff) le_rfl).large
  omega

theorem interval_theorem :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ D : ℤ, 0 ≤ D → D ≤ (M n:ℤ) →
      ∃ (U : Square (n+⌈c * log (n:ℝ)⌉₊)) (s j : Fin (n+⌈c * log (n:ℝ)⌉₊)),
        Binary U ∧ U.det = 1 ∧ U⁻¹ j s = D ∧ Binary (U.updateRow s (pick j)) ∧
        (U.updateRow s (pick j)).det = D := by
  refine ⟨transferConstant,transfer_pos,?_⟩
  intro n hn D lo hi
  have e : (D.toNat:ℤ) = D := Int.toNat_of_nonneg lo
  exact e ▸ realized_iff.mp (all_orders hn (d:=D.toNat) (by omega))

end
end BD.Flip
