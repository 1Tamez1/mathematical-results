import Proof.Interval

/-! A same-order bound, including orders at which subtraction of the
advertised padding would leave fewer than two rows. -/
namespace BD
open Real Matrix Presentation.DetRange Filter
open scoped Classical
noncomputable section

variable {n m k : ℕ}

lemma M_tiny (h : m < 2) : M m ≤ 1 := by
  obtain ⟨A,b,u⟩ := maximizer m
  rw [← u]
  apply (det_box A (B:=1) (fun i j => by simpa using digit_bound (b i j) 0)).trans
  rw [Fintype.card_fin,one_pow,mul_one]
  rcases Nat.eq_zero_or_pos m with e|e
  · rw [e]; decide
  rw [show m = 1 by omega]; decide

lemma M_expand (h : m ≤ n) (top : n ≤ k) : M n ≤ k^(n-m) * M m := by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    apply (M_succ n).trans
    rw [show n+1-m = n-m+1 by omega,pow_succ',mul_assoc]
    exact Nat.mul_le_mul top (ih (by omega))

theorem product_of_transfer {c : ℝ} (pos : 0 < c)
    (bound : ∀ {m : ℕ}, 2 ≤ m → M m ≤ bStar (m+added c m))
    (h : 2 ≤ n) :
    M n ≤ n^(added c n) * bStar n := by
  let r := added c n
  let m := n-r
  have hn : m ≤ n := Nat.sub_le _ _
  apply (M_expand hn (le_refl n)).trans
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by unfold m r; omega))
  by_cases hm : m < 2
  · exact (M_tiny hm).trans (one_le_bStar h)
  have lh : log m ≤ log n := log_le_log (by exact_mod_cast (show 0 < m by omega))
    (by exact_mod_cast hn)
  have u : added c m ≤ r :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left lh pos.le)
  exact (bound (m:=m) (by omega)).trans (bStar_mono (by unfold m at *; omega))

theorem same_order_product (h : 2 ≤ n) :
    M n ≤ n^(added transferConstant n) * bStar n :=
  product_of_transfer transfer_pos (fun {_} => interval_endpoint) h

lemma star_pos (h : 2 ≤ n) : (0:ℝ) < bStar n := by exact_mod_cast one_le_bStar h
lemma M_pos (n : ℕ) : (0:ℝ) < M n := by exact_mod_cast one_le_M n
lemma b_pos (h : 2 ≤ n) : (0:ℝ) < b n :=
  lt_of_lt_of_le (star_pos h) (by exact_mod_cast bStar_le_b n)

lemma added_bound {c : ℝ} (pos : 0 < c) (h : 2 ≤ n) :
    (added c n : ℝ) ≤ (c+2) * log n := by
  have l := log_lower h
  have t := Nat.ceil_lt_add_one
    (mul_nonneg pos.le (show 0 ≤ log (n:ℝ) by linarith))
  unfold added
  linarith

lemma added_le (h : 2 ≤ n) :
    (added transferConstant n : ℝ) ≤ (transferConstant+2) * log n :=
  added_bound transfer_pos h

def gapConstant := transferConstant+2

theorem logarithms_of_transfer {c : ℝ} (pos : 0 < c)
    (bound : ∀ {m : ℕ}, 2 ≤ m → M m ≤ bStar (m+added c m))
    (h : 2 ≤ n) :
    0 ≤ log (M n) - log (b n) ∧
    log (M n) - log (b n) ≤ log (M n) - log (bStar n) ∧
    log (M n) - log (bStar n) ≤ (c+2) * log (n:ℝ)^2 := by
  have lo := star_pos h
  have hi := M_pos n
  refine ⟨sub_nonneg.mpr (log_le_log (b_pos h) (by exact_mod_cast b_le_M _)),
    sub_le_sub_left (log_le_log lo (by exact_mod_cast bStar_le_b _)) _,?_⟩
  have z : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e : (M n:ℝ) ≤ (n:ℝ)^(added c n) * bStar n := by
    exact_mod_cast product_of_transfer pos (fun {_} => bound) h
  have g := log_le_log hi e
  rw [log_mul (by positivity) lo.ne',log_pow] at g
  have u := mul_le_mul_of_nonneg_right (added_bound pos h)
    (log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)))
  linarith

/-- Both gaps at the same order, with an explicit constant and threshold 2. -/
theorem log_gaps (h : 2 ≤ n) :
    0 ≤ log (M n) - log (b n) ∧
    log (M n) - log (b n) ≤ log (M n) - log (bStar n) ∧
    log (M n) - log (bStar n) ≤ gapConstant * log (n:ℝ)^2 :=
  logarithms_of_transfer transfer_pos (fun {_} => interval_endpoint) h

theorem gap_asymptotic :
    (fun n : ℕ => log (M n) - log (bStar n)) =O[atTop] (fun n : ℕ => log (n:ℝ)^2) ∧
    (fun n : ℕ => log (M n) - log (b n)) =O[atTop] (fun n : ℕ => log (n:ℝ)^2) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound gapConstant
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨x,y,z⟩ := log_gaps hn
    simp only [Real.norm_eq_abs,abs_of_nonneg (x.trans y),abs_of_nonneg (sq_nonneg (log (n:ℝ)))]
    exact z
  apply Asymptotics.IsBigO.of_bound gapConstant
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨x,y,z⟩ := log_gaps hn
  simp only [Real.norm_eq_abs,abs_of_nonneg x,abs_of_nonneg (sq_nonneg (log (n:ℝ)))]
  exact y.trans z

end
end BD
