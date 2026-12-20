import Channel.LoadSlots

/-! Explicit size bounds for the auxiliary message in both scale ranges. -/
namespace Channel.Skeleton
open Presentation.Mesh
open scoped Classical
noncomputable section

variable {n h k r m M : ℕ} {R : ℝ}

lemma base_count (pn : 0 < n) (m : ℕ) :
    ((n:ℝ)+1)^m ≤ 2^m * (n:ℝ)^m := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast pn
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

lemma fallback_bound (pn : 0 < n) (pR : 0 < R) (u : R ≤ n) (h k m : ℕ) :
    (flatCount n k m (1/R):ℝ) ≤ 6^k * 2^m * target n (k+m) h k R := by
  have d : 1 ≤ n / R := (one_le_div pR).mpr u
  have v : (period n (1/R):ℝ) ≤ 6*(n/R) := by
    refine (period_upper n (by positivity)).trans ?_
    rw [show 4*(1/R)*n = 4*(n/R) by ring]
    linarith
  rw [flatCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_succ]
  calc
    _ ≤ (6*(n/R))^k * (2^m * (n:ℝ)^m) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) v k) (base_count pn m)
        (by positivity) (by positivity)
    _ = 6^k * 2^m * ((n:ℝ)^(k+m)/R^k) := by rw [mul_pow,div_pow,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _))
        (by positivity)

def slotConst (k m h : ℕ) := overhead k m (k-h) (rounding k 1) * (2^m+1)

lemma gain_price (hk : h ≤ k) (m : ℕ) (n : ℕ) (R : ℝ) :
    (n:ℝ)^m / gain n R ^ (k-h) = (n:ℝ)^(k+m-h)/R^(k-h) := by
  rw [gain,div_pow,div_div_eq_mul_div,← pow_add,show m+(k-h) = k+m-h by omega]

lemma counted (pn : 0 < n) (pR : 0 < R) (hk : h ≤ k)
    (b : (M:ℝ) * gain n R ^ (k-h) ≤ overhead k m (k-h) (rounding k 1) *
        (((n:ℝ)+1)^m + gain n R ^ (k-h))) :
    (M:ℝ) ≤ slotConst k m h * target n (k+m) h k R := by
  have pg : 0 < gain n R := by unfold gain; positivity
  have cost : 0 ≤ overhead k m (k-h) (rounding k 1) := by
    unfold overhead rounding expense extras
    positivity
  refine ((le_div_iff₀ (pow_pos pg _)).mpr b).trans ?_
  rw [slotConst,mul_assoc,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ cost
  rw [add_div,div_self (by positivity),add_mul,one_mul]
  refine add_le_add ?_ ((le_max_left _ _).trans (le_max_left _ _))
  refine (div_le_div_of_nonneg_right (base_count pn m) (by positivity)).trans ?_
  rw [mul_div_assoc,gain_price hk]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

def auxConst (k m h : ℕ) := max (6^k * 2^m) (slotConst k m h)

lemma target_pos (n r h k : ℕ) (R : ℝ) : 0 < target n r h k R :=
  zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))

theorem safe_code (pn : 0 < n) (pR : 0 < R) (hk : h < k) (m : ℕ) :
    ∃ (M : ℕ) (C : RealCode (k+m) k M 1), Safe n h R C ∧
      (M:ℝ) ≤ auxConst k m h * target n (k+m) h k R := by
  rcases le_total R (n:ℝ) with a|a
  · exact ⟨_,_,flat_safe pn pR k m h,(fallback_bound pn pR a h k m).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (target_pos _ _ _ _ _).le)⟩
  have one : 1 ≤ gain n R := (one_le_div (by positivity : 0 < (n:ℝ))).mpr a
  obtain ⟨M,C,v,b⟩ := good_slots pn pR (by omega : 0 < k) one h m
  exact ⟨M,C,v,(counted pn pR hk.le b).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (target_pos _ _ _ _ _).le)⟩

end
end Channel.Skeleton

