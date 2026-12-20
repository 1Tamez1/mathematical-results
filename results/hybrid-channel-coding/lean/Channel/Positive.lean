import Channel.Fund
import Channel.Lower

/-! The two-sided theorem, positive noise and k ≤ r. All constants are
functions of k and m = r-k only. The upper bound includes a pointwise
seed guarantee. The lower bound already holds for the uniform law. -/
namespace Channel
open Presentation.Mesh MeasureTheory
noncomputable section

variable {k m M : ℕ} {L δ ε p : ℝ}

def flatLoss (k m : ℕ) : ℝ := 10^k * 3^m
def loss (k m : ℕ) : ℝ :=
  max (lowerLoss k m) (max (flatLoss k m) (comparison k m * (allowanceFactor k m + 1)))

lemma flatLoss_one (k m : ℕ) : 1 ≤ flatLoss k m :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))

lemma loss_flat (k m : ℕ) : flatLoss k m ≤ loss k m :=
  (le_max_left _ _).trans (le_max_right _ _)
lemma loss_one (k m : ℕ) : 1 ≤ loss k m := (flatLoss_one k m).trans (loss_flat k m)
lemma loss_upper (k m : ℕ) :
    comparison k m * (allowanceFactor k m + 1) ≤ loss k m :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma projection_high (k m : ℕ) (u : 0 < ε) (v : ε ≤ 1) (d : ε ≤ δ) :
    (flatCount (levels ε) k m δ:ℝ) ≤ flatLoss k m * volumePrice (k+m) k (1/ε) δ := by
  obtain ⟨_,_,a,b⟩ := level_control u v
  have w := u.trans_le d
  have q : 1 ≤ 1/ε * δ := by rw [one_div,le_inv_mul_iff₀ u,mul_one]; exact d
  have t : (period (levels ε) δ:ℝ) ≤ 10*(1/ε*δ) := by
    linarith [period_upper (levels ε) w.le,mul_le_mul_of_nonneg_right a w.le]
  rw [flatCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_succ,volume_factor,flatLoss]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) t k)
    (pow_le_pow_left₀ (by positivity) b m) (by positivity) (by positivity)).trans_eq ?_
  simp only [mul_pow]
  ring

theorem upper (k m : ℕ) (h : RangeOK L ε δ) (v : ε ≤ 1) (a : 0 ≤ p) (e : p ≤ 1) :
    Bought (k+m) k L ε δ p (loss k m) (price k m (1/ε) L δ p) := by
  obtain ⟨z,y,q⟩ := levels_bounds h.tolerance v
  have u := price_one k m (1/ε) L δ p
  rcases le_total ε δ with d|d
  · refine ⟨_,1,(projected k m h.positive y z h.slope).shared a,
      by simpa using e.trans (loss_one k m),?_⟩
    exact (projection_high k m h.tolerance v d).trans (mul_le_mul (loss_flat k m)
      (price_volume _ _ _ _ _ _) (by unfold volumePrice; have := h.positive
                                     have := h.tolerance; positivity) (zero_le_one.trans (loss_one k m)))
  have b := fixed_comparison k m
  obtain ⟨t,c,_⟩ := purse_bounds k m u
  obtain ⟨A,P,f,sp,w⟩ := funded_shared b h a e z y q d t (price_funded k m h v a)
  have l := zero_le_one.trans b.one
  have r : 1 ≤ allowanceFactor k m + 1 := by
    have := credit_pos k m
    unfold allowanceFactor
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨A,P,f,sp.trans ((le_mul_of_one_le_right l r).trans (loss_upper k m)),?_⟩
  refine (w.trans (mul_le_mul_of_nonneg_left c l)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (loss_upper _ _) (zero_le_one.trans u)

theorem positive (k m : ℕ) (h : RangeOK L ε δ) (v : ε ≤ 1)
    (a : 0 ≤ p) (e : p ≤ 1/2) :
    Order (Worst (k+m) k L ε δ p) (price k m (1/ε) L δ p) (loss k m) := by
  obtain ⟨A,P,f,_,b⟩ := upper k m h v a (by linarith : p ≤ 1)
  exact ⟨fun _ c => (worst_lower h v e c).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity)), A,f.worst,b⟩

theorem positive_all (k m : ℕ) (h : RangeOK L ε δ) (v : ε ≤ 1) :
    Order (AllPoints (k+m) k L ε δ) (allPrice (k+m) k (1/ε) L δ) (loss k m) := by
  rw [← price_perfect k m (by have := h.tolerance; positivity) h.positive.le h.noise h.slope]
  obtain ⟨A,P,f,_,b⟩ := upper k m h v le_rfl zero_le_one
  exact ⟨fun _ c => (positive k m h v le_rfl (by norm_num)).1 _ (c.worst le_rfl),
    A,f.all_of_small (by simp),b⟩

theorem positive_shared (k m : ℕ) (h : RangeOK L ε δ) (v : ε ≤ 1)
    (a : 0 ≤ p) (e : p ≤ 1/2) :
    Order (fun M => ∃ P, Shared (k+m) k L ε δ p M P ∧ p*P ≤ loss k m)
      (price k m (1/ε) L δ p) (loss k m) := by
  obtain ⟨A,P,f,s,b⟩ := upper k m h v a (by linarith : p ≤ 1)
  refine ⟨?_,A,⟨P,f,s⟩,b⟩
  rintro M ⟨_,g,_⟩
  exact (positive k m h v a e).1 M g.worst

theorem positive_uniform (k m : ℕ) (h : RangeOK L ε δ) (v : ε ≤ 1)
    (a : 0 ≤ p) (e : p ≤ 1/2) :
    Order (fun M => ∃ C : RealCode (k+m) k M L, Pass C (uniform (k+m)) ε δ p)
      (price k m (1/ε) L δ p) (loss k m) := by
  obtain ⟨A,f,b⟩ := (positive k m h v a e).2
  refine ⟨?_,A,f _ (uniform_prior _),b⟩
  rintro M ⟨_,g⟩
  exact (uniform_lower h v e g).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity))

end
end Channel
