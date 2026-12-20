import Channel.FoldBudget
import Channel.Minimum

/-! The two-sided theorem with extra channels k = r+h.
The same alphabet works at every input and the lower bounds use one prior. -/
namespace Channel
open Presentation.Mesh MeasureTheory
noncomputable section

variable {r h k M b Q : ℕ} {a L δ ε N p : ℝ}

namespace Fold

def waveLoss (r h : ℕ) : ℝ := 2^(r+h) * 10^r * ampLoss r h
def coarseLoss (r h : ℕ) : ℝ := 3^r * cost r^(r+h)

lemma Paid.count_bound (g : Paid r h b Q a L δ) (u : 0 < ε) (v : ε ≤ 1) :
    (count r h (levels ε) δ a:ℝ) ≤ waveLoss r h * allPrice r (r+h) (1/ε) L δ := by
  let N := 1/ε
  let X := N*δ/a
  let T := allPrice r (r+h) N L δ
  have n : 0 < N := by unfold N; positivity
  have d := g.noise
  have t := g.positive
  have m : (period (levels ε) (δ/a):ℝ) ≤ 8*X+2 := by
    have e : (levels ε:ℝ) ≤ 2*N := (level_control u v).2.2.1
    have z := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ δ/a)
    have f := period_upper (levels ε) (show 0 ≤ δ/a by positivity)
    unfold X
    rw [mul_div_assoc]
    linarith
  have y : (period (levels ε) (δ/a):ℝ)^r ≤ 10^r * (ampLoss r h * T) := by
    rcases le_total X 1 with q|q
    · exact (pow_le_pow_left₀ (by positivity) (show (period (levels ε) (δ/a):ℝ) ≤ 10 by linarith) r).trans
        (le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le (amp_one r h) (all_one _ _ _ _ _)))
    have e : (period (levels ε) (δ/a):ℝ) ≤ 10*X := by linarith
    refine (pow_le_pow_left₀ (by positivity) e r).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (g.price n) (by positivity)
  rw [count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,waveLoss,
    mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left y (by positivity)

lemma coarse_bound (r h : ℕ) (u : 0 < N) (t : 1 ≤ cost r * δ) (L : ℝ) :
    3^r * N^r ≤ coarseLoss r h * allPrice r (r+h) N L δ := by
  have c := cost_pos r
  calc
    _ ≤ 3^r*N^r*(cost r*δ)^(r+h) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ t)
    _ = coarseLoss r h * volumePrice r (r+h) N δ := by
      rw [coarseLoss,volumePrice,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (all_volume _ _ _ _ _) (by unfold coarseLoss; positivity)

end Fold

def expansionLoss (r h : ℕ) :=
  max (max (boxLoss r (r+h)) (boxLoss r r)) (max (Fold.waveLoss r h) (Fold.coarseLoss r h))

lemma expansion_one (r h : ℕ) : 1 ≤ expansionLoss r h :=
  ((boxLoss_one _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

lemma expansion_lower {C : RealCode r (r+h) M L} (t : RangeOK L ε δ) (e : p ≤ 1/2)
    (g : C.Reliable (meshN (r+h) L ε δ) ε δ p) :
    allPrice r (r+h) (1/ε) L δ ≤ expansionLoss r h * M := by
  have a : floorPrice r (r+h) (1/ε) δ ≤ expansionLoss r h * M :=
    (lower_floor C t e g).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  have b : speedPrice r (1/ε) L δ ≤ expansionLoss r h * M :=
    (lower_speed C t e g).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  rw [allPrice,Nat.sub_eq_zero_of_le (Nat.le_add_right r h),pow_zero]
  exact max_le (max_le a ((le_max_left _ _).trans a)) b

theorem expansion_upper (r h : ℕ) (t : RangeOK L ε δ) (v : ε ≤ 1) :
    ∃ M, AllPoints r (r+h) L ε δ M ∧
      (M:ℝ) ≤ expansionLoss r h * allPrice r (r+h) (1/ε) L δ := by
  have f := zero_le_one.trans (Fold.all_one r (r+h) (1/ε) L δ)
  rcases Nat.eq_zero_or_pos r with z|z
  · subst r
    refine ⟨1,no_input _ _ _ t.slope,?_⟩
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (expansion_one _ _) (Fold.all_one _ _ _ _ _)
  have u := t.tolerance
  rcases le_total (Fold.cost r * δ) 1 with q|q
  · obtain ⟨b,Q,a,g⟩ := Fold.pay z h t.positive t.slope q
    obtain ⟨l,y,_⟩ := levels_bounds u v
    exact ⟨_,g.toPlan.all l y,(g.count_bound u v).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) f)⟩
  obtain ⟨A,c,b⟩ := digital_only r (r+h) δ t.slope u v
  exact ⟨A,c,((b.trans (Fold.coarse_bound r h (by positivity) q L)).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) f))⟩

theorem expansion (r h : ℕ) (t : RangeOK L ε δ) (v : ε ≤ 1)
    (a : 0 ≤ p) (e : p ≤ 1/2) :
    Order (Worst r (r+h) L ε δ p) (allPrice r (r+h) (1/ε) L δ) (expansionLoss r h) ∧
    Order (AllPoints r (r+h) L ε δ) (allPrice r (r+h) (1/ε) L δ) (expansionLoss r h) ∧
    Order (fun M => ∃ C : RealCode r (r+h) M L, Pass C (uniform r) ε δ p)
      (allPrice r (r+h) (1/ε) L δ) (expansionLoss r h) := by
  obtain ⟨A,c,b⟩ := expansion_upper r h t v
  have w (M) (g : Worst r (r+h) L ε δ p M) :
      allPrice r (r+h) (1/ε) L δ ≤ expansionLoss r h * M := by
    obtain ⟨_,q⟩ := g.reliable (meshN (r+h) L ε δ)
    exact expansion_lower t e q
  refine ⟨⟨w,A,c.worst a,b⟩,⟨fun M q => w M (q.worst a),A,c,b⟩,
    ?_,A,c.worst a _ (uniform_prior r),b⟩
  rintro M ⟨_,g⟩
  obtain ⟨_,q⟩ := g.uniform_reliable (meshN (r+h) L ε δ)
  exact expansion_lower t e q

end
end Channel
