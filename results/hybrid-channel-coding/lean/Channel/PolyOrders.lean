import Channel.PolyCost
import Channel.DirectRates

/-! A second complete proof for positive noise with at most as many
signals as source coordinates. It combines cubical overlap with a
polynomial packet. A common dimension constant works for the uniform
prior, the worst prior, all-point codes and the public seed estimate. -/
namespace Channel.Evaluation
open Presentation.Mesh MeasureTheory Finset
noncomputable section

variable {n k m j M : ℕ} {R L δ ε p T N : ℝ}

def charge (k m j : ℕ) := max (2 * ((k+m).choose j:ℝ))
  (cost k m j * (3^m*2^k+1))

def expense (k m : ℕ) :=
  max (lowerLoss k m) (max (flatLoss k m * 2^k) (∑ j ∈ range (k+1), charge k m j))

lemma expense_flat (k m : ℕ) : flatLoss k m * 2^k ≤ expense k m :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma expense_large (k m : ℕ) : flatLoss k m ≤ expense k m :=
  (le_mul_of_one_le_right (zero_le_one.trans (flatLoss_one k m))
    (one_le_pow₀ (by norm_num))).trans (expense_flat k m)

lemma expense_one (k m : ℕ) : 1 ≤ expense k m :=
  (flatLoss_one k m).trans (expense_large k m)

lemma expense_charge (m : ℕ) (u : j ≤ k) : charge k m j ≤ expense k m := by
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  apply single_le_sum (f:=charge k m) _ (mem_range.mpr (by omega))
  intro i _
  exact le_trans (by positivity) (le_max_left _ _)

lemma low_cost (u : 0 < ε) (v : ε ≤ 1) (w : 0 < δ) (a : δ ≤ ε)
    (b : (1/ε)^m ≤ 2^k*T) (c : 1 ≤ T) :
    (flatCount (levels ε) k m δ:ℝ) ≤ expense k m*T := by
  have t := (levels_bounds u v).2.2
  have z : (period (levels ε) δ:ℝ) ≤ 10 := by
    linarith [period_upper (levels ε) w.le,
      mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (levels ε))]
  rw [flatCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_succ]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) z k)
    (pow_le_pow_left₀ (by positivity) (level_control u v).2.2.2 m)
    (by positivity) (by positivity)).trans ?_
  rw [mul_pow 3]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity))
    (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_right (expense_flat k m) (zero_le_one.trans c) using 1
  unfold flatLoss
  ring

lemma stage_cost (v : j ≤ k) (t : 1 ≤ T) (y : 1 ≤ R) (b : (n:ℝ)+1 ≤ 3*N)
    (g : N^m ≤ 2^k*T*R^(k-j+1))
    (d : (M:ℝ)*R^(k-j+1) ≤ cost k m j*((n+1:ℝ)^m + R^(k-j+1))) :
    (M:ℝ) ≤ expense k m*T := by
  have z := zero_lt_one.trans_le y
  have x := zero_lt_one.trans_le t
  have h := pow_le_pow_left₀ (by positivity) b m
  rw [mul_pow] at h
  have f := h.trans (mul_le_mul_of_nonneg_left g (by positivity))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < R^(k-j+1))
  refine d.trans ?_
  calc
    _ ≤ cost k m j * (3^m*(2^k*T*R^(k-j+1)) + T*R^(k-j+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add f (le_mul_of_one_le_left (by positivity) t))
        (cost_nonneg _ _ _)
    _ = cost k m j * (3^m*2^k + 1) * T * R^(k-j+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (expense_charge m v)) x.le) (by positivity)

theorem upper (k m : ℕ) (h : RangeOK L ε δ) (v : ε ≤ 1) (a : 0 ≤ p) (e : p ≤ 1) :
    Bought (k+m) k L ε δ p (expense k m) (price k m (1/ε) L δ p) := by
  let N := 1/ε
  let T := price k m N L δ p
  have d := h.positive
  have z : 0 < N := by unfold N; have := h.tolerance; positivity
  have b := level_control h.tolerance v
  obtain ⟨l,u,_⟩ := levels_bounds h.tolerance v
  have t : 1 ≤ T := price_one _ _ _ _ _ _
  have flat (c : (flatCount (levels ε) k m δ:ℝ) ≤ expense k m * T) :
      Bought (k+m) k L ε δ p (expense k m) T :=
    ⟨_,1,(projected k m h.positive u l h.slope).shared a,by simpa using e.trans (expense_one k m),c⟩
  rcases le_total ε δ with w|w
  · exact flat ((projection_high k m h.tolerance v w).trans (mul_le_mul (expense_large k m)
      (price_volume _ _ _ _ _ _) (by unfold volumePrice; have := h.tolerance; positivity)
        (zero_le_one.trans (expense_one _ _))))
  have low (c : N^m ≤ 2^k*T) := flat (low_cost h.tolerance v d w c t)
  have c : best k m N L δ p ≤ T := le_max_right _ _
  rcases best_cases k m N L δ a with f|⟨j,i,o,y,f⟩
  · rw [f] at c
    exact low (c.trans (le_mul_of_one_le_left (zero_le_one.trans t) (one_le_pow₀ (by norm_num))))
  rw [f] at c
  let R := 1 / (2*(N*δ*exposure L p j))
  have x := exposure_pos L p j
  have g : 0 < R := by unfold R; positivity
  have q : N^m ≤ 2^k*T*R^(k-j+1) := (gain_identity k m i o z d L p).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (by positivity)) (by positivity))
  rcases le_total R 1 with r|r
  · exact low <| q.trans (mul_le_of_le_one_right
      (mul_nonneg (by positivity) (zero_le_one.trans t)) (pow_le_one₀ g.le r))
  have s := gain_constraints i z d (zero_lt_one.trans_le h.slope) y b.2.2.1 (rfl : R = _)
  obtain ⟨A,H,b'⟩ := construct m i o l u d h.slope y e r s.1 s.2
  refine ⟨A,_,H,?_,stage_cost o t r b.2.2.2 q b'⟩
  rw [mul_comm]
  exact (seed_upper y e (o.trans (Nat.le_add_right k m))).trans
    ((le_max_left _ _).trans (expense_charge m o))

theorem positive (k m : ℕ) (h : RangeOK L ε δ) (v : ε ≤ 1)
    (a : 0 ≤ p) (e : p ≤ 1/2) :
    Order (Worst (k+m) k L ε δ p) (price k m (1/ε) L δ p) (expense k m) ∧
    Order (fun M => ∃ C : RealCode (k+m) k M L, Pass C (uniform (k+m)) ε δ p)
      (price k m (1/ε) L δ p) (expense k m) ∧
    Bought (k+m) k L ε δ p (expense k m) (price k m (1/ε) L δ p) := by
  obtain ⟨A,P,f,sp,t⟩ := upper k m h v a (e.trans (by norm_num))
  have g : ∀ M, (∃ C : RealCode (k+m) k M L, Pass C (uniform (k+m)) ε δ p) →
      price k m (1/ε) L δ p ≤ expense k m * M := by
    rintro M ⟨C,c⟩
    obtain ⟨G,y⟩ := c.uniform_reliable (meshN k L ε δ)
    exact (Cubical.lower G h v e y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact ⟨⟨fun _ a => g _ (a _ (uniform_prior _)),A,f.worst,t⟩,
    ⟨g,A,f.worst _ (uniform_prior _),t⟩,A,P,f,sp,t⟩

theorem all (k m : ℕ) (h : RangeOK L ε δ) (v : ε ≤ 1) :
    Order (AllPoints (k+m) k L ε δ) (allPrice (k+m) k (1/ε) L δ) (expense k m) := by
  rw [← price_perfect k m (by have := h.tolerance; positivity) h.positive.le h.noise h.slope]
  obtain ⟨f,_,A,P,g,_,b⟩ := positive k m h v le_rfl (by norm_num)
  exact ⟨fun _ c => f.1 _ (c.worst le_rfl),A,g.all_of_small (by simp),b⟩

end
end Channel.Evaluation
