import Channel.Prices
import Channel.Transfer

/-! A concrete purchase from the analytic minimum. The factor two in
the gain absorbs rounding up 1/ε, even when the gain is exactly one. -/
namespace Channel
open Presentation.Mesh
noncomputable section

variable {n k m j : ℕ} {N L δ ε p T R W : ℝ}

def allowanceFactor (k m : ℕ) := 1 + (3:ℝ)^m * 2^k / credit k m

def purse (k m : ℕ) (T : ℝ) := ⌈allowanceFactor k m * T⌉₊

lemma purse_bounds (k m : ℕ) (a : 1 ≤ T) : 0 < purse k m T ∧
    (purse k m T : ℝ) ≤ (allowanceFactor k m + 1) * T ∧
    (3:ℝ)^m * 2^k * T ≤ credit k m * purse k m T := by
  have b := credit_pos k m
  have t := zero_lt_one.trans_le a
  have e : 1 ≤ allowanceFactor k m := le_add_of_nonneg_right (by positivity)
  have f := one_le_mul_of_one_le_of_one_le e a
  have z : allowanceFactor k m * T ≤ (purse k m T : ℝ) := Nat.le_ceil _
  have g : (purse k m T:ℝ) < allowanceFactor k m * T + 1 :=
    Nat.ceil_lt_add_one (zero_le_one.trans f)
  refine ⟨by exact_mod_cast (zero_lt_one.trans_le (f.trans z)),by linarith,?_⟩
  rw [← div_le_iff₀' b,mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) t.le).trans z

lemma payment (b : (n:ℝ)+1 ≤ 3*N) (t : 1 ≤ T) (w : 0 ≤ W)
    (e : N^m ≤ 2^k*T*W) :
    ((n:ℝ)+1)^m ≤ credit k m * purse k m T * W := by
  calc
    _ ≤ (3*N)^m := pow_le_pow_left₀ (by positivity) b _
    _ = 3^m*N^m := mul_pow _ _ _
    _ ≤ 3^m*(2^k*T*W) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = 3^m*2^k*T*W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (purse_bounds k m t).2.2 w

lemma gain_identity (k m : ℕ) (u : 0 < j) (v : j ≤ k) (z : 0 < N) (d : 0 < δ)
    (L p : ℝ) :
    N^m ≤ 2^k * stagePrice k m N L δ p j *
      (1 / (2*(N*δ*exposure L p j)))^(k-j+1) := by
  have f := exposure_pos L p j
  have x : 0 < N*δ*exposure L p j := by positivity
  have b := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k-j+1 ≤ k by omega)
  rw [stage_factor]
  calc
    _ = 2^(k-j+1)*(N^m*(N*δ*exposure L p j)^(k-j+1))*
        (1/(2*(N*δ*exposure L p j)))^(k-j+1) := by
      rw [div_pow,one_pow,mul_pow 2]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b (by positivity))
      (by positivity)

lemma gain_constraints (u : 0 < j) (z : 0 < N) (d : 0 < δ) (a : 0 < L)
    (t : 0 < p) (b : (n:ℝ) ≤ 2*N) (e : R = 1/(2*(N*δ*exposure L p j))) :
    R*n*δ ≤ 1 ∧ (R*n*δ)^j ≤ L^j*p := by
  have f := exposure_pos L p j
  have h : 0 < R := by rw [e]; positivity
  apply (exposure_iff a t u (by positivity : 0 ≤ R*n*δ)).mp
  calc
    _ ≤ R*(2*N)*δ*exposure L p j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left b h.le) d.le) f.le
    _ = 1 := by rw [e]; field_simp

theorem price_funded (k m : ℕ) (h : RangeOK L ε δ) (v : ε ≤ 1) (a : 0 ≤ p) :
    Funded (levels ε) k m (purse k m (price k m (1/ε) L δ p)) L δ p := by
  let N := 1/ε
  let T := price k m N L δ p
  have d := h.positive
  have z : 0 < N := by unfold N; have := h.tolerance; positivity
  have b := level_control h.tolerance v
  have t : 1 ≤ T := price_one _ _ _ _ _ _
  have c : best k m N L δ p ≤ T := le_max_right _ _
  have fund (W : ℝ) (hw : 0 ≤ W) (e : N^m ≤ 2^k*T*W) :=
    payment b.2.2.2 t hw e
  rcases best_cases k m N L δ a with e|⟨j,u,w,y,e⟩
  · rw [e] at c
    have q := fund 1 zero_le_one (by
      rw [mul_one]
      exact c.trans (le_mul_of_one_le_left (zero_le_one.trans t) (one_le_pow₀ (by norm_num))))
    exact Or.inl (by simpa only [mul_one] using q)
  rw [e] at c
  let R := 1 / (2*(N*δ*exposure L p j))
  have f := exposure_pos L p j
  have l : 0 < R := by unfold R; positivity
  have g := fund (R^(k-j+1)) (by positivity) ((gain_identity k m u w z d L p).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (by positivity)) (by positivity)))
  rcases le_total R 1 with q|q
  · have := credit_pos k m
    exact Or.inl <| g.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ l.le q))
  have o := gain_constraints u z d (zero_lt_one.trans_le h.slope) y b.2.2.1 (rfl : R = _)
  exact Or.inr ⟨j,R,u,w,q,y,o.1,o.2,g⟩

end
end Channel
