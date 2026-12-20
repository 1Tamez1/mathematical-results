import Channel.Selection

/-! Compare the chosen integer alphabet to any analytically admissible
gain. The cost of the seed polynomial enters only through allowance. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

noncomputable section

def fee (k m j : ℕ) :=
  let s := k-j+1
  ((2:ℝ)^s)^k * overhead k m s (penalty k m s (allowance (k+m) j))

lemma fee_nonneg (k m j : ℕ) : 0 ≤ fee k m j := by
  unfold fee overhead penalty allowance hurdle extras
  dsimp only
  positivity

theorem selected_stage (m : ℕ) (i : 0 < j) (v : j ≤ k) (z : 0 < n) (d : 0 < δ)
    (u : 1 ≤ L) (y : 0 < p) (e : p ≤ 1) (w : 1 ≤ R)
    (q : R*n*δ ≤ 1) (t : (R*n*δ)^j ≤ L^j*p) :
    (messages n k m (planReal n k m L δ p):ℝ)*R^(k-j+1) ≤
      fee k m j * ((n+1:ℝ)^m + R^(k-j+1)) := by
  let s := k-j+1
  let K := allowance (k+m) j
  let D := penalty k m s K
  let S := banks (k+m) j (seedCount (k+m) j p)
  have g : 0 < k := i.trans_le v
  have J := v.trans (Nat.le_add_right k m)
  have r : 1 ≤ K := allowance_one J
  have b : 1 ≤ D := penalty_one m s g r
  have l := zero_lt_one.trans_le w
  have f : 1 ≤ ((2:ℝ)^s)^k := one_le_pow₀ (one_le_pow₀ (by norm_num))
  rcases le_total R D with h|h
  · have fl := flat_bound m s k d w q h
    have a := le_mul_of_one_le_left ((by positivity : 0 ≤
      (flatCount n k m δ:ℝ)*R^s).trans fl) f
    rw [← mul_assoc] at a
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (plan_flat n k m L δ p))
      (by positivity)).trans (fl.trans a)
  have A : (S:ℝ)*(R*n*δ) ≤ 2*K*L := schedule_bound i J y e u (by positivity) q t
  obtain ⟨B,hB,f,b'⟩ := floor_base (zero_lt_one.trans_le b) h
  have Y : 0 < S := banks_pos _ _ _
  have ok := buy g r z Y hB d f q A
  have E := (cap_iff z g Y d u hB).mp ok
  have sB := hB.trans_le E
  have W := b'.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr E) (by linarith))
  have C := mul_le_mul_of_nonneg_left (alphabet_bound n s k m b l W)
    (by positivity : 0 ≤ ((2:ℝ)^s)^k)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (plan_choice n m L δ y i v sB))
    (by positivity)).trans ?_
  rw [Evaluation.count,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  unfold fee
  dsimp only
  unfold D K s S at C
  linarith

end

end Channel.Arithmetic
