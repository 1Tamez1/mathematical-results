import Channel.PolyDevice

/-! Simultaneous integer choices for polynomial interpolation. Compared
with the envelope method the speed estimate pays one factor for the
number of input axes. All costs below are independent of real parameters. -/
namespace Channel.Evaluation
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {B s k t m n S P j : ℕ} {σ L δ ε p R K : ℝ}

def penalty (k m s : ℕ) (K : ℝ) :=
  16 * (k+m:ℕ) * k * (coeff k s:ℝ) * K

lemma penalty_ge (m s : ℕ) (u : 0 < k) (v : 1 ≤ K) :
    12 * (coeff k s:ℝ) ≤ penalty k m s K := by
  have b : (1:ℝ) ≤ k := by exact_mod_cast u
  have a : (1:ℝ) ≤ (k+m:ℕ) := by exact_mod_cast (show 1 ≤ k+m by omega)
  have f := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) v
  have w := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (coeff k s)) f
  unfold penalty
  linarith

lemma penalty_one (m s : ℕ) (u : 0 < k) (v : 1 ≤ K) : 1 ≤ penalty k m s K :=
  (one_le_mul_of_one_le_of_one_le (by norm_num)
    (by exact_mod_cast coeff_pos k s)).trans (penalty_ge m s u v)

theorem buy (u : 0 < k) (v : 1 ≤ K) (z : 0 < n) (e : 0 < S) (b : 0 < B) (d : 0 < δ)
    (y : penalty k m s K * B ≤ R) (q : R*n*δ ≤ 1) (t : S*(R*n*δ) ≤ 2*K*L) :
    Valid n B s k m S δ L := by
  have l : (1:ℝ) ≤ n := by exact_mod_cast z
  have g : amp k s B (4*δ) = 4*δ*coeff k s*B := by
    rw [amp,width,Nat.cast_mul]
    ring
  refine ⟨z,b,e,d,?_,?_⟩
  · have f := (mul_le_mul_of_nonneg_right (penalty_ge m s u v)
      (Nat.cast_nonneg (α:=ℝ) B)).trans y
    have a := mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ (n:ℝ)*δ)
    rw [g]
    linarith [mul_le_mul_of_nonneg_left (show (n:ℝ)+2 ≤ 3*n by linarith)
      (by positivity : 0 ≤ 4*δ*(coeff k s:ℝ)*B)]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 2*K)
  rw [g,Nat.cast_mul]
  have f := mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ (n:ℝ)*δ*S)
  unfold penalty at f
  linarith

def cost (k m j : ℕ) :=
  let s := k-j+1
  ((2:ℝ)^s)^k * overhead k m s (penalty k m s (hurdle (k+m) j))

lemma cost_nonneg (k m j : ℕ) : 0 ≤ cost k m j := by
  unfold cost overhead penalty hurdle extras
  dsimp only
  positivity

theorem construct (m : ℕ) (u : 0 < j) (v : j ≤ k) (z : 0 < n)
    (a : 1 ≤ n*ε) (d : 0 < δ) (c : 1 ≤ L) (y : 0 < p) (e : p ≤ 1)
    (w : 1 ≤ R) (q : R*n*δ ≤ 1) (t : (R*n*δ)^j ≤ L^j*p) :
    ∃ M : ℕ, Shared (k+m) k L ε δ p M (seedCount (k+m) j p) ∧
      (M:ℝ)*R^(k-j+1) ≤ cost k m j * ((n+1:ℝ)^m + R^(k-j+1)) := by
  let s := k-j+1
  let K := hurdle (k+m) j
  let D := penalty k m s K
  have g : 0 < k := u.trans_le v
  have J := v.trans (Nat.le_add_right k m)
  have r : 1 ≤ K := hurdle_one J
  have b : 1 ≤ D := penalty_one m s g r
  have l := zero_lt_one.trans_le w
  have f : 1 ≤ ((2:ℝ)^s)^k := one_le_pow₀ (one_le_pow₀ (by norm_num))
  rcases le_total R D with h|h
  · refine ⟨_,(projected k m d a z c).repeat_seeds (seed_positive y J) y.le,?_⟩
    have fl := flat_bound m s k d w q h
    have i := le_mul_of_one_le_left ((by positivity : 0 ≤
      (flatCount n k m δ:ℝ)*R^s).trans fl) f
    rw [← mul_assoc] at i
    exact fl.trans i
  obtain ⟨S,hS,A,T⟩ := spacing r y u c (by positivity) q t
  obtain ⟨B,hB,f,b'⟩ := floor_base (zero_lt_one.trans_le b) h
  have j := buy g r z hS hB d f q T
  refine ⟨_,family j v a y e A,?_⟩
  have i := mul_le_mul_of_nonneg_left (alphabet_bound n s k m b l b')
    (by positivity : 0 ≤ ((2:ℝ)^s)^k)
  rw [count,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  unfold cost
  dsimp only
  unfold D K s at i
  linarith

end
end Channel.Evaluation
