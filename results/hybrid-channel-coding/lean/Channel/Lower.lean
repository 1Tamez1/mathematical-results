import Channel.Prices
import Channel.Uniform

/-! No assumption that the allowed noise is smaller than the target
accuracy. The high-noise branch is paid for by volume alone. -/
namespace Channel
open Presentation.Mesh MeasureTheory
noncomputable section

variable {n r k m M j s : ℕ} {N ε L δ p R D : ℝ}

def boxLoss (r k : ℕ) : ℝ := 2 * 3^(r+k)

lemma boxLoss_one (r k : ℕ) : 1 ≤ boxLoss r k :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

lemma box_convert (v : 0 < ε) (d : 0 < δ) (e : p ≤ 1/2)
    (b : 1 ≤ p + (3*ε)^r * ((M:ℝ) * (3/δ)^k)) :
    volumePrice r k (1/ε) δ ≤ boxLoss r k * M := by
  have t : 1 ≤ 2*((3*ε)^r * ((M:ℝ) * (3/δ)^k)) := by linarith
  calc
    _ ≤ 2*((3*ε)^r * ((M:ℝ) * (3/δ)^k)) * ((1/ε)^r * δ^k) :=
      le_mul_of_one_le_left (by positivity) t
    _ = _ := by
      rw [boxLoss,pow_add,mul_pow,div_pow,div_pow,one_pow]
      field_simp

lemma code_one (A : RealCode r k M L) : (1:ℝ) ≤ M :=
  by exact_mod_cast (show 1 ≤ M from Nat.zero_lt_of_lt (A.digital 0).isLt)

lemma lower_floor (A : RealCode r k M L) (h : RangeOK L ε δ) (e : p ≤ 1/2)
    (g : A.Reliable (meshN k L ε δ) ε δ p) :
    floorPrice r k (1/ε) δ ≤ boxLoss r k * M :=
  max_le (one_le_mul_of_one_le_of_one_le (boxLoss_one r k) (code_one A))
    (box_convert h.tolerance h.positive e (A.volume h g))

lemma lower_speed (A : RealCode r k M L) (h : RangeOK L ε δ) (e : p ≤ 1/2)
    (g : A.Reliable (meshN k L ε δ) ε δ p) :
    speedPrice r (1/ε) L δ ≤ boxLoss r r * M := by
  have a := A.sensitivity h g
  rw [← div_div_eq_mul_div] at a
  have b := box_convert h.tolerance h.rescaled.positive e a
  rwa [volumePrice,← mul_pow,← mul_div_assoc] at b

lemma stage_credit (a : 0 < L) (d : 0 < δ) (z : 0 < N) (t : 0 < p) (i : 0 < j)
    (w : 1 ≤ R) (u : N ≤ (n:ℝ)) (q : R*n*δ ≤ 1) (f : (R*n*δ)^j ≤ L^j*p)
    (b : ((n:ℝ)+1)^m ≤ D * R^(k-j+1)) :
    stagePrice k m N L δ p j ≤ D := by
  have l := zero_lt_one.trans_le w
  have h := (exposure_iff a t i (by positivity : 0 ≤ R*n*δ)).mpr ⟨q,f⟩
  have x := exposure_pos L p j
  have small : N*δ*exposure L p j * R ≤ 1 := by
    refine le_trans ?_ h
    linarith [mul_le_mul_of_nonneg_right u (show 0 ≤ R*δ*exposure L p j by positivity)]
  have C : N^m ≤ D * R^(k-j+1) :=
    (pow_le_pow_left₀ z.le (u.trans (le_add_of_nonneg_right zero_le_one)) _).trans b
  rw [stage_factor]
  apply le_of_mul_le_mul_right _ (pow_pos l (k-j+1))
  rw [mul_assoc,← mul_pow]
  exact (mul_le_of_le_one_right (pow_nonneg z.le _) (pow_le_one₀ (by positivity) small)).trans C

lemma funded_lower (h : Funded n k m M L δ p)
    (a : 0 < L) (d : 0 < δ) (z : 0 < N) (u : N ≤ (n:ℝ)) :
    best k m N L δ p ≤ credit k m * M := by
  rcases h with b|⟨j,R,i,v,w,t,q,f,b⟩
  · exact (best_flat _ _ _ _ _ _).trans ((pow_le_pow_left₀ z.le
      (u.trans (le_add_of_nonneg_right zero_le_one)) _).trans b)
  exact (best_stage m N L δ i v t).trans (stage_credit a d z t i w u q f b)

def lowerLoss (k m : ℕ) := max (boxLoss (k+m) k) (credit k m)

theorem grid_lower (A : RealCode (k+m) k M L) (h : RangeOK L ε δ) (v : ε ≤ 1)
    (e : p ≤ 1/2) (g : A.Reliable (meshN k L ε δ) ε δ p) :
    price k m (1/ε) L δ p ≤ lowerLoss k m * M := by
  have l := h.tolerance
  have z : 0 < 1 / ε := by positivity
  have c := zero_lt_one.trans_le h.slope
  have u := (lower_floor A h e g).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ (credit k m)) (Nat.cast_nonneg (α:=ℝ) M))
  rcases le_total ε δ with d|d
  · have f : 1 ≤ 1/ε * δ := by rw [one_div,le_inv_mul_iff₀ l,mul_one]; exact d
    rw [price_high _ _ _ _ z.le f]
    exact u
  obtain ⟨_,_,a⟩ := levels_bounds l v
  have q := (A.witness h e d g).fund l v a h.positive c
  have b := funded_lower q c h.positive z (level_control l v).2.1
  exact max_le u (b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

theorem worst_lower (h : RangeOK L ε δ) (v : ε ≤ 1) (e : p ≤ 1/2)
    (c : Worst (k+m) k L ε δ p M) :
    price k m (1/ε) L δ p ≤ lowerLoss k m * M := by
  obtain ⟨A,g⟩ := c.reliable (meshN k L ε δ)
  exact grid_lower A h v e g

theorem uniform_lower {A : RealCode (k+m) k M L} (h : RangeOK L ε δ)
    (v : ε ≤ 1) (e : p ≤ 1/2) (c : Pass A (uniform (k+m)) ε δ p) :
    price k m (1/ε) L δ p ≤ lowerLoss k m * M := by
  obtain ⟨F,g⟩ := c.uniform_reliable (meshN k L ε δ)
  exact grid_lower F h v e g

end
end Channel
