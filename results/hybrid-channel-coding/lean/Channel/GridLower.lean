import Channel.GridRelay
import Channel.FiniteCleanup

/-! A lower bound for all regular grids. It is valid for a raw table on
the finite source, with no regularity demanded of either digital rule. -/
namespace Channel.Regular
open Presentation.Mesh MeasureTheory
noncomputable section

variable {n r k M : ℕ} {L ε δ p : ℝ} {C : RealCode r k M L}

def lowerCost (r k : ℕ) := (2:ℝ)^r * factor r k * 10^k

lemma lower_one (r k : ℕ) : 1 ≤ lowerCost r k :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (factor_one r k))
    (one_le_pow₀ (by norm_num))

theorem lower (h : Admissible L ε δ p) (d : 0 < δ) (w : Trial n r k L ε δ p M) :
    rate n r k L ε δ p ≤ lowerCost r k * M := by
  obtain ⟨C,c⟩ := w
  refine max_le (one_le_mul_of_one_le_of_one_le (lower_one _ _) (code_one C)) ?_
  let a := noise n L δ
  let e := tol n ε
  let u := min 1 (2 * e)
  obtain ⟨de,be⟩ := tol_bounds n h.coarse
  obtain ⟨da,ba⟩ := noise_bounds n L h.bounded
  have pa : 0 < a := d.trans_le da
  have pu : 0 < u := lt_min zero_lt_one (by have z : 0 < e := de; positivity)
  have f : Admissible L u a p :=
    ⟨h.slope,pu,min_le_left _ _,pa.le,ba,h.risk,h.half⟩
  have v := (risk_scales r k f).2.1 _ ⟨_,grid_to_uniform d h.acc c⟩
  have z : 1/e ≤ 2*(1/u) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ de pu,one_mul]
    exact min_le_right _ _
  have g := risk_scalable r k (zero_le_one.trans h.slope) pa.le h.risk
    (by have q : 0 < e := de; positivity : 0 ≤ 1/e) (by positivity : 0 ≤ 1/u)
    (by norm_num : (1:ℝ) ≤ 2) z
  have b : (Modulus.toll a δ:ℝ)*(δ/a) ≤ 10 := by
    rw [← mul_div_assoc,div_le_iff₀ pa]
    exact (Modulus.toll_valid d da).2
  have q : 0 ≤ factor r k := zero_le_one.trans (factor_one _ _)
  calc
    _ ≤ (2:ℝ)^r * (factor r k * (M * Modulus.toll a δ ^ k : ℕ)) * (δ/a)^k :=
      mul_le_mul_of_nonneg_right (g.trans (mul_le_mul_of_nonneg_left v (by positivity)))
        (by positivity)
    _ = 2^r * factor r k * ((Modulus.toll a δ:ℝ)*(δ/a))^k * M := by
      rw [Nat.cast_mul,Nat.cast_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) b k) (by positivity)) (by positivity)

theorem raw_lower (h : Admissible L ε δ p) (d : 0 < δ) (w : C.Reliable n ε δ p) :
    rate n r k L ε δ p ≤ lowerCost r k * M :=
  lower h d ((finite_test_iff d.le).mpr ⟨C,w⟩)

end
end Channel.Regular
