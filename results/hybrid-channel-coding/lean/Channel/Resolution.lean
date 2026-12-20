import Channel.GeneralPower
import Channel.Statement

/-! No assumption of exact power-law dependence is needed. Normalize
the positive parameters at the individual resolution N and use the
same interval test. -/
namespace Channel.Phases
open Presentation.Mesh MeasureTheory
noncomputable section

variable {N x u ℓ β L ε δ p : ℝ} {k m j : ℕ}

def index (N x : ℝ) := Real.log x / Real.log N

lemma recover (n : 1 < N) (a : 1 ≤ x) : N^(index N x) = x := by
  have t := zero_lt_one.trans n
  have v := Real.log_pos n
  rw [index,Real.rpow_def_of_pos t,mul_div_cancel₀ _ v.ne',Real.exp_log (zero_lt_one.trans_le a)]

lemma index_nonneg (n : 1 < N) (a : 1 ≤ x) : 0 ≤ index N x :=
  div_nonneg (Real.log_nonneg a) (Real.log_pos n).le

lemma noise_eq (n : 1 < 1/ε) (d : 0 < δ) (b : δ ≤ ε) :
    (1/ε)^(-1-index (1/ε) (ε/δ)) = δ := by
  have u := d.trans_le b
  rw [Real.rpow_sub (zero_lt_one.trans n),recover n ((one_le_div d).mpr b),
    Real.rpow_neg_one,one_div,inv_inv]
  field_simp

lemma failure_eq (n : 1 < N) (q : 0 < p) (e : p ≤ 1) :
    N^(-index N (1/p)) = p := by
  rw [Real.rpow_neg (zero_le_one.trans n.le),recover n ((one_le_div q).mpr e),
    one_div,inv_inv]

theorem intervals (k m : ℕ) (h : Admissible L ε δ p) (s : ε < 1)
    (d : 0 < δ) (b : δ ≤ ε) (q : 0 < p) :
    let N := 1/ε
    let u := index N (ε/δ)
    let ℓ := index N L
    let β := index N (1/p)
    (∃ j, Interval k u ℓ β j) ∧
    ∀ j, Interval k u ℓ β j →
      Order (Worst (k+m) k L ε δ p) (N^(max 0 (value k m u ℓ β j))) (loss k m) := by
  have n : 1 < 1/ε := (one_lt_div h.acc).mpr s
  have e : p ≤ 1 := h.half.trans (by norm_num)
  have f := failure_eq n q e
  have z := index_nonneg n ((one_le_div q).mpr e)
  refine ⟨covered _ _ _ z,fun j g => ?_⟩
  have t := varying_sensitivity m n.le (index_nonneg n ((one_le_div d).mpr b))
    (index_nonneg n h.slope) g (f.trans_le h.half)
  rwa [recover n h.slope,one_div_one_div,noise_eq n d b,f] at t

theorem coarse_noise (k m : ℕ) (h : Admissible L ε δ p) (b : ε ≤ δ) :
    Order (Worst (k+m) k L ε δ p) ((1/ε)^(k+m)*δ^k) (loss k m) := by
  have u := h.acc
  have f := positive k m ⟨h.slope,u,u.trans_le b,h.bounded⟩ h.coarse h.risk h.half
  have a := (one_le_div u).mpr h.coarse
  have g : 1 ≤ 1/ε*δ := by rw [one_div,le_inv_mul_iff₀ u,mul_one]; exact b
  have w : 1 ≤ volumePrice (k+m) k (1/ε) δ := by
    rw [volume_factor]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ a) (one_le_pow₀ g)
  rwa [price_high _ _ _ _ (by positivity) g,floorPrice,max_eq_right w] at f

theorem fixed_failure (m : ℕ) (a : 0 < k) (v : 0 ≤ N) (l : 1 ≤ L)
    (d : 0 ≤ δ) (q : 0 < p) (e : p ≤ 1) :
    price k m N L δ p ≤ (1/p)^k * floorPrice (k+m) k N δ := by
  have w := (one_le_div q).mpr e
  have f : 1 ≤ floorPrice (k+m) k N δ := le_max_left _ _
  refine max_le (le_mul_of_one_le_left (zero_le_one.trans f) (one_le_pow₀ w)) ?_
  have t : exposure L p 1 ≤ 1/p := by
    simp only [exposure,Nat.cast_one,inv_one,Real.rpow_one]
    exact max_le w (one_div_le_one_div_of_le q (le_mul_of_one_le_left q.le l))
  have g : k-1+1 = k := Nat.sub_add_cancel a
  refine (best_stage m N L δ (j:=1) Nat.one_pos a q).trans ?_
  rw [stagePrice,g,Nat.add_comm m]
  calc
    _ ≤ N^(k+m)*(δ*(1/p))^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg d (exposure_pos _ _ _).le) (mul_le_mul_of_nonneg_left t d) _) (by positivity)
    _ = (1/p)^k*volumePrice (k+m) k N δ := by rw [volumePrice,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

end
end Channel.Phases
