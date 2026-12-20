import Channel.Stages
import Channel.Positive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact evaluation of the real-valued price along power-law paths.
The comparison constants in the final order do not depend on u or β. -/
namespace Channel
open Presentation.Mesh MeasureTheory
noncomputable section

variable {i j k m : ℕ} {u β N : ℝ}

lemma rpow_split (a : 0 < N) (u β : ℝ) :
    N * N^(-1-u) * N^β = N^(-u+β) := by
  calc
    _ = N^((1:ℝ)+(-1-u)) * N^β := by rw [Real.rpow_add a,Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add a]; congr 1; ring

lemma exposure_power (a : 1 ≤ N) (y : 0 ≤ β) (h : 0 < j) :
    exposure 1 (N^(-β)) j = N^(β/(j:ℝ)) := by
  have v := zero_lt_one.trans_le a
  rw [exposure,one_mul,one_div,← Real.rpow_mul v.le,← Real.rpow_neg v.le,
    neg_mul,neg_neg,← div_eq_mul_inv]
  exact max_eq_right (Real.one_le_rpow a (by positivity))

lemma stage_power (m k : ℕ) (u : ℝ) (a : 1 ≤ N) (y : 0 ≤ β) (h : 0 < j) (b : j ≤ k) :
    stagePrice k m N 1 (N^(-1-u)) (N^(-β)) j = N^(exponent k m u β j) := by
  have v := zero_lt_one.trans_le a
  rw [stage_factor,exposure_power a y h,rpow_split v,← Real.rpow_mul_natCast v.le,
    ← Real.rpow_natCast N m,← Real.rpow_add v]
  congr 1
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub b,exponent]
  ring

lemma volume_power (k m : ℕ) (u : ℝ) (a : 0 < N) :
    volumePrice (k+m) k N (N^(-1-u)) = N^((m:ℝ)-k*u) := by
  have t : N*N^(-1-u) = N^(-u) := by simpa using rpow_split a u 0
  rw [volume_factor,t,← Real.rpow_mul_natCast a.le,← Real.rpow_natCast N m,← Real.rpow_add a]
  congr 1
  ring

lemma exponent_minimum (m : ℕ) (v : 0 ≤ u) (y : 0 ≤ β)
    (a : 0 < j) (b : j ≤ k+1) : (m:ℝ)-k*u ≤ exponent k m u β j := by
  have q : (j:ℝ) ≤ k+1 := by exact_mod_cast b
  have p : (1:ℝ) ≤ j := by exact_mod_cast a
  unfold exponent
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_self u (by positivity : 0 ≤ β/(j:ℝ))) (by linarith : 0 ≤ (k:ℝ)+1-j) |>.trans
      (mul_le_mul_of_nonneg_right (by linarith) v)) _

lemma best_power (m : ℕ) (a : 1 ≤ N) (v : 0 ≤ u) (y : 0 ≤ β) (h : Phase k u β j) :
    best k m N 1 (N^(-1-u)) (N^(-β)) = N^(exponent k m u β j) := by
  have t := zero_lt_one.trans_le a
  have z := Real.rpow_pos_of_pos t (-β)
  apply le_antisymm
  · rcases eq_or_lt_of_le h.bound with e|e
    · rw [e,exponent_last,Real.rpow_natCast]
      exact best_flat _ _ _ _ _ _
    have hj : j ≤ k := Nat.le_of_lt_succ e
    rw [← stage_power m k u a y h.pos hj]
    exact best_stage m _ _ _ h.pos hj z
  rcases best_cases k m N 1 (N^(-1-u)) z.le with b|⟨i,p,q,_,b⟩
  · rw [b,← Real.rpow_natCast]
    have w := h.cheapest m v (Nat.succ_pos k) le_rfl
    rw [exponent_last] at w
    exact Real.rpow_le_rpow_of_exponent_le a w
  rw [b,stage_power m k u a y p q]
  exact Real.rpow_le_rpow_of_exponent_le a (h.cheapest m v p (by omega))

theorem price_power (m : ℕ) (a : 1 ≤ N) (v : 0 ≤ u) (y : 0 ≤ β)
    (w : (k:ℝ)*u ≤ m) (h : Phase k u β j) :
    price k m N 1 (N^(-1-u)) (N^(-β)) = N^(exponent k m u β j) := by
  have e := exponent_minimum m v y h.pos h.bound
  rw [price,best_power m a v y h]
  apply max_eq_right
  rw [floorPrice,volume_power k m u (zero_lt_one.trans_le a)]
  exact max_le (Real.one_le_rpow a ((sub_nonneg.mpr w).trans e))
    (Real.rpow_le_rpow_of_exponent_le a e)

theorem corollary_two (m : ℕ) (a : 1 ≤ N) (v : 0 ≤ u) (y : 0 ≤ β)
    (w : (k:ℝ)*u ≤ m) (h : Phase k u β j) (small : N^(-β) ≤ (1:ℝ)/2) :
    Order (Worst (k+m) k 1 (1/N) (N^(-1-u)) (N^(-β)))
      (N^(exponent k m u β j)) (loss k m) := by
  have f := zero_lt_one.trans_le a
  have ok : RangeOK 1 (1/N) (N^(-1-u)) :=
    ⟨le_rfl,by positivity,by positivity,Real.rpow_le_one_of_one_le_of_nonpos a (by linarith)⟩
  have e := positive k m ok (one_div_le_one_div_of_le zero_lt_one a |>.trans (by norm_num))
    (by positivity) small
  rwa [one_div_one_div,price_power m a v y w h] at e

open Filter in
theorem phase_asymptotic (m : ℕ) (v : 0 ≤ u) (y : 0 < β)
    (w : (k:ℝ)*u ≤ m) (h : Phase k u β j) :
    ∀ᶠ N : ℝ in atTop, Order (Worst (k+m) k 1 (1/N) (N^(-1-u)) (N^(-β)))
      (N^(exponent k m u β j)) (loss k m) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_neg_atTop y).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with N a b
  exact corollary_two m a v y.le w h (le_of_lt b)

end
end Channel
