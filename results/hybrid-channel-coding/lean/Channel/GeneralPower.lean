import Channel.PhaseIntervals

/-! Evaluation of the full rate on arbitrary power scales. The floor
of one message can hide stages below exponent zero. -/
namespace Channel.Phases
open Presentation.Mesh MeasureTheory Finset
noncomputable section

variable {i j k m : ℕ} {u ℓ β N : ℝ}

lemma rpow_max (a : 1 ≤ N) (x y : ℝ) :
    N^(max x y) = max (N^x) (N^y) := by
  rcases le_total x y with q|q
  · rw [max_eq_right q,max_eq_right (Real.rpow_le_rpow_of_exponent_le a q)]
  rw [max_eq_left q,max_eq_left (Real.rpow_le_rpow_of_exponent_le a q)]

lemma exposure_exact (j : ℕ) (ℓ β : ℝ) (a : 1 ≤ N) :
    exposure (N^ℓ) (N^(-β)) j = N^(max 0 (β/j-ℓ)) := by
  have t := zero_lt_one.trans_le a
  rw [rpow_max a,Real.rpow_zero,exposure,← Real.rpow_mul t.le,← Real.rpow_add t,
    one_div,← Real.rpow_neg t.le]
  congr 2
  ring

lemma value_exact (m : ℕ) (u ℓ β : ℝ) (b : j ≤ k+1) :
    value k m u ℓ β j = (m:ℝ) + ((k:ℝ)+1-j)*(-u + max 0 (β/j-ℓ)) := by
  have q : 0 ≤ (k:ℝ)+1-j := sub_nonneg.mpr (by exact_mod_cast b)
  rw [value,base,exponent,mul_add,mul_max_of_nonneg _ _ q,← max_add_add_left,
    ← max_add_add_left]
  congr 1 <;> ring

lemma offer (m : ℕ) (u ℓ β : ℝ) (a : 1 ≤ N) (b : j ≤ k) :
    stagePrice k m N (N^ℓ) (N^(-1-u)) (N^(-β)) j = N^(value k m u ℓ β j) := by
  have t := zero_lt_one.trans_le a
  rw [stage_factor,exposure_exact _ _ _ a,rpow_split t,← Real.rpow_mul_natCast t.le,
    ← Real.rpow_natCast N m,← Real.rpow_add t,value_exact m _ _ _ (by omega)]
  congr 1
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub b]
  ring

lemma value_tail (k m : ℕ) (u ℓ β : ℝ) : value k m u ℓ β (k+1) = m := by
  simp [value_exact m _ _ _ le_rfl]

lemma winner (m : ℕ) (a : 1 ≤ N) (v : 0 ≤ u) (l : 0 ≤ ℓ) (h : Interval k u ℓ β j) :
    best k m N (N^ℓ) (N^(-1-u)) (N^(-β)) = N^(value k m u ℓ β j) := by
  have q := Real.rpow_pos_of_pos (zero_lt_one.trans_le a) (-β)
  apply le_antisymm
  · rcases eq_or_lt_of_le h.bound with t|t
    · rw [t,value_tail,Real.rpow_natCast]
      exact best_flat _ _ _ _ _ _
    have b : j ≤ k := Nat.le_of_lt_succ t
    rw [← offer m u ℓ β a b]
    exact best_stage m _ _ _ h.pos b q
  rcases best_cases k m N (N^ℓ) (N^(-1-u)) q.le with e|⟨i,p,b,_,e⟩
  · rw [e,← Real.rpow_natCast]
    have w := optimal m v l h (Nat.succ_pos k) le_rfl
    rw [value_tail] at w
    exact Real.rpow_le_rpow_of_exponent_le a w
  rw [e,offer m u ℓ β a b]
  exact Real.rpow_le_rpow_of_exponent_le a (optimal m v l h p (by omega))

lemma floor_le (m : ℕ) (v : 0 ≤ u) (a : 0 < j) (k : ℕ) (ℓ β : ℝ) :
    (m:ℝ)-k*u ≤ value k m u ℓ β j := by
  have t : 1 ≤ (j:ℝ) := by exact_mod_cast a
  apply le_trans _ (le_max_left _ _)
  unfold base
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) v) _

lemma rate (m : ℕ) (a : 1 ≤ N) (v : 0 ≤ u) (l : 0 ≤ ℓ) (h : Interval k u ℓ β j) :
    price k m N (N^ℓ) (N^(-1-u)) (N^(-β)) = N^(max 0 (value k m u ℓ β j)) := by
  have z := Real.rpow_le_rpow_of_exponent_le a (floor_le m v h.pos k ℓ β)
  rw [price,floorPrice,winner m a v l h,volume_power k m u (zero_lt_one.trans_le a),
    max_assoc,max_eq_right z,rpow_max a,Real.rpow_zero]

theorem varying_sensitivity (m : ℕ) (a : 1 ≤ N) (v : 0 ≤ u) (l : 0 ≤ ℓ)
    (h : Interval k u ℓ β j) (small : N^(-β) ≤ (1:ℝ)/2) :
    Order (Worst (k+m) k (N^ℓ) (1/N) (N^(-1-u)) (N^(-β)))
      (N^(max 0 (value k m u ℓ β j))) (loss k m) := by
  have t := zero_lt_one.trans_le a
  have ok : RangeOK (N^ℓ) (1/N) (N^(-1-u)) :=
    ⟨Real.one_le_rpow a l,by positivity,by positivity,
      Real.rpow_le_one_of_one_le_of_nonpos a (by linarith)⟩
  have w := positive k m ok (one_div_le_one_div_of_le zero_lt_one a |>.trans (by norm_num))
    (by positivity) small
  rwa [one_div_one_div,rate m a v l h] at w

end
end Channel.Phases
