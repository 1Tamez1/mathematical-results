import Channel.PlanarMass
import Channel.Statement

/-! A sequence on which the analytic price is exactly one, with strict
slack tending to infinity in the volume and successful stage tests,
but a single message fails even against the volume law. -/
namespace Channel.Planar
open Presentation.Mesh MeasureTheory
noncomputable section

variable {x : ℝ}

lemma powers (t : 1 ≤ x) :
    volumePrice 3 2 (x^2) (1/x^9) = 1/x^12 ∧
    stagePrice 2 1 (x^2) 1 (1/x^9) (1/x^8) 2 = 1/x ∧
    riskPrice 3 2 (x^2) 1 (1/x^9) (1/x^8) = 1 := by
  have a := zero_lt_one.trans_le t
  have v : volumePrice 3 2 (x^2) (1/x^9) = 1/x^12 := by
    rw [volumePrice]
    field_simp
  have e : (1/x^8)^((2:ℝ)⁻¹) = 1/x^4 := by
    rw [show 1/x^8 = (1/x^4)^2 by ring, ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have s : stagePrice 2 1 (x^2) 1 (1/x^9) (1/x^8) 2 = 1/x := by
    rw [stagePrice,exposure,Nat.cast_ofNat,e,one_mul,one_div_one_div,
      max_eq_right (one_le_pow₀ t)]
    norm_num
    field_simp
  refine ⟨v,s,?_⟩
  rw [riskPrice,if_neg (by decide),if_neg (by positivity : 1/x^9 ≠ 0),if_pos (by decide)]
  change price 2 1 (x^2) 1 (1/x^9) (1/x^8) = 1
  have y := best_stage (k:=2) 1 (x^2) 1 (1/x^9) (by decide : 0 < 2)
    (by decide) (by positivity : 0 < 1/x^8)
  rw [s] at y
  rw [price,floorPrice,show 2+1 = (3:ℕ) by decide,v,
    max_eq_left ((div_le_one (by positivity)).mpr (one_le_pow₀ t)),
    max_eq_left (y.trans ((div_le_one a).mpr t))]

lemma example_ok (z : 1584 < x) : Admissible 1 (1/x^2) (1/x^9) (1/x^8) := by
  have a : 1 ≤ x := by linarith
  have b := zero_lt_one.trans_le a
  exact ⟨le_rfl,by positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ a),by positivity,
    (div_le_one (by positivity)).mpr (one_le_pow₀ a),by positivity,
    one_div_le_one_div_of_le (by norm_num)
      ((show 2 ≤ x by linarith).trans (le_self_pow₀ a (by decide : 8 ≠ 0)))⟩

theorem excluded (z : 1584 < x) :
    ¬ UniformBudget 3 2 1 (1/x^2) (1/x^9) (1/x^8) 1 := by
  rintro ⟨C,c⟩
  have a : 1 ≤ x := by linarith
  have b := zero_lt_one.trans_le a
  have e : 1/x^2 ≤ 1/12 := one_div_le_one_div_of_le (by norm_num)
    ((show 12 ≤ x by linarith).trans (le_self_pow₀ a (by decide)))
  have d : 1/x^9 ≤ 1*(1/x^2) := by
    rw [one_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ a (by decide))
  have g := volume (by decide) zero_lt_one (by positivity) e (by positivity) c
  have t := mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ 1/x^9)
  have f := mul_le_mul_of_nonneg_right (mesh_cost zero_lt_one
    (by positivity) (by positivity) d) (by positivity : 0 ≤ 1/x^8)
  have h : (1/2:ℝ)^3*(1/x^9) ≤ 198*(1*(1/x^2))*(1/x^8) := by linarith
  field_simp at h
  linarith

theorem bounded (z : 1584 < x) :
    let M := Mp 3 2 1 (1/x^2) (1/x^9) (1/x^8)
    2 ≤ M ∧ (M:ℝ) ≤ factor 3 2 := by
  have h := example_ok z
  obtain ⟨⟨a,_,b⟩,_⟩ := least_sizes 3 2 h
  have p := powers (show 1 ≤ x by linarith)
  rw [one_div_one_div,p.2.2,mul_one] at b
  refine ⟨?_,b⟩
  have t : 1 ≤ Mp 3 2 1 (1/x^2) (1/x^9) (1/x^8) := by exact_mod_cast a.one
  by_contra! e
  have w : Mp 3 2 1 (1/x^2) (1/x^9) (1/x^8) = 1 := by omega
  rw [w] at a
  exact excluded z (a _ (uniform_prior 3))

end
end Channel.Planar
