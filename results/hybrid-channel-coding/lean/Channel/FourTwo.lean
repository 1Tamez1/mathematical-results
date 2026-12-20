import Channel.BitCost
import Channel.ExponentLimit

/-! The four-input, two-output example is on the endpoint k u = r-k.
Here one can see the gap between volume, the optimal code, and ignoring
every transition strip. -/
namespace Channel.Phases
open Filter Topology
noncomputable section

variable {N : ℝ}

lemma middle : Phase 2 1 1 2 :=
  ⟨by decide,by decide,by norm_num,Or.inr (by norm_num)⟩

lemma example_rates (a : 1 ≤ N) :
    volumePrice 4 2 N (1/N^2) = 1 ∧
    stagePrice 2 2 N 1 (1/N^2) (1/N) 1 = N^2 ∧
    stagePrice 2 2 N 1 (1/N^2) (1/N) 2 = N^((3:ℝ)/2) ∧
    riskPrice 4 2 N 1 (1/N^2) (1/N) = N^((3:ℝ)/2) ∧
    allPrice 4 2 N 1 (1/N^2) = N^2 := by
  have t := zero_lt_one.trans_le a
  have d : 0 < 1/N^2 := by positivity
  have u := volume_power 2 2 1 t
  have p := stage_power 2 2 1 a zero_le_one (by decide : 0 < 1) (by decide)
  have q := stage_power 2 2 1 a zero_le_one (by decide : 0 < 2) (by decide)
  have z := price_power 2 a zero_le_one zero_le_one (by norm_num) middle
  have y : N^(-(1:ℝ)-1) = 1/N^2 := by
    rw [show -(1:ℝ)-1 = -((2:ℕ):ℝ) by norm_num,Real.rpow_neg t.le,
      Real.rpow_natCast,one_div]
  have x : N^(-(1:ℝ)) = 1/N := by rw [Real.rpow_neg t.le,Real.rpow_one,one_div]
  have i : exponent 2 2 1 1 1 = ((2:ℕ):ℝ) := by norm_num [exponent]
  have j : exponent 2 2 1 1 2 = (3:ℝ)/2 := by norm_num [exponent]
  rw [y,mul_one,sub_self,Real.rpow_zero] at u
  rw [y,x,i,Real.rpow_natCast] at p
  rw [y,x,j] at q z
  refine ⟨u,p,q,?_,?_⟩
  · rw [riskPrice,if_neg (by decide),if_neg d.ne',if_pos (by decide)]
    exact z
  have g : 1/N^2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ a)
  change allPrice (2+2) 2 N 1 (1/N^2) = _
  rw [allPrice_reduced 2 2 t.le d.le g le_rfl,floorPrice,u,max_self,
    max_eq_right (one_le_pow₀ a)]

theorem four_two (b : 2 ≤ N) :
    Order (Domain.Everywhere 4 2 1 (1/N) (1/N^2)) (N^2) (factor 4 2) ∧
    Order (Domain.ForEveryLaw 4 2 1 (1/N) (1/N^2) (1/N)) (N^((3:ℝ)/2)) (factor 4 2) ∧
    Order (Domain.Budget (Domain.volumeLaw 4) 2 1 (1/N) (1/N^2) (1/N))
      (N^((3:ℝ)/2)) (factor 4 2) := by
  have n : 1 ≤ N := by linarith
  have t := zero_lt_one.trans_le n
  have h : Admissible 1 (1/N) (1/N^2) (1/N) :=
    ⟨le_rfl,by positivity,(div_le_one t).mpr n,by positivity,
      (div_le_one (by positivity)).mpr (one_le_pow₀ n),by positivity,
      one_div_le_one_div_of_le (by norm_num) b⟩
  have w := And.intro (all_scales 4 2 h) (risk_scales 4 2 h)
  obtain ⟨_,_,_,x,y⟩ := example_rates n
  rw [one_div_one_div,x,y] at w
  rw [show Domain.Everywhere 4 2 1 (1/N) (1/N^2) = AllPoints 4 2 1 (1/N) (1/N^2)
      from funext fun _ => propext (Domain.everywhere_iff zero_le_one h.acc.le h.noise),
    show Domain.ForEveryLaw 4 2 1 (1/N) (1/N^2) (1/N) = Worst 4 2 1 (1/N) (1/N^2) (1/N)
      from funext fun _ => propext (Domain.every_law_iff zero_le_one h.acc.le h.noise),
    show Domain.Budget (Domain.volumeLaw 4) 2 1 (1/N) (1/N^2) (1/N) =
        UniformBudget 4 2 1 (1/N) (1/N^2) (1/N)
      from funext fun _ => propext (Domain.volume_iff h)]
  exact w

theorem example_limit :
    Tendsto (fun N : ℝ => Real.log (Mp 4 2 1 (1/N) (1/N^2) (1/N)) / Real.log N)
      atTop (𝓝 ((3:ℝ)/2)) := by
  apply log_limit (A:=fun N : ℝ => Worst 4 2 1 (1/N) (1/N^2) (1/N)) (factor_one 4 2)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with N b
  have h := (four_two b).2.1
  rwa [show Worst 4 2 1 (1/N) (1/N^2) (1/N) =
      Domain.ForEveryLaw 4 2 1 (1/N) (1/N^2) (1/N) from funext fun _ =>
        propext (Domain.every_law_iff zero_le_one (by positivity) (by positivity)).symm]

end
end Channel.Phases
