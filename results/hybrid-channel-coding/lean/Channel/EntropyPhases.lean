import Channel.EntropyOrder
import Channel.UniformPowers
import Channel.Plateau

/-! The shared-seed transition on the fine-noise power laws, including
the threshold where a deterministic all-points design suffices again. -/
namespace Channel.Phases
open Filter Topology
noncomputable section

variable {N u ℓ β : ℝ} {k m : ℕ}

def ratio (k m : ℕ) (u ℓ β N : ℝ) :=
  (Mall (k+m) k (N^ℓ) (1/N) (N^(-1-u)):ℝ) /
    Mp (k+m) k (N^ℓ) (1/N) (N^(-1-u)) (N^(-β))

lemma fine_admissible (n : 1 ≤ N) (v : 0 ≤ u) (l : 0 ≤ ℓ) (β : ℝ)
    (w : N^(-β) ≤ (1:ℝ)/2) :
    Admissible (N^ℓ) (1/N) (N^(-1-u)) (N^(-β)) ∧ 0 < N^(-β) := by
  have t := zero_lt_one.trans_le n
  have q : 0 < N^(-β) := by positivity
  rw [show -1-u = -(1+u) by ring]
  exact ⟨path_ok n (by linarith) l q.le w,q⟩

lemma fine_all (k m : ℕ) (n : 1 ≤ N) (v : 0 ≤ u) (l : 0 ≤ ℓ) :
    Order (AllPoints (k+m) k (N^ℓ) (1/N) (N^(-1-u))) (N^(m:ℝ)) (factor (k+m) k) := by
  have b : 0 ≤ 1+u := by linarith
  have g : ((k:ℝ)+m)-k*(1+u) ≤ ↑m := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) v]
  have z := all_scales (k+m) k (path_ok n b l le_rfl (by norm_num))
  rw [show -1-u = -(1+u) by ring]
  rwa [one_div_one_div,full_power _ _ _ _ n,compression_power (Nat.le_add_right k m) b l,
    Nat.cast_add,add_sub_cancel_left,max_eq_left g] at z

theorem divergent (p : 0 < m) (v : 0 < u) (l : 0 ≤ ℓ) (y : 0 < β)
    (b : β < k*(u+ℓ)) : Tendsto (ratio k m u ℓ β) atTop atTop := by
  obtain ⟨j,h⟩ := covered k u ℓ y.le
  let a := max 0 (value k m u ℓ β j)
  have f : a < m := by
    have g := optimal m v.le l h (Nat.succ_pos k) (le_refl _)
    rw [value_tail] at g
    exact lt_of_le_of_ne (max_le (by positivity) g) (mt (uniform_transition p v l h).mp b.not_ge)
  let c := factor (k+m) k
  let d := loss k m
  have z : 0 < c := zero_lt_one.trans_le (factor_one _ _)
  apply tendsto_atTop.mpr
  intro W
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_neg_atTop y).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (tendsto_rpow_atTop (sub_pos.mpr f)).eventually (eventually_ge_atTop (c*(max W 0 * d)))]
    with N n q t
  obtain ⟨c1,b1,_⟩ := (fine_all k m n v.le l).minimum_bounds
  obtain ⟨c2,_,b2⟩ := (varying_sensitivity m n v.le l h q.le).minimum_bounds
  have a2 := zero_lt_one.trans_le c2.one
  have i := zero_lt_one.trans_le n
  have s : 0 < N^a := by positivity
  have w : c*(max W 0 * d)*N^a ≤ N^(m:ℝ) := by
    rw [← le_div_iff₀ s,← Real.rpow_sub i]
    exact t
  rw [ratio,Mp,le_div_iff₀ a2]
  refine (mul_le_mul_of_nonneg_right (le_max_left W 0) a2.le).trans ?_
  refine (mul_le_mul_of_nonneg_left b2 (le_max_right W 0)).trans ?_
  apply le_of_mul_le_mul_left _ z
  simpa only [mul_assoc] using w.trans b1

theorem costly (p : 0 < m) (v : 0 < u) (l : 0 ≤ ℓ) (y : 0 < β)
    (b : β < k*(u+ℓ)) :
    ∀ᶠ N : ℝ in atTop, Tight (k+m) k (N^ℓ) (1/N) (N^(-1-u)) (N^(-β)) := by
  apply entropy_along (g:=divergent p v l y b)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_neg_atTop y).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with N n q
  exact fine_admissible n v.le l β q.le

theorem deterministic (p : 0 < m) (v : 0 < u) (l : 0 ≤ ℓ) (y : 0 < β)
    (b : k*(u+ℓ) ≤ β) (n : 1 ≤ N) (q : N^(-β) ≤ (1:ℝ)/2) :
    let M := Mall (k+m) k (N^ℓ) (1/N) (N^(-1-u))
    AllPoints (k+m) k (N^ℓ) (1/N) (N^(-1-u)) M ∧
    (M:ℝ) ≤ seedCost (k+m) k * Mp (k+m) k (N^ℓ) (1/N) (N^(-1-u)) (N^(-β)) := by
  obtain ⟨j,h⟩ := covered k u ℓ y.le
  obtain ⟨t,_,e⟩ := (fine_all k m n v.le l).minimum_bounds
  have a := (varying_sensitivity m n v.le l h q).minimum_bounds.2.1
  rw [(uniform_transition p v l h).mpr b] at a
  have f := fact_loss (k+m) k
  rw [add_tsub_cancel_left] at f
  refine ⟨t,(e.trans (mul_le_mul_of_nonneg_left a
    (zero_le_one.trans (factor_one _ _)))).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (small_factor _ _) f
    (zero_le_one.trans (loss_one _ _)) (zero_le_one.trans (small_one _ _))) (by positivity)

end
end Channel.Phases
