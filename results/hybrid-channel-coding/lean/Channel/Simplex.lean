import Channel.UniformTransfer

/-! Full uniform-simplex lower bounds. The code need only succeed for
the normalized volume law on the whole simplex. -/
namespace Channel.Simplex
open Presentation.Mesh MeasureTheory Query
open scoped Classical
noncomputable section

variable {r k M : ℕ} {L ε δ p : ℝ}

def uniformLoss (r k : ℕ) :=
  max (loss r k) ((stretch r)^(r+k) * ((r+1:ℝ)^r * (factor r k * count r)))

lemma lower_uniform (h : Admissible L ε δ p) (g : Fixed (task r) (law r) k L ε δ p M) :
    riskPrice r k (1/ε) L δ p ≤ uniformLoss r k * M := by
  have v := zero_le_one.trans h.slope
  have t := stretch_one r
  have z := stretch_pos r
  have u := h.acc
  have b := h.noise
  have a : 0 < min 1 ((r+1:ℝ)*ε) := lt_min zero_lt_one (by positivity)
  have f : Admissible L (min 1 ((r+1:ℝ)*ε)) (δ / stretch r) p :=
    ⟨h.slope,a,min_le_left _ _,by positivity,(div_le_one z).mpr (h.bounded.trans t),h.risk,h.half⟩
  have c := (risk_scales r k f).2.1 _ (pull_law v u.le h.noise g)
  have w : 1/ε ≤ (r+1:ℝ) * (1 / min 1 ((r+1:ℝ)*ε)) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ u a,one_mul]
    exact min_le_right _ _
  have s := risk_scalable r k v f.noise h.risk (by positivity) (by positivity) (by simp) w
  have e := risk_shrink r k (show 0 ≤ 1/ε by positivity) v h.noise h.risk t
  refine e.trans ((mul_le_mul_of_nonneg_left (s.trans
    (mul_le_mul_of_nonneg_left c (by positivity))) (by positivity)).trans ?_)
  rw [Nat.cast_mul,← mul_assoc (factor r k),← mul_assoc,← mul_assoc,
    mul_assoc ((stretch r)^(r+k)) ((r+1:ℝ)^r) (factor r k * _)]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem uniform_simplex (r k : ℕ) :
    Comparable (task r) r k (law r) (uniformLoss r k) := by
  have b : loss r k ≤ uniformLoss r k := le_max_left _ _
  have z := simplex_orders r k
  refine ⟨z.1.trans b,law_prior r,fun L ε δ p h => ?_⟩
  have q := zero_le_one.trans (risk_one r k ((one_le_div h.acc).mpr h.coarse) L δ p)
  obtain ⟨u,v,_⟩ := z.2.2 _ _ _ _ h
  have w := v.grow q b
  refine ⟨u.grow (zero_le_one.trans (Fold.all_one _ _ _ _ _)) b,w,
    fun _ g => lower_uniform h g,?_⟩
  obtain ⟨M,g,t⟩ := w.2
  exact ⟨M,g _ (law_prior r),t⟩

end
end Channel.Simplex
