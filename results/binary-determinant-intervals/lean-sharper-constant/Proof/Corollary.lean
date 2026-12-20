import Proof.Distance
import Proof.OrderGaps

/-! Theorem C from a quantitative supply of Hadamard orders. This
file separates the literature input from the reduction. -/
namespace BD
open Real Filter
noncomputable section

def DenseOrders (a : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n →
    ∃ h : ℕ, HadamardOrder h ∧ 0 < h ∧ h ≤ n ∧
      (n:ℝ)-h ≤ K * (n:ℝ)^a

lemma dense_of_livinskyi (ext : Livinskyi) : DenseOrders (1/6) :=
  ⟨8192,by norm_num,fun _ => nearest_order ext⟩

theorem DenseOrders.comparison {a : ℝ} (orders : DenseOrders a) (ha : 0 < a) :
    (fun n : ℕ => log (H n) - log (bStar n)) =O[atTop] (fun n => (n:ℝ)^a) := by
  obtain ⟨K,p,h⟩ := orders
  have sm := (isLittleO_log_rpow_rpow_atTop 2 ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply Asymptotics.IsBigO.of_bound (2*K*2^a+gapConstant)
  filter_upwards [eventually_ge_atTop 2, sm.def zero_lt_one] with n hn small
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have dn : 0 ≤ (n:ℝ)^a := by positivity
  obtain ⟨j,o,pj,lj,d⟩ := h (n+1) (by omega)
  obtain ⟨nn,le⟩ := distance_bound hn o pj lj
  simp only [Function.comp_apply,Real.rpow_two,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (log (n:ℝ))),abs_of_nonneg dn,one_mul] at small
  rw [Nat.cast_add,Nat.cast_one] at d
  have pow := rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)+1)
    (show (n:ℝ)+1 ≤ 2*n by linarith) ha.le
  rw [Real.mul_rpow (by norm_num) (by positivity)] at pow
  have cp : 0 ≤ gapConstant := by unfold gapConstant; linarith [transfer_pos]
  simp only [Real.norm_eq_abs,abs_of_nonneg nn,abs_of_nonneg dn]
  linarith only [le,d,mul_le_mul_of_nonneg_left pow p.le,
    mul_le_mul_of_nonneg_left small cp]

theorem corollary_of_livinskyi (ext : Livinskyi) :
    (fun n : ℕ => log (H n) - log (bStar n)) =O[atTop]
      (fun n => (n:ℝ)^((1:ℝ)/6)) :=
  (dense_of_livinskyi ext).comparison (by norm_num)

end
end BD
