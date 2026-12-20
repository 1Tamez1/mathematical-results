import Proof.Draw

/-! Independent restarts, including zero previous trials. The tail sum
is the expected number of trials, counting the successful trial. -/
namespace BD.Draw
open Finset Filter
open scoped Classical
noncomputable section

universe u
variable {A : Type u} (μ : Draw A) (P : A → Prop)

def misses (m : ℕ) :=
  (μ.law.iid (Fin m)).prob (fun w => ∀ i, ¬P (μ.out (w i)))

lemma flag_all {I : Type} [Fintype I] (Q : I → Prop) :
    flag (∀ i, Q i) = ∏ i, flag (Q i) := by
  by_cases q : ∀ i, Q i
  · rw [flag_of _ q]
    exact (prod_eq_one fun i _ => flag_of _ (q i)).symm
  rw [flag_not _ q]
  push Not at q
  obtain ⟨i,h⟩ := q
  exact (prod_eq_zero (mem_univ i) (flag_not _ h)).symm

theorem misses_eq (m : ℕ) : μ.misses P m = (1-μ.prob P)^m := by
  rw [←compl]
  change (∑ w : Fin m → μ.Ω, (∏ i, μ.law.mass (w i)) *
    flag (∀ i, ¬P (μ.out (w i)))) = _
  simp only [flag_all,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (_ : Fin m) (x : μ.Ω) => μ.law.mass x * flag (¬P (μ.out x)))]
  rw [prod_const,card_univ,Fintype.card_fin]
  rfl

lemma no_stall (h : 0 < μ.prob P) : Tendsto (μ.misses P) atTop (nhds 0) := by
  simp_rw [funext (μ.misses_eq P)]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (μ.le_one P))
    (sub_lt_self _ h)

theorem expected (h : 0 < μ.prob P) : HasSum (μ.misses P) (μ.prob P)⁻¹ := by
  rw [funext (μ.misses_eq P)]
  have t := hasSum_geometric_of_lt_one (sub_nonneg.mpr (μ.le_one P)) (sub_lt_self _ h)
  rwa [sub_sub_cancel] at t

theorem expected_bound {K : ℝ} (p : 0 < K) (h : 1/K ≤ μ.prob P) :
    (∑' j, μ.misses P j) ≤ K := by
  rw [(μ.expected P ((one_div_pos.mpr p).trans_le h)).tsum_eq,←one_div]
  exact (one_div_le ((one_div_pos.mpr p).trans_le h) p).mpr h

end
end BD.Draw
