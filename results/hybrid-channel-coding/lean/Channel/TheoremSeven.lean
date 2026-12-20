import Channel.ModSingular
import Channel.Scale
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Theorem 7 and its Hölder specialization. -/
namespace Channel.Modulus
open MeasureTheory Presentation.Mesh Filter Set
open scoped Classical Topology
noncomputable section

variable {ω : ℝ → ℝ} {a ε : ℝ}

theorem theorem_seven (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ω, Shape ω → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (∀ δ p : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ p → p ≤ 1/2 →
      Order (Worst (1+m) ω ε δ p) (rate m ω ε δ p) D ∧
      Order (Uniform (1+m) ω ε δ p) (rate m ω ε δ p) D ∧
      stage ω ε δ p = if p = 0 then 1 else min 1 (δ / ω (p / (1/ε)))) ∧
    (FiniteSlope ω ∨ Steep ω) ∧
    (FiniteSlope ω →
      Order (Worst (1+m) ω ε 0 0) ((1/ε)^m) D ∧
      Order (Uniform (1+m) ω ε 0 0) ((1/ε)^m) D) ∧
    (Steep ω → Worst (1+m) ω ε 0 0 1 ∧ size (1+m) ω ε 0 0 = 1) ∧
    (∀ p : ℝ, 0 < p → Worst (1+m) ω ε 0 p 1 ∧ size (1+m) ω ε 0 p = 1) := by
  refine ⟨max (factor m) (scalarFactor m),
    ((lower_const m).trans (le_max_left _ _)).trans (le_max_left _ _),?_⟩
  intro ω s ε u v
  refine ⟨?_,dichotomy s,?_,fun g => infinite_zero s g _ u v le_rfl,
    fun _ e => positive_exception s _ u v e⟩
  · intro δ p d dd b e
    obtain ⟨w,z⟩ := positive s m u v d dd b e
    have q := zero_le_one.trans (rate_ge m ω ε δ p)
    exact ⟨w.grow q (le_max_left _ _),z.grow q (le_max_left _ _),
      stage_exact s u v d b (by linarith)⟩
  intro g
  obtain ⟨w,z⟩ := finite_zero s g m u v
  exact ⟨w.grow (by positivity) (le_max_right _ _),z.grow (by positivity) (le_max_right _ _)⟩

lemma holder_shape (h : 0 < a) (l : a < 1) : Shape (fun x : ℝ => x^a) := by
  refine ⟨Real.zero_rpow h.ne',fun x hx y _ g => Real.rpow_le_rpow hx.1 g h.le,
    (Real.continuous_rpow_const h.le).continuousOn,
    (Real.concaveOn_rpow h.le l.le).subset (fun _ hx => hx.1) (convex_Icc _ _),?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with z|z
  · subst t
    exact (Real.zero_rpow h.ne').symm.le
  have v := Real.rpow_le_rpow_of_exponent_ge z ht.2 l.le
  rwa [Real.rpow_one] at v

lemma holder_steep (l : a < 1) : Steep (fun x : ℝ => x^a) := by
  have g := (tendsto_rpow_atTop (sub_pos.mpr l)).comp
    (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  refine g.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have v : 0 < x := hx
  change (x⁻¹)^(1-a) = x^a/x
  rw [Real.inv_rpow v.le,Real.rpow_sub v,Real.rpow_one,inv_div]

theorem holder_one (h : 0 < a) (l : a < 1) (r : ℕ) (u : 0 < ε) (v : ε ≤ 1) :
    Worst r (fun x : ℝ => x^a) ε 0 0 1 ∧ size r (fun x : ℝ => x^a) ε 0 0 = 1 :=
  infinite_zero (holder_shape h l) (holder_steep l) r u v le_rfl

end
end Channel.Modulus

