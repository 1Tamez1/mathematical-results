import Channel.ModLottery
import Channel.ModSingular
import Channel.Diffuse

/-! The continuous public shift works for every fixed point when the
right slope is infinite. Its decoder is jointly Borel even at the walls. -/
namespace Channel.Modulus
open MeasureTheory Presentation.Mesh Ray
open scoped Classical
noncomputable section

variable {ω : ℝ → ℝ} {n r : ℕ} {ε p : ℝ}

namespace Lengths

lemma moving_levels (b : Divider) (n r : ℕ) :
    Measurable (fun z : ℝ × ℝ =>
      inverseTable b.stamp (fun t : Label r × ↥palette => corner n z.1 t.1) z.2) := by
  let f := b.stamp (ι:=Label r)
  let t (u : ℝ) := inverseTable f Prod.fst u
  let A (z : ℝ × ℝ) := corner n z.1 (t z.2)
  have a : Measurable A := (corner_borel n r).comp
    (measurable_fst.prodMk ((inverseTable_borel f Prod.fst).comp measurable_snd))
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' Set.range f
  have e : MeasurableSet S := measurable_snd (Set.countable_range f).measurableSet
  have same : (fun z : ℝ × ℝ =>
      inverseTable f (fun w : Label r × ↥palette => corner n z.1 w.1) z.2) =
      S.piecewise A (fun _ => 0) := by
    funext z
    by_cases h : z ∈ S
    · obtain ⟨i,u⟩ := h
      rw [Set.piecewise_eq_of_mem _ _ _ (show z ∈ S from ⟨i,u⟩)]
      change f i = z.2 at u
      unfold A t
      rw [← u,inverseTable_hit _ b.stamp_injective,inverseTable_hit _ b.stamp_injective]
    rw [Set.piecewise_eq_of_notMem _ _ _ h,inverseTable,
      dif_neg (show ¬ ∃ i, f i = z.2 from h)]
  exact same.symm ▸ a.piecewise e measurable_const

variable (A : Lengths ω) (b : Divider) [Nonempty (Fin r)]

lemma singular_joint (s : Shape ω) (u : 0 < n) :
    Joint (fun a => A.singular b r s u a) := by
  refine ⟨?_,measurable_const,?_⟩
  · have m : Measurable (b.size (ι:=Label r)) := Measurable.of_discrete
    have e : Measurable (fun z : ℝ × Vec r => A.report b n z.1 z.2) :=
      (m.comp (label_joint n r)).mul (A.sorted.measurable.comp (height_joint n r))
    have h : Measurable (fun z : ℝ × Vec r => (z.1,Query.clip z.2)) :=
      measurable_fst.prodMk (Query.clip_meas.comp measurable_snd)
    change Measurable (fun z : ℝ × Vec r => fun _ : Fin 1 => A.report b n z.1 (Query.clip z.2))
    have w : Measurable (fun z : ℝ × Vec r => A.report b n z.1 (Query.clip z.2)) := by
      simpa only [Function.comp_def] using e.comp h
    apply measurable_pi_lambda
    intro i
    exact w
  have g : Measurable (fun z : ℝ × Fin 1 × Vec 1 => z.2.2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)
  change Measurable (fun z : ℝ × Fin 1 × Vec 1 =>
    inverseTable b.stamp (fun t : Label r × ↥palette => corner n z.1 t.1) (z.2.2 0))
  simpa only [Function.comp_def] using (moving_levels b n r).comp (measurable_fst.prodMk g)

lemma singular_actual (s : Shape ω) (v : Steep ω) (u : 0 < n) (t : 1 ≤ n*ε) (q : 0 ≤ p) :
    Actual (fun a => A.singular b r s u a) shiftLaw ε 0 p := by
  intro x _
  have g : ∀ᵐ a : ℝ ∂volume, ∀ i, gap n a x i ∉ A.dust :=
    ae_all_iff.mpr fun i => gap_null u (A.dust_null s v) x i
  have h : ∀ᵐ a : ℝ ∂shiftLaw, (A.singular b r s u a).Good ε 0 x := by
    filter_upwards [ae_restrict_of_ae g] with a e
    exact A.signal_good b s u t (e (nearest n a x))
  rw [Measure.real,ae_iff.mp h,ENNReal.toReal_zero]
  exact q

end Lengths

theorem public_singular (s : Shape ω) (v : Steep ω) (r : ℕ)
    (u : 0 < ε) (e : ε ≤ 1) (q : 0 ≤ p) :
    Lottery r ω ε 0 p 1 := by
  rcases Nat.eq_zero_or_pos r with z|z
  · subst r
    exact (flat_shared s ((no_input 1 _ _ le_rfl).shared q)).lottery s
  haveI : Nonempty (Fin r) := ⟨⟨0,z⟩⟩
  obtain ⟨A⟩ := lengths_exist s
  obtain ⟨b⟩ := divider_exists
  obtain ⟨a,y,_⟩ := levels_bounds u e
  exact ⟨ℝ,inferInstance,inferInstance,shiftLaw,_,shift_prob,A.singular_joint b s a,
    A.singular_actual b s v a y q⟩

end
end Channel.Modulus
