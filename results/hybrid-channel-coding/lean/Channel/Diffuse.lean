import Channel.FiniteSeed
import Channel.NullShift

/-! Noiseless two-coordinate public recovery. A continuously chosen
shift has no atom on any wall for any given input. Both the encoder
and the inverse ray table are jointly Borel in the shift. -/
namespace Channel.Ray
open Presentation.Mesh MeasureTheory Query
open scoped Classical
noncomputable section

variable {r n : ℕ} {L ε p : ℝ}

lemma corner_borel (n r : ℕ) :
    Measurable (fun z : ℝ × Label r => corner n z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  have v : Measurable (fun z : ℝ × Label r => (z.2 i:ℝ)) :=
    (show Measurable (fun x : ℤ => (x:ℝ)) from Measurable.of_discrete).comp
      ((measurable_pi_apply i).comp measurable_snd)
  exact (v.sub measurable_fst).div_const _

lemma moving_table (n r : ℕ) :
    Measurable (fun z : ℝ × ℝ => inverseTable mark (corner (r:=r) n z.1) z.2) := by
  let f : Label r → ℝ := mark
  let t (y : ℝ) : Label r := inverseTable f id y
  let A (z : ℝ × ℝ) := corner n z.1 (t z.2)
  have b : Measurable A := (corner_borel n r).comp
    (measurable_fst.prodMk ((inverseTable_borel f id).comp measurable_snd))
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' Set.range f
  have m : MeasurableSet S := measurable_snd (Set.countable_range f).measurableSet
  have eq : (fun z : ℝ × ℝ => inverseTable f (corner n z.1) z.2) =
      S.piecewise A (fun _ => 0) := by
    funext z
    by_cases h : z ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
      obtain ⟨i,u⟩ := h
      change f i = z.2 at u
      change inverseTable f _ _ = corner n z.1 (inverseTable f id z.2)
      rw [← u,inverseTable_hit _ (show Function.Injective f from mark_inj),
        inverseTable_hit _ (show Function.Injective f from mark_inj)]
      rfl
    rw [Set.piecewise_eq_of_notMem _ _ _ h,inverseTable,
      dif_neg (show ¬ ∃ i, f i = z.2 from h)]
  exact eq.symm ▸ b.piecewise m measurable_const

lemma label_joint (n r : ℕ) : Measurable (fun z : ℝ × Vec r => label n z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  have h : Continuous (fun z : ℝ × Vec r => phaseAt n z.1 z.2 i) := by unfold phaseAt; fun_prop
  exact h.measurable.floor

variable [Nonempty (Fin r)]

lemma height_joint (n r : ℕ) [Nonempty (Fin r)] :
    Measurable (fun z : ℝ × Vec r => height n z.1 z.2) := by
  apply measurable_of_Iic
  intro t
  have e : (fun z : ℝ × Vec r => height n z.1 z.2) ⁻¹' Set.Iic t =
      ⋃ i, {z : ℝ × Vec r | gap n z.1 z.2 i ≤ t} := by
    ext z
    exact ⟨fun h => Set.mem_iUnion.mpr ⟨nearest n z.1 z.2,h⟩,fun h => by
      obtain ⟨i,q⟩ := Set.mem_iUnion.mp h
      exact (height_le _ _ _ i).trans q⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => measurableSet_le
    (Modulus.gap_measurable n i) measurable_const

lemma tent_joint (n : ℕ) (c : ℝ) :
    Measurable (fun z : ℝ × Vec r => tent n z.1 c z.2) := by
  have t : Measurable (mark (ι:=Label r)) := Measurable.of_discrete
  exact ((measurable_const (a:=c)).min (height_joint n r)).mul (t.comp (label_joint n r))

omit [Nonempty (Fin r)] in
lemma joint_analog {k M : ℕ} (F : ℝ → RealCode r k M L)
    (q : Measurable (fun z : ℝ × Vec r => (F z.1).analog z.2)) :
    Measurable (fun z : ℝ × Vec r => (F z.1).analog (clip z.2)) :=
  q.comp (measurable_fst.prodMk (Query.clip_meas.comp measurable_snd))

lemma pair_signal (u : 0 < n) (l : 1 ≤ L) :
    Measurable (fun z : ℝ × Vec r => (pair r z.1 u l).analog z.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases e : i = 0
  · simp only [pair,e,if_true]
    exact height_joint n r
  simp only [pair,if_neg e]
  exact tent_joint n 1

lemma pair_table (u : 0 < n) (l : 1 ≤ L) :
    Measurable (fun z : ℝ × Fin 1 × Vec 2 => (pair r z.1 u l).decode z.2.1 z.2.2) := by
  have v (i : Fin 2) : Measurable (fun z : ℝ × Fin 1 × Vec 2 => z.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have f : Measurable (fun z : ℝ × Fin 1 × Vec 2 => (z.1,z.2.2 1/z.2.2 0)) :=
    measurable_fst.prodMk ((v 1).div (v 0))
  simpa only [Function.comp_def,pair] using (moving_table n r).comp f

lemma pair_joint (u : 0 < n) (l : 1 ≤ L) :
    Joint (fun a : ℝ => pair r a u l) :=
  ⟨joint_analog (fun a => pair r a u l) (pair_signal u l),measurable_const,pair_table u l⟩

def shiftLaw : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

lemma shift_prob : IsProbabilityMeasure shiftLaw := by
  constructor
  simp [shiftLaw]

lemma diffuse_works (u : 0 < n) (l : 1 ≤ L) (y : 1 ≤ n*ε) (q : 0 ≤ p) :
    Actual (fun a : ℝ => pair r a u l) shiftLaw ε 0 p := by
  intro x _
  have g : ∀ᵐ a : ℝ ∂volume, ∀ i, gap n a x i ∉ ({0} : Set ℝ) :=
    ae_all_iff.mpr fun i => Modulus.gap_null u (measure_singleton 0) x i
  have h : ∀ᵐ a ∂shiftLaw, (pair r a u l).Good ε 0 x := by
    filter_upwards [ae_restrict_of_ae g] with a v
    exact pair_good u l y (lt_of_le_of_ne (height_box u a x).1
      (Ne.symm (show height n a x ≠ 0 from v (nearest n a x))))
  rw [Measure.real,ae_iff.mp h,ENNReal.toReal_zero]
  exact q

omit [Nonempty (Fin r)] in
theorem diffuse (r : ℕ) (u : 0 < ε) (v : ε ≤ 1) (l : 1 ≤ L) (q : 0 ≤ p) :
    Lottery r 2 L ε 0 p 1 := by
  rcases Nat.eq_zero_or_pos r with z|z
  · subst r
    exact (no_input _ _ _ l).lottery (zero_le_one.trans l) q
  haveI : Nonempty (Fin r) := ⟨⟨0,z⟩⟩
  obtain ⟨n,y,_⟩ := levels_bounds u v
  exact ⟨ℝ,inferInstance,inferInstance,shiftLaw,_,shift_prob,pair_joint n l,diffuse_works n l y q⟩

end
end Channel.Ray
