import Channel.StairDust

/-! A common random shift avoids the exceptional height set. The map
from the shift to one coordinate distance is piecewise affine with
nonzero slope. This works even for purely atomic source laws. -/
namespace Channel.Modulus
open MeasureTheory Presentation.Mesh Ray Fold
open scoped Classical
noncomputable section

variable {E : Set ℝ} {μ : Measure (Vec 1)} {n r : ℕ}

lemma affine_null (e : volume E = 0) (a b : ℝ) :
    volume ((fun t => a + b*t) '' E) = 0 := by
  have v : LipschitzOnWith ⟨|b|,abs_nonneg _⟩ (fun t => a + b*t) E := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    change dist (a+b*x) (a+b*y) ≤ |b| * dist x y
    rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  have g := v.hausdorffMeasure_image_le zero_le_one
  rw [hausdorffMeasure_real,e,mul_zero] at g
  exact nonpos_iff_eq_zero.mp g

lemma gap_null (u : 0 < n) (e : volume E = 0) (x : Vec r) (i : Fin r) :
    ∀ᵐ a : ℝ ∂volume, gap n a x i ∉ E := by
  let F (j : ℤ) := (fun t => ((j:ℝ)-n*x i) + n*t) '' E
  let G (j : ℤ) := (fun t => ((j:ℝ)+1-n*x i) + (-(n:ℝ))*t) '' E
  have v : volume (⋃ j, F j ∪ G j) = 0 :=
    measure_iUnion_null fun _ => measure_union_null (affine_null e _ _) (affine_null e _ _)
  rw [ae_iff]
  refine measure_mono_null ?_ v
  intro a h
  have m : gap n a x i ∈ E := not_not.mp h
  let y := phaseAt n a x i
  have f : (n:ℝ)*gap n a x i = wave y :=
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
  have g := Int.fract_add_floor y
  have b : y = n*x i + a := rfl
  apply Set.mem_iUnion.mpr
  refine ⟨⌊y⌋,?_⟩
  rcases le_total (Int.fract y) (1-Int.fract y) with l|l
  · rw [wave,min_eq_left l] at f
    exact Or.inl ⟨_,m,by linarith⟩
  rw [wave,min_eq_right l] at f
  exact Or.inr ⟨_,m,by linarith⟩

lemma gap_measurable (n : ℕ) (i : Fin r) :
    Measurable (fun y : ℝ × Vec r => gap n y.1 y.2 i) := by
  have g : Measurable (fun y : ℝ × Vec r => phaseAt n y.1 y.2 i) :=
    (show Continuous (fun y : ℝ × Vec r => phaseAt n y.1 y.2 i) by
      unfold phaseAt; fun_prop).measurable
  have w := (show Measurable (Int.fract : ℝ → ℝ) from measurable_fract).comp g
  exact (w.min (measurable_const.sub w)).div_const _

lemma shift_null (u : 0 < n) (b : MeasurableSet E) (e : volume E = 0)
    (μ : Measure (Vec r)) [IsFiniteMeasure μ] [Nonempty (Fin r)] :
    ∃ a : ℝ, μ {x | height n a x ∈ E} = 0 := by
  have g (i : Fin r) : ∀ᵐ a : ℝ ∂volume, ∀ᵐ x ∂μ, gap n a x i ∉ E := by
    have q : MeasurableSet {y : ℝ × Vec r | gap n y.1 y.2 i ∉ E} :=
      (gap_measurable n i) b.compl
    exact (Measure.ae_ae_comm (p:=fun a x => gap n a x i ∉ E) q).mpr
      (ae_of_all _ fun x => gap_null u e x i)
  obtain ⟨a,v⟩ := (ae_all_iff.mpr g).exists
  have m : ∀ᵐ x ∂μ, height n a x ∉ E :=
    (ae_all_iff.mpr v).mono fun x h => h (nearest n a x)
  exact ⟨a,by simpa only [ae_iff,not_not] using m⟩

end
end Channel.Modulus

