import Channel.QuarterTable

/-! A pointwise probability-one strategy for the quarter threshold.
The same three message tables serve all real seeds and laws. -/
namespace Channel.Quarter
open MeasureTheory Presentation.Mesh Finset Channel.ScalarPlan
open scoped Classical
noncomputable section

variable {L : ℝ}

lemma choice : ∃ m : ℝ × Vec 3 → Fin 3, Measurable m ∧
    ∀ t x, Cube x → Reg t x → Within (1/4) x (read (m (t,x)) (signal t x)) := by
  let S (i : Fin 3) := {z : ℝ × Vec 3 | Within (1/4) z.2 (read i (signal z.1 z.2))}
  have s (i) : MeasurableSet (S i) := by
    simp only [S,within_dist (by norm_num : (0:ℝ) ≤ 1/4)]
    exact measurableSet_le (measurable_snd.dist ((read_borel i).comp joint_signal)) measurable_const
  obtain ⟨m,b,v⟩ := Query.label_exists S s
  let e := (Fintype.equivFin (Fin 3)).symm
  exact ⟨e ∘ m,(show Measurable e from Measurable.of_discrete).comp b,
    fun t x u a => v (t,x) (found u a)⟩

theorem realize (l : 1 ≤ L) :
    ∃ C : ℝ → RealCode 3 1 3 L, Joint C ∧ Actual C Ray.shiftLaw (1/4) 0 0 ∧
      (∀ s t, (C s).decode = (C t).decode) ∧
        ∀ x, Cube x → ∀ t, Reg t x → (C t).Good (1/4) 0 x := by
  obtain ⟨m,w,d⟩ := choice
  let C (t : ℝ) : RealCode 3 1 3 L := {
    analog := fun x _ => signal t x
    digital := fun x => m (t,x)
    decode := fun i z => read i (z 0)
    bounded := fun v _ => in_range t v
    lip := by
      intro x y b _ _ i q _
      have e := le_mul_of_one_le_left i l
      have f : Within b y x := fun j => (q j).symm
      exact ⟨(smooth t i q).trans (add_le_add le_rfl e),
        (smooth t i f).trans (add_le_add le_rfl e)⟩ }
  have works (x : Vec 3) (b : Cube x) (t : ℝ) (q : Reg t x) :
      (C t).Good (1/4) 0 x := by
    intro z b'
    rw [← dist_le_zero.mp ((within_dist le_rfl).mp b')]
    exact d _ _ b q
  refine ⟨C,⟨?_,w,?_⟩,?_,fun _ _ => rfl,works⟩
  · apply Ray.joint_analog
    exact measurable_pi_lambda _ (fun _ => joint_signal)
  · have z : Measurable (fun t : Fin 3 × Vec 1 => read t.1 (t.2 0)) :=
      measurable_from_prod_countable_right (fun i => (read_borel i).comp (measurable_pi_apply 0))
    exact z.comp measurable_snd
  intro x b
  have z : ∀ᵐ t ∂Ray.shiftLaw, (C t).Good (1/4) 0 x := (regular x).mono (works x b)
  rw [Measure.real,ae_iff.mp z,ENNReal.toReal_zero]

theorem lottery (l : 1 ≤ L) : Lottery 3 1 L (1/4) 0 0 3 := by
  obtain ⟨C,h,w,_⟩ := realize l
  exact ⟨ℝ,inferInstance,inferInstance,_,C,Ray.shift_prob,h,w⟩

end
end Channel.Quarter
