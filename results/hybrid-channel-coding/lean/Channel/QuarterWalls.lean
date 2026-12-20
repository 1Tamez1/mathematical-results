import Channel.QuarterSignal

/-! At a middle reading the neutral cells include all relevant wall
points except possibly at a single seed, even for atomic priors. -/
namespace Channel.Quarter
open MeasureTheory Presentation.Mesh Finset Channel.ScalarPlan
open scoped Classical
noncomputable section

variable {t : ℝ} {x : Vec 3}

lemma average_inside (t : ℝ) (x : Vec 3) :
    min (x 1) (x 2) ≤ average t x ∧ average t x ≤ max (x 1) (x 2) := by
  obtain ⟨u,v⟩ := mix_range t
  unfold average
  constructor
  · linarith [mul_le_mul_of_nonneg_left (min_le_left (x 1) (x 2)) (sub_nonneg.mpr v),
      mul_le_mul_of_nonneg_left (min_le_right (x 1) (x 2)) u]
  linarith [mul_le_mul_of_nonneg_left (le_max_left (x 1) (x 2)) (sub_nonneg.mpr v),
    mul_le_mul_of_nonneg_left (le_max_right (x 1) (x 2)) u]

lemma Reg.center (h : Reg t x) (q : signal t x = 1/2) :
    (x 1 ≤ 1/2 ∧ 1/2 ≤ x 2) ∨ (x 0 ≤ 1/2 ∧ 1/2 ≤ x 1 ∧ x 2 ≤ 1/2) := by
  rcases lt_trichotomy (average t x) (1/2) with g|g|g
  · have u := min_lt_iff.mp ((average_inside t x).1.trans_lt g)
    rcases lt_or_ge (x 2) (1/2) with s|s
    · have a : ¬ (x 1 < 1/2 ∨ 1/2 < x 0) := fun b =>
        q.not_lt (below.mpr ⟨s,b,g⟩)
      exact Or.inr ⟨le_of_not_gt (fun b => a (.inr b)),le_of_not_gt (fun b => a (.inl b)),s.le⟩
    exact Or.inl ⟨(u.resolve_right s.not_gt).le,s⟩
  · have r := h.resolve_right (not_not.mpr g)
    rw [average,r] at g
    have e : x 2 = 1/2 := by linarith
    exact Or.inl ⟨(r.trans e).le,e.ge⟩
  have u := lt_max_iff.mp (g.trans_le (average_inside t x).2)
  rcases lt_or_ge (1/2) (x 1) with s|s
  · have a : ¬ (1/2 < x 2 ∨ 1/2 < x 0) := fun b =>
      q.not_gt (above.mpr ⟨s,b,g⟩)
    exact Or.inr ⟨le_of_not_gt (fun b => a (.inr b)),s.le,le_of_not_gt (fun b => a (.inl b))⟩
  exact Or.inl ⟨s,(u.resolve_left s.not_gt).le⟩

end
end Channel.Quarter
