import Channel.ScalarWitness

/-! Extract the two finite tests. All points handle the endpoint
levels directly. At full volume a shift makes all vertices good, and
one can select each open cut away from a single null set. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

variable {r n M : ℕ} {ε L : ℝ} {exactly : Bool} {F : Node r n → ℝ}

lemma from_vertices (C : RealCode r 1 M L) (u : 0 ≤ ε) (l : 0 ≤ L)
    {b : ℕ} (q : 2*ε < (b:ℝ)/(n*b+1:ℕ)) {w : Vec r} (v : w ∈ little (n*b) r)
    {E : Set (Vec r)} (g : ∀ x ∈ little 0 r, x ∉ E → C.Good ε 0 x)
    (j : ∀ a : Grid r (n*b+1), vertex w a ∉ E)
    (k : ∀ a c : Grid r (n*b+1), ∀ᵐ s : ℝ ∂volume, chord w a c s ∉ E)
    (h : exactly = true → E = ∅) : Plan exactly r n M := by
  let F : Node r n → ℝ := samples C w b
  have B : ∀ x, F x ∈ Set.Icc (0:ℝ) 1 :=
    fun a => C.bounded (unit_cube (vertex_in (a:=site b a) v)) 0
  refine ⟨F,B,fun t => ?_⟩
  by_cases f : exactly = true
  · have z : ∀ i j : Grid r (n*b+1), t ∉ badLevels C E w i j := by
      rw [h f]
      simp [badLevels]
    obtain ⟨D,o⟩ := hit_table C u l q v g z
    exact ⟨D,fun a c p => o a c p.1 p.2.1⟩
  by_cases z : t ∈ Set.range F
  · obtain ⟨D,y⟩ := tie_table C u q (fun a => g _ (vertex_in v) (j _)) t
    refine ⟨D,fun a c p => ?_⟩
    have e := (p.2.2.resolve_left f).resolve_right (not_not.mpr z)
    subst c
    obtain ⟨i,H⟩ := y _ (le_antisymm p.1 p.2.1)
    exact ⟨i,by rw [H]; exact fun _ => Or.inl ⟨le_rfl,le_rfl⟩⟩
  let Z := ⋃ i : Grid r (n*b+1), ⋃ j : Grid r (n*b+1), badLevels C E w i j
  have hz : volume Z = 0 := measure_iUnion_null (fun i =>
    measure_iUnion_null (fun j => chord_null C l v (k i j)))
  obtain ⟨s,a,e⟩ := avoid F hz z
  have y (i j : Grid r (n*b+1)) : s ∉ badLevels C E w i j :=
    fun z => a (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,z⟩⟩)
  obtain ⟨D,o⟩ := hit_table C u l q v g y
  exact ⟨D,fun i j t => o _ _ (e i j t.1 t.2.1).1 (e i j t.1 t.2.1).2⟩

theorem all_plan (u : 0 ≤ ε) (l : 0 ≤ L) (a : (n:ℝ)*(2*ε) < 1)
    (v : AllPoints r 1 L ε 0 M) : Plan true r n M := by
  obtain ⟨C,_,g⟩ := v
  obtain ⟨b,t⟩ := Square.scale a
  obtain ⟨w,z,j,k⟩ := translate_grid (n*b) (show MeasurableSet (∅ : Set (Vec r)) from MeasurableSet.empty) (measure_empty)
  exact from_vertices C u l t z (fun x c _ => g x (unit_cube c)) j k (fun _ => rfl)

theorem volume_plan (u : 0 ≤ ε) (l : 0 ≤ L) (a : (n:ℝ)*(2*ε) < 1)
    (v : UniformBudget r 1 L ε 0 0 M) : Plan false r n M := by
  haveI := (uniform_prior r).1
  obtain ⟨C,_,B,hB,f,g⟩ := v
  have y : uniform r B = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm f measureReal_nonneg)
  rw [Channel.uniform,Measure.restrict_apply hB] at y
  obtain ⟨b,t⟩ := Square.scale a
  obtain ⟨w,z,j,k⟩ := translate_grid (n*b) (hB.inter (little_borel _ _)) y
  exact from_vertices (E:=B ∩ little 0 r) C u l t z (fun x c h => g x (unit_cube c) (fun d => h ⟨d,c⟩))
    j k (by simp)

end
end Channel.ScalarPlan
