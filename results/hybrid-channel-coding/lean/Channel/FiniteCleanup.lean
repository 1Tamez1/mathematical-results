import Channel.TestMinimum

/-! On a finite test the raw reliability predicate and the Borel problem
are equivalent, even at equality in the noise constraint. Replace the
decoder by a table on incidence patterns of finitely many closed balls. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {n r k M : ℕ} {L ε δ p : ℝ} {C : RealCode r k M L}

lemma finite_tag (s : Set (Vec r)) (v : s.Finite) (f : Vec r → Fin M) :
    ∃ b : Vec r → Fin M, Measurable b ∧ ∀ x ∈ s, b x = f x := by
  let b := s.piecewise f (fun _ => f 0)
  refine ⟨b,?_,fun x hx => Set.piecewise_eq_of_mem _ _ _ hx⟩
  intro t _
  have g : b ⁻¹' t = (s ∩ (f ⁻¹' t)) ∪ (sᶜ ∩ ((fun _ => f 0) ⁻¹' t)) := by
    ext x
    by_cases h : x ∈ s <;> simp [b,Set.piecewise,h]
  rw [g]
  exact ((v.subset Set.inter_subset_left).measurableSet).union
    (v.measurableSet.compl.inter (measurable_const (Set.to_countable _).measurableSet))

theorem finite_cleanup (C : RealCode r k M L) (d : 0 ≤ δ)
    {s : Set (Vec r)} (v : s.Finite) :
    ∃ A : RealCode r k M L, A.analog = C.analog ∧ Legal A ∧
      ∀ ε x, x ∈ s → C.Good ε δ x → A.Good ε δ x := by
  letI : Fintype s := v.fintype
  let pattern (z : Vec k) (x : s) : Bool :=
    if dist (C.analog x.val) z ≤ δ then true else false
  have b : Measurable pattern := by
    apply measurable_pi_lambda
    intro x
    exact measurable_const.ite
      (measurableSet_le (measurable_const.dist measurable_id) measurable_const) measurable_const
  let pick (u : s → Bool) :=
    if a : ∃ z, pattern z = u then a.choose else 0
  have at_z (z) : pattern (pick (pattern z)) = pattern z := by
    have h : ∃ t, pattern t = pattern z := ⟨z,rfl⟩
    unfold pick
    rw [dif_pos h]
    exact h.choose_spec
  obtain ⟨f,m,g⟩ := finite_tag s v C.digital
  let D (t : Fin M × (s → Bool)) := C.decode t.1 (pick t.2)
  let A : RealCode r k M L := {
    analog := C.analog, digital := f, decode := fun j y => D (j,pattern y)
    bounded := C.bounded, lip := C.lip }
  refine ⟨A,rfl,⟨m,(show Measurable D from Measurable.of_discrete).comp
    (measurable_fst.prodMk (b.comp measurable_snd))⟩,?_⟩
  intro ε x hx h y hy
  change Within ε x (C.decode (f x) (pick (pattern y)))
  rw [g x hx]
  apply h
  have t := congrFun (at_z y) (⟨x,hx⟩ : s)
  change Within δ (C.analog x) y at hy
  have a := (within_dist d).mp hy
  simpa only [pattern,if_pos a,ite_eq_left_iff, Bool.false_eq_true,imp_false,not_not,
    within_dist d] using t

theorem finite_test_iff (d : 0 ≤ δ) :
    (∃ C : RealCode r k M L, Pass C (grid n r) ε δ p) ↔
      ∃ C : RealCode r k M L, C.Reliable n ε δ p := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,h.grid_reliable⟩
  rintro ⟨C,U,b,g⟩
  obtain ⟨A,_,a,u⟩ := finite_cleanup C d (Set.finite_range (sample (n:=n) (r:=r)))
  exact ⟨A,pass_test_iff.mpr ⟨a,U,b,fun i hi => u _ _ ⟨i,rfl⟩ (g i hi)⟩⟩

end
end Channel
