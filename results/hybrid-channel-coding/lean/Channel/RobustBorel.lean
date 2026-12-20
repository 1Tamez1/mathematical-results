import Channel.Dense

/-! Legal version of the compactness construction. The original clean
decoder may be arbitrary. The new decoder only consults a countable table
and Borel finite choice supplies the new tag. -/
namespace Channel
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r k M : ℕ} {ε L : ℝ} {C : RealCode r k M L}

theorem robustify_borel (C : RealCode r k M L) (v : Entire C ε 0) (e : 0 < ε) (l : 1 ≤ L) :
    ∃ δ > 0, δ ≤ 1 ∧ δ ≤ 2*ε ∧ ∃ A : RealCode r k (M*3^k) L,
      A.analog = C.analog ∧ Legal A ∧ Entire A (2*ε) δ := by
  obtain ⟨η,d,U,t⟩ := thick_fibers C v e (zero_le_one.trans l)
  let δ := min (η/2) (min 1 (2*ε))
  have a : 0 < δ := by unfold δ; positivity
  have b : δ < η := (min_le_left _ _).trans_lt (by linarith)
  have f : δ ≤ 1 ∧ δ ≤ 2*ε := le_min_iff.mp (min_le_right _ _)
  let z := (unitBox r).piecewise C.analog (fun _ => 0)
  have mz : Measurable z :=
    (analog_lipschitz C (zero_le_one.trans l)).continuousOn.measurable_piecewise
      continuousOn_const (box_measurable r)
  have zz (x) (hx : Cube x) : z x = C.analog x := Set.piecewise_eq_of_mem _ _ _ hx
  let q := reading δ ∘ z
  have mq : Measurable q := (read_borel δ).comp mz
  let K (i : Fin M) := {x : Vec r | dist x (U (node δ (q x)) i) ≤ 2*ε}
  have mk (i : Fin M) : MeasurableSet (K i) := by
    have m : Measurable (fun j : Fin k → ℤ => U (node δ j) i) := Measurable.of_discrete
    exact measurableSet_le (measurable_id.dist (m.comp mq)) measurable_const
  have cov (x : Vec r) (hx : Cube x) : ∃ i, x ∈ K i := by
    have v : Cube (z x) := zz x hx ▸ C.bounded hx
    obtain ⟨c,g⟩ := node_spec a v
    have gn : dist (C.analog x) (node δ (q x)) < η := by
      change dist _ (node δ (reading δ (z x))) < η
      exact (show dist (C.analog x) _ ≤ δ by rwa [← zz x hx]).trans_lt b
    obtain ⟨i,u⟩ := t _ c x hx gn
    exact ⟨i,(within_dist (by positivity)).mp u⟩
  haveI : Nonempty (Fin M) := ⟨C.digital 0⟩
  obtain ⟨w,mw,p⟩ := Query.label_exists K mk
  let ix := (Fintype.equivFin (Fin M)).symm ∘ w
  have mi : Measurable ix :=
    (show Measurable (Fintype.equivFin (Fin M)).symm from Measurable.of_discrete).comp mw
  let B : (Fin M × (Fin k → Fin 3)) ≃ Fin (M*3^k) := Fintype.equivFinOfCardEq (by simp)
  let tag (x) := B (ix x,shade (q x))
  have mt : Measurable tag :=
    (show Measurable B from Measurable.of_discrete).comp
      (mi.prodMk ((show Measurable (shade (k:=k)) from Measurable.of_discrete).comp mq))
  let table (i : Fin (M*3^k)) (s : Fin k → ℤ) := U (node δ (restore (B.symm i).2 s)) (B.symm i).1
  let A : RealCode r k (M*3^k) L := {
    analog := C.analog, bounded := C.bounded, lip := C.lip, digital := tag
    decode := fun i y => table i (reading δ y) }
  refine ⟨δ,a,f.1,f.2,A,rfl,⟨mt,table_borel δ table⟩,fun x hx y hy => ?_⟩
  have n : nearby (q x) (reading δ y) := by
    rw [show q x = reading δ (C.analog x) from congrArg (reading δ) (zz x hx)]
    exact reading_near a hy
  simp only [A,tag,table,Equiv.symm_apply_apply,restore_correct n]
  exact (within_dist (by positivity)).mpr (p x (cov x hx))

end
end Channel

