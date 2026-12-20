import Channel.CoverTable
import Channel.HalfBin

/-! The sender chooses the representative of its half-open signal
bin. Same-color bins that could give a common reading must coincide. -/
namespace Channel.Fixed
open MeasureTheory Presentation.Mesh Domain Topology Filter TopologicalSpace
open scoped Classical
noncomputable section

variable {r k M N J : ℕ} {L ε δ p : ℝ} {f : X r → X k} {y : Vec k}

theorem tables_full (l : 0 ≤ L) (e : 0 ≤ ε) (d : 0 ≤ δ)
    (s : ∀ x y, dist (f x) (f y) ≤ L*dist x y) (m : 0 < M)
    (h : ∀ y, (tables M (room f δ y) ε).Nonempty) :
    Full f L ε δ (M*shades k δ) := by
  haveI : StandardBorelSpace (X r) := (box_measurable r).standardBorel
  haveI : CompactSpace (X r) := isCompact_iff_compactSpace.mp (box_compact r)
  haveI : Nonempty (Fin M) := ⟨⟨0,m⟩⟩
  have w : LipschitzWith ⟨L,l⟩ f := LipschitzWith.of_dist_le_mul s
  have a : Measurable (fun x => (f x).val) :=
    measurable_subtype_coe.comp w.continuous.measurable
  obtain ⟨c,t,mc,mt,b,u⟩ := bin_tables k d
  obtain ⟨T,q,o⟩ := choose_table w.continuous h
  let A (x) := T (c (f x).val)
  have rA : Measurable A := q.comp (mc.comp a)
  let V (i : Fin M) := {x | dist x (A x i) ≤ ε}
  have j (i : Fin M) : MeasurableSet (V i) := measurableSet_le
    (measurable_id.dist ((measurable_pi_apply i).comp rA)) measurable_const
  obtain ⟨v,p,y⟩ := Query.label_exists V j
  let i := (Fintype.equivFin (Fin M)).symm ∘ v
  have im : Measurable i := (show Measurable (Fintype.equivFin (Fin M)).symm from
    Measurable.of_discrete).comp p
  have near (x) : dist x (A x (i x)) ≤ ε := y x (o _ x (b (f x).val))
  let B (x) := finProdFinEquiv (i x,t (f x).val)
  have tag : Measurable B := (show Measurable (finProdFinEquiv (m:=M) (n:=shades k δ))
    from Measurable.of_discrete).comp (im.prodMk (mt.comp a))
  have ok : Compatible Set.univ B (fun x => (f x).val) id ε δ := by
    intro x _ y _ eq hxy
    obtain ⟨g,z⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
    have h := near x
    unfold A at h
    rw [g,u _ _ z hxy] at h
    rw [two_mul]
    exact (dist_triangle_right _ _ _).trans (add_le_add h (near y))
  obtain ⟨g,n,z⟩ := (decoder_iff MeasurableSet.univ tag measurable_id a e d).mp ok
  exact ⟨⟨f,s,B,g,tag,n⟩,rfl,fun x => z x (Set.mem_univ _)⟩

end
end Channel.Fixed
