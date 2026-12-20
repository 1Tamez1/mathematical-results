import Channel.FiniteChoice

/-! If the receiver is Borel, any successful tag function on a Borel
domain can be replaced by a Borel one at the same parameters. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {A : Type} [MeasurableSpace A] [StandardBorelSpace A]
    {V : Set A} {r k M : ℕ} {u : A → X r} {ε δ L : ℝ} {f : A → Vec k}

def Usable {A : Type} (f : A → Vec k) (u : A → X r) (g : Fin M × Vec k → X r)
    (ε δ : ℝ) (i : Fin M) (x : A) :=
  ∀ w : Vec k, ‖w‖ ≤ δ → ‖(g (i,f x+w)).val-(u x).val‖ ≤ ε

variable {g : Fin M × Vec k → X r}

omit [MeasurableSpace A] [StandardBorelSpace A] in
lemma Usable.iff {i : Fin M} {x : A} :
    Usable f u g ε δ i x ↔ ∀ z, dist (f x) z ≤ δ → dist (g (i,z)) (u x) ≤ ε := by
  constructor
  · intro h z b
    rw [dist_comm,dist_eq_norm] at b
    have t := h (z-f x) b
    rw [add_sub_cancel,← dist_eq_norm] at t
    exact t
  intro h w b
  rw [← dist_eq_norm]
  exact h _ (by simpa only [dist_self_add_right] using b)

theorem choose_message (i : Fin M) (a : MeasurableSet V) (b : Measurable u)
    (v : Measurable f) (c : Measurable g) (h : ∀ x ∈ V, ∃ j, Usable f u g ε δ j x) :
    ∃ t, Measurable t ∧ Reads V t f u g ε δ := by
  let e (z : (Fin M × A) × Vec k) := dist (g (z.1.1,z.2)) (u z.1.2)
  have m : Measurable e := (measurable_subtype_coe.comp (c.comp ((measurable_fst.comp measurable_fst).prodMk
    measurable_snd))).dist (measurable_subtype_coe.comp (b.comp (measurable_snd.comp measurable_fst)))
  have o : Observed V (Usable f u g ε δ) k ε δ :=
    ⟨fun z => f z.2,e,a,v.comp measurable_snd,m,fun _ _ _ => Usable.iff⟩
  exact finite_choice i o h

theorem legalize_message (a : MeasurableSet V) (b : Measurable u)
    (v : Measurable f) (c : Measurable g) :
    (∃ t, Reads V t f u g ε δ) ↔ ∃ t, Measurable t ∧ Reads V t f u g ε δ := by
  refine ⟨?_,fun ⟨t,_,h⟩ => ⟨t,h⟩⟩
  rintro ⟨t,h⟩
  rcases isEmpty_or_nonempty A with z|z
  · exact ⟨t,Measurable.of_discrete,h⟩
  exact choose_message (t (Classical.choice z)) a b v c (fun x hx => ⟨t x,h x hx⟩)

theorem one_borel_rule (a : MeasurableSet V) (b : Measurable u)
    (v : Measurable f) (e : 0 ≤ ε) (d : 0 ≤ δ) :
    (∃ (t : A → Fin M) (g : Fin M × Vec k → X r), (Measurable t ∨ Measurable g) ∧ Reads V t f u g ε δ) ↔
    ∃ (t : A → Fin M) (g : Fin M × Vec k → X r), Measurable t ∧ Measurable g ∧ Reads V t f u g ε δ := by
  refine ⟨?_,fun ⟨t,g,m,n,h⟩ => ⟨t,g,Or.inl m,h⟩⟩
  rintro ⟨t,g,m|m,h⟩
  · obtain ⟨g',n,q⟩ := (legalize_decoder a m b v e d).mp ⟨g,h⟩
    exact ⟨t,g',m,n,q⟩
  obtain ⟨t',n,q⟩ := (legalize_message a b v m).mp ⟨t,h⟩
  exact ⟨t',g,n,m,q⟩

end
end Channel.Domain
