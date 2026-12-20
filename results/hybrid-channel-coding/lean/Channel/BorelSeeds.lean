import Channel.SeedSection

/-! Separate the actual seed section, the full product and the
deterministic section. The distinction persists for risk zero under
any specified probability measure on an uncountable seed space. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {ρ : Measure Y}
    {r k M P : ℕ} {L ε δ p : ℝ} {F : Y → Code r k M L}

lemma Coupled.relabel {Z : Type} [MeasurableSpace Z] (c : Coupled F)
    {f : Z → Y} (b : Measurable f) : Coupled (F ∘ f) :=
  ⟨c.signal.comp ((b.comp measurable_fst).prodMk measurable_snd),
    c.tag.comp ((b.comp measurable_fst).prodMk measurable_snd),
    c.decode.comp ((b.comp measurable_fst).prodMk measurable_snd)⟩

lemma Pointwise.equiv {Z : Type} [MeasurableSpace Z] {μ : Measure Z} (f : Z ≃ᵐ Y)
    (w : Pointwise F (μ.map f) ε δ p) : Pointwise (F ∘ f) μ ε δ p := by
  intro x
  have t := w x
  rw [Measure.real,f.map_apply] at t
  exact t

lemma Coupled.trivial_borel (c : Coupled F) (u : 0 ≤ ε) (d : 0 ≤ δ)
    (q : r = 0 ∨ k = 0 ∨ δ = 0) :
    MeasurableSet {z : X r × Y | ¬ Good (F z.2) ε δ z.1} := by
  let f (z : X r × Y) := ((F z.2).signal z.1).val
  let g (z : X r × Y) := ((F z.2).decoder ((F z.2).message z.1,f z)).val
  have b : Measurable f := measurable_subtype_coe.comp (c.signal.comp measurable_swap)
  have w : Measurable g := measurable_subtype_coe.comp (c.decode.comp
    (measurable_snd.prodMk ((c.tag.comp measurable_swap).prodMk b)))
  have eq : {z : X r × Y | ¬ Good (F z.2) ε δ z.1} =
      {z : X r × Y | ε < ‖g z-z.1.val‖} := by
    ext z
    simp only [mem_setOf]
    constructor
    · intro h
      by_contra! h'
      apply h
      intro v a
      rcases q with rfl|b'|b'
      · rw [Subsingleton.elim (_ - _ : Vec 0) 0,norm_zero]
        exact u
      · subst k
        rw [Subsingleton.elim v 0,add_zero]
        exact h'
      have t : v = 0 := by subst δ; exact norm_le_zero_iff.mp a
      rw [t,add_zero]
      exact h'
    intro h v
    have j := v 0 (by rw [norm_zero]; exact d)
    rw [add_zero] at j
    exact h.not_ge j
  rw [eq]
  exact measurableSet_lt measurable_const (w.sub
    (measurable_subtype_coe.comp measurable_fst)).norm

theorem bad_under [StandardBorelSpace Y] (ρ : Measure Y) [IsFiniteMeasure ρ]
    (n : ¬Countable Y) (a : 0 < r) (b : 0 < k) (t : 0 ≤ L)
    (u : 0 < ε) (e : ε < 1) (d : 0 < δ) :
    ∃ (F : Y → Code r k (Digital.count r ε) L) (x : X r),
      Coupled F ∧ Pointwise F ρ ε δ 0 ∧
      (∀ y, MeasurableSet ((F y).misses ε δ)) ∧
      ¬ MeasurableSet {y | ¬ Good (F y) ε δ x} := by
  have nc : ¬ Countable ℝ := by
    intro h
    obtain ⟨_,j,_⟩ := Failure.embed_small zero_lt_one
    exact Failure.uncountable_seq j.injective.countable
  let f := PolishSpace.measurableEquivOfNotCountable n nc
  obtain ⟨F,x,c,w,s,v,_⟩ := bad_section a b t u e d (ρ.map f)
  exact ⟨F ∘ f,x,c.relabel f.measurable,w.equiv f,fun y => s _,
    fun m => v (f.measurableSet_preimage.mp m)⟩

theorem sections_iff (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (r k : ℕ)
    (t : 0 ≤ L) (u : 0 < ε) (e : ε < 1) (d : 0 ≤ δ) :
    (∀ M, ∀ F : Y → Code r k M L, Coupled F → ∀ x, MeasurableSet {y | ¬ Good (F y) ε δ x}) ↔
      r = 0 ∨ k = 0 ∨ δ = 0 ∨ Countable Y := by
  constructor
  · intro s
    by_contra! h
    obtain ⟨F,x,c,_,_,b⟩ := bad_under (0 : Measure Y) (by haveI := h.2.2.2; exact not_countable)
      (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2.1) t u e
      (lt_of_le_of_ne d (Ne.symm h.2.2.1))
    exact b (s _ F c x)
  intro h M F c x
  by_cases n : Countable Y
  · exact (Set.to_countable _).measurableSet
  exact measurable_prodMk_left (x:=x) (c.trivial_borel u.le d (by tauto))

theorem product_borel_iff (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (r k : ℕ) (t : 1 ≤ L) (u : 0 < ε) (e : ε < 1) (d : 0 ≤ δ) :
    (∀ M, ∀ F : Y → Code r k M L, Coupled F →
      MeasurableSet {z : X r × Y | ¬ Good (F z.2) ε δ z.1}) ↔
      r = 0 ∨ k = 0 ∨ δ = 0 ∨ (Countable Y ∧ k ≤ 2) := by
  have l := zero_le_one.trans t
  constructor
  · intro s
    have v := (sections_iff Y r k l u e d).mp (fun M F c x =>
      measurable_prodMk_left (x:=x) (s M F c))
    have w := (borel_iff r k t u e d).mp (fun M C => by
      have c : Coupled (fun _ : Y => C) :=
        ⟨((C.report l).comp measurable_snd).subtype_mk,C.tag.comp measurable_snd,
          C.table.comp measurable_snd⟩
      exact measurable_prodMk_right (y:=Classical.arbitrary Y) (s M _ c))
    tauto
  intro h M F c
  by_cases v : r = 0 ∨ k = 0 ∨ δ = 0
  · exact c.trivial_borel u.le d v
  obtain ⟨n,q⟩ : Countable Y ∧ k ≤ 2 := by tauto
  rw [measurableSet_setOf]
  apply measurable_from_prod_countable_left
  intro y
  exact measurableSet_setOf.mp ((borel_iff r k t u e d).mpr (Or.inr (Or.inr q)) _ (F y))

end
end Channel.Domain
