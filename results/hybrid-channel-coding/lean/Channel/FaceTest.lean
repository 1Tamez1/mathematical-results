import Channel.SideIntervals
import Channel.Domain

/-! A deterministic receiver with at most two noisy coordinates has
a Borel set of actual failures. Use rational thresholds for the strict
output error, then the closed-square expansion for possible readings. -/
namespace Channel.Failure
open MeasureTheory Presentation.Mesh Set
open scoped Classical
noncomputable section

variable {X : Type} [MeasurableSpace X] {δ ε L : ℝ} {k r M : ℕ}

def high (f : X → Vec k) (t : X → ℝ) (g : Vec k → ℝ) (δ : ℝ) :=
  {x | ∃ y, Within δ (f x) y ∧ t x < g y}

lemma high_borel (h : k ≤ 2) (d : 0 < δ)
    {f : X → Vec k} {t : X → ℝ} {g : Vec k → ℝ}
    (m : Measurable f) (b : Measurable t) (v : Measurable g) :
    MeasurableSet (high f t g δ) := by
  have E : high f t g δ = ⋃ q : ℚ, {x | t x < (q:ℝ)} ∩
      f ⁻¹' expanded {y | (q:ℝ) < g y} δ := by
    ext x
    constructor
    · rintro ⟨y,u,w⟩
      obtain ⟨q,a,c⟩ := exists_rat_btwn w
      exact mem_iUnion.mpr ⟨q,a,y,c,u⟩
    intro w
    obtain ⟨q,a,y,c,u⟩ := mem_iUnion.mp w
    exact ⟨y,u,lt_trans a c⟩
  rw [E]
  exact MeasurableSet.iUnion fun q => (measurableSet_lt b measurable_const).inter
    (m (expanded_borel h (measurableSet_lt measurable_const v) d))

def fails (f : X → Vec k) (a : X → Fin M) (g : Fin M → Vec k → Vec r)
    (v : X → Vec r) (ε δ : ℝ) :=
  {x | ¬ ∀ y, Within δ (f x) y → Within ε (v x) (g (a x) y)}

lemma whole (h : k ≤ 2) (d : 0 < δ)
    {f : X → Vec k} {a : X → Fin M} {g : Fin M → Vec k → Vec r} {v : X → Vec r}
    (m : Measurable f) (b : Measurable a) (c : Measurable (Function.uncurry g))
    (u : Measurable v) (ε : ℝ) :
    MeasurableSet (fails f a g v ε δ) := by
  let G (j : Fin M) (i : Fin r) (y : Vec k) := g j y i
  let V (i : Fin r) (x : X) := v x i
  let A (j : Fin M) (i : Fin r) :=
    high f (fun x => V i x+ε) (G j i) δ ∪ high f (fun x => ε-V i x) (fun y => -G j i y) δ
  have H (j i) : MeasurableSet (A j i) := by
    have e : Measurable (V i) := (measurable_pi_apply i).comp u
    have t : Measurable (G j i) := (measurable_pi_apply i).comp
      (c.comp (measurable_prodMk_left (x:=j)))
    exact (high_borel h d m (e.add_const ε) t).union
      (high_borel h d m (measurable_const.sub e) t.neg)
  have E : fails f a g v ε δ = ⋃ j, (a ⁻¹' {j}) ∩ ⋃ i, A j i := by
    ext x
    constructor
    · intro w
      change ¬ ∀ y, Within δ (f x) y → Within ε (v x) (g (a x) y) at w
      unfold Within at w
      push_neg at w
      obtain ⟨y,t,i,e⟩ := w
      refine mem_iUnion.mpr ⟨a x,rfl,mem_iUnion.mpr ⟨i,?_⟩⟩
      rcases le_or_gt (v x i) (g (a x) y i+ε) with z|z
      · exact Or.inl ⟨y,t,e z⟩
      exact Or.inr ⟨y,t,show ε-v x i < -g (a x) y i by linarith⟩
    intro w
    obtain ⟨j,q,t⟩ := mem_iUnion.mp w
    obtain ⟨i,l⟩ := mem_iUnion.mp t
    change a x = j at q
    intro e
    change ∀ y, Within δ (f x) y → Within ε (v x) (g (a x) y) at e
    rw [q] at e
    rcases l with ⟨y,g',h'⟩|⟨y,g',h'⟩
    · exact h'.not_ge (e y g' i).2
    change ε-v x i < -g j y i at h'
    linarith [(e y g' i).1]
  rw [E]
  exact MeasurableSet.iUnion fun j =>
    (b (measurableSet_singleton j)).inter (MeasurableSet.iUnion (H j))

def actual (C : RealCode r k M L) (ε δ : ℝ) :=
  {x | Cube x ∧ ¬ C.Good ε δ x}

lemma outer_iff {C : RealCode r k M L} {μ : Measure (Vec r)} [IsFiniteMeasure μ]
    {p : ℝ} : Pass C μ ε δ p ↔ Legal C ∧ μ.real (actual C ε δ) ≤ p := by
  constructor
  · rintro ⟨l,E,_,q,h⟩
    exact ⟨l,(measureReal_mono (show actual C ε δ ⊆ E from
      fun x b => by_contra (fun e => b.2 (h x b.1 e)))).trans q⟩
  rintro ⟨l,h⟩
  refine ⟨l,toMeasurable μ _,measurableSet_toMeasurable μ (actual C ε δ),?_,?_⟩
  · simpa only [Measure.real,measure_toMeasurable] using h
  exact fun x u b => by_contra fun t => b (subset_toMeasurable μ _ ⟨u,t⟩)

theorem low_dim (h : k ≤ 2) (d : 0 < δ) (l : 0 ≤ L)
    {C : RealCode r k M L} (c : Legal C) (ε : ℝ) :
    MeasurableSet (actual C ε δ) := by
  have q : Measurable (C.analog ∘ Query.clip) := ((analog_lipschitz C l).continuousOn.comp_continuous
    (show Continuous (Query.clip (r:=r)) by unfold Query.clip; fun_prop) Query.clip_cube).measurable
  have t := whole h d q c.digital c.decode (measurable_id (α:=Vec r)) ε
  have E : actual C ε δ = unitBox r ∩ fails (C.analog ∘ Query.clip) C.digital C.decode id ε δ := by
    ext x
    by_cases v : Cube x
    · simp [actual,unitBox,fails,RealCode.Good,v,clip_fixed v]
    simp [actual,unitBox,v]
  rw [E]
  exact (box_measurable _).inter t

end
end Channel.Failure
