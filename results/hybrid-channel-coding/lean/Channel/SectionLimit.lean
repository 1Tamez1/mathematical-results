import Channel.SelectSeed

/-! One jointly measurable envelope whose vertical sections all obey
the same measure bound. The existence of such an envelope is preserved
by increasing countable unions, with no change in the bound. -/
namespace Channel.Hull
open MeasureTheory PiNat Filter Set
open scoped Classical Topology
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure Y} [IsFiniteMeasure ρ] {p : ℝ} {S : Set (X × Y)}

def fiber (S : Set (X × Y)) (x : X) := {y | (x,y) ∈ S}

def Small (ρ : Measure Y) (p : ℝ) (S : Set (X × Y)) :=
  ∃ E, S ⊆ E ∧ MeasurableSet E ∧ ∀ x, ρ.real (fiber E x) ≤ p

lemma Small.relax (g : ∀ q : ℝ, p < q → Small ρ q S) : Small ρ p S := by
  let r (i : ℕ) := p+1/((i:ℝ)+1)
  have f : ∀ i, Small ρ (r i) S :=
    fun i => g _ (lt_add_of_pos_right _ (by positivity))
  choose E b m t using f
  refine ⟨⋂ i, E i,subset_iInter b,MeasurableSet.iInter m,fun x => ?_⟩
  have v : Tendsto r atTop (𝓝 p) := by
    simpa [r] using (tendsto_const_nhds (x:=p)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto v (Eventually.of_forall fun i =>
    (measureReal_mono (μ:=ρ) (show fiber (⋂ j,E j) x ⊆ fiber (E i) x from fun _ q => mem_iInter.mp q i)).trans (t i x))

lemma Small.increasing {A : ℕ → Set (X × Y)} (h : Monotone A)
    (b : ∀ i, Small ρ p (A i)) : Small ρ p (⋃ i, A i) := by
  choose B c e q using b
  let D (i : ℕ) := ⋂ j, ⋂ (_ : i ≤ j), B j
  have g : Monotone D := by
    intro i j w v hv
    exact mem_iInter.mpr fun k => mem_iInter.mpr fun f =>
      mem_iInter.mp (mem_iInter.mp hv k) (w.trans f)
  have sub (i : ℕ) : A i ⊆ D i :=
    fun _ hu => mem_iInter.mpr fun j => mem_iInter.mpr fun w => c j (h w hu)
  refine ⟨⋃ i, D i,iUnion_mono sub,MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => e j,fun x => ?_⟩
  have v : Monotone (fun i => fiber (D i) x) :=
    fun _ _ i _ hi => g i hi
  have t : Tendsto (fun i => ρ.real (fiber (D i) x)) atTop
      (𝓝 (ρ.real (⋃ i, fiber (D i) x))) :=
    (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp (tendsto_measure_iUnion_atTop v)
  rw [show fiber (⋃ i,D i) x = ⋃ i, fiber (D i) x by ext; simp [fiber]]
  exact le_of_tendsto t (Eventually.of_forall fun i => (measureReal_mono (μ:=ρ)
    (show fiber (D i) x ⊆ fiber (B i) x from fun _ hi => mem_iInter.mp (mem_iInter.mp hi i) le_rfl)).trans (q i x))

/-- The probability of membership along infinitely many terms is at
least any common lower bound for the probabilities. -/
lemma often {V : ℕ → Set Y} (b : ∀ i, MeasurableSet (V i))
    (h : ∀ i, p ≤ ρ.real (V i)) :
    p ≤ ρ.real {y | ∃ᶠ i in atTop, y ∈ V i} := by
  let D (i : ℕ) := ⋃ j, ⋃ (_ : i ≤ j), V j
  have g : Antitone D := by
    intro i j w v hv
    obtain ⟨k,f⟩ := mem_iUnion.mp hv
    obtain ⟨u,t⟩ := mem_iUnion.mp f
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨w.trans u,t⟩⟩
  have e (i) : MeasurableSet (D i) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => b j
  have v : Tendsto (fun i => ρ.real (D i)) atTop (𝓝 (ρ.real (⋂ i,D i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp
      (tendsto_measure_iInter_atTop (fun i => (e i).nullMeasurableSet) g ⟨0,measure_ne_top _ _⟩)
  rw [show {y | ∃ᶠ i in atTop, y ∈ V i} = ⋂ i,D i by ext; simp [D,frequently_atTop]]
  exact ge_of_tendsto v (Eventually.of_forall fun i => (h i).trans (measureReal_mono
    (fun _ hi => mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨le_rfl,hi⟩⟩)))

end
end Channel.Hull
