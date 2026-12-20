import Channel.PublicCube

/-! The receiver needs no seed. It may also be fixed before the prior. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {ρ : Measure Y}
    {r k M P : ℕ} {L ε δ p : ℝ} {F : Y → Code r k M L}

def FixedReader (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ g : Fin M × Vec k → X r, Measurable g ∧
    ∀ ν : Measure (X r), IsProbabilityMeasure ν →
    ∃ (C : Code r k M L) (G : Set (X r)), C.decoder = g ∧ MeasurableSet G ∧
      1-p ≤ ν.real G ∧ ∀ x ∈ G, Good C ε δ x

def PrivateWith (ρ : Measure Y) (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ F : Y → Code r k M L, Coupled F ∧
    (∀ y z, (F y).decoder = (F z).decoder) ∧ Pointwise F ρ ε δ p

def Private (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (ρ : Measure Y), IsProbabilityMeasure ρ ∧ PrivateWith ρ r k L ε δ p M

def PrivateFinite (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ P, 0 < P ∧ PrivateWith (coins P) r k L ε δ p M

lemma FixedReader.everyLaw (a : FixedReader r k L ε δ p M) :
    ForEveryLaw r k L ε δ p M := by
  obtain ⟨_,_,a⟩ := a
  intro ν w
  obtain ⟨C,G,_,v⟩ := a ν w
  exact ⟨C,G,v⟩

lemma PrivateWith.public (a : PrivateWith ρ r k L ε δ p M) :
    PublicBudget ρ r k L ε δ p M := by
  obtain ⟨F,b,_,v⟩ := a
  exact ⟨F,b,v⟩

lemma Private.randomized (a : Private r k L ε δ p M) : Randomized r k L ε δ p M := by
  obtain ⟨Y,m,c,ρ,b,w⟩ := a
  exact ⟨Y,m,c,ρ,b,w.public⟩

lemma PrivateFinite.uniformSeed (a : PrivateFinite r k L ε δ p M) :
    UniformSeed r k L ε δ p M := by
  obtain ⟨P,g,h⟩ := a
  exact ⟨P,g,h.public⟩

lemma PrivateFinite.privateCode (a : PrivateFinite r k L ε δ p M) :
    Private r k L ε δ p M := by
  obtain ⟨P,g,h⟩ := a
  exact ⟨Fin P,inferInstance,inferInstance,coins P,coins_prob g,h⟩

theorem Private.fixed (a : Private r k L ε δ p M) (l : 0 ≤ L)
    (u : 0 ≤ ε) (d : 0 ≤ δ) (q : 0 ≤ p) : FixedReader r k L ε δ p M := by
  obtain ⟨Y,m,c,ρ,b,F,j,e,g⟩ := a
  obtain ⟨s,_,_⟩ := g.select j l u d q (volumeLaw r)
  refine ⟨(F s).decoder,(F s).table,fun ν v => ?_⟩
  obtain ⟨y,G,m,h⟩ := g.select j l u d q ν
  exact ⟨F y,G,e y s,m,h⟩

lemma private_inside [IsFiniteMeasure ρ] {G : Y → RealCode r k M L} (c : Joint G)
    (e : ∀ t s, (G t).decode = (G s).decode) (g : Actual G ρ ε δ p)
    (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) : PrivateWith ρ r k L ε δ p M := by
  refine ⟨_,coupled_inside c l,fun t s => ?_,fun x => ?_⟩
  · simp only [inside,e t s]
  apply le_trans _ (g _ x.property)
  exact measureReal_mono (fun y b t => b (inside_good _ _ _ u d t))

lemma Everywhere.privateWith (a : Everywhere r k L ε δ M) (l : 0 ≤ L)
    (q : 0 ≤ p) (ρ : Measure Y) : PrivateWith ρ r k L ε δ p M := by
  obtain ⟨C,h⟩ := a
  have b : Measurable C.signal :=
    (LipschitzWith.of_dist_le_mul (K:=⟨L,l⟩) C.speed).continuous.measurable
  exact ⟨fun _ => C,⟨b.comp measurable_snd,C.tag.comp measurable_snd,
    C.table.comp measurable_snd⟩,fun _ _ => rfl,fun x => by simpa [h x] using q⟩

theorem private_zero (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    PrivateFinite r k L ε δ 0 M ↔ Everywhere r k L ε δ M :=
  ⟨fun h => (uniform_zero l u d).mp h.uniformSeed,fun h =>
    ⟨1,Nat.one_pos,h.privateWith l le_rfl _⟩⟩

lemma PrivateWith.pad [IsFiniteMeasure ρ] (h : PrivateWith ρ r k L ε δ p M)
    (a : ℕ) (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    PrivateWith ρ r (k+a) L ε δ p M := by
  obtain ⟨F,c,e,g⟩ := h
  refine private_inside ((c.extend l).pad a l) (fun t s => ?_) (fun x hx => ?_) l u d
  · simp only [padded, Code.extend,e t s]
  refine (measureReal_mono ?_).trans (g ⟨x,hx⟩)
  exact fun i v z => v (padded_good ((extended_good (F i) l u d ⟨x,hx⟩).mpr z) a l)

end
end Channel.Domain
