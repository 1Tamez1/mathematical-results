import Channel.SelectSeed
import Channel.QueryOrders

/-! Public randomness with literal adversarial correctness. Every bad
section is evaluated under its completed probability measure. The seed
space may be any standard Borel space. -/
namespace Channel
open MeasureTheory Presentation.Mesh Query
open scoped Classical
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {r k M : ℕ} {L ε δ p : ℝ} {F : Ω → RealCode r k M L}

/-- Joint measurability of the encoder, label and decoder. Clamping the
inputs in the first field only fixes the extension off the cube. -/
structure Joint (F : Ω → RealCode r k M L) : Prop where
  analog : Measurable (fun v : Ω × Vec r => (F v.1).analog (clip v.2))
  tag : Measurable (fun v : Ω × Vec r => (F v.1).digital v.2)
  decode : Measurable (fun v : Ω × Fin M × Vec k => (F v.1).decode v.2.1 v.2.2)

lemma Joint.legal (b : Joint F) (t : Ω) : Legal (F t) :=
  ⟨b.tag.comp (measurable_prodMk_left (x:=t)),b.decode.comp (measurable_prodMk_left (x:=t))⟩

def Actual (F : Ω → RealCode r k M L) (ρ : Measure Ω) (ε δ p : ℝ) :=
  ∀ x, Cube x → ρ.real {t | ¬(F t).Good ε δ x} ≤ p

def Lottery (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (ρ : Measure Y) (F : Y → RealCode r k M L),
    IsProbabilityMeasure ρ ∧ Joint F ∧ Actual F ρ ε δ p

def bad (F : Ω → RealCode r k M L) (ε δ : ℝ) : Set (Vec r × Ω) :=
  {v | Cube v.1 ∧ ¬(F v.2).Good ε δ v.1}

def witness (F : Ω → RealCode r k M L) (ε δ : ℝ) : Set ((Vec r × Ω) × Vec k) :=
  {v | Cube v.1.1 ∧ dist ((F v.1.2).analog (clip v.1.1)) v.2 ≤ δ ∧
    ε < dist v.1.1 ((F v.1.2).decode ((F v.1.2).digital v.1.1) v.2)}

lemma clip_fixed {x : Vec r} (v : Cube x) : clip x = x := by
  apply Eq.symm
  apply dist_le_zero.mp
  exact ((clip_near v x).trans (min_le_right _ _)).trans_eq (dist_self _)

omit [MeasurableSpace Ω] in
lemma bad_eq (F : Ω → RealCode r k M L) (u : 0 ≤ ε) (d : 0 ≤ δ) :
    bad F ε δ = Prod.fst '' witness F ε δ := by
  ext v
  constructor
  · rintro ⟨h,g⟩
    unfold RealCode.Good at g
    push_neg at g
    obtain ⟨z,a,b⟩ := g
    refine ⟨(v,z),⟨h,?_,?_⟩,rfl⟩
    · simp only [clip_fixed h]
      exact (within_dist d).mp a
    exact lt_of_not_ge (fun e => b ((within_dist u).mpr e))
  rintro ⟨⟨⟨x,t⟩,z⟩,⟨q,h,e⟩,rfl⟩
  simp only [clip_fixed q] at h
  exact ⟨q,fun g => e.not_ge ((within_dist u).mp (g z ((within_dist d).mpr h)))⟩

lemma Joint.measurable_witness (b : Joint F) (ε δ : ℝ) :
    MeasurableSet (witness F ε δ) := by
  have x : Measurable (fun v : (Vec r × Ω) × Vec k => v.1.1) :=
    measurable_fst.comp measurable_fst
  have y : Measurable (fun v : (Vec r × Ω) × Vec k => v.1.2) :=
    measurable_snd.comp measurable_fst
  have a := y.prodMk x
  have t := b.decode.comp (y.prodMk ((b.tag.comp a).prodMk measurable_snd))
  exact (x (box_measurable r)).inter ((measurableSet_le
    ((b.analog.comp a).dist measurable_snd) measurable_const).inter
    (measurableSet_lt measurable_const (x.dist t)))

lemma Joint.bad_measurable [StandardBorelSpace Ω] (b : Joint F) (u : 0 ≤ ε) (d : 0 ≤ δ)
    (ν : Measure (Vec r × Ω)) [IsFiniteMeasure ν] :
    NullMeasurableSet (bad F ε δ) ν := by
  rw [bad_eq F u d]
  exact measurable_projection (b.measurable_witness _ _)

lemma Joint.section_measurable [StandardBorelSpace Ω] (b : Joint F)
    (u : 0 ≤ ε) (d : 0 ≤ δ) (ρ : Measure Ω) [IsFiniteMeasure ρ] (x : Vec r) (v : Cube x) :
    NullMeasurableSet {t | ¬(F t).Good ε δ x} ρ := by
  let f (z : Ω × Vec k) := ((x,z.1),z.2)
  have m : Measurable f := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have e : {t | ¬(F t).Good ε δ x} = Prod.fst '' (f ⁻¹' witness F ε δ) := by
    ext t
    change ¬(F t).Good ε δ x ↔ _
    have w : ¬(F t).Good ε δ x ↔ (x,t) ∈ bad F ε δ :=
      ⟨fun h => ⟨v,h⟩,fun h => h.2⟩
    rw [w,bad_eq F u d]
    constructor
    · rintro ⟨⟨z,y⟩,h,g⟩
      change z = (x,t) at g
      subst z
      exact ⟨(t,y),h,rfl⟩
    rintro ⟨⟨s,y⟩,h,rfl⟩
    exact ⟨((x,s),y),h,rfl⟩
  rw [e]
  exact measurable_projection (m (b.measurable_witness _ _))

theorem Actual.worst [StandardBorelSpace Ω] [IsProbabilityMeasure ρ] (b : Joint F)
    (u : 0 ≤ ε) (d : 0 ≤ δ) (h : Actual F ρ ε δ p) : Channel.Worst r k L ε δ p M := by
  intro μ prior
  haveI := prior.1
  have q : ∀ᵐ x ∂μ, ρ.real {t | (x,t) ∈ bad F ε δ} ≤ p :=
    prior.2.mono fun x hx => (measureReal_mono (fun _ g => g.2)).trans (h x hx)
  obtain ⟨t,E,m,c,g⟩ := select_seed (b.bad_measurable u d _) q
  exact ⟨F t,b.legal t,E,m,c,fun x vx v => by_contra fun a => v (g x ⟨vx,a⟩)⟩

theorem Lottery.worst (u : 0 ≤ ε) (d : 0 ≤ δ) (h : Lottery r k L ε δ p M) :
    Channel.Worst r k L ε δ p M := by
  obtain ⟨Y,ms,std,ρ,F,pr,b,g⟩ := h
  exact g.worst b u d

end
end Channel
