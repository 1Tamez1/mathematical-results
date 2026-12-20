import Channel.Randomized

/-! Literal formulation on the cube subtype with norm-bounded additive
disturbances. Both the encoder range and every decoder output are in the
closed cube, even on readings that no legal input can generate. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh Query
noncomputable section

abbrev X (r : ℕ) := {x : Vec r // Cube x}

structure Code (r k M : ℕ) (L : ℝ) where
  signal : X r → X k
  speed : ∀ x y, dist (signal x) (signal y) ≤ L * dist x y
  message : X r → Fin M
  decoder : Fin M × Vec k → X r
  tag : Measurable message
  table : Measurable decoder

variable {r k M : ℕ} {L ε δ p : ℝ} {μ : Measure (Vec r)} {ν : Measure (X r)}

def Good (C : Code r k M L) (ε δ : ℝ) (x : X r) :=
  ∀ w : Vec k, ‖w‖ ≤ δ →
    ‖(C.decoder (C.message x, (C.signal x).val + w)).val - x.val‖ ≤ ε

def Budget (ν : Measure (X r)) (k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ (C : Code r k M L) (G : Set (X r)), MeasurableSet G ∧
    1-p ≤ ν.real G ∧ ∀ x ∈ G, Good C ε δ x

def ForEveryLaw (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∀ ν : Measure (X r), IsProbabilityMeasure ν → Budget ν k L ε δ p M

def Everywhere (r k : ℕ) (L ε δ : ℝ) (M : ℕ) :=
  ∃ C : Code r k M L, ∀ x : X r, Good C ε δ x

def project (x : Vec r) : X r := ⟨clip x,clip_cube x⟩

lemma project_meas : Measurable (project (r:=r)) :=
  clip_meas.subtype_mk

lemma project_fix {x : Vec r} (v : Cube x) : project x = ⟨x,v⟩ :=
  Subtype.ext (clip_fixed v)

def Code.extend (C : Code r k M L) (l : 0 ≤ L) : RealCode r k M L where
  analog x := (C.signal (project x)).val
  digital x := C.message (project x)
  decode m z := (C.decoder (m,z)).val
  bounded _ := (C.signal _).property
  lip := by
    intro x y t hx hy u g
    apply (within_dist (mul_nonneg l u)).mpr
    rw [project_fix hx,project_fix hy]
    exact (C.speed ⟨x,hx⟩ ⟨y,hy⟩).trans
      (mul_le_mul_of_nonneg_left ((within_dist u).mp g) l)

lemma Code.legal (C : Code r k M L) (l : 0 ≤ L) : Legal (C.extend l) :=
  ⟨C.tag.comp project_meas,measurable_subtype_coe.comp C.table⟩

lemma Code.works (C : Code r k M L) (l : 0 ≤ L) (a : 0 ≤ ε) (d : 0 ≤ δ)
    {x : Vec r} (v : Cube x) (h : Good C ε δ (project x)) :
    (C.extend l).Good ε δ x := by
  rw [good_iff_add _ _ a d]
  intro w hw
  have g := h w hw
  change ‖(C.decoder (C.message (project x), (C.signal (project x)).val + w)).val - x‖ ≤ ε
  rw [project_fix v] at g ⊢
  exact g

def inside (C : RealCode r k M L) (c : Legal C) (l : 0 ≤ L) : Code r k M L where
  signal x := ⟨C.analog x.val,C.bounded x.property⟩
  speed x y := (analog_lipschitz C l).dist_le_mul _ x.property _ y.property
  message x := C.digital x.val
  decoder t := project (C.decode t.1 t.2)
  tag := c.digital.comp measurable_subtype_coe
  table := project_meas.comp c.decode

lemma inside_good (C : RealCode r k M L) (c : Legal C) (l : 0 ≤ L)
    (a : 0 ≤ ε) (d : 0 ≤ δ) {x : X r} (g : C.Good ε δ x.val) :
    Good (inside C c l) ε δ x := by
  intro w hw
  rw [← dist_eq_norm,dist_comm]
  have h := (good_iff_add C _ a d).mp g w hw
  rw [← dist_eq_norm,dist_comm] at h
  exact (clip_near x.property _).trans ((min_le_right _ _).trans h)

lemma val_prior (u : IsProbabilityMeasure ν) : Channel.Prior (ν.map Subtype.val) := by
  refine ⟨prob_map u measurable_subtype_coe,?_⟩
  rw [ae_iff]
  change ν.map Subtype.val (unitBox r)ᶜ = 0
  rw [Measure.map_apply measurable_subtype_coe (box_measurable _).compl]
  exact ae_iff.mp (Filter.Eventually.of_forall fun x : X r => x.property)

lemma val_project (u : Channel.Prior μ) :
    (μ.map project).map Subtype.val = μ := by
  rw [Measure.map_map measurable_subtype_coe project_meas]
  conv_rhs => rw [← Measure.map_id (μ:=μ)]
  apply Measure.map_congr
  filter_upwards [u.2] with x hx
  exact clip_fixed hx

theorem budget_iff (u : IsProbabilityMeasure ν) (l : 0 ≤ L) (a : 0 ≤ ε) (d : 0 ≤ δ) :
    Budget ν k L ε δ p M ↔
      ∃ C : RealCode r k M L, Channel.Pass C (ν.map Subtype.val) ε δ p := by
  constructor
  · rintro ⟨C,G,b,m,h⟩
    refine ⟨C.extend l,C.legal l,(project ⁻¹' G)ᶜ,(project_meas b).compl,?_,?_⟩
    · have eq : Subtype.val ⁻¹' (project ⁻¹' G)ᶜ = Gᶜ := by
        ext x
        simp only [Set.mem_preimage,Set.mem_compl_iff,project_fix x.property]
      rw [Measure.real,Measure.map_apply measurable_subtype_coe (project_meas b).compl,eq]
      change ν.real Gᶜ ≤ p
      rw [measureReal_compl b,measureReal_univ_eq_one]
      linarith
    exact fun x hx hE => C.works l a d hx (h _ (not_not.mp hE))
  rintro ⟨C,H⟩
  obtain ⟨G,b,m,h⟩ := H.goodSet (val_prior u)
  rw [Measure.real,Measure.map_apply measurable_subtype_coe b] at m
  exact ⟨inside C H.1 l,Subtype.val ⁻¹' G,measurable_subtype_coe b,m,
    fun x hx => inside_good C H.1 l a d (h _ hx).2⟩

theorem every_law_iff (l : 0 ≤ L) (a : 0 ≤ ε) (d : 0 ≤ δ) :
    ForEveryLaw r k L ε δ p M ↔ Channel.Worst r k L ε δ p M := by
  constructor
  · intro h μ u
    have v := prob_map u.1 project_meas
    have f := (budget_iff v l a d).mp (h _ v)
    rwa [val_project u] at f
  exact fun h ν v => (budget_iff v l a d).mpr (h _ (val_prior v))

theorem everywhere_iff (l : 0 ≤ L) (a : 0 ≤ ε) (d : 0 ≤ δ) :
    Everywhere r k L ε δ M ↔ Channel.AllPoints r k L ε δ M := by
  constructor
  · rintro ⟨C,H⟩
    exact ⟨C.extend l,C.legal l,fun x hx => C.works l a d hx (H _)⟩
  rintro ⟨C,c,h⟩
  exact ⟨inside C c l,fun x => inside_good C c l a d (h x.val x.property)⟩

/-- The probability in the subtype formulation is normalized cube volume. -/
def volumeLaw (r : ℕ) : Measure (X r) := (uniform r).map project

instance (r : ℕ) : IsProbabilityMeasure (volumeLaw r) :=
  prob_map (uniform_prior r).1 project_meas

theorem theorem_one (r k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ L ε δ p : ℝ, Admissible L ε δ p →
      Order (Everywhere r k L ε δ) (allPrice r k (1/ε) L δ) D ∧
      Order (ForEveryLaw r k L ε δ p) (riskPrice r k (1/ε) L δ p) D ∧
      Order (Budget (volumeLaw r) k L ε δ p) (riskPrice r k (1/ε) L δ p) D := by
  obtain ⟨D,a,h⟩ := Channel.theorem_one r k
  refine ⟨D,a,?_⟩
  intro L ε δ p w
  have l := zero_le_one.trans w.slope
  have u := w.acc.le
  have d := w.noise
  have g : Budget (volumeLaw r) k L ε δ p = UniformBudget r k L ε δ p := by
    funext M
    apply propext
    rw [budget_iff (by infer_instance) l u d,volumeLaw,val_project (uniform_prior r)]
  rw [g,show Everywhere r k L ε δ = Channel.AllPoints r k L ε δ from
    funext fun _ => propext (everywhere_iff l u d),
    show ForEveryLaw r k L ε δ p = Channel.Worst r k L ε δ p from
    funext fun _ => propext (every_law_iff l u d)]
  exact h L ε δ p w

end
end Channel.Domain
