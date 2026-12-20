import Channel.ScalarCones
import Channel.Diffuse

/-! Interpolate between the two bounds with a single coefficient
common to all messages. The possible exception for a fixed input
has only finitely many coefficients in the unit interval. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

variable {r n M : ℕ} {ε L : ℝ} {exactly : Bool} {F : Node r n → ℝ}

def mix (t : ℝ) := max 0 (min 1 t)

lemma mix_range (t : ℝ) : 0 ≤ mix t ∧ mix t ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma mix_eq {t : ℝ} (g : t ∈ Set.Icc (0:ℝ) 1) : mix t = t := by
  rw [mix,min_eq_right g.2,max_eq_right g.1]

def atSeed (F : Node r n → ℝ) (t : ℝ) (x : Vec r) :=
  (1-mix t)*lo F x + mix t*hi F x

lemma atSeed_meas (F : Node r n → ℝ) :
    Measurable (fun z : ℝ × Vec r => atSeed F z.1 z.2) := by
  have v : Measurable mix := by unfold mix; fun_prop
  have a := (cont (lo_move F)).measurable
  have b := (cont (hi_move F)).measurable
  exact ((measurable_const.sub (v.comp measurable_fst)).mul (a.comp measurable_snd)).add
    ((v.comp measurable_fst).mul (b.comp measurable_snd))

lemma atSeed_lip (F : Node r n → ℝ) (t : ℝ) (x y : Vec r) :
    atSeed F t x ≤ atSeed F t y + dist x y := by
  obtain ⟨g,b⟩ := mix_range t
  unfold atSeed
  linarith [mul_le_mul_of_nonneg_left (lo_move F x y) (sub_nonneg.mpr b),
    mul_le_mul_of_nonneg_left (hi_move F x y) g]

lemma Fit.sandwich (f : Fit F ε) (t : ℝ) {x : Vec r} (v : Cube x) :
    lo F x ≤ atSeed F t x ∧ atSeed F t x ≤ hi F x := by
  have a := (f.inside v).2.1
  obtain ⟨g,b⟩ := mix_range t
  unfold atSeed
  constructor <;> linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr b),
    mul_le_mul_of_nonneg_left a g]

lemma Fit.band_seed (f : Fit F ε) (t : ℝ) {x : Vec r} (v : Cube x) :
    0 ≤ atSeed F t x ∧ atSeed F t x ≤ 1 := by
  obtain ⟨a,_,b⟩ := f.inside v
  obtain ⟨p,q⟩ := f.sandwich t v
  exact ⟨a.trans p,q.trans (b.trans ((sub_le_self _ (rad_pos n).le).trans f.coarse))⟩

def Safe (exactly : Bool) (F : Node r n → ℝ) (t : ℝ) (x : Vec r) :=
  exactly = true ∨ lo F x = hi F x ∨ atSeed F t x ∉ Set.range F

lemma safe_ae (exactly : Bool) (F : Node r n → ℝ) (x : Vec r) :
    ∀ᵐ t ∂Ray.shiftLaw, Safe exactly F t x := by
  let c (a : Node r n) := (F a-lo F x)/(hi F x-lo F x)
  have w : ∀ᵐ t : ℝ ∂volume, t ∉ Set.range c :=
    (ae_iff.mpr (by simpa using (Set.finite_range c).measure_zero volume))
  have d : ∀ᵐ t ∂Ray.shiftLaw, t ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  filter_upwards [d,ae_restrict_of_ae w] with t b g
  by_cases z : lo F x = hi F x
  · exact Or.inr (Or.inl z)
  refine Or.inr (Or.inr (fun p => g ?_))
  obtain ⟨a,h⟩ := p
  refine ⟨a,?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm z))).mpr
  rw [h,atSeed,mix_eq b]
  ring

lemma Fit.represented (f : Fit F ε) {t : ℝ} {x : Vec r} (v : Cube x)
    (s : Safe exactly F t x) :
    ∃ a b, Cross exactly F (atSeed F t x) a b ∧ Within ε x (Digital.center a) ∧
      Within ε x (Digital.center b) := by
  obtain ⟨p,q⟩ := f.sandwich t v
  by_cases w : lo F x = hi F x
  · obtain ⟨a,j,k,m⟩ := bridge F v
    have e : Within ε x (Digital.center a) :=
      (within_dist f.positive.le).mpr (j.trans f.room.le)
    exact ⟨a,a,⟨by linarith,by linarith,Or.inr (Or.inl rfl)⟩,e,e⟩
  obtain ⟨a,b,c,d,e,g⟩ := f.ends v
  exact ⟨a,b,⟨c.trans p,q.trans d,by unfold Safe at s; tauto⟩,e,g⟩

end
end Channel.ScalarPlan
