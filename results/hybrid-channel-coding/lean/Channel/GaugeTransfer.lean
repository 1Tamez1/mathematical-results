import Channel.GaugeSlope

/-! A scale change acts on the analog map and on the receiver.
It retains each original good point and the entire digital alphabet. -/
namespace Channel.Modulus.Gauge
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {ω ψ : ℝ → ℝ} {a b ε δ p : ℝ} {r M : ℕ}

def Transfer (ω : ℝ → ℝ) (δ : ℝ) (ψ : ℝ → ℝ) (a : ℝ) :=
  ∀ (r M : ℕ) (C : Code r M ω), ∃ D : Code r M ψ,
    ∀ x, Cube x → ∀ ε, C.Good ε δ x → D.Good ε a x

lemma Transfer.all (g : Transfer ω δ ψ a) (c : All r ω ε δ M) : All r ψ ε a M := by
  obtain ⟨C,c⟩ := c
  obtain ⟨D,t⟩ := g _ _ C
  exact ⟨D,fun x u => t x u _ (c x u)⟩

lemma Transfer.fixed (g : Transfer ω δ ψ a) {μ : Measure (Vec r)}
    (c : ∃ C : Code r M ω, Pass C μ ε δ p) : ∃ D : Code r M ψ, Pass D μ ε a p := by
  obtain ⟨C,E,e,b,h⟩ := c
  obtain ⟨D,t⟩ := g _ _ C
  exact ⟨D,E,e,b,fun x u v => t x u _ (h x u v)⟩

lemma Transfer.worst (g : Transfer ω δ ψ a) (c : Worst r ω ε δ p M) :
    Worst r ψ ε a p M := fun _ h => g.fixed (c _ h)

lemma zero_mem (r : ℕ) : Cube (0 : Vec r) := fun _ => ⟨le_rfl,zero_le_one⟩

lemma new_signal (C : Code r M ω) (f : Vec r → Vec 1) (g : Vec 1 → Vec 1)
    (u : ∀ x, Cube x → Cube (f x)) (h : Controlled ψ f) (m : Measurable g)
    (e : ∀ x, Cube x → ∀ z, Within a (f x) z → Within δ (C.analog x) (g z)) :
    ∃ D : Code r M ψ, ∀ x, Cube x → ∀ ε, C.Good ε δ x → D.Good ε a x := by
  let D : Code r M ψ := {
    analog := f, digital := C.digital, decode := fun i z => C.decode i (g z),
    bounded := fun x => u x, control := h, tag := C.tag,
    table := C.table.comp (measurable_fst.prodMk (m.comp measurable_snd)) }
  exact ⟨D,fun x v _ q z t => q _ (e x v z t)⟩

lemma from_one (w : Gauge ψ) (ω : ℝ → ℝ) (a : ℝ) : Transfer ω 1 ψ a := by
  intro r M C
  refine new_signal C (fun _ => 0) (fun _ => 0) (fun _ _ => zero_mem _) ?_
    measurable_const (fun _ v _ _ => (within_dist zero_le_one).mpr
      (cube_dist (C.bounded v) (zero_mem _)))
  exact fun _ _ u v => Within.self _ (w.nonneg ⟨dist_nonneg,cube_dist u v⟩)

lemma effective_mem (w : Gauge ω) (d : 0 ≤ δ) : effective ω δ ∈ Set.Icc (0:ℝ) 1 := by
  unfold effective
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨le_min zero_le_one (div_nonneg (by positivity) w.scale_nonneg),min_le_left _ _⟩

theorem upper (w : Gauge ω) (δ : ℝ) :
    Transfer (normalized ω) (effective ω δ) ω δ := by
  rcases w.scale_nonneg.eq_or_lt with q|q
  · rw [effective,if_pos q.symm]
    exact from_one w _ _
  rw [effective,if_neg q.ne']
  rcases min_choice (1:ℝ) (2*δ/scale ω) with e|e
  · rw [e]
    exact from_one w _ _
  rw [e]
  intro r M C
  let f (x : Vec r) (i : Fin 1) := scale ω * C.analog x i / 2
  let g (z : Vec 1) (i : Fin 1) := 2*z i/scale ω
  refine new_signal C f g ?_ ?_ (by unfold g; fun_prop) ?_
  · intro x u i
    have t := C.bounded u i
    exact ⟨div_nonneg (mul_nonneg q.le t.1) (by norm_num),
      half_le_self (mul_nonneg q.le t.1) |>.trans (mul_le_one₀ (scale_le ω) t.1 t.2)⟩
  · intro x y u v i
    have k := C.control u v i
    rw [normalized,if_neg q.ne'] at k
    have a := (le_div_iff₀' q).mp (sub_le_iff_le_add'.mpr k.1)
    have b := (le_div_iff₀' q).mp (sub_le_iff_le_add'.mpr k.2)
    have h := w.twice (show dist x y ∈ Set.Icc (0:ℝ) 1 from ⟨dist_nonneg,cube_dist u v⟩)
    unfold f
    constructor <;> linarith
  intro x _ z hz i
  obtain ⟨a,b⟩ := hz i
  unfold f at a b
  unfold g
  constructor
  · rw [← add_div,le_div_iff₀ q]
    linarith
  rw [← sub_le_iff_le_add,div_sub_div_same,div_le_iff₀ q]
  linarith

theorem lower (w : Gauge ω) (d : 0 ≤ δ) :
    Transfer ω δ (normalized ω) (effective ω δ / 8) := by
  intro r M C
  rcases w.scale_nonneg.eq_or_lt with q|q
  · refine new_signal C (fun _ => 0) (fun _ => C.analog 0) (fun _ _ => zero_mem _) ?_
      measurable_const ?_
    · exact fun _ _ u v => Within.self _ (w.shape.gauge.nonneg ⟨dist_nonneg,cube_dist u v⟩)
    intro x u z _
    rw [w.constant q.symm C u (zero_mem r)]
    exact Within.self _ d
  let f (x : Vec r) (i : Fin 1) := 1/2 + (C.analog x i - C.analog 0 i)/(4*scale ω)
  let g (z : Vec 1) (i : Fin 1) := C.analog 0 i + 4*scale ω*(z i - 1/2)
  have t : 0 < 4*scale ω := by positivity
  refine new_signal C f g ?_ ?_ (by unfold g; fun_prop) ?_
  · intro x u i
    have l := (within_dist (by positivity : 0 ≤ 2*scale ω)).mpr (w.span C u (zero_mem _)) i
    have a : -(1/2:ℝ) ≤ (C.analog x i - C.analog 0 i)/(4*scale ω) :=
      (le_div_iff₀ t).mpr (by linarith [l.2])
    have b : (C.analog x i - C.analog 0 i)/(4*scale ω) ≤ (1/2:ℝ) :=
      (div_le_iff₀ t).mpr (by linarith [l.1])
    unfold f
    constructor <;> linarith
  · intro x y u v i
    have a := w.control C.control u v i
    have p := w.envelope_nonneg (show 0 ≤ dist x y from dist_nonneg)
    unfold f
    rw [normalized,if_neg q.ne']
    constructor <;>
      rw [add_assoc,add_le_add_iff_left,← sub_le_iff_le_add',
        div_sub_div_same,div_le_div_iff₀ t q] <;>
      linarith [mul_le_mul_of_nonneg_right a.1 q.le,
        mul_le_mul_of_nonneg_right a.2 q.le,mul_nonneg q.le p]
  intro x u z hz i
  have b : 4*scale ω*(effective ω δ/8) ≤ δ := by
    have a : effective ω δ ≤ 2*δ/scale ω := by rw [effective,if_neg q.ne']; exact min_le_right _ _
    linarith [(le_div_iff₀ q).mp a]
  have h := hz i
  have j := mul_le_mul_of_nonneg_left h.1 t.le
  have k := mul_le_mul_of_nonneg_left h.2 t.le
  unfold f at j k
  rw [mul_add,mul_div_cancel₀ _ t.ne'] at j
  rw [mul_add,mul_add,mul_div_cancel₀ _ t.ne'] at k
  unfold g
  constructor <;> linarith

end
end Channel.Modulus.Gauge
