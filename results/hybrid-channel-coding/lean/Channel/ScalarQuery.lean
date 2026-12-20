import Channel.ScalarOrders

/-! Side information with a scalar output subject to a concave modulus.
We cap input distances at one, which imposes no extra constraint on
scalar reports in [0,1] at distances above one. -/
namespace Channel.ScalarQuery
open MeasureTheory Presentation.Mesh Query
open scoped Classical
noncomputable section

variable {d s m r M B : ℕ} {P : Problem d s m} {ω : ℝ → ℝ} {μ : Measure (Vec d)}
  {ε δ p C J : ℝ}

structure Code (P : Problem d s m) (M : ℕ) (ω : ℝ → ℝ) where
  analog : Vec d → Vec 1
  digital : Vec d → Fin M
  decode : Fin M → Vec s → Vec 1 → Vec m
  bounded : ∀ x ∈ P.domain, Cube (analog x)
  control : ∀ x ∈ P.domain, ∀ y ∈ P.domain,
    Within (ω (min 1 (dist x y))) (analog x) (analog y)
  tag : Measurable digital
  table : Measurable (fun z : Fin M × Vec s × Vec 1 => decode z.1 z.2.1 z.2.2)

def Good (F : Code P M ω) (ε δ : ℝ) (x : Vec d) :=
  ∀ z, Within δ (F.analog x) z →
    dist (P.value x) (F.decode (F.digital x) (P.side x) z) ≤ ε

lemma additive (F : Code P M ω) (h : 0 ≤ δ) (x : Vec d) :
    Good F ε δ x ↔ ∀ w : Vec 1, ‖w‖ ≤ δ →
      ‖F.decode (F.digital x) (P.side x) (F.analog x + w) - P.value x‖ ≤ ε := by
  constructor
  · intro g w hw
    rw [← dist_eq_norm,dist_comm]
    apply g
    rw [within_dist h,dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact hw
  intro g z hz
  have b : ‖z - F.analog x‖ ≤ δ := by
    rw [← dist_eq_norm,dist_comm]
    exact (within_dist h).mp hz
  rw [dist_comm,dist_eq_norm]
  simpa using g _ b

def Fixed (P : Problem d s m) (μ : Measure (Vec d)) (ω : ℝ → ℝ) (ε δ p : ℝ) (M : ℕ) :=
  ∃ (F : Code P M ω) (E : Set (Vec d)), MeasurableSet E ∧ μ.real E ≤ p ∧
    ∀ x ∈ P.domain, x ∉ E → Good F ε δ x

def Worst (P : Problem d s m) (ω : ℝ → ℝ) (ε δ p : ℝ) (M : ℕ) :=
  ∀ μ, Query.Prior P μ → Fixed P μ ω ε δ p M

def All (P : Problem d s m) (ω : ℝ → ℝ) (ε δ : ℝ) (M : ℕ) :=
  ∃ F : Code P M ω, ∀ x ∈ P.domain, Good F ε δ x

section

variable (A : Chart P r B C) (h : Modulus.Shape ω) (F : Modulus.Code r M ω)

def report (h : Modulus.Shape ω) : Code P (B*M) ω where
  analog x := F.analog (A.feature x)
  digital x := join B M (A.index x,F.digital (A.feature x))
  decode j b z := let v := (join B M).symm j
                  A.combine v.1 b (F.decode v.2 z)
  bounded x hx := F.bounded (A.mem x hx)
  control := by
    intro x hx y hy i
    have ax := A.mem x hx
    have ay := A.mem y hy
    have a := Modulus.cube_dist ax ay
    have v := le_min a (A.nonexp x hx y hy)
    have g := h.mono ⟨dist_nonneg,a⟩ ⟨le_min zero_le_one dist_nonneg,min_le_left _ _⟩ v
    exact ⟨(F.control ax ay i).1.trans (add_le_add le_rfl g),
      (F.control ax ay i).2.trans (add_le_add le_rfl g)⟩
  tag := (show Measurable (join B M) from Measurable.of_discrete).comp
    (A.index_meas.prodMk (F.tag.comp A.feature_meas))
  table := by
    have u : Measurable (fun z : Fin (B*M) × Vec s × Vec 1 => (join B M).symm z.1) :=
      (show Measurable (join B M).symm from Measurable.of_discrete).comp measurable_fst
    exact A.combine_meas.comp (u.fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (F.table.comp (u.snd.prodMk (measurable_snd.comp measurable_snd)))))

lemma report_good (c : 0 < C) (u : 0 ≤ ε)
    {x : Vec d} (v : x ∈ P.domain) (g : F.Good (ε/C) δ (A.feature x)) :
    Good (report A F h) ε δ x := by
  intro z hz
  have t := (within_dist (div_nonneg u c.le)).mp (g _ hz)
  simp only [report,Equiv.symm_apply_apply]
  exact (A.correct x v _).trans ((mul_le_mul_of_nonneg_left t c.le).trans_eq
    (mul_div_cancel₀ _ c.ne'))

include A h

lemma all_up (c : 0 < C) (u : 0 ≤ ε) (w : Modulus.All r ω (ε/C) δ M) :
    All P ω ε δ (B*M) := by
  obtain ⟨G,g⟩ := w
  exact ⟨report A G h,fun x v => report_good A h G c u v (g _ (A.mem x v))⟩

lemma worst_up (c : 0 < C) (u : 0 ≤ ε) (w : Modulus.Worst r ω (ε/C) δ p M) :
    Worst P ω ε δ p (B*M) := by
  intro ν prior
  obtain ⟨G,E,b,z,g⟩ := w _ (A.law prior)
  exact ⟨report A G h,A.feature ⁻¹' E,A.feature_meas b,(prob_event A.feature_meas b).trans_le z,
    fun x v t => report_good A h G c u v (g _ (A.mem x v) t)⟩

end

section

variable (A : Slice P r J) (h : Modulus.Shape ω) (F : Code P M ω)

def restrictTo (h : Modulus.Shape ω) : Modulus.Code r M ω where
  analog x := F.analog (A.point x)
  bounded := fun _ v => F.bounded _ (A.inside _ v)
  control := by
    intro x y vx vy i
    have j := h.mono ⟨le_min zero_le_one dist_nonneg,min_le_left _ _⟩
      ⟨dist_nonneg,Modulus.cube_dist vx vy⟩
      ((min_le_right _ _).trans (A.nonexp x vx y vy))
    have v := F.control _ (A.inside x vx) _ (A.inside y vy) i
    exact ⟨v.1.trans (add_le_add le_rfl j),v.2.trans (add_le_add le_rfl j)⟩
  digital x := F.digital (A.point x)
  decode i z := clip (A.read (F.decode i A.fixed z))
  tag := F.tag.comp A.point_meas
  table := clip_meas.comp (A.read_meas.comp (F.table.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))))

lemma restriction_good (j : 0 ≤ J) (u : 0 ≤ ε) {x : Vec r} (vx : Cube x)
    (w : Good F ε δ (A.point x)) : (restrictTo A F h).Good (min 1 (J*ε)) δ x := by
  intro z hz
  have g := w _ hz
  rw [A.constant _ vx] at g
  apply (within_dist (le_min zero_le_one (mul_nonneg j u))).mpr
  exact (clip_near vx _).trans (min_le_min le_rfl
    ((A.correct _ vx _).trans (mul_le_mul_of_nonneg_left g j)))

include A h

lemma all_down (j : 0 ≤ J) (u : 0 ≤ ε) (w : All P ω ε δ M) :
    Modulus.All r ω (min 1 (J*ε)) δ M := by
  obtain ⟨G,g⟩ := w
  exact ⟨restrictTo A G h,fun x v => restriction_good A h G j u v (g _ (A.inside x v))⟩

lemma fixed_down (j : 0 ≤ J) (u : 0 ≤ ε)
    (w : Fixed P (A.law (uniform r)) ω ε δ p M) :
    Modulus.Uniform r ω (min 1 (J*ε)) δ p M := by
  obtain ⟨G,E,z,b,g⟩ := w
  exact ⟨restrictTo A G h,A.point ⁻¹' E,A.point_meas z,(prob_event A.point_meas z).trans_le b,
    fun x v q => restriction_good A h G j u v (g _ (A.inside x v) q)⟩

end
end
end Channel.ScalarQuery
