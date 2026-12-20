import Channel.ScalarRank
import Channel.Simplex

/-! The scalar-modulus theorem on the whole uniform simplex. The
stretch of the spacing map costs at most the same factor in any of
the allowed moduli, by concavity. -/
namespace Channel.Modulus
open scoped Classical
noncomputable section

lemma total_shrink (m : ℕ) {ω : ℝ → ℝ} {ε δ c p : ℝ} (u : 0 < ε) (v : ε ≤ 1)
    (b : 0 ≤ δ) (w : 1 ≤ c) :
    total m ω ε δ p ≤ c * total m ω ε (δ/c) p := by
  have t := zero_lt_one.trans_le w
  rcases b.eq_or_lt with z|z
  · rw [← z,zero_div]
    exact le_mul_of_one_le_left (zero_le_one.trans (total_one _ _ u v _ _)) w
  have g : 0 < δ/c := by positivity
  have a : stage ω ε δ p ≤ c * stage ω ε (δ/c) p := by
    rw [stage,stage,← mul_div_assoc,mul_div_cancel₀ _ t.ne']
    exact div_le_div_of_nonneg_left b (lt_max_of_lt_left g)
      (max_le_max (div_le_self b w) le_rfl)
  rw [total,if_neg z.ne',total,if_neg g.ne',rate,rate,
    mul_max_of_nonneg _ _ t.le,mul_max_of_nonneg _ _ t.le]
  refine max_le_max (max_le_max (by simpa using w : 1 ≤ c*1) ?_) ?_
  · rw [mul_left_comm c,mul_div_cancel₀ _ t.ne']
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left a (by positivity)

end
end Channel.Modulus

namespace Channel.ScalarQuery
open MeasureTheory Presentation.Mesh Query Simplex
open scoped Classical
noncomputable section

variable {ω : ℝ → ℝ} {r M : ℕ} {ε δ p : ℝ}
variable (F : Code (task r) M ω) (a : Vec r → Fin (count r))

def scaled (x : Vec r) : Vec 1 := (stretch r)⁻¹ • F.analog (spacings x)

lemma scaled_control (s : Modulus.Shape ω) : Modulus.Controlled ω (scaled F) := by
  intro x y v w
  have t : dist x y ∈ Set.Icc (0:ℝ) 1 := ⟨dist_nonneg,Modulus.cube_dist v w⟩
  have q : min 1 (dist (spacings x) (spacings y)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one dist_nonneg,min_le_left _ _⟩
  apply (within_dist (dist_nonneg.trans (s.lower _ t))).mpr
  rw [scaled,scaled,scaled_dist (inv_nonneg.mpr (stretch_pos _).le),
    inv_mul_le_iff₀ (stretch_pos r)]
  have g := F.control _ (spacings_in v) _ (spacings_in w)
  have f := (within_dist (q.1.trans (s.lower _ q))).mp g
  refine f.trans (Modulus.dilation s t q (stretch_one r) ((min_le_right _ _).trans ?_))
  exact (spacings_dist x y).trans_eq (by unfold stretch; ring)

def replayValue (j : Fin (count r * M)) (z : Vec 1) :=
  let v := (Query.join (count r) M).symm j
  clip (unsort r v.1 (F.decode v.2 0 (stretch r • z)))

lemma replay_meas : Measurable (Function.uncurry (replayValue F)) := by
  apply measurable_from_prod_countable_right
  intro j
  let v := (Query.join (count r) M).symm j
  have b : Measurable (fun z : Vec 1 => stretch r • z) :=
    (show Continuous (fun z : Vec 1 => stretch r • z) by fun_prop).measurable
  have t : Measurable (fun z : Vec 1 => (v.2,(0 : Vec 0),stretch r • z)) :=
    measurable_const.prodMk (measurable_const.prodMk b)
  exact clip_meas.comp ((unsort_meas r v.1).comp (F.table.comp t))

def simulated (s : Modulus.Shape ω) (b : Measurable a) : Modulus.Code r (count r*M) ω where
  analog := scaled F
  bounded := by
    intro x v i
    have h := F.bounded _ (spacings_in v) i
    rw [scaled,Pi.smul_apply,smul_eq_mul]
    have z := (stretch_pos r).le
    exact ⟨mul_nonneg (inv_nonneg.mpr z) h.1,(mul_le_of_le_one_right
      (inv_nonneg.mpr z) h.2).trans (inv_le_one_of_one_le₀ (stretch_one r))⟩
  control := scaled_control F s
  digital x := Query.join (count r) M (a x,F.digital (spacings x))
  decode := replayValue F
  tag := (show Measurable (Query.join (count r) M) from Measurable.of_discrete).comp
    (b.prodMk (F.tag.comp (spacings_cont r).measurable))
  table := replay_meas _

lemma simulation_good (s : Modulus.Shape ω) (b : Measurable a) (u : 0 ≤ ε) (d : 0 ≤ δ)
    {x : Vec r} (v : Cube x) (q : ∀ i, ord x (inverse r (a x) i) = x i)
    (g : Good F ε δ (spacings x)) :
    (simulated F a s b).Good (min 1 ((r+1:ℝ)*ε)) (δ / stretch r) x := by
  intro z hz
  have t := stretch_pos r
  have h := (within_dist (div_nonneg d t.le)).mp hz
  change dist ((stretch r)⁻¹ • F.analog (spacings x)) z ≤ δ / stretch r at h
  have w : Within δ (F.analog (spacings x)) (stretch r • z) := by
    rw [within_dist d]
    conv_lhs => lhs; rw [← smul_inv_smul₀ t.ne' (F.analog (spacings x))]
    rw [scaled_dist t.le]
    exact (le_div_iff₀' t).mp h
  have e : dist (spacings x) (F.decode (F.digital (spacings x)) 0 (stretch r • z)) ≤ ε := g _ w
  simp only [simulated,replayValue,Equiv.symm_apply_apply]
  apply (within_dist (le_min zero_le_one (by positivity))).mpr
  exact (clip_near v _).trans (min_le_min le_rfl
    ((unsort_bound q _).trans (mul_le_mul_of_nonneg_left e (by positivity))))

theorem simplex_lower (s : Modulus.Shape ω) (u : 0 ≤ ε) (d : 0 ≤ δ)
    (h : Fixed (task r) (law r) ω ε δ p M) :
    Modulus.Uniform r ω (min 1 ((r+1:ℝ)*ε)) (δ / stretch r) p (count r*M) := by
  obtain ⟨A,E,t,b,g⟩ := h
  obtain ⟨j,mj,v⟩ := ord_labels r
  rw [← spacings_law] at b
  exact ⟨simulated A j s mj,spacings ⁻¹' E,(spacings_cont _).measurable t,
    (prob_event (spacings_cont r).measurable t).trans_le b,fun x vx w =>
      simulation_good A j s mj u d vx (v x) (g _ (spacings_in vx) w)⟩

end
end Channel.ScalarQuery
