import Channel.Spike

/-! A counterexample if one drops concavity and simply substitutes the
original gauge into the formula of Theorem 7. The example is fixed,
independent of accuracy. Every signal actually has speed at most one. -/
namespace Channel.Modulus.Spike
open Filter Set Presentation.Mesh
open scoped Classical Topology
noncomputable section

lemma valley_ratio (n : ℕ) : slope value (eps n) = 1 := by
  rw [slope,trough,div_self (first n).1.ne']

lemma not_steep : ¬ Steep value := by
  intro h
  obtain ⟨n,q⟩ := (tendsto_atTop.mp (h.comp tends) 2).exists
  change 2 ≤ slope value (eps n) at q
  rw [valley_ratio] at q
  norm_num at q

lemma peaks : Tendsto (fun n => slope value (eps n ^ 2)) atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_inv_nhdsGT_zero.comp tends)
  intro n
  have p := (first n).1
  change (eps n)⁻¹ ≤ value (eps n ^ 2)/(eps n ^ 2)
  rw [le_div_iff₀ (by positivity)]
  simpa only [sq,← mul_assoc,inv_mul_cancel₀ p.ne',one_mul] using
    (show (eps n)⁻¹ * eps n * eps n ≤ value (eps n ^ 2) from by
      rw [inv_mul_cancel₀ p.ne',one_mul]
      exact high n)

lemma not_finite : ¬ FiniteSlope value := by
  rintro ⟨x,h⟩
  have v := (tendsto_nhdsWithin_iff.mp tends).1
  have w : Tendsto (fun n => eps n ^ 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using v.pow 2,
      Eventually.of_forall (fun n => pow_pos (first n).1 2)⟩
  exact not_tendsto_nhds_of_tendsto_atTop peaks _ (h.comp w)

theorem not_concave : ¬ ConcaveOn ℝ (Icc 0 1) value := by
  intro h
  have s : Shape value :=
    ⟨gauge.zero,gauge.mono,continuous.continuousOn,h,fun _ _ => above _⟩
  exact (dichotomy s).elim not_finite not_steep

theorem control_iff {r : ℕ} (f : Vec r → Vec 1) : Controlled value f ↔ Controlled id f := by
  constructor
  · intro c x y u v
    apply (within_dist dist_nonneg).mpr
    have q := (tendsto_nhdsWithin_iff.mp tends).1.add_const (dist x y)
    rw [zero_add] at q
    apply ge_of_tendsto q
    refine Eventually.of_forall fun n => ?_
    have h := gauge.chain c u v
      (show eps n ∈ Ioc (0:ℝ) 1 from ⟨(first n).1,(first n).2.trans (by norm_num)⟩)
    rwa [Gauge.line,trough,valley_ratio,one_mul] at h
  intro c x y u v
  exact (within_dist (dist_nonneg.trans (above _))).mpr
    (((within_dist dist_nonneg).mp (c u v)).trans (above _))

lemma unchanged (ω ψ : ℝ → ℝ) (δ : ℝ)
    (h : ∀ (r : ℕ) (f : Vec r → Vec 1), Controlled ω f → Controlled ψ f) :
    Gauge.Transfer ω δ ψ δ := by
  intro r M C
  exact ⟨⟨C.analog,C.digital,C.decode,C.bounded,h r C.analog C.control,C.tag,C.table⟩,
    fun _ _ _ q => q⟩

lemma naive (n : ℕ) : rate 1 value (eps n) (eps n ^ 2) (eps n) = 1 := by
  let e := eps n
  have u : 0 < e := (first _).1
  have a : (1/e)^2*e^2 = 1 := by rw [← mul_pow,one_div_mul_cancel u.ne',one_pow]
  have b : e ≤ max (e^2) (value (e*e)) := (by rw [← sq]; exact high n : e ≤ value (e*e)).trans
    (le_max_right _ _)
  change max (max 1 ((1/e)^2*e^2)) ((1/e)^1*(e^2/max (e^2) (value (e*e)))) = _
  rw [a,max_self,pow_one,max_eq_left]
  rw [one_div,inv_mul_eq_div,div_le_iff₀ u,one_mul,div_le_iff₀ (u.trans_le b)]
  exact (sq e).le.trans (mul_le_mul_of_nonneg_left b u.le)

lemma actual (n : ℕ) : rate 1 id (eps n) (eps n ^ 2) (eps n) = 1/eps n := by
  let e := eps n
  have u : 0 < e := (first _).1
  have v : e ≤ 1 := (first _).2.trans (by norm_num)
  have a : (1/e)^2*e^2 = 1 := by rw [← mul_pow,one_div_mul_cancel u.ne',one_pow]
  change max (max 1 ((1/e)^2*e^2)) ((1/e)^1*(e^2/max (e^2) (e*e))) = _
  rw [a,max_self,pow_one,← sq,max_self,div_self (by positivity),mul_one,
    max_eq_right ((one_le_div u).mpr v)]

theorem separation (n : ℕ) :
    let e := eps n
    Admissible 1 e (e^2) e ∧ rate 1 value e (e^2) e = 1 ∧
    Order (Worst 2 value e (e^2) e) (1/e) (factor 1) ∧
    Order (Uniform 2 value e (e^2) e) (1/e) (factor 1) := by
  let e := eps n
  have u : 0 < e := (first _).1
  have b : e ≤ 1/2 := (first _).2
  have v : e ≤ 1 := b.trans (by norm_num)
  have d : 0 < e^2 := by positivity
  have t : e^2 ≤ 1 := pow_le_one₀ u.le v
  have s : Shape id := ⟨rfl,fun _ _ _ _ h => h,continuousOn_id,
    concaveOn_id (convex_Icc _ _),fun _ _ => le_rfl⟩
  have y := positive s 1 u v d t u.le b
  rw [actual n] at y
  obtain ⟨⟨l,A,q,h⟩,⟨j,B,z,f⟩⟩ := y
  have down := unchanged value id (e^2) (fun _ f => (control_iff f).mp)
  have up := unchanged id value (e^2) (fun _ f => (control_iff f).mpr)
  exact ⟨⟨le_rfl,u,v,d.le,t,u.le,b⟩,naive n,
    ⟨fun i x => l i (down.worst x),A,up.worst q,h⟩,
    fun i x => j i (down.fixed x),B,up.fixed z,f⟩

theorem unbounded :
    Tendsto (fun n => (size 2 value (eps n) (eps n ^ 2) (eps n) : ℝ)) atTop atTop := by
  have h := tendsto_inv_nhdsGT_zero.comp tends
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [tendsto_atTop.mp h (factor 1*b)] with n g
  have t := (separation n).2.2.1.minimum_bounds.2.1
  rw [one_div] at t
  exact le_of_mul_le_mul_left ((show factor 1*b ≤ (eps n)⁻¹ from g).trans t)
    (zero_lt_one.trans_le (factor_ge 1))

end
end Channel.Modulus.Spike
