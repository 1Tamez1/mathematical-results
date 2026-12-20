import Channel.UniformSimplex
import Channel.NoiseScale

/-! Any code passing the uniform simplex prior pulls back to a code for
cube volume. The analog output is divided by a fixed dimension factor.
A finite permutation tag reverses sorting. -/
namespace Channel.Simplex
open Presentation.Mesh MeasureTheory Query
open scoped Classical
noncomputable section

variable {r k M : ℕ} {L ε δ p : ℝ}

def stretch (r : ℕ) : ℝ := ((r:ℝ)+1)*2

lemma stretch_one (r : ℕ) : 1 ≤ stretch r := by unfold stretch; linarith [Nat.cast_nonneg (α:=ℝ) r]
lemma stretch_pos (r : ℕ) : 0 < stretch r := zero_lt_one.trans_le (stretch_one r)

def unsort (r : ℕ) (j : Fin (count r)) (z : Vec (r+1)) : Vec r :=
  running (tail z) ∘ inverse r j

lemma unsort_meas (r : ℕ) (j : Fin (count r)) :
    Measurable (unsort r j) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply _).comp ((run_preserves r).measurable.comp
    (show Measurable (tail (r:=r)) by unfold tail; fun_prop))

lemma unsort_bound {j : Fin (count r)} {x : Vec r}
    (h : ∀ i, ord x (inverse r j i) = x i) (z : Vec (r+1)) :
    dist x (unsort r j z) ≤ (r+1:ℝ) * dist (spacings x) z := by
  have v : running (tail (spacings x)) = ord x := by
    have e : tail (spacings x) = gaps (ord x) := by ext; simp [tail,spacings,complete]
    rw [e,run_gaps]
  rw [dist_pi_le_iff (by positivity)]
  intro i
  conv_lhs => lhs; rw [← h i,← v]
  exact (dist_le_pi_dist _ (running (tail z)) (inverse r j i)).trans
    ((run_dist _ _).trans (mul_le_mul (by simp) (tail_le _ _) dist_nonneg (by positivity)))

variable (F : Query.Code (task r) k M L) (a : Vec r → Fin (count r))

def shrinkSignal (x : Vec r) := (stretch r)⁻¹ • F.analog (spacings x)

lemma signal_in {x : Vec r} (v : Cube x) : Cube (shrinkSignal F x) := by
  intro i
  have h := F.bounded _ (spacings_in v) i
  rw [shrinkSignal,Pi.smul_apply,smul_eq_mul]
  have z := (stretch_pos r).le
  exact ⟨mul_nonneg (inv_nonneg.mpr z) h.1,(mul_le_of_le_one_right
    (inv_nonneg.mpr z) h.2).trans (inv_le_one_of_one_le₀ (stretch_one r))⟩

lemma signal_bound (l : 0 ≤ L) {x y : Vec r} (v : Cube x) (w : Cube y) :
    dist (shrinkSignal F x) (shrinkSignal F y) ≤ L * dist x y := by
  rw [shrinkSignal,shrinkSignal,scaled_dist (inv_nonneg.mpr (stretch_pos _).le),
    inv_mul_le_iff₀ (stretch_pos r)]
  refine (F.speed _ (spacings_in v) _ (spacings_in w)).trans
    ((mul_le_mul_of_nonneg_left (spacings_dist x y) l).trans_eq ?_)
  unfold stretch
  ring

def recover (j : Fin (count r*M)) (z : Vec k) :=
  let v := (Query.join (count r) M).symm j
  clip (unsort r v.1 (F.decode v.2 0 (stretch r • z)))

lemma decoded_meas (j : Fin M) :
    Measurable (fun z : Vec k => F.decode j 0 (stretch r • z)) := by
  have ms : Measurable (fun z : Vec k => stretch r • z) :=
    (show Continuous (fun z : Vec k => stretch r • z) by fun_prop).measurable
  have v : Measurable (fun z : Vec k => (j,(0 : Vec 0),stretch r • z)) :=
    measurable_const.prodMk (measurable_const.prodMk ms)
  exact F.table.comp v

lemma back_meas (j : Fin (count r)) (i : Fin M) :
    Measurable (fun z : Vec k => clip (unsort r j (F.decode i 0 (stretch r • z)))) :=
  clip_meas.comp ((unsort_meas r j).comp (decoded_meas F i))

lemma recover_meas : Measurable (Function.uncurry (recover F)) := by
  apply measurable_from_prod_countable_right
  intro j
  let v := (Query.join (count r) M).symm j
  exact back_meas F v.1 v.2

def pull (l : 0 ≤ L) : RealCode r k (count r*M) L where
  analog := shrinkSignal F
  bounded := signal_in F
  lip := fun v w t q => (within_dist (mul_nonneg l t)).mpr
    ((signal_bound F l v w).trans (mul_le_mul_of_nonneg_left ((within_dist t).mp q) l))
  digital x := Query.join (count r) M (a x,F.digital (spacings x))
  decode := recover F

lemma pull_legal (l : 0 ≤ L) (b : Measurable a) : Legal (pull F a l) :=
  ⟨(show Measurable (Query.join (count r) M) from Measurable.of_discrete).comp
    (b.prodMk (F.tag.comp (spacings_cont r).measurable)),recover_meas _⟩

lemma pull_good (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ)
    {x : Vec r} (v : Cube x) (b : ∀ i, ord x (inverse r (a x) i) = x i)
    (g : F.Good ε δ (spacings x)) :
    (pull F a l).Good (min 1 ((r+1:ℝ)*ε)) (δ / stretch r) x := by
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
  simp only [pull,recover,Equiv.symm_apply_apply]
  apply (within_dist (le_min zero_le_one (by positivity))).mpr
  exact (clip_near v _).trans (min_le_min le_rfl
    ((unsort_bound b _).trans (mul_le_mul_of_nonneg_left e (by positivity))))

theorem pull_law (l : 0 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ)
    (h : Fixed (task r) (law r) k L ε δ p M) :
    UniformBudget r k L (min 1 ((r+1:ℝ)*ε)) (δ / stretch r) p (count r*M) := by
  obtain ⟨A,E,t,b,g⟩ := h
  obtain ⟨a,ma,v⟩ := ord_labels r
  rw [← spacings_law] at b
  exact ⟨_,pull_legal A a l ma,spacings ⁻¹' E,(spacings_cont _).measurable t,
    (prob_event (spacings_cont r).measurable t).trans_le b,fun x vx w =>
      pull_good A a l u d vx (v x) (g _ (spacings_in vx) w)⟩

end
end Channel.Simplex
