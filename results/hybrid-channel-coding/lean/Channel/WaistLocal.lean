import Channel.EncoderBoxes
import Channel.Robust

/-! A local version of the fiber bound. The obstruction is one
coefficient from Lemma 4, with independent radii for the members of
an arbitrary finite cover. Only continuity is imposed on the map. -/
namespace Channel.Waist
open Presentation.Mesh Presentation.Antipode Channel.Overlap Finset
open scoped Classical
noncomputable section

def constant (r k : ℕ) := ((↑(2*k:ℕ):ℝ)+1)^k * 2^r * 5^(r-k)

def Pays (r k : ℕ) {ι : Type} (S : Finset ι) (ρ : ι → ℝ) :=
  1 ≤ constant r k * ∑ i ∈ S, (ρ i)^(r-k)

def Tube {r k : ℕ} (f : Vec r → Vec k) (y : Vec k) (u : ℝ) :=
  ∀ (ι : Type) (S : Finset ι) (c : ι → Vec r) (ρ : ι → ℝ),
    (∀ i ∈ S, u ≤ ρ i) →
    (∀ x, Cube x → dist (f x) y ≤ u → ∃ i ∈ S, dist x (c i) ≤ ρ i) →
    Pays r k S ρ

variable {ι : Type} {S : Finset ι} {ρ : ι → ℝ} {n t r k h : ℕ} {u : ℝ}

lemma one_le_front (r k : ℕ) : 1 ≤ ((↑(2*k:ℕ):ℝ)+1)^k * 2^r :=
  one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))) (one_le_pow₀ (by norm_num))

lemma constant_pos (r k : ℕ) : 0 < constant r k := by unfold constant; positivity

theorem cost_bound (b : h ≤ k) (z : ∀ i ∈ S, 0 < ρ i)
    (e : ∀ i ∈ S, 1 ≤ ρ i * (n+1:ℕ))
    (p : 1 ≤ ((↑(2*k:ℕ):ℝ)+1)^k * ∑ i ∈ S, unitCost n r h (radius (ρ i) n)) :
    Pays r k S ρ := by
  unfold Pays constant
  by_cases a : ∀ i ∈ S, 5*ρ i ≤ 1
  · have w (i) (v : i ∈ S) : unitCost n r h (radius (ρ i) n) ≤
        (2:ℝ)^r * (5^(r-k) * ρ i^(r-k)) := by
      rw [unitCost,← mul_pow]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (width_pos _ _).le
        (width_control (e i v) (z i v)) _).trans (pow_le_pow_of_le_one
          (mul_nonneg (by norm_num) (z i v).le) (a i v) (Nat.sub_le_sub_left b r)))
        (by positivity)
    have v := sum_le_sum w
    rw [← mul_sum,← mul_sum] at v
    simpa only [mul_assoc] using p.trans (mul_le_mul_of_nonneg_left v (by positivity))
  push Not at a
  obtain ⟨i,hi,large⟩ := a
  have v := single_le_sum (f:=fun i => ρ i^(r-k))
    (fun j hj => pow_nonneg (z j hj).le _) hi
  rw [mul_assoc]
  refine one_le_mul_of_one_le_of_one_le (one_le_front _ _) ?_
  exact (one_le_pow₀ large.le (n:=r-k)).trans (by rw [mul_pow]; gcongr)

lemma grid_center (n : ℕ) (c : Vec r) (a : ℝ) :
    ∃ v : Point n r, ∀ w : Point n r, dist (sample w) c ≤ a → Close (radius a n) v w := by
  by_cases h : ∃ w : Point n r, dist (sample w) c ≤ a
  · obtain ⟨v,hv⟩ := h
    refine ⟨v,fun w hw => sample_close ?_⟩
    rw [within_dist (add_nonneg (dist_nonneg.trans hv) (dist_nonneg.trans hv))]
    exact (dist_triangle_right _ _ _).trans (add_le_add hv hw)
  exact ⟨pack fun _ => 0,fun w hw => (h ⟨w,hw⟩).elim⟩

lemma discretize {f : Vec r → Vec k} (b : ∀ x, Cube x → Cube (f x))
    (e : ContinuousOn f (unitBox r)) (v : 0 < u) (pt : 0 < t) :
    ∃ n : ℕ, 1 ≤ u * (n+1:ℕ) ∧
      UnitSteps (fun x : Point n r => digitize t (b (sample x) (sample_cube x))) := by
  have p : 0 < (t:ℝ) := by exact_mod_cast pt
  obtain ⟨d,a,g⟩ := Metric.uniformContinuousOn_iff.mp
    ((box_compact r).uniformContinuousOn_of_continuous e) (1/t) (by positivity)
  obtain ⟨n,w⟩ := exists_nat_gt (1/min d u)
  have f' : 1 / (n+1:ℕ) < min d u := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (lt_min a v)] at w
    push_cast
    nlinarith [lt_min a v]
  obtain ⟨g₁,g₂⟩ := lt_min_iff.mp f'
  refine ⟨n,((div_lt_iff₀ (by positivity)).mp g₂).le,fun x y h => ?_⟩
  have t' := ((within_dist (by positivity)).mp (sample_step h)).trans_lt g₁
  exact digit_step _ _ ((within_dist (by positivity)).mpr
    (g _ (sample_cube x) _ (sample_cube y) t').le) (one_div_mul_cancel p.ne').le

theorem local_waist {f : Vec r → Vec k} (e : ContinuousOn f (unitBox r))
    (b : ∀ x, Cube x → Cube (f x)) (v : 0 < u) (a : u ≤ 1) :
    ∃ y ∈ f '' unitBox r, Tube f y u := by
  have l := (show RangeOK 1 1 u from ⟨le_rfl,one_pos,v,a⟩).scales k
  obtain ⟨n,nu,d⟩ := discretize b e v l.pos
  let F (x : Point n r) := digitize (bins k u) (b (sample x) (sample_cube x))
  obtain ⟨z,h⟩ := unavoidable (chain_extension F)
  let near (x : Point n r) := Close k (F x) (left z)
  have pick : ∃ x, ∀ w, near w → near x := by
    by_cases g : ∃ x, near x
    · obtain ⟨x,hx⟩ := g
      exact ⟨x,fun _ _ => hx⟩
    exact ⟨pack fun _ => 0,fun w hw => (g ⟨w,hw⟩).elim⟩
  obtain ⟨x,hx⟩ := pick
  refine ⟨f (sample x),⟨sample x,sample_cube x,rfl⟩,?_⟩
  intro ι S c ρ pos cover
  choose centers loc using fun i => grid_center n (c i) (ρ i)
  have depth := grid_depth (bins k u) k z
  have pay : Located S (fun i => radius (ρ i) n) centers (fun w => extend F w z)
      ((Presentation.Mesh.grid (bins k u) k).dim z) := by
    intro w k' g
    have r' : near (left w) := (extend_close (f:=F) d g).mono (k'.le.trans depth)
    have step := Close.step r' (Close.flip (hx _ r'))
    have q := digit_near (b _ (sample_cube (left w))) (b _ (sample_cube x)) step l.fine l.pos
    obtain ⟨i,iS,ci⟩ := cover _ (sample_cube (left w)) ((within_dist v.le).mp q)
    exact ⟨i,iS,loc i _ ci⟩
  exact cost_bound depth (fun i t => v.trans_le (pos i t))
    (fun i t => nu.trans (mul_le_mul_of_nonneg_right (pos i t) (by positivity)))
    (h.trans (mul_le_mul_of_nonneg_left (located_bound pay) (by positivity)))

end
end Channel.Waist

