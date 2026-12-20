import Channel.ProjectionLoad

/-! Exact point overlap on closed h-faces. Apply the unit-scale
estimate to dilates, then use compactness on the actual skeleton. -/
namespace Channel.Skeleton
open Presentation.Mesh Finset Filter Topology
open scoped Classical
noncomputable section

variable {n r j h : ℕ} {R : ℝ} {f : Vec r → Vec j}

def fiberFaces (n h : ℕ) (f : Vec r → Vec j) (z : Vec j) :=
  univ.filter (fun a : Box n r => (grid n r).dim a = h ∧ z ∈ f '' face a)

def scaledHits (n h : ℕ) (f : Vec r → Vec j) (d : ℝ) (z : Vec j) :=
  univ.filter (fun a : Box n r => (grid n r).dim a = h ∧
    ∃ x ∈ face a, dist (f x) z ≤ 2*d)

lemma arbitrarily_close (pn : 0 < n) (jh : j ≤ h) (hr : h ≤ r) (pR : 0 < R)
    (cont : ContinuousOn f (skeleton n r h))
    (rng : Set.MapsTo f (skeleton n r h) (side R j)) {d : ℝ} (pd : 0 < d) :
    ∃ z ∈ side R j, (n:ℝ)^(r-j) ≤ projectCost r j * (scaledHits n h f d z).card := by
  let g : Vec r → Vec j := fun x => d⁻¹ • f x
  have b : Set.MapsTo g (skeleton n r h) (side (d⁻¹*R) j) := by
    intro x hx
    refine ⟨fun i => ?_,fun i => ?_⟩
    · exact mul_nonneg (inv_nonneg.mpr pd.le) ((rng hx).1 i)
    exact mul_le_mul_of_nonneg_left ((rng hx).2 i) (inv_nonneg.mpr pd.le)
  obtain ⟨z,hz⟩ := projected pn jh hr (by positivity)
    (show ContinuousOn g _ from continuousOn_const.smul cont) b
  have pos : 0 < projectCost r j := by unfold projectCost; positivity
  have p : 0 < (touched n h g z).card := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,mul_zero] at hz
    exact (by positivity : 0 < (n:ℝ)^(r-j)).not_ge hz
  obtain ⟨a,u⟩ := card_pos.mp p
  obtain ⟨da,x,hx,q⟩ := (mem_filter.mp u).2
  refine ⟨f x,rng ⟨a,da,hx⟩,hz.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card ?_)) pos.le)⟩
  intro c hc
  obtain ⟨dc,y,hy,w⟩ := (mem_filter.mp hc).2
  refine mem_filter.mpr ⟨mem_univ _,dc,y,hy,?_⟩
  have h2 := (dist_triangle_right (g y) (g x) z).trans (add_le_add w q)
  rw [show (1:ℝ)+1=2 from by norm_num] at h2
  have t := mul_le_mul_of_nonneg_left h2 pd.le
  rwa [← Real.norm_of_nonneg pd.le,← dist_smul₀,show d • g y = f y from smul_inv_smul₀ pd.ne' _,
    show d • g x = f x from smul_inv_smul₀ pd.ne' _,Real.norm_of_nonneg pd.le,mul_comm d] at t

lemma eventual_subset (cont : ContinuousOn f (skeleton n r h))
    {z : Vec j} {y : ℕ → Vec j} {d : ℕ → ℝ}
    (c : Tendsto y atTop (𝓝 z)) (v : Tendsto d atTop (𝓝 0)) :
    ∀ᶠ i in atTop, scaledHits n h f (d i) (y i) ⊆ fiberFaces n h f z := by
  suffices w : ∀ᶠ i in atTop, ∀ a : Box n r,
      a ∈ scaledHits n h f (d i) (y i) → a ∈ fiberFaces n h f z from
    w.mono fun _ u _ hx => u _ hx
  apply eventually_all.mpr
  intro a
  by_cases ha : (grid n r).dim a = h
  · have u : face a ⊆ skeleton n r h := fun _ h => ⟨a,ha,h⟩
    have e : IsClosed (f '' face a) :=
      (isCompact_Icc.image_of_continuousOn (cont.mono u)).isClosed
    by_cases q : z ∈ f '' face a
    · exact Eventually.of_forall fun _ _ => mem_filter.mpr ⟨mem_univ _,ha,q⟩
    obtain ⟨b,pb,g⟩ := Metric.isOpen_iff.mp e.isOpen_compl z q
    have lim : Tendsto (fun i => 2 * d i + dist (y i) z) atTop (𝓝 0) := by
      simpa using (v.const_mul 2).add (tendsto_iff_dist_tendsto_zero.mp c)
    filter_upwards [lim.eventually (gt_mem_nhds pb)] with i hi h
    obtain ⟨_,x,hx,t⟩ := (mem_filter.mp h).2
    have : f x ∈ Metric.ball z b := Metric.mem_ball.mpr
      ((dist_triangle _ (y i) _).trans_lt ((add_le_add_right t _).trans_lt hi))
    exact (g this ⟨x,hx,rfl⟩).elim
  exact Eventually.of_forall fun _ h => (ha (mem_filter.mp h).2.1).elim

theorem projected_point (pn : 0 < n) (jh : j ≤ h) (hr : h ≤ r) (pR : 0 < R)
    (cont : ContinuousOn f (skeleton n r h))
    (rng : Set.MapsTo f (skeleton n r h) (side R j)) :
    ∃ z ∈ side R j, (n:ℝ)^(r-j) ≤ projectCost r j * (fiberFaces n h f z).card := by
  let d (i : ℕ) := 1 / ((i:ℝ)+1)
  have e (i : ℕ) := arbitrarily_close pn jh hr pR cont rng (by unfold d; positivity : 0 < d i)
  choose y a b using e
  obtain ⟨z,hz,φ,u,t⟩ := isCompact_Icc.tendsto_subseq a
  have v : Tendsto (d ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp u.tendsto_atTop
  obtain ⟨i,sub⟩ := (eventual_subset cont t v).exists
  refine ⟨z,hz,(b (φ i)).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card sub)) ?_)⟩
  unfold projectCost
  positivity

end
end Channel.Skeleton
