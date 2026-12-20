import Channel.WaistLocal
import Channel.QueryFrame

/-! A single large fiber at all scales for any continuous cube map.
Finite closed covers may mix radii, including zero. The same fiber
also gives a finite lower certificate in every open ball cover. -/
namespace Channel.Waist
open Presentation.Mesh Filter Topology Finset
open scoped Classical
noncomputable section

def Large {r k : ℕ} (f : Vec r → Vec k) (y : Vec k) :=
  ∀ (ι : Type) (S : Finset ι) (c : ι → Vec r) (ρ : ι → ℝ),
    (∀ i ∈ S, 0 ≤ ρ i) →
    (∀ x, Cube x → f x = y → ∃ i ∈ S, dist x (c i) ≤ ρ i) →
    Pays r k S ρ

variable {ι : Type} {S : Finset ι} {ρ : ι → ℝ}
    {r k : ℕ} {f : Vec r → Vec k} {y : Vec k}

lemma thick (e : ContinuousOn f (unitBox r)) {U : Set (Vec r)} (o : IsOpen U)
    (b : ∀ x, Cube x → f x = y → x ∈ U) :
    ∃ t > 0, ∀ x, Cube x → dist (f x) y < t → x ∈ U := by
  have v := ((box_compact r).diff o).image_of_continuousOn (e.mono Set.diff_subset)
  have w : y ∈ (f '' (unitBox r \ U))ᶜ := by
    rintro ⟨x,⟨a,d⟩,q⟩
    exact d (b x a q)
  obtain ⟨t,h,s⟩ := Metric.isOpen_iff.mp v.isClosed.isOpen_compl _ w
  exact ⟨t,h,fun x a g => by_contra fun z => s (Metric.mem_ball.mpr g) ⟨x,⟨a,z⟩,rfl⟩⟩

lemma limit_pays (h : ∀ t : ℝ, 0 < t → Pays r k S (fun i => ρ i + t)) : Pays r k S ρ := by
  have w : Tendsto (fun n : ℕ => constant r k * ∑ i ∈ S, (ρ i+1/((n:ℝ)+1))^(r-k))
      atTop (𝓝 (constant r k * ∑ i ∈ S, (ρ i)^(r-k))) := by
    apply tendsto_const_nhds.mul
    apply tendsto_finset_sum
    intro i _
    have a : Tendsto (fun n : ℕ => ρ i+1/((n:ℝ)+1)) atTop (𝓝 (ρ i)) := by
      simpa using (tendsto_const_nhds (x:=ρ i)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact a.pow _
  exact ge_of_tendsto' w fun n => h _ (by positivity)

theorem large_of_limit (e : ContinuousOn f (unitBox r)) {z : ℕ → Vec k} {u : ℕ → ℝ}
    (conv : Tendsto z atTop (𝓝 y)) (vanish : Tendsto u atTop (𝓝 0))
    (h : ∀ n, Tube f (z n) (u n)) : Large f y := by
  intro ι S c ρ a cov
  apply limit_pays
  intro d hd
  let U := ⋃ i ∈ S, Metric.ball (c i) (ρ i + d)
  have o : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have b : ∀ x, Cube x → f x = y → x ∈ U := by
    intro x g j
    obtain ⟨i,s,p⟩ := cov x g j
    exact Set.mem_iUnion₂.mpr ⟨i,s,Metric.mem_ball.mpr (p.trans_lt (lt_add_of_pos_right _ hd))⟩
  obtain ⟨t,p,w⟩ := thick e o b
  obtain ⟨n,h₁,h₂⟩ := ((Metric.tendsto_nhds.mp conv (t/2) (by positivity)).and
    (vanish.eventually (gt_mem_nhds (lt_min hd (half_pos p))))).exists
  obtain ⟨s₁,s₂⟩ := lt_min_iff.mp h₂
  apply h n ι S c _ (fun i si => s₁.le.trans (le_add_of_nonneg_left (a i si)))
  intro x g v
  have j := w x g ((dist_triangle (f x) (z n) y).trans_lt (by linarith))
  obtain ⟨i,s,q⟩ := Set.mem_iUnion₂.mp j
  exact ⟨i,s,(Metric.mem_ball.mp q).le⟩

theorem bounded_waist (e : ContinuousOn f (unitBox r))
    (b : ∀ x, Cube x → Cube (f x)) : ∃ y ∈ f '' unitBox r, Large f y := by
  let u (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pick (n : ℕ) : ∃ y ∈ f '' unitBox r, Tube f y (u n) :=
    local_waist e b (by unfold u; positivity) (one_div_le_one_div_of_le one_pos
      (le_add_of_nonneg_left (Nat.cast_nonneg n)) |>.trans (by norm_num))
  choose z hz pay using pick
  obtain ⟨y,g,φ,inc,t⟩ := ((box_compact r).image_of_continuousOn e).tendsto_subseq hz
  have lim : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨y,g,large_of_limit e t (lim.comp inc.tendsto_atTop) (fun n => pay (φ n))⟩

theorem waist (e : ContinuousOn f (unitBox r)) : ∃ y ∈ f '' unitBox r, Large f y := by
  obtain ⟨P,hP⟩ := (box_compact r).exists_bound_of_continuousOn e
  let B := max 1 P
  have p : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have CW : Continuous (Query.wrap B (r:=k)) := by unfold Query.wrap; fun_prop
  obtain ⟨_,⟨z,hz,rfl⟩,h⟩ := bounded_waist (CW.comp_continuousOn e)
    (fun x v => Query.bounded_wrap p ((hP x v).trans (le_max_right _ _)))
  refine ⟨f z,⟨z,hz,rfl⟩,?_⟩
  intro ι S c ρ a v
  refine h ι S c ρ a fun x vx eq => v _ vx ?_
  funext i
  have g := congrFun eq i
  simp only [Function.comp_apply,Query.wrap,add_left_inj] at g
  exact (div_left_inj' (by positivity : 2*B ≠ 0)).mp g

lemma Large.closed (h : Large f y) {M : ℕ} {ε : ℝ} (u : 0 ≤ ε)
    (A : Fin M → Vec r) (a : ∀ x, Cube x → f x = y → ∃ i, dist x (A i) ≤ ε) :
    1 ≤ constant r k * (M * ε^(r-k)) := by
  have p := h _ univ A (fun _ => ε) (fun _ _ => u)
    (fun x v g => by simpa using a x v g)
  simpa [Pays] using p

lemma Large.open_cover (h : Large f y) (e : ContinuousOn f (unitBox r))
    (c : ι → Vec r) (ρ : ι → ℝ)
    (a : ∀ x, Cube x → f x = y → ∃ i, dist x (c i) < ρ i) :
    ∃ S : Finset ι, Pays r k S ρ := by
  have d : IsCompact (unitBox r ∩ f ⁻¹' {y}) :=
    (box_compact r).of_isClosed_subset (e.preimage_isClosed_of_isClosed
      (box_compact r).isClosed isClosed_singleton) Set.inter_subset_left
  let U (i : ι) := Metric.ball (c i) (ρ i)
  have v : unitBox r ∩ f ⁻¹' {y} ⊆ ⋃ i, U i :=
    fun x hx => Set.mem_iUnion.mpr (a x hx.1 hx.2)
  obtain ⟨T,g⟩ := d.elim_finite_subcover U (fun _ => Metric.isOpen_ball) v
  let S := T.filter fun i => 0 ≤ ρ i
  refine ⟨S,h _ S c ρ (fun i w => (mem_filter.mp w).2) ?_⟩
  intro x vx t
  obtain ⟨i,s,u⟩ := Set.mem_iUnion₂.mp (g (show x ∈ _ from ⟨vx,t⟩))
  exact ⟨i,mem_filter.mpr ⟨s,dist_nonneg.trans (Metric.mem_ball.mp u).le⟩,(Metric.mem_ball.mp u).le⟩

end
end Channel.Waist

