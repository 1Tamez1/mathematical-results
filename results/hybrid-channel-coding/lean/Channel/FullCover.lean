import Channel.Queries
import Mathlib.Analysis.Convex.Intrinsic

/-! A finite closed cover of a nonempty compact convex domain still
covers it after dropping all pieces of deficient relative dimension. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory Set
open scoped Classical
noncomputable section

variable {ι : Type} {d s m : ℕ} {P : Problem d s m} {x y : Vec d} {t u : ℝ}
    {S T O : Set (Vec d)}

def patch (P : Problem d s m) (x : Vec d) (t : ℝ) :=
  {y | ∃ v ∈ tangent P, ‖v‖ ≤ t ∧ x+v = y}

def Full (P : Problem d s m) (S : Set (Vec d)) :=
  ∃ x t, 0 < t ∧ patch P x t ⊆ S

lemma patch_center (P : Problem d s m) (x : Vec d) (ht : 0 ≤ t) :
    x ∈ patch P x t := ⟨0,Submodule.zero_mem _,by simpa using ht,add_zero _⟩

lemma patch_trans (h : y ∈ patch P x u) {w : ℝ} (b : u+t ≤ w) :
    patch P y t ⊆ patch P x w := by
  obtain ⟨z,hz,n,rfl⟩ := h
  rintro _ ⟨v,hv,m,rfl⟩
  exact ⟨z+v,(tangent P).add_mem hz hv,(norm_add_le z v).trans
    ((add_le_add n m).trans b),(add_assoc _ _ _).symm⟩

lemma patch_open (P : Problem d s m) (e : IsOpen O) (h : x ∈ O) :
    ∃ t : ℝ, 0 < t ∧ patch P x t ⊆ O := by
  obtain ⟨u,b,g⟩ := Metric.isOpen_iff.mp e x h
  refine ⟨u/2,by positivity,?_⟩
  rintro _ ⟨v,_,n,rfl⟩
  exact g (by rw [Metric.mem_ball,dist_self_add_left]; linarith)

lemma tangent_le (P : Problem d s m) :
    tangent P ≤ (affineSpan ℝ P.domain).direction := by
  rw [direction_affineSpan]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,v,y,w,rfl⟩
  exact vsub_mem_vectorSpan ℝ v w

lemma domain_full (v : Convex ℝ P.domain) (u : P.domain.Nonempty) :
    Full P P.domain := by
  obtain ⟨_,x,h,rfl⟩ := u.intrinsicInterior v
  obtain ⟨t,a,b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  refine ⟨x,t/2,by positivity,?_⟩
  rintro _ ⟨z,f,q,rfl⟩
  have y : (x:Vec d)+z ∈ affineSpan ℝ P.domain := by
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (tangent_le _ f) x.property
  have g : (⟨_,y⟩ : affineSpan ℝ P.domain) ∈ Metric.ball x t := by
    change dist ((x:Vec d)+z) (x:Vec d) < t
    rw [dist_self_add_left]
    linarith
  exact b g

lemma patch_segment (v : Convex ℝ P.domain) (a : x ∈ P.domain)
    (b : patch P y t ⊆ P.domain) (p : 0 < u) (q : u ≤ 1) :
    patch P (x + u • (y-x)) (u*t) ⊆ P.domain := by
  rintro _ ⟨z,hz,n,rfl⟩
  have r : ‖u⁻¹ • z‖ ≤ t := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ p]
    exact n
  have c := b (show y + u⁻¹ • z ∈ patch P y t from
    ⟨_,(tangent P).smul_mem _ hz,r,rfl⟩)
  have f := v.add_smul_sub_mem a c ⟨p.le,q⟩
  rwa [smul_sub,smul_add,smul_inv_smul₀ p.ne',add_sub_right_comm,← smul_sub,
    ← add_assoc] at f

lemma domain_near (v : Convex ℝ P.domain) (a : x ∈ P.domain) (e : IsOpen O)
    (h : x ∈ O) : Full P (P.domain ∩ O) := by
  obtain ⟨y,t,b,c⟩ := domain_full v ⟨x,a⟩
  let f (u : ℝ) := x + u • (y-x)
  have g : IsOpen (f ⁻¹' O) := e.preimage (by unfold f; fun_prop)
  obtain ⟨w,z,hw⟩ := Metric.isOpen_iff.mp g 0 (by simpa [f] using h)
  let u := min 1 (w/2)
  have p : 0 < u := by unfold u; positivity
  have m : f u ∈ O := hw (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos p]
    exact (min_le_right _ _).trans_lt (by linarith))
  obtain ⟨s,o,k⟩ := patch_open P e m
  have r := patch_segment v a c p (min_le_left _ _)
  refine ⟨f u,min s (u*t),by positivity,?_⟩
  rintro _ ⟨z,hz,n,rfl⟩
  exact ⟨r ⟨_,hz,n.trans (min_le_right _ _),rfl⟩,k ⟨_,hz,n.trans (min_le_left _ _),rfl⟩⟩

lemma Full.mono (h : Full P S) (e : S ⊆ T) : Full P T := by
  obtain ⟨x,t,h,v⟩ := h
  exact ⟨x,t,h,v.trans e⟩

lemma Full.nonempty (h : Full P S) : S.Nonempty := by
  obtain ⟨x,t,h,v⟩ := h
  exact ⟨x,v (patch_center P x h.le)⟩

lemma Full.refine {K : ι → Set (Vec d)} (h : Full P S)
    (e : ∀ i, IsClosed (K i)) (I : Finset ι)
    (c : ∀ y ∈ S, ∃ i ∈ I, y ∈ K i) :
    ∃ i ∈ I, Full P (S ∩ K i) := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨x,hx⟩ := h.nonempty
    obtain ⟨i,u,_⟩ := c x hx
    exact (Finset.notMem_empty _ u).elim
  | @insert i I _ ih =>
    obtain ⟨x,t,p,v⟩ := h
    by_cases q : patch P x (t/2) ⊆ K i
    · refine ⟨i,Finset.mem_insert_self _ _,x,t/2,by positivity,?_⟩
      rintro y w
      exact ⟨v (by obtain ⟨z,hz,n,rfl⟩ := w; exact ⟨_,hz,by linarith,rfl⟩),q w⟩
    obtain ⟨y,hy,z⟩ := Set.not_subset.mp q
    obtain ⟨u,b,g⟩ := patch_open P (e i).isOpen_compl z
    have hh : Full P (S ∩ (K i)ᶜ) := by
      refine ⟨y,min u (t/2),by positivity,?_⟩
      rintro _ ⟨w,hw,n,rfl⟩
      exact ⟨v (patch_trans hy (show t/2+t/2 ≤ t by linarith)
        ⟨_,hw,n.trans (min_le_right _ _),rfl⟩),g ⟨_,hw,n.trans (min_le_left _ _),rfl⟩⟩
    have cov (x) (hx : x ∈ S ∩ (K i)ᶜ) : ∃ j ∈ I, x ∈ K j := by
      obtain ⟨j,hj,b⟩ := c _ hx.1
      rcases Finset.mem_insert.mp hj with rfl|a
      · exact (hx.2 b).elim
      exact ⟨_,a,b⟩
    obtain ⟨j,hj,z⟩ := ih hh cov
    exact ⟨j,Finset.mem_insert_of_mem hj,z.mono (fun _ q => ⟨q.1.1,q.2⟩)⟩

theorem full_cover [Fintype ι] {K : ι → Set (Vec d)}
    (v : Convex ℝ P.domain) (e : ∀ i, IsClosed (K i))
    (c : ∀ y ∈ P.domain, ∃ i, y ∈ K i) (a : x ∈ P.domain) :
    ∃ i, Full P (K i) ∧ x ∈ K i := by
  let I := Finset.univ.filter (fun i => x ∉ K i)
  let O := ⋂ i ∈ I, (K i)ᶜ
  have g : IsOpen O := isOpen_biInter_finset fun i _ => (e i).isOpen_compl
  have t : x ∈ O := mem_iInter₂.mpr fun i hi => (Finset.mem_filter.mp hi).2
  have b := domain_near v a g t
  have w (y) (u : y ∈ P.domain ∩ O) : ∃ i ∈ Finset.univ, y ∈ K i := by
    obtain ⟨i,z⟩ := c _ u.1
    exact ⟨_,Finset.mem_univ _,z⟩
  obtain ⟨i,_,h⟩ := b.refine e _ w
  refine ⟨i,h.mono inter_subset_right,?_⟩
  by_contra q
  obtain ⟨y,hy,k⟩ := h.nonempty
  have m : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩
  exact (mem_iInter₂.mp hy.2 i m) k

end
end Channel.Query
