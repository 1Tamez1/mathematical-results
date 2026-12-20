import Channel.WalkLimit

/-! A connected compact subset of a single fiber reaches both sides.
On the compact fiber, connected components are intersections of clopen
neighborhoods. A sufficiently fine walk cannot cross such a partition. -/
namespace Channel.Crossing
open Presentation.Mesh Filter Topology Metric
open scoped Classical
noncomputable section

variable {r k : ℕ} {u : ℝ} {f : Vec r → Vec k}
    {x y : Vec r} {i : Fin r} {D A B : Set (Vec r)}

lemma Walk.gap (w : Walk D u x y) (a : x ∈ A)
    (z : ∀ t ∈ D, infDist t A < u ∨ 2*u < infDist t A)
    (p : 0 < u) : infDist y A < u := by
  induction w with
  | refl => rwa [infDist_zero_of_mem a]
  | @tail b c w t ih =>
    rcases z c t.2.1 with h|h
    · exact h
    linarith [infDist_le_infDist_add_dist (s:=A) (x:=c) (y:=b),dist_comm b c,t.2.2]

lemma Joined.reject (e : ContinuousOn f (unitBox r)) (j : Joined f x y)
    (a : x ∈ A) (b : y ∈ B) (ma : IsCompact A) (mb : IsCompact B)
    (h : Disjoint A B) (v : ∀ z, Cube z → f z = f x → z ∈ A ∨ z ∈ B) : False := by
  obtain ⟨z,hz,g⟩ := mb.exists_isMinOn ⟨y,b⟩ (continuous_infDist_pt A).continuousOn
  have p := (infDist_pos_iff_notMem_closure (x:=z) (s:=A) ⟨x,a⟩).mp
    (by rw [ma.isClosed.closure_eq]; exact Set.disjoint_left.mp h.symm hz)
  let d := infDist z A / 3
  have dp : 0 < d := by unfold d; positivity
  let U := {t | infDist t A < d} ∪ {t | 2*d < infDist t A}
  have o : IsOpen U := (isOpen_lt (continuous_infDist_pt _) continuous_const).union
    (isOpen_lt continuous_const (continuous_infDist_pt _))
  have small : ∀ t, Cube t → f t = f x → t ∈ U := by
    intro t ht et
    rcases v t ht et with u|u
    · exact Or.inl (by change infDist t A < d; rwa [infDist_zero_of_mem u])
    exact Or.inr (show 2*d < infDist t A from
      lt_of_lt_of_le (by unfold d; linarith) (g u))
  obtain ⟨s,sp,l⟩ := Waist.thick e o small
  let u := min d (s/2)
  have w (t) (ht : t ∈ tube f (f x) u) : infDist t A < d ∨ 2*d < infDist t A :=
    l t ht.1 (lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (half_lt_self sp))
  have walk : Walk (tube f (f x) u) d x y :=
    Relation.ReflTransGen.mono (fun _ _ h' => ⟨h'.1,h'.2.1,h'.2.2.trans (min_le_left _ _)⟩)
      (j u (lt_min dp (half_pos sp)))
  have j' := walk.gap a w dp
  have y' : infDist z A ≤ infDist y A := g b
  unfold d at j'
  linarith

def Reaches (f : Vec r → Vec k) (p : Vec k) (i : Fin r) (S : Set (Vec r)) :=
  IsCompact S ∧ IsConnected S ∧ (∀ x ∈ S, Cube x ∧ f x = p) ∧
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ x ∈ S, x i = t

theorem continuum (e : ContinuousOn f (unitBox r)) (p : Cube x) (q : Cube y)
    (s : x i = 0) (t : y i = 1) (w : f y = f x) (j : Joined f x y) :
    ∃ S, Reaches f (f x) i S := by
  let K := unitBox r ∩ f ⁻¹' {f x}
  have h : IsCompact K := (box_compact r).of_isClosed_subset (e.preimage_isClosed_of_isClosed
    (box_compact r).isClosed isClosed_singleton) Set.inter_subset_left
  letI : CompactSpace K := isCompact_iff_compactSpace.mp h
  let X : K := ⟨x,p,rfl⟩
  let Y : K := ⟨y,q,w⟩
  have g : Y ∈ connectedComponent X := by
    rw [connectedComponent_eq_iInter_isClopen,Set.mem_iInter]
    intro C
    by_contra v
    let A := Subtype.val '' C.val
    let B := Subtype.val '' C.valᶜ
    have a : x ∈ A := ⟨X,C.property.2,rfl⟩
    have b : y ∈ B := ⟨Y,v,rfl⟩
    refine j.reject e a b (C.property.1.isClosed.isCompact.image continuous_subtype_val)
      (C.property.1.compl.isClosed.isCompact.image continuous_subtype_val) ?_ ?_
    · apply Set.disjoint_left.mpr
      rintro _ ⟨l,h,rfl⟩ ⟨m,v,e⟩
      exact v ((Subtype.ext e : m = l).symm ▸ h)
    intro z hz ez
    let Z : K := ⟨z,hz,ez⟩
    by_cases c : Z ∈ C.val
    · exact Or.inl ⟨Z,c,rfl⟩
    exact Or.inr ⟨Z,c,rfl⟩
  let S := Subtype.val '' connectedComponent X
  have l : IsConnected S := isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  refine ⟨S,isClosed_connectedComponent.isCompact.image continuous_subtype_val,l,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  have v := l.isPreconnected.intermediate_value
    (show x ∈ S from ⟨X,mem_connectedComponent,rfl⟩) (show y ∈ S from ⟨Y,g,rfl⟩)
    (continuous_apply i).continuousOn
  rw [s,t] at v
  exact fun _ u => v u

theorem spanning (d : k < r) (e : ContinuousOn f (unitBox r)) :
    ∃ (p : Vec k) (i : Fin r) (S : Set (Vec r)), Reaches f p i S := by
  obtain ⟨P,hP⟩ := (box_compact r).exists_bound_of_continuousOn e
  let B := max 1 P
  have p : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have cw : Continuous (Query.wrap B (r:=k)) := by unfold Query.wrap; fun_prop
  have c := cw.comp_continuousOn e
  obtain ⟨i,x,y,a,b,v,t,w,j⟩ := endpoints d c
    (fun z hz => Query.bounded_wrap p ((hP z hz).trans (le_max_right _ _)))
  obtain ⟨S,m,g,h,u⟩ := continuum c a b v t w j
  refine ⟨f x,i,S,m,g,?_,u⟩
  intro z hz
  refine ⟨(h z hz).1,?_⟩
  funext l
  have q := congrFun (h z hz).2 l
  simp only [Function.comp_apply,Query.wrap,add_left_inj] at q
  exact (div_left_inj' (by positivity : 2*B ≠ 0)).mp q

end
end Channel.Crossing
