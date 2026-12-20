import Channel.Subgrid

/-! A projected overlap bound for maps on a closed skeleton. We only
need control of fine edge increments on the original skeleton. -/
namespace Channel.Skeleton
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {X Y Z : Type} {S : Cells Z} {n r t h j m k : ℕ}

def reindex (u : X → Y) (F : Z → Co Y) (z : Z) : Co X := fun s => F z (s.map u)

lemma cob_map (u : X → Y) (f : Co Y) (s : List X) :
    cob (fun l => f (l.map u)) s = cob f (s.map u) := by
  induction s generalizing f with
  | nil => rfl
  | cons x s ih =>
    rw [cob,List.map_cons,cob]
    exact congrArg (f (s.map u) + ·) (ih (cone (u x) f))

lemma sampled {F : Z → Co Y} (p : Sends S F) (u : X → Y) :
    Sends S (reindex u F) := by
  refine ⟨?_,fun x => p.total (u x)⟩
  intro z
  funext s
  change cob (fun l => F z (l.map u)) s = _
  rw [cob_map,p.law,faces_apply,faces_apply]
  rfl

variable {g : Point (n*t) r → Point m j}

def Regular (h : ℕ) (g : Point (n*t) r → Point m j) : Prop :=
  ∀ x y, position t x ∈ skeleton n r h → position t y ∈ skeleton n r h →
    Close 1 x y → Close 1 (g x) (g y)

lemma localize (pt : 0 < t) (u : Regular (n:=n) (t:=t) h g)
    {a : Box n r} (ha : face a ⊆ skeleton n r h)
    {b : Box (n*t) r} {z : Box m j} (q : Fits t b a) (p : extend g b z ≠ 0) :
    Close ((grid (n*t) r).dim b) (g (left b)) (left z) := by
  by_cases e : (grid (n*t) r).dim b = 0
  · rw [extended_atom p e,left_vertex]
    exact Close.self _ _
  obtain ⟨c,y,w,v,d⟩ := extended_facet p e
  apply near_pin v
  have q' := q.facet w
  have hstep := u _ _ (ha (q.left_mem pt)) (ha (q'.left_mem pt)) (close_face w).flip
  have hclose := hstep.step (localize pt u ha q' d)
  rwa [Nat.add_comm,← (grid (n*t) r).rises w] at hclose
termination_by (grid (n*t) r).dim b
decreasing_by rw [(grid (n*t) r).rises w]; omega

def Tracks (n h t : ℕ) (f : Vec r → Vec j) (g : Point (n*t) r → Point m j)
    (centers : Point m j → Vec j) : Prop :=
  ∀ x, position t x ∈ skeleton n r h → ∀ y, Close j (g x) y →
    dist (f (position t x)) (centers y) ≤ 1

variable {f : Vec r → Vec j} {centers : Point m j → Vec j}

lemma charged (pn : 0 < n) (pt : 0 < t) (jh : j ≤ h) (hr : h ≤ r)
    (u : Regular (n:=n) (t:=t) h g) (w : Tracks n h t f g centers)
    (s : List (Point n r)) (z : Box m j)
    (v : reindex (dilate t) (induced g) z s ≠ 0) :
    1 ≤ ∑ c ∈ touched n h f (centers (left z)),
        payment 1 ((grid m j).dim z) (left c) s := by
  obtain ⟨b,e,q⟩ := induced_ne v
  obtain ⟨a,d,dim,inh⟩ := coarse_face pt s b q
  have sz := extended_dim e
  have l := grid_depth m j z
  obtain ⟨c,dc,sub⟩ := enlarge (a:=a) pn (by omega) hr
  have mem : face a ⊆ skeleton n r h := fun _ h => ⟨c,dc,sub h⟩
  have y := d.left_mem pt
  have hit := w _ (mem y) _ ((localize pt u mem d e).mono (by omega))
  have ok : c ∈ touched n h f (centers (left z)) :=
    mem_filter.mpr ⟨mem_univ _,dc,_,sub y,hit⟩
  exact (pays inh (share_left (sub y) y) (dim.trans sz.symm)).trans
    (single_le_sum (f:=fun a => payment 1 ((grid m j).dim z) (left a) s)
      (fun a _ => payment_nonneg _ _ _ _) ok)

lemma overlap_raw (pn : 0 < n) (pt : 0 < t) (jh : j ≤ h) (hr : h ≤ r)
    (u : Regular (n:=n) (t:=t) h g) (w : Tracks n h t f g centers) :
    ∃ (z : Vec j) (i : ℕ), i ≤ j ∧
      1 ≤ ((↑(2*j : ℕ) : ℝ)+1)^j * ((touched n h f z).card * rate n r 1 i) := by
  have s := sampled (induced_sends g) (dilate (n:=n) (r:=r) t)
  obtain ⟨z,hz⟩ := s.overlap ((grid_depth m j).below _) (grid_degree m j)
  have hj := grid_depth m j z
  refine ⟨centers (left z),_,hj,hz.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  refine (mass_le_avg (f:=fun s => ∑ c ∈ touched n h f (centers (left z)),
    payment 1 ((grid m j).dim z) (left c) s)
    (fun s => sum_nonneg fun c _ => payment_nonneg _ _ _ _)
    (fun s v => charged pn pt jh hr u w s z v)).trans ?_
  exact bill_sum _ left _ (hj.trans (jh.trans hr))

end
end Channel.Skeleton

