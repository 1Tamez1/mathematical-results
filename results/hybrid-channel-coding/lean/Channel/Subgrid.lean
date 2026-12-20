import Channel.Faces

/-! Mapping the sampled coarse vertices to a finer grid. Every fixed
coordinate in their prism stays on a coarse grid plane. -/
namespace Channel.Skeleton
open Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {n r t h : ℕ}

def times (t : ℕ) (v : Fin (n+1)) : Fin (n*t+1) :=
  ⟨v.val*t,Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ v.isLt))⟩

def dilate (t : ℕ) : {r : ℕ} → Point n r → Point (n*t) r
  | 0, _ => ()
  | _+1, (a,v) => (dilate t a,times t v)

def inside (t : ℕ) (b : PathCell (n*t)) (a : PathCell n) :=
  low a * t ≤ low b ∧ high b ≤ high a * t

def Fits (t : ℕ) : {r : ℕ} → Box (n*t) r → Box n r → Prop
  | 0, _, _ => True
  | _+1, (b,c), (a,d) => Fits t b a ∧ inside t c d

lemma edge_inside (pt : 0 < t) (v : Fin (n*t)) :
    ∃ j : Fin n, inside t (link v) (link j) := by
  let j : Fin n := ⟨v.val/t,(Nat.div_lt_iff_lt_mul pt).mpr v.isLt⟩
  refine ⟨j,Nat.div_mul_le_self _ _,?_⟩
  change v.val+1 ≤ (v.val/t+1)*t
  exact (Nat.div_lt_iff_lt_mul pt).mp (Nat.lt_succ_self _)

lemma inherit_axis (pt : 0 < t) (c : PathCell (n*t)) (s : List (Fin (n+1)))
    (e : ∀ x, c = node x → x ∈ s.map (times t)) :
    ∃ d : PathCell n, inside t c d ∧ (line n).dim d = (line (n*t)).dim c ∧
        ∀ x, d = node x → x ∈ s := by
  rcases c with v|v
  · obtain ⟨w,u,rfl⟩ := List.mem_map.mp (e v rfl)
    exact ⟨node w,⟨le_rfl,le_rfl⟩,rfl,fun _ h => (Sum.inl.inj h) ▸ u⟩
  obtain ⟨j,u⟩ := edge_inside pt v
  exact ⟨link j,u,rfl,fun _ h => nomatch h⟩

theorem coarse_face (pt : 0 < t) (s : List (Point n r)) (b : Box (n*t) r)
    (u : Inherited (s.map (dilate t)) b) :
    ∃ a : Box n r, Fits t b a ∧ (grid n r).dim a = (grid (n*t) r).dim b ∧ Inherited s a := by
  induction r with
  | zero => exact ⟨(),trivial,rfl,trivial⟩
  | succ r ih =>
    rcases b with ⟨b,c⟩
    rw [Inherited] at u
    have fst : (s.map (dilate t)).map Prod.fst = (s.map Prod.fst).map (dilate t) := by
      simp only [List.map_map]; rfl
    have snd : (s.map (dilate t)).map Prod.snd = (s.map Prod.snd).map (times t) := by
      simp only [List.map_map]; rfl
    rw [fst,snd] at u
    obtain ⟨d,v,e,w⟩ := inherit_axis pt c _ u.2
    obtain ⟨a,g,q,z⟩ := ih _ _ u.1
    exact ⟨(a,d),⟨g,v⟩,congrArg₂ Nat.add q e,⟨z,w⟩⟩

lemma inside_facet {c d : PathCell (n*t)} {a : PathCell n}
    (g : d ∈ touch c) (u : inside t d a) : inside t c a := by
  rcases c with v|v
  · obtain ⟨j,w,rfl⟩ := mem_image.mp g
    change low a*t ≤ j.val ∧ j.val+1 ≤ high a*t at u
    change low a*t ≤ v.val ∧ v.val+0 ≤ high a*t
    rcases neared.mp w with rfl|rfl <;> simp only [Fin.coe_castSucc,Fin.val_succ] <;> omega
  simp [touch] at g

lemma Fits.facet {b c : Box (n*t) r} {a : Box n r}
    (u : Fits t b a) (g : b ∈ (grid (n*t) r).up c) : Fits t c a := by
  induction r with
  | zero => trivial
  | succ r ih =>
    rcases a with ⟨a,i⟩
    rcases b with ⟨b,j⟩
    rcases c with ⟨c,l⟩
    rw [Fits] at u ⊢
    rcases branches (S:=grid (n*t) r) (T:=line (n*t)) g with x|x
    · obtain ⟨v,w⟩ := mem_product.mp x
      have e : j = l := mem_singleton.mp w
      exact ⟨ih u.1 v,e ▸ u.2⟩
    obtain ⟨v,w⟩ := mem_product.mp x
    have e : b = c := mem_singleton.mp v
    exact ⟨e ▸ u.1,inside_facet w u.2⟩

def position (t : ℕ) (x : Point n r) : Vec r := fun i => (coord x i).val / (t:ℝ)

lemma Fits.left_mem {a : Box n r} {b : Box (n*t) r} (u : Fits t b a) (pt : 0 < t) :
    position t (left b) ∈ face a := by
  induction r with
  | zero => exact in_face.mpr fun i => Fin.elim0 i
  | succ r ih =>
    rcases a with ⟨a,i⟩
    rcases b with ⟨b,j⟩
    rw [Fits] at u
    apply face_tail.mpr
    refine ⟨?_,ih u.1⟩
    change (low i:ℝ) ≤ (low j:ℝ) / t ∧ (low j:ℝ) / t ≤ high i
    rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    have e : low j ≤ high i * t := (Nat.le_add_right _ _).trans u.2.2
    exact ⟨by exact_mod_cast u.2.1,by exact_mod_cast e⟩

lemma position_step {x y : Point n r} (p : Close 1 x y) (t : ℕ) :
    dist (position t x) (position t y) ≤ 1 / (t:ℝ) := by
  apply (within_dist (by positivity)).mp
  intro i
  have u := (close_iff _ _).mp p i
  rw [position,position,← add_div,← add_div]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast u.1) (by positivity),
    div_le_div_of_nonneg_right (by exact_mod_cast u.2) (by positivity)⟩

end
end Channel.Skeleton

