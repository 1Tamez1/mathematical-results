import Channel.Corners

/-! Any rectangular subgrid containing the vertex values of a cell
contains every face used in its image. This gives distance one in
the unit-step case regardless of the dimension of that cell. -/
namespace Channel.HullBox
open Presentation.Mesh Presentation.Antipode Finset Channel.Overlap
open scoped Classical
noncomputable section

variable {n r m k d : ℕ} {a : Box n r} {f : Point n r → Point m k}
    {y z : Box m k} {v w : Point m k}

def Rectangle (S : Set (Point m k)) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, Between x y z → z ∈ S

def hull (f : Point n r → Point m k) (a : Box n r) :=
  {v | ∀ S, Rectangle S → (∀ x, Corner x a → f x ∈ S) → v ∈ S}

theorem extension_hull {a : Box n r} {y : Box m k} {v : Point m k} (p : extend f a y ≠ 0) (t : Corner v y) : v ∈ hull f a := by
  intro S s g
  by_cases h : (grid n r).dim a = 0
  · rw [extended_atom p h] at t
    rw [corner_vertex t]
    exact g _ (left_corner a)
  obtain ⟨b,z,u,q,e⟩ := extended_facet p h
  obtain ⟨w,c,bt⟩ := swept q t
  exact s _ (g _ (left_corner a)) _ (extension_hull e c S s fun x l => g x (l.up u)) _ bt
termination_by (grid n r).dim a
decreasing_by rw [(grid n r).rises u]; omega

lemma ball (x : Point m k) (d : ℕ) : Rectangle {y | Close d x y} := by
  intro v t w p y s
  change Close d x v at t
  change Close d x w at p
  change Close d x y
  induction k with
  | zero => trivial
  | succ k ih =>
    rcases x with ⟨x,i⟩
    rcases v with ⟨v,j⟩
    rcases w with ⟨w,l⟩
    rcases y with ⟨y,h⟩
    rw [Close] at t p
    rw [Between] at s
    refine ⟨ih x v w y s.1 t.1 p.1,?_⟩
    have e := t.2
    have u := p.2
    have q := s.2
    unfold Gap between at *
    omega

lemma hull_close (t : v ∈ hull f a) (g : ∀ x, Corner x a → Close d w (f x)) :
    Close d w v := t _ (ball w d) g

lemma diameter (h : UnitSteps f) (s : v ∈ hull f a) (t : w ∈ hull f a) :
    Close 1 v w := by
  refine hull_close t fun x a => Close.flip (hull_close s ?_)
  exact fun y b => h _ _ (close_corners a b)

theorem supported_unit (h : UnitSteps f) (p : extend f a y ≠ 0) (q : extend f a z ≠ 0)
    (t : Corner v y) (u : Corner w z) : Close 1 v w :=
  diameter h (extension_hull p t) (extension_hull q u)

theorem lower_unit (h : UnitSteps f) (p : extend f a y ≠ 0) :
    Close 1 (f (left a)) (left y) :=
  hull_close (extension_hull p (left_corner _))
    (fun _ t => h _ _ (close_corners (left_corner _) t))

theorem above_target (h : k < (grid n r).dim a) :
    extend f a = 0 ∧ edgeSum (extend f) a = 0 := by
  have t : extend f a = 0 := by
    funext y
    by_contra v
    exact h.not_ge ((extended_dim v).symm.le.trans (grid_depth _ _ _))
  refine ⟨t,?_⟩
  rw [← grid_chain,t]
  exact funext (act_empty _)

end
end Channel.HullBox
