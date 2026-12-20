import Channel.LocalDegree

/-! A connected near-fiber across two opposite sides, with the original
vertex mesh and no loss in the size of the target neighborhood. -/
namespace Channel.Crossing
open Presentation.Mesh Presentation.Antipode Finset Channel.Overlap Channel.HullBox
open scoped Classical
noncomputable section

variable {n r k m : ℕ}

inductive Linked (f : Point n r → Point m k) (v : Point m k) (i : Fin r) : Point n r → Prop
  | start (x : Point n r) (a : Close 1 (f x) v) (b : coord x i = Fin.last n) : Linked f v i x
  | step {x y : Point n r} (t : Linked f v i x) (g : Close 1 x y)
      (b : Close 1 (f y) v) : Linked f v i y

variable {f : Point n r → Point m k} {v : Point m k} {i : Fin r} {x : Point n r}

lemma Linked.inside (w : Linked f v i x) : Close 1 (f x) v := by
  cases w with
  | start x a b => exact a
  | step w a b => exact b

lemma Linked.height (w : Linked f v i x) (s : V n) (h : coord x i ≤ s) :
    ∃ z, Close 1 (f z) v ∧ coord z i = s := by
  induction w with
  | start x a b => exact ⟨x,a,le_antisymm h (b.symm ▸ Fin.le_last s)⟩
  | @step x y w g b ih =>
    rcases h.eq_or_lt with q|q
    · exact ⟨y,b,q⟩
    apply ih
    have d := (close_iff _ _).mp g i
    exact Nat.le_trans d.1 q

lemma nearby {a b : Box n r} {y : Box m k} (h : UnitSteps f)
    (w : extend f b y ≠ 0) (t : Corner v y)
    (g : ∀ z, Corner z b → Corner z a) : Close 1 (f (left a)) v :=
  hull_close (extension_hull w t)
    (fun z p => h _ _ (close_corners (left_corner a) (g z p)))

def tests (f : Point n r → Point m k) (x : Point n r) : Tests r m k :=
  fun i v => if Linked f v i x then 1 else 0

theorem crossing (d : k < r) (h : UnitSteps f) :
    ∃ (v : Point m k) (i : Fin r) (x : Point n r), Linked f v i x ∧ coord x i = 0 := by
  by_contra! e
  apply d.not_ge (dimension (chain_extension f) (tests f) ?_)
  constructor
  · intro a b g y w i v t
    have u := nearby (a:=a) h w t (fun z p => p.up g)
    have l := nearby (a:=b) h w t (fun z p => p)
    have q := close_corners (left_corner a) ((left_corner b).up g)
    have j : Linked f v i (left a) ↔ Linked f v i (left b) :=
      ⟨fun p => p.step q l,fun p => p.step q.flip u⟩
    simp only [tests,j]
  · intro a y _ i z v _
    exact if_neg fun q => e _ _ _ q z
  intro a y w i z v t
  exact if_pos (Linked.start _ (nearby h w t (fun _ p => p)) z)

theorem levels (d : k < r) (h : UnitSteps f) :
    ∃ (v : Point m k) (i : Fin r), ∀ s : V n, ∃ z, Close 1 (f z) v ∧ coord z i = s := by
  obtain ⟨v,i,x,w,z⟩ := crossing d h
  exact ⟨v,i,fun s => w.height s (by rw [z]; exact Fin.zero_le s)⟩

end
end Channel.Crossing
