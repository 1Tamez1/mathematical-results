import Channel.Linked
import Channel.Waist

/-! A walk in the cube with steps at most u, inside the inverse
image of a ball of radius u. Its endpoints approach opposite sides. -/
namespace Channel.Crossing
open Presentation.Mesh Presentation.Antipode Finset Channel.Overlap Channel.HullBox
open scoped Classical
noncomputable section

variable {n r k m : ℕ} {u : ℝ} {f : Vec r → Vec k}

def Walk (D : Set (Vec r)) (u : ℝ) (x y : Vec r) :=
  Relation.ReflTransGen (fun z w => z ∈ D ∧ w ∈ D ∧ dist z w ≤ u) x y

def tube (f : Vec r → Vec k) (p : Vec k) (u : ℝ) :=
  {z | Cube z ∧ dist (f z) p ≤ u}

lemma Linked.walk {F : Point n r → Point m k} {v : Point m k} {i : Fin r} {x : Point n r}
    (b : 1 ≤ u * (n+1:ℕ)) (w : Linked F v i x) {D : Set (Vec r)}
    (h : ∀ a, Close 1 (F a) v → sample a ∈ D) :
    ∃ z, coord z i = Fin.last n ∧ Close 1 (F z) v ∧ Walk D u (sample x) (sample z) := by
  induction w with
  | start x g a => exact ⟨x,a,g,.refl⟩
  | @step x y p g a ih =>
    obtain ⟨z,e,t,b'⟩ := ih
    refine ⟨z,e,t,Relation.ReflTransGen.head ⟨h y a,h x p.inside,?_⟩ b'⟩
    exact ((within_dist (by positivity)).mp (sample_step g.flip)).trans
      ((div_le_iff₀ (by positivity)).mpr b)

structure Approx (f : Vec r → Vec k) (u : ℝ) (i : Fin r) (x y : Vec r) : Prop where
  start : Cube x
  finish : Cube y
  first : x i = 0
  last : 1-u ≤ y i
  close : dist (f y) (f x) ≤ u
  join : Walk (tube f (f x) u) u x y

theorem approximate (d : k < r) (e : ContinuousOn f (unitBox r))
    (b : ∀ x, Cube x → Cube (f x)) (z : 0 < u) :
    ∃ (i : Fin r) (x y : Vec r), Approx f u i x y := by
  obtain ⟨m,hm⟩ := exists_nat_gt (3/u)
  have p := lt_trans (by positivity : 0 < 3/u) hm
  have pm : 0 < m := by exact_mod_cast p
  have q : ((1+1:ℕ):ℝ)+1 ≤ u*m := by
    rw [div_lt_iff₀ z] at hm
    push_cast
    linarith
  obtain ⟨n,a,h⟩ := Waist.discretize b e z pm
  let F (x : Point n r) := digitize m (b (sample x) (sample_cube x))
  obtain ⟨v,i,x,w,t⟩ := crossing d (f:=F) h
  have inside (y) (g : Close 1 (F y) v) : sample y ∈ tube f (f (sample x)) u :=
    ⟨sample_cube _,(within_dist z.le).mp (digit_near _ _ (g.step w.inside.flip) q pm)⟩
  obtain ⟨y,j,p',walk⟩ := w.walk a inside
  refine ⟨i,sample x,sample y,sample_cube _,sample_cube _,?_,?_,(inside _ p').2,walk⟩
  · simp [sample,t]
  rw [sample,j,Fin.val_last,le_div_iff₀ (by positivity)]
  push_cast at a ⊢
  linarith

end
end Channel.Crossing
