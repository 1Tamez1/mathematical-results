import Channel.PrismLoad

/-! Quantization on the skeleton and a dimension-only constant for the
number of faces meeting a single ball after any coordinate projection. -/
namespace Channel.Skeleton
open Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {n r j h t m i : ℕ} {R : ℝ} {f : Vec r → Vec j}

def normalize (R : ℝ) (x : Vec j) : Vec j := fun i => x i / R
def stretch (R : ℝ) (x : Vec j) : Vec j := fun i => x i * R

lemma normalized {x : Vec j} (pR : 0 < R) (u : x ∈ side R j) :
    Cube (normalize R x) := by
  intro i
  exact ⟨div_nonneg (u.1 i) pR.le,(div_le_one pR).mpr (u.2 i)⟩

lemma norm_stretched (R : ℝ) (x : Vec j) (pR : 0 < R) :
    stretch R (normalize R x) = x := funext fun _ => div_mul_cancel₀ _ pR.ne'

lemma stretch_near {x y : Vec j} {a : ℝ} (pR : 0 < R)
    (w : Within a x y) : Within (a*R) (stretch R x) (stretch R y) := by
  intro l
  simp only [stretch,← add_mul]
  exact ⟨mul_le_mul_of_nonneg_right (w l).1 pR.le,mul_le_mul_of_nonneg_right (w l).2 pR.le⟩

def tag (m : ℕ) (x : Vec j) : Point m j :=
  if v : Cube x then digitize m v else pack (fun _ => 0)

lemma tag_close {x y : Vec j} (vx : Cube x) (vy : Cube y) (pm : 0 < m)
    (w : dist x y < 1 / (m:ℝ)) : Close 1 (tag m x) (tag m y) := by
  rw [tag,tag,dif_pos vx,dif_pos vy]
  exact digit_step vx vy ((within_dist (by positivity)).mpr w.le)
    (div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)).le

lemma read_close {x : Vec j} {y : Point m j} (pm : 0 < m)
    (vx : Cube x) (w : Close j (tag m x) y) :
    Within (((j:ℝ)+1)/m) x (position m y) := by
  rw [tag,dif_pos vx] at w
  intro l
  have b := (close_iff _ _).mp w l
  have u : ((coord (digitize m vx) l).val:ℝ) ≤ ((coord y l).val:ℝ) + j := by
    exact_mod_cast b.1
  have v : ((coord y l).val:ℝ) ≤ ((coord (digitize m vx) l).val:ℝ) + j := by
    exact_mod_cast b.2
  obtain ⟨g,e⟩ := brackets m vx l
  have p : 0 < (m:ℝ) := by positivity
  simp only [position]
  constructor
  · rw [← add_div,le_div_iff₀ p]
    linarith
  rw [div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
  linarith

lemma mesh_approx (pR : 0 < R) (cont : ContinuousOn f (skeleton n r h))
    (rng : Set.MapsTo f (skeleton n r h) (side R j)) :
    ∃ (m t : ℕ) (g : Point (n*t) r → Point m j) (z : Point m j → Vec j),
      0 < t ∧ Regular (n:=n) (t:=t) h g ∧ Tracks n h t f g z := by
  let m := ⌈((j:ℝ)+1)*R⌉₊
  have mge : ((j:ℝ)+1)*R ≤ m := Nat.le_ceil _
  have pm : 0 < m := Nat.cast_pos (α:=ℝ) |>.mp ((by positivity : 0 < ((j:ℝ)+1)*R).trans_le mge)
  let F : Vec r → Vec j := fun x => normalize R (f x)
  have vf : ∀ x ∈ skeleton n r h, Cube (F x) := fun _ h => normalized pR (rng h)
  have cf : ContinuousOn F (skeleton n r h) :=
    continuousOn_pi.mpr fun l => ((continuousOn_pi.mp cont) l).div_const R
  obtain ⟨d,pd,close⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact_skeleton _ _ _).uniformContinuousOn_of_continuous cf) (1/(m:ℝ)) (by positivity)
  obtain ⟨s,ps⟩ := exists_nat_one_div_lt pd
  let t := s+1
  have small : 1 / (t:ℝ) < d := by simpa [t] using ps
  let g : Point (n*t) r → Point m j := fun x => tag m (F (position t x))
  refine ⟨m,t,g,fun y => stretch R (position m y),Nat.succ_pos _,?_,?_⟩
  · intro x y vx vy c
    exact tag_close (vf _ vx) (vf _ vy) pm (close _ vx _ vy ((position_step c t).trans_lt small))
  intro x vx y c
  have v := stretch_near pR (read_close pm (vf _ vx) c)
  change Within _ (stretch R (normalize R (f (position t x)))) _ at v
  rw [norm_stretched R _ pR] at v
  apply le_trans ((within_dist (by positivity)).mp v)
  rw [div_mul_eq_mul_div,div_le_one (by positivity)]
  exact mge

def projectCost (r j : ℕ) : ℝ := ((↑(2*j : ℕ) : ℝ)+1)^j * ((j:ℝ)+2)^r * 3^r

lemma rate_bound (pn : 0 < n) (ij : i ≤ j) :
    rate n r 1 i * (n:ℝ)^(r-j) ≤ ((j:ℝ)+2)^r * 3^r := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast pn
  have big : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
  rw [rate,width,mul_assoc,div_pow,div_mul_eq_mul_div]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right ij 2) _)
    ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity) (by positivity)
  norm_num only [Nat.reduceMul,Nat.reduceAdd,Nat.cast_ofNat]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.sub_le _ _))
    ((pow_le_pow_left₀ (by positivity) (by norm_num : (n:ℝ) ≤ (n+1:ℕ)) _).trans
      (pow_le_pow_right₀ big (Nat.sub_le_sub_left ij r))) (by positivity) (by positivity)

theorem projected (pn : 0 < n) (jh : j ≤ h) (hr : h ≤ r) (pR : 0 < R)
    (cont : ContinuousOn f (skeleton n r h))
    (rng : Set.MapsTo f (skeleton n r h) (side R j)) :
    ∃ z, (n:ℝ)^(r-j) ≤ projectCost r j * (touched n h f z).card := by
  obtain ⟨m,t,g,z,pt,u,v⟩ := mesh_approx pR cont rng
  obtain ⟨y,i,ij,e⟩ := overlap_raw pn pt jh hr u v
  refine ⟨y,?_⟩
  calc
    _ = 1 * (n:ℝ)^(r-j) := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right e (by positivity)
    _ = (((↑(2*j : ℕ) : ℝ)+1)^j * (touched n h f y).card) *
        (rate n r 1 i * (n:ℝ)^(r-j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate_bound (r:=r) pn ij) (by positivity)
    _ = _ := by unfold projectCost; ring

end
end Channel.Skeleton

