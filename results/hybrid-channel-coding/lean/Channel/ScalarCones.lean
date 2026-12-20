import Channel.ScalarReadout

/-! Two Lipschitz bounds on a scalar reading, obtained from the
labels of the midpoint cells. The interval is nonempty everywhere
on the cube and any cell that actually contributes fits the tolerance. -/
namespace Channel.ScalarPlan
open MeasureTheory Presentation.Mesh Finset Channel.Scalar
open scoped Classical
noncomputable section

variable {r n M : ℕ} {ε L : ℝ} {exactly : Bool} {F : Node r n → ℝ}

def radius (n : ℕ) : ℝ := 1/(2*(n+1:ℕ))

lemma rad_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

lemma cover (n : ℕ) {x : Vec r} (v : Cube x) :
    ∃ a : Node r n, dist x (Digital.center a) ≤ radius n := by
  have t : 1 ≤ ((n+1:ℕ):ℝ) * (2*radius n) := by
    have e : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    unfold radius
    apply le_of_eq
    field_simp
  obtain ⟨a,g⟩ := Digital.net t v
  exact ⟨a,(within_dist (rad_pos _).le).mp g⟩

def toll (a : Node r n) (x : Vec r) := max 0 (dist x (Digital.center a)-radius n)

lemma toll_move (a : Node r n) (x y : Vec r) : toll a x ≤ toll a y + dist x y := by
  have t := dist_triangle x y (Digital.center a)
  exact max_le (add_nonneg (le_max_left _ _) dist_nonneg)
    (by linarith [show dist y (Digital.center a)-radius n ≤ toll a y from le_max_right _ _])

lemma toll_free {x : Vec r} {a : Node r n} (w : dist x (Digital.center a) ≤ radius n) :
    toll a x = 0 := max_eq_left (sub_nonpos.mpr w)

def smallAt (F : Node r n → ℝ) (x : Vec r) :=
  Classical.choose (univ.exists_min_image (fun a => F a + toll a x) univ_nonempty)

def bigAt (F : Node r n → ℝ) (x : Vec r) :=
  Classical.choose (univ.exists_max_image (fun a => F a - toll a x) univ_nonempty)

def lo (F : Node r n → ℝ) (x : Vec r) := F (smallAt F x) + toll (smallAt F x) x

def hi (F : Node r n → ℝ) (x : Vec r) := F (bigAt F x) - toll (bigAt F x) x

lemma lo_le (F : Node r n → ℝ) (x : Vec r) (a : Node r n) : lo F x ≤ F a + toll a x :=
  (Classical.choose_spec (univ.exists_min_image (fun i => F i+toll i x)
    univ_nonempty)).2 a (mem_univ _)

lemma le_hi (F : Node r n → ℝ) (x : Vec r) (a : Node r n) : F a - toll a x ≤ hi F x :=
  (Classical.choose_spec (univ.exists_max_image (fun i => F i-toll i x)
    univ_nonempty)).2 a (mem_univ _)

lemma lo_move (F : Node r n → ℝ) (x y : Vec r) : lo F x ≤ lo F y + dist x y := by
  apply (lo_le F x (smallAt F y)).trans
  rw [lo,add_assoc]
  exact add_le_add le_rfl (toll_move _ _ _)

lemma hi_move (F : Node r n → ℝ) (x y : Vec r) : hi F x ≤ hi F y + dist x y := by
  have t := toll_move (bigAt F x) y x
  rw [dist_comm y x] at t
  have s := le_hi F y (bigAt F x)
  conv_lhs => unfold hi
  linarith

lemma cont {α : Type} [MetricSpace α] {f : α → ℝ}
    (h : ∀ x y, f x ≤ f y + dist x y) : Continuous f := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_le]
  simp only [NNReal.coe_one,one_mul]
  have v := h y x
  rw [dist_comm y x] at v
  constructor <;> linarith [h x y]

lemma bridge (F : Node r n → ℝ) {x : Vec r} (v : Cube x) :
    ∃ a : Node r n, dist x (Digital.center a) ≤ radius n ∧ lo F x ≤ F a ∧ F a ≤ hi F x := by
  obtain ⟨a,t⟩ := cover n v
  exact ⟨a,t,by simpa only [toll_free t,add_zero] using lo_le F x a,
    by simpa only [toll_free t,sub_zero] using le_hi F x a⟩

structure Fit (F : Node r n → ℝ) (ε : ℝ) : Prop where
  positive : 0 < ε
  coarse : ε ≤ 1
  room : radius n < ε
  band : ∀ a, 0 ≤ F a ∧ F a ≤ ε-radius n

lemma Fit.inside (f : Fit F ε) {x : Vec r} (v : Cube x) :
    0 ≤ lo F x ∧ lo F x ≤ hi F x ∧ hi F x ≤ ε-radius n := by
  obtain ⟨_,_,a,b⟩ := bridge F v
  exact ⟨add_nonneg (f.band _).1 (le_max_left _ _),a.trans b,
    (sub_le_self _ (le_max_left _ _)).trans (f.band _).2⟩

lemma Fit.ends (f : Fit F ε) {x : Vec r} (v : Cube x) :
    ∃ a b : Node r n, F a ≤ lo F x ∧ hi F x ≤ F b ∧
      Within ε x (Digital.center a) ∧ Within ε x (Digital.center b) := by
  obtain ⟨u,t,w⟩ := f.inside v
  refine ⟨smallAt F x,bigAt F x,le_add_of_nonneg_right (le_max_left _ _),
    sub_le_self _ (le_max_left _ _),?_,?_⟩
  · have g := t.trans w
    have h : dist x (Digital.center (smallAt F x))-radius n ≤ toll (smallAt F x) x :=
      le_max_right _ _
    unfold lo at g
    apply (within_dist f.positive.le).mpr
    linarith [(f.band (smallAt F x)).1]
  have g := u.trans t
  have h : dist x (Digital.center (bigAt F x))-radius n ≤ toll (bigAt F x) x :=
    le_max_right _ _
  unfold hi at g
  apply (within_dist f.positive.le).mpr
  linarith [(f.band (bigAt F x)).2]

end
end Channel.ScalarPlan
