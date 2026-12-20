import Channel.VertexCuts

/-! The target cochain may depend on the input vertex at which it is
used. Agreement on supporting target faces suffices for Stokes. -/
namespace Channel.Crossing
open Presentation.Mesh Presentation.Antipode Finset Channel.Overlap Channel.HullBox
open scoped Classical
noncomputable section

variable {n r k m : ℕ} {F : Box n r → Box m k → Bit}

def takeBack (F : Box n r → Box m k → Bit)
    (w : Point n r → Box m k → Bit) (a : Box n r) :=
  ∑ y, w (left a) y * F a y

lemma freeze (c : Chain F) (a : Box n r) (g : Box m k → Bit) :
    (∑ y, dual (grid m k) g y * F a y) =
      dual (grid n r) (fun b => ∑ y, g y * F b y) a := by
  rw [dual_apply,c.commutes,← dual_sum (grid n r) (fun b y => g y * F b y)]
  apply sum_congr rfl
  intro y _
  simp [edgeSum,dual,mul_sum]

lemma natural (c : Chain F) (w : Point n r → Box m k → Bit)
    (h : ∀ a b, a ∈ (grid n r).up b → ∀ y, F b y ≠ 0 →
      w (left a) y = w (left b) y) :
    takeBack F (fun v => dual (grid m k) (w v)) =
      dual (grid n r) (takeBack F w) := by
  funext a
  rw [takeBack,freeze c]
  apply dual_ext
  intro b g
  apply sum_congr rfl
  intro y _
  by_cases e : F b y = 0
  · simp [e]
  rw [h a b g y e]

structure Compatible (F : Box n r → Box m k → Bit)
    (A : Point n r → Tests r m k) : Prop where
  agree : ∀ a b, a ∈ (grid n r).up b → ∀ y, F b y ≠ 0 →
    Same (A (left a)) (A (left b)) y
  first : ∀ a y, F a y ≠ 0 → ∀ i, coord (left a) i = 0 →
    ∀ v, Corner v y → A (left a) i v = 0
  last : ∀ a y, F a y ≠ 0 → ∀ i, coord (left a) i = Fin.last n →
    ∀ v, Corner v y → A (left a) i v = 1

variable {G : Box n (r+1) → Box m k → Bit}
  {A : Point n (r+1) → Tests (r+1) m k}

def reduce (A : Point n (r+1) → Tests (r+1) m k) (x : Point n r) :=
  rest (A (x,Fin.last n))

lemma Compatible.top (h : Compatible G A) : Compatible (Crossing.top G) (reduce A) := by
  constructor
  · intro a b w y t i v z
    have e : (a,node (Fin.last n)) ∈ (grid n (r+1)).up (b,node (Fin.last n)) := by
      change _ ∈ both (grid n r) (line n) _
      simp [both,w]
    exact h.agree _ _ e y t i.succ v z
  · exact fun a y t i u => h.first (a,node (Fin.last n)) y t i.succ u
  exact fun a y t i u => h.last (a,node (Fin.last n)) y t i.succ u

lemma side_zero (h : Compatible G A) (a : Box n r) (e : Edge a) (b : PathCell n) :
    takeBack G (fun x => layer (A x)) (a,b) = 0 := by
  apply sum_eq_zero
  intro y _
  by_cases v : G (a,b) y = 0
  · rw [v,mul_zero]
  have z : cuts (rest (A (left (a,b)))) y = 0 := by
    obtain ⟨i,u|u⟩ := e
    · exact fixed_cut _ _ i 0 (h.first _ _ v i.succ u)
    exact fixed_cut _ _ i 1 (h.last _ _ v i.succ u)
  simp only [layer,select,z,ite_self,zero_mul]

lemma bottom_zero (h : Compatible G A) (a : Box n r) :
    takeBack G (fun x => layer (A x)) (a,node 0) = 0 := by
  apply sum_eq_zero
  intro y _
  by_cases v : G (a,node 0) y = 0
  · rw [v,mul_zero]
  simp [layer,select,h.first _ _ v 0 rfl _ (left_corner y)]

lemma top_agree (h : Compatible G A) :
    (fun a : Box n r => takeBack G (fun x => layer (A x)) (a,node (Fin.last n))) =
      takeBack (top G) (fun x => cuts (reduce A x)) := by
  funext a
  apply sum_congr rfl
  intro y _
  by_cases v : G (a,node (Fin.last n)) y = 0
  · simp [top,v]
  have g := h.last _ _ v 0 rfl _ (left_corner y)
  simp only [layer,select,g,if_true]
  rfl

theorem degree (c : Chain F) (U : Point n r → Tests r m k) (h : Compatible F U) :
    total (takeBack F (fun x => cuts (U x))) = 1 := by
  induction r with
  | zero =>
    rw [total,takeBack]
    simp only [cuts,baseBit,ite_mul,one_mul,zero_mul,← sum_filter]
    simpa [baseBit,grid,point] using c.total ()
  | succ r ih =>
    have w := natural c (fun x => layer (U x))
      (fun a b e y v => local_layer (h.agree a b e y v))
    change total (takeBack F (fun v => dual (grid m k) (layer (U v)))) = 1
    rw [w,boundary _ (side_zero h) (bottom_zero h),top_agree h]
    exact ih (top_chain c) _ h.top

theorem dimension (c : Chain F) (U : Point n r → Tests r m k) (h : Compatible F U) :
    r ≤ k := by
  by_contra! e
  have z : takeBack F (fun x => cuts (U x)) = 0 := by
    funext a
    apply sum_eq_zero
    intro y _
    have u : cuts (U (left a)) y = 0 := by
      by_contra t
      exact e.not_ge ((homogeneous _ t).symm.le.trans (grid_depth _ _ _))
    simp only [u,zero_mul]
  have w := degree c _ h
  rw [z,total_zero] at w
  exact zero_ne_one w

end
end Channel.Crossing
