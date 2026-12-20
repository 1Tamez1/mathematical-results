import Channel.Crossing

/-! A sequence of vertex cuts. Each step takes the coboundary of the
previous cocycle restricted to one side of the next cut. The result
vanishes on a face if any one test is constant on its corners. -/
namespace Channel.Crossing
open Presentation.Mesh Presentation.Antipode Finset Channel.Overlap Channel.HullBox
open scoped Classical
noncomputable section

variable {n r k m : ℕ}

abbrev Tests (r m k : ℕ) := Fin r → Point m k → Bit
def rest (a : Tests (r+1) m k) : Tests r m k := fun i => a i.succ

def select (u : Point m k → Bit) (f : Box m k → Bit) (y : Box m k) :=
  if u (left y) = 1 then f y else 0

def cuts : {r : ℕ} → Tests r m k → Box m k → Bit
  | 0, _ => baseBit (grid m k)
  | _+1, a => dual (grid m k) (select (a 0) (cuts (rest a)))

lemma closed (a : Tests r m k) (y : Box m k) : dual (grid m k) (cuts a) y = 0 := by
  cases r
  · exact dual_base _ _
  exact dual_twice _ _ _

lemma homogeneous (a : Tests r m k) {y : Box m k} (h : cuts a y ≠ 0) :
    (grid m k).dim y = r := by
  induction r generalizing y with
  | zero =>
    simp only [cuts,baseBit] at h
    exact (grid m k).bottom (by by_contra v; simp [v] at h)
  | succ r ih =>
    rw [cuts] at h
    obtain ⟨z,t,g⟩ := dual_ne h
    have q : cuts (rest a) z ≠ 0 := fun p => g (by simp [select,p])
    rw [(grid m k).rises t,ih (rest a) q]

def Same (a b : Tests r m k) (y : Box m k) :=
  ∀ i v, Corner v y → a i v = b i v

lemma local_cuts {a b : Tests r m k} {y : Box m k} (h : Same a b y) :
    cuts a y = cuts b y := by
  induction r generalizing y with
  | zero => rfl
  | succ r ih =>
    rw [cuts,cuts]
    apply dual_ext
    intro z t
    rw [select,select,h 0 _ ((left_corner z).up t),
      ih (a:=rest a) (b:=rest b) (y:=z) (fun i v g => h i.succ v (g.up t))]

def layer (a : Tests (r+1) m k) := select (a 0) (cuts (rest a))

lemma local_layer {a b : Tests (r+1) m k} {y : Box m k} (h : Same a b y) :
    layer a y = layer b y := by
  simp only [layer,select,h 0 _ (left_corner y),
    local_cuts (a:=rest a) (b:=rest b) (y:=y) (fun i v g => h i.succ v g)]

lemma fixed_cut (a : Tests r m k) (y : Box m k) (i : Fin r)
    (t : Bit) (h : ∀ v, Corner v y → a i v = t) : cuts a y = 0 := by
  induction r generalizing y with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    rw [cuts]
    cases i using Fin.cases with
    | zero =>
      by_cases e : t = 1
      · rw [← closed (rest a) y]
        apply dual_ext
        exact fun z g => if_pos ((h _ ((left_corner z).up g)).trans e)
      exact dual_zero fun z g => if_neg (by rw [h _ ((left_corner z).up g)]; exact e)
    | succ i =>
      refine dual_zero fun z g => ?_
      have v := ih (rest a) z i (fun x u => h x (u.up g))
      simp [select,v]

end
end Channel.Crossing
