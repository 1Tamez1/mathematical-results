import Channel.IntegerGrid

/-! Theorem 3 with the infinite integer target, finite chain support,
and a translated real bounding cube. The interpretation of the error sum
uses finite subsums of nonnegative terms. -/
namespace Channel.Lattice
open Presentation.Mesh Presentation.Antipode Finset
open scoped Classical
noncomputable section

variable {n r k : ℕ} {T : ℝ} {o : Origin k} {F : Box n r → Cell k → Bit}
    {W : Finset (Cell k)} {β : Cell k → ℝ} {g D : ℕ → ℝ}

/-- The finite set W covers the support of every image chain. -/
structure Chain (F : Box n r → Cell k → Bit) (W : Finset (Cell k)) : Prop where
  support : ∀ a z, F a z ≠ 0 → z ∈ W
  graded : ∀ a z, F a z ≠ 0 → (grid n r).dim a = dim z
  boundary : ∀ a y, (∑ z ∈ W, if adjacent y z then F a z else 0) =
    dual (grid n r) (fun b => F b y) a
  odd : ∀ a ∈ (grid n r).base, ∑ z ∈ W, F a z = 1

def Bounded (F : Box n r → Cell k → Bit) (o : Origin k) (T : ℝ) :=
  ∀ a y, F a y ≠ 0 → fits T o y

def Budget (β : Cell k → ℝ) (D : ℕ → ℝ) :=
  ∀ i (V : Finset (Cell k)), (∀ z ∈ V, dim z = i) → ∑ z ∈ V, β z ≤ D i

def trim (F : Box n r → Cell k → Bit) (o : Origin k) (T : ℝ)
    (a : Box n r) (z : Box ⌊T⌋₊ k) := F a (place ⌊T⌋₊ o z)

lemma restrict_sum (c : Chain F W) (b : Bounded F o T) (a : Box n r)
    (G : Cell k → Bit) (h : ∀ y, G y ≠ 0 → F a y ≠ 0) :
    (∑ y, G (place ⌊T⌋₊ o y)) = ∑ z ∈ W, G z := by
  let V := univ.image (place ⌊T⌋₊ o)
  have e : (∑ y, G (place ⌊T⌋₊ o y)) = ∑ z ∈ V, G z :=
    (sum_image (place_inj _ _).injOn).symm
  rw [e]
  calc
    _ = ∑ z ∈ V ∪ W, G z := by
      refine sum_subset subset_union_left (fun z _ hz => ?_)
      by_contra v
      obtain ⟨y,rfl⟩ := place_range (b _ _ (h _ v))
      exact hz (mem_image.mpr ⟨y,mem_univ _,rfl⟩)
    _ = _ := by
      symm
      exact sum_subset subset_union_right fun z _ hz =>
        by_contra fun v => hz (c.support a z (h _ v))

lemma trim_chain (c : Chain F W) (b : Bounded F o T) :
    Overlap.Chain (trim F o T) := by
  have grad : ∀ a y, trim F o T a y ≠ 0 →
      (grid n r).dim a = (grid ⌊T⌋₊ k).dim y := fun a y h =>
    (c.graded _ _ h).trans (place_dim _ _)
  refine Overlap.chain_of_graded grad ?_ ?_
  · intro a
    funext y
    have e := restrict_sum c b a
      (fun z => if adjacent (place ⌊T⌋₊ o y) z then F a z else 0)
      (by intro z v m; simp [m] at v)
    rw [c.boundary] at e
    simp only [place_adj,← sum_filter,filter_mem_eq_inter,univ_inter] at e
    exact e
  intro a ha
  have t := (restrict_sum c b a (F a) (fun _ q => q)).trans (c.odd a ha)
  refine Eq.trans (sum_subset (subset_univ _) ?_) t
  intro y _ h
  by_contra u
  exact h (vertex_iff.mpr ((grad _ _ u).symm.trans (vertex_iff.mp ha)))

lemma trim_budget (h : Budget β D) (o : Origin k) (m : ℕ) :
    ByDegree (grid m k) (β ∘ place m o) D := by
  intro i
  let S := univ.filter (fun z => (grid m k).dim z = i)
  have g : ∀ z ∈ S.image (place m o), dim z = i := by
    intro z hz
    obtain ⟨y,u,rfl⟩ := mem_image.mp hz
    exact (place_dim o y).trans (mem_filter.mp u).2
  have e := h _ _ g
  rw [sum_image (place_inj m o).injOn] at e
  exact e

def corner (u : ℝ) : ∀ k, Origin k
  | 0 => ()
  | k+1 => (corner u k,u)

def size : {k : ℕ} → Cell k → ℝ
  | 0, _ => 0
  | _+1, (a,x) => max (size a) (|(lower x:ℝ)|+axisDim x)

lemma size_nonneg (z : Cell k) : 0 ≤ size z := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rcases z with ⟨_,_⟩
    rw [size]
    exact le_max_of_le_right (by positivity)

lemma size_fits {z : Cell k} {R : ℝ} (h : size z ≤ R) :
    fits (2*R) (corner (-R) k) z := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rcases z with ⟨y,x⟩
    rw [size,max_le_iff] at h
    rw [corner,fits]
    refine ⟨ih h.1,?_,?_⟩
    · linarith [neg_le_abs (lower x:ℝ),h.2,Nat.cast_nonneg (α:=ℝ) (axisDim x)]
    linarith [le_abs_self (lower x:ℝ),h.2]

lemma inside (c : Chain F W) : ∃ o T, 1 ≤ T ∧ Bounded F o T := by
  let R := 1 + ∑ z ∈ W, size z
  have u : 0 ≤ ∑ z ∈ W, size z := sum_nonneg fun z _ => size_nonneg z
  refine ⟨corner (-R) k, 2*R, by unfold R; linarith, fun a z v => size_fits ?_⟩
  have e := single_le_sum (f:=size) (fun y _ => size_nonneg y) (c.support a z v)
  unfold R
  linarith

lemma lemma_four_in (c : Chain F W) (b : Bounded F o T) :
    ∃ z, 1 ≤ ((↑(2*k:ℕ):ℝ)+1)^k *
      Overlap.boxNorm n r (dim z) (fun a => F a z) := by
  obtain ⟨y,h⟩ := Overlap.unavoidable (trim_chain c b)
  exact ⟨place ⌊T⌋₊ o y,by rw [place_dim]; exact h⟩

theorem lemma_four (c : Chain F W) :
    ∃ z, 1 ≤ ((↑(2*k:ℕ):ℝ)+1)^k *
      Overlap.boxNorm n r (dim z) (fun a => F a z) := by
  obtain ⟨_,_,_,b⟩ := inside c
  exact lemma_four_in c b

theorem nested (c : Chain F W) (b : Bounded F o T)
    (e : ∀ y, Overlap.boxNorm n r (dim y) (fun a => F a y) ≤ g (dim y) + β y)
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ z, 0 ≤ β z) (h : Budget β D)
    {R : ℕ → ℕ} {u : ℕ} (a : Scales R u) (v : 0 < u) :
    1 ≤ Presentation.Mesh.factor (2*k) k * (uniformCost k g R +
      errorCost ⌊T⌋₊ k D R) := by
  refine Overlap.finite_overlap (trim_chain c b) ?_ hg (fun _ => hb _)
    (trim_budget h o ⌊T⌋₊) a v
  intro y
  have q := e (place ⌊T⌋₊ o y)
  rw [place_dim] at q
  exact q

theorem theorem_three (c : Chain F W) (b : Bounded F o T) (u : 1 ≤ T)
    (e : ∀ y, Overlap.boxNorm n r (dim y) (fun a => F a y) ≤ g (dim y) + β y)
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ z, 0 ≤ β z) (h : Budget β D)
    {d : ℕ → ℕ} (a : Monotone d) (z : d 0 = 0) :
    1 ≤ Presentation.Mesh.factor (2*k) k * (uniformCost k g (Overlap.dyadic k d) +
      Overlap.errors k D (Overlap.dyadic k d) (4*k*T)) := by
  refine Overlap.theorem_three (trim_chain c b) ?_ hg (fun _ => hb _)
    (trim_budget h o ⌊T⌋₊) a z (Nat.floor_le (zero_le_one.trans u))
  intro y
  have q := e (place ⌊T⌋₊ o y)
  rw [place_dim] at q
  exact q

theorem no_cutoff (c : Chain F W)
    (e : ∀ y, Overlap.boxNorm n r (dim y) (fun a => F a y) ≤ g (dim y) + β y)
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ z, 0 ≤ β z) (h : Budget β D)
    {d : ℕ → ℕ} (a : Monotone d) (z : d 0 = 0) :
    1 ≤ Presentation.Mesh.factor (2*k) k * (uniformCost k g (Overlap.dyadic k d) +
      Overlap.allErrors k D (Overlap.dyadic k d)) := by
  obtain ⟨o,T,_,b⟩ := inside c
  refine Overlap.no_cutoff (trim_chain c b) ?_ hg (fun _ => hb _)
    (trim_budget h o ⌊T⌋₊) a z
  intro y
  have q := e (place ⌊T⌋₊ o y)
  rw [place_dim] at q
  exact q

end
end Channel.Lattice
