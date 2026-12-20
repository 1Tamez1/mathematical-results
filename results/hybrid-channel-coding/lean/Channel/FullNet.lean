import Channel.FullGrid

/-! Every input lies within half the inter-slab gap of some point of
a full separated grid. Offsets can be chosen independently by axis.
Both end slabs are closed for a fixed spacing strictly above 2ε. -/
namespace Channel.Saturation
open Finset Presentation.Mesh MeasureTheory Channel.Packing Channel.Digital
open scoped Classical
noncomputable section

variable {n m r k M : ℕ} {a b h L ε δ : ℝ} {C : RealCode r k M L}

def radius (n : ℕ) (h : ℝ) := ((n+1:ℝ)*h-1)/2

def location (h : ℝ) (u : Vec r) (v : Digits n r) : Vec r :=
  fun i => u i + (v i).val*h

lemma mesh {u : Vec r} (p : 0 < h) (d : 2*ε < h)
    (w : ∀ i, 0 ≤ u i ∧ u i ≤ 1-n*h) : Test (location (n:=n) h u) ε := by
  constructor
  · intro j i
    have q : ((j i).val:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (j i).isLt
    exact ⟨add_nonneg (w i).1 (by positivity),by
      unfold location
      linarith [(w i).2,mul_le_mul_of_nonneg_right q p.le]⟩
  have t {i j : Fin (n+1)} (a : (i.val:ℝ)*h ≤ j.val*h+2*ε) : i ≤ j := by
    by_contra! e
    have b : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast e
    linarith [mul_le_mul_of_nonneg_right b p.le]
  intro a b f
  funext i
  obtain ⟨v,q⟩ := f i
  unfold location at v q
  exact le_antisymm (t (by linarith)) (t (by linarith))

lemma slide_one (p : 0 < h) (d : (n:ℝ)*h ≤ 1) (g : 1 ≤ (n+1:ℝ)*h)
    {x : ℝ} (v : 0 ≤ x ∧ x ≤ 1) :
    ∃ (j : Fin (n+1)) (u : ℝ), (0 ≤ u ∧ u ≤ 1-n*h) ∧
      x ≤ u+j.val*h+radius n h ∧ u+j.val*h ≤ x+radius n h := by
  let R := radius n h
  have f : 0 ≤ R := by unfold R radius; linarith
  let i := min n ⌊(x+R)/h⌋₊
  have b : (i:ℝ)*h ≤ x+R := (le_div_iff₀ p).mp
    ((Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le
      (div_nonneg (add_nonneg v.1 f) p.le)))
  have a : x ≤ (1-n*h)+i*h+R := by
    rcases min_choice n ⌊(x+R)/h⌋₊ with e|e
    · rw [show i = n from e]
      linarith [v.2]
    have w := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one ((x+R)/h))
    rw [show ⌊(x+R)/h⌋₊ = i from e.symm] at w
    have t : 2*R = (n+1:ℝ)*h-1 := by unfold R radius; ring
    linarith
  let u := min (1-n*h) (x+R-i*h)
  refine ⟨⟨i,Nat.lt_succ_iff.mpr (min_le_left _ _)⟩,u,
    ⟨le_min (by linarith) (by linarith),min_le_left _ _⟩,?_⟩
  change x ≤ u+i*h+R ∧ u+i*h ≤ x+R
  unfold u
  rw [← min_add_add_right,← min_add_add_right]
  exact ⟨le_min a (by linarith),min_le_of_right_le (by linarith)⟩

theorem near_grid (p : 0 < h) (e : 2*ε < h) (d : (n:ℝ)*h ≤ 1) (g : 1 ≤ (n+1:ℝ)*h)
    {x : Vec r} (v : Cube x) :
    ∃ f : Digits n r → Vec r, Test f ε ∧ ∃ a, Within (radius n h) x (f a) := by
  choose j u w z using fun i => slide_one p d g (v i)
  exact ⟨location h u,mesh p e w,j,z⟩

end
end Channel.Saturation
