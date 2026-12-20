import Channel.FiniteSeed
import Channel.QueryFrame

/-! Exact digital count. An endpoint grid gives a strict 2ε packing
and an equal-sized grid of midpoints covers the cube at closed radius ε. -/
namespace Channel.Digital
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {n r k B M : ℕ} {L ε δ p : ℝ} {x : Vec r}

def count (r : ℕ) (ε : ℝ) := ⌈1/(2*ε)⌉₊ ^ r

def codeSize (r : ℕ) (ε p : ℝ) := ⌈(1-p)*count r ε⌉₊

lemma count_pos (r : ℕ) (u : 0 < ε) : 0 < count r ε :=
  pow_pos (Nat.ceil_pos.mpr (by positivity)) _

lemma tune (u : 0 < ε) : ∃ n : ℕ, n+1 = ⌈1/(2*ε)⌉₊ ∧
    (n:ℝ)*(2*ε) < 1 ∧ 1 ≤ (n+1:ℕ)*(2*ε) := by
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ceil_pos.mpr (show 0 < 1/(2*ε) by positivity)).ne'
  have a : n < ⌈1/(2*ε)⌉₊ := by omega
  exact ⟨n,e.symm,(lt_div_iff₀ (by positivity)).mp (Nat.lt_ceil.mp a),
    (div_le_iff₀ (by positivity)).mp (Nat.ceil_le.mp e.le)⟩

abbrev Digits (n r : ℕ) := Fin r → Fin (n+1)

def vertex (y : Digits n r) : Vec r := fun j => ((y j).val:ℝ) / n

lemma vertex_cube (y : Digits n r) : Cube (vertex y) := by
  intro i
  simp only [vertex]
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp (y i).isLt) (by positivity)⟩

lemma packed (w : (n:ℝ)*(2*ε) < 1) {x y : Digits n r}
    (b : Within (ε+ε) (vertex x) (vertex y)) : x = y := by
  have g (a b : Fin (n+1)) (h : (a.val:ℝ)/n ≤ (b.val:ℝ)/n+(ε+ε)) : a ≤ b := by
    by_contra! p
    have d : 0 < n := by omega
    have t : 0 < (n:ℝ) := by exact_mod_cast d
    rw [div_le_iff₀ t,add_mul,div_mul_cancel₀ _ t.ne'] at h
    have f : (b.val:ℝ)+1 ≤ a.val := by exact_mod_cast p
    linarith
  exact funext fun i => le_antisymm (g _ _ (b i).1) (g _ _ (b i).2)

def center (y : Digits n r) : Vec r := fun j => ((y j).val + 1/2:ℝ) / (n+1:ℕ)

lemma near_one (w : 1 ≤ (n+1:ℕ)*(2*ε)) {a : ℝ} (v : 0 ≤ a ∧ a ≤ 1) :
    ∃ i : Fin (n+1), a ≤ (i.val + 1/2:ℝ)/(n+1:ℕ)+ε ∧
      (i.val + 1/2:ℝ)/(n+1:ℕ) ≤ a+ε := by
  let q : ℝ := (n+1:ℕ)
  let m := min n ⌊a*q⌋₊
  have h : m ≤ n := min_le_left _ _
  have t : 0 < q := by unfold q; positivity
  have u : (m:ℝ) ≤ a*q :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg v.1 t.le))
  have b : a*q ≤ (m:ℝ)+1 := by
    rcases min_choice n ⌊a*q⌋₊ with e|e
    · rw [show m = n from e]
      exact (mul_le_of_le_one_left t.le v.2).trans_eq (by simp [q])
    rw [show m = ⌊a*q⌋₊ from e]
    exact (Nat.lt_floor_add_one _).le
  change 1 ≤ q*(2*ε) at w
  refine ⟨⟨m,by omega⟩,?_,?_⟩
  · rw [← sub_le_iff_le_add,le_div_iff₀ t]
    change (a-ε)*q ≤ (m:ℝ)+1/2
    linarith
  rw [div_le_iff₀ t]
  change (m:ℝ)+1/2 ≤ (a+ε)*q
  linarith

lemma net (w : 1 ≤ (n+1:ℕ)*(2*ε)) (v : Cube x) :
    ∃ y : Digits n r, Within ε x (center y) := by
  choose i a b using fun j => near_one w (v j)
  exact ⟨i,fun j => ⟨a j,b j⟩⟩

lemma labels (r : ℕ) (u : 0 < ε) :
    ∃ (f : Vec r → Fin (count r ε)) (g : Fin (count r ε) → Vec r),
      Measurable f ∧ ∀ x, Cube x → Within ε x (g (f x)) := by
  obtain ⟨n,e,_,w⟩ := tune u
  have a : count r ε = Fintype.card (Digits n r) := by simp [count,Digits,e]
  rw [a]
  let S (i : Digits n r) := {x : Vec r | Within ε x (center i)}
  have b (i) : MeasurableSet (S i) := by
    simp only [S,within_dist u.le]
    exact measurableSet_le (measurable_id.dist measurable_const) measurable_const
  obtain ⟨f,q,h⟩ := Query.label_exists S b
  exact ⟨f,center ∘ (Fintype.equivFin (Digits n r)).symm,q,fun x v => h x (net w v)⟩

lemma packing (r : ℕ) (u : 0 < ε) :
    ∃ f : Fin (count r ε) → Vec r, (∀ i, Cube (f i)) ∧
      ∀ i j, Within (ε+ε) (f i) (f j) → i = j := by
  obtain ⟨n,e,w,_⟩ := tune u
  let q := Fintype.equivFinOfCardEq (α:=Digits n r)
    (show Fintype.card (Digits n r) = count r ε by simp [Digits,count,e])
  exact ⟨vertex ∘ q.symm,fun _ => vertex_cube _,fun _ _ g =>
    q.symm.injective (packed w g)⟩

end
end Channel.Digital
