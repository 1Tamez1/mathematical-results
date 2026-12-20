import Channel.Wave

/-! A polygonal model of the circle with two triangular waves. The four
edges include their endpoints, so either description at a corner works. -/
namespace Channel.Roll
open Fold
noncomputable section

def arm (x : ℝ) := wave x - 1/4

def Edge (p a b : ℝ) :=
  (0 ≤ p ∧ p ≤ 1/4 ∧ a = p-1/4 ∧ b = p) ∨
  (1/4 ≤ p ∧ p ≤ 1/2 ∧ a = p-1/4 ∧ b = 1/2-p) ∨
  (1/2 ≤ p ∧ p ≤ 3/4 ∧ a = 3/4-p ∧ b = 1/2-p) ∨
  (3/4 ≤ p ∧ p ≤ 1 ∧ a = 3/4-p ∧ b = p-1)

lemma edge (x : ℝ) : Edge (Int.fract x) (arm x) (arm (x+1/4)) := by
  have a := Int.fract_nonneg x
  have b := Int.fract_lt_one x
  have d : Int.fract (x+1/4) = Int.fract (Int.fract x+1/4) := by
    conv_lhs => rw [← Int.fract_add_floor x,add_right_comm,Int.fract_add_intCast]
  rw [arm,arm,wave,wave,d]
  by_cases h : Int.fract x < 3/4
  · rw [(Int.fract_eq_self (a := Int.fract x+1/4)).mpr ⟨by linarith, by linarith⟩]
    rcases le_total (Int.fract x) (1/4) with t|t
    · exact Or.inl ⟨a,t,by rw [min_eq_left (by linarith)],
        by rw [min_eq_left (by linarith)]; ring⟩
    rcases le_total (Int.fract x) (1/2) with u|u
    · exact Or.inr (Or.inl ⟨t,u,by rw [min_eq_left (by linarith)],
        by rw [min_eq_right (by linarith)]; ring⟩)
    exact Or.inr (Or.inr (Or.inl ⟨u,h.le,by rw [min_eq_right (by linarith)]; ring,
        by rw [min_eq_right (by linarith)]; ring⟩))
  have g : Int.fract (Int.fract x+1/4) = Int.fract x+1/4-1 := by
    have t := Int.fract_add_one (Int.fract x+1/4-1)
    rw [sub_add_cancel] at t
    exact t.trans (Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩)
  rw [g]
  exact Or.inr (Or.inr (Or.inr ⟨not_lt.mp h,b.le,by rw [min_eq_right (by linarith)]; ring,
    by rw [min_eq_left (by linarith)]; ring⟩))

lemma sum_arm (x : ℝ) : |arm x| + |arm (x+1/4)| = 1/4 := by
  rcases edge x with ⟨_,_,a,b⟩|⟨_,_,a,b⟩|⟨_,_,a,b⟩|⟨_,_,a,b⟩
  · rw [a,b,abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [a,b,abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [a,b,abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [a,b,abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring

lemma arm_bound (x : ℝ) : |arm x| ≤ 1/4 :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (sum_arm x).le

variable {x y t p q a b c d : ℝ}

lemma edge_arc (u : Edge p a b) (v : Edge q c d) (w : p ≤ q)
    (e : |a-c| ≤ t) (f : |b-d| ≤ t) : q-p ≤ 2*t ∨ p+1-q ≤ 2*t := by
  obtain ⟨e₁,e₂⟩ := abs_le.mp e
  obtain ⟨f₁,f₂⟩ := abs_le.mp f
  clear e f
  by_contra! h
  obtain ⟨i,j⟩ := h
  rcases u with ⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩ <;>
    rcases v with ⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩ <;>
    linarith

def Arc (t x y : ℝ) : Prop := ∃ j : ℤ, |x-y-(j:ℝ)| ≤ t

lemma Arc.symm (g : Arc t x y) : Arc t y x := by
  obtain ⟨j,h⟩ := g
  refine ⟨-j,?_⟩
  rw [Int.cast_neg,show y-x- -(j:ℝ) = -(x-y-(j:ℝ)) by ring,abs_neg]
  exact h

lemma ordered_arc (z : Int.fract x ≤ Int.fract y) (e : |arm x-arm y| ≤ t)
    (f : |arm (x+1/4)-arm (y+1/4)| ≤ t) : Arc (2*t) x y := by
  have a := Int.fract_add_floor x
  have b := Int.fract_add_floor y
  have h := Int.fract_nonneg x
  have g := Int.fract_lt_one y
  rcases edge_arc (edge x) (edge y) z e f with i|i
  · refine ⟨⌊x⌋-⌊y⌋,?_⟩
    rw [Int.cast_sub,abs_le]
    constructor <;> linarith
  refine ⟨⌊x⌋-⌊y⌋-1,?_⟩
  rw [Int.cast_sub,Int.cast_sub,Int.cast_one,abs_le]
  constructor <;> linarith

lemma arc (e : |arm x-arm y| ≤ t) (f : |arm (x+1/4)-arm (y+1/4)| ≤ t) :
    Arc (2*t) x y := by
  rcases le_total (Int.fract x) (Int.fract y) with q|q
  · exact ordered_arc q e f
  rw [abs_sub_comm] at e f
  exact (ordered_arc q e f).symm

end
end Channel.Roll
