import Channel.Displace

/-! A two-slope map of the interval. Each period a begins with a slow
segment of length t. The terminal fraction of the interval is exactly
one more slow segment. -/
namespace Channel.Packing
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {n : ℕ} {a b t s v x y : ℝ}

def ramp (t x : ℝ) := max 0 (min t x)

lemma ramp_low (t : ℝ) (u : x ≤ 0) : ramp t x = 0 := max_eq_left ((min_le_right _ _).trans u)

lemma ramp_high (e : 0 ≤ t) (u : t ≤ x) : ramp t x = t := by
  rw [ramp,min_eq_left u,max_eq_right e]

lemma ramp_lip (t : ℝ) (u : x ≤ y) : ramp t y - ramp t x ≤ y-x := by
  have h : min t y ≤ min t x + (y-x) := by
    rw [← min_add_add_right]
    exact le_min (by linarith [min_le_left t y]) (by linarith [min_le_right t y])
  rw [sub_le_iff_le_add',ramp,ramp,← max_add_add_right]
  exact max_le_max (by linarith) h

def slow (a t : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => ramp t x + slow a t n (x-a)

lemma slow_zero (n : ℕ) (g : 0 ≤ a) (l : x ≤ 0) : slow a t n x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [slow,ramp_low t l,ih (by linarith),zero_add]

lemma slow_end (a t : ℝ) (n : ℕ) (x : ℝ) :
    slow a t (n+1) x = slow a t n x + ramp t (x-n*a) := by
  induction n generalizing x with
  | zero => simp [slow]
  | succ n ih =>
    conv_lhs => rw [slow,ih]
    conv_rhs => rw [slow]
    rw [add_assoc,Nat.cast_succ,show x-(n+1:ℝ)*a=x-a-n*a by ring]

lemma slow_diff (n : ℕ) (e : 0 ≤ t) (h : t ≤ a) (l : x ≤ y) :
    0 ≤ slow a t n y - slow a t n x ∧ slow a t n y - slow a t n x ≤ y-x := by
  induction n generalizing x y with
  | zero => simp [slow,l]
  | succ n ih =>
    have p := e.trans h
    obtain ⟨u,v⟩ := ih (sub_le_sub_right l a)
    have g : ramp t x ≤ ramp t y := max_le_max le_rfl (min_le_min le_rfl l)
    rw [slow,slow]
    refine ⟨by linarith,?_⟩
    rcases le_total t x with z|z
    · rw [ramp_high e z,ramp_high e (z.trans l)]
      linarith
    rcases le_total y a with b|b
    · rw [slow_zero _ p (by linarith : x-a ≤ 0),slow_zero _ p (sub_nonpos.mpr b)]
      linarith [ramp_lip t l]
    have w := (ih (sub_nonneg.mpr b)).2
    rw [slow_zero _ p (le_refl 0)] at w
    have q : x ≤ ramp t x := le_max_of_le_right (le_min z le_rfl)
    rw [ramp_high e (h.trans b),slow_zero _ p (by linarith : x-a ≤ 0)]
    linarith

lemma slow_full (n : ℕ) (e : 0 ≤ t) (h : t ≤ a) (u : n*a+t ≤ x) :
    slow a t (n+1) x = (n+1:ℝ)*t := by
  induction n generalizing x with
  | zero =>
    simp at u
    simp [slow,ramp_high e u]
  | succ n ih =>
    rw [Nat.cast_succ] at u
    have z := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (e.trans h)
    rw [slow,ramp_high e (by linarith : t ≤ x),ih (by linarith),Nat.cast_succ]
    ring

lemma slow_step (n : ℕ) (e : 0 ≤ t) (h : t ≤ a) (u : x+a ≤ n*a+t) (l : 0 ≤ x) :
    slow a t (n+1) (x+a) = t + slow a t (n+1) x := by
  conv_lhs => rw [slow,ramp_high e (by linarith : t ≤ x+a),add_sub_cancel_right]
  conv_rhs => rw [slow_end,ramp_low t (by linarith : x-n*a ≤ 0),add_zero]

def curve (a t s v : ℝ) (n : ℕ) (x : ℝ) := v*x - (v-s)*slow a t (n+1) x

lemma curve_diff (n : ℕ) (e : 0 ≤ t) (h : t ≤ a) (u : s ≤ v) (l : x ≤ y) :
    s*(y-x) ≤ curve a t s v n y - curve a t s v n x ∧
    curve a t s v n y - curve a t s v n x ≤ v*(y-x) := by
  obtain ⟨p,q⟩ := slow_diff (n+1) e h l
  have g := mul_nonneg (sub_nonneg.mpr u) p
  have j := mul_le_mul_of_nonneg_left q (sub_nonneg.mpr u)
  unfold curve
  constructor <;> linarith

end
end Channel.Packing
