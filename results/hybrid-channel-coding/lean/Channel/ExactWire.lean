import Channel.RightInverse

/-! Simultaneous amplitude and speed constraints with no hidden
constant. The strict packing condition supplies a positive first slope.
The second inequality allows equality at full speed. -/
namespace Channel.Packing
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {n r : ℕ} {a b L ε δ t s v : ℝ}

def make (n : ℕ) (u : 0 < t) (h : t ≤ a) (e : n*a+t = 1)
    (l : 0 < s) (g : s ≤ v) (w : v ≤ L)
    (q : s*t = 1-n*b) (z : v*(a-t) = b-s*t) : Wire L a b where
  send := curve a t s v n
  zero := by rw [curve,slow_zero _ (u.le.trans h) le_rfl]; ring
  one := by
    rw [curve,slow_full _ u.le h e.le]
    linarith [congrArg (fun x : ℝ => v*x) e,
      congrArg (fun x : ℝ => (n:ℝ)*x) q,congrArg (fun x : ℝ => (n:ℝ)*x) z]
  order := by
    intro x y xy
    exact sub_pos.mp (lt_of_lt_of_le (mul_pos l (sub_pos.mpr xy))
      (curve_diff n u.le h g xy.le).1)
  speed := fun _ _ f => (curve_diff n u.le h g f).2.trans
    (mul_le_mul_of_nonneg_right w (sub_nonneg.mpr f))
  step := by
    intro x p j
    rw [curve,curve,slow_step n u.le h (by linarith) p]
    linarith

lemma build (n : ℕ) (a b L : ℝ) (p : n*a < 1) (u : 1 ≤ (n+1:ℝ)*a)
    (h : a < b) (g : (n:ℝ)*b < 1)
    (w : (n+1:ℝ)*b ≤ 1 + L*((n+1:ℝ)*a-1)) :
    Nonempty (Wire L a b) := by
  let t := 1-n*a
  let s := (1-n*b)/t
  let v := ((n+1:ℝ)*b - 1)/(a-t)
  have f : 0 < t := sub_pos.mpr p
  have j : 0 < (n+1:ℝ)*b-1 := sub_pos.mpr (u.trans_lt (mul_lt_mul_of_pos_left h (by positivity)))
  have d : 0 < a-t := by
    unfold t
    by_contra! e
    have r : ((n+1:ℝ)*a-1) = 0 := by linarith
    rw [r,mul_zero,add_zero] at w
    linarith
  have z : 0 < s := div_pos (sub_pos.mpr g) f
  have l : s ≤ 1 := by
    apply (div_le_iff₀ f).mpr
    unfold t
    linarith [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α:=ℝ) n)]
  have l' : 1 ≤ v := by
    apply (le_div_iff₀ d).mpr
    unfold t
    linarith [mul_lt_mul_of_pos_left h (by positivity : 0 < (n+1:ℝ))]
  have y : v ≤ L := by
    apply (div_le_iff₀ d).mpr
    unfold t
    linarith
  have a₁ : s*t = 1-n*b := div_mul_cancel₀ _ f.ne'
  exact ⟨make n f (sub_nonneg.mp d.le) (by unfold t; ring) z (l.trans l') y a₁
    (by rw [a₁,show v*(a-t) = (n+1:ℝ)*b-1 from div_mul_cancel₀ _ d.ne']; ring)⟩

def Allows (L ε δ : ℝ) :=
  let q := perAxis ε
  ((q:ℝ)-1)*(2*δ) < 1 ∧ (q:ℝ)*(2*δ) ≤ 1+L*((q:ℝ)*(2*ε)-1)

theorem no_tag (r : ℕ) (l : 1 ≤ L) (t : 0 < ε) (v : ε ≤ 1) (g : Allows L ε δ) :
    AllPoints r r L ε δ 1 := by
  rcases le_or_gt δ ε with e|q
  · have a := Mall_attained r r δ l t v
    rwa [(identity_exact le_rfl l e (le_refl 0)).1] at a
  obtain ⟨n,f,p,b⟩ := Digital.tune t
  unfold Allows perAxis at g
  dsimp only at g
  rw [← f,Nat.cast_succ,add_sub_cancel_right] at g
  rw [Nat.cast_succ] at b
  obtain ⟨F⟩ := build n _ _ _ p b (by linarith : 2*ε < 2*δ) g.1 g.2
  exact Wire.device r F t.le

end
end Channel.Packing
