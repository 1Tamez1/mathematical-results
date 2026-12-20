import Channel.RationalTiming

/-! The finite sum, the rounding operation and the direct decoder over
the rationals agree exactly with their real counterparts at rational inputs. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S : ℕ} {d e : ℚ} {L : ℝ} {x : Fin (k+m) → ℚ}

def mix (v : ℚ) : Bool → ℚ
  | true => v
  | false => 1-v

def ratio (n T I : ℕ) (x : ℚ) := max 0 (min 1 (position n T x-I))

lemma mix_over (v : ℚ) (u : Bool) : (mix v u:ℝ) = Blend.prob v u := by
  cases u <;> simp [mix,Blend.prob]

lemma ratio_over (n T I : ℕ) (x : ℚ) : (ratio n T I x:ℝ) = Blend.theta n T I x := by
  rw [ratio,Rat.cast_max,Rat.cast_min,Rat.cast_sub,position_over,
    Rat.cast_zero,Rat.cast_one,Rat.cast_natCast,Blend.theta,Blend.rise]

def weight (n : ℕ) (h : Bank S r) (l : Fin k) (x : Fin r → ℚ) (z : Blend.Bits (Fin r)) :=
  ∏ i : Fin r, mix (ratio n (k*S) (assign (h i) l) (x i)) (z i)

lemma weight_over (n : ℕ) (h : Bank S r) (l : Fin k) (x : Fin r → ℚ) (z : Blend.Bits (Fin r)) :
    (weight n h l x z:ℝ) = Blend.mass (Blend.weights n h l (over x)) z := by
  rw [weight,Rat.cast_prod,Blend.mass]
  apply prod_congr rfl
  intro i _
  rw [mix_over,ratio_over]
  rfl

def emit (n B s : ℕ) (d : ℚ) (h : Bank S (k+m)) (x : Fin (k+m) → ℚ) (l : Fin k) :=
  ∑ z : Blend.Bits (Fin (k+m)), weight n h l x z *
    (4*d*word n B s l (Blend.move (fun i => cell n (x i)) z))

theorem emit_over (n B s : ℕ) (d : ℚ) (h : Bank S (k+m)) (x : Fin (k+m) → ℚ) :
    over (emit (k:=k) (m:=m) n B s d h x) = signal n B s (4*(d:ℝ)) h (over x) := by
  funext l
  change (emit n B s d h x l:ℝ) = _
  rw [emit,Rat.cast_sum,signal,Blend.interpolate,Blend.blend]
  refine sum_congr ?_ ?_
  · ext z
    simp only [mem_univ]
  intro i _
  have f : coarse n (over x) = fun j => cell n (x j) := by
    funext j
    exact cell_over _ _
  rw [Rat.cast_mul,weight_over,Evaluation.level,f]
  push_cast
  rfl

def observe (d : ℚ) (y : Fin k → ℚ) : Fin k → ℤ := fun l => ⌊y l / d⌋

lemma observe_over (d : ℚ) (y : Fin k → ℚ) : reading (d:ℝ) (over y) = observe d y := by
  funext l
  rw [reading,observe,← Rat.floor_cast (α:=ℝ),Rat.cast_div]
  rfl

def out (d : ℚ) (w : Data n B s k m) (y : Fin k → ℚ) (i : Fin (k+m)) :=
  (direct w (observe d y) i:ℚ) / n

lemma out_over (d : ℚ) (w : Data n B s k m) (y : Fin k → ℚ) :
    over (out d w y) =
      entry n B s k m (Fintype.equivFinOfCardEq (data_card n B s k m) w)
        (reading (d:ℝ) (over y)) := by
  funext i
  simp only [over,out,entry,Equiv.symm_apply_apply,observe_over,Rat.cast_div,Rat.cast_natCast]

end Channel.Arithmetic
