import Channel.LiftFractions

/-! The integer and then all periods are recovered from the public
phase bits and the rounded readings. When Q is one, capacity forces
all digits to vanish, so no small-noise assumption is needed. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

structure Setup (r h b Q : ℕ) (a L δ : ℝ) : Prop where
  positive : 0 < a
  order : 0 < Q
  noise : 0 < δ
  width : ⌊a⌋₊ ≤ b
  capacity : (b+1)^r ≤ Q^h
  gap : Q = 1 ∨ (Q:ℝ) * ((r+1:ℝ)*(4*δ)) < 1
  speed : (r+1:ℝ)*a ≤ L

section

variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

def restore (r h b Q : ℕ) (δ : α) (c : Fin (r+h) → Fin 2) (z : Fin (r+h) → ℤ)
    (i : Fin r) : ℕ :=
  Evaluation.digit (b+1) (readWord Q h (discrepancy r h b Q δ c z)) i.val

end

variable (q : Setup r h b Q a L δ)
include q

lemma Setup.lip {v t : Vec r} {s : ℝ} (f : 0 ≤ s) (g : Within s v t) :
    Within (L*s) (Fold.signal h b Q a v) (Fold.signal h b Q a t) := by
  have p := q.order
  have z : 0 < 8 * (r+1:ℝ) * Q := by positivity
  have b' : Fold.Plan r h b Q a L (1 / (8*(r+1:ℝ)*Q)) :=
    ⟨q.positive,q.order,by positivity,q.width,q.capacity,by field_simp; norm_num,q.speed⟩
  exact b'.signal_lip f g

lemma Setup.bound (v : Cube x) (i : Fin r) : digits (scale a x) i ≤ b :=
  (Nat.floor_mono (mul_le_of_le_one_right q.positive.le (v i).2)).trans q.width

theorem Setup.word (v : Cube x) (w : Within δ (Fold.signal h b Q a x) y) :
    readWord Q h (discrepancy r h b Q δ (Fold.bits h b Q a x) (reading δ y)) =
      periods b (scale a x) := by
  refine readWord_eq q.order ((radix_bound (q.bound v)).trans_le q.capacity) ?_
  rcases q.gap with e|e
  · exact Or.inl e
  right
  intro j t
  refine ⟨adjust b (Q^(j+1)) (scale a x),errorPart b (Q^(j+1)) (scale a x),?_,?_⟩
  · have f := split_periods b (pow_pos q.order (j+1))
      (x:=scale a x) (fun i => mul_nonneg q.positive.le (v i).1)
    rw [Nat.cast_pow] at f
    exact f
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) Q)]
  exact (mul_le_mul_of_nonneg_left (row_error q.noise q.order w t)
    (Nat.cast_nonneg _)).trans_lt (by linarith)

theorem Setup.restore (v : Cube x) (w : Within δ (Fold.signal h b Q a x) y) :
    Unroll.restore r h b Q δ (Fold.bits h b Q a x) (reading δ y) = digits (scale a x) := by
  funext i
  rw [Unroll.restore,q.word v w]
  exact Evaluation.radix_digit (q.bound v) i

end Channel.Unroll
