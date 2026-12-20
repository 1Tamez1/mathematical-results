import Channel.LiftInverse

/-! Recover the coarse bins with their digital residues. An upper
estimate uses the known period and the signed fractional reading. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

section

variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

def ceilingPoint (r h b Q : ℕ) (a δ : α) (c : Fin (r+h) → Fin 2) (z : Fin (r+h) → ℤ)
    (i : Fin r) : α :=
  (restore r h b Q δ c z i + visible h δ c z i + 2*δ) / a

def readBins (n r h b Q u : ℕ) (a δ : α) (c : Fin (r+h) → Fin 2)
    (t : Fin r → Fin (u+2)) (z : Fin (r+h) → ℤ) (i : Fin r) :=
  liftResidue (u+2) ⌊n*ceilingPoint r h b Q a δ c z i⌋₊ (t i).val

end

def residues (u : ℕ) (q : Fin r → ℕ) (i : Fin r) : Fin (u+2) := quant (u+1) (q i)

variable (q : Setup r h b Q a L δ)
include q

lemma Setup.ceiling (v : Cube x) (w : Within δ (Fold.signal h b Q a x) y) (i : Fin r) :
    let t := ceilingPoint r h b Q a δ (Fold.bits h b Q a x) (reading δ y) i
    x i ≤ t ∧ t < x i + 4*(δ/a) := by
  dsimp only [ceilingPoint]
  rw [q.restore v w]
  have z := digit_part (scale a x i) (mul_nonneg q.positive.le (v i).1)
  have f : (digits (scale a x) i:ℝ) = a*x i - parts (scale a x) i := z
  obtain ⟨l,u⟩ := abs_lt.mp (visible_error q.noise w i)
  rw [le_div_iff₀ q.positive,div_lt_iff₀ q.positive,add_mul,mul_assoc 4,
    div_mul_cancel₀ _ q.positive.ne']
  constructor <;> linarith

theorem Setup.read (n : ℕ) (v : Cube x) (w : Within δ (Fold.signal h b Q a x) y) :
    readBins n r h b Q (cycles n (δ/a)) a δ (Fold.bits h b Q a x)
      (residues (cycles n (δ/a)) (coarse n x)) (reading δ y) = coarse n x := by
  funext i
  obtain ⟨l,u⟩ := q.ceiling v w i
  rw [readBins]
  exact liftResidue_eq (Nat.floor_mono (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)))
    (bin_difference n ((v i).1.trans l) u)

end Channel.Unroll
