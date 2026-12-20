import Channel.Algorithm
import Channel.Expansion

/-! A signed accumulator reconstructs an integer from approximate
fractional residues. Each step uses one new phase. All integer divisions
will be taken only after the final residue has been normalized. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j q Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

section

variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

def update (Q j : ℕ) (g : α) (z : ℤ) : ℤ :=
  z + (Q:ℤ)^j * ⌊(Q:α)*g - z / (Q:α)^j + 1/2⌋

def accumulate (Q : ℕ) (g : ℕ → α) : ℕ → ℤ
  | 0 => 0
  | j+1 => update Q j (g j) (accumulate Q g j)

def readWord (Q h : ℕ) (g : ℕ → α) : ℕ :=
  (accumulate Q g h % (Q:ℤ)^h).toNat

end

lemma rounded {v : ℤ} {s : ℝ} (t : |s - v| < 1/2) : ⌊s + 1/2⌋ = v := by
  obtain ⟨f,g⟩ := abs_lt.mp t
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

lemma one_digit (u : 0 < Q) {Z z B : ℤ} {e g : ℝ}
    (b : (Q:ℤ)^j ∣ Z-z)
    (a : (Z:ℝ) = (Q:ℝ)^(j+1)*B + (Q:ℝ)^(j+1)*e)
    (w : |(Q:ℝ)*(g-e)| < 1/2) :
    (Q:ℤ)^(j+1) ∣ Z - update Q j g z := by
  obtain ⟨v,hv⟩ := b
  have t : (Z:ℝ)-z = (Q:ℝ)^j*v := by exact_mod_cast hv
  have f : (Q:ℝ)*e-z/(Q:ℝ)^j = ((v-(Q:ℤ)*B:ℤ):ℝ) := by
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    field_simp
    rw [pow_succ] at a
    linarith
  have r : ⌊(Q:ℝ)*g-z/(Q:ℝ)^j+1/2⌋ = v-(Q:ℤ)*B := by
    apply rounded
    rw [← f,sub_sub_sub_cancel_right,← mul_sub]
    exact w
  refine ⟨B,?_⟩
  rw [update,r,← sub_sub,hv,pow_succ]
  ring

end Channel.Unroll
