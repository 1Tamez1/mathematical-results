import Presentation.SlotLow

/-! When noise is at least the tolerance, the volume lower bound alone
pays for the uniform code. This also covers zero analog coordinates. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {p K W D R Y : ℝ}
variable {M : ℕ} {x η : ℝ}

def cellWeight (k m : ℕ) (ε δ : ℝ) := (3*ε)^(k+m) * (3/δ)^k

lemma projection_price (k m : ℕ) (u : 0 < ε) (t : ε ≤ 1) (g : ε ≤ δ) (b : n*ε ≤ 2) :
    (flatCount n k m δ:ℝ) * cellWeight k m ε δ ≤ 90^k * 9^m := by
  have d := u.trans_le g
  have l : (period n δ:ℝ) * (3*ε) * (3/δ) ≤ 90 := by
    rw [← mul_div_assoc,div_le_iff₀ d]
    have q := mul_le_mul_of_nonneg_right (period_upper n d.le) u.le
    linarith [mul_le_mul_of_nonneg_right b d.le]
  have z : ((n:ℝ)+1) * (3*ε) ≤ 9 := by linarith
  have p := mul_le_mul (pow_le_pow_left₀ (by positivity) l k)
    (pow_le_pow_left₀ (by positivity) z m) (by positivity) (by positivity)
  rw [flatCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_succ,cellWeight,pow_add]
  simp only [mul_pow] at p ⊢
  refine le_trans ?_ p
  exact le_of_eq (by ring)

lemma Fixed.high (b : Fixed k m D) (h : RangeOK L ε δ) (t : ε ≤ 1)
    (a : 0 ≤ p) (e : p ≤ 1/2) (z : 0 < n) (y : 1 ≤ n*ε) (q : n*ε ≤ 2)
    (u : ε ≤ δ) (v : 1 ≤ p + (3*ε)^(k+m) * (M * (3/δ)^k)) :
    Transfer k m M L ε δ p D := by
  apply b.projected z y h.positive h.slope a (by linarith)
  have f := h.tolerance
  have d := h.positive
  have g : 1 ≤ 2 * M * cellWeight k m ε δ := by unfold cellWeight; linarith
  have c := mul_le_mul_of_nonneg_left g
    (Nat.cast_nonneg (α:=ℝ) (flatCount n k m δ))
  have p' := mul_le_mul_of_nonneg_right (projection_price k m f t u q)
    (by positivity : 0 ≤ (2:ℝ)*M)
  linarith [mul_le_mul_of_nonneg_right b.large (Nat.cast_nonneg (α:=ℝ) M)]

end
end Presentation.Mesh
