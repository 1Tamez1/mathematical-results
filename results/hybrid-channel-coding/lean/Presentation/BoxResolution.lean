import Presentation.BoxAnalog

/-! An explicit worst-case grid. Its size depends only on dimension,
sensitivity, distortion and noise. The prior can be fixed before the code. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {m n k r d i M B : ℕ} {a L ε δ p : ℝ}

def bins (k : ℕ) (δ : ℝ) := ⌈(((k+k:ℕ):ℝ)+1) / δ⌉₊
def meshN (k : ℕ) (L ε δ : ℝ) := ⌊max (1 / ε) (L * bins k δ)⌋₊
def extent (k : ℕ) (δ : ℝ) := (2*(k:ℝ)+3) / δ

structure RangeOK (L ε δ : ℝ) : Prop where
  slope : 1 ≤ L
  tolerance : 0 < ε
  positive : 0 < δ
  noise : δ ≤ 1

variable (h : RangeOK L ε δ)

include h

lemma RangeOK.scales (k : ℕ) :
    Sampling k (bins k δ) (meshN k L ε δ) L δ := by
  have t := h.positive
  have y : ((k+k:ℕ):ℝ)+1 ≤ δ * bins k δ :=
    (div_le_iff₀' t).mp (Nat.le_ceil _)
  refine ⟨?_,t.le,y,?_⟩
  · by_contra! p
    rw [show bins k δ = 0 by omega,Nat.cast_zero,mul_zero] at y
    have := Nat.cast_nonneg (α:=ℝ) (k+k)
    linarith
  rw [meshN,Nat.cast_succ]
  exact (le_max_right _ _).trans (Nat.lt_floor_add_one _).le

lemma RangeOK.extent (k : ℕ) :
    (bins k δ:ℝ)+1 ≤ Mesh.extent k δ := by
  have t := h.positive
  have y := Nat.ceil_lt_add_one
    (by positivity : 0 ≤ (((k+k:ℕ):ℝ)+1) / δ)
  rw [Mesh.extent,bins]
  have s := (div_mul_cancel₀ (((k+k:ℕ):ℝ)+1) t.ne')
  rw [Nat.cast_add] at y s ⊢
  rw [le_div_iff₀ t]
  nlinarith [h.noise,mul_lt_mul_of_pos_right y t]

lemma RangeOK.resolution (k : ℕ) :
    1 ≤ ε * (meshN k L ε δ+1:ℕ) := by
  rw [← div_le_iff₀' h.tolerance,meshN,Nat.cast_succ]
  exact (le_max_left _ _).trans (Nat.lt_floor_add_one _).le

lemma RangeOK.samples (k : ℕ) (g : δ ≤ ε) :
    ((meshN k L ε δ+1:ℕ):ℝ) ≤ L * Mesh.extent k δ := by
  have v := h.scales k
  have l := h.slope
  have z : 1 / ε ≤ L * bins k δ := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) l)
    rw [div_le_iff₀' h.tolerance]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg (k+k))).trans
      (v.fine.trans (mul_le_mul_of_nonneg_right g (by positivity)))
  rw [meshN,max_eq_right z,Nat.cast_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.extent k) (by linarith))
  have p := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ L)
    (Nat.cast_nonneg (bins k δ)))
  linarith

omit h

lemma width_control (y : 1 ≤ ε * (n+1:ℕ)) (u : 0 < ε) :
    width n (radius ε n) ≤ 5 * ε := by
  rw [width,radius,div_le_iff₀ (by positivity),Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  linarith [Nat.floor_le (by positivity : 0 ≤ (ε+ε) * (n+1:ℕ))]

end
end Presentation.Mesh
