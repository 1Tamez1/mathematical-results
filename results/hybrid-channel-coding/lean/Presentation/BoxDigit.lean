import Presentation.BoxReal

/-! Binning a real report with no exceptional cases at the outer
boundary. A whole output neighborhood has a common permitted reading. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {m n k r d i M B : ℕ} {a L ε δ p : ℝ}

lemma sample_injective : Function.Injective (sample (n:=n) (r:=r)) := by
  intro x y e
  have t := sample_close (x:=x) (y:=y) (a:=0) (by rw [e]; exact Within.self _ le_rfl)
  rw [zero_mul,Nat.floor_zero] at t
  exact t.zero

def digitize (m : ℕ) {y : Vector k} (h : Cube y) : Point m k :=
  pack (fun i => ⟨⌊y i * m⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le
    (mul_le_of_le_one_left (by positivity) (h i).2))⟩)

lemma brackets (m : ℕ) {y : Vector k} (h : Cube y) (i : Fin k) :
    ((coord (digitize m h) i).val:ℝ) ≤ y i * m ∧
    y i * m < ((coord (digitize m h) i).val:ℝ) + 1 := by
  rw [digitize,coord_pack]
  exact ⟨Nat.floor_le (mul_nonneg (h i).1 (by positivity)),Nat.lt_floor_add_one _⟩

lemma digit_step {x y : Vector k} (h : Cube x) (t : Cube y)
    (b : Within a x y) (u : a * m ≤ 1) :
    Close 1 (digitize m h) (digitize m t) := by
  apply (close_iff _ _).mpr
  intro i
  have v := mul_le_mul_of_nonneg_right (b i).1 (by positivity : 0 ≤ (m:ℝ))
  have w := mul_le_mul_of_nonneg_right (b i).2 (by positivity : 0 ≤ (m:ℝ))
  constructor
  · apply Nat.le_of_lt_succ
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_succ,Nat.cast_succ]
    linarith [(brackets m h i).1,(brackets m t i).2]
  apply Nat.le_of_lt_succ
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_succ,Nat.cast_succ]
  linarith [(brackets m h i).2,(brackets m t i).1]

lemma digit_near {x y : Vector k} (h : Cube x) (t : Cube y)
    (b : Close d (digitize m h) (digitize m t)) (u : (d:ℝ)+1 ≤ δ * m)
    (e : 0 < m) : Within δ x y := by
  intro i
  have z := (close_iff _ _).mp b i
  have v : ((coord (digitize m h) i).val:ℝ) ≤
      ((coord (digitize m t) i).val:ℝ) + d := by exact_mod_cast z.1
  have w : ((coord (digitize m t) i).val:ℝ) ≤
      ((coord (digitize m h) i).val:ℝ) + d := by exact_mod_cast z.2
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ))
    linarith [(brackets m h i).2,(brackets m t i).1]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ))
  linarith [(brackets m h i).1,(brackets m t i).2]

end
end Presentation.Mesh
