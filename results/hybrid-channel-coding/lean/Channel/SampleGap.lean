import Channel.Grid

/-! Scale integer coordinate differences without losing equality. -/
namespace Channel.Sample
open Presentation.Mesh Finset
noncomputable section

variable {a b k n r z : ℕ} {s : ℝ}

def gap (x y : Fin k → ℕ) :=
  Finset.univ.sup (fun i => max (x i - y i) (y i - x i))

lemma gap_mono (x y : Fin k → ℕ) (u : 0 ≤ s) :
    (gap x y:ℝ) ≤ s ↔ ∀ i, (x i:ℝ) ≤ y i + s ∧ (y i:ℝ) ≤ x i + s := by
  have two (a b : ℕ) : ((a-b:ℕ):ℝ) ≤ s ↔ (a:ℝ) ≤ b+s := by
    rcases le_total b a with h|h
    · rw [Nat.cast_sub h]
      constructor <;> intro t <;> linarith
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact iff_of_true u ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_right u))
  rw [← Nat.le_floor_iff u, gap, Finset.sup_le_iff]
  simp only [mem_univ,forall_true_left,Nat.cast_max,max_le_iff,Nat.le_floor_iff u,two]

def fromNat (z : ℕ) (x : Fin k → ℕ) : Vec k := fun i => (x i:ℝ)/z

lemma gap_within (x y : Fin k → ℕ) (p : 0 < z) (u : 0 ≤ s) :
    Within s (fromNat z x) (fromNat z y) ↔ (gap x y : ℝ) ≤ s*z := by
  have h : 0 < (z:ℝ) := by exact_mod_cast p
  rw [gap_mono x y (by positivity)]
  simp only [Within,fromNat,div_le_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne']

lemma gap_dist (x y : Fin k → ℕ) (p : 0 < z) :
    dist (fromNat z x) (fromNat z y) = (gap x y:ℝ) / z := by
  have h : 0 < (z:ℝ) := by exact_mod_cast p
  have e (s : ℝ) (u : 0 ≤ s) :
      dist (fromNat z x) (fromNat z y) ≤ s ↔ (gap x y:ℝ)/z ≤ s := by
    rw [← within_dist u,gap_within x y p u,div_le_iff₀ h]
  exact ((e _ (by positivity)).mpr le_rfl).antisymm ((e _ dist_nonneg).mp le_rfl)

def digits (x : Point n r) := fun i => (coord x i).val

lemma sample_dist (x y : Point n r) :
    dist (sample x) (sample y) = (gap (digits x) (digits y):ℝ) / (n+1:ℕ) :=
  gap_dist _ _ (Nat.succ_pos _)

end
end Channel.Sample
