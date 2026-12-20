import Channel.Power

/-! General transition thresholds for a varying sensitivity L=N^ℓ.
The stage exponent is the larger of an affine floor and its
speed-limited exponent. The all-points tail is stage k+1. -/
namespace Channel.Phases
open Presentation.Mesh MeasureTheory Finset
noncomputable section

variable {i j k m : ℕ} {u ℓ β N : ℝ}

def base (k m : ℕ) (u : ℝ) (j : ℕ) :=
  (m:ℝ) - ((k:ℝ)+1-j)*u

def value (k m : ℕ) (u ℓ β : ℝ) (j : ℕ) :=
  max (base k m u j) (exponent k m (u+ℓ) β j)

def release (k : ℕ) (u ℓ : ℝ) (j : ℕ) :=
  (j:ℝ)*(ℓ+u/((k:ℝ)+1-j))

def crossing (k : ℕ) (u ℓ : ℝ) (j : ℕ) :=
  (j:ℝ)*(j+1:ℝ)*(u+ℓ)/((k:ℝ)+1)

def threshold (k : ℕ) (u ℓ : ℝ) (j : ℕ) :=
  max (release k u ℓ j) (crossing k u ℓ j)

lemma room (h : j ≤ k) : 0 < (k:ℝ)+1-j := by
  linarith [show (j:ℝ) ≤ k by exact_mod_cast h]

lemma base_step (k m j : ℕ) (u : ℝ) :
    base k m u (j+1) = base k m u j + u := by
  simp only [base,Nat.cast_succ]
  ring

lemma release_identity (m : ℕ) (β u ℓ : ℝ) (a : 0 < j) (b : j ≤ k) :
    (exponent k m (u+ℓ) β j - base k m u (j+1)) * (j:ℝ) =
      (β - release k u ℓ j)*((k:ℝ)+1-j) := by
  have t : 0 < (j:ℝ) := by exact_mod_cast a
  have f := room b
  rw [exponent,base,release,Nat.cast_succ]
  field_simp
  ring

lemma crossing_identity (k m : ℕ) (β u ℓ : ℝ) (a : 0 < j) :
    (exponent k m (u+ℓ) β j - exponent k m (u+ℓ) β (j+1)) * ((j:ℝ)*(j+1:ℝ)) =
      (β - crossing k u ℓ j)*((k:ℝ)+1) := by
  have h := exponent_difference m k (u+ℓ) β a (Nat.succ_pos j)
  rw [Nat.cast_succ] at h
  rw [h,crossing,sub_mul β,div_mul_cancel₀ _ (by positivity)]
  ring

lemma compare {x y a b s t : ℝ} (pa : 0 < a) (pb : 0 < b)
    (h : (x-y)*a = (s-t)*b) : (x ≤ y ↔ s ≤ t) ∧ (y ≤ x ↔ t ≤ s) := by
  constructor <;> constructor <;> intro g
  · apply (mul_le_mul_iff_left₀ pb).mp
    linarith [mul_le_mul_of_nonneg_right g pa.le]
  · apply (mul_le_mul_iff_left₀ pa).mp
    linarith [mul_le_mul_of_nonneg_right g pb.le]
  · apply (mul_le_mul_iff_left₀ pb).mp
    linarith [mul_le_mul_of_nonneg_right g pa.le]
  apply (mul_le_mul_iff_left₀ pa).mp
  linarith [mul_le_mul_of_nonneg_right g pb.le]

lemma first (m : ℕ) (β u ℓ : ℝ) (a : 0 < j) (b : j ≤ k) :
    (exponent k m (u+ℓ) β j ≤ base k m u (j+1) ↔ β ≤ release k u ℓ j) ∧
    (base k m u (j+1) ≤ exponent k m (u+ℓ) β j ↔ release k u ℓ j ≤ β) :=
  compare (by positivity) (room b) (release_identity m β u ℓ a b)

lemma second (k m : ℕ) (β u ℓ : ℝ) (a : 0 < j) :
    (exponent k m (u+ℓ) β j ≤ exponent k m (u+ℓ) β (j+1) ↔ β ≤ crossing k u ℓ j) ∧
    (exponent k m (u+ℓ) β (j+1) ≤ exponent k m (u+ℓ) β j ↔ crossing k u ℓ j ≤ β) :=
  compare (by positivity) (by positivity) (crossing_identity k m β u ℓ a)

lemma up_iff (m : ℕ) (v : 0 ≤ u) (a : 0 < j) (b : j ≤ k) :
    value k m u ℓ β j ≤ value k m u ℓ β (j+1) ↔ β ≤ threshold k u ℓ j := by
  have h : base k m u j ≤ base k m u (j+1) := by rw [base_step]; linarith
  rw [value,value,max_le_iff,and_iff_right (h.trans (le_max_left _ _)),
    le_max_iff,(first m β u ℓ a b).1,(second k m β u ℓ a).1,threshold,le_max_iff]

lemma down (m : ℕ) (a : 0 < j) (b : j ≤ k) (t : threshold k u ℓ j ≤ β) :
    value k m u ℓ β (j+1) ≤ value k m u ℓ β j := by
  rw [threshold,max_le_iff] at t
  exact (max_le ((first m β u ℓ a b).2.mpr t.1)
    ((second k m β u ℓ a).2.mpr t.2)).trans (le_max_right _ _)

lemma down_iff (m : ℕ) (v : 0 < u) (a : 0 < j) (b : j ≤ k) :
    value k m u ℓ β (j+1) ≤ value k m u ℓ β j ↔ threshold k u ℓ j ≤ β := by
  refine ⟨?_,down m a b⟩
  intro t
  have h : base k m u j < value k m u ℓ β (j+1) := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [base_step]
    linarith
  have q := (le_max_iff.mp t).resolve_left h.not_ge
  rw [value,max_le_iff] at q
  exact max_le ((first m β u ℓ a b).2.mp q.1) ((second k m β u ℓ a).2.mp q.2)

lemma adjacent_tie (m : ℕ) (v : 0 ≤ u) (ℓ : ℝ) (a : 0 < j) (b : j ≤ k) :
    let β := threshold k u ℓ j
    value k m u ℓ β j = value k m u ℓ β (j+1) :=
  le_antisymm ((up_iff m v a b).mpr le_rfl) (down m a b le_rfl)

end
end Channel.Phases
