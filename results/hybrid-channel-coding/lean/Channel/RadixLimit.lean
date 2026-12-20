import Channel.LiveCorrect

/-! Divide the two physical constraints by their positive coefficients.
The smaller floored quotient is the exact largest affordable base.
Zero signals that this stage must be skipped. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

def cap (n s k m S : ℕ) (l d : ℚ) : ℕ :=
  ⌊min (1 / (4*d*coeff k s*((n:ℚ)+2)))
    (l / (8*d*coeff k s*(k+m:ℕ)*n*(k*S:ℕ)))⌋₊

noncomputable section

def capReal (n s k m S : ℕ) (L δ : ℝ) : ℕ :=
  ⌊min (1 / (4*δ*coeff k s*((n:ℝ)+2)))
    (L / (8*δ*coeff k s*(k+m:ℕ)*n*(k*S:ℕ)))⌋₊

lemma cap_over (n s k m S : ℕ) (l d : ℚ) :
    capReal n s k m S l d = cap n s k m S l d := by
  rw [capReal,cap,← floor_over,Rat.cast_min]
  push_cast
  rfl

theorem cap_iff (z : 0 < n) (g : 0 < k) (t : 0 < S) (d : 0 < δ)
    (u : 1 ≤ L) (b : 0 < B) :
    Valid n B s k m S δ L ↔ B ≤ capReal n s k m S L δ := by
  have c := coeff_pos k s
  have v := zero_lt_one.trans_le u
  have w : 0 < 4*δ*coeff k s*((n:ℝ)+2) := by positivity
  have f : 0 < 8*δ*coeff k s*(k+m:ℕ)*n*(k*S:ℕ) := by positivity
  have a : amp k s B (4*δ)*((n:ℝ)+2) =
      B*(4*δ*coeff k s*((n:ℝ)+2)) := by
    rw [amp,Evaluation.width,Nat.cast_mul]
    ring
  have h : 2*amp k s B (4*δ)*(k+m:ℕ)*n*(k*S:ℕ) =
      B*(8*δ*coeff k s*(k+m:ℕ)*n*(k*S:ℕ)) := by
    rw [amp,Evaluation.width,Nat.cast_mul]
    ring
  rw [capReal,Nat.le_floor_iff (by positivity),le_min_iff,le_div_iff₀ w,le_div_iff₀ f,← a,← h]
  exact ⟨fun q => ⟨q.span,q.speed⟩,fun q => ⟨z,b,t,d,q.1,q.2⟩⟩

end

end Channel.Arithmetic
