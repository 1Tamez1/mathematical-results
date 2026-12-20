import Channel.LiftSignal

/-! A received coordinate can be negative. Use its signed floor in
units of the noise radius before undoing the indicated triangular branch.
The strict margin 2δ includes both endpoints of the closed noise ball. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j q Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

section

variable {α : Type} [Field α]

def inverse (δ : α) (c : Fin 2) (z : ℤ) := if c = 0 then z*δ else 1-z*δ

def visible (h : ℕ) (δ : α) (c : Fin (r+h) → Fin 2) (z : Fin (r+h) → ℤ) (i : Fin r) :=
  inverse δ (c (i.castAdd h)) (z (i.castAdd h))

def discrepancy (r h b Q : ℕ) (δ : α) (c : Fin (r+h) → Fin 2) (z : Fin (r+h) → ℤ)
    (j : ℕ) : α :=
  if g : j < h then
    let l := Fin.natAdd r (⟨j,g⟩ : Fin h)
    inverse δ (c l) (z l) - row b (Q^(j+1)) (visible h δ c z)
  else 0

end

lemma inverse_error {t s : ℝ} {z : ℤ} (d : 0 < δ)
    (a : (z:ℝ)*δ ≤ s ∧ s < z*δ+δ) (c : wave t ≤ s+δ ∧ s ≤ wave t+δ) :
    |inverse δ (side t) z - Int.fract t| < 2*δ := by
  obtain ⟨l,u⟩ := a
  obtain ⟨m,n⟩ := c
  rw [inverse,side]
  unfold wave at m n
  by_cases f : Int.fract t ≤ 1 - Int.fract t
  · rw [if_pos f,if_pos rfl]
    rw [min_eq_left f] at m n
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  rw [if_neg f,if_neg (by decide : (1:Fin 2) ≠ 0)]
  rw [min_eq_right (not_le.mp f).le] at m n
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma all_errors (d : 0 < δ) (w : Within δ (Fold.signal h b Q a x) y) (i : Fin (r+h)) :
    |inverse δ (Fold.bits h b Q a x i) (reading δ y i) - Int.fract (phase h b Q a x i)| < 2*δ :=
  inverse_error d (reading_range d y i) (w i)

lemma visible_error (d : 0 < δ) (w : Within δ (Fold.signal h b Q a x) y) (i : Fin r) :
    |visible h δ (Fold.bits h b Q a x) (reading δ y) i - parts (scale a x) i| < 2*δ := by
  simpa only [phase,Fin.addCases_left,visible,parts] using all_errors d w (i.castAdd h)

lemma row_error (d : 0 < δ) (o : 0 < Q) (w : Within δ (Fold.signal h b Q a x) y)
    (t : j < h) :
    |discrepancy r h b Q δ (Fold.bits h b Q a x) (reading δ y) j -
     errorPart b (Q^(j+1)) (scale a x)| ≤ (r+1:ℝ)*(2*δ) := by
  have v := all_errors d w (Fin.natAdd r (⟨j,t⟩ : Fin h))
  simp only [phase,Fin.addCases_right] at v
  have f := mix_diff b (pow_pos o (j+1)) (by positivity : 0 ≤ 2*δ)
    (fun i => (visible_error d w i).le)
  obtain ⟨c,g⟩ := abs_lt.mp v
  obtain ⟨l,s⟩ := abs_le.mp f
  simp only [discrepancy,dif_pos t,real_row,errorPart]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Channel.Unroll
