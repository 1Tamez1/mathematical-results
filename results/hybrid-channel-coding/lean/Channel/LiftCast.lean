import Channel.LiftBins

/-! All operations of the inverse commute with rational inclusion.
This includes the signed divisions and floor rounding of the update. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

lemma inverse_over (d : ℚ) (m : Fin 2) (t : ℤ) :
    ((inverse d m t:ℚ):ℝ) = inverse (d:ℝ) m t := by
  by_cases f : m = 0 <;> simp [inverse,f]

lemma visible_over (d : ℚ) (c : Fin (r+h) → Fin 2) (z : Fin (r+h) → ℤ) :
    over (visible h d c z) = visible h (d:ℝ) c z :=
  funext fun _ => inverse_over _ _ _

lemma discrepancy_over (b Q : ℕ) (d : ℚ) (c : Fin (r+h) → Fin 2) (z : Fin (r+h) → ℤ) (i : ℕ) :
    ((discrepancy r h b Q d c z i:ℚ):ℝ) = discrepancy r h b Q (d:ℝ) c z i := by
  by_cases t : i < h
  · simp only [discrepancy,dif_pos t,Rat.cast_sub,inverse_over,row_over,visible_over]
  simp only [discrepancy,dif_neg t,Rat.cast_zero]

lemma restore_over (b Q : ℕ) (d : ℚ) (c : Fin (r+h) → Fin 2) (z : Fin (r+h) → ℤ) :
    restore r h b Q (d:ℝ) c z = restore r h b Q d c z := by
  funext i
  rw [restore,restore,readWord_over (discrepancy_over b Q d c z)]

lemma ceiling_over (b Q : ℕ) (l d : ℚ) (c : Fin (r+h) → Fin 2)
    (z : Fin (r+h) → ℤ) (i : Fin r) :
    ((ceilingPoint r h b Q l d c z i:ℚ):ℝ) = ceilingPoint r h b Q (l:ℝ) (d:ℝ) c z i := by
  have v := congrFun (visible_over d c z) i
  unfold over at v
  simp only [ceilingPoint,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,
    Rat.cast_ofNat,v,restore_over]

lemma read_over (n b Q u : ℕ) (l d : ℚ) (c : Fin (r+h) → Fin 2)
    (t : Fin r → Fin (u+2)) (z : Fin (r+h) → ℤ) :
    readBins n r h b Q u (l:ℝ) (d:ℝ) c t z = readBins n r h b Q u l d c t z := by
  funext i
  rw [readBins,readBins,← floor_over,Rat.cast_mul,Rat.cast_natCast,ceiling_over]

end Channel.Unroll
