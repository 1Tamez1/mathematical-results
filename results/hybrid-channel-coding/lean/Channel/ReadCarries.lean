import Channel.ReadHead

/-! The shift correction is a signed sum of known changes to the low
digits. It requires the final carry when the low word overflows. -/
namespace Channel.Evaluation
open Presentation.Mesh Finset

variable {n B s k m S : ℕ} {u : Input n k m} {z : Fin k → ℤ} {V : Finset (Fin k)}

def bitAt (c : Fin s → Bool) (i : ℕ) :=
  if v : 0 < i ∧ i ≤ s then Blend.bit (c ⟨i-1, by omega⟩) else 0

lemma bitAt_eq (B t d i : ℕ) (g : i ≤ s) :
    bitAt (carries B s t d) i = Blend.bit (carry B t d i) := by
  cases i with
  | zero => simp [bitAt,carry,Nat.mod_one,Blend.bit]
  | succ i => rw [bitAt,dif_pos ⟨by omega,g⟩]; rfl

def deltaDigit (B d : ℕ) (c : Fin s → Bool) (i : ℕ) : ℤ :=
  (digit B d i:ℤ) + bitAt c i - (B:ℤ) * bitAt c (i+1)

def deltaValue (B d : ℕ) (c : Fin s → Bool) (X : ℕ) : ℤ :=
  ∑ i ∈ range s, deltaDigit B d c i * (X:ℤ)^i

lemma deltaDigit_eq (b : 0 < B) (t d i : ℕ) (h : i < s) :
    (digit B (t+d) i:ℤ) = digit B t i + deltaDigit B d (carries B s t d) i := by
  rw [deltaDigit,bitAt_eq B t d i h.le,bitAt_eq B t d (i+1) h]
  have e := congrArg (Nat.cast (R:=ℤ)) (digit_change b t d i)
  push_cast at e
  linarith

lemma deltaValue_eq (b : 0 < B) (s t d X : ℕ) :
    (sample B s (t+d) X:ℤ) - deltaValue B d (carries B s t d) X = sample B s t X := by
  rw [sub_eq_iff_eq_add,sample,sample,deltaValue]
  push_cast
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i h
  rw [← add_mul,deltaDigit_eq b t d i (mem_range.mp h)]

def offset (w : Data n B s k m) (l : Fin k) : ℕ :=
  tailNumber n k (fun i => (w.1.2.2.1 l i).val)

def recoverValue (w : Data n B s k m) (z : Fin k → ℤ) (l : Fin k) : ℚ :=
  ((lowSymbol B s z l:ℤ) - deltaValue B (offset w l) (w.2 l) (l.val+1):ℤ)

lemma recoverValue_eq (b : 0 < B) (a : Fits B s z u) (l : Fin k) (p : l ∉ u.2.2) :
    recoverValue (data B s u) z l = (sample B s (tail u) (l.val+1):ℚ) := by
  rw [recoverValue,lowSymbol_eq b a l p]
  change ((↑(sample B s (tail u + shiftedTail u l) (l.val+1)) -
    deltaValue B (shiftedTail u l) (carries B s (tail u) (shiftedTail u l)) (l.val+1):ℤ):ℚ) = _
  rw [deltaValue_eq b,Int.cast_natCast]

end Channel.Evaluation
