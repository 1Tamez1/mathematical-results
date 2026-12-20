import Channel.PredictBase

/-! Recover each of the first k bins from a coarse real reading and
its transmitted residue. The same operation works on erased channels. -/
namespace Channel.Evaluation
open Presentation.Mesh Finset

variable {n B s k m S : ℕ} {u : Input n k m} {z : Fin k → ℤ} {V : Finset (Fin k)}

def undo (y c : ℕ) := y - ((y + 9 - c) % 9)

lemma undo_eq {q y : ℕ} (a : q ≤ y) (e : y ≤ q+2) :
    undo y (q%9) = q := by
  unfold undo
  omega

def headBin (w : Data n B s k m) (z : Fin k → ℤ) (l : Fin k) : ℕ :=
  undo ((z l + 2).toNat / (4 * width k s B)) (w.1.2.1 l).val

lemma headBin_eq (b : 0 < B) (a : Fits B s z u) (l : Fin k) :
    headBin (data B s u) z l = q u (l.castAdd m) := by
  let c := q u (l.castAdd m)
  have f : 0 < width k s B := width_pos k s b
  have g : (0:ℤ) < width k s B := by exact_mod_cast f
  have t : 0 < 4 * width k s B := by positivity
  have h : (0:ℤ) ≤ z l + 2 := le_trans (by positivity) (a l).1
  apply undo_eq
  · rw [Nat.le_div_iff_mul_le t,mul_comm]
    have w := (a l).1
    rw [← Int.toNat_of_nonneg h] at w
    exact_mod_cast w
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul t,mul_comm]
  have w : z l + 2 < 4 * (width k s B:ℤ) * ((c:ℤ)+2+1) := by
    unfold c
    linarith [(a l).2.1]
  rw [← Int.toNat_of_nonneg h] at w
  exact_mod_cast w

def lowSymbol (B s : ℕ) (z : Fin k → ℤ) (l : Fin k) : ℕ :=
  ((z l + 2).toNat / 4) % width k s B

lemma lowSymbol_eq (b : 0 < B) (a : Fits B s z u) (l : Fin k) (p : l ∉ u.2.2) :
    lowSymbol B s z l = sample B s (tail u + shiftedTail u l) (l.val+1) := by
  obtain ⟨e,g⟩ := (a l).2.2 p
  have t : (z l + 2).toNat / 4 = word n B s l (q u + jump u l) := by omega
  rw [lowSymbol,t,word,Nat.mul_add_mod,Nat.mod_eq_of_lt (small s l _ b),tail_add]
  rfl

end Channel.Evaluation
