import Channel.LiftDigit

/-! Normalize the signed accumulator once at the end. Modulus one
requires no accurate measurements since only the integer zero fits. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j q Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

def Accurate (Q h Z : ℕ) (g : ℕ → ℝ) :=
  ∀ j < h, ∃ (B : ℤ) (e : ℝ),
    (Z:ℝ) = (Q:ℝ)^(j+1)*B + (Q:ℝ)^(j+1)*e ∧ |(Q:ℝ)*(g j-e)| < 1/2

lemma accumulate_dvd {Z : ℕ} {g : ℕ → ℝ} (u : 0 < Q) (t : Accurate Q h Z g)
    (j : ℕ) (a : j ≤ h) :
    (Q:ℤ)^j ∣ (Z:ℤ)-accumulate Q g j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨B,e,c,f⟩ := t j a
    exact one_digit u (ih (by omega)) c f

theorem readWord_eq {Z : ℕ} {g : ℕ → ℝ} (u : 0 < Q) (z : Z < Q^h)
    (t : Q = 1 ∨ Accurate Q h Z g) : readWord Q h g = Z := by
  have a : (Q:ℤ)^h ∣ (Z:ℤ)-accumulate Q g h := by
    rcases t with rfl|t
    · simp
    exact accumulate_dvd u t h le_rfl
  have b : accumulate Q g h ≡ (Z:ℤ) [ZMOD (Q:ℤ)^h] := Int.modEq_iff_dvd.mpr a
  rw [readWord,b.eq,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast z),Int.toNat_natCast]

lemma update_over (Q j : ℕ) (e : ℚ) (z : ℤ) :
    update Q j (e:ℝ) z = update Q j e z := by
  rw [update,update,← Rat.floor_cast (α:=ℝ)]
  push_cast
  rfl

lemma accumulate_over {g : ℕ → ℚ} {f : ℕ → ℝ} (w : ∀ i, (g i:ℝ) = f i)
    (Q j : ℕ) : accumulate Q f j = accumulate Q g j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [accumulate,accumulate,ih,← w,update_over]

lemma readWord_over {g : ℕ → ℚ} {f : ℕ → ℝ} (w : ∀ i, (g i:ℝ) = f i)
    (Q h : ℕ) : readWord Q h f = readWord Q h g := by
  rw [readWord,readWord,accumulate_over w]

end Channel.Unroll
