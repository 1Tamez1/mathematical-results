import Channel.LiftWord

/-! The phase, wave, and branch bit can be evaluated over either
ordered field. The real specialization agrees with the folding code. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j q Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

section

variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

def row (b q : ℕ) (u : Fin r → α) : α :=
  ∑ i : Fin r, ((((b+1)^i.val % q:ℕ):α)/q)*u i

def phases (h b Q : ℕ) (a : α) (x : Fin r → α) : Fin (r+h) → α :=
  let u := fun i => a*x i
  Fin.addCases u (fun j => row b (Q^(j.val+1)) u)

def waves (h b Q : ℕ) (a : α) (x : Fin r → α) : Fin (r+h) → α :=
  fun i => let t := Int.fract (phases h b Q a x i); min t (1-t)

def branches (h b Q : ℕ) (a : α) (x : Fin r → α) : Fin (r+h) → Fin 2 :=
  fun i => let t := Int.fract (phases h b Q a x i); if t ≤ 1 - t then 0 else 1

end

lemma real_row (b q : ℕ) (u : Vec r) : row b q u = Fold.mix b q u := rfl
lemma real_phases (h b Q : ℕ) (a : ℝ) (x : Vec r) :
    phases h b Q a x = phase h b Q a x := rfl
lemma real_waves (h b Q : ℕ) (a : ℝ) (x : Vec r) :
    waves h b Q a x = Fold.signal h b Q a x := rfl
lemma real_branches (h b Q : ℕ) (a : ℝ) (x : Vec r) :
    branches h b Q a x = Fold.bits h b Q a x := rfl

lemma row_over (b q : ℕ) (x : Fin r → ℚ) : ((row b q x:ℚ):ℝ) = row b q (over x) := by
  rw [row,row,Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  rfl

lemma phases_over (h b Q : ℕ) (a : ℚ) (x : Fin r → ℚ) :
    over (phases h b Q a x) = phases h b Q (a:ℝ) (over x) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp [over,phases]
  | right j =>
    simp only [over,phases,Fin.addCases_right,row_over]
    have f : over (fun i => a*x i) = fun i => (a:ℝ)*(x i:ℝ) := by
      funext i; exact Rat.cast_mul _ _
    rw [f]

lemma waves_over (h b Q : ℕ) (a : ℚ) (x : Fin r → ℚ) :
    over (waves h b Q a x) = waves h b Q (a:ℝ) (over x) := by
  funext i
  unfold waves
  rw [← phases_over]
  simp [over]

lemma branches_over (h b Q : ℕ) (a : ℚ) (x : Fin r → ℚ) :
    branches h b Q a x = branches h b Q (a:ℝ) (over x) := by
  funext i
  rw [branches,branches,← phases_over]
  have e (u : ℚ) : Int.fract u ≤ 1 - Int.fract u ↔
      Int.fract (u:ℝ) ≤ 1 - Int.fract (u:ℝ) := by
    rw [← Rat.cast_le (K:=ℝ)]
    simp
  simp only [over,← e]

end Channel.Unroll
