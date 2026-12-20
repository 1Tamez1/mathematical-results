import Constants.Transport
import Mathlib.Data.Nat.Fib.Basic

/-! Signed subset-sum banks built by alternately extending the two
ends of the interval. A direct binary coefficient is also available. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {B : Matrix Y Y ℤ} {C : Matrix Z Z ℤ} {f : X → Y} {g : Y → Z}

def feed (a : Y → ℤ) (j : X) : Matrix Y X ℤ :=
  of (fun i l => if l = j then a i else 0)

omit [Fintype Y] [Fintype X] [DecidableEq Y] in
lemma feed_bits {a : Y → ℤ} (ha : ∀ i, Bit (a i)) (j : X) : Binary (feed a j) := by
  intro i l
  simp only [feed,of_apply]
  split
  · exact ha _
  exact zero_bit

omit [Fintype X] in
lemma feed_inverse {D : Matrix Y Y ℤ} {x a : Y → ℤ} (j : X)
    (det : D.det = 1) (src : D *ᵥ x = a) (i : Y) (l : X) :
    (D⁻¹ * feed a j) i l = if l = j then x i else 0 := by
  by_cases v : l = j
  · have eq : D⁻¹ *ᵥ a = x := by
      rw [← src,mulVec_mulVec,D.nonsing_inv_mul (by rw [det];exact isUnit_one),one_mulVec]
    simp only [mul_apply,feed,of_apply,if_pos v]
    exact congrFun eq i
  simp [mul_apply,feed,v]

def Codec (H L : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (A : Matrix Y Y ℤ) (x a : Y → ℤ),
    Fintype.card Y = L ∧ 0 < Fintype.card Y ∧ Binary A ∧ A.det = 1 ∧ A *ᵥ x = a ∧
    (∀ i, Bit (a i)) ∧
    ∀ t : ℤ, |t| ≤ (H:ℤ) → ∃ b : ℤ, Bit b ∧ Presentation.DetRange.Covers x (b-t)

variable {H L : ℕ}

lemma codec_from_range {u v : ℤ} (r : RangeAt X u v) (lo : u ≤ 1-H)
    (hi : (H:ℤ) ≤ v) (u0 : u ≤ 0) (v0 : 0 ≤ v) (sz : Fintype.card X = L) : Codec H L := by
  obtain ⟨A,x,j,b,d,src,c⟩ := r
  refine ⟨X,inferInstance,inferInstance,A,x,pick j,sz,Fintype.card_pos_iff.mpr ⟨j⟩,b,d,src,bit_pick _,?_⟩
  intro t ht
  have e := abs_le.mp ht
  by_cases p : 0 < t
  · exact ⟨1,one_bit,c _ (by omega) (by omega)⟩
  exact ⟨0,zero_bit,c _ (by omega) (by omega)⟩

theorem fibonacci_range (n : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y), Fintype.card Y = n+1 ∧
      (RangeAt Y (-(Nat.fib n:ℤ)) (Nat.fib (n+1)) ∨
       RangeAt Y (-(Nat.fib (n+1):ℤ)) (Nat.fib n)) := by
  induction n with
  | zero =>
    exact ⟨Unit,inferInstance,inferInstance,by simp,
      Or.inl (by simpa using Presentation.DetRange.start)⟩
  | succ n ih =>
    obtain ⟨Y,fi,de,hc,h⟩ := ih
    refine ⟨Y ⊕ Unit,inferInstance,inferInstance,by simp [hc],?_⟩
    rw [Nat.fib_add_two,Nat.cast_add]
    rcases h with h|h
    · exact Or.inr (h.grow (s:=(Nat.fib (n+1):ℤ)) (by omega) le_rfl (by omega))
    exact Or.inl (h.grow (s:=-(Nat.fib (n+1):ℤ)) le_rfl (by omega) (by omega))

theorem fib_codec (h : H ≤ Nat.fib n) : Codec H (n+1) := by
  obtain ⟨Y,fi,de,sz,r⟩ := fibonacci_range n
  have e : Nat.fib n ≤ Nat.fib (n+1) := Nat.fib_le_fib_succ
  rcases r with r|r <;> exact codec_from_range r (by omega) (by omega) (by omega) (by omega) sz

lemma codec_one : Codec 1 1 :=
  codec_from_range Presentation.DetRange.start (by decide) (by decide) (by decide) (by decide)
    (by simp)

lemma codec_four : Codec 4 5 := by
  have r : RangeAt (Unit ⊕ Unit) (-1) 1 :=
    Presentation.DetRange.start.grow (s:=1) zero_le_one le_rfl (by omega)
  have s := r.grow (s:=-1) (g:=-1) (k:=2) le_rfl (by decide) (by omega)
  have t := s.grow (s:=2) (g:=-3) (k:=2) (by decide) le_rfl (by omega)
  have u := t.grow (s:=-3) (g:=-3) (k:=5) le_rfl (by decide) (by omega)
  exact codec_from_range u (by decide) (by decide) (by decide) (by decide) (by simp)

lemma codec_256 : Codec 256 15 := fib_codec (n:=14) (by decide)

end
end BD.Optim
