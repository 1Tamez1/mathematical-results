import Constants.PaidBorder

/-! Any schedule of flip percentages less than fifty is allowed.
Use the same lower bound for growth at each larger intermediate order. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {N C : ℕ} {l : List Rule} {r : Rate}
variable {F : Table} {U H : ℝ}

def percent (a : ℕ) : Rate where
  a := ((min a 49:ℕ):ℝ)/100
  pos := by positivity
  half := by
    have this : ((min a 49:ℕ):ℝ) ≤ 49 := by exact_mod_cast min_le_right a 49
    linarith only [this]

lemma strict (a : ℕ) : 2*(percent a).a < 1 := by
  have this : ((min a 49:ℕ):ℝ) ≤ 49 := by exact_mod_cast min_le_right a 49
  unfold percent;dsimp only;linarith only [this]

def net (a : ℕ) := 100-2*(min a 49)
lemma net_pos (a : ℕ) : 0 < net a := by unfold net;omega

lemma net_eq (a : ℕ) : (1-2*(percent a).a) = (net a:ℝ)/100 := by
  unfold percent net
  dsimp only
  rw [Nat.cast_sub (by omega : 2 * min a 49 ≤ 100)]
  push_cast;ring

def strength : List ℕ → ℕ
  | [] => 1
  | a::s => net a * strength s

def priceFor (F : Table) : List ℕ → Table
  | [] => F
  | a::s => earlier (percent a) (priceFor F s)

lemma Fair.priceFor (h : Fair F) (s : List ℕ) : Fair (priceFor F s) := by
  induction s with
  | nil => exact h
  | cons a _ ih => exact ih.earlier (strict a)

lemma growth_mono : Monotone growth := by
  intro i j le;unfold growth;gcongr

lemma product_cons (H : ℝ) (a : ℕ) (s : List ℕ) :
    (strength (a::s):ℝ)*(H/100)^(a::s).length =
      (strength s:ℝ)*(H/100)^s.length*((1-2*(percent a).a)*H) := by
  rw [strength,Nat.cast_mul,List.length_cons,pow_succ,net_eq];ring

theorem amplify (s : List ℕ) (h : Fair F) (b : Binary A) (nz : A.det ≠ 0)
    (size : 99 ≤ Fintype.card X) (hn : Fintype.card X+s.length ≤ N)
    (hh : 0 < H) (mg : H ≤ growth (Fintype.card X))
    (ok : potential N C A (priceFor F s) < U) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Fintype.card Y = Fintype.card X+s.length ∧ Binary B ∧ B.det ≠ 0 ∧ potential N C B F < U ∧
        (strength s:ℝ)*(H/100)^s.length*(volume A*(U-potential N C A (priceFor F s))) ≤
          volume B*(U-potential N C B F) := by
  induction s generalizing X with
  | nil =>
    exact ⟨X,inferInstance,inferInstance,A,rfl,b,nz,ok,by simp [strength,priceFor]⟩
  | cons a s ih =>
    rw [List.length_cons] at hn
    obtain ⟨Q,bq,nq,oq,gq⟩ := paid_border (strict a) (h.priceFor s) b nz size (by omega)
      hh mg ok
    have c : Fintype.card (X ⊕ Unit) = Fintype.card X + 1 := by simp
    obtain ⟨Y,fy,dy,B,sz,bb,nb,ob,gb⟩ := ih bq nq (by omega) (by omega)
      (mg.trans (growth_mono (by omega))) oq
    refine ⟨Y,fy,dy,B,by rw [List.length_cons];omega,bb,nb,ob,?_⟩
    rw [product_cons,mul_assoc]
    exact (mul_le_mul_of_nonneg_left gq (by positivity)).trans gb

end
end BD.Optim.Amplify
