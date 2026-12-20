import Constants.Affine
import Mathlib.Data.Nat.ModEq

/-! Pairs of compatible labels produce a binary doubling circuit.
The incidence product has a two exactly at the chosen predecessor.
All other entries are bits, with a zero at the next stage. -/
namespace BD.Optim.Grid
open Matrix Finset Presentation.DetRange
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n m k : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]

structure Pairs (n : ℕ) (Y Z : Type) where
  a : Fin (n+1) → Y
  b : Fin (n+1) → Z
  separate : ∀ i j, a i = a j → b i = b j → i = j
  nextA : ∀ i : Fin n, a i.castSucc ≠ a i.succ
  nextB : ∀ i : Fin n, b i.castSucc ≠ b i.succ

def residue (h : 2 ≤ m) (i : Fin (n+1)) : Fin m :=
  ⟨i.val%m,Nat.mod_lt _ (by omega)⟩

lemma advance (h : 2 ≤ m) (i : Fin n) : residue h i.castSucc ≠ residue h i.succ := by
  intro eq
  have t : Nat.ModEq m (i.val+0) (i.val+1) := congrArg Fin.val eq
  have u := Nat.ModEq.add_left_cancel' i.val t
  exact Nat.zero_ne_one (u.eq_of_lt_of_lt (by omega) (by omega))

def consecutive (h : 2 ≤ m) (cap : n+1 ≤ m*(m+1)) : Pairs n (Fin m) (Fin (m+1)) where
  a := residue h
  b := residue (by omega)
  separate i j a b := by
    have eq : Nat.ModEq (m*(m+1)) i.val j.val :=
      (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))).mp
        ⟨congrArg Fin.val a,congrArg Fin.val b⟩
    exact Fin.ext (eq.eq_of_lt_of_lt (i.isLt.trans_le cap) (j.isLt.trans_le cap))
  nextA := advance h
  nextB := advance (by omega)

namespace Pairs
variable (F : Pairs n Y Z)
def Inc : Matrix (Y ⊕ Z) (Fin (n+1)) ℤ :=
  of (fun i j => Sum.elim (pick (F.a j)) (pick (F.b j)) i)
def Take : Matrix (Fin (n+1)) (Y ⊕ Z) ℤ :=
  of (fun i j => Fin.cases 0 (fun k : Fin n => F.Inc j k.castSucc) i)
def Tail : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  1 - carry (fun _ => 2) + F.Take * F.Inc

lemma inc_bit : Binary F.Inc := by
  rintro (i|i) j <;> exact bit_pick _ _

lemma take_bit : Binary F.Take := by
  intro i j
  induction i using Fin.cases with
  | zero => exact zero_bit
  | succ i => exact F.inc_bit j _

lemma take_succ (i : Fin n) (j : Fin (n+1)) :
    (F.Take * F.Inc) i.succ j =
      (if F.a i.castSucc = F.a j then 1 else 0) +
      (if F.b i.castSucc = F.b j then 1 else 0) := by
  rw [mul_apply,Fintype.sum_sum_type]
  simp [Take,Inc,pick,Pi.single_apply]
  simp only [@eq_comm _ (F.a j) (F.a i.castSucc),@eq_comm _ (F.b j) (F.b i.castSucc)]

lemma tail_bits : Binary F.Tail := by
  intro i j
  rw [Tail,add_apply,sub_apply,one_apply]
  induction i using Fin.cases with
  | zero =>
    rw [first,mul_apply]
    have zero (u : Y ⊕ Z) : F.Take 0 u = 0 := rfl
    simp only [zero,zero_mul,sum_const_zero,add_zero,sub_zero]
    split <;> simp [Bit]
  | succ i =>
    rw [later,F.take_succ]
    by_cases h : i.succ = j
    · subst j
      simp [F.nextA,F.nextB,(Fin.castSucc_lt_succ i).ne,Bit]
    by_cases q : i.castSucc = j
    · subst j
      norm_num [h,Bit]
    rw [if_neg h,if_neg q]
    split <;> split
    · rename_i a b;exact (q (F.separate _ _ a b)).elim
    all_goals norm_num [Bit]

end Pairs
end
end BD.Optim.Grid
