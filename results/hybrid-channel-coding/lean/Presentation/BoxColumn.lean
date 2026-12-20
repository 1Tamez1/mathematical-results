import Presentation.BoxLine

/-! Finite linear identities can be checked on point masses. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {n : ℕ}

def atom (z : Y) (y : Y) : Bit := if z = y then 1 else 0

def asHom (M : Y → Finset Y) : (Y → Bit) →+ (Y → Bit) where
  toFun := act M
  map_zero' := by ext; simp [act]
  map_add' f g := by ext; simp [act,sum_add_distrib]

lemma atom_act (M : Y → Finset Y) (y z : Y) :
    act M (atom z) y = if z ∈ M y then 1 else 0 := by
  simp [act,atom]

lemma bit_options (b : Bit) : b = 0 ∨ b = 1 := by
  have t := b.val_lt
  have m : b.val = 0 ∨ b.val = 1 := by omega
  rw [← ZMod.val_eq_zero,← ZMod.val_eq_one (by decide : 1 < 2)]
  exact m

lemma by_atoms [Fintype Y] (V W : (Y → Bit) →+ (Y → Bit))
    (p : ∀ z y, V (atom z) y = W (atom z) y) (f : Y → Bit) (y : Y) : V f y = W f y := by
  have e : f = ∑ z ∈ univ.filter (fun z => f z = 1), atom z := by
    funext x
    rcases bit_options (f x) with a|a <;> simp [sum_apply,atom,a]
  rw [e,map_sum,map_sum,sum_apply,sum_apply]
  exact sum_congr rfl fun z _ => p z y

def stepBit (j : Fin n) (x : Fin (n+1)) : Bit := if j.val < x.val then 1 else 0

def spanBit (j : Fin n) (x y : Fin (n+1)) := stepBit j x + stepBit j y

lemma span_simple (i j : Fin n) : spanBit j i.castSucc i.succ = atom i j := by
  simp only [spanBit,stepBit,atom,Fin.coe_castSucc,Fin.val_succ,Fin.ext_iff]
  split_ifs <;> first | omega | decide

lemma endpoints (i : Fin (n+1)) (j : Fin n) :
    (if j ∈ near i then (1:Bit) else 0) = atom j.castSucc i + atom j.succ i := by
  have d : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
  simp only [neared,atom]
  split_ifs <;> first | decide | grind

lemma step_sum (i x : Fin (n+1)) :
    ∑ j ∈ near i, stepBit j x = atom (0:Fin (n+1)) i + atom x i := by
  induction x using Fin.induction with
  | zero => simp [stepBit,cancel]
  | succ x ih =>
    have t : ∑ j ∈ near i, spanBit j x.castSucc x.succ = atom x.castSucc i + atom x.succ i := by
      rw [← endpoints]
      simp only [span_simple,atom]
      by_cases r : x ∈ near i
      · rw [sum_eq_single_of_mem x r, if_pos r, if_pos rfl]
        exact fun j _ t => if_neg t.symm
      rw [if_neg r]
      exact sum_eq_zero fun j h => if_neg (by rintro rfl; contradiction)
    simp only [spanBit,sum_add_distrib,ih] at t
    apply add_left_cancel (a := atom (0:Fin (n+1)) i + atom x.castSucc i)
    rw [t,add_add_add_comm (atom (0:Fin (n+1)) i),cancel,zero_add]

lemma span_sum (i x y : Fin (n+1)) :
    ∑ j ∈ near i, spanBit j x y = atom x i + atom y i := by
  rw [show (∑ j ∈ near i, spanBit j x y) = _ from
        sum_add_distrib (s:=near i) (f:=fun j => stepBit j x) (g:=fun j => stepBit j y)]
  rw [step_sum,step_sum,add_add_add_comm,cancel,zero_add]

end
end Presentation.Mesh
