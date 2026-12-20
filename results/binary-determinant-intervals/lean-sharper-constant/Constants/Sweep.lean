import Constants.SubsetOrder

/-! A linear certificate of the ordering, using ordinary binary masks.
Each 24-bit record contains a vertex and two bit positions. -/
namespace BD.Optim.Cube
open Matrix Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

def word (c i : ℕ) := c >>> (24*i)
def label (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => word c i % 65536
def freshBit (c i : ℕ) := 2^((word c i / 65536)%16)
def lostBit (c i : ℕ) := 2^((word c i / 1048576)%16)
def difference (a b : ℕ) := a ^^^ (a &&& b)

lemma minus (a b : ℕ) : points (difference a b) = points a \ points b := by
  ext j
  simp only [mem_sdiff,mem_points,difference,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit j <;> cases b.testBit j <;> decide

lemma one_point (i : ℕ) : points (2^i) = {i} := by
  ext j
  rw [mem_points,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton,eq_comm]

variable {x y a b r c i v n H e m : ℕ}

lemma check_adj (ins : difference y x = 2^a)
    (del : difference x y = 0 ∨ difference x y = 2^b) :
    Near (points x) (points y) := by
  constructor
  · rw [←minus];rcases del with t|t
    · rw [t,points_zero,card_empty];decide
    rw [t,one_point,card_singleton]
  rw [←minus,ins,one_point,card_singleton]

def nextRate (x y r : ℕ) := if difference x y = 0 then r else r/2

lemma check_power (u : Near (points x) (points y)) (e : r=2^(points x).card) :
    nextRate x y r = 2^((points y).card-1) ∧
      2*nextRate x y r = 2^(points y).card := by
  have t := card_sdiff_add_card_inter (points x) (points y)
  have f := card_sdiff_add_card_inter (points y) (points x)
  rw [u.new,inter_comm] at f
  suffices z : nextRate x y r = 2^((points y).card-1) by
    refine ⟨z,?_⟩
    rw [z,mul_comm,←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ (points y).card)]
  unfold nextRate
  rw [e]
  split
  next h =>
    rw [←minus,h,points_zero,card_empty] at t
    rw [show (points y).card-1 = (points x).card by omega]
  next h =>
    have pos : 0 < (points x \ points y).card := by
      rw [←minus]
      exact card_pos.mpr (nonempty_iff_ne_empty.mpr fun k => h (points_inj (k.trans points_zero.symm)))
    have := u.old
    rw [show (points x).card = (points y).card-1+1 by omega,pow_succ,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]

def Seen (c i e : ℕ) := ∀ j ≤ i, label c j ∈ points e

lemma unseen_step (s : Seen c i e) :
    Seen c (i+1) (e ||| 2^(label c (i+1))) := by
  intro j hj
  rw [mem_points,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  rcases Nat.eq_or_lt_of_le hj with rfl|u
  · exact Or.inr rfl
  exact Or.inl (mem_points.mp (s j (by omega)))

lemma unused (s : Seen c i e) (z : e &&& 2^y = 0) : ∀ j ≤ i, label c j ≠ y := by
  intro j hj hjy
  have t := congrArg (fun x : ℕ => x.testBit y) z
  have p := mem_points.mp (s _ hj)
  rw [hjy] at p
  simp [Nat.testBit_and,p] at t

lemma new_prefix (h : Prefix (label c) n H i) (s : Seen c i e) (sm : label c (i+1) ≤ n)
    (z : e &&& 2^(label c (i+1)) = 0)
    (adj : Near (points (label c i)) (points (label c (i+1))))
    (little : rate (points (label c (i+1))) ≤ 2*(H:ℤ)) :
    Prefix (label c) n H (i+1) := by
  refine ⟨h.start,?_,?_,?_,?_⟩
  · intro j hj
    rcases Nat.eq_or_lt_of_le hj with u|u
    · exact u.symm ▸ sm
    exact h.small j (by omega)
  · intro j k jk hk
    rcases Nat.eq_or_lt_of_le hk with u|u
    · subst k;exact unused s z j (by omega)
    exact h.apart j k jk (by omega)
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with u|u
    · exact u.symm ▸ adj
    exact h.near j u
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with u|u
  · exact u.symm ▸ little
  exact h.bound j u


end
end BD.Optim.Cube
