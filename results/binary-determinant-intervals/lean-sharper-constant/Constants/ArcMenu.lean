import Constants.Arc

/-! Small exact formulas used in the certificates. They are checked
against the general histogram for every alphabet admitted here. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
open scoped ComplexConjugate
variable {p T i j k d : ℕ}


def fourth (T : ℕ) := (2*T^2+1, 3*T^3)
def sixth (T : ℕ) := (11*T^4+5*T^2+4, 20*T^5)
def agrees (T k : ℕ) (a : ℕ × ℕ) := collisions T (k*(T-1)+1) k * a.2 = a.1*T^(2*k)

theorem tabulate (t : 0 < T) (small : T ≤ 18) :
    agrees T 2 (fourth T) ∧ agrees T 3 (sixth T) ∧
    (sixth T).1*(fourth T).2 ≤ (fourth T).1*(sixth T).2 ∧
    (fourth T).1*T ≤ (fourth T).2 := by
  interval_cases T <;> unfold agrees <;> decide +kernel

def entryBound (k d : ℕ) :=
  if k = 2 then [3,3,6,12,20,29,41,55,70,88,108][d]?.getD 10000
  else [7,7,39,115,257,485,819,1279,1885,2658,3618][d]?.getD 10000

def checkRanks (p h : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 => checkRanks p h r && decide ((h*(r+1))^(h*(r+1)) < (p^(r+1))^2*2^(2*(h*(r+1)-1)))

theorem checkRanks_ok (g : checkRanks p k d) : Allows p k d := by
  induction d with
  | zero => intro r a b;omega
  | succ d ih =>
    rw [checkRanks,Bool.and_eq_true,decide_eq_true_eq] at g
    intro r a b
    rcases Nat.eq_or_lt_of_le b with rfl|e
    · exact g.2
    exact ih g.1 r a (Nat.le_of_lt_succ e)

lemma entries (small : d ≤ 10) (mode : k=2 ∨ k=3) :
    checkRanks (entryBound k d) (2*k) d ∧ entryBound k (d-1) ≤ entryBound k d := by
  rcases mode with rfl|rfl <;> interval_cases d <;> decide +kernel

lemma Allows.raise {q : ℕ} (a : Allows p k d) (b : p ≤ q) : Allows q k d := by
  intro r l h
  exact (a r l h).trans_le (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left b r) 2))

def canUse (T p d k : ℕ) : Bool :=
  decide (d ≤ 10 ∧ T ≤ 18 ∧ k*(T-1)+1 ≤ p ∧ entryBound k d ≤ p)

lemma can_drop (a : canUse T p (d+1) k) (mode : k=2 ∨ k=3) : canUse T p d k := by
  unfold canUse at *
  rw [decide_eq_true_eq] at *
  have z := (entries a.1 mode).2
  rw [Nat.add_sub_cancel] at z
  exact ⟨by omega,a.2.1,a.2.2.1,z.trans a.2.2.2⟩

lemma can_allows (a : canUse T p d k) (mode : k=2 ∨ k=3) : Allows p (2*k) d := by
  rw [canUse,decide_eq_true_eq] at a
  exact (checkRanks_ok (entries a.1 mode).1).raise a.2.2.2


end
end BD.Optim.Flex
