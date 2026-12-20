import Constants.TightBand

/-! A starting square can be priced directly by the later rank
reductions. There is no intervening threshold for the worst defect. -/
namespace BD.Optim.Coupled
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex Amplify
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n w N C a k d t j : ℕ} {u v : ℕ → ℝ} {F G : Table}
    {A : Square n} {s : Finset (Fin n)} {i : Fin n} {r : Rate}
    {Z R S U V : ℝ}

def liftPrice (w : ℕ) (r : Rate) (f : ℕ → ℝ) (i : ℕ) :=
  let d := max 1 i
  blend (secondRisk r (w+d)) (f d) (f (d+1))

def parent (w : ℕ) (r : Rate) (F : Table) : Table := fun j => liftPrice w r (F j)

lemma lift_eq (w : ℕ) (r : Rate) (f : ℕ → ℝ) (p : 1 ≤ d) :
    liftPrice w r f d = blend (secondRisk r (w+d)) (f d) (f (d+1)) := by
  simp only [liftPrice,max_eq_right p]

lemma lift_more (w : ℕ) (r : Rate) (hf : Monotone v) (d : ℕ) :
    v d ≤ liftPrice w r v d :=
  (hf (le_max_right 1 _)).trans (blend_ge (second_nn _ _) (hf (Nat.le_succ _)))

lemma parent_fair (w : ℕ) (r : Rate) (h : Fair F) : Fair (parent w r F) := by
  refine ⟨?_,fun _ => rfl⟩
  intro j
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => exact le_rfl
  | succ i =>
    unfold parent;rw [lift_eq _ _ _ (by omega)]
    exact (blend_le (second_le _ _) (h.mono j (Nat.le_succ _))).trans (lift_more _ _ (h.mono j) _)

def debt (N C : ℕ) (A : Square n) (s : Finset (Fin n)) (F : Table) :=
  uninsured N C A F + ∑ p ∈ divisors A.det, ticket C F p (arrears A s p)

lemma debt_repr (N C : ℕ) (A : Square n) (s : Finset (Fin n)) (F : Table) :
    debt N C A s F = totalPrice N C (fun j => F j 0) +
      ∑ p ∈ divisors A.det, (ticket C F p (arrears A s p)-ticket C F p 0) := by
  rw [debt,uninsured,sum_sub_distrib];ring

lemma debt_zero (N C : ℕ) (A : Square n) (F : Table) :
    debt N C A ∅ F = totalPrice N C (fun j => F j 0) := by
  simp [debt_repr,arrears]

lemma debt_end (N C : ℕ) (A : Square n) (F : Table) :
    debt N C A univ F = potential N C A F := by
  have eq (p : Nat.Primes) : arrears A univ p = defect A p := by
    have e : countAt A univ p = (over (PF p) A).rank := (rank_over _ _).symm
    rw [arrears,card_univ,e,defect]
  simp only [debt,potential,eq]

lemma spare (w C : ℕ) (r : Rate) (b : Binary A) (hn : n≤N) (h : Fair F) :
    uninsured N C A F ≤ uninsured N C A (parent w r F) := by
  have p := total_ok (divisors A.det) N C ((divisor_half b).trans (by simpa using hn))
    (fun j => parent w r F j 0 - F j 0) (fun j => sub_nonneg.mpr (lift_more w r (h.mono j) _))
  rw [total_sub _ _ (fun j => parent w r F j 0) (fun j => F j 0),sum_sub_distrib] at p
  unfold uninsured ticket
  linarith only [p]

lemma debt_more (w C : ℕ) (r : Rate) (b : Binary A) (hn : n≤N) (h : Fair F) :
    debt N C A s F ≤ debt N C A s (parent w r F) :=
  add_le_add (spare w C r b hn h) (sum_le_sum fun p _ => lift_more w r (h.mono _) _)

end
end BD.Optim.Coupled
