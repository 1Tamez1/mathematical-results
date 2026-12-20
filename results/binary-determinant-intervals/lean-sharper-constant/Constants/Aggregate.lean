import Constants.WeightedChoice

/-! Aggregate the active prime prices and provision for new prime divisors. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {N C : ℕ} {l : List Rule} {r : Rate}

def totalPrice (N C : ℕ) (f : ℕ → ℝ) :=
  (∑ j ∈ (range C).filter (fun j => eligible j), f j) + ((N/2:ℕ):ℝ)*f C

lemma total_cast (N C : ℕ) (f : ℕ → ℕ) :
    totalPrice N C (fun j => (f j:ℝ)) = levy N C f := by
  simp [levy,invoice_sum,totalPrice,sum_filter]

lemma total_sub (N C : ℕ) (f g : ℕ → ℝ) :
    totalPrice N C (fun j => f j - g j) = totalPrice N C f - totalPrice N C g := by
  simp only [totalPrice,sum_sub_distrib,mul_sub];ring

lemma total_blend (N C : ℕ) (u : ℝ) (f g : ℕ → ℝ) :
    totalPrice N C (fun j => blend u (f j) (g j)) =
      blend u (totalPrice N C f) (totalPrice N C g) := by
  simp only [totalPrice,blend,sum_add_distrib,←mul_sum];ring

lemma total_ok (S : Finset Nat.Primes) (N C : ℕ) (u : 2*S.card ≤ N)
    (f : ℕ → ℝ) (h : ∀ j, 0 ≤ f j) :
    ∑ p ∈ S, f (min p.val C) ≤ totalPrice N C f := by
  let g (j : ℕ) := if eligible j then f j else 0
  let q (j : ℕ) := if j < C then g j else 0
  have a (p : Nat.Primes) : f (min p.val C) ≤ q p.val + f C := by
    rcases lt_or_ge p.val C with s|s
    · simp [min_eq_left s.le,q,s,g,eligible_prime,h]
    simp [min_eq_right s,q,not_lt.mpr s]
  apply (sum_le_sum (s:=S) (fun p _ => a p)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,totalPrice,sum_filter]
  apply add_le_add _ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : S.card ≤ N/2)) (h _))
  rw [←sum_image (s:=S) (f:=q) Subtype.val_injective.injOn]
  have e : ∑ j ∈ S.image Subtype.val, q j =
      ∑ j ∈ (S.image Subtype.val).filter (· < C), g j := by rw [sum_filter]
  rw [e]
  apply sum_le_sum_of_subset_of_nonneg (f:=g)
  · exact fun j hj => mem_range.mpr (mem_filter.mp hj).2
  intro i _ _
  unfold g;split
  · exact h _
  exact le_rfl

abbrev Table := ℕ → ℕ → ℝ
structure Fair (F : Table) : Prop where
  mono : ∀ j, Monotone (F j)
  start : ∀ j, F j 0 = F j 1

variable {F : Table}

def earlier (r : Rate) (F : Table) : Table := fun j => rewind r (F j)

lemma Fair.earlier (h : Fair F) (hr : 2*r.a < 1) : Fair (earlier r F) :=
  ⟨fun j => rewind_mono r hr (h.mono j),fun _ => rfl⟩

lemma Fair.rise (h : Fair F) (r : Rate) (j : ℕ) : F j 0 ≤ Amplify.earlier r F j 0 := by
  change F j 0 ≤ rewind r (F j) 1
  apply le_trans _ (reach (h.mono j) (by decide))
  exact blend_ge (second_nn _ _) (h.mono j (by decide))

def ticket (C : ℕ) (F : Table) (p : Nat.Primes) := F (min p.val C)

def uninsured (N C : ℕ) (A : Matrix X X ℤ) (F : Table) :=
  totalPrice N C (fun j => F j 0) - ∑ p ∈ divisors A.det, ticket C F p 0

def potential (N C : ℕ) (A : Matrix X X ℤ) (F : Table) :=
  uninsured N C A F + ∑ p ∈ divisors A.det, ticket C F p (defect A p)

lemma potential_alt (N C : ℕ) (A : Matrix X X ℤ) (F : Table) :
    potential N C A F = totalPrice N C (fun j => F j 0) +
      ∑ p ∈ divisors A.det, (ticket C F p (defect A p) - ticket C F p 0) := by
  rw [potential,uninsured,sum_sub_distrib];ring

lemma potential_cap (h : Fair F) (b : Binary A) (hn : Fintype.card X ≤ N)
    (df : deficiency A d) (C : ℕ) :
    potential N C A F ≤ totalPrice N C (fun j => F j d) := by
  rw [potential_alt,←le_sub_iff_add_le',←total_sub]
  apply le_trans _ (total_ok _ _ _ ((divisor_half b).trans hn) _
    (fun j => sub_nonneg.mpr (h.mono j (Nat.zero_le d))))
  exact sum_le_sum fun p _ => sub_le_sub (h.mono _ (df p)) le_rfl

lemma uninsured_rise (h : Fair F) (b : Binary A) (hn : Fintype.card X ≤ N)
    (C : ℕ) (r : Rate) : uninsured N C A F ≤ uninsured N C A (earlier r F) := by
  have hh := total_ok _ N C ((divisor_half b).trans hn)
    (fun j => earlier r F j 0 - F j 0) (fun j => sub_nonneg.mpr (h.rise r j))
  rw [total_sub _ _ (fun j => earlier r F j 0) (fun j => F j 0),sum_sub_distrib] at hh
  unfold uninsured ticket
  linarith only [hh]

end
end BD.Optim.Amplify
