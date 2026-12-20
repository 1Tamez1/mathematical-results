import Constants.Aggregate

/-! The two rank tests may be done in order. The second hook is the
optimal row for the already chosen column. -/
namespace BD.Optim.Amplify
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Flex
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}
variable {N C : ℕ} {l : List Rule} {r : Rate}
variable {F : Table}

def found (A : Matrix X X ℤ) (x : X → ℤ) (p : Nat.Primes) :=
  vec (PF p) x ∈ rspace (PF p) Aᵀ

def level (A : Matrix X X ℤ) (x : X → ℤ) (p : Nat.Primes) :=
  if found A x p then defect A p else defect A p-1

def colPrice (r : Rate) (C : ℕ) (A : Matrix X X ℤ) (F : Table)
    (p : Nat.Primes) (w : X → Bool) :=
  let e := level A (vecBit w) p
  blend (secondRisk r (defect A p)) (ticket C F p e) (ticket C F p (e+1))

def outcome (C : ℕ) (A : Matrix X X ℤ) (F : Table) (x : X → ℤ)
    (p : Nat.Primes) (z : X ⊕ Unit → ℤ) :=
  let e := level A x p
  if vec (PF p) (z ∘ Sum.inl) ∈ rspace (PF p) A then ticket C F p (e+1)
  else ticket C F p e

lemma col_price_bound (r : Rate) (C : ℕ) (h : Fair F) (nz : A.det ≠ 0)
    (p : Nat.Primes) (hp : p ∈ divisors A.det) :
    (flat (X → Bool)).E (fun w => peak A w * colPrice r C A F p w) ≤
      (flat (X → Bool)).E (peak A) * ticket C (earlier r F) p (defect A p) := by
  let d := defect A p
  let f := ticket C F p
  have hd : 1 ≤ d := missing_prime p hp nz
  have dim : finrank (PF p) (rspace (PF p) Aᵀ) + d = Fintype.card X := by
    rw [col_width];unfold d defect;exact Nat.add_sub_of_le (rank_le_card_width _)
  let a := blend (secondRisk r d) (f (d-1)) (f d)
  let b := blend (secondRisk r d) (f d) (f (d+1))
  have cmp : a ≤ b := (blend_le (second_le _ _) (h.mono _ (by omega : d-1 ≤ d))).trans
    (blend_ge (second_nn _ _) (h.mono _ (Nat.le_succ d)))
  have eq (w : X → Bool) : colPrice r C A F p w =
      if found A (vecBit w) p then b else a := by
    by_cases hw : found A (vecBit w) p
    · simp [colPrice,level,hw,b,d,f]
    simp [colPrice,level,hw,a,d,f,Nat.sub_add_cancel (show 1 ≤ defect A p from hd)]
  simp_rw [eq]
  change _ ≤ _ * rewind r f d
  rw [rewind_pos _ _ hd]
  apply price_bound _ _ (fun w => found A (vecBit w) p) cmp
  rw [flat_eq,flat_eq]
  exact rare_bound (peak_env A) _ _ dim

def attempt (A : Matrix X X ℤ) (w : X → Bool) :=
  trial (best (linearBorder A (vecBit w)))

lemma row_price_bound (hr : 2*r.a < 1) (C : ℕ) (h : Fair F) (A : Matrix X X ℤ)
    (w : X → Bool) (p : Nat.Primes) :
    ((coin r).iid (X ⊕ Unit)).E (fun z =>
      rowVol (linearBorder A (vecBit w)) z * outcome C A F (vecBit w) p (attempt A w z)) ≤
      ((coin r).iid (X ⊕ Unit)).E (rowVol (linearBorder A (vecBit w))) * colPrice r C A F p w := by
  apply price_bound _ _
    (fun z => vec (PF p) (attempt A w z ∘ Sum.inl) ∈ rspace (PF p) A)
      (h.mono _ (Nat.le_succ _))
  apply row_risk _ hr
  rw [rdim,defect]
  exact (Nat.add_sub_of_le (rank_le_card_width _)).le

lemma bound_outcome (C : ℕ) (h : Fair F) (x : X → ℤ) (z : X ⊕ Unit → ℤ)
    (A : Matrix X X ℤ) (p : Nat.Primes) :
    ticket C F p (defect (adjoin A (z ∘ Sum.inl) x (z (.inr ()))) p) ≤
      outcome C A F x p z := by
  unfold outcome level found
  dsimp only
  split <;> split
  · exact h.mono _ (defect_adjoin _ _ _ _ _)
  · apply h.mono
    have := defect_either A (z ∘ Sum.inl) x (z (.inr ())) p (by tauto)
    omega
  · exact h.mono _ (defect_either _ _ _ _ _ (by tauto))
  apply h.mono
  have := defect_adjoin_two A (z ∘ Sum.inl) x (z (.inr ())) p (by assumption) (by assumption)
  omega


lemma next_price (h : Fair F) (nz : A.det ≠ 0) (N C : ℕ) (x : X → ℤ)
    (z : X ⊕ Unit → ℤ) :
    potential N C (adjoin A (z ∘ Sum.inl) x (z (.inr ()))) F ≤
      uninsured N C A F + ∑ p ∈ divisors A.det, outcome C A F x p z := by
  let B := adjoin A (z ∘ Sum.inl) x (z (.inr ()))
  let q (p : Nat.Primes) := ticket C F p (defect B p)-ticket C F p 0
  have cmp : ∑ p ∈ divisors B.det, q p ≤ ∑ p ∈ divisors A.det, q p := by
    apply float_sum
    · exact fun p => sub_nonneg.mpr (h.mono _ (Nat.zero_le _))
    intro p _ hp
    by_contra hn
    have e : defect A p = 0 := by
      by_contra! h'
      exact hn ((mem_divisors nz).mpr (defect_positive.mp (Nat.pos_of_ne_zero h')))
    have hb : defect B p ≤ 1 := by
      have := defect_adjoin A (z ∘ Sum.inl) x (z (.inr ())) p
      unfold B;omega
    apply hp;unfold q
    apply sub_eq_zero.mpr
    rcases (show defect B p = 0 ∨ defect B p = 1 by omega) with g|g
    · rw [g]
    rw [g];exact (h.start _).symm
  have right : ∑ p ∈ divisors A.det, q p ≤
      ∑ p ∈ divisors A.det, (outcome C A F x p z - ticket C F p 0) :=
    sum_le_sum fun p _ => sub_le_sub (bound_outcome C h x z A p) le_rfl
  rw [potential_alt,uninsured]
  apply le_trans (add_le_add (le_refl _) (cmp.trans right))
  rw [sum_sub_distrib];exact le_of_eq (by ring)


end
end BD.Optim.Amplify
