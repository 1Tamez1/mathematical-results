import Constants.Walk

/-! A deterministic bound on a sum of nonnegative costs. For large
primes, pay once per possible prime divisor. For small primes charge
a short list of explicit candidates whether present or absent. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {d e T L Z G J N C R : ℕ}

def eligible (j : ℕ) := possible j && (j == 3 || j % 3 != 0) && (j == 5 || j % 5 != 0)

def invoice (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => invoice f j + if eligible j then f j else 0

def levy (N C : ℕ) (f : ℕ → ℕ) := invoice f C + N/2*f C

lemma invoice_sum (f : ℕ → ℕ) (C : ℕ) :
    invoice f C = ∑ j ∈ range C, if eligible j then f j else 0 := by
  induction C with
  | zero => simp [invoice]
  | succ C ih => rw [invoice,ih,sum_range_succ]

lemma levy_add (f g : ℕ → ℕ) (N C : ℕ) :
    levy N C (fun j => f j + g j) = levy N C f + levy N C g := by
  have hh (i : ℕ) : (if eligible i then f i + g i else 0) =
      (if eligible i then f i else 0) + (if eligible i then g i else 0) := by
    split <;> simp
  simp only [levy,invoice_sum,hh,sum_add_distrib,mul_add];omega

lemma eligible_prime (p : Nat.Primes) : eligible p.val := by
  have u (d : ℕ) (h : 2 ≤ d) : p.val = d ∨ ¬ p.val % d = 0 := by
    by_cases v : p.val % d = 0
    · exact Or.inl (p.property.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero v)
        |>.resolve_left (by omega)).symm
    exact Or.inr v
  simp [eligible,possible_prime]
  exact ⟨u 3 (by decide),u 5 (by decide)⟩

lemma levy_ok (S : Finset Nat.Primes) (N C : ℕ) (u : 2*S.card ≤ N) (f : ℕ → ℕ) :
    ∑ p ∈ S, f (min p.val C) ≤ levy N C f := by
  let g (j : ℕ) := if eligible j then f j else 0
  let h (j : ℕ) := if j < C then g j else 0
  have a (p : Nat.Primes) : f (min p.val C) ≤ h p.val + f C := by
    rcases lt_or_ge p.val C with s|s
    · simp [min_eq_left s.le,h,s,g,eligible_prime]
    simp [min_eq_right s,h,not_lt.mpr s]
  apply (sum_le_sum (s:=S) (fun p _ => a p)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,levy,invoice_sum]
  apply add_le_add _ (Nat.mul_le_mul_right _ (by omega : S.card ≤ N/2))
  rw [←sum_image (s:=S) (f:=h) Subtype.val_injective.injOn]
  have e : ∑ j ∈ S.image Subtype.val, h j =
      ∑ j ∈ (S.image Subtype.val).filter (· < C), g j := by rw [sum_filter]
  rw [e]
  apply sum_le_sum_of_subset
  exact fun j hj => mem_range.mpr (mem_filter.mp hj).2

def Priced (C : ℕ) (i : Rule) := Legal i ∧ i.T ≤ C ∧ i.Z ≤ C

def Path (C : ℕ) (L : List Rule) := ∀ i ∈ L, Priced C i

lemma cap_risk {T : ℕ} (p : Nat.Primes) (size : T ≤ C) :
    risk T (min p.val C) = risk T p.val := by
  rcases le_total p.val C with l|l
  · rw [min_eq_left l]
  by_cases z : T = 0
  · simp [risk,z]
  simp [risk,hits,min_eq_right l,Nat.div_eq_of_lt (by omega : T-1<C),
    Nat.div_eq_of_lt (by omega : T-1<p.val)]

def panel (p R : ℕ) (L : List Rule) (d : ℕ) := atLevel (back p R L).1 d

def exposure (A : Matrix X X ℤ) (C R : ℕ) (L : List Rule) :=
  ∑ p ∈ divisors A.det, panel (min p.val C) R L (defect A p)

def reserve (N C R : ℕ) (L : List Rule) := levy N C fun p => (back p R L).2

def capacityCharge (N C R d : ℕ) (L : List Rule) :=
  levy N C fun p => panel p R L d + (back p R L).2

variable {l : List Rule}

lemma initial_cost (h : Path C l) (hr : 1 ≤ R) (size : Fintype.card X ≤ N)
    (b : Binary A) (df : deficiency A d) :
    exposure A C R l + reserve N C R l ≤ capacityCharge N C R d l := by
  unfold capacityCharge reserve
  rw [levy_add (fun p => panel p R l d) (fun p => (back p R l).2)]
  apply Nat.add_le_add_right
  apply le_trans _ (levy_ok (divisors A.det) N C ((divisor_half b).trans size)
    (fun p => panel p R l d))
  apply sum_le_sum
  intro p _
  exact (back_valid hr (fun i hi => (h i hi).1) _).mono (df p)

lemma last_cost (hr : 1 ≤ R) (nz : A.det ≠ 0)
    (ok : exposure A C R [] < scoreBase) : deficiency A R := by
  intro p
  by_contra! h
  have m : p ∈ divisors A.det :=
    (mem_divisors nz).mpr (defect_positive.mp (by omega))
  have g : panel (min p.val C) R [] (defect A p) ≤ exposure A C R [] :=
    single_le_sum (f:=fun p : Nat.Primes => panel (min p.val C) R [] (defect A p))
      (fun _ _ => Nat.zero_le _) m
  rw [panel,back,initial_row hr,if_neg (not_le.mpr h)] at g
  exact ok.not_ge g

end
end BD.Optim.Flex
