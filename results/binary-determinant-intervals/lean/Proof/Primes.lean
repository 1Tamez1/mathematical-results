import Proof.Pivots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-! No union bound over all fields is required. A nonzero integer test
of limited height lists every field in which a rank is lost. -/
namespace BD
open Finset Matrix Module Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X I : Type} [Fintype X] [DecidableEq X] {K : Type} [Field K]

lemma rank_lift (A : I → X → ℤ) (s : Finset I) (b : ∀ i ∈ s, ∀ j, Bit (A i j)) :
    finrank K (rows K A s) ≤ finrank ℚ (rows ℚ A s) := by
  obtain ⟨B,_,h,d⟩ := detecting_det K A s b
  by_contra! h'
  have hz : B.det = 0 := by exact_mod_cast d ℚ h'
  exact h (by rw [hz,Int.cast_zero])

lemma det_box (A : Matrix X X ℤ) {B : ℕ} (b : ∀ i j, |A i j| ≤ B) :
    A.det.natAbs ≤ (Fintype.card X).factorial * B ^ Fintype.card X := by
  rw [← Nat.cast_le (α:=ℤ),Int.natCast_natAbs,det_apply]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hn (σ : Equiv.Perm X) :
      |Equiv.Perm.sign σ • ∏ i, A (σ i) i| ≤ (B:ℤ)^Fintype.card X := by
    have h : |∏ i, A (σ i) i| ≤ (B:ℤ)^Fintype.card X := by
      rw [abs_prod]
      apply le_trans (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => b (σ i) i))
      simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;>
      simpa only [e,Units.smul_def,Units.val_neg,Units.val_one,smul_eq_mul,neg_mul,
        one_mul,abs_neg] using h
  apply le_trans (sum_le_sum (fun σ _ => hn σ))
  simp [Fintype.card_perm]

lemma prime_count {z : ℤ} {b : ℕ} (small : z.natAbs ≤ 2^b) :
    z.natAbs.primeFactors.card ≤ b := by
  by_cases hn : z.natAbs = 0
  · simp [hn]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _i ∈ z.natAbs.primeFactors, 2 := by simp
    _ ≤ ∏ i ∈ z.natAbs.primeFactors, i := by
      exact prod_le_prod' (fun i hi => (Nat.prime_of_mem_primeFactors hi).two_le)
    _ ≤ z.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := small

lemma det_count (A : Matrix X X ℤ) {k : ℕ} (b : ∀ i j, |A i j| ≤ (2:ℤ)^k) :
    A.det.natAbs.primeFactors.card ≤ (Fintype.card X + k) * Fintype.card X := by
  apply prime_count
  let n := Fintype.card X
  apply le_trans (det_box A (B:=2^k) (by intro i j; exact_mod_cast b i j))
  change n.factorial * (2^k)^n ≤ 2^((n+k)*n)
  rw [← pow_mul,Nat.add_mul,pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans
    (by rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le n))

/-- The extra slot is for characteristic zero. -/
abbrev Place := Option Nat.Primes
def FieldAt : Place → Type
  | none => ℚ
  | some p => ZMod p.val

instance (p : Place) : Field (FieldAt p) := by
  cases p with
  | none => exact (inferInstance : Field ℚ)
  | some p =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    exact (inferInstance : Field (ZMod p.val))

abbrev slots (n : ℕ) := Fin (n*n+1)

lemma list_primes (z : ℤ) {n : ℕ} (h : z.natAbs.primeFactors.card ≤ n*n) :
    ∃ f : slots n → Place, none ∈ Set.range f ∧
      ∀ p : Nat.Primes, p.val ∈ z.natAbs.primeFactors → some p ∈ Set.range f := by
  let s := z.natAbs.primeFactors
  let e : s ≃ Fin s.card := s.equivFin
  let g (i : slots n) : Place := if hi : i.val < s.card then
    let x := e.symm ⟨i.val,hi⟩
    some ⟨x.val,Nat.prime_of_mem_primeFactors x.property⟩
    else none
  refine ⟨g,⟨⟨n*n,by omega⟩,?_⟩,?_⟩
  · exact dif_neg (show ¬ n*n < s.card from not_lt.mpr h)
  intro p hp
  let x : s := ⟨p.val,hp⟩
  refine ⟨⟨(e x).val,Nat.lt_succ_of_le ((e x).isLt.le.trans h)⟩,?_⟩
  simp only [g,dif_pos (e x).isLt,Fin.eta,e.symm_apply_apply]
  rfl

def IsBitSet (T : Finset (X → ℤ)) := ∀ v ∈ T, ∀ i, Bit (v i)

theorem candidates_exist (T : Finset (X → ℤ)) :
    ∃ f : slots (Fintype.card X) → Place, none ∈ Set.range f ∧
      ∀ p : Nat.Primes, IsBitSet T →
        finrank (FieldAt (some p)) (rows (FieldAt (some p)) id T) <
          finrank ℚ (rows ℚ id T) → some p ∈ Set.range f := by
  by_cases b : IsBitSet T
  · obtain ⟨A,bA,nz,hh⟩ := detecting_det ℚ id T b
    have count := det_count (k:=0) A (by
      intro i j
      rcases bA i j with u|u <;> simp [u])
    rw [add_zero] at count
    obtain ⟨f,hn,hp⟩ := list_primes _ count
    refine ⟨f,hn,?_⟩
    intro p _ h
    apply hp
    have z : A.det ≠ 0 := fun t => nz (by simp [t])
    refine Nat.mem_primeFactors.mpr ⟨p.property,?_,Int.natAbs_ne_zero.mpr z⟩
    apply Int.natCast_dvd.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact hh (FieldAt (some p)) h
  exact ⟨fun _ => none,⟨⟨0,by omega⟩,rfl⟩,fun _ e => (b e).elim⟩

def candidates (T : Finset (X → ℤ)) := (candidates_exist T).choose
lemma candidate_zero (T : Finset (X → ℤ)) : none ∈ Set.range (candidates T) :=
  (candidates_exist T).choose_spec.1
lemma candidate_drop (T : Finset (X → ℤ)) (p : Nat.Primes) (b : IsBitSet T)
    (h : finrank (FieldAt (some p)) (rows (FieldAt (some p)) id T) <
      finrank ℚ (rows ℚ id T)) : some p ∈ Set.range (candidates T) :=
  (candidates_exist T).choose_spec.2 p b h

end
end BD
