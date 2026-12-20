import Proof.TrialStep
import Proof.Frame

/-! The integer columns can all be sampled in advance. No decisions
are based on rank, and the proof conditions only on the prefix. -/
namespace BD.Trial
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section

structure ColDraw (X : Type) where
  Y : Type
  [fin : Fintype Y]
  [dec : DecidableEq Y]
  trial : Draw (Matrix X Y ℤ)

attribute [instance] ColDraw.fin ColDraw.dec

variable {X : Type} [Fintype X] [DecidableEq X] {T : ℕ} [NeZero T]
  {d : ℕ} {A : Matrix X X ℤ}

def pair (X : Type) [Fintype X] [DecidableEq X] (T : ℕ) [NeZero T] : ColDraw X :=
  ⟨Bool,Draw.sample (column_pair (X:=X) (T:=T))⟩

def prepend (T : ℕ) [NeZero T] (R : ColDraw X) : ColDraw X :=
  ⟨Unit ⊕ R.Y,(Draw.sample (column_single (T:=T) (X:=X))).bind fun C =>
    R.trial.map fun D => wide C D⟩

def columns (X : Type) [Fintype X] [DecidableEq X] (T : ℕ) [NeZero T] (d : ℕ) : ColDraw X :=
  Nat.rec (motive:=fun _ => ColDraw X) (pair X T) (fun _ R => prepend T R) d

lemma col_size (X : Type) [Fintype X] [DecidableEq X] (T : ℕ) [NeZero T] (d : ℕ) :
    Fintype.card (columns X T d).Y = d+2 := by
  induction d with
  | zero => exact Fintype.card_bool
  | succ d ih =>
    change Fintype.card (Unit ⊕ (columns X T d).Y) = _
    rw [Fintype.card_sum,Fintype.card_unit,ih]
    omega

def Covered (V : Spaces X) (T : ℕ) {Y : Type} [Fintype Y] (C : Matrix X Y ℤ) :=
  (∀ i j, |C i j| ≤ T) ∧ ∀ p, V p ⊔ rspace (PF p) Cᵀ = ⊤

theorem cover_bound (V : Spaces X) (ht : 65536 ≤ T) (S : Finset Nat.Primes)
    (list : 64*S.card ≤ T) (covers : ∀ p, V p ≠ ⊤ → p ∈ S)
    (d : ℕ) (dim : ∀ p, Fintype.card X ≤ finrank (PF p) (V p) + (d+1)) :
    rate^(d+1) ≤ (columns X T d).trial.prob (Covered V T) := by
  induction d generalizing V with
  | zero =>
    rw [show columns X T 0 = pair X T from rfl]
    dsimp only [pair]
    rw [Draw.sample_prob,pow_one]
    apply (pair_frequency V ht S list covers).trans
    apply pr_mono
    rintro w ⟨bd,grow⟩
    refine ⟨bd,fun p => ?_⟩
    by_cases e : V p = ⊤
    · rw [e,top_sup_eq]
    apply eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [finrank_pi]
    exact (dim p).trans (finrank_lt_finrank_of_lt (grow p e))
  | succ d ih =>
    let R := columns X T d
    let P (C : Matrix X Unit ℤ) := (∀ i j, |C i j| ≤ T) ∧
        ∀ p, finrank (PF p) (V p)+2 ≤ Fintype.card X → V p < V p ⊔ rspace (PF p) Cᵀ
    have first : rate ≤ (Draw.sample (column_single (T:=T) (X:=X))).prob P := by
      rw [Draw.sample_prob]
      exact single_frequency V ht S list covers
    rw [show columns X T (d+1) = prepend T R from rfl]
    dsimp only [prepend]
    rw [pow_succ']
    apply Draw.bind_ge first (pow_nonneg rate_pos.le _)
    rintro C ⟨b,u⟩
    let W : Spaces X := fun p => V p ⊔ rspace (PF p) Cᵀ
    have c (p) (hp : W p ≠ ⊤) : p ∈ S :=
      covers p (fun e => hp (by unfold W; rw [e,top_sup_eq]))
    have m (p) : Fintype.card X ≤ finrank (PF p) (W p) + (d+1) := by
      have s : finrank (PF p) (V p) ≤ finrank (PF p) (W p) := finrank_mono le_sup_left
      by_cases e : finrank (PF p) (V p)+2 ≤ Fintype.card X
      · have l : finrank (PF p) (V p) < finrank (PF p) (W p) :=
          finrank_lt_finrank_of_lt (u p e)
        have := dim p
        omega
      omega
    rw [Draw.map_prob]
    apply (ih W c m).trans
    apply Draw.mono
    rintro D ⟨bd,full⟩
    refine ⟨?_,?_⟩
    · rintro i (j|j)
      · exact b i j
      exact bd i j
    intro p
    rw [wide_columns,← sup_assoc]
    exact full p

theorem columns_bound (b : Binary A) (nz : A.det ≠ 0) (deficit : deficiency A (d+1))
    (ht : 65536 ≤ T) (sz : 64*(Fintype.card X * Fintype.card X) ≤ T) :
    rate^(d+1) ≤ (columns X T d).trial.prob (fun C =>
      (∀ i j, |C i j| ≤ T) ∧ PrimRows (start A C) (topSet X (columns X T d).Y)) := by
  have list := (Nat.mul_le_mul_left 64 (binary_count b)).trans sz
  have dim (p : Nat.Primes) : Fintype.card X ≤ finrank (PF p) (rowTests Aᵀ p) + (d+1) := by
    rw [rowTests,col_width]
    have h := deficit p
    rw [defect] at h
    omega
  have covers (p) (hp : rowTests Aᵀ p ≠ ⊤) : p ∈ divisors A.det := by
    apply (mem_divisors nz).mpr
    apply defect_positive.mp
    have lt := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hp)
    rw [rowTests,col_width,finrank_top,finrank_pi] at lt
    exact Nat.sub_pos_of_lt lt
  apply (cover_bound (rowTests Aᵀ) ht _ list covers d dim).trans
  apply Draw.mono
  rintro C ⟨b,h⟩
  exact ⟨b,start_prim _ h⟩

end
end BD.Trial
