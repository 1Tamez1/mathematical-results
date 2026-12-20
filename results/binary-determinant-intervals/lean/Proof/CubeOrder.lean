import Proof.CubeCoefficient
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod

/-! Arrange subsets in any order refining inclusion. Give the
indices a cyclic predecessor, with the full set preceding the empty set. -/
namespace BD.Cube
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

abbrev Masks (k : ℕ) := Fin (2^k)
abbrev Sets (k : ℕ) := Finset (Fin k)

structure Listing (k : ℕ) where
  e : Masks k ≃ Sets k
  sorted : ∀ {i j}, e i ⊆ e j → i ≤ j

variable {k m : ℕ}

theorem listing_exists (k : ℕ) : Nonempty (Listing k) := by
  let C := Fintype.card (Sets k)
  let a := Fintype.equivFin (Sets k)
  let w : Sets k → ℕ := fun S => S.card * C + (a S).val
  have cmp (S T : Sets k) (lt : S.card < T.card) : w S < w T := by
    have le := Nat.mul_le_mul_right C lt
    change (S.card+1)*C ≤ T.card*C at le
    rw [add_mul,one_mul] at le
    have h : (a S).val < C := (a S).isLt
    unfold w
    omega
  have inj : Function.Injective w := by
    intro S T eq
    rcases lt_trichotomy S.card T.card with l|l|l
    · exact ((cmp S T l).ne eq).elim
    · apply a.injective
      apply Fin.ext
      unfold w at eq
      rw [l] at eq
      omega
    exact ((cmp T S l).ne eq.symm).elim
  let U := univ.image w
  have c : U.card = 2^k := by
    rw [show U = univ.image w from rfl,card_image_of_injective _ inj,card_univ]
    simp [Sets]
  let f : Sets k ≃ U := Equiv.ofBijective
    (fun S => ⟨w S,mem_image.mpr ⟨S,mem_univ _,rfl⟩⟩) (by
      constructor
      · intro S T h
        exact inj (congrArg Subtype.val h)
      intro x
      obtain ⟨S,_,e⟩ := mem_image.mp x.property
      exact ⟨S,Subtype.ext e⟩)
  let o := U.orderIsoOfFin c
  let g := o.toEquiv.trans f.symm
  have eq (i) : w (g i) = (o i).val := congrArg Subtype.val (f.apply_symm_apply (o i))
  refine ⟨g,?_⟩
  intro i j h
  by_cases ij : i = j
  · exact ij.le
  have t := cmp _ _ (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨h,fun e => ij (g.injective e)⟩))
  rw [eq,eq] at t
  exact (o.lt_iff_lt.mp (show o i < o j from t)).le

def prev (m : ℕ) [NeZero m] : Equiv.Perm (Fin m) := Equiv.subRight 1

lemma prev_lt [NeZero m] {i : Fin m} (ne : i ≠ 0) : prev m i < i := by
  have pos : 0 < i.val := Nat.pos_of_ne_zero (fun e => ne (Fin.ext e))
  have a : (1:Fin m).val = 1 := by change 1%m = 1; exact Nat.mod_eq_of_lt (by omega)
  have l : (1:Fin m) ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
  change i - 1 < i
  rw [Fin.lt_def,Fin.sub_val_of_le l,a]
  omega

lemma prev_top [NeZero m] (i : Fin m) : i ≤ prev m 0 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    have e : prev (n+1) 0 = Fin.last n := by
      change 0 - 1 = Fin.last n
      exact sub_eq_iff_eq_add.mpr (Fin.last_add_one n).symm
    rw [e]
    exact Fin.le_last _

lemma Listing.first (E : Listing k) : E.e 0 = ∅ := by
  have h : E.e (E.e.symm ∅) ⊆ E.e 0 := by simp
  rw [←show E.e.symm ∅ = 0 from le_antisymm (E.sorted h) (Fin.zero_le _),Equiv.apply_symm_apply]

lemma Listing.last (E : Listing k) : E.e (prev (2^k) 0) = univ := by
  have h : E.e (prev (2^k) 0) ⊆ E.e (E.e.symm univ) := by simp
  rw [show prev (2^k) 0 = E.e.symm univ from le_antisymm (E.sorted h) (prev_top _),
    Equiv.apply_symm_apply]

lemma Listing.nonempty (E : Listing k) {i : Masks k} (ne : i ≠ 0) : (E.e i).Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  rw [←E.first]
  exact fun e => ne (E.e.injective e)

end
end BD.Cube
