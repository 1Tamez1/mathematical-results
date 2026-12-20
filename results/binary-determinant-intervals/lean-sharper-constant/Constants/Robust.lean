import Constants.SmallBall
import Constants.Joint

/-! Initial distance from the short-set exclusion and its deterministic
preservation criterion for each subsequent enlargement. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m : ℕ} {A : Matrix X X ℤ}

lemma support_three (b : Binary A) (nz : A.det ≠ 0) {v : X → K} (ne : v ≠ 0)
    (ker : relation K A univ v) : 3 ≤ (supp v).card := by
  have act (i : X) : ∑ j ∈ supp v, (A i j : K) * v j = 0 := by
    apply Eq.trans _ (ker i (mem_univ i))
    apply sum_subset (subset_univ _)
    intro j _ hj
    have z : v j = 0 := by simpa [supp] using hj
    rw [z,mul_zero]
  have pos : 0 < (supp v).card := by
    apply card_pos.mpr
    by_contra no
    apply ne
    ext i
    exact not_ne_iff.mp (fun u => no ⟨i,mem_filter.mpr ⟨mem_univ _,u⟩⟩)
  by_contra! h
  rcases (show (supp v).card = 1 ∨ (supp v).card = 2 by omega) with one|two
  · obtain ⟨j,hj⟩ := card_eq_one.mp one
    have jn : v j ≠ 0 := (mem_filter.mp (hj.symm ▸ mem_singleton_self j : j ∈ supp v)).2
    apply nz
    apply det_eq_zero_of_column_eq_zero j
    intro i
    have e := act i
    rw [hj,sum_singleton] at e
    rcases b i j with u|u
    · exact u
    simp [u,jn] at e
  obtain ⟨i,j,neij,eq⟩ := card_eq_two.mp two
  have iv : v i ≠ 0 := (mem_filter.mp (show i ∈ supp v by rw [eq];simp)).2
  have jv : v j ≠ 0 := (mem_filter.mp (show j ∈ supp v by rw [eq];simp)).2
  apply nz
  apply det_zero_of_column_eq neij
  intro l
  have e := act l
  rw [eq,sum_pair neij] at e
  rcases b l i with u|u <;> rcases b l j with t|t <;> simp [u,t,iv,jv] at e ⊢

theorem initial_distance (b : Binary A) (nz : A.det ≠ 0) (good : ¬unseen A univ m 3) :
    Robust A m := by
  intro p v hv ne
  have k : relation (PF p) A univ v := fun i _ =>
    congrFun (show (over (PF p) A) *ᵥ v = 0 from hv) i
  exact le_of_not_gt fun h => good ⟨_,support_three b nz ne k,h,some p,hidden_support k⟩

def Fresh (A : Matrix X X ℤ) (m : ℕ) (y : X → ℤ) :=
  ∀ p : Nat.Primes, ∀ S : Finset X, S.card < m → vec (PF p) y ∉ rows (PF p) Aᵀ S

lemma old_part (v : X ⊕ Unit → K) :
    (supp (v ∘ Sum.inl)).card ≤ (supp v).card := by
  rw [←card_map Function.Embedding.inl]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩

lemma product_support (v : X → K) :
    (over K A *ᵥ v) ∈ rows K Aᵀ (supp v) := by
  have eq : over K A *ᵥ v = ∑ j ∈ supp v, v j • vec K (Aᵀ j) := by
    ext i
    rw [Finset.sum_apply]
    apply Eq.symm
    apply Eq.trans _ (show ∑ j, (over K A) i j * v j = (over K A *ᵥ v) i from rfl)
    rw [←sum_subset (subset_univ (supp v)) (by
      intro j _ hj
      have z : v j = 0 := by simpa [supp] using hj
      rw [z,mul_zero])]
    exact sum_congr rfl fun j _ => mul_comm _ _
  rw [eq]
  exact sum_mem fun j hj => (rows K Aᵀ (supp v)).smul_mem _ (mem_rows hj)

lemma robust_extend (rob : Robust A m) {y : X → ℤ} (fr : Fresh A m y)
    (x : X → ℤ) (z : ℤ) : Robust (adjoin A x y z) m := by
  intro p v hv ne
  let K := PF p
  let u := v ∘ Sum.inl
  let c := v (.inr ())
  have sum : over K A *ᵥ u + c • vec K y = 0 := by
    ext i
    have row : (over K (adjoin A x y z) *ᵥ v) (.inl i) = 0 :=
      congrFun (show over K (adjoin A x y z) *ᵥ v = 0 from hv) (.inl i)
    simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_unique] at row
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm c]
    exact row
  by_contra! bad
  have small : (supp u).card < m := (old_part v).trans_lt bad
  by_cases cz : c = 0
  · rw [cz,zero_smul,add_zero] at sum
    have n : u ≠ 0 := by
      intro e
      apply ne
      ext (i|i)
      · exact congrFun e i
      cases i; exact cz
    exact small.not_ge (rob p u sum n)
  apply fr p _ small
  apply ((rows K Aᵀ (supp u)).smul_mem_iff cz).mp
  rw [eq_neg_of_add_eq_zero_right sum]
  exact (rows K Aᵀ (supp u)).neg_mem (product_support u)

lemma transpose_extend (x y : X → ℤ) (z : ℤ) :
    (adjoin A x y z)ᵀ = adjoin Aᵀ y x z := by
  ext (i|i) (j|j) <;> rfl

end
end BD.Optim
