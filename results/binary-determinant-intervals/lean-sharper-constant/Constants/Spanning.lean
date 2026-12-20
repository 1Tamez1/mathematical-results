import Constants.Coordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Elementary basis extension on finite labelled families. -/
namespace BD.Optim.Packing
open Matrix Module Finset Submodule
open scoped Classical BigOperators Function
noncomputable section
set_option linter.unusedSectionVars false
variable {X V K : Type} [Fintype X] [DecidableEq X] [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {v : X → V} {s r b : Finset X} {d h : ℕ}

def hull (K : Type) [Field K] [Module K V] (v : X → V) (s : Finset X) :=
  span K (v '' (s : Set X))

lemma hull_le {U : Submodule K V} : hull K v s ≤ U ↔ ∀ i ∈ s, v i ∈ U := by
  rw [hull,span_le]
  exact ⟨fun h i hi => h ⟨i,hi,rfl⟩,by rintro h _ ⟨i,hi,rfl⟩;exact h _ hi⟩

lemma elim {i : X} (hi : i ∈ s) : v i ∈ hull K v s := hull_le.mp le_rfl _ hi

lemma subset (a : r ⊆ s) : hull K v r ≤ hull K v s := hull_le.mpr fun _ h => elim (a h)

@[simp] lemma hull_empty : hull K v ∅ = ⊥ := by simp [hull]

lemma union : hull K v (s ∪ r) = hull K v s ⊔ hull K v r := by
  simp [hull,Set.image_union,Submodule.span_union]

lemma hull_insert (x : X) : hull K v (insert x s) = hull K v s ⊔ span K {v x} := by
  simp [hull,Set.image_insert_eq,span_insert,sup_comm]

lemma grow_rank {U : Submodule K V} {y : V} (a : y ∉ U) :
    finrank K (U ⊔ span K {y} : Submodule K V) = finrank K U + 1 := by
  have n : y ≠ 0 := by rintro rfl;exact a U.zero_mem
  have t := finrank_sup_add_finrank_inf_eq U (span K {y})
  have x := finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (le_sup_left : U ≤ U ⊔ span K {y})
      (fun r => a ((span_singleton_le_iff_mem _ _).mp (le_sup_right.trans r))))
  rw [finrank_span_singleton n] at t
  omega

lemma extend (U : Submodule K V) (v : X → V) (s : Finset X) :
    ∃ r ⊆ s, U ⊔ hull K v r = U ⊔ hull K v s ∧
      finrank K U + r.card = finrank K (U ⊔ hull K v s : Submodule K V) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,rfl,by rw [hull_empty,sup_bot_eq,card_empty,Nat.add_zero]⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr,he,hc⟩ := ih
    rw [hull_insert,←sup_assoc]
    by_cases h : v i ∈ (U ⊔ hull K v s : Submodule K V)
    · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)]
      exact ⟨r,hr.trans (subset_insert _ _),he,hc⟩
    refine ⟨insert i r,insert_subset_insert _ hr,?_,?_⟩
    · rw [hull_insert,←sup_assoc,he]
    rw [card_insert_of_notMem (fun m => hi (hr m)),← Nat.add_assoc,hc]
    exact (grow_rank h).symm

lemma card_bound (K : Type) [Field K] [Module K V] [FiniteDimensional K V]
    (v : X → V) (s : Finset X) : finrank K (hull K v s) ≤ s.card := by
  obtain ⟨r,hr,_,h⟩ := extend (⊥ : Submodule K V) v s
  rw [finrank_bot,zero_add,bot_sup_eq] at h
  exact h ▸ card_le_card hr

def Free (K : Type) [Field K] [Module K V] (v : X → V) (s : Finset X) :=
  finrank K (hull K v s) = s.card

lemma Free.restrict (f : Free K v s) (a : r ⊆ s) : Free K v r := by
  obtain ⟨y,hy,_,h⟩ := extend (hull K v r) v (s \ r)
  have e : r ∪ (s \ r) = s := union_sdiff_of_subset a
  rw [←union,e,show finrank K (hull K v s) = s.card from f] at h
  have t := card_le_card hy
  rw [card_sdiff_of_subset a] at t
  exact le_antisymm (card_bound _ _ _) (by have := card_le_card a;omega)

lemma Free.more {x : X} (f : Free K v s) (a : v x ∉ hull K v s) :
    Free K v (insert x s) := by
  unfold Free at *
  rw [hull_insert,grow_rank a,card_insert_of_notMem (fun hx => a (elim hx)),f]

lemma expand (f : Free K v r) (s : Finset X) :
    ∃ t, r ⊆ t ∧ t ⊆ r ∪ s ∧ Free K v t ∧
        finrank K (hull K v (r ∪ s)) = t.card := by
  obtain ⟨z,hz,e,c⟩ := extend (hull K v r) v s
  refine ⟨r ∪ z,subset_union_left,union_subset_union_right hz,?_,?_⟩
  · have a := (card_union_le r z).trans (show r.card + z.card ≤ _ from
      (show finrank K (hull K v r) = r.card from f) ▸ c.le)
    exact le_antisymm (card_bound _ _ _) (by rw [union,e];exact a)
  have b := card_bound K v (r ∪ z)
  rw [union,e] at b
  rw [union]
  exact le_antisymm b ((card_union_le _ _).trans (by unfold Free at f;omega))


end
end BD.Optim.Packing
