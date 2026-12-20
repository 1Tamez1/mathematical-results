import Channel.FixedOrders

/-! Fixing a wire first allows an adversarial test concentrated at
one reading. Its input sites can all be strictly separated. -/
namespace Channel.Fixed
open MeasureTheory Presentation.Mesh Domain Topology Filter TopologicalSpace
open scoped Classical
noncomputable section

variable {r k M N J : ℕ} {L ε δ p : ℝ} {f : X r → X k} {y : Vec k}

open Finset

lemma Separated.size {U : Finset (X r)} (t : Separated U ε) (e : 0 < ε) :
    U.card ≤ Digital.count r ε := by
  obtain ⟨c,g,_,h⟩ := Digital.labels r e
  have v : Function.Injective (fun i : U => c i.val.val) := by
    intro i j w
    have z := h _ i.val.property
    change c i.val.val = c j.val.val at w
    rw [w] at z
    apply Subtype.ext
    apply t i _ j _
    · rw [two_mul]
      exact (within_dist (add_nonneg e.le e.le)).mp (z.triangle (h _ j.val.property))
    all_goals first | exact i.property | exact j.property
  simpa using Fintype.card_le_of_injective _ v

theorem maximal (f : X r → X k) (e : 0 < ε) (d : 0 ≤ δ) :
    ∃ (y : Vec k) (P : Finset (X r)), 0 < P.card ∧ (P:Set (X r)) ⊆ room f δ y ∧
      Separated P ε ∧ ∀ z (U : Finset (X r)), (U:Set (X r)) ⊆ room f δ z →
        Separated U ε → U.card ≤ P.card := by
  let S (n : ℕ) := ∃ (y : Vec k) (P : Finset (X r)), (P:Set (X r)) ⊆ room f δ y ∧
    Separated P ε ∧ P.card = n
  let a := project (0:Vec r)
  have w : S 1 := by
    refine ⟨(f a).val,{a},?_,?_,card_singleton _⟩
    · simpa only [coe_singleton,Set.singleton_subset_iff,room,Set.mem_setOf,dist_self] using d
    simp [Separated]
  have t := Digital.count_pos r e
  obtain ⟨y,P,h,z,b⟩ := Nat.findGreatest_spec t w
  refine ⟨y,P,b.symm ▸ Nat.le_findGreatest t w,h,z,?_⟩
  intro u U g v
  exact (Nat.le_findGreatest (v.size e) (show S U.card from ⟨u,U,g,v,rfl⟩)).trans_eq b.symm

end
end Channel.Fixed
