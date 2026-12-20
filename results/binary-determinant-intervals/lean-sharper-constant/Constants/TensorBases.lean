import Constants.Packed
import Constants.SmallBall

/-! The finite product argument with a supplied packing of information sets. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule
open scoped Function Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K] [Fintype K]
  {m d h : ℕ} {W : Submodule K (X → K)}


theorem bases_tensor (ph : 0 < h) (dim : finrank K W = d)
    (sets : ∃ S : Fin h → Finset X, (∀ i, (S i).card = d ∧ Sees W (S i)) ∧ Pairwise (Disjoint on S))
    (f : K → ℝ) (nn : ∀ x, 0 ≤ f x) (le : ∀ x, f x ≤ 1) :
    (𝔼 v : W, ∏ j, f (v.val j)) ≤ (𝔼 x, f x^h)^d := by
  haveI : Nonempty (Fin h) := ⟨⟨0,ph⟩⟩
  obtain ⟨S,good,pair⟩ := sets
  have pass (v : W) : ∏ j, f (v.val j) ≤ 𝔼 i, (∏ j ∈ S i, f (v.val j))^h := by
    let T := univ.biUnion S
    apply le_trans (b:=∏ j ∈ T, f (v.val j))
    · rw [←prod_sdiff (subset_univ T)]
      apply mul_le_of_le_one_left (prod_nonneg fun _ _ => nn _)
      simpa using prod_le_prod (s:=univ \ T) (fun j _ => nn (v.val j)) (fun j _ => le (v.val j))
    have dis : (↑(univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint S :=
      fun _ _ _ _ ne => pair ne
    unfold T
    rw [prod_biUnion dis]
    simpa only [Fintype.card_fin] using
      product_average (fun i => ∏ j ∈ S i, f (v.val j)) (fun _ => prod_nonneg fun _ _ => nn _)
  apply (expect_le_expect (s:=univ) (fun v _ => pass v)).trans
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro i _
  simp_rw [← Finset.prod_pow]
  rw [coordinates_product (dim.trans (good i).1.symm) (good i).2 (fun x => f x ^ h), (good i).1]

end
end BD.Optim
