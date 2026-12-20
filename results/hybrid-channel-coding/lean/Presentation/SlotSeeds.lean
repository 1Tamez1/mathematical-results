import Presentation.SlotPacking

/-! Any prescribed j coordinates determine a member of the packing.
Consequently only a constant number of seeds can fail for a fixed input. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

lemma small_family (a : 0 < S) (u : j ≤ r) (v : P * r.choose j ≤ S^j) :
    ∃ V : Finset (Bank S r), V.card = P ∧ spread j V := by
  obtain ⟨H,z,y⟩ := spread_cover S u
  let W (h : Bank S r) := univ.filter (Agree j h)
  have w : univ ⊆ H.biUnion W := by
    intro x _
    obtain ⟨q,g,c⟩ := y x
    exact mem_biUnion.mpr ⟨q,g,mem_filter.mpr ⟨mem_univ _,c⟩⟩
  have b : S^r ≤ H.card * (r.choose j * S^(r-j)) := by
    have e := (card_le_card w).trans card_biUnion_le
    rw [card_univ,show Fintype.card (Bank S r) = S^r by simp [Bank]] at e
    exact (e.trans (sum_le_sum (fun h _ => ball_size j h))).trans_eq (by simp)
  have p := Nat.choose_pos u
  have q : P ≤ H.card := by
    apply Nat.le_of_mul_le_mul_right _ p
    refine v.trans ?_
    apply Nat.le_of_mul_le_mul_right _ (pow_pos a (r-j))
    rw [mul_comm (S^j),Nat.pow_sub_mul_pow _ u,mul_assoc]
    exact b
  obtain ⟨V,l,c⟩ := exists_subset_card_eq q
  exact ⟨V,c,fun _ e _ f => z _ (l e) _ (l f)⟩

lemma spread_count {V : Finset (Bank S r)} (v : spread j V)
    (n k : ℕ) (x : Vector r) : (V ∩ exceptional n k j S x).card ≤ r.choose j := by
  let W := powersetCard j (univ : Finset (Fin r))
  let J (U : Finset (Fin r)) := V.filter (fun h => U ⊆ busy n k h x)
  have z : V ∩ exceptional n k j S x ⊆ W.biUnion J := by
    intro h p
    obtain ⟨e,g⟩ := mem_inter.mp p
    obtain ⟨A,u,d⟩ := exists_subset_card_eq (mem_filter.mp g).2
    exact mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨subset_univ _,d⟩,mem_filter.mpr ⟨e,u⟩⟩
  have b (U) (q : U ∈ W) : (J U).card ≤ 1 := by
    apply card_le_one.mpr
    intro h g y c
    obtain ⟨p,u⟩ := mem_filter.mp g
    obtain ⟨t,d⟩ := mem_filter.mp c
    refine v _ p _ t ⟨U,q,fun i l => Fin.ext ?_⟩
    exact ((mem_filter.mp (u l)).2).trans ((mem_filter.mp (d l)).2).symm
  exact (((card_le_card z).trans card_biUnion_le).trans (sum_le_sum b)).trans_eq (by simp [W])

end
end Presentation.Mesh
