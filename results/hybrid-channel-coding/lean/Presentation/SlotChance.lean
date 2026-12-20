import Presentation.SlotOrder

/-! The guarantee is pointwise over a finite random bank, including
inputs at bin boundaries. No assumption on a source density is needed. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def fixes (S : ℕ) (g : Fin r → ℕ) (J : Finset (Fin r)) :=
  univ.filter (fun h : Bank S r => ∀ i ∈ J, (h i).val = g i)

lemma fixes_size (S : ℕ) (g : Fin r → ℕ) (J : Finset (Fin r)) :
    (fixes S g J).card ≤ S^(r-J.card) := by
  let f (h : Bank S r) : ↑(Jᶜ : Finset (Fin r)) → Fin S := fun i => h i.val
  have t : Set.InjOn f (↑(fixes S g J)) := by
    intro x u y v p
    funext i
    by_cases q : i ∈ J
    · exact Fin.ext (((mem_filter.mp u).2 i q).trans ((mem_filter.mp v).2 i q).symm)
    exact congrFun p ⟨i,mem_compl.mpr q⟩
  have b := card_le_card_of_injOn f (fun _ _ => mem_univ _) t
  rwa [card_univ,Fintype.card_fun,Fintype.card_coe,card_compl,
    Fintype.card_fin,Fintype.card_fin] at b

def exceptional (n k j S : ℕ) (x : Vector r) :=
  univ.filter (fun h : Bank S r => j ≤ (busy n k h x).card)

theorem shift_bound (n k j S : ℕ) (x : Vector r) :
    (exceptional n k j S x).card ≤ r.choose j * S^(r-j) := by
  let V := powersetCard j (univ : Finset (Fin r))
  let g (i : Fin r) := tick n (k*S) (x i) / k
  have t : exceptional n k j S x ⊆ V.biUnion (fixes S g) := by
    intro h p
    obtain ⟨J,u,v⟩ := exists_subset_card_eq (mem_filter.mp p).2
    exact mem_biUnion.mpr ⟨J,mem_powersetCard.mpr ⟨subset_univ J,v⟩,
      mem_filter.mpr ⟨mem_univ _,fun _ z => (mem_filter.mp (u z)).2⟩⟩
  refine ((card_le_card t).trans card_biUnion_le).trans ?_
  have e : ∀ J ∈ V, (fixes S g J).card ≤ S^(r-j) :=
    fun J u => (fixes_size S g J).trans_eq (by rw [(mem_powersetCard.mp u).2])
  refine (sum_le_sum e).trans_eq ?_
  simp [V]

end
end Presentation.Mesh
