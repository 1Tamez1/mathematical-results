import Presentation.SlotScheme

/-! A short public seed from a code with large Hamming distance.
Greedy packing suffices, without any field-size restriction. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}

def Agree (j : ℕ) (x y : Bank S r) :=
  ∃ J ∈ powersetCard j (univ : Finset (Fin r)), ∀ i ∈ J, x i = y i

lemma Agree.swap {x y : Bank S r} (t : Agree j x y) : Agree j y x := by
  obtain ⟨J,u,v⟩ := t
  exact ⟨J,u,fun i p => (v i p).symm⟩

def spread (j : ℕ) (V : Finset (Bank S r)) :=
  ∀ x ∈ V, ∀ y ∈ V, Agree j x y → x = y

lemma ball_size (j : ℕ) (h : Bank S r) :
    (univ.filter (Agree j h)).card ≤ r.choose j * S^(r-j) := by
  let V := powersetCard j (univ : Finset (Fin r))
  let g (i : Fin r) := (h i).val
  have t : univ.filter (Agree j h) ⊆ V.biUnion (fixes S g) := by
    intro x p
    obtain ⟨J,u,v⟩ := (mem_filter.mp p).2
    exact mem_biUnion.mpr ⟨J,u,mem_filter.mpr
      ⟨mem_univ _,fun i z => congrArg Fin.val (v i z).symm⟩⟩
  refine ((card_le_card t).trans card_biUnion_le).trans ?_
  have e : ∀ J ∈ V, (fixes S g J).card ≤ S^(r-j) :=
    fun J u => (fixes_size S g J).trans_eq (by rw [(mem_powersetCard.mp u).2])
  refine (sum_le_sum e).trans_eq ?_
  simp [V]

lemma spread_cover (S : ℕ) (u : j ≤ r) :
    ∃ V : Finset (Bank S r), spread j V ∧ ∀ x, ∃ y ∈ V, Agree j y x := by
  let H := univ.filter (spread j (S:=S) (r:=r))
  have p : H.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [spread]⟩⟩
  obtain ⟨V,v,e⟩ := exists_max_image H card p
  have b := (mem_filter.mp v).2
  refine ⟨V,b,?_⟩
  intro x
  by_contra! h
  have z : x ∉ V := by
    obtain ⟨J,t,d⟩ := exists_subset_card_eq
      (show j ≤ (univ : Finset (Fin r)).card by simpa using u)
    exact fun w => h x w ⟨J,mem_powersetCard.mpr ⟨t,d⟩,fun _ _ => rfl⟩
  have y : spread j (insert x V) := by
    intro a v' c w' q
    rcases mem_insert.mp v' with rfl|d <;> rcases mem_insert.mp w' with rfl|g
    · rfl
    · exact (h c g q.swap).elim
    · exact (h a d q).elim
    exact b _ d _ g q
  have l := e _ (show insert x V ∈ H from mem_filter.mpr ⟨mem_univ _,y⟩)
  rw [card_insert_of_notMem z] at l
  omega

end
end Presentation.Mesh
