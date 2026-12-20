import Channel.Fences

/-! Quantiles and balanced partitions of vertex readings, retaining
all ties. The two middle extrema need not be distinct. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

lemma quantile (v : Vertex n → ℝ) (d : ℕ) (u : d ≤ 2^n) :
    ∃ w, (univ.filter fun x => v x < v w).card ≤ d ∧
      d ≤ (univ.filter fun x => v x ≤ v w).card := by
  let L (a : ℝ) := univ.filter fun x => v x ≤ a
  let H := univ.filter fun x => d ≤ (L (v x)).card
  have e : H.Nonempty := by
    obtain ⟨x,g,t⟩ := univ.exists_max_image v univ_nonempty
    refine ⟨x,mem_filter.mpr ⟨g,?_⟩⟩
    rw [show L (v x) = univ from filter_true_of_mem t,card_univ,full]
    exact u
  obtain ⟨x,g,t⟩ := H.exists_min_image v e
  refine ⟨x,?_,(mem_filter.mp g).2⟩
  by_contra! h
  let B := univ.filter fun y => v y < v x
  obtain ⟨y,j,a⟩ := B.exists_max_image v (card_pos.mp (by dsimp only [B]; omega))
  have q : B ⊆ L (v y) := fun z b => mem_filter.mpr ⟨mem_univ _,a z b⟩
  exact (mem_filter.mp j).2.not_ge (t _ (mem_filter.mpr ⟨mem_univ _,
    h.le.trans (card_le_card q)⟩))

lemma small_jump (v : Vertex n → ℝ) (m d : ℕ) (u : d ≤ 2^n)
    (t : ∀ w, (univ.filter fun x => v x = v w).card ≤ m) :
    ∃ w, d ≤ (univ.filter fun x => v x ≤ v w).card ∧
      (univ.filter fun x => v x ≤ v w).card ≤ d + m := by
  obtain ⟨w,a,b⟩ := quantile v d u
  refine ⟨w,b,?_⟩
  have g : (univ.filter fun x => v x ≤ v w) ⊆
      (univ.filter fun x => v x < v w) ∪ (univ.filter fun x => v x = v w) := by
    intro x h
    exact mem_union.mpr ((mem_filter.mp h).2.lt_or_eq.imp
      (fun z => mem_filter.mpr ⟨mem_univ _,z⟩) (fun z => mem_filter.mpr ⟨mem_univ _,z⟩))
  exact (card_le_card g).trans ((card_union_le _ _).trans (Nat.add_le_add a (t w)))

lemma middle_cut (v : Vertex 3 → ℝ) :
    ∃ S : Finset (Vertex 3), ∃ a ∈ S, ∃ b ∈ Sᶜ, S.card = 4 ∧ v a ≤ v b ∧
      (∀ x ∈ S, v x ≤ v a) ∧ (∀ y ∈ Sᶜ, v b ≤ v y) := by
  obtain ⟨w,a,b⟩ := quantile v 4 (by decide)
  have h : (univ.filter fun x => v x < v w) ⊆ (univ.filter fun x => v x ≤ v w) :=
    fun x t => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp t).2.le⟩
  obtain ⟨S,u,f,q⟩ := exists_subsuperset_card_eq h a b
  have j : Sᶜ.card = 4 := by rw [card_compl,full,q]; decide
  obtain ⟨x,i,r⟩ := S.exists_max_image v (card_pos.mp (by omega))
  obtain ⟨y,l,m⟩ := Sᶜ.exists_min_image v (card_pos.mp (by omega))
  exact ⟨S,x,i,y,l,q,(mem_filter.mp (f i)).2.trans (le_of_not_gt fun t =>
    mem_compl.mp l (u (mem_filter.mpr ⟨mem_univ _,t⟩))),r,m⟩

end
end Channel.Harper
