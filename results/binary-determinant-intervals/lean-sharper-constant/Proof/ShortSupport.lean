import Proof.Failures

/-! No medium-sized hidden set implies the union of supports of ALL
short relations has size < L. The dimension formulation alone implies
the spread condition used at later rows. -/
namespace BD
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {X K : Type} [DecidableEq X] [Fintype X] [Field K]
  {A : Matrix X X ℤ} {P S T : Finset X} {m L : ℕ}

def unseen (A : Matrix X X ℤ) (P : Finset X) (m L : ℕ) :=
  ∃ S : Finset X, L ≤ S.card ∧ S.card < m ∧ ∃ q : Place, Hidden (FieldAt q) A S P

lemma hidden_union (s : Hidden K A S P) (t : Hidden K A T P) : Hidden K A (S ∪ T) P := by
  intro i hi
  rcases mem_union.mp hi with a|a
  · have le : screen K A (S ∪ T) P ≤ screen K A S P :=
      sup_le_sup (rows_mono (show (S ∪ T)ᶜ ⊆ Sᶜ from fun _ hi => mem_compl.mpr (fun z => mem_compl.mp hi (mem_union_left _ z)))) le_rfl
    exact fun h => s i a (le h)
  have le : screen K A (S ∪ T) P ≤ screen K A T P :=
    sup_le_sup (rows_mono (show (S ∪ T)ᶜ ⊆ Tᶜ from fun _ hi => mem_compl.mpr (fun z => mem_compl.mp hi (mem_union_right _ z)))) le_rfl
  exact fun h => t i a (le h)

lemma hidden_union_small (h : ¬ unseen A P m L) (size : 2*L ≤ m) (pos : 0 < L)
    (q : Place) :
    ∃ S : Finset X, S.card < L ∧ ∀ T : Finset X, T.card < m →
      Hidden (FieldAt q) A T P → T ⊆ S := by
  let U := univ.filter fun T : Finset X => T.card < m ∧ Hidden (FieldAt q) A T P
  have sm (T : Finset X) (ht : T ∈ U) : T.card < L :=
    lt_of_not_ge fun a => h ⟨T,a,(mem_filter.mp ht).2.1,q,(mem_filter.mp ht).2.2⟩
  have empty : (∅ : Finset X) ∈ U := mem_filter.mpr ⟨mem_univ _,by simp; omega,by simp [Hidden]⟩
  obtain ⟨S,hs,hh⟩ := exists_max_image U Finset.card ⟨∅,empty⟩
  refine ⟨S,sm S hs,?_⟩
  intro T ht hid
  have t := sm T (mem_filter.mpr ⟨mem_univ _,ht,hid⟩)
  have g : S ∪ T ∈ U := mem_filter.mpr ⟨mem_univ _,by
    have := sm S hs
    have := card_union_le S T
    omega, hidden_union (mem_filter.mp hs).2.2 hid⟩
  have eq := eq_of_subset_of_card_le subset_union_left (hh _ g)
  exact (union_eq_left.mp eq.symm)

def supp (v : X → K) := univ.filter fun i => v i ≠ 0

def orth (v : X → K) : Submodule K (X → K) where
  carrier := {u | u ⬝ᵥ v = 0}
  add_mem' := by
    intro x y hx hy
    change x ⬝ᵥ v = 0 at hx
    change y ⬝ᵥ v = 0 at hy
    change (x+y) ⬝ᵥ v = 0
    rw [add_dotProduct,hx,hy,zero_add]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    change x ⬝ᵥ v = 0 at hx
    change (c • x) ⬝ᵥ v = 0
    rw [smul_dotProduct,hx,smul_zero]

def relation (K : Type) [Field K] (A : Matrix X X ℤ) (P : Finset X) (v : X → K) :=
  ∀ i ∈ P, vec K (A i) ⬝ᵥ v = 0

def shortSpan (K : Type) [Field K] (A : Matrix X X ℤ) (P : Finset X) (m : ℕ) :=
  span K {v | relation K A P v ∧ (supp v).card < m}

def FewShort (A : Matrix X X ℤ) (P : Finset X) (m L : ℕ) :=
  ∀ p : Nat.Primes, finrank (PF p) (shortSpan (PF p) A P m) < L

lemma hidden_support {v : X → K} (h : relation K A P v) : Hidden K A (supp v) P := by
  have le : screen K A (supp v) P ≤ orth v := by
    apply screen_le.mpr
    refine ⟨rows_le.mpr ?_,rows_le.mpr h⟩
    intro i hi
    rw [vec_pick]
    change Pi.single i 1 ⬝ᵥ v = 0
    simpa [supp,single_dotProduct] using hi
  intro i hi e
  have z : Pi.single i 1 ⬝ᵥ v = 0 := le e
  exact (mem_filter.mp hi).2 (by simpa [single_dotProduct] using z)

lemma axes_of_support {v : X → K} (hs : supp v ⊆ S) : v ∈ axes K S := by
  have eq : (∑ i ∈ S, v i • axis K i) = v := by
    ext j
    by_cases hj : j ∈ S
    · simp [Finset.sum_apply,axis,Pi.single_apply,hj]
    have z : v j = 0 := by
      by_contra hn
      exact hj (hs (mem_filter.mpr ⟨mem_univ _,hn⟩))
    simp [Finset.sum_apply,axis,Pi.single_apply,hj,z]
  rw [←eq]; exact sum_mem fun i hi => (axes K S).smul_mem _ (axis_mem hi)

lemma fewShort_of_no_unseen (h : ¬ unseen A P m L) (size : 2*L ≤ m) (pos : 0 < L) :
    FewShort A P m L := by
  intro p
  obtain ⟨S,hs,hS⟩ := hidden_union_small h size pos (some p)
  apply lt_of_le_of_lt _ hs
  rw [←axes_rank (K:=PF p) S]
  apply finrank_mono
  apply span_le.mpr
  intro v hv
  exact axes_of_support (hS _ hv.2 (hidden_support hv.1))

lemma active_of_few (p : Nat.Primes) (h : FewShort A P m L)
    (W : Submodule (PF p) (X → PF p)) (sub : rows (PF p) A P ≤ W)
    (room : finrank (PF p) W + L ≤ Fintype.card X) :
    m ≤ (outside W).card := by
  let K := PF p
  let B := Module.finBasis K W
  let C : Matrix (Fin (finrank K W)) X K := of fun i => (B i).val
  by_contra! no
  have le : LinearMap.ker C.mulVecLin ≤ shortSpan K A P m := by
    intro v hv
    have ort : W ≤ orth v := by
      intro w hw
      have q : Submodule.span K (Set.range B) ≤ (orth v).comap W.subtype := by
        apply span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact congrFun (LinearMap.mem_ker.mp hv) i
      rw [B.span_eq] at q
      exact q (show (⟨w,hw⟩ : W) ∈ (⊤ : Submodule K W) from Submodule.mem_top)
    apply subset_span
    refine ⟨rows_le.mp (sub.trans ort),lt_of_le_of_lt (card_le_card ?_) no⟩
    intro i hi
    apply mem_outside.mpr
    intro yes
    have z : Pi.single i 1 ⬝ᵥ v = 0 := ort yes
    exact (mem_filter.mp hi).2 (by simpa [single_dotProduct] using z)
  have u := (finrank_mono le).trans_lt (h p)
  have rank := C.rank_le_card_height
  rw [Fintype.card_fin] at rank
  have eq := C.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at eq
  change finrank K (LinearMap.range C.mulVecLin) ≤ finrank K W at rank
  change finrank K W + L ≤ _ at room
  omega

end
end BD
