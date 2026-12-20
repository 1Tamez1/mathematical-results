import Proof.Primes
import Proof.Sampler

/-! A witness for a short set of active coordinates. P is the prefix.
The witness uses at most |S| of its rows, including, if needed, one
row witnessing a drop of rank from characteristic zero. -/
namespace BD
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {K : Type} [Field K]
  {A : Matrix X X ℤ} {S R P : Finset X}

def bag (A : Matrix X X ℤ) (S R : Finset X) : Finset (X → ℤ) :=
  Sᶜ.image pick ∪ R.image A

def screen (K : Type) [Field K] (A : Matrix X X ℤ) (S R : Finset X) :=
  axes K Sᶜ ⊔ rows K A R

lemma rows_bag (K : Type) [Field K] (A : Matrix X X ℤ) (S R : Finset X) :
    rows K id (bag A S R) = screen K A S R := by
  rw [bag,rows_union,rows_image,rows_image]; rfl

lemma bits_bag (b : Binary A) : IsBitSet (bag A S R) := by
  intro v hv j
  rcases mem_union.mp hv with u|u
  · obtain ⟨i,_,rfl⟩ := mem_image.mp u
    exact bit_pick _ _
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  exact b i j

lemma screen_le {V : Submodule K (X → K)} :
    screen K A S R ≤ V ↔ axes K Sᶜ ≤ V ∧ rows K A R ≤ V := sup_le_iff

lemma screen_mono (h : R ⊆ P) : screen K A S R ≤ screen K A S P :=
  sup_le_sup_left (rows_mono h) _

lemma screen_rows : rows K A R ≤ screen K A S R := le_sup_right
lemma screen_axes : axes K Sᶜ ≤ screen K A S R := le_sup_left

lemma screen_insert (K : Type) [Field K] (A : Matrix X X ℤ) (S R : Finset X) (i : X) :
    screen K A S (insert i R) = grow (screen K A S R) (vec K (A i)) := by
  rw [screen,screen,rows_insert,grow,grow,sup_assoc]

def Hidden (K : Type) [Field K] (A : Matrix X X ℤ) (S P : Finset X) :=
  ∀ i ∈ S, axis K i ∉ screen K A S P

lemma hidden_pivots (h : Hidden K A S P) (hs : S.Nonempty) :
    ∃ R ⊆ P, R.card < S.card ∧ screen K A S R = screen K A S P := by
  obtain ⟨R,hr,he,hc⟩ := pivots (axes K Sᶜ) A P
  refine ⟨R,hr,?_,he⟩
  have ht : screen K A S P < ⊤ := lt_top_iff_ne_top.mpr (by
    obtain ⟨i,hi⟩ := hs
    intro e
    exact h i hi (e.symm ▸ (Submodule.mem_top : axis K i ∈ (⊤ : Submodule K (X → K)))))
  have lt := finrank_lt_finrank_of_lt ht
  rw [finrank_top,finrank_pi,screen,← hc,axes_rank] at lt
  have := card_add_card_compl S
  omega

lemma hidden_rank_drop (b : Binary A) (h : Hidden K A S P) (nq : ¬ Hidden ℚ A S P) :
    finrank K (screen K A S P) < finrank ℚ (screen ℚ A S P) := by
  unfold Hidden at nq
  push_neg at nq
  obtain ⟨i,hi,hu⟩ := nq
  have ib : IsBitSet (insert (pick i) (bag A S P)) := by
    intro x hx j
    rcases mem_insert.mp hx with e|e
    · subst x; exact bit_pick _ _
    exact bits_bag b x e j
  have cmp := rank_lift (K:=K) id _ ib
  rw [rows_insert,rows_insert,rows_bag,rows_bag,id_eq,vec_pick,vec_pick,rank_grow (h i hi)] at cmp
  exact cmp.trans (finrank_mono (grow_le.mpr ⟨le_rfl,hu⟩))

lemma one_more (K : Type) [Field K] (_hr : R ⊆ P)
    (lt : finrank K (screen K A S R) < finrank K (screen K A S P)) :
    ∃ i ∈ P, vec K (A i) ∉ screen K A S R := by
  by_contra! h
  exact lt.not_ge (finrank_mono (screen_le.mpr ⟨screen_axes,rows_le.mpr h⟩))

/-- The extra integral witness, if needed, can be merged into the pivot set. -/
lemma support_certificate (b : Binary A) (hs : S.Nonempty) (p : Place)
    (h : Hidden (FieldAt p) A S P) :
    ∃ R ⊆ P, R.card ≤ S.card ∧ ∃ q ∈ Set.range (candidates (bag A S R)),
      Hidden (FieldAt q) A S P ∧ screen (FieldAt q) A S R = screen (FieldAt q) A S P := by
  by_cases nq : Hidden ℚ A S P
  · obtain ⟨R,hr,hc,he⟩ := hidden_pivots nq hs
    exact ⟨R,hr,hc.le,none,candidate_zero _,nq,he⟩
  cases p with
  | none => exact (nq h).elim
  | some p =>
    let F := FieldAt (some p)
    have loss := hidden_rank_drop b h nq
    obtain ⟨R,hr,hc,he⟩ := hidden_pivots h hs
    have find : ∃ T ⊆ P, T.card ≤ S.card ∧ screen F A S T = screen F A S P ∧
        finrank F (screen F A S T) < finrank ℚ (screen ℚ A S T) := by
      by_cases good : finrank F (screen F A S R) < finrank ℚ (screen ℚ A S R)
      · exact ⟨R,hr,hc.le,he,good⟩
      have l : finrank ℚ (screen ℚ A S R) < finrank ℚ (screen ℚ A S P) := by
        apply lt_of_le_of_lt (not_lt.mp good)
        exact he.symm ▸ loss
      obtain ⟨i,hi,vis⟩ := one_more ℚ hr l
      have sub : insert i R ⊆ P := insert_subset hi hr
      have eq : screen F A S (insert i R) = screen F A S P :=
        le_antisymm (screen_mono sub) (he.ge.trans (screen_mono (subset_insert _ _)))
      refine ⟨insert i R,sub,(card_insert_le _ _).trans hc,eq,?_⟩
      rw [eq,← he,screen_insert,rank_grow vis]
      have r := rank_lift (K:=F) id (bag A S R) (bits_bag b)
      rw [rows_bag,rows_bag] at r
      exact Nat.lt_succ_of_le r
    obtain ⟨T,ht,tc,te,drop⟩ := find
    refine ⟨T,ht,tc,some p,candidate_drop _ _ (bits_bag b) ?_,h,te⟩
    rwa [rows_bag,rows_bag]

/-- Every over-space with room for L pivots retains m active coordinates. -/
def Regular (A : Matrix X X ℤ) (P : Finset X) (m L : ℕ) :=
  ∀ (p : Place) (V : Submodule (FieldAt p) (X → FieldAt p)), rows (FieldAt p) A P ≤ V →
    finrank (FieldAt p) V + L ≤ Fintype.card X → m ≤ (outside V).card

lemma small_witness {m L : ℕ} (h : ¬ Regular A P m L) :
    ∃ S : Finset X, L ≤ S.card ∧ S.card < m ∧ ∃ p : Place, Hidden (FieldAt p) A S P := by
  unfold Regular at h
  push_neg at h
  obtain ⟨p,V,sub,rank,sz⟩ := h
  refine ⟨outside V,by have := outside_bound V; omega,sz,p,?_⟩
  have sv : screen (FieldAt p) A (outside V) P ≤ V := by
    apply screen_le.mpr
    refine ⟨rows_le.mpr ?_,sub⟩
    intro i hi
    rw [vec_pick]
    simpa using hi
  exact fun _ hi he => mem_outside.mp hi (sv he)

end
end BD
