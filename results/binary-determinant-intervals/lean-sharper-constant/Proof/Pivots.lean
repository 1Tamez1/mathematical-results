import Proof.Space

/-! Extracting a spanning subfamily over an initial subspace. The
cardinality identity also controls any other field after specialization. -/
namespace BD
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
variable {X I : Type} [Fintype X] [DecidableEq X] {K : Type} [Field K]

lemma rank_sup_le (U V : Submodule K (X → K)) :
    finrank K (U ⊔ V : Submodule K (X → K)) ≤ finrank K U + finrank K V := by
  have := finrank_sup_add_finrank_inf_eq U V
  omega

lemma pivots (V : Submodule K (X → K)) (A : I → X → ℤ) (s : Finset I) :
    ∃ r ⊆ s, V ⊔ rows K A r = V ⊔ rows K A s ∧
      finrank K V + r.card = finrank K (V ⊔ rows K A s : Submodule K (X → K)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,rfl,by rw [rows_empty,sup_bot_eq]; simp⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr,he,hc⟩ := ih
    rw [rows_insert,grow,← sup_assoc]
    by_cases h : vec K (A i) ∈ (V ⊔ rows K A s : Submodule K (X → K))
    · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)]
      exact ⟨r,hr.trans (subset_insert _ _),he,hc⟩
    refine ⟨insert i r,insert_subset_insert _ hr,?_,?_⟩
    · rw [rows_insert,grow,← sup_assoc,he]
    rw [card_insert_of_notMem (fun m => hi (hr m)),← Nat.add_assoc,hc]
    exact (rank_grow h).symm

lemma rows_image (K : Type) [Field K] (A : I → X → ℤ) (s : Finset I) :
    rows K id (s.image A) = rows K A s := by
  apply le_antisymm <;> apply rows_le.mpr
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_rows hi
  intro i hi
  exact mem_rows (A:=id) (mem_image_of_mem _ hi)

lemma rows_union [DecidableEq I] (K : Type) [Field K] (A : I → X → ℤ) (s t : Finset I) :
    rows K A (s ∪ t) = rows K A s ⊔ rows K A t := by
  simp only [rows,coe_union,Set.image_union,span_union]

def axes (K : Type) [Field K] (s : Finset X) := rows K pick s

@[simp] lemma vec_pick (i : X) : vec K (pick i) = axis K i := by simp [pick]

lemma axis_mem {s : Finset X} {i : X} (hi : i ∈ s) : axis K i ∈ axes K s := by
  rw [← vec_pick]; exact mem_rows hi

lemma axes_all : axes K (univ : Finset X) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun K X).span_eq]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  exact axis_mem (mem_univ i)

lemma axes_rank (s : Finset X) : finrank K (axes K s) = s.card := by
  have e : (axes K s ⊔ axes K sᶜ : Submodule K (X → K)) = ⊤ := by
    rw [axes,axes,← rows_union,Finset.union_compl]
    exact axes_all
  have h := rank_sup_le (axes K s) (axes K sᶜ)
  rw [e,finrank_top,finrank_pi] at h
  have r : finrank K (axes K s) ≤ s.card := rows_rank_le _ _
  have t : finrank K (axes K sᶜ) ≤ (sᶜ : Finset X).card := rows_rank_le _ _
  have := card_add_card_compl s
  omega

def over (K : Type) [Field K] (A : Matrix I X ℤ) : Matrix I X K := A.map (Int.castRingHom K)

lemma rank_over [Fintype I] (K : Type) [Field K] (A : Matrix I X ℤ) :
    (over K A).rank = finrank K (rows K A univ) := by
  rw [rank_eq_finrank_span_row,rows,coe_univ,Set.image_univ]
  rfl

lemma det_over (K : Type) [Field K] (A : Matrix X X ℤ) :
    (over K A).det = (A.det : K) := ((Int.castRingHom K).map_det A).symm

lemma det_iff_rank (A : Matrix X X K) : A.det ≠ 0 ↔ A.rank = Fintype.card X := by
  constructor
  · intro h
    exact rank_of_isUnit _ ((A.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr h))
  intro h
  rw [rank_eq_finrank_span_cols] at h
  have full : LinearMap.range A.mulVecLin = ⊤ := by
    rw [range_mulVecLin]
    exact eq_top_of_finrank_eq (h.trans (finrank_pi _).symm)
  have surj := LinearMap.range_eq_top.mp full
  have inj := (LinearMap.injective_iff_surjective (f:=A.mulVecLin)).mpr surj
  exact isUnit_iff_ne_zero.mp ((A.isUnit_iff_isUnit_det).mp (mulVec_injective_iff_isUnit.mp inj))

lemma integer_det_test (K : Type) [Field K] (A : Matrix X X ℤ) :
    (A.det : K) ≠ 0 ↔ finrank K (rows K A univ) = Fintype.card X := by
  rw [← det_over K,det_iff_rank,rank_over]

/-- A binary square test matrix detects every strict rank drop from the
reference field, with no restriction on the number of input rows. -/
theorem detecting_det (K : Type) [Field K] (A : I → X → ℤ) (s : Finset I)
    (b : ∀ i ∈ s, ∀ j, Bit (A i j)) :
    ∃ B : Matrix X X ℤ, Binary B ∧ (B.det : K) ≠ 0 ∧
      ∀ (F : Type) [Field F], finrank F (rows F A s) < finrank K (rows K A s) →
        (B.det : F) = 0 := by
  obtain ⟨r,hr,re,rc⟩ := pivots (⊥ : Submodule K (X → K)) A s
  rw [bot_sup_eq,bot_sup_eq] at re
  rw [finrank_bot,zero_add,bot_sup_eq] at rc
  obtain ⟨t,_,te,tc⟩ := pivots (rows K A s) pick univ
  have top : rows K (pick (X:=X)) univ = ⊤ := axes_all
  rw [top,sup_top_eq] at te
  rw [top,sup_top_eq,finrank_top,finrank_pi] at tc
  let R := r.image A ∪ t.image pick
  have sp (F : Type) [Field F] : rows F id R = rows F A r ⊔ rows F pick t := by
    unfold R; rw [rows_union,rows_image,rows_image]
  have v : rows K id R = ⊤ := by rw [sp,re,te]
  have low := rows_rank_le (K:=K) id R
  rw [v,finrank_top,finrank_pi] at low
  have up : R.card ≤ r.card + t.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  let e : X ≃ R := Fintype.equivOfCardEq (by rw [Fintype.card_coe]; omega)
  let B : Matrix X X ℤ := of fun i => (e i).val
  have key (F : Type) [Field F] : rows F B univ = rows F id R := by
    apply le_antisymm <;> apply rows_le.mpr
    · intro i _
      exact mem_rows (A:=id) (e i).property
    intro x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    have bi : B i = x := congrArg Subtype.val hi
    change vec F x ∈ _
    rw [← bi]; exact mem_rows (mem_univ _)
  refine ⟨B,?_,?_,?_⟩
  · intro i j
    have u : B i ∈ R := (e i).property
    rcases mem_union.mp u with u | u
    · obtain ⟨l,hl,eq⟩ := mem_image.mp u
      rw [← eq]; exact b l (hr hl) j
    obtain ⟨l,_,eq⟩ := mem_image.mp u
    rw [← eq]; exact bit_pick _ _
  · rw [integer_det_test,key,v,finrank_top,finrank_pi]
  intro F _ lt
  by_contra hn
  have rr := (integer_det_test F B).mp hn
  rw [key,sp] at rr
  have line := rank_sup_le (rows F A r) (rows F pick t)
  rw [rr] at line
  have rs := finrank_mono (rows_mono (K:=F) (A:=A) hr)
  have bd := rows_rank_le (K:=F) pick t
  omega

end
end BD
