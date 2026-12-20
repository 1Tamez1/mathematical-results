import Proof.CubeTemplate

/-! Each decision replaces a row by either a fixed row or its sum with
the old row. Half the absolute determinant can always be retained. -/
namespace BD.Cube
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [DecidableEq X] {k : ℕ} {E : Listing k} {A : ArraySq k X} {b : X}
    {G : Masks k → Matrix X X ℤ}

lemma decide_row [Fintype X] (U : Matrix X X ℤ) (i : X) (x : X → ℤ) :
    ∃ r : X → ℤ, (r = x ∨ r = x + U i) ∧ |U.det| ≤ 2*|(U.updateRow i r).det| := by
  by_cases yes : |U.det| ≤ 2*|(U.updateRow i x).det|
  · exact ⟨x,Or.inl rfl,yes⟩
  refine ⟨x+U i,Or.inr rfl,?_⟩
  have eq : (U.updateRow i (x+U i)).det - (U.updateRow i x).det = U.det := by
    rw [det_updateRow_add,updateRow_eq_self,add_sub_cancel_left]
  have low := abs_sub (U.updateRow i (x+U i)).det (U.updateRow i x).det
  rw [eq] at low
  omega

theorem decide_rows [Fintype X] (B N : Matrix X X ℤ) (s : Finset X) :
    ∃ U : Matrix X X ℤ, (∀ i ∈ s, U i = B i ∨ U i = B i + N i) ∧
      (∀ i ∉ s, U i = N i) ∧ |N.det| ≤ 2^s.card * |U.det| := by
  induction s using Finset.induction_on with
  | empty => exact ⟨N,by simp,fun _ _ => rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨U,yes,no,prior⟩ := ih
    obtain ⟨v,p,t⟩ := decide_row U i (B i)
    rw [no _ hi] at p
    refine ⟨U.updateRow i v,?_,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with e|e
      · subst a; rwa [updateRow_self]
      rw [updateRow_ne (show a ≠ i by rintro rfl; contradiction)]
      exact yes _ e
    · intro a ha
      simp only [mem_insert,not_or] at ha
      rw [updateRow_ne ha.1,no _ ha.2]
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
    exact prior.trans (mul_le_mul_of_nonneg_left t (by positivity))

def wired (E : Listing k) (b : X) (A : ArraySq k X) : ArraySq k X :=
  of (fun x => if x.2 = b then wire E b (prev (2^k) x.1) else A x)

def Choices (E : Listing k) (b : X) (A U : ArraySq k X) :=
  ∀ i x, U (i,x) = A (i,x) ∨ (i ≠ 0 ∧ x = b ∧
    U (i,x) = A (i,x) + wire E b (prev (2^k) i))

lemma choices [Fintype X] (E : Listing k) (b : X) (A : ArraySq k X) :
    ∃ U, Choices E b A U ∧
      |(wired E b A).det| ≤ 2^(2^k-1) * |cof U (0,b) (prev (2^k) 0,b)| := by
  let f : Masks k ↪ (Masks k × X) := ⟨fun i => (i,b),fun i j e => congrArg Prod.fst e⟩
  let S := (univ.erase (0 : Masks k)).map f
  have spec (i : Masks k) (x : X) : (i,x) ∈ S ↔ i ≠ 0 ∧ x = b := by
    by_cases h : x = b
    · subst x; simp [S,f]
    simp [S,f,h,Ne.symm h]
  have sz : S.card = 2^k-1 := by
    rw [show S = _ from rfl,card_map,card_erase_of_mem (mem_univ _),card_univ,
       Fintype.card_fin]
  obtain ⟨V,y,n,d⟩ := decide_rows A (wired E b A) S
  refine ⟨V.updateRow (0,b) (A (0,b)),?_,?_⟩
  · intro i x
    by_cases e : (i,x) = (0,b)
    · exact Or.inl (by rw [e,updateRow_self])
    rw [updateRow_ne e]
    by_cases m : (i,x) ∈ S
    · obtain ⟨hi,hx⟩ := (spec _ _).mp m
      have u : wired E b A (i,x) = wire E b (prev (2^k) i) := if_pos hx
      exact (y _ m).imp_right fun hy => ⟨hi,hx,by rwa [u] at hy⟩
    have ne : x ≠ b := by
      intro hx
      subst x
      exact m ((spec i b).mpr ⟨fun t => e (by rw [t]),rfl⟩)
    exact Or.inl ((n _ m).trans (if_neg ne))
  have p : V (0,b) = pick (prev (2^k) 0,b) := by
    rw [n _ (by simp [spec])]
    exact (show wired E b A (0,b) = wire E b (prev (2^k) 0) from if_pos rfl).trans
      (wire_last E b)
  rw [cof,updateRow_idem,←p,updateRow_eq_self,←sz]
  exact d

end
end BD.Cube
