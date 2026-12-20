import Proof.Rounding

/-! Integer-target variants of the two concluding lemmas of
Presentation/Border.lean and the identity extension in Capacity.lean.
The original modules remain unchanged. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {M : Matrix X X ℤ}
    {s z : X} {D : ℤ} {R C : Finset X} {n m k : ℕ}

lemma entry_of_witness (w : Witness M s z D) (size : Fintype.card X = n) : Entry n D := by
  let e := Fintype.equivOfCardEq (show Fintype.card X = Fintype.card (Fin n) by simp [size])
  have u := witness_reindex e w
  exact ⟨_,_,_,u.binary,u.det,u.entry,replace_binary u,replace_value u⟩

lemma Entry.pad (r : Entry n D) (u : n ≤ m) : Entry m D := by
  obtain ⟨A,a,j,b,v,h,_⟩ := r
  let Y := Fin (m-n)
  let U := fromBlocks A (0 : Matrix (Fin n) Y ℤ) 0 (1 : Matrix Y Y ℤ)
  have act : A *ᵥ ((A⁻¹).col a) = pick a := by
    rw [← mulVec_single_one,mulVec_mulVec,A.mul_nonsing_inv (by rw [v]; exact isUnit_one),
      one_mulVec]
    rfl
  have c : Witness U (Sum.inl a) (Sum.inl j) D := by
    apply inverse_witness (w:=Sum.elim ((A⁻¹).col a) 0)
    · exact binary_blocks b binary_zero binary_zero binary_one
    · unfold U; rw [det_fromBlocks_zero₁₂,v,det_one,mul_one]
    · unfold U
      rw [blocks_action,act,zero_mulVec,zero_mulVec,add_zero,one_mulVec,add_zero,pick_left]
    exact h
  exact entry_of_witness c (by simp [Y]; omega)

lemma signed_remove (b : Border M R C k) (h : Drives M s z D) (ne : C.Nonempty) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (A : Matrix T T ℤ)
        (a w : T) (F G : Finset T),
      Fintype.card T = 2+2*k+Fintype.card X ∧ F.card+G.card+1=R.card+C.card ∧
        Border A F G k ∧ Drives A a w D := by
  obtain ⟨j,hj⟩ := ne
  obtain ⟨Y,f,d,sz,A,x,a,ab,det,src,cov⟩ := bank k
  have chooseRows (i : X) : Covers x (-M i j) := by
    have v := abs_le.mp (b.bound i j)
    exact cov _ (by omega) (by omega)
  choose rows rb rv using chooseRows
  let W : Matrix X Y ℤ := of rows
  have wb : Binary W := rb
  refine ⟨Y ⊕ X,inferInstance,inferInstance,_,Sum.inr s,Sum.inr z,_,_,?_,?_,
    retain_border (a:=a) j ab wb b,carry_drives _ _ _ _ det ?_⟩
  · simp [sz]
  · simp only [card_map,card_erase_of_mem hj]
    have := card_pos.mpr (show C.Nonempty from ⟨j,hj⟩)
    omega
  rw [recover_column (M:=M) j det src W rv]
  exact h

theorem signed_digits (b : Border M R C k) (h : Drives M s z D) :
    Entry ((R.card+C.card)*(2+2*k)+Fintype.card X) D := by
  generalize total : R.card+C.card = n
  induction n generalizing X with
  | zero =>
    have bits : Binary M := by
      have u : R = ∅ := card_eq_zero.mp (by omega)
      have v : C = ∅ := card_eq_zero.mp (by omega)
      exact fun i j => b.bits i j (by simp [u]) (by simp [v])
    have w := h.witness bits
    exact entry_of_witness w (by simp)
  | succ n ih =>
    by_cases ne : C.Nonempty
    · obtain ⟨T,f,d,A,a,w,F,G,sz,u,b',h'⟩ := signed_remove b h ne
      have v := ih b' h' (by omega)
      rwa [sz,← add_assoc,← Nat.succ_mul] at v
    have full : R.Nonempty := by
      have : C = ∅ := not_nonempty_iff_eq_empty.mp ne
      exact card_pos.mp (by simp [this] at total; omega)
    obtain ⟨T,f,d,A,a,w,F,G,sz,u,b',h'⟩ := signed_remove b.transpose h.transpose full
    have v := ih b'.transpose h'.transpose (by omega)
    rwa [sz,← add_assoc,← Nat.succ_mul] at v

end
end BD
