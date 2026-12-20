import Constants.Banks

/-! Local coding costs. An exceptional entry may be covered by either
of its two lines. Always remove a line covering an entry of greatest
remaining absolute value. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {B : Matrix Y Y ℤ} {C : Matrix Z Z ℤ} {f : X → Y} {g : Y → Z}

def Fits (k : ℕ) (t : ℤ) := ∃ H, Codec H k ∧ |t| ≤ (H:ℤ)

def Labeled (M : Matrix X X ℤ) (r c : X → ℕ) :=
  ∀ i j, ¬Bit (M i j) → Fits (r i) (M i j) ∨ Fits (c j) (M i j)

def budget (r c : X → ℕ) := (∑ i, r i) + ∑ i, c i

lemma Labeled.flip {r c : X → ℕ} (h : Labeled A r c) : Labeled Aᵀ c r :=
  fun i j ne => (h j i ne).symm

lemma take_line {r c : X → ℕ} (label : Labeled A r c) (j : X) {H : ℕ}
    (codec : Codec H (c j)) (big : ∀ i, ¬Bit (A i j) → |A i j| ≤ (H:ℤ)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ) (f : X → Y)
      (u v : Y → ℕ), Transport A B f ∧ Labeled B u v ∧
        budget u v < budget r c ∧ Fintype.card Y + budget u v = Fintype.card X + budget r c := by
  obtain ⟨Y,fi,de,D,x,a,sz,pos,bd,det,act,ab,cov⟩ := codec
  have chooseRows (i : X) : ∃ t : ℤ, Bit t ∧ Presentation.DetRange.Covers x (t-A i j) := by
    by_cases h : Bit (A i j)
    · exact ⟨A i j,h,fun _ => 0,fun _ => zero_bit,by simp⟩
    exact cov _ (big _ h)
  choose b bb w wb e using chooseRows
  let W : Matrix X Y ℤ := of w
  let N := A.updateCol j b
  let M := fromBlocks D (feed a j) W N
  let u := Sum.elim (fun _ : Y => 0) r
  let v := Sum.elim (fun _ : Y => 0) (Function.update c j 0)
  have reduced : N-W*(D⁻¹*feed a j) = A := by
    ext i l
    by_cases h : l = j
    · subst l
      simp only [sub_apply,N,updateCol_apply,if_true,mul_apply (M:=W),
        feed_inverse j det act, W,of_apply,e]
      ring
    simp only [sub_apply,N,updateCol_apply,if_neg h,mul_apply (M:=W),
      feed_inverse j det act,mul_zero,sum_const_zero,sub_zero]
  have pay : budget u v + c j = budget r c := by
    simp only [budget,u,v,Fintype.sum_sum_type,Sum.elim_inr,Sum.elim_inl,
      sum_const_zero,zero_add]
    rw [add_assoc]
    congr 1
    rw [← add_sum_erase _ _ (mem_univ j),Function.update_self,zero_add,add_comm]
    conv_rhs => rw [← add_sum_erase _ _ (mem_univ j)]
    exact congrArg (c j + ·) (sum_congr rfl fun i hi =>
      Function.update_of_ne (mem_erase.mp hi).1 _ _)
  refine ⟨Y ⊕ X,inferInstance,inferInstance,M,Sum.inr,u,v,
    transport_recover _ _ _ _ det reduced,?_,by omega,?_⟩
  · rintro (i|i) (l|l) ne
    · exact (ne (bd _ _)).elim
    · exact (ne (feed_bits ab j _ _)).elim
    · exact (ne (wb i l)).elim
    change ¬Bit (N i l) at ne
    change Fits (r i) (N i l) ∨ Fits (Function.update c j 0 l) (N i l)
    by_cases h : l = j
    · subst l
      exact (ne (by simp [N,bb])).elim
    simp only [N,updateCol_apply,if_neg h,Function.update_of_ne h] at ne ⊢
    exact label i l ne
  rw [Fintype.card_sum]; omega

lemma peel {r c : X → ℕ} (label : Labeled A r c) (non : ¬Binary A) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ) (f : X → Y)
      (u v : Y → ℕ), Transport A B f ∧ Labeled B u v ∧
        budget u v < budget r c ∧ Fintype.card Y + budget u v = Fintype.card X + budget r c := by
  let S := univ.filter fun p : X × X => ¬Bit (A p.1 p.2)
  have ne : S.Nonempty := by
    unfold Binary at non
    push Not at non
    obtain ⟨i,j,h⟩ := non
    exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨⟨i,j⟩,hp,big⟩ := exists_max_image S (fun p => |A p.1 p.2|) ne
  rcases label i j (mem_filter.mp hp).2 with ⟨H,z,mx⟩|⟨H,z,mx⟩
  · have g (k) (nk : ¬Bit (Aᵀ k i)) : |Aᵀ k i| ≤ (H:ℤ) :=
      (big (i,k) (mem_filter.mpr ⟨mem_univ _,nk⟩)).trans mx
    obtain ⟨Y,fi,de,B,f,u,v,t,l,h,sz⟩ := take_line label.flip i z g
    refine ⟨Y,fi,de,Bᵀ,f,v,u,by simpa using t.flip,l.flip,?_,?_⟩ <;>
      unfold budget at * <;> omega
  exact take_line label j z fun k nk =>
    (big (k,j) (mem_filter.mpr ⟨mem_univ _,nk⟩)).trans mx

theorem encode {r c : X → ℕ} (h : Labeled A r c) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ) (f : X → Y),
      Fintype.card X ≤ Fintype.card Y ∧ Fintype.card Y ≤ Fintype.card X + budget r c ∧ Binary B ∧ Transport A B f := by
  generalize eq : budget r c = n
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases b : Binary A
    · exact ⟨X,inferInstance,inferInstance,A,id,le_rfl,by omega,b,Transport.self A⟩
    obtain ⟨Y,fi,de,B,f,u,v,t,l,g,sz⟩ := peel h b
    obtain ⟨Z,fi',de',C,k,lc,sc,bc,t'⟩ := ih _ (g.trans_eq eq) l rfl
    exact ⟨Z,fi',de',C,k ∘ f,by omega,by omega,bc,t.comp t'⟩

end
end BD.Optim
