import Proof.Adjoin

/-! Digit-bank coding for square matrices with no invertibility assumption.
The restriction map on kernels is injective over every prime field. -/
namespace BD
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Type} [Field K]

lemma defect_ker (M : Matrix X X ℤ) (p : Nat.Primes) : defect M p =
    finrank (PF p) (LinearMap.ker (over (PF p) M).mulVecLin) := by
  have t := (over (PF p) M).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at t
  unfold defect
  rw [← t]
  change finrank (PF p) (LinearMap.range (over (PF p) M).mulVecLin) + _ -
    finrank (PF p) (LinearMap.range (over (PF p) M).mulVecLin) = _
  exact Nat.add_sub_cancel_left _ _

lemma schur_ker (A : Matrix Y Y K) (B : Matrix Y X K) (C : Matrix X Y K)
    (D : Matrix X X K) (J : Matrix Y X K) (u : A.det ≠ 0) (e : A * J = B) :
    finrank K (LinearMap.ker (fromBlocks A B C D).mulVecLin) ≤
      finrank K (LinearMap.ker (D-C*J).mulVecLin) := by
  let V := LinearMap.ker (fromBlocks A B C D).mulVecLin
  have act (z : V) : z.val ∘ Sum.inl = -(J *ᵥ (z.val ∘ Sum.inr)) ∧
      (D-C*J) *ᵥ (z.val ∘ Sum.inr) = 0 := by
    have hz : fromBlocks A B C D *ᵥ z.val = 0 := z.property
    rw [fromBlocks_mulVec] at hz
    have l := congrArg (fun v => v ∘ Sum.inl) hz
    have r := congrArg (fun v => v ∘ Sum.inr) hz
    simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,Pi.zero_comp] at l r
    have inj := (mulVec_injective_iff_isUnit (A:=A)).mpr
      ((A.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr u))
    have lhs : z.val ∘ Sum.inl = -(J *ᵥ (z.val ∘ Sum.inr)) := by
      apply inj
      rw [mulVec_neg,mulVec_mulVec,e]
      exact eq_neg_of_add_eq_zero_left l
    refine ⟨lhs,?_⟩
    rw [lhs,mulVec_neg,mulVec_mulVec,neg_add_eq_sub] at r
    rw [sub_mulVec]; exact r
  let f : V →ₗ[K] LinearMap.ker (D-C*J).mulVecLin :=
    LinearMap.codRestrict _ ((LinearMap.funLeft K K Sum.inr).comp V.subtype) (fun z => (act z).2)
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  intro x y he
  have eq : x.val ∘ Sum.inr = y.val ∘ Sum.inr := congrArg Subtype.val he
  have l : x.val ∘ Sum.inl = y.val ∘ Sum.inl := by rw [(act x).1,(act y).1,eq]
  apply Subtype.ext
  funext i
  cases i with
  | inl i => exact congrFun l i
  | inr i => exact congrFun eq i

lemma schur_defect (A : Matrix Y Y ℤ) (B : Matrix Y X ℤ) (C : Matrix X Y ℤ)
    (D : Matrix X X ℤ) (u : A.det = 1) (p : Nat.Primes) :
    defect (fromBlocks A B C D) p ≤ defect (D-C*(A⁻¹*B)) p := by
  let F := PF p
  have e : over F A * over F (A⁻¹ * B) = over F B := by
    unfold over
    rw [← Matrix.map_mul,← Matrix.mul_assoc,
      A.mul_nonsing_inv (by rw [u]; exact isUnit_one),Matrix.one_mul]
  have z : (over F A).det ≠ 0 := by rw [det_over,u]; simp
  have g : over F (fromBlocks A B C D) =
      fromBlocks (over F A) (over F B) (over F C) (over F D) := by
    ext (i|i) (j|j) <;> rfl
  have h : over F (D-C*(A⁻¹*B)) = over F D - over F C * over F (A⁻¹*B) := by
    unfold over
    rw [Matrix.map_sub _ (Int.castRingHom F).map_sub,Matrix.map_mul]
  rw [defect_ker,defect_ker,g,h]
  exact schur_ker _ _ _ _ _ z e

lemma defect_transpose (M : Matrix X X ℤ) (p : Nat.Primes) : defect Mᵀ p = defect M p := by
  unfold defect
  exact congrArg (Fintype.card X - ·) (rank_transpose (over (PF p) M))

variable {M : Matrix X X ℤ} {R C : Finset X} {k : ℕ}

lemma code_column (b : Border M R C k) (ne : C.Nonempty) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (A : Matrix T T ℤ) (F G : Finset T),
      Fintype.card T = 2+2*k+Fintype.card X ∧ F.card+G.card+1=R.card+C.card ∧
      Border A F G k ∧ A.det = M.det ∧ ∀ p, defect A p ≤ defect M p := by
  obtain ⟨j,hj⟩ := ne
  obtain ⟨Y,f,d,sz,A,x,a,ab,det,src,cov⟩ := bank k
  have chooseRows (i : X) : Covers x (-M i j) := by
    have v := abs_le.mp (b.bound i j)
    exact cov _ (by omega) (by omega)
  choose rows' rb rv using chooseRows
  let W : Matrix X Y ℤ := of rows'
  have wb : Binary W := rb
  refine ⟨Y ⊕ X,inferInstance,inferInstance,_,_,_,?_,?_,
    retain_border (a:=a) j ab wb b,?_,?_⟩
  · simp [sz]
  · simp only [card_map,card_erase_of_mem hj]
    have := card_pos.mpr (show C.Nonempty from ⟨j,hj⟩)
    omega
  · letI : Invertible A := invertibleOfIsUnitDet A (by rw [det]; exact isUnit_one)
    rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv,det,one_mul,Matrix.mul_assoc,
      recover_column (M:=M) j det src W rv]
  intro p
  apply (schur_defect _ _ _ _ det p).trans
  rw [recover_column (M:=M) j det src W rv]

theorem code_square (b : Border M R C k) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (A : Matrix T T ℤ),
      Fintype.card T = (R.card+C.card)*(2+2*k)+Fintype.card X ∧
      Binary A ∧ A.det = M.det ∧ ∀ p, defect A p ≤ defect M p := by
  generalize total : R.card+C.card = n
  induction n generalizing X with
  | zero =>
    have u : R = ∅ := card_eq_zero.mp (by omega)
    have v : C = ∅ := card_eq_zero.mp (by omega)
    exact ⟨X,inferInstance,inferInstance,M,by simp,
      fun i j => b.bits i j (by simp [u]) (by simp [v]),rfl,fun _ => le_rfl⟩
  | succ n ih =>
    by_cases ne : C.Nonempty
    · obtain ⟨T,_,_,A,F,G,sz,e,b',de,lo⟩ := code_column b ne
      obtain ⟨Y,_,_,B,c,bb,d,l⟩ := ih b' (by omega)
      exact ⟨Y,inferInstance,inferInstance,B,by rw [c,sz]; ring,
        bb,d.trans de,fun p => (l p).trans (lo p)⟩
    have nr : R.Nonempty := by
      have : C = ∅ := not_nonempty_iff_eq_empty.mp ne
      exact card_pos.mp (by simp [this] at total; omega)
    obtain ⟨T,_,_,A,F,G,sz,e,b',de,lo⟩ := code_column b.transpose nr
    obtain ⟨Y,_,_,B,c,bb,d,l⟩ := ih b' (by omega)
    refine ⟨Y,inferInstance,inferInstance,B,by rw [c,sz]; ring,bb,
      d.trans (de.trans (det_transpose _)),?_⟩
    intro p
    exact (l p).trans ((lo p).trans (defect_transpose _ _).le)

end
end BD
