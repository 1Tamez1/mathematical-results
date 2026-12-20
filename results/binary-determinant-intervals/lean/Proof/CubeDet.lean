import Proof.CubeSelect

/-! A cyclic row permutation gives the starting product of cofactors.
The chosen binary matrix is unimodular, including at the empty subset. -/
namespace BD.Cube
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [DecidableEq X] {k : ℕ} {E : Listing k} {A U : ArraySq k X} {b : X}
    {G : Masks k → Matrix X X ℤ}

lemma Template.bits (t : Template E G b A) (p : Choices E b A U) : Binary U := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  rcases p i x with e|⟨ne,rfl,e⟩
  · rw [e]; exact t.binary _ _
  rw [e,Pi.add_apply]
  by_cases h : y = x
  · subst y
    rw [t.clear _ ne _,zero_add]
    exact wire_bit _ _ _ _
  rw [wire,if_neg (show (j,y).2 ≠ x from h),add_zero]
  exact t.binary _ _

lemma choice_coeff (p : Choices E b A U)
    (i j : Masks k) (le : i ≤ j) (x y : X) :
    coeff (E.e j) (line E U i x y) = coeff (E.e j) (line E A i x y) := by
  rcases p i x with e|⟨ne,h,e⟩
  · unfold line
    simp only [e]
  have add : line E U i x y = line E A i x y +
      (fun V => wire E b (prev (2^k) i) (E.e.symm V,y)) := by
    funext V
    simp only [line,e,Pi.add_apply]
  have q : prev (2^k) i ≠ j := ((prev_lt ne).trans_le le).ne
  have split (S : Sets k) (f g : Sets k → ℤ) :
      coeff S (f+g) = coeff S f + coeff S g := by
    simp [coeff,mul_add,sum_add_distrib]
  rw [add,split,wire_coeff,if_neg q,add_zero]

def rotate (k : ℕ) (b : X) : Equiv.Perm (Masks k × X) where
  toFun x := if x.2 = b then ((prev (2^k)).symm x.1,b) else x
  invFun x := if x.2 = b then (prev (2^k) x.1,b) else x
  left_inv := by
    rintro ⟨i,a⟩
    by_cases h : a = b
    · subst a; simp
    simp [h]
  right_inv := by
    rintro ⟨i,a⟩
    by_cases h : a = b
    · subst a; simp
    simp [h]

def rotated (E : Listing k) (b : X) (A : ArraySq k X) :=
  (wired E b A).submatrix (rotate k b) id

lemma rotated_same (E : Listing k) (b : X) (A : ArraySq k X) (i : Masks k) :
    rotated E b A (i,b) = wire E b i := by
  ext j
  simp [rotated,wired,rotate]

lemma rotated_other (E : Listing k) (b : X) (A : ArraySq k X) (i : Masks k)
    {x : X} (hx : x ≠ b) : rotated E b A (i,x) = A (i,x) := by
  ext j
  simp [rotated,wired,rotate,hx]

variable [Fintype X]

theorem Template.unit_det (t : Template E G b A) (p : Choices E b A U)
    (one : ∀ i, (G i).det = 1) : U.det = 1 := by
  rw [formula E U G]
  · simp [one]
  · intro i j lt a c
    rw [choice_coeff p _ _ lt.le,t.above i j lt]
  intro i x y
  rw [choice_coeff p _ _ le_rfl,t.same]

lemma Template.rotated_det (t : Template E G b A) :
    (rotated E b A).det = ∏ i, cof (G i) b b := by
  apply formula E _ (fun i => (G i).updateRow b (pick b))
  · intro i j lt a c
    by_cases h : a = b
    · subst a
      unfold line
      simp only [rotated_same]
      rw [wire_coeff,if_neg lt.ne]
    unfold line
    simp only [rotated_other E b A i h]
    exact t.above i j lt a c
  intro i a c
  by_cases h : a = b
  · subst a
    unfold line
    simp only [rotated_same]
    rw [wire_coeff,if_pos rfl,updateRow_self]
  unfold line
  simp only [rotated_other E b A i h,updateRow_ne h]
  exact t.same i a c

theorem Template.product (t : Template E G b A) :
    |(wired E b A).det| = ∏ i, |cof (G i) b b| := by
  have e := t.rotated_det
  rw [rotated,det_permute,Int.cast_id] at e
  have u : |(↑(Equiv.Perm.sign (rotate k b)) : ℤ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (rotate k b)) with a|a <;> simp [a]
  have h := congrArg (fun z : ℤ => |z|) e
  dsimp only at h
  rw [abs_mul,u,one_mul,Finset.abs_prod] at h
  exact h

theorem large_cofactor (E : Listing k) (b : X) (G : Masks k → Matrix X X ℤ)
    (base : G 0 = 1) (bound : ∀ i, i ≠ 0 → ∀ a c, |G i a c| ≤ capacity (E.e i))
    (clear : ∀ i, i ≠ 0 → G i b b = 0) (one : ∀ i, (G i).det = 1) :
    ∃ U : ArraySq k X, Binary U ∧ U.det = 1 ∧
      ∏ i, |cof (G i) b b| ≤ 2^(2^k-1) * |cof U (0,b) (prev (2^k) 0,b)| := by
  obtain ⟨A,t⟩ := realize E G b base bound clear
  obtain ⟨U,p,q⟩ := choices E b A
  exact ⟨U,t.bits p,t.unit_det p one,by rwa [←t.product]⟩

end
end BD.Cube
