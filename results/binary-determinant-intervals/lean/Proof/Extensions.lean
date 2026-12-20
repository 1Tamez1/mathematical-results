import Proof.Column

/-! Controlled changes to the total magnitude of a source column.
The old system occurs unchanged in an upper left block. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def Rooted (v : X → ℤ) (s : X) :=
  ∃ A : Matrix X X ℤ, Binary A ∧ A.det = 1 ∧ A s = pick s ∧ A *ᵥ v = pick s

variable {v : X → ℤ} {s : X}

theorem Rooted.unit (h : Rooted v s) : v s = 1 := by
  obtain ⟨A,_,_,r,w⟩ := h
  have t := congrFun w s
  change A s ⬝ᵥ v = pick s s at t
  simpa [r,pick] using t

theorem Rooted.extend (h : Rooted v s) (R : Matrix Y X ℤ) (b : Binary R)
    (w : Y → ℤ) (eq : ∀ i, R i ⬝ᵥ v + w i = 0) :
    Rooted (Sum.elim v w) (Sum.inl s) := by
  obtain ⟨A,t,d,r,a⟩ := h
  refine ⟨fromBlocks A 0 R 1,binary_blocks t binary_zero b binary_one,?_,?_,?_⟩
  · rw [det_fromBlocks_zero₁₂,d,det_one,mul_one]
  · rw [pick_left]
    ext (i|i)
    · exact congrFun r i
    rfl
  have z : R *ᵥ v + w = 0 := funext eq
  rw [blocks_action,a,zero_mulVec,add_zero,one_mulVec,z,pick_left]

theorem Rooted.negCopies (h : Rooted v s) (j : X) (m : ℕ) :
    Rooted (Sum.elim v (fun _ : Fin m => - v j)) (Sum.inl s) := by
  apply h.extend (of fun (_ : Fin m) => pick j) (fun _ l => bit_pick _ _)
  intro i
  change pick j ⬝ᵥ v + -v j = 0
  simp [pick]

def posBit (a : ℤ) : ℤ := if 0 ≤ a then 1 else 0
def negBit (a : ℤ) : ℤ := if 0 ≤ a then 0 else 1

def posSum (v : X → ℤ) : ℤ := (posBit ∘ v) ⬝ᵥ v
def negSum (v : X → ℤ) : ℤ := -((negBit ∘ v) ⬝ᵥ v)

omit [DecidableEq X] in
lemma split_mass (v : X → ℤ) : 0 ≤ posSum v ∧ 0 ≤ negSum v ∧ posSum v + negSum v = mass v := by
  unfold posSum negSum dotProduct
  rw [← sum_neg_distrib,← sum_add_distrib]
  refine ⟨sum_nonneg (fun i _ => ?_),sum_nonneg (fun i _ => ?_),sum_congr rfl (fun i _ => ?_)⟩
  · by_cases h : 0 ≤ v i <;> simp [posBit,h]
  · by_cases h : 0 ≤ v i <;> simp [negBit,h]; omega
  by_cases h : 0 ≤ v i
  · simp [posBit,negBit,h,abs_of_nonneg h]
  simp [posBit,negBit,h,abs_of_neg (not_le.mp h)]

abbrev WithCopies (X : Type) := (X ⊕ Fin 8) ⊕ Fin 8

def copies (v : X → ℤ) (D : ℤ) : WithCopies X → ℤ :=
  Sum.elim (Sum.elim v (fun _ => -D)) (fun _ => D)

def mask (p : X → ℤ) (a b : ℤ) : WithCopies X → ℤ :=
  Sum.elim (Sum.elim p (fun _ => a)) (fun _ => b)

omit [DecidableEq X] in
lemma mask_eval (p v : X → ℤ) (a b D : ℤ) :
    mask p a b ⬝ᵥ copies v D = p ⬝ᵥ v - 8*a*D + 8*b*D := by
  simp [mask,copies,dotProduct,Fintype.sum_sum_type]
  ring

lemma Rooted.copies (h : Rooted v s) (j : X) :
    Rooted (BD.copies v (v j)) (Sum.inl (Sum.inl s)) := by
  have u := (h.negCopies j 8).negCopies (Sum.inr 0) 8
  simpa [BD.copies] using u

def balance (v : X → ℤ) (D : ℤ) : Unit ⊕ Unit → ℤ :=
  Sum.elim (fun _ => 8*D-posSum v) (fun _ => negSum v-8*D)

def adjust (v : X → ℤ) : Matrix (Unit ⊕ Unit) (WithCopies X) ℤ :=
  of (Sum.elim (fun _ => mask (posBit ∘ v) 1 0) (fun _ => mask (negBit ∘ v) 0 1))

omit [DecidableEq X] [Fintype X] in
lemma adjust_bits (v : X → ℤ) : Binary (adjust v) := by
  rintro (i|i) ((j|j)|j) <;> simp [adjust,mask,Bit,posBit,negBit] <;> omega

lemma Rooted.balance (h : Rooted v s) (j : X) :
    Rooted (Sum.elim (BD.copies v (v j)) (BD.balance v (v j)))
      (Sum.inl (Sum.inl (Sum.inl s))) := by
  apply (h.copies j).extend (adjust v) (adjust_bits _)
  rintro (i|i)
  · change mask (posBit ∘ v) 1 0 ⬝ᵥ BD.copies v (v j) + (8*v j-posSum v) = 0
    rw [mask_eval,posSum]; ring
  change mask (negBit ∘ v) 0 1 ⬝ᵥ BD.copies v (v j) + (negSum v-8*v j) = 0
  rw [mask_eval,negSum]; ring

omit [DecidableEq X] in
theorem balanced_mass (v : X → ℤ) {D : ℤ} (nn : 0 ≤ D) (small : mass v ≤ 8*D) :
    mass (Sum.elim (copies v D) (balance v D)) = 32*D := by
  obtain ⟨p,q,m⟩ := split_mass v
  have plus : 0 ≤ 8*D-posSum v := by omega
  have minus : negSum v-8*D ≤ 0 := by omega
  simp [copies,balance,mass,abs_of_nonneg nn,abs_of_nonneg plus,abs_of_nonpos minus,
    Fintype.sum_sum_type]
  unfold mass at m
  omega

theorem Rooted.total (h : Rooted v s) (j : X) (nn : 0 ≤ v j) (sm : mass v ≤ 8*v j) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (w : Y → ℤ) (a : Y),
      Fintype.card Y = Fintype.card X + 18 + r ∧ Rooted w a ∧ mass w = 32*v j + r := by
  have z := h.balance j
  let b : WithCopies X ⊕ Unit ⊕ Unit := Sum.inl (Sum.inl (Sum.inl s))
  have f := z.negCopies b r
  refine ⟨_,inferInstance,inferInstance,_,_,?_,f,?_⟩
  · simp only [WithCopies,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  rw [mass_sum,balanced_mass v nn sm]
  simp [mass,b,BD.copies,h.unit]

end
end BD

