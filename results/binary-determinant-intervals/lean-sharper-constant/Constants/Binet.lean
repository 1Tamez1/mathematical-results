import Constants.Laplace

/-! Sum of squared maximal minors by expanding a Schur complement. -/
namespace BD.Optim.Minors
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s t : Finset X} {k n m : ℕ}

lemma offdiag (C : Matrix X X ℤ) :
    (fromBlocks 0 Cᵀ (-C) 0).det = C.det^2 := by
  let I : Matrix X X ℤ := 1
  let U := fromBlocks I I 0 I
  let V := fromBlocks I 0 (-I) I
  have du : U.det = 1 := by rw [show U = _ from rfl,det_fromBlocks_zero₂₁];simp [I]
  have dv : V.det = 1 := by rw [show V = _ from rfl,det_fromBlocks_zero₁₂];simp [I]
  have e : fromBlocks 0 Cᵀ (-C) 0 =
      fromBlocks Cᵀ 0 0 C * (U * V * U) := by
    simp [U,V,I,fromBlocks_multiply]
  rw [e,det_mul,det_mul,det_mul,du,dv,det_fromBlocks_zero₂₁,det_transpose,sq]
  simp

def auxiliary (C : Matrix X (Fin k) ℤ) : Matrix (Fin k ⊕ X) (Fin k ⊕ X) ℤ :=
  fromBlocks 0 Cᵀ (-C) 1

def front (k : ℕ) (X : Type) := (univ : Finset (Fin k)).map (Function.Embedding.inl (β:=X))

def lower (k : ℕ) (s : Finset X) := s.map (Function.Embedding.inr (α:=Fin k))

@[simp] lemma low_inl (i : Fin k) : Sum.inl i ∉ lower k s := by simp [lower]
@[simp] lemma low_inr (i : X) : Sum.inr i ∈ lower k s ↔ i ∈ s := by simp [lower]
@[simp] lemma front_inl (i : Fin k) : Sum.inl i ∈ front k X := by simp [front]
@[simp] lemma front_inr (i : X) : Sum.inr i ∉ front k X := by simp [front]

def order (s : Finset X) (hs : s.card = k) :
    (Fin k ⊕ Fin k) ⊕ {i // i ∉ s} ≃ Fin k ⊕ X :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (take s hs) (Equiv.refl _)).trans (Equiv.sumCompl (fun i => i ∈ s))))

lemma auxiliary_term (C : Matrix X (Fin k) ℤ) (hs : s.card = k) :
    (chopped (auxiliary C) (lower k s) (front k X)).det = volume C s := by
  let D := C.submatrix (fun i => (take s hs i).val) id
  let F : Matrix (Fin k ⊕ Fin k) {i // i ∉ s} ℤ :=
    of (fun i j => Sum.elim (fun l => C j.val l) (fun _ => 0) i)
  have e : (chopped (auxiliary C) (lower k s) (front k X)).submatrix (order s hs) (order s hs) =
      fromBlocks (fromBlocks 0 Dᵀ (-D) 0) F 0 1 := by
    ext ((i|i)|i) ((j|j)|j) <;>
      simp [order,chopped,auxiliary,D,F,one_apply,Subtype.ext_iff,Subtype.property]
    all_goals simp [i.property]
    intro eq
    exact i.property (eq.symm ▸ (take s hs j).property)
  rw [←det_submatrix_equiv_self (order s hs),e,det_fromBlocks_zero₂₁,det_one,mul_one,
    offdiag,volume_eq C hs]


lemma prescribed {C : Matrix X (Fin k) ℤ} {u : Finset (Fin k ⊕ X)}
    (nz : (chopped (auxiliary C) u (front k X)).det ≠ 0) :
    ∃ s ∈ (univ : Finset X).powersetCard k, lower k s = u := by
  obtain ⟨σ,h⟩ := supported nz
  have g (i : Fin k) : Sum.inl i ∉ u := by
    intro w
    have d := h (σ.symm (Sum.inl i))
    rw [σ.apply_symm_apply] at d
    have p := d.1.mp w
    cases e : σ.symm (Sum.inl i) with
    | inl a => exact d.2 (by simp [e,auxiliary])
    | inr b => rw [e] at p;simp at p
  let s := univ.filter (fun i => Sum.inr i ∈ u)
  have e : lower k s = u := by ext (i|i) <;> simp [s,g]
  refine ⟨s,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,e⟩
  have v := count nz
  rw [←e] at v
  simpa [lower,front] using v

theorem binet (C : Matrix X (Fin k) ℤ) :
    (Cᵀ*C).det = ∑ s ∈ univ.powersetCard k, volume C s := by
  have eq : (auxiliary C).det = (Cᵀ*C).det := by
    simp [auxiliary,det_fromBlocks_one₂₂]
  rw [←eq,expand _ (front k X),show (front k X).card=k by simp [front]]
  let S := (univ : Finset X).powersetCard k
  let T := (univ : Finset (Fin k ⊕ X)).powersetCard k
  have sub : S.image (lower k) ⊆ T := by
    intro u hu
    obtain ⟨s,h,rfl⟩ := mem_image.mp hu
    exact mem_powersetCard.mpr ⟨subset_univ _,by simpa [lower] using (mem_powersetCard.mp h).2⟩
  have inj : Set.InjOn (lower (X:=X) k) S := by
    intro a _ b _ e
    ext x;rw [←low_inr (k:=k),e,low_inr]
  rw [←sum_subset sub (fun u _ h => by
    by_contra v
    exact h (mem_image.mpr (prescribed v))),sum_image inj]
  exact sum_congr rfl fun s h => auxiliary_term C (mem_powersetCard.mp h).2


end
end BD.Optim.Minors
