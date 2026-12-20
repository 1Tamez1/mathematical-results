import Constants.Selection
import Proof.Rectangular

/-! A common notion of extension for all encoding steps. The cofactor
identity is exact, including when both determinants vanish. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}
variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {B : Matrix Y Y ℤ} {C : Matrix Z Z ℤ} {f : X → Y} {g : Y → Z}

structure Transport (A : Matrix X X ℤ) (B : Matrix Y Y ℤ) (f : X → Y) : Prop where
  det : B.det = A.det
  cofactor : ∀ i j, cof B (f i) (f j) = cof A i j
  defect : ∀ p, BD.defect B p ≤ BD.defect A p
  strong : ∀ {m}, Strong A m → Strong B m
  drives : ∀ {s z d}, Drives A s z d → Drives B (f s) (f z) d

lemma Transport.self (A : Matrix X X ℤ) : Transport A A id :=
  ⟨rfl,fun _ _ => rfl,fun _ => le_rfl,fun h => h,fun h => h⟩

lemma Transport.comp (h : Transport A B f) (j : Transport B C g) : Transport A C (g ∘ f) where
  det := j.det.trans h.det
  cofactor i k := (j.cofactor _ _).trans (h.cofactor i k)
  defect p := (j.defect p).trans (h.defect p)
  strong v := j.strong (h.strong v)
  drives v := j.drives (h.drives v)

lemma tcof (A : Matrix X X ℤ) (i j : X) : cof Aᵀ i j = cof A j i := by
  unfold cof pick
  rw [← adjugate_apply,← adjugate_apply,← adjugate_transpose]
  rfl

lemma Transport.flip (h : Transport A B f) : Transport Aᵀ Bᵀ f where
  det := by rw [det_transpose,h.det,det_transpose]
  cofactor i k := by rw [tcof,h.cofactor,tcof]
  defect p := by rw [defect_transpose,defect_transpose];exact h.defect _
  strong v := (h.strong (by simpa using v.flip)).flip
  drives v := (h.drives (by simpa using v.transpose)).transpose

lemma Transport.primitive (h : Transport A B f) {i : X} (p : PrimitiveAt A i) :
    PrimitiveAt B (f i) := by
  have g : minorGcd A i = 1 := primitive_gcd (completion_primitive p)
  apply gcd_completion
  apply Nat.eq_one_of_dvd_one
  rw [←g]
  apply Finset.dvd_gcd
  intro j _
  rw [←h.cofactor]
  exact gcd_dvd (s:=univ) (f:=fun a => (cof B (f i) a).natAbs) (mem_univ _)

lemma schur_far (A : Matrix Y Y K) (B : Matrix Y X K) (C : Matrix X Y K)
    (D : Matrix X X K) (J : Matrix Y X K) (u : A.det ≠ 0) (e : A * J = B)
    (far : Far (LinearMap.ker (D-C*J).mulVecLin) m) :
    Far (LinearMap.ker (fromBlocks A B C D).mulVecLin) m := by
  intro z hz ne
  change fromBlocks A B C D *ᵥ z = 0 at hz
  rw [fromBlocks_mulVec] at hz
  have l := congrArg (fun v => v ∘ Sum.inl) hz
  have r := congrArg (fun v => v ∘ Sum.inr) hz
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,Pi.zero_comp] at l r
  have inj := (mulVec_injective_iff_isUnit (A:=A)).mpr
    ((A.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr u))
  have lhs : z ∘ Sum.inl = -(J *ᵥ (z ∘ Sum.inr)) := by
    apply inj
    rw [mulVec_neg,mulVec_mulVec,e]
    exact eq_neg_of_add_eq_zero_left l
  rw [lhs,mulVec_neg,mulVec_mulVec,neg_add_eq_sub] at r
  have ker : (D-C*J) *ᵥ (z ∘ Sum.inr) = 0 := by rw [sub_mulVec]; exact r
  have nz : z ∘ Sum.inr ≠ 0 := by
    intro eq
    rw [eq,mulVec_zero,neg_zero] at lhs
    apply ne
    ext (i|i)
    · exact congrFun lhs i
    exact congrFun eq i
  apply (far _ ker nz).trans
  rw [←card_map Function.Embedding.inr]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩

lemma schur_robust (A : Matrix Y Y ℤ) (B : Matrix Y X ℤ) (C : Matrix X Y ℤ)
    (D : Matrix X X ℤ) (u : A.det = 1) (r : Robust (D-C*(A⁻¹*B)) m) :
    Robust (fromBlocks A B C D) m := by
  intro p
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
  have t := r p
  rw [h] at t
  rw [g]
  exact schur_far _ _ _ _ _ z e t

lemma transport_blocks (A : Matrix Y Y ℤ) (B : Matrix Y X ℤ) (C : Matrix X Y ℤ)
    (D : Matrix X X ℤ) (u : A.det = 1) :
    Transport (D-C*(A⁻¹*B)) (fromBlocks A B C D) Sum.inr := by
  letI : Invertible A := invertibleOfIsUnitDet A (by rw [u]; exact isUnit_one)
  have reduced (C' : Matrix X Y ℤ) (D' : Matrix X X ℤ) :
      (fromBlocks A B C' D').det = (D' - C'*(A⁻¹*B)).det := by
    rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv,u,one_mul,Matrix.mul_assoc]
  refine ⟨reduced _ _,?_,schur_defect A B C D u,?_,fun h => carry_drives _ _ _ _ u h⟩
  · intro i j
    have eq : (fromBlocks A B C D).updateRow (Sum.inr i) (pick (Sum.inr j)) =
        fromBlocks A B (C.updateRow i 0) (D.updateRow i (pick j)) := by
      ext (r|r) (l|l) <;> simp [updateRow_apply,pick,Pi.single_apply]
    have eq' : D.updateRow i (pick j) - C.updateRow i 0 * (A⁻¹ * B) =
        (D - C*(A⁻¹*B)).updateRow i (pick j) := by
      ext r l
      by_cases h : r = i <;> simp [updateRow_apply,h,mul_apply]
    unfold cof;rw [eq,reduced,eq']
  intro m r
  refine ⟨schur_robust _ _ _ _ u r.1,?_⟩
  have tr : (fromBlocks A B C D)ᵀ = fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ := by
    ext (i|i) (j|j) <;> rfl
  rw [tr]
  apply schur_robust _ _ _ _ (by rw [det_transpose,u])
  have t := r.2
  rw [transpose_sub,transpose_mul,transpose_mul,transpose_nonsing_inv,Matrix.mul_assoc] at t
  exact t

lemma transport_recover (A : Matrix Y Y ℤ) (B : Matrix Y X ℤ) (C : Matrix X Y ℤ)
    (D : Matrix X X ℤ) (u : A.det = 1) {M : Matrix X X ℤ} (e : D-C*(A⁻¹*B) = M) :
    Transport M (fromBlocks A B C D) Sum.inr :=
  e ▸ transport_blocks A B C D u

end
end BD.Optim
