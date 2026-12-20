import Constants.Divides

/-! Any collection of columns admits a nonsingular binary minor on
those columns. An r-dimensional space of relations supported there
forces its determinant to be a nonzero multiple of p^r. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s r : Finset X} {d h n : ℕ} {K : Type} [Field K]

def projAt (s : Finset X) : (X → K) →ₗ[K] (s → K) where
  toFun x := fun i => x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_top (nz : A.det ≠ 0) (s : Finset X) :
    rows ℚ (fun i (j : s) => A i j) univ = ⊤ := by
  let R := rows ℚ (fun i (j : s) => A i j) univ
  have full : rows ℚ A univ = ⊤ := eq_top_of_finrank_eq
    (((integer_det_test ℚ _).mp (by exact_mod_cast nz)).trans (finrank_pi _).symm)
  have f : rows ℚ A univ ≤ R.comap (projAt s) :=
    rows_le.mpr fun i hi => mem_rows (A:=fun i (j : s) => A i j) hi
  apply top_unique
  intro y _
  let z (i : X) := if hi : i ∈ s then y ⟨i,hi⟩ else 0
  have a : projAt s z ∈ R := f (show z ∈ rows ℚ A univ by rw [full]; exact mem_top)
  have e : projAt s z = y := by ext i; simp [projAt,z]
  rw [e] at a
  exact a

theorem col_minor (nz : A.det ≠ 0) (s : Finset X) :
    ∃ f : s → X, (A.submatrix f Subtype.val).det ≠ 0 := by
  let B (i : X) (j : s) := A i j
  obtain ⟨r,_,e,c⟩ := pivots (⊥ : Submodule ℚ (s → ℚ)) B univ
  have b : rows ℚ B univ = ⊤ := restrict_top nz s
  rw [bot_sup_eq,bot_sup_eq,b] at e
  rw [finrank_bot,zero_add,bot_sup_eq,b,finrank_top,finrank_pi] at c
  let g : s ≃ r := Fintype.equivOfCardEq (by rw [Fintype.card_coe (s:=r),c])
  let D := A.submatrix (fun j => (g j).val) (Subtype.val : s → X)
  have rr : rows ℚ B r ≤ rows ℚ D univ := by
    apply rows_le.mpr
    intro i hi
    obtain ⟨j,hj⟩ := g.surjective ⟨i,hi⟩
    have d : D j = B i := by change B (g j).val = _;rw [hj]
    rw [←d]; exact mem_rows (mem_univ _)
  have top := top_unique (e ▸ rr : ⊤ ≤ rows ℚ D univ)
  have hd : (D.det:ℚ) ≠ 0 := (integer_det_test ℚ _).mpr (by rw [top,finrank_top,finrank_pi])
  exact ⟨_,fun h => hd (by rw [show D.det = 0 from h,Int.cast_zero])⟩

lemma minor_ker {p : Nat.Primes} {x : X → PF p}
    (hx : x ∈ LinearMap.ker (over (PF p) A).mulVecLin) (f : s → X)
    (out : ∀ i ∉ s, x i = 0) :
    projAt s x ∈ LinearMap.ker (over (PF p) (A.submatrix f Subtype.val)).mulVecLin := by
  apply LinearMap.mem_ker.mpr
  ext i
  have hh : ∑ j : X, ((A (f i) j:ℤ):PF p) * x j = 0 :=
    congrFun (LinearMap.mem_ker.mp hx) (f i)
  have eq : ∑ j ∈ s, ((A (f i) j:ℤ):PF p) * x j = 0 := by
    refine Eq.trans ?_ hh
    exact sum_subset (subset_univ s) fun j _ hj => by rw [out _ hj,mul_zero]
  rw [←sum_attach] at eq
  exact eq

theorem support_volume (b : Binary A) (nz : A.det ≠ 0) (p : Nat.Primes)
    {W : Submodule (PF p) (X → PF p)} (sub : W ≤ LinearMap.ker (over (PF p) A).mulVecLin)
    (out : ∀ x ∈ W, ∀ i ∉ s, x i = 0) :
    p.val^(finrank (PF p) W) ≤ M s.card := by
  obtain ⟨f,nf⟩ := col_minor nz s
  let B := A.submatrix f (Subtype.val : s → X)
  let V := LinearMap.ker (over (PF p) B).mulVecLin
  let g : W →ₗ[PF p] V :=
    ((projAt s).comp W.subtype).codRestrict V fun x =>
      minor_ker (sub x.property) f (out _ x.property)
  have eg : Function.Injective g := by
    intro x y he
    ext i
    by_cases hi : i ∈ s
    · exact congrFun (congrArg Subtype.val he) ⟨i,hi⟩
    rw [out _ x.property _ hi,out _ y.property _ hi]
  have bd : finrank (PF p) W ≤ defect B p := by
    rw [defect_ker]; exact LinearMap.finrank_le_finrank_of_injective eg
  have bb : Binary B := fun i j => b _ _
  simpa only [Fintype.card_coe] using rank_volume bb nf p bd


end
end BD.Optim.Flex
