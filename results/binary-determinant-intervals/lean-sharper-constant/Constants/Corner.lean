import Constants.Chain

/-! Conditional on both new lines, a defect increase is supported
on at most one class of the corner modulo each prime. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {d e T L Z G J N C R : ℕ}

lemma corner_stuck (A : Matrix X X ℤ) (x y : X → ℤ) (a : ℤ)
    (p : Nat.Primes) (h : defect A p < defect (adjoin A x y a) p) :
    vec (PF p) (rim x a) ∈ rspace (PF p) (wide A (col1 y)) ∧
    finrank (PF p) (rspace (PF p) (wide A (col1 y))) ≤ (over (PF p) A).rank := by
  let V := rspace (PF p) (wide A (col1 y))
  have small : (over (PF p) (adjoin A x y a)).rank ≤ (over (PF p) A).rank := by
    rw [defect,defect,Fintype.card_sum,Fintype.card_unit] at h;omega
  rw [←rdim,adjoin_rows] at small
  have large := wide_le (PF p) A (col1 y)
  rw [←rdim (PF p) (wide A _)] at large
  refine ⟨?_,(finrank_mono (le_grow _ _)).trans small⟩
  by_contra no
  rw [rank_grow no] at small;omega

lemma corner_unique (A : Matrix X X ℤ) (x y : X → ℤ)
    (p : Nat.Primes) (a b : ℤ)
    (ha : defect A p < defect (adjoin A x y a) p)
    (hb : defect A p < defect (adjoin A x y b) p) : (a:PF p) = b := by
  let F := PF p
  let V := rspace F (wide A (col1 y))
  let L : ((X ⊕ Unit) → F) →ₗ[F] (X → F) := LinearMap.funLeft F F Sum.inl
  let K := L.domRestrict V
  have rg : rspace F A ≤ LinearMap.range K := by
    apply rows_le.mpr
    intro i _
    exact ⟨⟨_,row_in F (wide A (col1 y)) i⟩,rfl⟩
  have u := finrank_mono rg
  rw [rdim] at u
  obtain ⟨va,sm⟩ := corner_stuck A x y a p ha
  have vb := (corner_stuck A x y b p hb).1
  have sm' : finrank F V ≤ (over F A).rank := sm
  have ker : finrank F (LinearMap.ker K) = 0 := by
    have := K.finrank_range_add_finrank_ker;omega
  have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ker)
  let r : V := ⟨_,va⟩
  let s : V := ⟨_,vb⟩
  have eq : r = s := inj rfl
  exact congrArg (fun w : V => w.val (Sum.inr ())) eq

lemma big_corner (A : Matrix X X ℤ) (x y : X → ℤ) (a : ℤ) :
    (adjoin A x y a).det = (adjoin A x y 0).det + a*A.det := by
  let i : X ⊕ Unit := Sum.inr ()
  let F := adjoin A x y 0
  have h : adjoin A x y a = F.updateRow i (F i + a • pick i) := by
    ext (u|u) (j|j) <;> simp [F,adjoin,rim,wide,i,pick]
  have e : F.updateRow i (pick i) = fromBlocks A (col1 y) 0 (1 : Matrix Unit Unit ℤ) := by
    ext (u|u) (j|j) <;> simp [F,adjoin,rim,wide,i,pick]
  rw [h,det_updateRow_add,updateRow_eq_self,det_updateRow_smul,e,
    det_fromBlocks_zero₂₁,det_one,mul_one]

def Scatters (f : Fin Z → ℤ) :=
  ∀ (p : Nat.Primes) (i j : Fin Z), (f i:PF p) = f j → (i.val:PF p) = j.val

lemma corner_risk [NeZero Z] (A : Matrix X X ℤ) (x y : X → ℤ)
    (p : Nat.Primes) {f : Fin Z → ℤ} (h : Scatters f) :
    pr (fun w => defect A p < defect (adjoin A x y (f w)) p) ≤ risk Z p.val :=
  tight_residue p fun i j ha hb => h p i j (corner_unique A x y p _ _ ha hb)

end
end BD.Optim.Flex
