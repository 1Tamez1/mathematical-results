import Proof.Minor
import Constants.Boxes

/-! A rank loss of r forces p^r to divide the integer determinant.
The induction only divides the nonpivot rows. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s r : Finset X} {d h n : ℕ} {K : Type} [Field K]

lemma span_lift (p : Nat.Primes) {x : X → PF p} (a : x ∈ rows (PF p) A s) :
    ∃ z : X → ℤ, vec (PF p) z = x ∧ vec ℚ z ∈ rows ℚ A s := by
  induction a using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,hi,rfl⟩ := hy
    exact ⟨_,rfl,mem_rows hi⟩
  | zero => exact ⟨0,by simp,by simp⟩
  | add y z _ _ v w =>
    obtain ⟨a,rfl,ha⟩ := v
    obtain ⟨b,rfl,hb⟩ := w
    exact ⟨a+b,vec_add _ _,by rw [vec_add];exact add_mem ha hb⟩
  | smul c y _ v =>
    obtain ⟨z,rfl,hz⟩ := v
    let m : ℤ := (ZMod.val (n:=p.val) c : ℕ)
    have mc : (m:PF p) = c := by
      change ((↑(ZMod.val c):ℤ):ZMod p.val) = c
      rw [Int.cast_natCast]
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      exact ZMod.natCast_zmod_val _
    have eq (U : Type) [Field U] : vec U (m • z) = (m:U) • vec U z := by
      ext i
      simp [vec]
    exact ⟨m • z,by rw [eq,mc],by rw [eq]; exact smul_mem _ _ hz⟩

lemma one_factor (p : Nat.Primes) {i : X} (hi : i ∉ s)
    (a : vec (PF p) (A i) ∈ rows (PF p) A s) :
    ∃ y : X → ℤ, A.det = (p.val:ℤ)*(A.updateRow i y).det := by
  obtain ⟨z,v,hz⟩ := span_lift p a
  have div (j : X) : (p.val:ℤ) ∣ (A i j - z j) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (congrFun v.symm j)
  choose y hy using div
  have e : A i = z + (p.val:ℤ) • y := by
    ext j
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,←hy]
    ring
  have zero : (A.updateRow i z).det = 0 := by
    exact_mod_cast dependent_row hi z hz
  refine ⟨y,?_⟩
  calc A.det = (A.updateRow i (A i)).det := by rw [updateRow_eq_self]
       _ = _ := by rw [e,det_updateRow_add,zero,zero_add,det_updateRow_smul]

lemma factors (p : Nat.Primes) (hs : Disjoint r s)
    (a : ∀ i ∈ r, vec (PF p) (A i) ∈ rows (PF p) A s) :
    (p.val:ℤ)^r.card ∣ A.det := by
  induction r using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i r hi ih =>
    rw [disjoint_insert_left] at hs
    obtain ⟨y,e⟩ := one_factor p hs.1 (a i (mem_insert_self _ _))
    let B := A.updateRow i y
    have old : rows (PF p) A s ≤ rows (PF p) B s := by
      apply rows_le.mpr
      intro j hj
      have ne : j ≠ i := by rintro rfl;exact hs.1 hj
      rw [← show B j = A j from updateRow_ne ne]
      exact mem_rows hj
    have u (j) (hj : j ∈ r) : vec (PF p) (B j) ∈ rows (PF p) B s := by
      have ne : j ≠ i := by rintro rfl;exact hi hj
      rw [show B j = A j from updateRow_ne ne]
      exact old (a _ (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi,pow_succ',e]
    exact mul_dvd_mul_left _ (ih hs.2 u)

theorem defect_power (A : Matrix X X ℤ) (p : Nat.Primes) :
    (p.val:ℤ)^(defect A p) ∣ A.det := by
  obtain ⟨s,_,e,c⟩ := pivots (⊥ : Submodule (PF p) (X → PF p)) A univ
  rw [bot_sup_eq,bot_sup_eq] at e
  rw [finrank_bot,zero_add,bot_sup_eq] at c
  rw [defect,rank_over,←c,←card_compl]
  apply factors p disjoint_compl_left
  intro i _
  rw [e]
  exact mem_rows (mem_univ _)

theorem rank_volume (b : Binary A) (nz : A.det ≠ 0) (p : Nat.Primes)
    (h : d ≤ defect A p) : p.val^d ≤ M (Fintype.card X) := by
  have div := dvd_trans (pow_dvd_pow (p.val:ℤ) h) (defect_power A p)
  have bd : p.val^d ≤ A.det.natAbs := by
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (by simpa using Int.natAbs_dvd_natAbs.mpr div)
  let e := Fintype.equivFin X
  have bit : Binary (Matrix.reindex e e A) := fun i j => b _ _
  have f := le_M bit
  rw [det_reindex_self] at f
  exact bd.trans f


end
end BD.Optim.Flex
