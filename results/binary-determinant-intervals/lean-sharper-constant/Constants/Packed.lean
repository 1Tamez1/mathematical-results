import Constants.Exchange
import Constants.Tensor
import Constants.Bridge

/-! The coordinate matroid of the modular kernel. For each possible
dimension r, a single inequality on integers certifies the support
needed for h disjoint information sets. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X X ℤ} {s r : Finset X} {d h n : ℕ} {K : Type} [Field K]
open Packing
open scoped Function
variable {p : Nat.Primes} {W : Submodule (PF p) (X → PF p)}

def enough (u h r : ℕ) :=
  (h*r)^(h*r) < (u^r)^2*2^(2*(h*r-1))

def Allows (u h d : ℕ) := ∀ r, 1 ≤ r → r ≤ d → enough u h r

lemma volume_test (b : Binary A) (nz : A.det ≠ 0)
    (sub : W ≤ LinearMap.ker (over (PF p) A).mulVecLin)
    (out : ∀ x ∈ W, ∀ i ∉ s, x i = 0)
    (rate : Allows p.val h d) (size : finrank (PF p) W ≤ d) :
    h * finrank (PF p) W ≤ s.card := by
  by_contra! e
  let r := finrank (PF p) W
  have pos : 1 ≤ r := by
    by_contra! v
    have z : finrank (PF p) W = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v)
    rw [z,mul_zero] at e;omega
  have bd := (support_volume b nz p sub out).trans (M_mono (Nat.le_sub_one_of_lt e))
  have g : h*r-1+1 = h*r := Nat.sub_add_cancel (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) e))
  have f := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bd 2)).trans (normalized_squared (h*r-1))
  rw [g] at f
  exact (rate r pos size).not_ge f

def coord (W : Submodule K (X → K)) (i : X) : Module.Dual K W :=
  (LinearMap.proj i).comp W.subtype

lemma meets (b : Binary A) (nz : A.det ≠ 0) (rate : Allows p.val h d)
    (sub : W ≤ LinearMap.ker (over (PF p) A).mulVecLin)
    (dim : finrank (PF p) W = d) (s : Finset X) :
    h*d ≤ (sᶜ : Finset X).card + h * finrank (PF p) (hull (PF p) (coord W) s) := by
  let Z := hull (PF p) (coord W) s
  let U := Z.dualCoannihilator.map W.subtype
  have q : U ≤ W := by
    rintro y ⟨x,_,rfl⟩
    exact x.property
  have t := Subspace.finrank_add_finrank_dualCoannihilator_eq Z
  have e : finrank (PF p) U = finrank (PF p) Z.dualCoannihilator :=
    finrank_map_subtype_eq _ _
  have small : finrank (PF p) U ≤ d := (finrank_mono q).trans dim.le
  have o : ∀ x ∈ U, ∀ i ∉ sᶜ, x i = 0 := by
    rintro y ⟨x,hx,rfl⟩ i hi
    have hi' : i ∈ s := by simpa using hi
    exact (mem_dualCoannihilator _).mp hx (coord W i) (Packing.elim hi')
  have j := volume_test b nz (q.trans sub) o rate small
  rw [e] at j
  rw [←dim,←t,Nat.mul_add,add_comm]
  exact Nat.add_le_add_right j _

theorem packed_info (b : Binary A) (nz : A.det ≠ 0) (rate : Allows p.val h d)
    (sub : W ≤ LinearMap.ker (over (PF p) A).mulVecLin) (dim : finrank (PF p) W = d) :
    ∃ S : Fin h → Finset X, (∀ i, (S i).card = d ∧ Sees W (S i)) ∧ Pairwise (Disjoint on S) := by
  have dm : finrank (PF p) (Module.Dual (PF p) W) = d := by rw [Subspace.dual_finrank_eq,dim]
  obtain ⟨S,dis,full⟩ := pack dm (meets b nz rate sub dim)
  refine ⟨S,fun i => ⟨(full i).1,?_⟩,dis⟩
  intro x hx van
  let a : W := ⟨x,hx⟩
  have g : a ∈ (hull (PF p) (coord W) (S i)).dualCoannihilator := by
    rw [mem_dualCoannihilator]
    have u : hull (PF p) (coord W) (S i) ≤ LinearMap.ker (Module.Dual.eval (PF p) W a) :=
      hull_le.mpr fun j hj => van j hj
    exact fun f hf => u hf
  ext j
  have high : coord W j ∈ hull (PF p) (coord W) (S i) := by rw [(full i).2];exact mem_top
  exact (mem_dualCoannihilator _).mp g (coord W j) high

end
end BD.Optim.Flex
