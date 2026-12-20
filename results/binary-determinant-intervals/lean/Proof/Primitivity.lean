import Proof.Fill
import Presentation.Primitive
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD

/-! Equivalence of the three primitivity tests for a codimension-one frame.
The omitted row is overwritten throughout. Each unit row selects a signed
maximal minor, so no orientation convention enters its gcd. -/
namespace BD
open Finset Matrix Module Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ} {s : X}

def cof (A : Matrix X X ℤ) (s j : X) := (A.updateRow s (pick j)).det
def minorGcd (A : Matrix X X ℤ) (s : X) := univ.gcd fun j => (cof A s j).natAbs

lemma erase_update (K : Type) [Field K] (A : Matrix X X ℤ) (s : X) (x : X → ℤ) :
    rows K (A.updateRow s x) univ = grow (rows K A (univ.erase s)) (vec K x) := by
  have h := rows_insert (K:=K) (A.updateRow s x) (univ.erase s) s
  rw [insert_erase (mem_univ _),updateRow_self] at h
  have e : rows K (A.updateRow s x) (univ.erase s) = rows K A (univ.erase s) :=
    rows_congr fun _ hi => updateRow_ne (mem_erase.mp hi).1
  rwa [e] at h

lemma completion_primitive (pr : PrimitiveAt A s) : PrimRows A (univ.erase s) := by
  obtain ⟨x,hx⟩ := pr
  intro p
  have hr := (integer_det_test (PF p) (A.updateRow s x)).mp (by rw [hx]; simp)
  rw [erase_update] at hr
  have lo := rank_grow_le (rows (PF p) A (univ.erase s)) (vec (PF p) x)
  have hi := rows_rank_le (K:=PF p) A (univ.erase s)
  have sz := (card_erase_add_one (mem_univ s)).trans card_univ
  omega

lemma primitive_gcd (pr : PrimRows A (univ.erase s)) : minorGcd A s = 1 := by
  by_contra hn
  obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd hn
  let p : Nat.Primes := ⟨q,hq⟩
  have sz := (card_erase_add_one (mem_univ s)).trans card_univ
  obtain ⟨j,hj⟩ := outside_exists (rows (PF p) A (univ.erase s)) (by rw [pr p]; omega)
  have vis : (cof A s j : PF p) ≠ 0 := by
    rw [cof,integer_det_test,erase_update,vec_pick,rank_grow hj,pr p,sz]
  have dvd : q ∣ (cof A s j).natAbs :=
    dv.trans (gcd_dvd (s:=univ) (f:=fun i => (cof A s i).natAbs) (mem_univ j))
  exact vis ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (Int.natCast_dvd.mpr dvd))

lemma bezout_minors (A : Matrix X X ℤ) (s : X) (J : Finset X) :
    ∃ x, (A.updateRow s x).det = ((J.gcd (fun j => (cof A s j).natAbs) : ℕ) : ℤ) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨0,?_⟩
    have e := A.det_updateRow_add s 0 0
    rw [add_zero] at e
    rw [gcd_empty,Nat.cast_zero]; omega
  | @insert j J _ ih =>
    obtain ⟨x,hx⟩ := ih
    let a := cof A s j
    let b := J.gcd (fun i => (cof A s i).natAbs)
    refine ⟨Int.gcdA a b • pick j + Int.gcdB a b • x,?_⟩
    rw [det_updateRow_add,det_updateRow_smul,det_updateRow_smul,hx,gcd_insert]
    change Int.gcdA a b * a + Int.gcdB a b * (b:ℤ) = (Nat.gcd a.natAbs b : ℤ)
    have h := Int.gcd_eq_gcd_ab a b
    rw [Int.gcd_def,Int.natAbs_natCast] at h
    rw [mul_comm _ a,mul_comm _ (b:ℤ)]
    exact h.symm

lemma gcd_completion (h : minorGcd A s = 1) : PrimitiveAt A s := by
  obtain ⟨x,hx⟩ := bezout_minors A s univ
  change (A.updateRow s x).det = (minorGcd A s : ℤ) at hx
  exact ⟨x,hx.trans (by rw [h,Nat.cast_one])⟩

theorem primitive_iff_gcd : PrimRows A (univ.erase s) ↔ minorGcd A s = 1 :=
  ⟨primitive_gcd,fun h => completion_primitive (gcd_completion h)⟩
theorem primitive_iff_completion : PrimRows A (univ.erase s) ↔ PrimitiveAt A s :=
  ⟨fun h => gcd_completion (primitive_gcd h),completion_primitive⟩

end
end BD
