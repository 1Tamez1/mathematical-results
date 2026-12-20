import Proof.Frame
import Proof.Rectangular

/-! Coordinate completion with a short list of unit rows, with the original height and no loss in the
selected minor. The omitted row is one of the new unit rows. -/
namespace BD
open Finset Matrix Module Presentation.DetRange
open scoped Classical
noncomputable section

def heightBits (N : ℕ) := (Nat.log 2 N + 1)*4

lemma height_fixed {N a : ℕ} (p : 32 ≤ N) (ha : a ≤ N) :
    65536 ≤ 2^heightBits N ∧ 64*((N+a+heightBits N)*(N+a)) ≤ 2^heightBits N ∧
      2^heightBits N ≤ N^5 := by
  let l := Nat.log 2 N
  let k := (l+1)*4
  have h : 2^l ≤ N := Nat.pow_log_le_self _ (by omega)
  have g : N < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have small := (Nat.lt_two_pow_self (n:=l)).trans_le h
  have low : N^4 ≤ 2^k := by
    unfold k
    rw [pow_mul]
    exact Nat.pow_le_pow_left g.le _
  have high : 2^k ≤ N^5 := by
    unfold k
    rw [pow_mul,pow_succ]
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 h) 4).trans
    rw [mul_pow,pow_succ N 4]
    exact Nat.mul_le_mul_left _ (by omega)
  change 65536 ≤ 2^k ∧ 64*((N+a+k)*(N+a)) ≤ 2^k ∧ 2^k ≤ N^5
  refine ⟨le_trans (show 65536 ≤ 32^4 by decide)
    ((Nat.pow_le_pow_left p _).trans low),?_,high⟩
  apply le_trans _ low
  calc
    _ ≤ 64*((6*N)*(2*N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by unfold k; omega) (by omega))
    _ = 768*N^2 := by ring
    _ ≤ N^2*N^2 := Nat.mul_le_mul_right _ ((show 768 ≤ 32^2 by decide).trans
      (Nat.pow_le_pow_left p _))
    _ = _ := by ring

lemma height_choice {N a : ℕ} (p : 32 ≤ N) (ha : a ≤ N) :
    ∃ k : ℕ, 65536 ≤ 2^k ∧ 64*((N+a+k)*(N+a)) ≤ 2^k ∧ 2^k ≤ N^5 :=
  ⟨heightBits N,height_fixed p ha⟩

/-- A positive deficit bound h actually only needs h+1 new columns.
This formulation permits extra columns, including the requested h+10. -/
theorem completion_at {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℤ)
    {h a : ℕ} (b : Binary A) (nz : A.det ≠ 0) (deficit : deficiency A h)
    (many : h+1 ≤ a) (two : 2 ≤ a) (large : 32 ≤ Fintype.card X) (fits : a ≤ Fintype.card X) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y)
      (B : Matrix (X ⊕ Y) (X ⊕ Y) ℤ) (s : X ⊕ Y),
      Fintype.card Y = a ∧ s ∈ botSet X Y ∧ B s = pick s ∧
      (∀ i j, B (.inl i) (.inl j) = A i j) ∧
      (∀ i j, |B i j| ≤ (Fintype.card X:ℤ)^5) ∧
      PrimRows B (univ.erase s) ∧ minorGcd B s = 1 ∧ |A.det| ≤ |cof B s s| := by
  let d := a-2
  have e : d+2 = a := by unfold d; omega
  have t : deficiency A (d+1) := fun p => (deficit p).trans (by omega)
  obtain ⟨k,ht,size,hi⟩ := height_choice large fits
  rw [←e] at size
  obtain ⟨Y,f,g,B,s,c,bs,pr,u,bd,_,dt,co⟩ := bounded_frame b nz t ht rfl size
  have mod := primitive_iff_completion.mpr pr
  refine ⟨Y,f,g,B,s,c.trans e,bs,u,co,?_,mod,primitive_iff_gcd.mp mod,?_⟩
  · intro i j
    exact (bd.bound i j).trans (by exact_mod_cast hi)
  rw [cof,←u,updateRow_eq_self]
  exact dt

/-- Coordinate completion with its exact number of new columns and an explicit
threshold N ≥ max 32 (h+10). -/
theorem lemma_seven {n h : ℕ} {A : Square n} (b : Binary A) (nz : A.det ≠ 0)
    (deficit : ∀ p : Nat.Primes, n ≤ (A.map (Int.castRingHom (ZMod p.val))).rank + h)
    (large : max 32 (h+10) ≤ n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y)
      (B : Matrix (Fin n ⊕ Y) (Fin n ⊕ Y) ℤ) (s : Fin n ⊕ Y),
      Fintype.card Y = h+10 ∧ s ∈ botSet (Fin n) Y ∧ B s = pick s ∧
      (∀ i j, B (.inl i) (.inl j) = A i j) ∧
      (∀ i j, |B i j| ≤ (n:ℤ)^5) ∧
      PrimRows B (univ.erase s) ∧ minorGcd B s = 1 ∧ |A.det| ≤ |cof B s s| := by
  have d : deficiency A h := by
    intro p
    have r := deficit p
    change n ≤ (over (PF p) A).rank + h at r
    rw [defect,Fintype.card_fin]
    exact Nat.sub_le_iff_le_add'.mpr r
  simpa only [Fintype.card_fin] using completion_at A (a:=h+10) b nz d
    (by omega) (by omega) (by simpa using (le_trans (le_max_left _ _) large))
    (by simpa using (le_trans (le_max_right _ _) large))

end
end BD
