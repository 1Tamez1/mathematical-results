import Proof.Primitivity
import Proof.Endpoints

/-! The finite transfer theorem in rectangular coordinates. The final row is
an actual free variable. Its signed cofactors are the column-deletion
minors, and the magnitude hypothesis may be real. -/
namespace BD
open Finset Matrix Module Presentation.DetRange
open scoped Classical
noncomputable section

abbrev Rect (m : ℕ) := Matrix (Fin m) (Fin (m+1)) ℤ
variable {m : ℕ}

def joinRow (A : Rect m) (x : Fin (m+1) → ℤ) : Square (m+1) :=
  of (Fin.lastCases (motive:=fun _ => Fin (m+1) → ℤ) x A)

def deleteColumn (A : Rect m) (j : Fin (m+1)) : Square m :=
  A.submatrix id j.succAbove

def Primitive (A : Rect m) :=
  ∀ p : Nat.Primes, (A.map (Int.castRingHom (ZMod p.val))).rank = m

def maximalGcd (A : Rect m) :=
  univ.gcd fun j => (deleteColumn A j).det.natAbs

@[simp] lemma join_cast (A : Rect m) (x : Fin (m+1) → ℤ) (i : Fin m) :
    joinRow A x i.castSucc = A i := by
  ext j
  simp [joinRow]

lemma join_update (A : Rect m) (x y : Fin (m+1) → ℤ) :
    (joinRow A y).updateRow (Fin.last m) x = joinRow A x := by
  ext i j
  induction i using Fin.lastCases with
  | last => simp [joinRow]
  | cast i => rw [updateRow_ne (Fin.castSucc_ne_last _),join_cast,join_cast]

lemma signed_minor (A : Rect m) (j : Fin (m+1)) :
    cof (joinRow A 0) (Fin.last m) j = (-1)^(m+j.val) * (deleteColumn A j).det := by
  have e : (joinRow A 0).submatrix (Fin.last m).succAbove j.succAbove = deleteColumn A j := by
    ext i l
    rw [submatrix_apply,Fin.succAbove_last_apply,join_cast]
    rfl
  change ((joinRow A 0).updateRow (Fin.last m) (Pi.single j 1)).det = _
  rw [← adjugate_apply,adjugate_fin_succ_eq_det_submatrix,e,Fin.val_last]

lemma gcd_rect (A : Rect m) : minorGcd (joinRow A 0) (Fin.last m) = maximalGcd A := by
  apply gcd_congr rfl
  intro j _
  simp [signed_minor,Int.natAbs_mul,Int.natAbs_pow]

lemma primitive_rect (A : Rect m) :
    Primitive A ↔ PrimRows (joinRow A 0) (univ.erase (Fin.last m)) := by
  have size : (univ.erase (Fin.last m)).card = m := by simp
  have eq (p : Nat.Primes) : rows (PF p) (joinRow A 0) (univ.erase (Fin.last m)) =
      rows (PF p) A univ := by
    apply le_antisymm <;> apply rows_le.mpr
    · intro i hi
      induction i using Fin.lastCases with
      | last => exact (notMem_erase _ _ hi).elim
      | cast i => rw [join_cast]; exact mem_rows (mem_univ _)
    intro i _
    rw [←join_cast A 0 i]
    exact mem_rows (mem_erase.mpr ⟨Fin.castSucc_ne_last i,mem_univ _⟩)
  unfold Primitive PrimRows
  apply forall_congr'
  intro p
  change (over (PF p) A).rank = m ↔ _
  rw [rank_over,eq p,size]

theorem primitive_iff_maximalGcd (A : Rect m) : Primitive A ↔ maximalGcd A = 1 := by
  rw [primitive_rect,primitive_iff_gcd,gcd_rect]

theorem primitive_iff_join (A : Rect m) :
    Primitive A ↔ ∃ x : Fin (m+1) → ℤ, (joinRow A x).det = 1 := by
  rw [primitive_rect,primitive_iff_completion,PrimitiveAt]
  simp_rw [join_update]

def frameOrder (m r s k : ℕ) := m + 1 + 1 + (r+s+2)*(2+2*k)

/-- Exactly m genuine rows and m+1 columns. The optional completing row
is excluded from the input bounds and both exceptional sets have their
ordinary rectangular indices. -/
theorem rectangular_transfer (A : Rect m) (j : Fin (m+1))
    (R : Finset (Fin m)) (C : Finset (Fin (m+1))) {B : ℝ} {W k : ℕ}
    (pr : Primitive A) (nn : 0 ≤ B) (size : ∀ i l, |(A i l:ℝ)| ≤ B)
    (bits : ∀ i l, i ∉ R → l ∉ C → Bit (A i l))
    (pw : 1 ≤ W) (budget : (W:ℝ)+((m:ℝ)+1)*B ≤ 2^k)
    (nz : (deleteColumn A j).det ≠ 0) :
    W * (deleteColumn A j).det.natAbs ≤ bStar (frameOrder m R.card C.card k) := by
  have lim : Limits (joinRow A 0) (Fin.last m) ⌊B⌋ := by
    intro i hi l
    induction i using Fin.lastCases with
    | last => contradiction
    | cast i =>
      rw [join_cast,Int.le_floor,Int.cast_abs]
      exact size i l
  have bi (i l : Fin (m+1)) (hi : i ≠ Fin.last m) (ri : i ∉ R.map Fin.castSuccEmb)
      (cl : l ∉ C) : Bit (joinRow A 0 i l) := by
    induction i using Fin.lastCases with
    | last => contradiction
    | cast i =>
      rw [join_cast]
      exact bits i l (fun t => ri (mem_map.mpr ⟨i,t,rfl⟩)) cl
  have pay : (W:ℤ)+Fintype.card (Fin (m+1))*⌊B⌋ ≤ 2^k := by
    rw [Fintype.card_fin,← Int.cast_le (R:=ℝ)]
    push_cast
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)))
      budget
  have p := primitive_iff_completion.mp ((primitive_rect A).mp pr)
  have e := signed_minor A j
  unfold cof at e
  apply lower_bStar
  intro d hd
  have z : ((joinRow A 0).updateRow (Fin.last m) (pick j)).det ≠ 0 := by
    rw [e]; exact mul_ne_zero (by simp) nz
  have t : (d:ℤ) ≤ W * |((joinRow A 0).updateRow (Fin.last m) (pick j)).det| := by
    rw [e,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,←Int.natCast_natAbs]
    exact_mod_cast hd
  have h := scaled_primitive_interval (by exact_mod_cast pw : 1 ≤ (W:ℤ))
    p lim (Int.floor_nonneg.mpr nn) bi pay z t
  rw [card_map,Fintype.card_fin,add_comm ((_ + _ + 2)*(2+2*k))] at h
  exact h

end
end BD
