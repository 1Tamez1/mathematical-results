import Presentation.DyadicDet
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The functions on orders, with witnesses on the standard index type.
For bStar the endpoint convention 0 at n<2 is only a default. All uses
as an attained interval are at n≥2. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def binaryOf {n : ℕ} (a : Fin n → Fin n → Bool) : Square n :=
  of fun i j => if a i j then 1 else 0

def M (n : ℕ) := univ.sup (fun a : Fin n → Fin n → Bool => (binaryOf a).det.natAbs)

def DetValue (n d : ℕ) := ∃ A : Square n, Binary A ∧ A.det = (d:ℤ)

/-- The inverse, its determinant, and the prescribed row replacement.
Indices start at 0. No inverse over a field with unspecified characteristic occurs. -/
def Entry (n : ℕ) (D : ℤ) :=
  ∃ (U : Square n) (s j : Fin n), Binary U ∧ U.det = 1 ∧ U⁻¹ j s = D ∧
    Binary (U.updateRow s (pick j)) ∧ (U.updateRow s (pick j)).det = D

def b (n : ℕ) := Nat.findGreatest (fun k => ∀ d ≤ k, DetValue n d) (M n)
def bStar (n : ℕ) := Nat.findGreatest (fun k => ∀ d ≤ k, Realized n d) (M n)

variable {n m d : ℕ} {A : Square n}

lemma binaryOf_bits (a : Fin n → Fin n → Bool) : Binary (binaryOf a) := by
  intro i j
  simp only [binaryOf,of_apply]
  split <;> first | exact one_bit | exact zero_bit

lemma le_M (h : Binary A) : A.det.natAbs ≤ M n := by
  let a := fun i j => decide (A i j = 1)
  have e : A = binaryOf a := by
    ext i j
    rcases h i j with u|u <;> simp [binaryOf,a,u]
  rw [e]
  exact le_sup (f:=fun a => (binaryOf a).det.natAbs) (mem_univ _)

theorem maximizer (n : ℕ) : ∃ A : Square n, Binary A ∧ A.det.natAbs = M n := by
  obtain ⟨a,_,ha⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun a : Fin n → Fin n → Bool => (binaryOf a).det.natAbs)
  exact ⟨binaryOf a,binaryOf_bits _,ha.symm⟩

lemma one_le_M (n : ℕ) : 1 ≤ M n := by
  have u := le_M (A:=(1:Square n)) binary_one
  simpa using u

lemma witness_reindex {X : Type} [Fintype X] [DecidableEq X] {U : Matrix X X ℤ}
    {a z : X} {D : ℤ} (e : X ≃ Fin n) (h : Witness U a z D) :
    Witness (reindex e e U) (e a) (e z) D := by
  refine ⟨fun i j => h.binary (e.symm i) (e.symm j),?_,?_⟩
  · rw [det_reindex_self,h.det]
  rw [inv_reindex]
  simpa [reindex_apply] using h.entry

theorem realized_iff : Realized n d ↔ Entry n d := by
  constructor
  · rintro ⟨X,_,_,sz,U,a,z,w,_⟩
    let e := Fintype.equivOfCardEq (show Fintype.card X = Fintype.card (Fin n) by simp [sz])
    have u := witness_reindex e w
    exact ⟨_,_,_,u.binary,u.det,u.entry,replace_binary u,replace_value u⟩
  rintro ⟨U,a,z,b,h,e,r,v⟩
  exact ⟨Fin n,inferInstance,inferInstance,Fintype.card_fin _,U,a,z,⟨b,h,e⟩,r,v⟩

theorem entry_iff_inverse {D : ℤ} : Entry n D ↔
    ∃ (U : Square n) (s j : Fin n), Binary U ∧ U.det = 1 ∧ U⁻¹ j s = D := by
  constructor
  · rintro ⟨U,s,j,h,e,v,_⟩; exact ⟨U,s,j,h,e,v⟩
  rintro ⟨U,s,j,h,e,v⟩
  have w : Witness U s j D := ⟨h,e,v⟩
  exact ⟨U,s,j,h,e,v,replace_binary w,replace_value w⟩

lemma realized_det (h : Realized n d) : DetValue n d := by
  obtain ⟨U,s,j,_,_,_,r,v⟩ := realized_iff.mp h
  exact ⟨_,r,v⟩

lemma DetValue.le (v : DetValue n d) : d ≤ M n := by
  obtain ⟨A,h,u⟩ := v
  simpa [u] using le_M h

lemma binary_pad (h : Binary A) (le : n ≤ m) : ∃ B : Square m, Binary B ∧ B.det = A.det := by
  let Y := Fin (m-n)
  let C := fromBlocks A (0 : Matrix (Fin n) Y ℤ) 0 (1 : Matrix Y Y ℤ)
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin n ⊕ Y) = Fintype.card (Fin m) by
    simp [Y]; omega)
  have bi : Binary C := binary_blocks h binary_zero binary_zero binary_one
  refine ⟨reindex e e C,fun i j => bi _ _,?_⟩
  rw [det_reindex_self]
  unfold C; rw [det_fromBlocks_zero₁₂,det_one,mul_one]

lemma DetValue.pad (v : DetValue n d) (le : n ≤ m) : DetValue m d := by
  obtain ⟨A,h,u⟩ := v
  obtain ⟨B,hb,e⟩ := binary_pad h le
  exact ⟨B,hb,e.trans u⟩

theorem M_mono : Monotone M := by
  intro n m h
  obtain ⟨A,b,u⟩ := maximizer n
  obtain ⟨B,c,e⟩ := binary_pad b h
  rw [← u,← e]; exact le_M c

lemma first_two (hn : 2 ≤ n) (hd : d ≤ 1) : Realized n d := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : j ≠ i := by simp [i,j]
  rw [realized_iff,entry_iff_inverse]
  have e : (1:Square n)⁻¹ = 1 := by
    simpa only [Matrix.mul_one] using (1:Square n).nonsing_inv_mul (by simp)
  rcases Nat.eq_zero_or_pos d with rfl|p
  · exact ⟨1,i,j,binary_one,det_one,by rw [e,one_apply,if_neg ne]; simp⟩
  exact ⟨1,i,i,binary_one,det_one,by rw [e,show d=1 by omega]; simp⟩

theorem bStar_le_b (n : ℕ) : bStar n ≤ b n :=
  Nat.findGreatest_mono (fun _ h d hd => realized_det (h d hd)) le_rfl
theorem b_le_M (n : ℕ) : b n ≤ M n := Nat.findGreatest_le _
theorem bStar_le_M (n : ℕ) : bStar n ≤ M n := (bStar_le_b n).trans (b_le_M n)

lemma lower_bStar (h : ∀ i ≤ d, Realized n i) : d ≤ bStar n :=
  Nat.le_findGreatest (realized_det (h d le_rfl)).le h
lemma one_le_bStar (h : 2 ≤ n) : 1 ≤ bStar n := lower_bStar fun _ hd => first_two h hd

theorem star_spec (h : 2 ≤ n) (hd : d ≤ bStar n) : Realized n d :=
  Nat.findGreatest_spec (P:=fun k => ∀ i ≤ k, Realized n i)
    (one_le_M n) (fun _ le => first_two h le) d hd

theorem b_spec (h : 2 ≤ n) (hd : d ≤ b n) : DetValue n d :=
  Nat.findGreatest_spec (P:=fun k => ∀ i ≤ k, DetValue n i)
    (one_le_M n) (fun _ le => realized_det (first_two h le)) d hd

theorem bStar_mono : Monotone bStar :=
  fun _ _ h => Nat.findGreatest_mono (fun _ v _ e => (v _ e).pad h) (M_mono h)
theorem b_mono : Monotone b :=
  fun _ _ h => Nat.findGreatest_mono (fun _ v _ e => (v _ e).pad h) (M_mono h)

theorem M_succ (n : ℕ) : M (n+1) ≤ (n+1)*M n := by
  obtain ⟨A,b,u⟩ := maximizer (n+1)
  rw [← u,← Nat.cast_le (α:=ℤ),Int.natCast_natAbs,det_succ_row_zero]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have h (j : Fin (n+1)) :
      |(-1:ℤ)^j.val * A 0 j * (A.submatrix Fin.succ j.succAbove).det| ≤ M n := by
    have m := le_M (A:=A.submatrix Fin.succ j.succAbove) (fun _ _ => b _ _)
    have le : |(A.submatrix Fin.succ j.succAbove).det| ≤ (M n:ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast m
    rcases b 0 j with e|e
    · simp [e]
    simpa [e,abs_mul,abs_pow] using le
  apply le_trans (sum_le_sum (fun j _ => h j)); simp

end
end BD
