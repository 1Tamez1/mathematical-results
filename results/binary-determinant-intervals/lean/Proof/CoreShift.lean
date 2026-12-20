import Proof.Cross

/-! Move an entry on a side where the full determinant does not
decrease in absolute value. Test another determinant for coprimality. -/
namespace BD.Core
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [DecidableEq X] {A : Matrix X X ℤ} {s : Finset X} {i j : X}

def shift (A : Matrix X X ℤ) (i j : X) (v : ℤ) :=
  A.updateRow i (A i + v • pick j)

lemma shift_here (A : Matrix X X ℤ) (i j : X) (v : ℤ) :
    shift A i j v i j = A i j + v := by simp [shift,pick]

lemma shift_else (A : Matrix X X ℤ) (i j : X) (v : ℤ) {a b : X} (h : a ≠ i ∨ b ≠ j) :
    shift A i j v a b = A a b := by
  by_cases e : a = i
  · subst a
    have := h.resolve_left (by simp)
    simp [shift,pick,this]
  rw [shift,updateRow_ne e]

lemma shift_out (h : i ∉ s) (A : Matrix X X ℤ) (j : X) (v : ℤ) :
    stage (shift A i j v) s = stage A s := by
  ext a
  by_cases u : a ∈ s
  · have ne : a ≠ i := by rintro rfl; contradiction
    rw [active _ u,active _ u,shift,updateRow_ne ne]
  rw [spare _ u,spare _ u]

lemma shift_in (h : i ∈ s) (A : Matrix X X ℤ) (j : X) (v : ℤ) :
    stage (shift A i j v) s = shift (stage A s) i j v := by
  ext a
  by_cases u : a = i
  · subst a
    rw [active _ h,shift,updateRow_self,shift,updateRow_self,active _ h]
  rw [shift,shift,updateRow_ne u]
  by_cases e : a ∈ s
  · rw [active _ e,updateRow_ne u,active _ e]
  rw [spare _ e,spare _ e]

lemma direction (a b : ℤ) :
    ∃ e : ℤ, e.natAbs = 1 ∧ ∀ u : ℕ, |a| ≤ |a + (e*u)*b| := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
    rcases le_total 0 b with hb|hb
    · exact ⟨1,rfl,fun u => (le_add_of_nonneg_right (by positivity)).trans (le_abs_self _)⟩
    refine ⟨-1,rfl,fun u => (le_add_of_nonneg_right ?_).trans (le_abs_self _)⟩
    exact mul_nonneg_of_nonpos_of_nonpos (by simp) hb
  rw [abs_of_nonpos ha]
  rcases le_total 0 b with hb|hb
  · refine ⟨-1,rfl,fun u => le_trans ?_ (neg_le_abs _)⟩
    have e : (-1*(u:ℤ))*b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) hb
    linarith
  refine ⟨1,rfl,fun u => le_trans ?_ (neg_le_abs _)⟩
  have e : (1*(u:ℤ))*b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hb
  linarith

variable [Fintype X]

lemma shift_det (A : Matrix X X ℤ) (i j : X) (v : ℤ) :
    (shift A i j v).det = A.det + v * cof A i j := by
  rw [shift,det_updateRow_add,updateRow_eq_self,det_updateRow_smul]
  rfl

theorem choose_shift {E D : ℤ} {l L : ℕ} (hD : D ≠ 0)
    (co : E.natAbs.Coprime D.natAbs) (hl : 2 ≤ l)
    (card : D.natAbs.primeFactors.card+1 ≤ 2^l) (long : 2^Sieve.searchBits l ≤ L)
    (A : Matrix X X ℤ) (i j : X) (b : ℤ) :
    ∃ v : ℤ, |v| ≤ L ∧ |A.det| ≤ |(shift A i j v).det| ∧
        (b+v*E).natAbs.Coprime D.natAbs := by
  obtain ⟨e,he,dir⟩ := direction A.det (cof A i j)
  have hc : (e*E).natAbs.Coprime D.natAbs := by rw [Int.natAbs_mul,he,one_mul]; exact co
  obtain ⟨u,_,h,r⟩ := Sieve.affine hD hc b hl card long
  refine ⟨e*u,?_,by rw [shift_det]; exact dir u,?_⟩
  · rw [←Int.natCast_natAbs,Int.natAbs_mul,he,one_mul,Int.natAbs_natCast]
    exact_mod_cast h
  rw [show b + e*u*E = e*E*u+b by ring]
  exact r

lemma first_neighbor (h : i ∉ s) (A : Matrix X X ℤ) (j : X) (v : ℤ) :
    ((stage (shift A i j v) s).updateRow j (shift A i j v i)).det =
      ((stage A s).updateRow j (A i)).det + v * (stage A (s.erase j)).det := by
  rw [shift_out h,shift,updateRow_self,det_updateRow_add,det_updateRow_smul,retire]

lemma second_neighbor (hi : i ∉ s) (hj : j ∈ s) (A : Matrix X X ℤ) (v : ℤ) :
    ((stage (shift A j i v) s).updateRow i (pick j)).det =
      ((stage A s).updateRow i (pick j)).det + v * -(stage A (s.erase j)).det := by
  have ne : i ≠ j := by rintro rfl; contradiction
  rw [shift_in hj,shift,updateRow_comm _ ne.symm,det_updateRow_add,det_updateRow_smul,
    cofactor_swap _ (spare _ hi) ne,retire]
  have e : ((stage A s).updateRow i (pick j)).updateRow j (stage A s j) =
      (stage A s).updateRow i (pick j) := by
    rw [updateRow_comm _ ne,updateRow_eq_self]
  rw [e]

lemma first_stable (hi : i ∉ s) (hj : j ∈ s) (A : Matrix X X ℤ) (v : ℤ) :
    (stage (shift A j i v) s).det = (stage A s).det ∧
    ((stage (shift A j i v) s).updateRow j (shift A j i v i)).det =
      ((stage A s).updateRow j (A i)).det := by
  have ne : i ≠ j := by rintro rfl; contradiction
  rw [shift_in hj,shift,shift,updateRow_idem,updateRow_ne ne]
  refine ⟨?_,rfl⟩
  rw [←spare A hi,det_updateRow_add_smul_self _ ne.symm]

end
end BD.Core
