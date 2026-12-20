import Proof.CoprimeWindow
import Proof.Primitivity

/-! A rank argument for the two neighbouring minors of a bordered
square. The unused rows in a partial square are unit rows. -/
namespace BD.Core
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {K : Type} [Field K]
  {A : Matrix X X ℤ} {s : Finset X} {i j : X}

lemma rank_with_spare {y : X → ℤ} (hy : ((A.updateRow i y).det : K) ≠ 0) :
    finrank K (rows K A (univ.erase i)) + 1 = Fintype.card X := by
  rw [integer_det_test,erase_update] at hy
  have a := rank_grow_le (rows K A (univ.erase i)) (vec K y)
  have b := rows_rank_le (K:=K) A (univ.erase i)
  have sz := (card_erase_add_one (mem_univ i)).trans card_univ
  omega

lemma forced_mem {x : X → ℤ} (hz : ((A.updateRow i x).det : K) = 0)
    (rk : finrank K (rows K A (univ.erase i)) + 1 = Fintype.card X) :
    vec K x ∈ rows K A (univ.erase i) := by
  by_contra v
  apply (show ((A.updateRow i x).det : K) ≠ 0 from ?_) hz
  rw [integer_det_test,erase_update,rank_grow v,rk]

theorem crossing {x y : X → ℤ} (hz : (A.det : K) = 0)
    (hx : ((A.updateRow j x).det : K) ≠ 0)
    (hy : ((A.updateRow i y).det : K) ≠ 0) :
    ((A.updateRow i x).det : K) ≠ 0 := by
  intro z
  have rk := rank_with_spare hy
  have ai : vec K (A i) ∈ rows K A (univ.erase i) :=
    forced_mem (by rw [updateRow_eq_self]; exact hz) rk
  have inc : rows K (A.updateRow j x) univ ≤ rows K A (univ.erase i) := by
    apply rows_le.mpr
    intro k _
    by_cases kj : k = j
    · subst k
      rw [updateRow_self]
      exact forced_mem z rk
    rw [updateRow_ne kj]
    by_cases ki : k = i
    · subst k
      exact ai
    exact mem_rows (mem_erase.mpr ⟨ki,mem_univ _⟩)
  have h := finrank_mono inc
  rw [(integer_det_test K _).mp hx] at h
  omega

lemma prime_nonzero {p : ℕ} (hp : Nat.Prime p) {z D : ℤ} (h : z.natAbs.Coprime D.natAbs)
    (dvd : p ∣ D.natAbs) : (z : ZMod p) ≠ 0 := by
  intro e
  have d := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,d,dvd⟩ h

theorem crossing_coprime {x y : X → ℤ}
    (hx : (A.updateRow j x).det.natAbs.Coprime A.det.natAbs)
    (hy : (A.updateRow i y).det.natAbs.Coprime A.det.natAbs) :
    (A.updateRow i x).det.natAbs.Coprime A.det.natAbs := by
  by_contra no
  obtain ⟨p,hp,bad,dvd⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  haveI : Fact p.Prime := ⟨hp⟩
  have h := crossing (K:=ZMod p)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr dvd))
    (prime_nonzero hp hx dvd) (prime_nonzero hp hy dvd)
  exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr bad))

def stage (A : Matrix X X ℤ) (s : Finset X) : Matrix X X ℤ :=
  of (fun i => if i ∈ s then A i else pick i)

omit [Fintype X] in
lemma active (A : Matrix X X ℤ) (h : i ∈ s) : stage A s i = A i := if_pos h

omit [Fintype X] in
lemma spare (A : Matrix X X ℤ) (h : i ∉ s) : stage A s i = pick i := if_neg h

omit [Fintype X] in
lemma advance (A : Matrix X X ℤ) (i : X) (s : Finset X) :
    stage A (insert i s) = (stage A s).updateRow i (A i) := by
  ext j
  by_cases e : j = i
  · subst j; rw [active _ (mem_insert_self _ _),updateRow_self]
  rw [updateRow_ne e]; simp [stage,e]

omit [Fintype X] in
lemma retire (A : Matrix X X ℤ) (j : X) (s : Finset X) :
    (stage A s).updateRow j (pick j) = stage A (s.erase j) := by
  ext k
  by_cases e : k = j
  · subst k; rw [spare _ (notMem_erase _ _),updateRow_self]
  rw [updateRow_ne e]; simp [stage,e]

lemma cofactor_swap (M : Matrix X X ℤ) (hi : M i = pick i) (ne : i ≠ j) :
    ((M.updateRow i (pick j)).updateRow j (pick i)).det = -(M.updateRow j (pick j)).det := by
  have eq : (M.updateRow i (pick j)).updateRow j (pick i) =
      (M.updateRow j (pick j)).submatrix (Equiv.swap i j) id := by
    ext k l
    by_cases a : k = i
    · subst k
      rw [updateRow_ne ne,updateRow_self,submatrix_apply,Equiv.swap_apply_left,updateRow_self]
      rfl
    by_cases b : k = j
    · subst k
      rw [updateRow_self,submatrix_apply,Equiv.swap_apply_right,updateRow_ne ne,hi]
      rfl
    rw [updateRow_ne b,updateRow_ne a,submatrix_apply,Equiv.swap_apply_of_ne_of_ne a b,
      updateRow_ne b]
    rfl
  rw [eq,det_permute,Equiv.Perm.sign_swap ne]
  simp

end
end BD.Core
