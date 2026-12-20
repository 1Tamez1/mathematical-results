import Proof.Minor

/-! Filling identity placeholders one at a time until only one remains. -/
namespace BD
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
    {s : Finset X} {i j : X} {T k : ℕ} [NeZero T]

def PrimRows (A : Matrix X X ℤ) (s : Finset X) :=
  ∀ p : Nat.Primes, finrank (PF p) (rows (PF p) A s) = s.card

lemma enough_space (hi : i ∉ s) (hj : j ∉ s) (ne : i ≠ j) :
    s.card+2 ≤ Fintype.card X := by
  have h := card_le_univ (insert i (insert j s))
  rw [card_insert_of_notMem (by simp [ne,hi]),card_insert_of_notMem hj] at h
  exact h

lemma grow_primitive (ok : PrimRows A s) (hi : i ∉ s) (x : X → ℤ)
    (fresh : ∀ p : Nat.Primes, vec (PF p) x ∉ rows (PF p) A s) :
    PrimRows (A.updateRow i x) (insert i s) := by
  intro p
  have same : rows (PF p) (A.updateRow i x) s = rows (PF p) A s :=
    rows_congr fun j hj => updateRow_ne (by rintro rfl; contradiction)
  rw [rows_insert,same,updateRow_self,rank_grow (fresh p),ok p,card_insert_of_notMem hi]

lemma row_frequency (hi : i ∉ s) (hj : j ∉ s) (ne : i ≠ j)
    (ui : A i = pick i) (uj : A j = pick j) (nz : A.det ≠ 0)
    (h : ∀ i j, |A i j| ≤ (2:ℤ)^k) (sz : T = 2^k) (ht : 65536 ≤ T)
    (big : 64 * ((Fintype.card X + k)*Fintype.card X) ≤ T) :
    1/16 ≤ pr (fun w : X → Fin T => |A.det| ≤ |minorAt A i w| ∧
      ∀ p : Nat.Primes, vec (PF p) (unpack w) ∉ rows (PF p) A s) := by
  let g (p : Nat.Primes) (w : X → Fin T) := vec (PF p) (unpack w) ∈ rows (PF p) A s
  have cost (p) : pr (g p) ≤ atom T p.val ^ 2 :=
    box_bound (rows (PF p) A s) 2
      ((Nat.add_le_add_right (rows_rank_le _ _) 2).trans (enough_space hi hj ne))
  have small := pr_sieve ht g (fun p _ => cost p)
  have size := (divisors_card _).trans (det_count A h)
  have lg := large_union (divisors A.det) ((Nat.mul_le_mul_left 64 size).trans big) g
    (fun p _ hp => (cost p).trans (square_atom_large hp))
  have post := late_bound uj ne h sz big
  have slim : pr (fun w : X → Fin T => |minorAt A i w| < |A.det|) ≤ 1/64 :=
    (keep_minor ui).trans (by
      have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<128)
        (by exact_mod_cast (show 128 ≤ T by omega) : (128:ℝ) ≤ T)
      linarith)
  have union : pr (fun w : X → Fin T => |minorAt A i w| < |A.det| ∨
      (∃ p : Nat.Primes, p.val ≤ T ∧ g p w) ∨
      (∃ p ∈ divisors A.det, T < p.val ∧ g p w) ∨ lateFailure A i j w) ≤ 15/16 := by
    apply le_trans _
      (show (1:ℝ)/64+(7/8+(1/64+1/64)) ≤ 15/16 by norm_num)
    apply le_trans (pr_or _ _)
    apply add_le_add slim
    apply le_trans (pr_or _ _)
    apply add_le_add small
    exact (pr_or _ _).trans (add_le_add lg post)
  apply pr_good union
  intro w good
  have retain : |A.det| ≤ |minorAt A i w| := le_of_not_gt (fun e => good (Or.inl e))
  refine ⟨retain,?_⟩
  intro p hp
  rcases le_or_gt p.val T with e|e
  · exact good (Or.inr (Or.inl ⟨p,e,hp⟩))
  by_cases z : (A.det : PF p) = 0
  · exact good (Or.inr (Or.inr (Or.inl ⟨p,(mem_divisors nz).mpr z,e,hp⟩)))
  have hn : minorAt A i w ≠ 0 := by
    intro z
    rw [z,abs_zero] at retain
    exact nz (abs_nonpos_iff.mp retain)
  have hz : (minorAt A i w : PF p) = 0 := dependent_row hi _ hp
  exact good (Or.inr (Or.inr (Or.inr ⟨p,(mem_divisors hn).mpr hz,e,z,dependent_row hj _ hp⟩)))

lemma safe_row (hi : i ∉ s) (hj : j ∉ s) (ne : i ≠ j)
    (ui : A i = pick i) (uj : A j = pick j) (nz : A.det ≠ 0)
    (h : ∀ i j, |A i j| ≤ (2:ℤ)^k) (sz : T = 2^k) (ht : 65536 ≤ T)
    (big : 64 * ((Fintype.card X + k)*Fintype.card X) ≤ T) :
    ∃ w : X → Fin T, |A.det| ≤ |minorAt A i w| ∧
      ∀ p : Nat.Primes, vec (PF p) (unpack w) ∉ rows (PF p) A s := by
  exact pr_exists_pos (lt_of_lt_of_le (by norm_num)
    (row_frequency hi hj ne ui uj nz h sz ht big))

lemma fill (ok : PrimRows A s) (nz : A.det ≠ 0)
    (h : ∀ i j, |A i j| ≤ (2:ℤ)^k) (sz : T = 2^k) (ht : 65536 ≤ T)
    (big : 64 * ((Fintype.card X + k)*Fintype.card X) ≤ T)
    (I : Finset X) (hj : j ∉ I) (js : j ∉ s) (uj : A j = pick j)
    (ui : ∀ i ∈ I, A i = pick i) (dis : ∀ i ∈ I, i ∉ s) :
    ∃ B : Matrix X X ℤ, PrimRows B (s ∪ I) ∧ B.det ≠ 0 ∧
      |A.det| ≤ |B.det| ∧ (∀ i j, |B i j| ≤ (2:ℤ)^k) ∧
      ∀ i ∉ I, B i = A i := by
  induction I using Finset.induction_on generalizing s A with
  | empty => exact ⟨A,by simpa using ok,nz,by simp,h,fun _ _ => rfl⟩
  | @insert i I hi ih =>
    have e := mem_insert_self i I
    have ne : i ≠ j := by rintro rfl; contradiction
    have si := dis i e
    obtain ⟨w,ret,fr⟩ := safe_row si js ne (ui i e) uj nz h sz ht big
    let D := A.updateRow i (unpack w)
    change |A.det| ≤ |D.det| at ret
    have d0 : D.det ≠ 0 := by
      intro z
      rw [z,abs_zero] at ret
      exact nz (abs_nonpos_iff.mp ret)
    have hd (u v) : |D u v| ≤ (2:ℤ)^k := by
      by_cases eq : u = i
      · subst u; unfold D; rw [updateRow_self]
        exact (box_entry_bound w v).trans (by exact_mod_cast sz.le)
      rw [show D u = A u from updateRow_ne eq]; exact h u v
    have same (u) (hu : u ∈ I) : D u = pick u := by
      have n : u ≠ i := by rintro rfl; contradiction
      exact (updateRow_ne n).trans (ui _ (mem_insert_of_mem hu))
    have skip (u) (hu : u ∈ I) : u ∉ insert i s := by
      rw [mem_insert,not_or]
      exact ⟨by rintro rfl; contradiction,dis _ (mem_insert_of_mem hu)⟩
    obtain ⟨B,pr,nB,dt,bd,keep⟩ := ih (grow_primitive ok si _ fr) d0 hd
      (fun hh => hj (mem_insert_of_mem hh)) (by simp [js,ne.symm])
      ((updateRow_ne ne.symm).trans uj) same skip
    refine ⟨B,?_,nB,?_,bd,?_⟩
    · simpa only [union_insert,insert_union] using pr
    · exact ret.trans dt
    intro u hu
    rw [mem_insert,not_or] at hu
    exact (keep u hu.2).trans (updateRow_ne hu.1)

end
end BD
