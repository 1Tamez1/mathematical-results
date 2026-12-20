import Proof.TrialStep
import Proof.Frame

/-! Sample every unreserved new row in a fixed order. The draw itself
uses only the index list and the integer box. -/
namespace BD.Trial
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {T : ℕ} [NeZero T]
  {s I : Finset X} {j : X} {A : Matrix X X ℤ} {k : ℕ}

def lines (T : ℕ) [NeZero T] (L : List X) : Matrix X X ℤ → Draw (Matrix X X ℤ) :=
  L.foldr (fun i next M =>
    (Draw.sample (id : (X → Fin T) → (X → Fin T))).bind fun w =>
      next (M.updateRow i (unpack w))) Draw.pure

def Filled (A : Matrix X X ℤ) (s I : Finset X) (k : ℕ) (B : Matrix X X ℤ) :=
  PrimRows B (s ∪ I) ∧ B.det ≠ 0 ∧ |A.det| ≤ |B.det| ∧
  (∀ i j, |B i j| ≤ (2:ℤ)^k) ∧ ∀ i ∉ I, B i = A i

theorem lines_bound (ok : PrimRows A s) (nz : A.det ≠ 0)
    (h : ∀ i j, |A i j| ≤ (2:ℤ)^k) (sz : T = 2^k) (ht : 65536 ≤ T)
    (big : 64 * ((Fintype.card X + k)*Fintype.card X) ≤ T)
    (L : List X) (distinct : L.Nodup) (hj : j ∉ L) (js : j ∉ s) (uj : A j = pick j)
    (ui : ∀ i ∈ L, A i = pick i) (dis : ∀ i ∈ L, i ∉ s) :
    rate^L.length ≤ (lines T L A).prob (Filled A s L.toFinset k) := by
  induction L generalizing s A with
  | nil =>
    have me : Filled A s ([] : List X).toFinset k A :=
      ⟨by simpa using ok,nz,le_rfl,h,fun _ _ => rfl⟩
    change rate^0 ≤ (Draw.pure A).prob _
    rw [Draw.pure_prob,flag_of _ me,pow_zero]
  | cons i L ih =>
    obtain ⟨hi,dist⟩ := List.nodup_cons.mp distinct
    have e : i ∈ i::L := List.mem_cons_self
    have ne : i ≠ j := by rintro rfl; contradiction
    have si := dis i e
    let P (w : X → Fin T) := |A.det| ≤ |minorAt A i w| ∧
      ∀ p : Nat.Primes, vec (PF p) (unpack w) ∉ rows (PF p) A s
    have p : rate ≤ (Draw.sample (id : (X → Fin T) → (X → Fin T))).prob P := by
      rw [Draw.sample_prob]
      exact row_frequency si js ne (ui i e) uj nz h sz ht big
    rw [List.length_cons,pow_succ',List.toFinset_cons]
    change _ ≤ ((Draw.sample (id : (X → Fin T) → (X → Fin T))).bind fun w =>
      lines T L (A.updateRow i (unpack w))).prob _
    apply Draw.bind_ge p (pow_nonneg rate_pos.le _)
    rintro w ⟨ret,fr⟩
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
    have same (u) (hu : u ∈ L) : D u = pick u := by
      have n : u ≠ i := by rintro rfl; contradiction
      exact (updateRow_ne n).trans (ui _ (List.mem_cons_of_mem _ hu))
    have skip (u) (hu : u ∈ L) : u ∉ insert i s := by
      rw [mem_insert,not_or]
      exact ⟨by rintro rfl; contradiction, dis _ (List.mem_cons_of_mem _ hu)⟩
    have q := ih (grow_primitive ok si _ fr) d0 hd dist
      (fun hh => hj (List.mem_cons_of_mem _ hh)) (by simp [js,ne.symm])
      ((updateRow_ne ne.symm).trans uj) same skip
    apply q.trans
    apply Draw.mono
    rintro B ⟨pr,nB,dt,bd,keep⟩
    refine ⟨?_,nB,ret.trans dt,bd,?_⟩
    · simpa only [union_insert,insert_union] using pr
    intro a ha
    rw [mem_insert,not_or] at ha
    exact (keep _ ha.2).trans (updateRow_ne ha.1)

theorem fill_bound (ok : PrimRows A s) (nz : A.det ≠ 0)
    (h : ∀ i j, |A i j| ≤ (2:ℤ)^k) (sz : T = 2^k) (ht : 65536 ≤ T)
    (big : 64 * ((Fintype.card X + k)*Fintype.card X) ≤ T)
    (I : Finset X) (hj : j ∉ I) (js : j ∉ s) (uj : A j = pick j)
    (ui : ∀ i ∈ I, A i = pick i) (dis : ∀ i ∈ I, i ∉ s) :
    rate^I.card ≤ (lines T I.toList A).prob (Filled A s I k) := by
  simpa using lines_bound ok nz h sz ht big I.toList I.nodup_toList
    (by simpa using hj) js uj (by simpa using ui) (by simpa using dis)

end
end BD.Trial
