import Proof.ColumnPairs

/-! Two bordered minors obtained from identity placeholder rows.
Conditioning on the first minor leaves a fresh coordinate for the second. -/
namespace BD
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {K : Type} [Field K]
    {A : Matrix X X ℤ} {s : Finset X} {i j : X} {T k : ℕ} [NeZero T]

lemma dependent_row (hi : i ∉ s) (x : X → ℤ) (h : vec K x ∈ rows K A s) :
    ((A.updateRow i x).det : K) = 0 := by
  let B := A.updateRow i x
  let U := (univ : Finset X).erase i
  have sub : s ⊆ U := by
    intro j hj
    exact mem_erase.mpr ⟨by rintro rfl; exact hi hj,mem_univ _⟩
  have e : rows K B univ ≤ rows K A U := by
    apply rows_le.mpr
    intro j _
    by_cases ne : j = i
    · subst j; rw [show B i = x from updateRow_self]; exact rows_mono sub h
    rw [show B j = A j from updateRow_ne ne]
    exact mem_rows (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have bd := (finrank_mono e).trans (rows_rank_le _ _)
  by_contra v
  have eq := (integer_det_test K B).mp v
  rw [eq] at bd
  have c : U.card+1 = Fintype.card X := (card_erase_add_one (mem_univ i)).trans card_univ
  omega

def minorAt (A : Matrix X X ℤ) (i : X) (w : X → Fin T) := (A.updateRow i (unpack w)).det

lemma minor_change (A : Matrix X X ℤ) (i j : X) (w : X → Fin T) (a b : Fin T) :
    minorAt A i (Function.update w j a) - minorAt A i (Function.update w j b) =
      ((a.val:ℤ)-b.val) * (A.updateRow i (pick j)).det := by
  have eq : unpack (Function.update w j a) =
      ((a.val:ℤ)-b.val) • pick j + unpack (Function.update w j b) := by
    rw [← sub_eq_iff_eq_add,unpack_delta,pick,← Pi.single_smul,smul_eq_mul,mul_one]
  rw [minorAt,minorAt,eq,det_updateRow_add,det_updateRow_smul,add_sub_cancel_right]

lemma minor_slope (hi : A i = pick i) (w : X → Fin T) (a b : Fin T) :
    minorAt A i (Function.update w i a) - minorAt A i (Function.update w i b) =
      ((a.val:ℤ)-b.val)*A.det := by rw [minor_change,← hi,updateRow_eq_self]

lemma minor_fixed (hj : A j = pick j) (ne : i ≠ j) (w : X → Fin T) (a : Fin T) :
    minorAt A i (Function.update w j a) = minorAt A i w := by
  have h := minor_change A i j w a (w j)
  rw [Function.update_eq_self,← hj,det_updateRow_eq_zero ne.symm,mul_zero] at h
  exact sub_eq_zero.mp h

lemma minor_count (h : ∀ i j, |A i j| ≤ (2:ℤ)^k) (sz : T = 2^k)
    (i : X) (w : X → Fin T) :
    (divisors (minorAt A i w)).card ≤ (Fintype.card X + k)*Fintype.card X := by
  apply (divisors_card _).trans
  apply det_count (k:=k)
  intro j l
  rw [updateRow_apply]
  split
  · have := box_entry_bound w l
    exact this.trans (by exact_mod_cast sz.le)
  exact h _ _

/-- The excluded open interval has length two. On each side of zero
at most one integer digit makes the new magnitude smaller. -/
lemma keep_minor (hi : A i = pick i) :
    pr (fun w : X → Fin T => |minorAt A i w| < |A.det|) ≤ 1/(T:ℝ) + 1/(T:ℝ) := by
  rw [pr_resample i]
  apply expect_le univ_nonempty
  intro w _
  let f (a : Fin T) := minorAt A i (Function.update w i a)
  have bd (a b : Fin T) (ne : a ≠ b) : |A.det| ≤ |f a - f b| := by
    have l : (1:ℤ) ≤ |(a.val:ℤ) - b.val| := by
      have e : a.val ≠ b.val := fun e => ne (Fin.ext e)
      have := abs_pos.mpr (sub_ne_zero.mpr (show (a.val:ℤ) ≠ b.val by exact_mod_cast e))
      omega
    unfold f
    rw [minor_slope hi,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) l
  let P (a : Fin T) := 0 ≤ f a ∧ f a < |A.det|
  let Q (a : Fin T) := f a < 0 ∧ -f a < |A.det|
  have u : pr P ≤ 1/(T:ℝ) := by
    apply pr_unique
    intro a b ha hb
    by_contra ne
    unfold P at ha hb
    exact (bd a b ne).not_gt (abs_lt.mpr (by omega))
  have v : pr Q ≤ 1/(T:ℝ) := by
    apply pr_unique
    intro a b ha hb
    by_contra ne
    unfold Q at ha hb
    exact (bd a b ne).not_gt (abs_lt.mpr (by omega))
  apply le_trans _ ((pr_or P Q).trans (add_le_add u v))
  apply pr_mono
  intro a ha
  change |f a| < _ at ha
  unfold P Q
  rw [abs_lt] at ha
  omega

lemma minor_mod_bound (hj : A j = pick j) (w : X → Fin T) (p : Nat.Primes)
    (hp : T < p.val) (hz : (A.det : PF p) ≠ 0) :
    pr (fun a => (minorAt A j (Function.update w j a) : PF p) = 0) ≤ 1/(T:ℝ) := by
  apply le_trans _ (atom_large hp).le
  apply pr_residue
  intro a b ha hb
  have e := congrArg (fun z : ℤ => (z:PF p)) (minor_slope hj w a b)
  simp only [Int.cast_sub,Int.cast_mul,ha,hb,Int.cast_natCast,sub_self] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right hz)

def lateFailure (A : Matrix X X ℤ) (i j : X) (w : X → Fin T) :=
  ∃ p ∈ divisors (minorAt A i w), T < p.val ∧ (A.det : PF p) ≠ 0 ∧
    (minorAt A j w : PF p) = 0

lemma late_bound (hj : A j = pick j) (ne : i ≠ j)
    (h : ∀ i j, |A i j| ≤ (2:ℤ)^k) (sz : T = 2^k)
    (big : 64 * ((Fintype.card X + k)*Fintype.card X) ≤ T) :
    pr (lateFailure (T:=T) A i j) ≤ 1/64 := by
  rw [pr_resample j]
  apply expect_le univ_nonempty
  intro w _
  simp only [lateFailure,minor_fixed hj ne]
  apply large_union (divisors (minorAt A i w))
    ((Nat.mul_le_mul_left 64 (minor_count h sz i w)).trans big)
  intro p _ hp
  by_cases z : (A.det : PF p) = 0
  · rw [pr_false (fun _ hw => hw.1 z)]
    positivity
  exact (pr_mono (fun _ hw => hw.2)).trans (minor_mod_bound hj w p hp z)

end
end BD
