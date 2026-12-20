import Proof.Acceptance
import Proof.PivotRank

/-! First failure in the distance-conditioned process. An actual prefix
has full real row rank by positive Gram determinant, hence full rational
row rank. Its row set suffices to obtain the list of primes. -/
namespace BD.Distance
open BD.Fair
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {k t L : ℕ} {H : Pad X k}

def panel (H : Pad X k) (p : Nat.Primes) (w : SeedsD X k) (t : ℕ) :=
  rows (PF p) (run H w t) (known X k t)

def stalls (H : Pad X k) (p : Nat.Primes) (i : Fin k) (w : SeedsD X k) :=
  vec (PF p) (newRow H w i) ∈ panel H p w i.val

lemma panel_succ (H : Pad X k) (p : Nat.Primes) (w : SeedsD X k) (i : Fin k) :
    panel H p w (i.val+1) =
      grow (panel H p w i.val) (vec (PF p) (newRow H w i)) := by
  have eq : rows (PF p) (run H w (i.val+1)) (known X k i.val) = panel H p w i.val := by
    rw [run_succ]
    apply rows_congr
    intro j hj
    exact updateRow_ne (by rintro rfl; simp at hj)
  rw [panel,known_succ,rows_insert,eq,run_succ,updateRow_self]

lemma panel_mono (H : Pad X k) (p : Nat.Primes) (w : SeedsD X k) {s t : ℕ}
    (st : s ≤ t) (ht : t ≤ k) : panel H p w s ≤ panel H p w t := by
  induction t,st using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    rw [panel_succ _ _ _ (⟨t,ht⟩ : Fin k)]
    exact (ih (by omega)).trans (le_grow _ _)

lemma stalls_past (H : Pad X k) (p : Nat.Primes) (w : SeedsD X k) {i j : Fin k} (lt : i < j)
    (x) : stalls H p i (Function.update w j x) ↔ stalls H p i w := by
  unfold stalls newRow panel
  rw [run_past _ _ (show i.val ≤ j.val from lt.le),Function.update_of_ne lt.ne]

def stalled (H : Pad X k) (p : Nat.Primes) (w : SeedsD X k) (t : ℕ) :=
  univ.filter (fun i : Fin k => i.val < t ∧ stalls H p i w)

@[simp] lemma mem_stalled {p : Nat.Primes} {i : Fin k} {w : SeedsD X k} :
    i ∈ stalled H p w t ↔ i.val < t ∧ stalls H p i w := by simp [stalled]

lemma stall_count (prim : PrimRows H (topSet X (Fin k))) (p : Nat.Primes)
    (w : SeedsD X k) (ht : t ≤ k) :
    Fintype.card X + t ≤ finrank (PF p) (panel H p w t) + (stalled H p w t).card := by
  induction t with
  | zero =>
    rw [panel,run_zero,known_zero,prim p,top_size]
    omega
  | succ t ih =>
    let i : Fin k := ⟨t,ht⟩
    have old := ih (by omega)
    rw [panel_succ _ _ _ i]
    by_cases h : stalls H p i w
    · have eq : stalled H p w (t+1) = insert i (stalled H p w t) := by
        ext j
        by_cases e : j = i
        · subst j; simp [h,i] at *
        have : j.val ≠ t := fun ht => e (Fin.ext ht)
        simp only [mem_stalled,mem_insert,e,false_or,Nat.lt_succ_iff,le_iff_lt_or_eq,this,or_false]
      rw [eq,card_insert_of_notMem (by simp [i])]
      have u := finrank_mono (le_grow (panel H p w i.val) (vec (PF p) (newRow H w i)))
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact Nat.succ_le_succ (old.trans (Nat.add_le_add_right u _))
    have sub : stalled H p w t ⊆ stalled H p w (t+1) := by
      intro j hj
      exact mem_stalled.mpr ⟨(mem_stalled.mp hj).1.trans (Nat.lt_succ_self _),(mem_stalled.mp hj).2⟩
    rw [rank_grow h]
    rw [← Nat.add_assoc,Nat.add_right_comm _ 1]
    exact Nat.succ_le_succ (old.trans (Nat.add_le_add_left (card_le_card sub) _))

lemma defect_stalls (prim : PrimRows H (topSet X (Fin k))) (p : Nat.Primes)
    (w : SeedsD X k) (ht : t ≤ k) :
    defect (run H w k) p + t ≤ (stalled H p w t).card + k := by
  have d := stall_count prim p w ht
  have r := finrank_mono (panel_mono H p w ht le_rfl)
  unfold panel at r
  rw [known_end,←rank_over] at r
  rw [defect,show Fintype.card (Both X k) = Fintype.card X+k by simp [Both]]
  unfold panel at d
  omega

def announce (H : Pad X k) (i : Fin k) (e : Labels X k) (w : SeedsD X k) : Nat.Primes :=
  let B := run H w (i.val+1)
  (candidates ((known X k (i.val+1)).image B) e).getD ⟨2,Nat.prime_two⟩

lemma announce_past (H : Pad X k) {i j : Fin k} (lt : i < j)
    (e : Labels X k) (w : SeedsD X k) (x) :
    announce H i e (Function.update w j x) = announce H i e w := by
  unfold announce
  rw [run_past _ _ (show i.val+1 ≤ j.val from lt)]

theorem recorded_drop (b : Binary H) (u : ready H) (nz : H.det ≠ 0) {p : Nat.Primes}
    {i : Fin k} {w : SeedsD X k} (h : stalls H p i w) :
    ∃ e, announce H i e w = p := by
  let B := run H w (i.val+1)
  let S := known X k (i.val+1)
  have bin : Binary B := run_binary b w (by omega)
  have bits : IsBitSet (S.image B) := by
    intro x hx j
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    exact bin l j
  have full : finrank ℝ (rows ℝ B S) = S.card :=
    gram_rank (run_pos u nz w (by omega))
  have lift := rank_lift (K:=ℝ) B S (fun j _ => bin j)
  rw [full] at lift
  have low : finrank (PF p) (rows (PF p) B S) < S.card := by
    change finrank (PF p) (panel H p w (i.val+1)) < (known X k (i.val+1)).card
    rw [panel_succ,grow,sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h),
      known_succ (X:=X) i,card_insert_of_notMem (by simp)]
    exact Nat.lt_succ_of_le (rows_rank_le _ _)
  obtain ⟨e,he⟩ := candidate_drop (S.image B) p bits (by
    rw [rows_image,rows_image]; exact low.trans_le lift)
  refine ⟨e,?_⟩
  change (candidates (S.image B) e).getD _ = _
  rw [he]; rfl

theorem record_stalls (b : Binary H) (u : ready H) (nz : H.det ≠ 0)
    (prim : PrimRows H (topSet X (Fin k))) {p : Nat.Primes} {w : SeedsD X k}
    (bad : L+40 < defect (run H w k) p) :
    ∃ (i : Fin k) (e : Labels X k) (s : Finset (Fin k)),
      i.val < early k L ∧ stalls H p i w ∧ announce H i e w = p ∧ s.card = 20 ∧
      ∀ j ∈ s, i < j ∧ j.val < early k L ∧ stalls H p j w := by
  let r := stalled H p w (early k L)
  have size : 20 < r.card := by
    have a := defect_stalls prim p w (t:=early k L) (Nat.sub_le _ _)
    unfold r early at *
    omega
  have pos := card_pos.mp (show 0 < r.card by omega)
  let i := r.min' pos
  have mem : i ∈ r := r.min'_mem pos
  obtain ⟨lt,mi⟩ := mem_stalled.mp mem
  obtain ⟨e,he⟩ := recorded_drop b u nz mi
  obtain ⟨s,sub,c⟩ := exists_subset_card_eq
    (show 20 ≤ (r.erase i).card by rw [card_erase_of_mem mem]; omega)
  refine ⟨i,e,s,lt,mi,he,c,?_⟩
  intro j hj
  obtain ⟨ne,mj⟩ := mem_erase.mp (sub hj)
  exact ⟨lt_of_le_of_ne (min'_le _ _ mj) ne.symm,mem_stalled.mp mj⟩

end
end BD.Distance
