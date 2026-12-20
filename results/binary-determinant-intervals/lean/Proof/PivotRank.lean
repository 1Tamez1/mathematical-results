import Proof.PivotRow

/-! Each row either increases rank or records a prime dividing the
current nonzero determinant. The whole prefix, including the list
recorded at one step, is stable under every later resampling. -/
namespace BD.Fair
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {k t L : ℕ} {H : Pad X k}

def space (H : Pad X k) (p : Nat.Primes) (w : Seeds X k) (t : ℕ) :=
  rows (PF p) (history H w t) (known X k t)

def miss (H : Pad X k) (p : Nat.Primes) (i : Fin k) (w : Seeds X k) :=
  vec (PF p) (nextRow H w i) ∈ space H p w i.val

lemma space_succ (H : Pad X k) (p : Nat.Primes) (w : Seeds X k) (i : Fin k) :
    space H p w (i.val+1) =
      grow (space H p w i.val) (vec (PF p) (nextRow H w i)) := by
  have eq : rows (PF p) (history H w (i.val+1)) (known X k i.val) = space H p w i.val := by
    rw [history_succ]
    apply rows_congr
    intro j hj
    exact updateRow_ne (by rintro rfl; simp at hj)
  rw [space,known_succ,rows_insert,eq,history_succ,updateRow_self]

lemma space_mono (H : Pad X k) (p : Nat.Primes) (w : Seeds X k) {s t : ℕ}
    (st : s ≤ t) (ht : t ≤ k) : space H p w s ≤ space H p w t := by
  induction t,st using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    rw [space_succ _ _ _ (⟨t,ht⟩ : Fin k)]
    exact (ih (by omega)).trans (le_grow _ _)

lemma miss_past (H : Pad X k) (p : Nat.Primes) (w : Seeds X k) {i j : Fin k} (lt : i < j)
    (x) : miss H p i (Function.update w j x) ↔ miss H p i w := by
  unfold miss nextRow space
  rw [history_past _ _ (show i.val ≤ j.val from lt.le),Function.update_of_ne lt.ne]

def losses (H : Pad X k) (p : Nat.Primes) (w : Seeds X k) (t : ℕ) :=
  univ.filter (fun i : Fin k => i.val < t ∧ miss H p i w)

@[simp] lemma mem_losses {p : Nat.Primes} {i : Fin k} {w : Seeds X k} :
    i ∈ losses H p w t ↔ i.val < t ∧ miss H p i w := by simp [losses]

lemma rank_count (prim : PrimRows H (topSet X (Fin k))) (p : Nat.Primes)
    (w : Seeds X k) (ht : t ≤ k) :
    Fintype.card X + t ≤ finrank (PF p) (space H p w t) + (losses H p w t).card := by
  induction t with
  | zero =>
    rw [space,history_zero,known_zero,prim p,top_size]
    omega
  | succ t ih =>
    let i : Fin k := ⟨t,ht⟩
    have old := ih (by omega)
    rw [space_succ _ _ _ i]
    by_cases h : miss H p i w
    · have eq : losses H p w (t+1) = insert i (losses H p w t) := by
        ext j
        by_cases e : j = i
        · subst j; simp [h,i] at *
        have : j.val ≠ t := fun ht => e (Fin.ext ht)
        simp only [mem_losses,mem_insert,e,false_or,Nat.lt_succ_iff,le_iff_lt_or_eq,this,or_false]
      rw [eq,card_insert_of_notMem (by simp [i])]
      have u := finrank_mono (le_grow (space H p w i.val) (vec (PF p) (nextRow H w i)))
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact Nat.succ_le_succ (old.trans (Nat.add_le_add_right u _))
    have sub : losses H p w t ⊆ losses H p w (t+1) := by
      intro j hj
      exact mem_losses.mpr ⟨(mem_losses.mp hj).1.trans (Nat.lt_succ_self _),(mem_losses.mp hj).2⟩
    rw [rank_grow h]
    rw [← Nat.add_assoc,Nat.add_right_comm _ 1]
    exact Nat.succ_le_succ (old.trans (Nat.add_le_add_left (card_le_card sub) _))

lemma accumulated (prim : PrimRows H (topSet X (Fin k))) (p : Nat.Primes)
    (w : Seeds X k) (ht : t ≤ k) :
    defect (history H w k) p + t ≤ (losses H p w t).card + k := by
  have d := rank_count prim p w ht
  have r := finrank_mono (space_mono H p w ht le_rfl)
  unfold space at r
  rw [known_end,←rank_over] at r
  rw [defect,show Fintype.card (Both X k) = Fintype.card X+k by simp [Both]]
  unfold space at d
  omega

def atPrime (s : Finset Nat.Primes) (j : ℕ) : Nat.Primes :=
  if h : j < s.card then (s.equivFin.symm ⟨j,h⟩).val else ⟨2,Nat.prime_two⟩

lemma atPrime_has {s : Finset Nat.Primes} {p : Nat.Primes} {n : ℕ} (h : p ∈ s)
    (sz : s.card ≤ n*n) : ∃ j : slots n, atPrime s j.val = p := by
  let z : s := ⟨p,h⟩
  let a := s.equivFin z
  refine ⟨⟨a.val,by have := a.isLt; omega⟩,?_⟩
  simp only [atPrime,dif_pos a.isLt,Fin.eta,a,Equiv.symm_apply_apply]
  rfl

abbrev Labels (X : Type) (k : ℕ) [Fintype X] := slots (Fintype.card (Both X k))

def recorded (H : Pad X k) (i : Fin k) (e : Labels X k) (w : Seeds X k) : Nat.Primes :=
  atPrime (divisors (history H w (i.val+1)).det) e.val

lemma recorded_past (H : Pad X k) {i j : Fin k} (lt : i < j)
    (e : Labels X k) (w : Seeds X k) (x) :
    recorded H i e (Function.update w j x) = recorded H i e w := by
  unfold recorded
  rw [history_past _ _ (show i.val+1 ≤ j.val from lt)]

theorem miss_records (b : Binary H) (u : ready H) (nz : H.det ≠ 0) {p : Nat.Primes}
    {i : Fin k} {w : Seeds X k} (h : miss H p i w) :
    ∃ e, recorded H i e w = p := by
  apply atPrime_has _ (binary_count (history_binary b w (show i.val+1 ≤ k by omega)))
  apply (mem_divisors (history_ne u nz _ (by omega))).mpr
  rw [history_succ]
  exact dependent_row (by simp) _ h

def early (k L : ℕ) := k-(L+20)

theorem capture (b : Binary H) (u : ready H) (nz : H.det ≠ 0)
    (prim : PrimRows H (topSet X (Fin k))) {p : Nat.Primes} {w : Seeds X k}
    (bad : L+40 < defect (history H w k) p) :
    ∃ (i : Fin k) (e : Labels X k) (s : Finset (Fin k)),
      i.val < early k L ∧ miss H p i w ∧ recorded H i e w = p ∧ s.card = 20 ∧
      ∀ j ∈ s, i < j ∧ j.val < early k L ∧ miss H p j w := by
  let r := losses H p w (early k L)
  have size : 20 < r.card := by
    have a := accumulated prim p w (t:=early k L) (Nat.sub_le _ _)
    unfold r early at *
    omega
  have pos := card_pos.mp (show 0 < r.card by omega)
  let i := r.min' pos
  have mem : i ∈ r := r.min'_mem pos
  obtain ⟨lt,mi⟩ := mem_losses.mp mem
  obtain ⟨e,he⟩ := miss_records b u nz mi
  obtain ⟨s,sub,c⟩ := exists_subset_card_eq
    (show 20 ≤ (r.erase i).card by rw [card_erase_of_mem mem]; omega)
  refine ⟨i,e,s,lt,mi,he,c,?_⟩
  intro j hj
  obtain ⟨ne,mj⟩ := mem_erase.mp (sub hj)
  exact ⟨lt_of_le_of_ne (min'_le _ _ mj) ne.symm,mem_losses.mp mj⟩

end
end BD.Fair
