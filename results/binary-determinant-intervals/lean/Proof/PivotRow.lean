import Proof.FairFrame

/-! A binary replacement for distance conditioning. At every step
a single pivot bit keeps at least half the old determinant. -/
namespace BD.Fair
open Finset Matrix Module Submodule Presentation.DetRange
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {i : X} {A : Matrix X X ℤ}

def force (A : Matrix X X ℤ) (i : X) (w : X → Bool) : X → Bool :=
  if |A.det| ≤ 2*|(A.updateRow i (bitrow (Function.update w i true))).det| then
    Function.update w i true
  else Function.update w i false

lemma force_det (h : A i = pick i) (w : X → Bool) :
    |A.det| ≤ 2*|(A.updateRow i (bitrow (force A i w))).det| := by
  unfold force
  split
  · assumption
  rename_i bad
  let a := bitrow (Function.update w i true)
  let b := bitrow (Function.update w i false)
  have e : a = pick i + b := sub_eq_iff_eq_add.mp (bitrow_diff w i)
  have d : (A.updateRow i a).det - (A.updateRow i b).det = A.det := by
    rw [e,det_updateRow_add,←h,updateRow_eq_self,add_sub_cancel_right]
  have z := abs_sub (A.updateRow i a).det (A.updateRow i b).det
  rw [d] at z
  change ¬ |A.det| ≤ 2*|(A.updateRow i a).det| at bad
  change |A.det| ≤ 2*|(A.updateRow i b).det|
  omega

lemma force_bound (A : Matrix X X ℤ) (i : X) (P : (X → Bool) → Prop) :
    pr (fun w => P (force A i w)) ≤ 2*pr P := by
  rw [pr_resample i P,pr,mul_expect]
  apply expect_le_expect
  intro w _
  rw [pr,avg_bool,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold force
  split
  · exact le_add_of_nonneg_right (flag_nn _)
  exact le_add_of_nonneg_left (flag_nn _)

abbrev Both (X : Type) (k : ℕ) := X ⊕ Fin k
abbrev Pad (X : Type) (k : ℕ) := Matrix (Both X k) (Both X k) ℤ
abbrev Seeds (X : Type) (k : ℕ) := Fin k → Both X k → Bool
variable {k t : ℕ}

def known (X : Type) (k t : ℕ) [Fintype X] : Finset (Both X k) :=
  univ.filter (Sum.elim (fun _ => True) (fun i => i.val < t))

@[simp] lemma known_left (i : X) : Sum.inl i ∈ known X k t := by simp [known]
@[simp] lemma known_right (i : Fin k) : Sum.inr i ∈ known X k t ↔ i.val < t := by simp [known]
@[simp] lemma known_zero : known X k 0 = topSet X (Fin k) := by ext (j|j) <;> simp
@[simp] lemma known_end : known X k k = univ := by ext (j|j) <;> simp
lemma known_succ (i : Fin k) : known X k (i.val+1) = insert (Sum.inr i) (known X k i.val) := by
  ext (j|j)
  · simp
  simp only [known_right,mem_insert,Sum.inr.injEq,Fin.ext_iff]; omega

lemma known_card (ht : t ≤ k) : (known X k t).card = Fintype.card X + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    let i : Fin k := ⟨t,ht⟩
    rw [known_succ (X:=X) i,card_insert_of_notMem (by simp)]
    exact congrArg Nat.succ (ih (by omega))

def step (w : Seeds X k) (M : Pad X k) (j : ℕ) : Pad X k :=
  if h : j < k then
    let i : Fin k := ⟨j,h⟩
    M.updateRow (Sum.inr i) (bitrow (force M (Sum.inr i) (w i)))
  else M

def history (H : Pad X k) (w : Seeds X k) (t : ℕ) : Pad X k :=
  (List.range t).foldl (step w) H

def nextRow (H : Pad X k) (w : Seeds X k) (i : Fin k) :=
  bitrow (force (history H w i.val) (Sum.inr i) (w i))

@[simp] lemma history_zero (H : Pad X k) (w : Seeds X k) : history H w 0 = H := rfl

lemma history_succ (H : Pad X k) (w : Seeds X k) (i : Fin k) :
    history H w (i.val+1) = (history H w i.val).updateRow (Sum.inr i) (nextRow H w i) := by
  rw [history,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,step,dif_pos i.isLt]
  rfl

lemma history_past (H : Pad X k) (w : Seeds X k) {j : Fin k} (ht : t ≤ j.val) (x) :
    history H (Function.update w j x) t = history H w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let i : Fin k := ⟨t,by omega⟩
    have ne : i ≠ j := by simp [i,Fin.ext_iff]; omega
    rw [history_succ _ _ i,history_succ _ w i,nextRow,nextRow,Function.update_of_ne ne]
    simp only [show i.val = t from rfl,ih (by omega)]

lemma history_top (H : Pad X k) (w : Seeds X k) (ht : t ≤ k) (j : X) :
    history H w t (Sum.inl j) = H (Sum.inl j) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history_succ _ _ (⟨t,ht⟩ : Fin k),updateRow_ne (by simp)]
    exact ih (by omega)

lemma history_later (H : Pad X k) (w : Seeds X k) {j : Fin k} (ht : t ≤ j.val) :
    history H w t (Sum.inr j) = H (Sum.inr j) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let i : Fin k := ⟨t,by omega⟩
    rw [history_succ _ _ i,updateRow_ne (by simp [i,Fin.ext_iff]; omega)]
    exact ih (by omega)

def ready (H : Pad X k) := ∀ j : Fin k, H (Sum.inr j) = pick (Sum.inr j)

lemma history_det {H : Pad X k} (u : ready H) (w : Seeds X k) (ht : t ≤ k) :
    |H.det| ≤ 2^t * |(history H w t).det| := by
  induction t with
  | zero => simp
  | succ t ih =>
    let i : Fin k := ⟨t,ht⟩
    have d := force_det ((history_later H w (j:=i) le_rfl).trans (u i)) (w i)
    rw [history_succ _ _ i,pow_succ,mul_assoc]
    exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left d (by positivity))

lemma history_ne {H : Pad X k} (u : ready H) (nz : H.det ≠ 0) (w : Seeds X k) (ht : t ≤ k) :
    (history H w t).det ≠ 0 := by
  intro e
  have q := history_det u w ht
  rw [e,abs_zero,mul_zero] at q
  exact (abs_pos.mpr nz).not_ge q

lemma history_binary {H : Pad X k} (b : Binary H) (w : Seeds X k) (ht : t ≤ k) :
    Binary (history H w t) := by
  induction t with
  | zero => exact b
  | succ t ih =>
    rw [history_succ _ _ (⟨t,ht⟩ : Fin k)]
    intro j l
    rw [updateRow_apply]
    split
    · exact bits _ _
    exact ih (by omega) _ _

end
end BD.Fair
