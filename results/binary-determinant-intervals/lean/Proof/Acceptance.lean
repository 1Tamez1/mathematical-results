import Proof.Condition
import Proof.Height
import Proof.RowVolume

/-! Exact fair rows conditioned on the distance test. Every seed is
independent of the prefix to which its acceptance set is applied. -/
namespace BD.Distance
open Finset Matrix Module Submodule Real Presentation.DetRange
open BD.Fair
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {k t : ℕ}

abbrev SeedsD (X : Type) (k : ℕ) := Fin k → Picks (Both X k → Bool)

def prior (A : Pad X k) (i : Fin k) := rows ℝ A (known X k i.val)

lemma accepted (A : Pad X k) (i : Fin k) : 1/12 ≤ pr (far (prior A i)) := by
  apply distance_probability
  apply lt_of_le_of_lt (rows_rank_le _ _)
  rw [known_card i.isLt.le,Fintype.card_sum,Fintype.card_fin]
  omega

def draw (A : Pad X k) (i : Fin k) (w : Picks (Both X k → Bool)) :=
  conditional (far (prior A i)) w

theorem draw_law (A : Pad X k) (i : Fin k) (P : (Both X k → Bool) → Prop) :
    pr (fun w => P (draw A i w)) =
      pr (fun b => far (prior A i) b ∧ P b) / pr (far (prior A i)) :=
  conditional_law (Ω:=Both X k → Bool) (P:=far (prior A i)) ((by norm_num : (0:ℝ)<1/12).trans_le (accepted A i)) P

def advance (w : SeedsD X k) (A : Pad X k) (j : ℕ) : Pad X k :=
  if h : j < k then
    let i : Fin k := ⟨j,h⟩
    A.updateRow (Sum.inr i) (bitrow (draw A i (w i)))
  else A

def run (H : Pad X k) (w : SeedsD X k) (t : ℕ) : Pad X k :=
  (List.range t).foldl (advance w) H

def newRow (H : Pad X k) (w : SeedsD X k) (i : Fin k) :=
  bitrow (draw (run H w i.val) i (w i))

@[simp] lemma run_zero (H : Pad X k) (w : SeedsD X k) : run H w 0 = H := rfl

lemma run_succ (H : Pad X k) (w : SeedsD X k) (i : Fin k) :
    run H w (i.val+1) = (run H w i.val).updateRow (Sum.inr i) (newRow H w i) := by
  rw [run,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,advance,dif_pos i.isLt]
  rfl

lemma run_past (H : Pad X k) (w : SeedsD X k) {j : Fin k} (ht : t ≤ j.val) (x) :
    run H (Function.update w j x) t = run H w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let i : Fin k := ⟨t,by omega⟩
    have ne : i ≠ j := by simp [i,Fin.ext_iff]; omega
    rw [run_succ _ _ i,run_succ _ w i,newRow,newRow,Function.update_of_ne ne]
    simp only [show i.val = t from rfl,ih (by omega)]

lemma run_top (H : Pad X k) (w : SeedsD X k) (ht : t ≤ k) (j : X) :
    run H w t (Sum.inl j) = H (Sum.inl j) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ _ _ (⟨t,ht⟩ : Fin k),updateRow_ne (by simp)]
    exact ih (by omega)

lemma run_binary {H : Pad X k} (b : Binary H) (w : SeedsD X k) (ht : t ≤ k) :
    Binary (run H w t) := by
  induction t with
  | zero => exact b
  | succ t ih =>
    rw [run_succ _ _ (⟨t,ht⟩ : Fin k)]
    intro j l
    rw [updateRow_apply]
    split
    · exact bits _ _
    exact ih (by omega) _ _

variable {H : Pad X k}

lemma old_gram (H : Pad X k) (w : SeedsD X k) (i : Fin k) :
    gram (run H w (i.val+1)) (known X k i.val) =
      gram (run H w i.val) (known X k i.val) := by
  rw [run_succ]
  apply gram_congr
  intro j hj
  exact updateRow_ne (by rintro rfl; simp at hj)

lemma initial_volume (u : ready H) (nz : H.det ≠ 0) (ht : t ≤ k) :
    gram H (known X k t) ≤ gram H (known X k 0) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    let i : Fin k := ⟨t,ht⟩
    have pos := gram_positive nz (known X k i.val)
    obtain ⟨y,_,eq,le⟩ := gram_insert (i:=Sum.inr i) (by simp) pos
    have one : vec ℝ (H (Sum.inr i)) ⬝ᵥ vec ℝ (H (Sum.inr i)) = 1 := by
      rw [u,vec_pick]
      simp [axis]
    rw [known_succ (X:=X) i,eq]
    exact (mul_le_of_le_one_right pos.le (le.trans_eq one)).trans (ih (by omega))

lemma distance_growth (w : SeedsD X k) (i : Fin k)
    (pos : 0 < gram (run H w i.val) (known X k i.val)) :
    gram (run H w i.val) (known X k i.val) ≤
      16*gram (run H w (i.val+1)) (known X k (i.val+1)) := by
  have p := pos.trans_eq (old_gram H w i).symm
  obtain ⟨y,hy,eq,_⟩ := gram_insert (i:=Sum.inr i) (by simp) p
  have mem : y ∈ prior (run H w i.val) i := by
    have wq : rows ℝ (run H w (i.val+1)) (known X k i.val) = prior (run H w i.val) i := by
      rw [run_succ]; exact rows_congr fun j hj => updateRow_ne (by rintro rfl; simp at hj)
    exact wq ▸ hy
  have far' := conditional_ok ((by norm_num : (0:ℝ) < 1/12).trans_le (accepted (run H w i.val) i))
    (w i) y mem
  let z := vec ℝ (newRow H w i) - y
  have le : 1/16 ≤ z ⬝ᵥ z := by
    change 1/16 ≤ ∑ j, (z j)^2 at far'
    simpa only [dotProduct,sq] using far'
  rw [known_succ,eq,old_gram,run_succ,updateRow_self]
  change _ ≤ 16*(gram (run H w i.val) (known X k i.val) * (z ⬝ᵥ z))
  linarith only [mul_le_mul_of_nonneg_left le pos.le]

lemma run_volume (u : ready H) (nz : H.det ≠ 0) (w : SeedsD X k) (ht : t ≤ k) :
    (H.det:ℝ)^2 ≤ 16^t * gram (run H w t) (known X k t) := by
  induction t with
  | zero =>
    rw [pow_zero,one_mul,run_zero]
    have a := initial_volume u nz (t:=k) le_rfl
    rwa [known_end,gram_all] at a
  | succ t ih =>
    let i : Fin k := ⟨t,ht⟩
    have bound := ih (by omega)
    have pos := pos_of_mul_pos_right
      ((sq_pos_of_ne_zero (show (H.det:ℝ) ≠ 0 by exact_mod_cast nz)).trans_le bound)
      (by positivity)
    rw [pow_succ (16:ℝ) t,mul_assoc]
    exact bound.trans (mul_le_mul_of_nonneg_left (distance_growth w i pos) (by positivity))

lemma run_pos (u : ready H) (nz : H.det ≠ 0) (w : SeedsD X k) (ht : t ≤ k) :
    0 < gram (run H w t) (known X k t) :=
  pos_of_mul_pos_right
    ((sq_pos_of_ne_zero (show (H.det:ℝ) ≠ 0 by exact_mod_cast nz)).trans_le (run_volume u nz w ht))
    (by positivity)

theorem real_volume (u : ready H) (nz : H.det ≠ 0) (w : SeedsD X k) :
    |H.det| ≤ (4:ℤ)^k * |(run H w k).det| := by
  have h := run_volume u nz w (t:=k) le_rfl
  rw [known_end,gram_all] at h
  rw [← Int.cast_le (R:=ℝ),Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_abs,Int.cast_abs]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [sq_abs,mul_pow,sq_abs,←pow_mul,mul_comm k 2,pow_mul,show (4:ℝ)^2 = 16 by norm_num]
  exact h

end
end BD.Distance
